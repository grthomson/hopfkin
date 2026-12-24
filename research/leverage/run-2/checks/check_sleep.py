"""Seed 5: step-operator path filters, and the cost of sleep-set exploration.

(A) Compositions of step operators. On orders, L_{j1} o ... o L_{jr} = Cut_{p_alpha}, alpha = (j1..jr),
    p_alpha = p_{j1} * ... * p_{jr} (convolution), p_j = indicator of the antichain of size j.
    For k <= 6, over all orders Q of size k: rank of the matrix (p_alpha(Q))_{alpha |= k, Q}, whether the
    chain indicator 1_{C_k} lies in its row span, and whether that row span is exactly the annihilator of
    the weak-order kernel R_{1+2} (dimension 2^{k-1}).
(B) Stateless sleep-set DFS (Godefroid) on a program with causal order P and conflict graph G on
    incomparable pairs (dependent = conflicting). For every order with n <= 4, every G, and every priority
    order (n! of them), and for n = 5 with G in {empty, complete, every single edge} and every priority:
      nodes          == #trace prefixes = sum over cuts D of AO(P|D, G|D)        (claim: priority-free)
      complete leaves == AO(P, G)                                                 (claim)
      visited words   == lexicographic normal forms of their trace prefixes      (claim)
      blocked leaves: report whether it depends on the priority.
"""
import itertools
import sys
import time
from collections import Counter
from fractions import Fraction

sys.path.insert(0, r"c:/Users/gavin/Desktop/coding2023/lean_projects/hopfkin/research/leverage/run-1/checks")
import check_psi as c  # noqa: E402

# ------------------------------------------------------------------ (A)


def compositions(k):
    for cuts in itertools.product((0, 1), repeat=k - 1):
        parts, cur = [], 1
        for bit in cuts:
            if bit:
                parts.append(cur)
                cur = 1
            else:
                cur += 1
        parts.append(cur)
        yield tuple(parts)


def p_alpha(down, alpha):
    """number of chains of cuts with antichain increments of sizes alpha"""
    n = len(down)
    full = (1 << n) - 1
    cnt = Counter({0: 1})
    for a in alpha:
        new = Counter()
        for D, m in cnt.items():
            avail = [v for v in range(n) if not (D >> v) & 1 and not (down[v] & ~D)]
            for S in itertools.combinations(avail, a):
                new[D | sum(1 << v for v in S)] += m
        cnt = new
    return cnt[full]


def rank_frac(rows):
    rows = [[Fraction(x) for x in r] for r in rows]
    rk, ncol = 0, len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col] / rows[rk][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


def is_weak(down):
    n = len(down)
    for x in range(n):
        for y in c.bits(down[x]):  # y < x
            for w in range(n):
                if w not in (x, y) and not ((down[w] >> x) & 1 or (down[x] >> w) & 1 or
                                            (down[w] >> y) & 1 or (down[y] >> w) & 1):
                    return False
    return True


# ------------------------------------------------------------------ (B)


def ao(down, S, G):
    """compatible acyclic orientations of the conflict edges inside S (edges between incomparable tasks)"""
    elems = [v for v in range(len(down)) if (S >> v) & 1]
    edges = [(u, v) for (u, v) in G if (S >> u) & 1 and (S >> v) & 1]
    count = 0
    for bits_ in itertools.product((0, 1), repeat=len(edges)):
        extra = [(u, v) if b == 0 else (v, u) for (u, v), b in zip(edges, bits_)]
        # acyclic iff P|S plus extra has a linear extension: Kahn's algorithm
        pred = {v: {u for u in elems if (down[v] >> u) & 1} for v in elems}
        for (u, v) in extra:
            pred[v].add(u)
        done, ok = set(), True
        while len(done) < len(elems):
            ready = [v for v in elems if v not in done and pred[v] <= done]
            if not ready:
                ok = False
                break
            done.add(ready[0])
        count += ok
    return count


def trace_key(word, G):
    """canonical form of the trace of a word: the set of (u, v) for conflicting pairs with u first,
    together with the set of letters"""
    pos = {v: i for i, v in enumerate(word)}
    return (frozenset(word), frozenset((u, v) if pos[u] < pos[v] else (v, u)
                                       for (u, v) in G if u in pos and v in pos))


def lex_normal(word, down, G, prio):
    """least word (in priority order) equivalent to `word` under swaps of adjacent independent letters:
    greedy over the trace order"""
    S = set(word)
    key = trace_key(word, G)
    orient = key[1]
    out, done = [], set()
    while len(out) < len(word):
        ready = [v for v in S if v not in done and all(((down[v] >> u) & 1 == 0) or u in done for u in S)
                 and all(a in done for (a, b) in orient if b == v)]
        v = min(ready, key=lambda t: prio[t])
        out.append(v)
        done.add(v)
    return tuple(out)


def sleep_dfs(down, G, prio):
    n = len(down)
    conf = {v: set() for v in range(n)}
    for (u, v) in G:
        conf[u].add(v)
        conf[v].add(u)
    stats = Counter()
    words = []

    def explore(D, word, sleep):
        stats["nodes"] += 1
        words.append(tuple(word))
        enabled = sorted((v for v in range(n) if not (D >> v) & 1 and not (down[v] & ~D)), key=lambda t: prio[t])
        if not enabled:
            stats["complete"] += 1
            return
        todo = [t for t in enabled if t not in sleep]
        if not todo:
            stats["blocked"] += 1
            return
        done = []
        for t in todo:
            new_sleep = {u for u in (sleep | set(done)) if u not in conf[t]}
            explore(D | (1 << t), word + [t], frozenset(new_sleep))
            done.append(t)

    explore(0, [], frozenset())
    return stats, words


def check_program(down, G):
    n = len(down)
    cuts = c.downsets(down)
    prefixes = sum(ao(down, D, G) for D in cuts)
    total = ao(down, (1 << n) - 1, G)
    blocked_values = set()
    ok = True
    for perm in itertools.permutations(range(n)):
        prio = {v: i for i, v in enumerate(perm)}
        st, words = sleep_dfs(down, G, prio)
        blocked_values.add(st["blocked"])
        if st["nodes"] != prefixes or st["complete"] != total:
            ok = False
        if any(lex_normal(w, down, G, prio) != w for w in words):
            ok = False
        if len({trace_key(w, G) for w in words}) != len(words):
            ok = False
    return ok, prefixes, total, blocked_values


def incomparable_pairs(down):
    n = len(down)
    return [(u, v) for u in range(n) for v in range(u + 1, n)
            if not ((down[v] >> u) & 1 or (down[u] >> v) & 1)]


def main():
    t0 = time.time()
    levels = c.all_orders(6)
    print("(A) step-operator functionals p_alpha on orders of size k")
    for k in range(2, 7):
        Qs = levels[k]
        rows = [[p_alpha(Q, al) for Q in Qs] for al in compositions(k)]
        r = rank_frac(rows)
        chain = [1 if sum(c.pc(x) for x in Q) == k * (k - 1) // 2 else 0 for Q in Qs]
        r2 = rank_frac(rows + [chain])
        # annihilator of R_{1+2}: functionals constant on straightening classes; dimension = #weak orders
        nweak = sum(1 for Q in Qs if is_weak(Q))
        print("   k=%d orders=%d rank=%d (2^(k-1)=%d, weak orders=%d)  1_{C_k} in span: %s" % (
            k, len(Qs), r, 2 ** (k - 1), nweak, r2 == r))
    print("(%.1fs)" % (time.time() - t0))

    print("\n(B) sleep-set DFS: nodes = sum_D AO(P|D), complete = AO(P), words are lex normal forms")
    fails = 0
    dep = 0
    progs = 0
    for n in range(1, 5):
        for P in levels[n]:
            inc = incomparable_pairs(P)
            for m in range(len(inc) + 1):
                for G in itertools.combinations(inc, m):
                    ok, pre, tot, bl = check_program(P, list(G))
                    progs += 1
                    fails += not ok
                    dep += len(bl) > 1
    print("   n<=4: all orders, all conflict graphs, all priorities: programs=%d failures=%d, "
          "programs whose blocked-leaf count depends on the priority=%d" % (progs, fails, dep))
    progs5 = fails5 = dep5 = 0
    for P in levels[5]:
        inc = incomparable_pairs(P)
        graphs = [[], inc] + [[e] for e in inc]
        for G in graphs:
            ok, pre, tot, bl = check_program(P, G)
            progs5 += 1
            fails5 += not ok
            dep5 += len(bl) > 1
    print("   n=5: all orders, G in {empty, all incomparable pairs, each single edge}, all priorities: "
          "programs=%d failures=%d, priority-dependent blocked counts=%d" % (progs5, fails5, dep5))
    print("(%.1fs)" % (time.time() - t0))

    print("\n   controls (nodes, complete, blocked values over priorities):")
    ctr = {
        "C-lin C3": (c.canon((0, 1, 3)), []),
        "C-anti A3": (c.canon((0, 0, 0)), []),
        "A2 one lock": (c.canon((0, 0)), [(0, 1)]),
        "A3 one lock (K3)": (c.canon((0, 0, 0)), [(0, 1), (0, 2), (1, 2)]),
        "C-N": ((0, 0, 3, 2), []),
        "C-V (ForkJoin)": ((0, 0, 3), []),
        "C2||C1": ((0, 1, 0), []),
    }
    for name, (P, G) in ctr.items():
        ok, pre, tot, bl = check_program(P, G)
        print("   %-16s nodes=%d complete=%d blocked in %s ok=%s" % (name, pre, tot, sorted(bl), ok))
    print("(%.1fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
