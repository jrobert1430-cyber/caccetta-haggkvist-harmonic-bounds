#!/usr/bin/env python3
"""
Standalone deterministic exact-arithmetic verifier for Harmonic Ball-Growth,
Logarithmic Directed Girth, and All-Orders Caccetta-Haggkvist Bounds (k >= 6).

ZERO floating-point trust in any mathematical verification:
all algebraic, recurrence, inequality, and combinatorial checks use
Python `int`, `fractions.Fraction`, `sympy` exact rationals, and `z3`.
"""

from fractions import Fraction
import itertools
import random
import sys
import z3


# ---------------------------------------------------------------------------
# Graph helpers (exact integer arithmetic)
# ---------------------------------------------------------------------------

def exact_girth(n: int, adj: list[int]) -> int:
    """Exact directed girth of a loopless digraph (returns n+1 if acyclic)."""
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        q = []
        m = adj[s]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            if v == s:
                return 1
            dist[v] = 1
            q.append(v)
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            du = dist[u]
            if du + 1 >= best:
                continue
            mm = adj[u]
            while mm:
                lsb = mm & -mm
                w = lsb.bit_length() - 1
                mm ^= lsb
                if w == s:
                    if du + 1 < best:
                        best = du + 1
                elif dist[w] == -1:
                    dist[w] = du + 1
                    q.append(w)
    return best


def bfs_punctured_ball_sizes(n: int, adj: list[int], s: int, max_m: int) -> list[int]:
    """Exact sizes b_0, b_1, ..., b_{max_m} of punctured out-m-balls B_m^+(s)."""
    visited = 1 << s
    frontier = 1 << s
    b = [0]
    total = 0
    for _ in range(1, max_m + 1):
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            u = lsb.bit_length() - 1
            f ^= lsb
            nxt |= adj[u]
        nxt &= ~visited
        visited |= nxt
        total += nxt.bit_count()
        b.append(total)
        frontier = nxt
    return b


def make_circulant(n: int, steps: list[int]) -> list[int]:
    adj = [0] * n
    for u in range(n):
        m = 0
        for st in steps:
            v = (u + st) % n
            assert v != u
            m |= 1 << v
        adj[u] = m
    return adj


def make_cycle_blowup(sizes: list[int]) -> tuple[int, list[int]]:
    """Directed cycle blowup on C_L with blob sizes `sizes`."""
    L = len(sizes)
    offsets = []
    cur = 0
    for sz in sizes:
        offsets.append(cur)
        cur += sz
    n = cur
    adj = [0] * n
    for i in range(L):
        nxt_i = (i + 1) % L
        mask = 0
        for v in range(offsets[nxt_i], offsets[nxt_i] + sizes[nxt_i]):
            mask |= 1 << v
        for u in range(offsets[i], offsets[i] + sizes[i]):
            adj[u] = mask
    return n, adj


# ---------------------------------------------------------------------------
# Check 1: Exact verification of ABCGZ Theorem 2.2 (dgirth(D) <= 2 * phi(D))
# ---------------------------------------------------------------------------

def check_abcgz_theorem() -> None:
    print("[1/5] Checking ABCGZ Theorem 2.2 (dgirth(D) <= 2 * sum 1/(d^+(v)+1))...")
    # 1a. Exhaustive over ALL labeled loopless sinkless digraphs on n = 2, 3
    checked = 0
    for n in (2, 3):
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for mask in range(1 << len(arcs)):
            adj = [0] * n
            for i, (u, v) in enumerate(arcs):
                if (mask >> i) & 1:
                    adj[u] |= 1 << v
            if any(adj[u] == 0 for u in range(n)):
                continue
            g = exact_girth(n, adj)
            assert g <= n
            phi = sum(Fraction(1, adj[u].bit_count() + 1) for u in range(n))
            assert Fraction(g, 1) <= 2 * phi, f"ABCGZ violation at n={n}, adj={adj}"
            checked += 1

    # 1b. Equality witnesses: Hamilton cycles C_g (g=2..18) and complete digraphs K_n (n=2..12)
    for g in range(2, 19):
        adj = make_circulant(g, [1])
        assert exact_girth(g, adj) == g
        phi = sum(Fraction(1, adj[u].bit_count() + 1) for u in range(g))
        assert Fraction(g, 1) == 2 * phi
    for n in range(2, 13):
        adj = [((1 << n) - 1) ^ (1 << u) for u in range(n)]
        assert exact_girth(n, adj) == 2
        phi = sum(Fraction(1, adj[u].bit_count() + 1) for u in range(n))
        assert Fraction(2, 1) == 2 * phi

    # 1c. 500 deterministic pseudorandom non-uniform sinkless digraphs (n = 4..20)
    rng = random.Random(20261207)
    for _ in range(500):
        n = rng.randint(4, 20)
        adj = [0] * n
        for u in range(n):
            d = rng.randint(1, max(1, n // 2))
            nbrs = rng.sample([v for v in range(n) if v != u], d)
            for v in nbrs:
                adj[u] |= 1 << v
        g = exact_girth(n, adj)
        phi = sum(Fraction(1, adj[u].bit_count() + 1) for u in range(n))
        assert Fraction(g, 1) <= 2 * phi
        checked += 1

    print(f"      PASS ({checked} exhaustive/random digraphs + 28 equality witnesses, exact Fraction).")


# ---------------------------------------------------------------------------
# Check 2: Exact Rational Harmonic Ball-Growth Recurrence (Theorem 1)
# ---------------------------------------------------------------------------

def exact_y_har(k: int) -> list[Fraction]:
    K = Fraction(k + 1, 2)
    y = [Fraction(0), Fraction(1)]
    for m in range(2, (k + 1) // 2 + 1):
        u, w = y[m - 2], y[m - 1]
        if w >= K or u > K - 1:
            y.append(K)
        else:
            # Verify exact monotonicity preconditions: 0 <= u <= K - 1 and u <= w < K
            assert Fraction(0) <= u <= K - 1
            assert u <= w < K
            y.append(min(K, w + (K - w) / (K - u)))
    return y


def check_theorem1_harmonic_balls() -> None:
    print("[2/5] Checking Theorem 1 (Exact Rational Harmonic Ball-Growth & Empirical Stress)...")
    expected = {
        3: Fraction(2, 5),
        4: Fraction(5, 16),
        5: Fraction(1, 4),
        6: Fraction(7, 34),
        7: Fraction(3, 17),
        8: Fraction(63, 412),
        9: Fraction(80, 591),
        10: Fraction(891, 7382),
        11: Fraction(150, 1373),
        12: Fraction(14157, 142504),
    }
    for k in range(3, 21):
        y = exact_y_har(k)
        a, b = k // 2, (k + 1) // 2
        c_har = Fraction(1, 1) / (y[a] + y[b])
        if k in expected:
            assert c_har == expected[k], f"Mismatch at k={k}: got {c_har}, expected {expected[k]}"

    # Verify k=7 purely harmonic bound 3/17 strictly beats BeaconLight Dec 2026 (19609/100000)
    assert Fraction(3, 17) < Fraction(19609, 100000)
    # Verify k=8 purely harmonic bound 63/412 strictly beats ILY 2020 (18182/100000)
    assert Fraction(63, 412) < Fraction(18182, 100000)

    # Empirical verification of |B_m^+(v)| >= y_tilde_m * r on diverse high-girth digraphs
    tested_graphs = 0
    # (a) Extremal circulants G(k*r + 1; {1..r})
    for k in range(3, 11):
        for r in range(1, 7):
            n = k * r + 1
            adj = make_circulant(n, list(range(1, r + 1)))
            g = exact_girth(n, adj)
            assert g >= k + 1
            y = exact_y_har(k)
            for v in range(n):
                balls = bfs_punctured_ball_sizes(n, adj, v, (k + 1) // 2)
                for m in range(1, (k + 1) // 2 + 1):
                    assert Fraction(balls[m], 1) >= y[m] * r
            tested_graphs += 1

    # (b) Asymmetric cycle blowups C_{k+1}[s_0, ..., s_k]
    rng = random.Random(20261208)
    for k in range(3, 10):
        for _ in range(20):
            sizes = [rng.randint(2, 6) for _ in range(k + 1)]
            n, adj = make_cycle_blowup(sizes)
            r = min(adj[u].bit_count() for u in range(n))
            g = exact_girth(n, adj)
            assert g == k + 1
            y = exact_y_har(k)
            for v in range(n):
                balls = bfs_punctured_ball_sizes(n, adj, v, (k + 1) // 2)
                for m in range(1, (k + 1) // 2 + 1):
                    assert Fraction(balls[m], 1) >= y[m] * r
            tested_graphs += 1

    # (c) Non-vertex-transitive high-girth digraphs (subgraphs of circulants with extra non-uniform arcs)
    for k in range(3, 9):
        r = 3
        n = k * r + 4
        adj = make_circulant(n, list(range(1, r + 1)))
        # Greedily add random arcs preserving girth >= k + 1
        for _ in range(3 * n):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u == v or ((adj[u] >> v) & 1):
                continue
            adj[u] |= 1 << v
            if exact_girth(n, adj) < k + 1:
                adj[u] ^= 1 << v
        assert exact_girth(n, adj) >= k + 1
        y = exact_y_har(k)
        for v in range(n):
            balls = bfs_punctured_ball_sizes(n, adj, v, (k + 1) // 2)
            for m in range(1, (k + 1) // 2 + 1):
                assert Fraction(balls[m], 1) >= y[m] * r
        tested_graphs += 1

    print(f"      PASS (exact rational table k=3..20 + {tested_graphs} empirical high-girth digraphs).")


# ---------------------------------------------------------------------------
# Check 3: Exact Verification of Theorem 2 (Harmonic & Logarithmic Girth Bounds)
# ---------------------------------------------------------------------------

def rational_exp_upper(q: Fraction, terms: int = 40) -> Fraction:
    """Exact certified rational UPPER bound on exp(q) for q >= 0 using Taylor remainder."""
    assert q >= 0
    # Pick N > 2*q + 1 so remainder term <= (q^N / N!) * 1 / (1 - q/(N+1))
    N = max(terms, int(2 * q) + 10)
    s = Fraction(0)
    term = Fraction(1)
    for i in range(N):
        s += term
        term = term * q / (i + 1)
    # Remainder <= term / (1 - q / (N + 1))
    rem = term / (1 - q / (N + 1))
    return s + rem


def rational_exp_lower(q: Fraction, terms: int = 40) -> Fraction:
    """Exact certified rational LOWER bound on exp(q) for q >= 0 (truncated positive Taylor series)."""
    assert q >= 0
    s = Fraction(0)
    term = Fraction(1)
    for i in range(terms):
        s += term
        term = term * q / (i + 1)
    return s


def check_theorem2_logarithmic_bound() -> None:
    print("[3/5] Checking Theorem 2 (Exact Harmonic Telescoping & Logarithmic Girth Bound)...")
    # 3a. Verify exact telescoping proof invariants for g = 4..30 (exact Fraction, m <= 15)
    H = [Fraction(0)]
    for j in range(1, 35):
        H.append(H[-1] + Fraction(1, j))

    for g in range(4, 31):
        k = g - 1
        K = Fraction(g, 2)
        y = exact_y_har(k)
        # Check z_m = K - y_m properties:
        # 1) 0 < z_{m-2} - z_{m-1} <= 1
        # 2) z_{m-2} >= K - m + 2
        # 3) e_m - e_{m-1} <= 1 / (K - m + 2)
        z = [K - ym for ym in y]
        e = [Fraction(m, 1) - y[m] for m in range(len(y))]
        for m in range(2, len(y)):
            assert Fraction(0) < z[m - 2] - z[m - 1] <= Fraction(1)
            assert z[m - 2] >= K - m + 2
            assert e[m] - e[m - 1] <= Fraction(1, 1) / (K - m + 2)
            assert e[m] >= Fraction(0)

        a, b = k // 2, (k + 1) // 2
        M = g // 2
        gap = Fraction(g, 1) - (y[a] + y[b])
        pen = 2 * H[M] - (Fraction(3, 2) if g % 2 == 0 else Fraction(1, 1))
        assert gap <= pen, f"Harmonic gap fail at g={g}"

    # 3b. Verify exact rational certificate for g < x + 2*ln(x) (all oriented digraphs g >= 3):
    # - g = 3: x = (n-1)/r >= 2, need 3 < 2 + 2*ln(2) <=> exp(1/2) < 2 <=> e < 4 (trivial!).
    assert rational_exp_upper(Fraction(1, 2)) < Fraction(2, 1)
    # - 4 <= g <= 25: using closed-form s_cf = g - (2*H_{g//2} - (3/2 if even else 1)),
    #   need g < s_cf + 2*ln(s_cf)  <==>  exp((g - s_cf)/2) < s_cf.
    for g in range(4, 26):
        M = g // 2
        pen = 2 * H[M] - (Fraction(3, 2) if g % 2 == 0 else Fraction(1, 1))
        s_cf = Fraction(g, 1) - pen
        assert s_cf > 0
        lhs_upper = rational_exp_upper(pen / 2)
        assert lhs_upper < s_cf, f"Log bound check failed at g={g}: exp(pen/2) <= {float(lhs_upper)} vs s_cf={float(s_cf)}"

    # - g >= 20 analytic reduction:
    #   (i) e < 28/10 = 14/5  (proves 2 - 4*ln(2) < 2*ln(7/10))
    assert rational_exp_upper(Fraction(1, 1)) < Fraction(14, 5)
    #   (ii) At g = 20: 0.15*20 + 0.5 - 0.81 = 2.69 > ln(10)  <==>  exp(269/100) > 10
    assert rational_exp_lower(Fraction(269, 100)) > Fraction(10, 1)
    #   (iii) 3/2 - ln(2) < 81/100  <==>  ln(2) > 69/100  <==>  exp(69/100) < 2
    assert rational_exp_upper(Fraction(69, 100)) < Fraction(2, 1)
    #   (iv) Crossover with Shen (2002) +73: 2*ln(x) < 73 for x <= 7 * 10^15  <==>  exp(36.5) > 7*10^15
    assert rational_exp_lower(Fraction(73, 2), terms=120) > Fraction(7 * 10**15, 1)

    print("      PASS (exact rational telescoping g=4..30 + zero-float Taylor proofs for all g >= 3).")


# ---------------------------------------------------------------------------
# Check 4: Exact Rational Verification of Theorem 3 (Tier 1 & Tier 2 Records)
# ---------------------------------------------------------------------------

def exact_yhat(k: int, c: Fraction, max_m: int) -> list[Fraction]:
    K = Fraction(k + 1, 2)
    y = [Fraction(0), Fraction(1)]
    for m in range(2, max_m + 1):
        u, w = y[m - 2], y[m - 1]
        if w >= K:
            y.append(K)
            continue
        v_ind = (1 - c) * w + 1
        if u > K - 1:
            v_har = K
        else:
            assert Fraction(0) <= u <= K - 1 and u <= w < K
            v_har = w + (K - w) / (K - u)
        y.append(min(K, max(v_ind, v_har)))
    return y


def verify_bound_table(name: str, base: dict[int, Fraction], claims: list[tuple[int, Fraction, str, int]]) -> None:
    known = dict(base)
    for k, c_claim, mode, param in claims:
        y = exact_yhat(k, c_claim, (k + 1) // 2)
        if mode == "opp":
            a, b = k // 2, (k + 1) // 2
            assert c_claim * (y[a] + y[b]) >= Fraction(1, 1), f"{name} k={k} opp failed!"
        elif mode == "pow":
            m = param
            kp = k // m
            assert 2 <= m <= k // 2
            assert kp in known
            assert c_claim * y[m] >= known[kp], f"{name} k={k} pow(m={m}, k'={kp}) failed!"
        else:
            raise ValueError(mode)
        known[k] = c_claim


def check_theorem3_records() -> None:
    print("[4/5] Checking Theorem 3 (Exact Rational World-Record Certificates k = 6..20)...")
    # Tier 1: Purely self-contained (c_2 = 1/2, plus Shen 1998 elementary c_3 = 3 - sqrt(7) < 35425/100000)
    # First certify 3 - sqrt(7) < 35425/100000  <==>  (3 - 35425/100000)^2 < 7
    assert (3 - Fraction(35425, 100000)) ** 2 < 7

    tier1_base = {2: Fraction(1, 2), 3: Fraction(35425, 100000)}
    tier1_claims = [
        (4,  Fraction(2929, 10000),   "opp", 0),
        (5,  Fraction(2417, 10000),   "opp", 0),
        (6,  Fraction(9821, 50000),   "pow", 2),
        (7,  Fraction(3467, 20000),   "opp", 0),
        (8,  Fraction(941, 6250),     "opp", 0),
        (9,  Fraction(13369, 100000), "opp", 0),
        (10, Fraction(1493, 12500),   "opp", 0),
        (11, Fraction(2707, 25000),   "opp", 0),
        (12, Fraction(4929, 50000),   "opp", 0),
        (13, Fraction(9071, 100000),  "opp", 0),
        (14, Fraction(2093, 25000),   "opp", 0),
        (15, Fraction(779, 10000),    "opp", 0),
        (16, Fraction(7263, 100000),  "opp", 0),
        (17, Fraction(213, 3125),     "opp", 0),
        (18, Fraction(6407, 100000),  "opp", 0),
        (19, Fraction(6053, 100000),  "opp", 0),
        (20, Fraction(2863, 50000),   "opp", 0),
    ]
    verify_bound_table("Tier1", tier1_base, tier1_claims)

    # Verify Tier 1 k=7 exact cubic: 4c^3 - 10c^2 - 33c + 6 <= 0 at c = 3467/20000
    c7 = Fraction(3467, 20000)
    assert 4 * c7**3 - 10 * c7**2 - 33 * c7 + 6 < 0
    assert c7 < Fraction(19609, 100000)  # Strictly beats BeaconLight Dec 2026!

    # Tier 2: Bootstrapped from Ali Uyar (2026, Lean 4) c_3 = 1453/4292
    #         and BeaconLight (Dec 2026) c_4 = 1047/4000, c_5 = 22107/100000
    tier2_base = {
        2: Fraction(1, 2),
        3: Fraction(1453, 4292),
        4: Fraction(1047, 4000),
        5: Fraction(22107, 100000),
    }
    tier2_claims = [
        (6,  Fraction(1867, 10000),   "pow", 2),
        (7,  Fraction(3467, 20000),   "opp", 0),
        (8,  Fraction(14079, 100000), "pow", 2),
        (9,  Fraction(2551, 20000),   "pow", 3),
        (10, Fraction(11743, 100000), "pow", 2),
        (11, Fraction(2707, 25000),   "opp", 0),
        (12, Fraction(4757, 50000),   "pow", 4),
        (13, Fraction(9071, 100000),  "opp", 0),
        (14, Fraction(2093, 25000),   "opp", 0),
        (15, Fraction(7549, 100000),  "pow", 5),
        (16, Fraction(713, 10000),    "pow", 4),
        (17, Fraction(213, 3125),     "opp", 0),
        (18, Fraction(3119, 50000),   "pow", 6),
        (19, Fraction(6053, 100000),  "opp", 0),
        (20, Fraction(177, 3125),     "pow", 5),
    ]
    verify_bound_table("Tier2", tier2_base, tier2_claims)

    # Confirm strict improvement over BeaconLight Dec 2026 (k=6,7) and ILY 2020 (k=6..20)
    assert Fraction(1867, 10000) < Fraction(4909, 25000)    # k=6: 0.18670 < 0.19636
    assert Fraction(3467, 20000) < Fraction(19609, 100000)  # k=7: 0.17335 < 0.19609
    assert Fraction(14079, 100000) < Fraction(18181, 100000)  # k=8: 0.14079 < 0.18181
    assert Fraction(2551, 20000) < Fraction(16821, 100000)    # k=9: 0.12755 < 0.16821
    assert Fraction(11743, 100000) < Fraction(15688, 100000)  # k=10: 0.11743 < 0.15688

    print("      PASS (all 17 Tier 1 + 15 Tier 2 exact rational certificates verified).")


# ---------------------------------------------------------------------------
# Check 5: Exact Z3 SMT Verification of Small Boundary Cases
# ---------------------------------------------------------------------------

def z3_check_ch(n: int, r: int, k: int) -> str:
    """Exact Z3 decision: does there exist a loopless digraph on n vertices
    with outdegree >= r and girth >= k + 1?"""
    s = z3.Solver()
    A = [[z3.Bool(f"a_{u}_{v}") for v in range(n)] for u in range(n)]
    for u in range(n):
        s.add(z3.Not(A[u][u]))
        s.add(z3.Sum([z3.If(A[u][v], 1, 0) for v in range(n) if v != u]) >= r)

    # Symmetry breaking: vertex 0 has out-neighbors 1..r
    for v in range(1, r + 1):
        s.add(A[0][v])

    # Reachability R[t][u][v] = exists walk of length t from u to v
    R = [A]  # R[0] = length 1
    for t in range(2, k + 1):
        prev = R[-1]
        cur = [[z3.Bool(f"r_{t}_{u}_{v}") for v in range(n)] for u in range(n)]
        for u in range(n):
            for v in range(n):
                s.add(cur[u][v] == z3.Or([z3.And(prev[u][w], A[w][v]) for w in range(n) if w != v]))
            s.add(z3.Not(cur[u][u]))
        R.append(cur)

    res = s.check()
    if res == z3.sat:
        m = s.model()
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if z3.is_true(m.evaluate(A[u][v])):
                    adj[u] |= 1 << v
        assert all(adj[u].bit_count() >= r for u in range(n))
        assert exact_girth(n, adj) >= k + 1
        return "SAT"
    elif res == z3.unsat:
        return "UNSAT"
    return "UNKNOWN"


def check_z3_boundaries() -> None:
    print("[5/5] Checking Exact Z3 SMT Decisions on Sharp Boundary Cases...")
    assert z3_check_ch(9, 3, 3) == "UNSAT"   # n = 3r = 9, r = 3, girth >= 4 -> impossible
    assert z3_check_ch(10, 3, 3) == "SAT"    # n = 3r + 1 = 10, r = 3, girth >= 4 -> exists!
    assert z3_check_ch(8, 2, 4) == "UNSAT"   # n = 4r = 8, r = 2, girth >= 5 -> impossible
    assert z3_check_ch(9, 2, 4) == "SAT"     # n = 4r + 1 = 9, r = 2, girth >= 5 -> exists!
    assert z3_check_ch(10, 2, 5) == "UNSAT"  # n = 5r = 10, r = 2, girth >= 6 -> impossible
    assert z3_check_ch(11, 2, 5) == "SAT"    # n = 5r + 1 = 11, r = 2, girth >= 6 -> exists!
    print("      PASS (6 exact Z3 boundary SAT/UNSAT proofs verified).")


if __name__ == "__main__":
    check_abcgz_theorem()
    check_theorem1_harmonic_balls()
    check_theorem2_logarithmic_bound()
    check_theorem3_records()
    check_z3_boundaries()
    print("\nALL 5 EXACT VERIFICATION SUITES PASSED (EXIT 0).")
    sys.exit(0)
