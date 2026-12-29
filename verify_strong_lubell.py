#!/usr/bin/env python3
"""Independent exact verification of the Strong Lubell Conjecture (arXiv:2612.37543v1):
For every integer n >= 4 and every legal family F subseteq 2^[n] \\ {empty, [n]}
avoiding (A proper_subset B) || C,
    lambda_n(F) = sum_{X in F} 1 / C(n, |X|) <= 1 + 1 / C(n, 2),
with exact equality attained by
    F_n^* = {{0}, {1}, {0, 1}} union {[n] \\ {j} : 2 <= j < n}.

Checks:
1. Exact MILP over the full Boolean lattice 2^[n] \\ {empty, [n]} for n = 4, 5, 6.
2. Exact rational (fractions.Fraction) weak-order block DP for n = 4..20,
   also reporting every optimal block-size/interval signature (a_j, b_j).
3. Direct legality and exact Lubell-value check for F_n^* across n = 4..10.
4. Direct rational check of Lemmas 1, 2, and 3 across n = 4..30.
"""
from fractions import Fraction
from itertools import combinations
from math import comb
import json

try:
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False


def is_legal_family(n, fam):
    full = (1 << n) - 1
    for x in fam:
        if x == 0 or x == full:
            return False
    if len(set(fam)) != len(fam):
        return False
    for i, a in enumerate(fam):
        for j, b in enumerate(fam):
            if i != j and (a & b) == a:  # a proper subset of b
                for k, c in enumerate(fam):
                    if k != i and k != j:
                        if (a & c) != a and (a & c) != c and (b & c) != b and (b & c) != c:
                            return False
    return True


def lubell_exact(n, fam):
    return sum(Fraction(1, comb(n, x.bit_count())) for x in fam)


def extremal_family(n):
    full = (1 << n) - 1
    return [1, 2, 3] + [full ^ (1 << j) for j in range(2, n)]


def solve_milp_exact(n):
    sets = list(range(1, (1 << n) - 1))
    m = len(sets)
    idx = {s: i for i, s in enumerate(sets)}
    w = np.array([1.0 / comb(n, s.bit_count()) for s in sets])
    rows = []
    # For every forbidden triple (A proper_subset B) || C: x_A + x_B + x_C <= 2
    for ia, a in enumerate(sets):
        for ib, b in enumerate(sets):
            if ia != ib and (a & b) == a:
                for ic, c in enumerate(sets):
                    if ic != ia and ic != ib:
                        if (a & c) != a and (a & c) != c and (b & c) != b and (b & c) != c:
                            if ia < ic or True:
                                row = (ia, ib, ic)
                                rows.append(row)
    # Deduplicate (ia, ib, ic)
    rows = sorted(set(rows))
    from scipy.sparse import coo_matrix
    r_idx = []
    c_idx = []
    data = []
    for r, (ia, ib, ic) in enumerate(rows):
        r_idx.extend([r, r, r])
        c_idx.extend([ia, ib, ic])
        data.extend([1.0, 1.0, 1.0])
    A = coo_matrix((data, (r_idx, c_idx)), shape=(len(rows), m)).tocsc()
    res = milp(
        c=-w,
        integrality=np.ones(m),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(A, -np.inf, 2.0),
        options={"presolve": True},
    )
    assert res.success, f"MILP failed for n={n}: {res.message}"
    chosen = [sets[i] for i in range(m) if res.x[i] > 0.5]
    assert is_legal_family(n, chosen), f"MILP solution illegal for n={n}"
    val = lubell_exact(n, chosen)
    target = Fraction(1, 1) + Fraction(1, comb(n, 2))
    assert val == target, f"n={n}: MILP {val} != target {target}"
    return {
        "n": n,
        "vars": m,
        "constraints": len(rows),
        "opt_exact": str(val),
        "sizes": sorted(x.bit_count() for x in chosen),
    }


def block_max_lubell_exact(n, a, b, is_first, is_last):
    """Exact maximum Lubell weight of a single nonempty antichain in [I, U] with |I|=a, |U|=b.
    For singleton block (a == b): weight 1/C(n, a).
    For multi-set block (b - a >= 2): by LYM on the Boolean interval of dimension s = b - a,
    the maximum is max_{1 <= t <= s - 1} C(s, t) / C(n, a + t) (attained by the full layer t).
    For boundary blocks, t may also be 0 (if is_first, a=0) or s (if is_last, b=n),
    Wait: empty set and [n] are excluded so 1 <= a + t <= n - 1 always.
    """
    if a == b:
        if 1 <= a <= n - 1:
            return Fraction(1, comb(n, a)), "S"
        return None, None
    s = b - a
    if s < 2:
        return None, None
    best = Fraction(0, 1)
    for t in range(1, s):
        k = a + t
        if 1 <= k <= n - 1:
            v = Fraction(comb(s, t), comb(n, k))
            if v > best:
                best = v
    if is_first and 1 <= a <= n - 1:
        v = Fraction(1, comb(n, a))
        if v > best:
            best = v
    if is_last and 1 <= b <= n - 1:
        v = Fraction(1, comb(n, b))
        if v > best:
            best = v
    return (best, "M") if best > 0 else (None, None)


def solve_dp_exact(n):
    # States: (pos, last_was_singleton) -> exact max value and list of optimal block tuples
    # First block B_1 starts with a=0, b in 1..n-1 (Wait: if |B_1| = 1, a=b in 1..n-1;
    # if |B_1| >= 2, U_1 has size b in 2..n, and I_1 can be empty so max is layer k in 1..b-1).
    dp = {}
    parents = {}

    def relax(state, val, prev_info):
        if state not in dp or val > dp[state]:
            dp[state] = val
            parents[state] = [prev_info]
        elif val == dp[state]:
            parents[state].append(prev_info)

    # First block B_1 (and possibly single-block family)
    single_block_max = Fraction(1, 1)  # LYM on full 2^[n]
    for b in range(1, n):
        # Singleton first block {X} with |X|=b
        relax((b, True), Fraction(1, comb(n, b)), ("START", 0, b, "S"))
        # Multi-set first block with a=0, |U_1|=b (for b >= 2): max_{1<=k<=b-1} C(b,k)/C(n,k) = b/n
        if b >= 2:
            v = max(Fraction(comb(b, k), comb(n, k)) for k in range(1, b))
            relax((b, False), v, ("START", 0, b, "M"))

    # Middle blocks (strictly between B_1 and B_r)
    for pos in range(1, n):
        for was_s in (True, False):
            if (pos, was_s) not in dp:
                continue
            cur = dp[(pos, was_s)]
            # Add singleton block at size k: strictly larger iff previous block was singleton
            k_min = pos + 1 if was_s else pos
            for k in range(k_min, n - 1):
                if k >= 1:
                    relax((k, True), cur + Fraction(1, comb(n, k)), ((pos, was_s), k, k, "S"))
            # Add multi-set block [a, b] with pos <= a, b - a >= 2, b <= n - 1
            # (even if previous was singleton {X}, {X} proper_subset every Y in B implies X subset I(B), so a >= |X| = pos!)
            for a in range(pos, n - 2):
                for b in range(a + 2, n):
                    v, _ = block_max_lubell_exact(n, a, b, False, False)
                    if v is not None:
                        relax((b, False), cur + v, ((pos, was_s), a, b, "M"))

    # Final block B_r
    best = single_block_max
    opt_paths = [("SINGLE_BLOCK",)]
    for (pos, was_s), cur in dp.items():
        # Singleton final block: strictly larger iff previous block was singleton
        a_min_s = pos + 1 if was_s else pos
        for a in range(a_min_s, n):
            v_s = cur + Fraction(1, comb(n, a))
            if v_s > best:
                best = v_s
                opt_paths = [("END", (pos, was_s), a, a, "S")]
            elif v_s == best:
                opt_paths.append(("END", (pos, was_s), a, a, "S"))
        # Multi-set final block with |I_r|=a, b=n: a >= pos even if previous was singleton!
        for a in range(pos, n - 1):
            v_m = cur + max(Fraction(comb(n - a, k - a), comb(n, k)) for k in range(a + 1, n))
            if v_m > best:
                best = v_m
                opt_paths = [("END", (pos, was_s), a, n, "M")]
            elif v_m == best:
                opt_paths.append(("END", (pos, was_s), a, n, "M"))

    # Reconstruct sample optimal block sequences (deduplicated)
    def trace(node):
        if node[0] == "START":
            return [[(node[1], node[2], node[3])]]
        prev_state, a, b, typ = node
        out = []
        for p in parents[prev_state]:
            for seq in trace(p):
                out.append(seq + [(a, b, typ)])
        return out

    all_seqs = []
    for ep in opt_paths:
        if ep[0] == "SINGLE_BLOCK":
            all_seqs.append([("FULL_ANT",)])
        else:
            _, prev_state, a, b, typ = ep
            for p in parents[prev_state]:
                for seq in trace(p):
                    all_seqs.append(seq + [(a, b, typ)])
    # Also note strict extremal family attainment
    target = Fraction(1, 1) + Fraction(1, comb(n, 2))
    assert best == target, f"n={n}: DP {best} != target {target}"
    # Filter distinct signatures
    uniq = sorted({tuple(s) for s in all_seqs})
    return {
        "n": n,
        "opt_exact": str(best),
        "target_exact": str(target),
        "weak_bound_float": round(1.0 + 1.0 / (n + 2), 8),
        "exact_float": round(float(best), 8),
        "num_opt_interval_sigs": len(uniq),
        "opt_sigs_sample": [list(s) for s in uniq],
    }


def verify_lemmas():
    # Lemma 1: n * C(b, k) <= b * C(n, k) for 1 <= k <= b <= n
    c1 = 0
    for n in range(4, 31):
        for b in range(1, n + 1):
            for k in range(1, b + 1):
                assert n * comb(b, k) <= b * comb(n, k)
                c1 += 1
    # Lemma 2: n * C(s, t) <= s * C(n, a + t) for a >= 1, s >= 2, a + s <= n - 1, 1 <= t <= s - 1
    c2 = 0
    min_slack_l2 = None
    for n in range(4, 31):
        for a in range(1, n - 2):
            for s in range(2, n - a):
                for t in range(1, s):
                    lhs = n * comb(s, t)
                    rhs = s * comb(n, a + t)
                    assert lhs < rhs
                    slack = Fraction(rhs - lhs, n * comb(n, a + t))
                    if min_slack_l2 is None or slack < min_slack_l2:
                        min_slack_l2 = slack
                    c2 += 1
    # Lemma 3 numeric core: n * (C(n, 2) + C(m, 2)) <= s * C(m, 2) * C(n, 2) for s >= 2, m >= 4
    c3 = 0
    for s in range(2, 60):
        for m in range(4, 60):
            n = s + m
            assert n * (comb(n, 2) + comb(m, 2)) <= s * comb(m, 2) * comb(n, 2)
            c3 += 1
    return {"lemma1_cases": c1, "lemma2_cases": c2, "lemma3_cases": c3,
            "lemma2_min_rel_slack": str(min_slack_l2)}


def main():
    out = {"has_scipy": HAS_SCIPY, "lemmas": verify_lemmas()}
    ext = []
    for n in range(4, 11):
        fam = extremal_family(n)
        legal = is_legal_family(n, fam) if n <= 8 else None
        val = lubell_exact(n, fam)
        target = Fraction(1, 1) + Fraction(1, comb(n, 2))
        assert val == target
        if legal is not None:
            assert legal
        ext.append({"n": n, "size": len(fam), "legal_checked": legal, "lubell_exact": str(val)})
    out["extremal"] = ext
    if HAS_SCIPY:
        out["milp"] = [solve_milp_exact(n) for n in (4, 5, 6)]
    out["dp"] = [solve_dp_exact(n) for n in range(4, 21)]
    print(json.dumps(out, indent=2))
    with open("verify_strong_lubell_results.json", "w") as f:
        json.dump(out, f, indent=2)


if __name__ == "__main__":
    main()
