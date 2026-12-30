"""Verification of Sharpened Lemma 14 (T=34), New Lemma 15 (with holes), and Theorem K' (k >= 15000)."""
import itertools, math

def verify_all_hole_configs(T=34):
    # Check EVERY subset H of {1..T} of size h <= 4!
    pairs = [(1, 2), (3, 6), (4, 8), (5, 10), (7, 14)]
    worst_total = 0
    worst_case = None
    worst_by_he = {}
    for h in range(5):
        Lam = 8 - 2 * h
        # Only holes in 1..22 can possibly affect e <= 7 and i, j <= 20; check 1..22 exhaustively!
        for holes in itertools.combinations(range(1, 23), h):
            H = set(holes)
            R = set(range(1, T + 1)) - H
            # Choose smallest intact pair (e, 2e)
            e = None
            for a, b in pairs:
                if a in R and b in R:
                    e = a
                    break
            assert e is not None, f"No intact pair for holes={holes}"
            if e == 1:
                per_int = T
                max_ij = 2
            else:
                ML = 0
                MR = 0
                max_ij = 0
                for t in range(1, e):
                    # smallest i in R with i % e == t
                    i = min(x for x in R if x % e == t)
                    # smallest j in R with j % e == (e - t) % e
                    j = min(x for x in R if x % e == (e - t) % e)
                    assert (i + j) % e == 0
                    m = (i + j) // e
                    ML = max(ML, j + m * e)
                    MR = max(MR, i + max(m + 1, 3) * e)
                    max_ij = max(max_ij, i, j)
                assert max_ij <= T, f"max_ij={max_ij} > T={T} for holes={holes}, e={e}"
                per_int = ML + MR + T + 2 * e - 2
            total = (Lam + 1) * per_int + Lam
            key = (h, e)
            if key not in worst_by_he or total > worst_by_he[key][0]:
                worst_by_he[key] = (total, per_int, max_ij, holes)
            if total > worst_total:
                worst_total = total
                worst_case = (h, Lam, e, per_int, max_ij, holes)
    print(f"=== Exhaustive check over all <=4 holes in 1..22 (T={T}) ===")
    for (h, e), val in sorted(worst_by_he.items()):
        print(f"  h={h}, e={e}: total_empty <= {val[0]:4d} (per_int={val[1]:3d}, max_ij={val[2]:2d}, ex={val[3]})")
    print(f"OVERALL MAX empty in [0, W]: {worst_total} (case={worst_case})")
    return worst_total

def check_lemma11(k, E):
    if E > k - 20:
        return False, 0.0
    rho = k - E - 7
    A = (4.0 / 3.0) * (rho + 0.5) ** 3
    q1 = A + (2 * E + 28) * (k + 2) ** 2 + 2 * E * (3 * k + E + 9) ** 2 + 8 * (5 * k) ** 2
    q2 = A + (4 * E + 32) * (2 * k + E + 11) ** 2 + 8 * (6 * k + 1) ** 2
    lhs = (2 * k - 2) * (2 * k - 3) * (2 * k - 4) / 3.0
    return max(q1, q2) < lhs, max(q1, q2) / lhs

if __name__ == "__main__":
    M_emp = verify_all_hole_configs(34)
    E_max = 2 * M_emp + 7  # A: <= M_emp, B: <= M_emp + 4 + 3 = M_emp + 7
    print(f"\nMax E in Theorem K' (no-gap branch): {M_emp} + {M_emp + 7} = {E_max}")
    # Find exact minimum k where Lemma 11 holds for E = E_max
    k_min = None
    for k in range(10000, 30000):
        ok, ratio = check_lemma11(k, E_max)
        if ok:
            k_min = k
            print(f"Exact min k for Lemma 11 with E={E_max}: k={k} (n={4*k+1}), ratio={ratio:.6f}")
            break
    for k in [k_min, 15000, 20000, 100000, 1000000, 10**9]:
        ok, ratio = check_lemma11(k, E_max)
        print(f"  k={k:10d}: ok={ok}, ratio={ratio:.6f}")

    # Exact cubic polynomial Taylor check at k0 = 15000 for P1(k) = 3*(lhs - q1) and P2(k) = 3*(lhs - q2)
    # Using exact fractions / integers (multiply by 24 to clear all denominators!)
    from fractions import Fraction
    E = Fraction(E_max)
    def P1(k):
        k = Fraction(k)
        rho = k - E - 7
        lhs = (2*k - 2)*(2*k - 3)*(2*k - 4) / 3
        q1 = Fraction(4, 3)*(rho + Fraction(1, 2))**3 + (2*E + 28)*(k + 2)**2 + 2*E*(3*k + E + 9)**2 + 8*(5*k)**2
        return lhs - q1
    def P2(k):
        k = Fraction(k)
        rho = k - E - 7
        lhs = (2*k - 2)*(2*k - 3)*(2*k - 4) / 3
        q2 = Fraction(4, 3)*(rho + Fraction(1, 2))**3 + (4*E + 32)*(2*k + E + 11)**2 + 8*(6*k + 1)**2
        return lhs - q2
    # Recover exact coefficients of cubic f(k0 + t) = c0 + c1*t + c2*t^2 + c3*t^3
    k0 = 15000
    for name, fn in [("lhs - q1", P1), ("lhs - q2", P2)]:
        y0, y1, y2, y3 = fn(k0), fn(k0+1), fn(k0+2), fn(k0+3)
        d1 = y1 - y0
        d2 = (y2 - y1) - d1
        d3 = ((y3 - y2) - (y2 - y1)) - d2
        # Newton forward -> monomial in t: y0 + d1*t + d2*t(t-1)/2 + d3*t(t-1)(t-2)/6
        c0 = y0
        c1 = d1 - d2/2 + d3/3
        c2 = d2/2 - d3/2
        c3 = d3/6
        assert c0 > 0 and c1 > 0 and c2 > 0 and c3 > 0, (name, c0, c1, c2, c3)
        print(f"Exact Taylor at k0={k0} for {name}: c0={float(c0):.3e}, c1={float(c1):.3e}, c2={float(c2):.3e}, c3={float(c3):.3f} (ALL > 0!)")
