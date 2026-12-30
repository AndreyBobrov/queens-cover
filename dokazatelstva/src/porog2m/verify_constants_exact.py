"""High-precision (50-digit Decimal) exact verification of all analytic constants for:
  - Lemma 3.2(1) at n >= 60,001
  - Lemma 16' (all g_{i',j'} >= 0, G_tot <= 2*d^2 + 2*d, no-empty for d^2 < k - 1, coupled e_A + e_B)
  - Lemma 17' (Sharper overflow Psi_2 and Psi_1 at k >= 15,000 and k >= 250,000)
"""
from decimal import Decimal, getcontext
import math

getcontext().prec = 50
D = Decimal

def verify_lemma32(n_min):
    n = D(n_min)
    kappa = D('0.004')
    eps1 = D('0.016') + D(8) / n
    vbar = D(1) - D(7) / n - kappa
    chi_f = D(14) / n + kappa
    E_A2 = D('0.5') * (D(1) + D(2) * (chi_f ** 4))
    sqrt_EA2 = E_A2.sqrt()
    c_D = D(1) - D('0.002') - D(13) / n
    lhs = vbar * vbar * c_D - sqrt_EA2
    assert lhs > 0
    h1 = (D(2) * (D(1) + D(1) / n) / lhs) * eps1
    b1 = D(2) * vbar - D(8) * h1
    assert b1 > D(1)
    h2 = eps1 / b1
    b2 = D(2) * vbar - D(8) * h2
    mult = D(8) / b2
    print(f"[Lemma 3.2(1) at n>={n_min}] eps1={eps1:.8f}, 2v-8h2={b2:.8f}, mult={mult:.8f} < 4.31? {mult < D('4.31')}")
    assert mult < D('4.31')

def verify_lemma16_and_17(k_min, lam2, beta2, C2_d, C2_p, C2_0, lam1, beta1, C1_d, C1_p, C1_0):
    k = D(k_min)
    n = D(4) * k + D(1)
    d_max = D('0.002') * n
    # 1. Check initial porog7 Lemma 16 constants at n >= 60,001:
    eta0_max = D('4.31') * (d_max + D(1)) / n
    assert eta0_max < D('0.0087')
    N0_min = D(2) * k / d_max
    assert N0_min > D('249.99')
    # Initial a1_0(d) = 2 + (eta0*N0 + 2/d)/(1 - eta0). Since eta0*N0 = 4.31*(d+1)/n * 2k/d <= 2.155*(1 + 1/d):
    a1_0_max = D(2) + (D('2.155') * D('1.5') + D(1)) / (D(1) - eta0_max)
    assert a1_0_max < D('4.18') + D('4.2') / D(2)
    a2_0_max = D('6.4') + D('8.4') / D(2)
    min_g = N0_min + D(2) - a1_0_max - D(2) * a2_0_max
    print(f"\n[k>={k_min}, n>={int(n)}] Claim 1: min g_{{i',j'}} >= {min_g:.4f} > 0!")
    assert min_g > D(200)

    # 2. Claim 3a: e_A, e_B <= (d^2 + d)/(k - 1 + d) < (d^2 + d)/(k - 1).
    #    For d^2 < k - 1, d^2 + d < k - 1 + d => e_A = e_B = 0!
    #    Thus general case ONLY occurs for d >= ceil(sqrt(k - 1)) >= floor(sqrt(k - 1))!
    d_gen_min = D(math.isqrt(k_min - 1))
    assert d_gen_min * d_gen_min <= k - 1
    eta1_max = (d_max + D(1)) / (k - D(1))  # max e_A/d and e_B/d

    # 3. Claim 3b: Bootstrap e_A + e_B <= (2*d^2 + 2*d) / (denom * k)!
    #    Exact bound on a1_max:
    #      e_B * N0 / d <= (d + 1)/(k - 1) * (2k/d) = 2*(k/(k-1))*(1 + 1/d) <= 2*(k/(k-1))*(1 + 1/d_gen_min)
    E1_raw = D(2) * (k / (k - D(1))) * (D(1) + D(1) / d_gen_min)
    a1_max = D(2) + (E1_raw + D(2) / d_gen_min) / (D(1) - eta1_max)

    #    Exact bootstrap on a2_max (start from a2_0_max = 6.4 + 8.4/d_gen_min, valid for d >= d_gen_min):
    a2_cur = D('6.4') + D('8.4') / d_gen_min
    d_over_k = d_max / k  # = 0.008 + 0.002/k
    for it in range(5):
        # Overlap sum <= 2*min(eA,eB) * [ max(eA,eB)*(N0 + 1) + d*a2_cur + 1 ]
        #   max(eA,eB)*(N0 + 1) = (max(eA,eB)/d) * (2k + d) <= eta1_max * (2 + d_over_k) * k
        #   d*a2_cur + 1 <= (d_over_k * a2_cur + 1/k) * k
        #   And 2*min(eA,eB) <= (eA + eB)!
        #   So overlap <= (eA + eB) * [ eta1_max*(2 + d_over_k) + d_over_k*a2_cur + 1/k ] * k!
        #   And main term >= (eA + eB)*(2k - 2 + 2d) > (eA + eB)*(2k - 2)!
        #   Check factor of 2!! WAIT A SECOND:
        #     For fixed i' not in P: sum_{j' not in Q} (|S| + |D| + 2)
        #       <= 2 * (e_B * N0 + d * a2_cur + 1) + 2 * e_B = 2 * [e_B*(N0 + 1) + d*a2_cur + 1].
        #     Summing over e_A values of i' gives:
        #       <= 2 * e_A * [e_B*(N0 + 1) + d*a2_cur + 1].
        #     Since min(e_A, e_B) <= 0.5*(e_A + e_B), WLOG e_A <= e_B:
        #       2 * e_A <= (e_A + e_B)!!
        #     SO THE FACTOR OF 2 AND 0.5 CANCEL TO 1.0!!
        sub_coeff = eta1_max * (D(2) + d_over_k) + d_over_k * a2_cur + D(1) / k
        denom = D(2) - D(2) / k - sub_coeff
        # Now e_A + e_B <= (2*d^2 + 2*d) / (denom * k)!
        # Check a2_new: |D_l| >= N0 - 2 - 4/d - (e_A + e_B)*(N0 + a1_max)/d
        #   (e_A + e_B)*N0/d <= (2/denom)*((d+1)/k)*(2k/d) = (4/denom)*(1 + 1/d)
        #   (e_A + e_B)*a1_max/d <= (2/denom)*((d+1)/k)*a1_max <= (2/denom)*eta1_max*a1_max
        a2_new = D(2) + D(4) / d_gen_min + (D(4) / denom) * (D(1) + D(1) / d_gen_min) + (D(2) / denom) * eta1_max * a1_max
        assert a2_new <= a2_cur
        a2_cur = a2_new

    a2_max = a2_cur
    print(f"  Lemma 16' (d >= {d_gen_min}): denom={denom:.6f}, a1_max={a1_max:.6f}, a2_max={a2_max:.6f}")

    # 4. Verify General Lemma 17' (d >= sqrt(k-1), d <= 0.002*n) at ALL vertices of (vA, vB) polytope!
    #    Recall:
    #      a1_A = 2 + (e_B*N0/d + 2/d)/(1 - e_B/d) <= base1 + vB, where vB = (e_B*N0/d)/(1 - eta1_max)
    #      a1_B = 2 + (e_A*N0/d + 2/d)/(1 - e_A/d) <= base1 + vA, where vA = (e_A*N0/d)/(1 - eta1_max)
    #    Constraints on (vA, vB):
    #      0 <= vA <= E1,  0 <= vB <= E1,  vA + vB <= Esum!
    base1 = D(2) + (D(2) / d_gen_min) / (D(1) - eta1_max)
    E1 = E1_raw / (D(1) - eta1_max)
    Esum = (D(4) / denom) * (D(1) + D(1) / d_gen_min) / (D(1) - eta1_max)
    assert E1 <= Esum <= D(2) * E1
    verts = [(D(0), D(0)), (E1, D(0)), (D(0), E1), (E1, Esum - E1), (Esum - E1, E1)]
    # Note on Branch 1: f(vA, vB) = (base1 + vA)*(0.5 + (base1 + 1.5 + vB)/(N0_min - 1)).
    # Strictly increasing in vB, so max on upper boundary vB = min(E1, Esum - vA).
    # On vA in [0, Esum - E1], vB = E1 => strictly increasing in vA.
    # On vA in [Esum - E1, E1], vB = Esum - vA => f'(vA) = 0.5 + (1.5 + Esum - 2*vA)/(N0_min - 1)
    #   >= 0.5 + (1.5 + Esum - 2*E1)/(N0_min - 1) > 0.48 > 0!
    # Therefore max of f(vA, vB) over the ENTIRE polytope is provably attained at the vertex (E1, Esum - E1)!
    min_fprime = D('0.5') + (D('1.5') + Esum - D(2) * E1) / (N0_min - D(1))
    assert min_fprime > D('0.45')
    kap1 = lam1 / (lam1 - D(1))
    max_c1d = max_c1p = max_c10 = D(0)
    for vA, vB in verts:
        a1A = base1 + vB
        a1B = base1 + vA
        m1_v = D('0.5') + (a1A + D('1.5')) / (N0_min - D(1))
        # Branch 1 (q <= lam1 * q0):
        b1_d = lam1 * a1B * m1_v
        b1_p = lam1 * m1_v
        b1_0 = D(0)
        # Branch 2 (lam1*q0 < q <= beta1*d):
        b2_d = D('4.5') * beta1 + (D('1.5') + kap1) * a2_max + kap1 * (a1A + D('1.5') * a1B)
        b2_p = D('1.5') * kap1
        b2_0 = D('1.5') + kap1
        # Branch 3 (max(lam1*q0, beta1*d) < q <= d): convex in q, check q = beta1*d and q = d!
        b3a_d = (D('2.5') + D('0.5') * a1A) * beta1 + (D(2) * kap1 / beta1) + D('0.5') * a2_max + D('0.5') * kap1 * a1B
        b3b_d = (D('2.5') + D('0.5') * a1A) * D(1)  + (D(2) * kap1)         + D('0.5') * a2_max + D('0.5') * kap1 * a1B
        b3_p = D('1.5') * kap1
        b3_0 = D('0.5') + D(2) * kap1 / beta1
        max_c1d = max(max_c1d, b1_d, b2_d, b3a_d, b3b_d)
        max_c1p = max(max_c1p, b1_p, b2_p, b3_p)
        max_c10 = max(max_c10, b1_0, b2_0, b3_0)
    print(f"  General Psi_1 (lam={lam1}, beta={beta1}): exact <= {max_c1d:.6f}*d + {max_c1p:.6f}*p + {max_c10:.6f}")
    print(f"    Claimed: {C1_d}*d + {C1_p}*p + {C1_0} -> OK? {max_c1d <= C1_d and max_c1p <= C1_p and max_c10 <= C1_0}")
    assert max_c1d <= C1_d and max_c1p <= C1_p and max_c10 <= C1_0

    # 5. Verify No-Empty Lemma 17' (1 <= d < sqrt(k - 1)):
    #    a1 = 2 + 2/d (d*a1 = 2d + 2), a2 = 2 + 4/d (d*a2 + 1 = 2d + 5)
    #    For d in [1, sqrt(k-1)], (a1 + 1.5)/(N0 - 1) = (3.5*d + 2)/(2k - d) is strictly increasing in d!
    d_no_max = (k - D(1)).sqrt()
    M1_no = D('0.5') + (D('3.5') * d_no_max + D(2)) / (D(2) * k - d_no_max)
    kap2 = lam2 / (lam2 - D(1))
    # Branch 1:
    n1_d = lam2 * D(2) * M1_no
    n1_p = lam2 * M1_no
    n1_0 = lam2 * D(2) * M1_no
    # Branch 2:
    n2_d = D('4.5') * beta2 + (D('1.5') + kap2) * D(2) + D('2.5') * kap2 * D(2)
    n2_p = D('1.5') * kap2
    n2_0 = (D('1.5') + kap2) * D(5) + D('2.5') * kap2 * D(2)
    # Branch 3 (using 0.5*q*a1 = q*(1 + 1/d) <= q + 1):
    n3a_d = D('3.5') * beta2 + (D(2) * kap2 / beta2) + D(1) + kap2
    n3b_d = D('3.5') * D(1)  + (D(2) * kap2)         + D(1) + kap2
    n3_p = D('1.5') * kap2
    n3_0 = D(1) + D('2.5') + kap2 + (D(2) * kap2 / beta2)
    max_c2d = max(n1_d, n2_d, n3a_d, n3b_d)
    max_c2p = max(n1_p, n2_p, n3_p)
    max_c20 = max(n1_0, n2_0, n3_0)
    print(f"  NoEmpty Psi_2 (lam={lam2}, beta={beta2}): exact <= {max_c2d:.6f}*d + {max_c2p:.6f}*p + {max_c20:.6f}")
    print(f"    Claimed: {C2_d}*d + {C2_p}*p + {C2_0} -> OK? {max_c2d <= C2_d and max_c2p <= C2_p and max_c20 <= C2_0}")
    assert max_c2d <= C2_d and max_c2p <= C2_p and max_c20 <= C2_0
    assert C2_d <= C1_d and C2_p <= C1_p and C2_0 <= C1_0

verify_lemma32(60001)
verify_lemma16_and_17(15000,  D('11.4'), D('0.25'), D('11.80'), D('5.87'), D('19'), D('9.8'), D('0.15'), D('20.55'), D('5.87'), D('19'))
verify_lemma16_and_17(250000, D('11.7'), D('0.25'), D('11.79'), D('5.90'), D('19'), D('9.8'), D('0.15'), D('20.39'), D('5.90'), D('19'))
print("\nALL EXACT 50-DIGIT CONSTANT VERIFICATIONS PASSED!")
