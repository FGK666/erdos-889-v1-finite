#!/usr/bin/env python3
"""
Computational verification suite for Erdős Problem #889 (v_l(n) = 1 finiteness).

Verifies:
  1. Exhaustive classification of all solutions to v_1(n) = 1 for 1 <= n <= 10,000,000.
  2. Exhaustive classification of all solutions to v_l(n) = 1 for l in {2, 3, 4}, 1 <= n <= 200,000.
  3. Structural lemma checks (P_1 > l, l <= B_i < P_i, B_1 != B_2, radical pinning of X_1, X_2,
     and |X_2/X_1 - 1| < P_2/n) across every discovered exception.
  4. Explicit effective Matveev crossover bounds for l = 1 (both Robin Thm 12 + Rosser-Schoenfeld
     and 100% elementary Chebyshev + prime-threshold splitting).
"""

import math
import json
import os
import time


def sieve_spf(limit: int):
    spf = list(range(limit + 1))
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def distinct_primes(x: int, spf) -> set:
    res = set()
    while x > 1:
        p = spf[x]
        res.add(p)
        while x % p == 0:
            x //= p
    return res


def v_nk(n: int, k: int, spf) -> int:
    """Number of distinct prime factors of n + k strictly greater than k."""
    x = n + k
    cnt = 0
    while x > 1:
        p = spf[x]
        if p > k:
            cnt += 1
        while x % p == 0:
            x //= p
    return cnt


def is_vl_eq_1(n: int, l: int, spf) -> bool:
    """
    Exact decision procedure for v_l(n) = 1 when n >= 1.
    Proof of cutoff: if k >= 1 and two distinct primes p, q > k divide n + k,
    then (k + 1)(k + 2) <= p * q <= n + k, hence k^2 + 2k + 2 <= n, so k < sqrt(n).
    Moreover, for any n >= 1, choosing any prime p > max(n, l) yields k = p - n >= l
    with p | n + k and p > k, so v_l(n) >= 1 always holds for n >= 1.
    """
    if n == 0:
        return False
    kmax = math.isqrt(n)
    for k in range(l, kmax + 1):
        if v_nk(n, k, spf) >= 2:
            return False
    return True


def verify_lemmas_on_solution(n: int, l: int, primes_small, spf):
    M = 1
    for j in range(l):
        M *= (n + j)
    missing = []
    for p in primes_small:
        if M % p != 0:
            missing.append(p)
            if len(missing) == 2:
                break
    P1, P2 = missing
    assert P1 > l and P2 > P1, f"P1 > l failed for (n={n}, l={l})"
    B1 = P1 - (n % P1)
    B2 = P2 - (n % P2)
    assert l <= B1 < P1 and l <= B2 < P2, f"B_i bounds failed for (n={n}, l={l})"
    assert B1 != B2, f"B1 != B2 failed for (n={n}, l={l})"
    X1, X2 = n + B1, n + B2
    assert X1 % P1 == 0 and X2 % P2 == 0
    S1 = {P1}
    S2 = {P1, P2}
    for j in range(l):
        S1 |= distinct_primes(B1 - j, spf)
        S2 |= distinct_primes(B2 - j, spf)
    assert distinct_primes(X1, spf).issubset(S1), f"X1 radical pinning failed for (n={n}, l={l})"
    assert distinct_primes(X2, spf).issubset(S2), f"X2 radical pinning failed for (n={n}, l={l})"
    lam_abs = abs(X2 / X1 - 1.0)
    assert 0.0 < lam_abs < P2 / n, f"|Lambda| < P2/n failed for (n={n}, l={l})"
    return P1, P2, B1, B2, X1, X2


def compute_explicit_bound_l1(omega_fn, theta_coeff: float, max_exp10: int = 100_000_000):
    """Find smallest integer k such that P_2 >= 10^k triggers a Matveev contradiction."""
    def contradicts(k: int) -> bool:
        L = k * math.log(10.0)
        r = omega_fn(L)
        if r <= 0 or r > L / math.e:
            return False
        m = 2.0 + 2.0 * r
        logM = (math.log(1.4) + (m + 3.0) * math.log(30.0) + 4.5 * math.log(m)
                + 2.0 * math.log(L) + 2.0 * r * math.log(L / r))
        # Rigorous lower bound on log(theta_coeff * P_2 - 2 * L) and upper bound on log(1 + log(3 * theta_coeff * P_2))
        log_lhs = L + math.log(theta_coeff) - 1e-9
        log_rhs = logM + math.log(1.0 + math.log(3.0 * theta_coeff) + L)
        return log_lhs > log_rhs

    hi = 1000
    while not contradicts(hi):
        hi *= 2
        assert hi <= max_exp10
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if contradicts(mid):
            hi = mid
        else:
            lo = mid + 1
    L = lo * math.log(10.0)
    r = omega_fn(L)
    m = 2.0 + 2.0 * r
    logM = (math.log(1.4) + (m + 3.0) * math.log(30.0) + 4.5 * math.log(m)
            + 2.0 * math.log(L) + 2.0 * r * math.log(L / r))
    log_lhs = L + math.log(theta_coeff)
    log_rhs = logM + math.log(1.0 + math.log(3.0 * theta_coeff) + L)
    return {
        "exp10_P2": lo,
        "L": round(L, 3),
        "r_max": round(r, 2),
        "m_max": round(m, 2),
        "logM": round(logM, 3),
        "log_rhs": round(log_rhs, 3),
        "log_lhs": round(log_lhs, 3),
        "margin": round(log_lhs - log_rhs, 4),
    }


def main():
    t0 = time.time()
    N1 = 10_000_000
    LIMIT = N1 + math.isqrt(N1) + 200
    print(f"[1/4] Sieving smallest prime factors up to {LIMIT:,}...")
    spf = sieve_spf(LIMIT)
    primes_small = [p for p in range(2, 100_000) if spf[p] == p]

    # Exact search for l = 1 up to 10,000,000 using necessary condition n + 1 = prime power
    print(f"[2/4] Exhaustive verification of v_1(n) = 1 for 1 <= n <= {N1:,}...")
    prime_powers = []
    for p in range(2, N1 + 2):
        if spf[p] == p:
            val = p
            while val <= N1 + 1:
                prime_powers.append(val)
                val *= p
    prime_powers.sort()

    sols_l1 = []
    for pp in prime_powers:
        n = pp - 1
        if n >= 1 and is_vl_eq_1(n, 1, spf):
            sols_l1.append(n)

    expected_l1 = [1, 2, 3, 4, 6, 7, 8, 10, 12, 15, 16, 18, 22, 24, 26, 30,
                   36, 42, 46, 48, 60, 70, 78, 80, 96, 120, 190, 222, 330]
    assert sols_l1 == expected_l1, f"Mismatch: {sols_l1}"
    for n in sols_l1:
        verify_lemmas_on_solution(n, 1, primes_small, spf)
    print(f"  PASS: Exact 29 exceptions up to {N1:,}: {sols_l1}")
    ex330 = verify_lemmas_on_solution(330, 1, primes_small, spf)
    print(f"  Showcase n=330: P1={ex330[0]}, P2={ex330[1]}, B1={ex330[2]}, B2={ex330[3]}, "
          f"X1={ex330[4]}, X2={ex330[5]}, X2/X1 - 1 = {(ex330[5]-ex330[4])}/{ex330[4]} = 1/168")

    # Exact search for l = 2, 3, 4 up to 200,000
    print("[3/4] Exhaustive verification of v_l(n) = 1 for l in {2, 3, 4}, 1 <= n <= 200,000...")
    summary_l = {}
    for l in [2, 3, 4]:
        sols = []
        for n in range(1, 200_001):
            if v_nk(n, l, spf) >= 2:
                continue
            if is_vl_eq_1(n, l, spf):
                sols.append(n)
                verify_lemmas_on_solution(n, l, primes_small, spf)
        summary_l[str(l)] = {"count_up_to_200000": len(sols), "largest": sols[-1], "top10": sols[-10:]}
        print(f"  l={l}: {len(sols)} solutions up to 200,000; largest = {sols[-1]} (ALL lemmas PASS)")

    # Explicit effective Matveev crossover bounds for l = 1
    print("[4/4] Computing explicit effective Matveev crossover bounds for l = 1...")
    bound_robin = compute_explicit_bound_l1(
        lambda L: L / math.log(L) + 1.45743 * L / (math.log(L) ** 2),
        theta_coeff=0.99,
    )
    bound_elem = compute_explicit_bound_l1(
        lambda L: (int(L / (math.log(L) ** 2)) / 2.0 + 1.0) + L / math.log(max(3, int(L / (math.log(L) ** 2)))),
        theta_coeff=0.693,
    )
    print("  Robin (1983, Thm 12) + Rosser-Schoenfeld (theta > 0.99 x):")
    print(f"    P_2 < 10^{bound_robin['exp10_P2']:,}, n < exp(10^{bound_robin['exp10_P2']:,})  (margin = {bound_robin['margin']})")
    print("  100% Elementary prime-threshold split + Chebyshev (theta > 0.693 x):")
    print(f"    P_2 < 10^{bound_elem['exp10_P2']:,}, n < exp(10^{bound_elem['exp10_P2']:,})  (margin = {bound_elem['margin']})")

    out = {
        "l1_search_limit": N1,
        "l1_solutions": sols_l1,
        "l1_count": len(sols_l1),
        "higher_l_up_to_200000": summary_l,
        "explicit_bound_l1_robin_rosser_schoenfeld": bound_robin,
        "explicit_bound_l1_elementary_chebyshev": bound_elem,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "verification_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"\nALL CHECKS PASSED in {out['elapsed_seconds']}s! Saved {out_path}")


if __name__ == "__main__":
    main()
