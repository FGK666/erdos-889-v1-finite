# Effective Finiteness of Solutions to $v_l(n) = 1$ for Every Fixed $l \ge 1$ (Erdős Problem #889)

This repository proves unconditionally and effectively that **for every fixed integer $l \ge 1$**, the set $\{n \in \mathbb{N} : v_l(n) = 1\}$ is finite, and equivalently **$v_l(n) \ge 2$ for all sufficiently large $n$**.

> **Prior Work & Attribution Notice ($l = 1$):** The base case $l = 1$ (`Erdos889.erdos_889.variants.v1_eq_1_finite`, registered in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/889.lean)) was **first solved on 28 November 2026** on [Left to Solve](https://lefttosolve.com/p/Erdos889.erdos_889.variants.v1_eq_1_finite) by `@dk8827` with `@ivillar`, `@MrSeizy`, and `@GearoidDC` (`open-math-agents` PR #7470), via a completely elementary Lean 4 proof (using $n + 1 = p^e$, lifting-the-exponent at offset $2$, Pell descents, and Eisenstein integers).  
> **Contribution of this repository:**
> 1. **Generalization to all fixed shifts $l \ge 2$** (`∀ l ≥ 1, {n | v_l l n = 1}.Finite`, hence $v_l(n) \ge 2$ for all sufficiently large $n$), where $n + 1$ is no longer forced to be a prime power (e.g., $n = 1365$ solves $v_2(n) = 1$ with $n + 1 = 2 \cdot 683$) and the $l = 1$ prime-power method does not apply;
> 2. An **independent, short proof** of the $l = 1$ case via minimal omitted-prime radical pinning and Matveev's theorem, together with **explicit effective upper bounds** ($P_2 < 10^{200{,}024}$, $n < \exp(10^{200{,}024})$).

## Mathematical Highlights

- **Problem & Background:** For $n \ge 1$ and $k \ge 0$, $v(n, k)$ counts the prime factors of $n + k$ not dividing any of $n, \dots, n + k - 1$ (equivalently, prime factors $p \mid n + k$ with $p > k$), and $v_l(n) = \max_{k \ge l} v(n, k)$. Erdős and Selfridge (1967) proved $v_0(n) \ge 2$ for $n \ge 17$, conjectured $v_l(n) \to \infty$, and posed the finiteness of $v_1(n) = 1$. In September 2026, Kitamura (`KitaKen1/erdos-889-capital-v1-finite`) solved the capital-$V_1$ variant; in November 2026, `@dk8827` et al. solved the lowercase $l = 1$ case (`v1_eq_1_finite`) elementarily on Left to Solve. Here we give a unified Matveev-based proof covering **every fixed shift $l \ge 1$**.
- **Minimal Omitted-Prime Radical Pinning:** Letting $P_1 < P_2$ be the two smallest primes not dividing $M = \prod_{j=0}^{l-1}(n + j)$ and setting $B_i = P_i - (n \bmod P_i)$, the hypothesis $v_l(n) = 1$ forces $l \le B_i < P_i$, $B_1 \ne B_2$, and pins every prime factor of $X_1 = n + B_1$ and $X_2 = n + B_2$ into a tiny set $S$ of size $m \le (2l + o(1)) \frac{\log P_2}{\log\log P_2}$.
  - *Showcase ($n = 330$, $l = 1$):* $P_1 = 7, P_2 = 13, B_1 = 6, B_2 = 8 \implies X_1 = 336 = 2^4 \cdot 3 \cdot 7$, $X_2 = 338 = 2 \cdot 13^2$, giving $\frac{13^2}{2^3 \cdot 3 \cdot 7} - 1 = \frac{1}{168} < \frac{13}{330}$.
- **Why Matveev Succeeds Where Baker–Wüstholz Fails:** Combining an elementary AM–GM bound on $\prod_{p \in S}\log p$ with Matveev's lower bound for linear forms in logarithms (Bugeaud–Mignotte–Siksek 2006, Theorem 9.4), whose prefactor grows as $30^m = P_2^{o(1)}$ (whereas Baker–Wüstholz's $m^{2m} \approx P_2^{4l}$ fails), forces $\log n \le P_2^{o(1)}$, contradicting Chebyshev's primorial lower bound $\log n \ge (\frac{1}{l} - o(1)) P_2$.
- **Explicit Effective Bounds ($l = 1$):**
  - With Robin (1983, Thm 12) + Rosser–Schoenfeld (1962): $P_2 < 10^{200{,}024}$ and $n < \exp(10^{200{,}024})$.
  - With Chebyshev + elementary prime-threshold splitting alone: $P_2 < 10^{21{,}051{,}525}$ and $n < \exp(10^{21{,}051{,}525})$.

## Lean 4 Formalization Transparency

In [`lean/Erdos889V1Finite.lean`](lean/Erdos889V1Finite.lean), the definitions `Erdos889.v` and `Erdos889.v_l` match `FormalConjectures/ErdosProblems/889.lean` verbatim. Because Matveev's theorem for linear forms in logarithms is not yet in Mathlib, we state its exact published specialization to rational primes (Bugeaud–Mignotte–Siksek 2006, *Annals of Mathematics* **163**, Theorem 9.4, $D = 1$) transparently as an explicit hypothesis `MatveevPrimesBound : Prop`, and prove **100% of the entire reduction with zero `sorry`**:

- `Erdos889Proof.erdos_889_v_l_eq_1_finite : MatveevPrimesBound → ∀ l ≥ 1, {n | Erdos889.v_l l n = 1}.Finite`
- `Erdos889Proof.erdos_889_v1_eq_1_finite : MatveevPrimesBound → {n | Erdos889.v_l 1 n = 1}.Finite`
- `Erdos889Proof.erdos_889_v_l_eventually_ge_two : MatveevPrimesBound → ∀ l ≥ 1, ∀ᶠ n in atTop, (2 : ℕ∞) ≤ Erdos889.v_l l n`

Verified under Lean `v4.33.1` + Mathlib (`0` errors, `0` warnings, `0` `sorry`):
```text
'Erdos889Proof.erdos_889_v_l_eq_1_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos889Proof.erdos_889_v1_eq_1_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos889Proof.erdos_889_v_l_eventually_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repository Structure

| Path | Description |
|---|---|
| [`paper/erdos_889_v_l_finite.pdf`](paper/erdos_889_v_l_finite.pdf) | Full publication-ready PDF manuscript |
| [`paper/erdos_889_v_l_finite.tex`](paper/erdos_889_v_l_finite.tex) | LaTeX source (`amsart`) |
| [`paper/PROOF_ERDOS889_V1_FINITE.md`](paper/PROOF_ERDOS889_V1_FINITE.md) | Self-contained Markdown proof |
| [`lean/Erdos889V1Finite.lean`](lean/Erdos889V1Finite.lean) | Complete sorry-free Lean 4 formalization of the reduction to `MatveevPrimesBound` |
| [`scripts/verify_erdos889.py`](scripts/verify_erdos889.py) | Exhaustive verification up to $10^7$ ($l=1$) and $2 \times 10^5$ ($l=2,3,4$) + explicit bound checks |
| [`scripts/verification_results.json`](scripts/verification_results.json) | Reproducible JSON output from `verify_erdos889.py` |

## Reproducing Computational Verification

```bash
python scripts/verify_erdos889.py
```

## AI Usage Disclosure

Mathematical exploration, Lean 4 formalization, Python verification scripts, and manuscript preparation were developed with AI assistance.
