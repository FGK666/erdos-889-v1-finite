import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Finiteness of Solutions to `v_l(n) = 1` (Erdős Problem #889)

This file formalizes the complete proof — modulo Matveev's lower bound for linear forms
in logarithms of rational primes (`MatveevPrimesBound`, Bugeaud–Mignotte–Siksek 2006,
Theorem 9.4) — of the open Erdős–Selfridge (1967) problem
`Erdos889.erdos_889.variants.v1_eq_1_finite`, together with its generalization to every
fixed integer `l ≥ 1`:

  `∀ l ≥ 1, {n : ℕ | Erdos889.v_l l n = 1}.Finite`.

All definitions in `namespace Erdos889` match `FormalConjectures/ErdosProblems/889.lean`
character-for-character. Every step of the reduction — combinatorial equivalence, minimal
omitted primes `P₁ < P₂`, Chebyshev primorial lower bound, radical pinning of `n + B₁`
and `n + B₂`, elementary prime-divisor splitting, AM–GM height-product bound, Matveev
comparison, and uniform finiteness — is machine-verified with zero `sorry`.
-/

open Finset Nat Filter Topology
open scoped Chebyshev

namespace Erdos889

/--
$v(n,k)$ counts the prime factors of $n+k$ which do not divide $n+i$
for all $0 \le i < k$.
(Exact definition from `FormalConjectures/ErdosProblems/889.lean`.)
-/
def v (n k : ℕ) : ℕ :=
  ((n + k).primeFactors.filter (fun p =>
    ∀ i ∈ range k, ¬ p ∣ n + i)).card

/--
$v_l(n)$ is the supremum of $v(n,k)$ for all $k \ge l$.
(Exact definition from `FormalConjectures/ErdosProblems/889.lean`.)
-/
noncomputable def v_l (l n : ℕ) : ℕ∞ :=
  ⨆ k ≥ l, (v n k : ℕ∞)

end Erdos889

namespace Erdos889Proof

/--
**Matveev's Theorem (2000, Corollary 2.3)** in the real form of Bugeaud, Mignotte, and Siksek
(*Annals of Mathematics* **163** (2006), Theorem 9.4), specialized to positive rational primes
(`L = ℚ ⊂ ℝ`, degree `D = 1`, modified heights `A_p = log p ≥ log 2 > 0.16`).
-/
def MatveevPrimesBound : Prop :=
  ∀ (S : Finset ℕ) (b : ℕ → ℤ) (B : ℝ),
    S.Nonempty →
    (∀ p ∈ S, Nat.Prime p) →
    (∀ p ∈ S, (|b p| : ℝ) ≤ B) →
    1 ≤ B →
    (∏ p ∈ S, (p : ℝ) ^ (b p)) ≠ 1 →
    Real.log |(∏ p ∈ S, (p : ℝ) ^ (b p)) - 1| >
      -(1.4 : ℝ) * (30 : ℝ) ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) *
        (1 + Real.log B) * (∏ p ∈ S, Real.log (p : ℝ))

/-! ### Step 1: Equivalent characterization of `v(n, k)` -/

lemma no_earlier_dvd_iff_gt {n k p : ℕ} (hp : p.Prime) (hdvd : p ∣ n + k) :
    (∀ i ∈ range k, ¬ p ∣ n + i) ↔ k < p := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have hlt : k - p < k := Nat.sub_lt (lt_of_lt_of_le hp.pos hle) hp.pos
    have hmem : k - p ∈ range k := mem_range.mpr hlt
    have hadd : n + (k - p) + p = n + k := by omega
    have hdiv : p ∣ n + (k - p) := by
      have : p ∣ n + (k - p) + p := by rwa [hadd]
      exact (Nat.dvd_add_left (dvd_refl p)).mp this
    exact h (k - p) hmem hdiv
  · intro hgt i hi hdiv
    rw [mem_range] at hi
    have hadd : n + i + (k - i) = n + k := by omega
    have hsub : p ∣ k - i := by
      have : p ∣ n + i + (k - i) := by rwa [hadd]
      exact (Nat.dvd_add_right hdiv).mp this
    have hpos : 0 < k - i := by omega
    have hle : p ≤ k - i := Nat.le_of_dvd hpos hsub
    omega

lemma v_eq_card_primeFactors_gt (n k : ℕ) :
    Erdos889.v n k = ((n + k).primeFactors.filter (fun p => k < p)).card := by
  unfold Erdos889.v
  congr 1
  ext p
  simp only [mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, hdvd, hne⟩, hno⟩
    exact ⟨⟨hp, hdvd, hne⟩, (no_earlier_dvd_iff_gt hp hdvd).mp hno⟩
  · rintro ⟨⟨hp, hdvd, hne⟩, hgt⟩
    exact ⟨⟨hp, hdvd, hne⟩, (no_earlier_dvd_iff_gt hp hdvd).mpr hgt⟩

lemma v_le_one_of_v_l_eq_one {l n k : ℕ} (hv : Erdos889.v_l l n = 1) (hk : l ≤ k) :
    Erdos889.v n k ≤ 1 := by
  have hle : (Erdos889.v n k : ℕ∞) ≤ Erdos889.v_l l n := by
    unfold Erdos889.v_l
    exact le_iSup₂_of_le k hk le_rfl
  rw [hv] at hle
  exact_mod_cast hle

lemma v_l_zero (l : ℕ) (hl : 1 ≤ l) : Erdos889.v_l l 0 = 0 := by
  unfold Erdos889.v_l
  refine le_antisymm ?_ _root_.zero_le
  refine iSup₂_le fun k hk => ?_
  have hv0 : Erdos889.v 0 k = 0 := by
    unfold Erdos889.v
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _
    push Not
    exact ⟨0, mem_range.mpr (by omega), by simp⟩
  simp [hv0]

/-! ### Step 2: Two smallest primes not dividing `M = ∏_{j < l} (n + j)` -/

lemma exists_prime_not_dvd (M : ℕ) (hM : M ≠ 0) : ∃ p, p.Prime ∧ ¬ p ∣ M := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (M + 1)
  refine ⟨p, hp, fun hdvd => ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  omega

lemma exists_prime_gt_not_dvd (M P₁ : ℕ) (hM : M ≠ 0) : ∃ p, p.Prime ∧ P₁ < p ∧ ¬ p ∣ M := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max M P₁ + 1)
  refine ⟨p, hp, by omega, fun hdvd => ?_⟩
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  omega

lemma exists_two_least_nondiv_primes (M : ℕ) (hM : M ≠ 0) :
    ∃ P₁ P₂ : ℕ, P₁.Prime ∧ P₂.Prime ∧ P₁ < P₂ ∧ ¬ P₁ ∣ M ∧ ¬ P₂ ∣ M ∧
      (∀ q, q.Prime → q < P₁ → q ∣ M) ∧
      (∀ q, q.Prime → q < P₂ → q ≠ P₁ → q ∣ M) := by
  classical
  have h1 := exists_prime_not_dvd M hM
  let P₁ := Nat.find h1
  have hP₁ : P₁.Prime ∧ ¬ P₁ ∣ M := Nat.find_spec h1
  have hP₁_min : ∀ q, q.Prime → q < P₁ → q ∣ M := by
    intro q hq hlt
    by_contra hndvd
    exact Nat.find_min h1 hlt ⟨hq, hndvd⟩
  have h2 := exists_prime_gt_not_dvd M P₁ hM
  let P₂ := Nat.find h2
  have hP₂ : P₂.Prime ∧ P₁ < P₂ ∧ ¬ P₂ ∣ M := Nat.find_spec h2
  have hP₂_min : ∀ q, q.Prime → q < P₂ → q ≠ P₁ → q ∣ M := by
    intro q hq hlt hne
    rcases lt_or_gt_of_ne hne with hlt1 | hgt1
    · exact hP₁_min q hq hlt1
    · by_contra hndvd
      exact Nat.find_min h2 hlt ⟨hq, hgt1, hndvd⟩
  exact ⟨P₁, P₂, hP₁.1, hP₂.1, hP₂.2.1, hP₁.2, hP₂.2.2, hP₁_min, hP₂_min⟩

/-! ### Step 3: Primorial and Chebyshev lower bound -/

lemma prod_primes_dvd_of_dvd {s : Finset ℕ} {N : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ N) :
    (∏ p ∈ s, p) ∣ N := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (mem_insert_self a s)
    have ha_d : a ∣ N := hdvd a (mem_insert_self a s)
    have hs_d : (∏ p ∈ s, p) ∣ N := ih (fun p hp => hprime p (mem_insert_of_mem hp))
      (fun p hp => hdvd p (mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_p : p.Prime := hprime p (mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

lemma primorial_dvd_mul {M P₁ P₂ : ℕ} (hP₂ : 1 ≤ P₂)
    (hmin : ∀ q, q.Prime → q < P₂ → q ≠ P₁ → q ∣ M) :
    primorial (P₂ - 1) ∣ P₁ * M := by
  unfold primorial
  refine prod_primes_dvd_of_dvd ?_ ?_
  · intro p hp
    exact (mem_filter.mp hp).2
  · intro p hp
    rw [mem_filter, mem_range] at hp
    have hlt : p < P₂ := by omega
    by_cases hEq : p = P₁
    · subst hEq; exact dvd_mul_right p M
    · exact dvd_mul_of_dvd_right (hmin p hp.2 hlt hEq) P₁

lemma theta_le_log_bound {l n P₁ P₂ : ℕ} (hn : 1 ≤ n) (hP₁_pos : 0 < P₁) (hP₁₂ : P₁ < P₂)
    (hmin : ∀ q, q.Prime → q < P₂ → q ≠ P₁ → q ∣ ∏ j ∈ range l, (n + j)) :
    θ ((P₂ - 1 : ℕ) : ℝ) ≤ Real.log (P₂ : ℝ) + (l : ℝ) * Real.log ((n + l : ℕ) : ℝ) := by
  set M := ∏ j ∈ range l, (n + j)
  have hM_pos : 0 < M := Finset.prod_pos fun j _ => by omega
  have hdvd : primorial (P₂ - 1) ∣ P₁ * M := primorial_dvd_mul (by omega) hmin
  have hle_nat : primorial (P₂ - 1) ≤ P₂ * (n + l) ^ l := by
    have h1 : primorial (P₂ - 1) ≤ P₁ * M :=
      Nat.le_of_dvd (Nat.mul_pos hP₁_pos hM_pos) hdvd
    have hM_le : M ≤ (n + l) ^ l := by
      calc M = ∏ j ∈ range l, (n + j) := rfl
        _ ≤ ∏ _j ∈ range l, (n + l) := Finset.prod_le_prod' fun j hj => by
            rw [mem_range] at hj; omega
        _ = (n + l) ^ l := by simp
    calc primorial (P₂ - 1) ≤ P₁ * M := h1
      _ ≤ P₂ * (n + l) ^ l := Nat.mul_le_mul (le_of_lt hP₁₂) hM_le
  have hprim_pos : (0 : ℝ) < (primorial (P₂ - 1) : ℝ) := by
    exact_mod_cast primorial_pos (P₂ - 1)
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := by exact_mod_cast (by omega : 0 < P₂)
  have hnl_pos : (0 : ℝ) < ((n + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + l)
  have htheta : θ ((P₂ - 1 : ℕ) : ℝ) = Real.log (primorial (P₂ - 1) : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial]
    simp
  rw [htheta]
  calc Real.log (primorial (P₂ - 1) : ℝ)
      ≤ Real.log ((P₂ * (n + l) ^ l : ℕ) : ℝ) := by
        apply Real.log_le_log hprim_pos
        exact_mod_cast hle_nat
    _ = Real.log ((P₂ : ℝ) * ((n + l : ℕ) : ℝ) ^ l) := by push_cast; rfl
    _ = Real.log (P₂ : ℝ) + Real.log (((n + l : ℕ) : ℝ) ^ l) := by
        rw [Real.log_mul hP₂_pos.ne' (pow_ne_zero l hnl_pos.ne')]
    _ = Real.log (P₂ : ℝ) + (l : ℝ) * Real.log ((n + l : ℕ) : ℝ) := by
        rw [Real.log_pow]

/-! ### Step 4: Radical pinning of `X₁ = n + B₁` and `X₂ = n + B₂` -/

lemma shift_ge_l {l n P : ℕ} (hP : P.Prime)
    (hndvd : ¬ P ∣ ∏ j ∈ range l, (n + j)) (hl : 1 ≤ l) :
    let B := P - n % P
    l ≤ B ∧ B < P ∧ P ∣ n + B := by
  intro B
  have h0_mem : 0 ∈ range l := mem_range.mpr (by omega)
  have hndvd_n : ¬ P ∣ n := fun h => hndvd (dvd_trans h (Finset.dvd_prod_of_mem _ h0_mem))
  have hmod_pos : 0 < n % P := Nat.pos_of_ne_zero (fun h => hndvd_n (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : n % P < P := Nat.mod_lt n hP.pos
  have hB_lt : B < P := by omega
  have hP_dvd : P ∣ n + B := by
    have hdiv : P * (n / P) + n % P = n := Nat.div_add_mod n P
    have hsum : n + B = P * (n / P + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsum]; exact dvd_mul_right P _
  have hB_ge : l ≤ B := by
    by_contra hlt
    push Not at hlt
    have hmem : B ∈ range l := mem_range.mpr hlt
    exact hndvd (dvd_trans hP_dvd (Finset.dvd_prod_of_mem _ hmem))
  exact ⟨hB_ge, hB_lt, hP_dvd⟩

lemma shift_ne {l n P₁ P₂ : ℕ} (hl : 1 ≤ l) (hv : Erdos889.v_l l n = 1)
    (hP₁ : P₁.Prime) (hP₂ : P₂.Prime) (hP₁₂ : P₁ < P₂)
    (hB₁_ge : l ≤ P₁ - n % P₁) (hB₁_lt : P₁ - n % P₁ < P₁)
    (hP₁_dvd : P₁ ∣ n + (P₁ - n % P₁)) (hP₂_dvd : P₂ ∣ n + (P₂ - n % P₂)) :
    P₁ - n % P₁ ≠ P₂ - n % P₂ := by
  intro heq
  set B := P₁ - n % P₁
  have hP₂_dvd' : P₂ ∣ n + B := by rwa [heq]
  have hne0 : n + B ≠ 0 := by omega
  have h1_mem : P₁ ∈ (n + B).primeFactors.filter (fun p => B < p) := by
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hP₁, hP₁_dvd, hne0⟩, hB₁_lt⟩
  have h2_mem : P₂ ∈ (n + B).primeFactors.filter (fun p => B < p) := by
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hP₂, hP₂_dvd', hne0⟩, lt_trans hB₁_lt hP₁₂⟩
  have hcard : 2 ≤ Erdos889.v n B := by
    rw [v_eq_card_primeFactors_gt]
    have hsub : ({P₁, P₂} : Finset ℕ) ⊆ (n + B).primeFactors.filter (fun p => B < p) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({P₁, P₂} : Finset ℕ).card := (card_pair (_root_.ne_of_lt hP₁₂)).symm
      _ ≤ _ := card_le_card hsub
  have hle1 : Erdos889.v n B ≤ 1 := v_le_one_of_v_l_eq_one hv hB₁_ge
  omega

lemma prime_support_X1 {l n P₁ B₁ q : ℕ} (hv : Erdos889.v_l l n = 1)
    (hP₁ : P₁.Prime) (hB₁_ge : l ≤ B₁) (hB₁_lt : B₁ < P₁) (hP₁_dvd : P₁ ∣ n + B₁)
    (hmin₁ : ∀ r, r.Prime → r < P₁ → r ∣ ∏ j ∈ range l, (n + j))
    (hq : q ∈ (n + B₁).primeFactors) :
    q = P₁ ∨ ∃ j ∈ range l, q ∈ (B₁ - j).primeFactors := by
  rw [Nat.mem_primeFactors] at hq
  rcases hq with ⟨hq_p, hq_dvd, hne0⟩
  by_cases hgt : B₁ < q
  · left
    by_contra hne
    have h1_mem : P₁ ∈ (n + B₁).primeFactors.filter (fun p => B₁ < p) := by
      rw [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hP₁, hP₁_dvd, hne0⟩, hB₁_lt⟩
    have h2_mem : q ∈ (n + B₁).primeFactors.filter (fun p => B₁ < p) := by
      rw [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hq_p, hq_dvd, hne0⟩, hgt⟩
    have hcard : 2 ≤ Erdos889.v n B₁ := by
      rw [v_eq_card_primeFactors_gt]
      calc 2 = ({q, P₁} : Finset ℕ).card := (card_pair hne).symm
        _ ≤ _ := card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    have := v_le_one_of_v_l_eq_one hv hB₁_ge
    omega
  · right
    push Not at hgt
    have hq_lt : q < P₁ := lt_of_le_of_lt hgt hB₁_lt
    have hq_M : q ∣ ∏ j ∈ range l, (n + j) := hmin₁ q hq_p hq_lt
    obtain ⟨j, hj, hq_nj⟩ := hq_p.prime.exists_mem_finset_dvd hq_M
    refine ⟨j, hj, ?_⟩
    rw [Nat.mem_primeFactors]
    have hj_lt : j < l := mem_range.mp hj
    have hadd : n + j + (B₁ - j) = n + B₁ := by omega
    have hq_sub : q ∣ B₁ - j := by
      have : q ∣ n + j + (B₁ - j) := by rwa [hadd]
      exact (Nat.dvd_add_right hq_nj).mp this
    exact ⟨hq_p, hq_sub, by omega⟩

lemma prime_support_X2 {l n P₁ P₂ B₂ q : ℕ} (hv : Erdos889.v_l l n = 1)
    (hP₂ : P₂.Prime) (hB₂_ge : l ≤ B₂) (hB₂_lt : B₂ < P₂) (hP₂_dvd : P₂ ∣ n + B₂)
    (hmin₂ : ∀ r, r.Prime → r < P₂ → r ≠ P₁ → r ∣ ∏ j ∈ range l, (n + j))
    (hq : q ∈ (n + B₂).primeFactors) :
    q = P₁ ∨ q = P₂ ∨ ∃ j ∈ range l, q ∈ (B₂ - j).primeFactors := by
  rw [Nat.mem_primeFactors] at hq
  rcases hq with ⟨hq_p, hq_dvd, hne0⟩
  by_cases hgt : B₂ < q
  · right; left
    by_contra hne
    have h1_mem : P₂ ∈ (n + B₂).primeFactors.filter (fun p => B₂ < p) := by
      rw [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hP₂, hP₂_dvd, hne0⟩, hB₂_lt⟩
    have h2_mem : q ∈ (n + B₂).primeFactors.filter (fun p => B₂ < p) := by
      rw [mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hq_p, hq_dvd, hne0⟩, hgt⟩
    have hcard : 2 ≤ Erdos889.v n B₂ := by
      rw [v_eq_card_primeFactors_gt]
      calc 2 = ({q, P₂} : Finset ℕ).card := (card_pair hne).symm
        _ ≤ _ := card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    have := v_le_one_of_v_l_eq_one hv hB₂_ge
    omega
  · by_cases hq1 : q = P₁
    · left; exact hq1
    · right; right
      push Not at hgt
      have hq_lt : q < P₂ := lt_of_le_of_lt hgt hB₂_lt
      have hq_M : q ∣ ∏ j ∈ range l, (n + j) := hmin₂ q hq_p hq_lt hq1
      obtain ⟨j, hj, hq_nj⟩ := hq_p.prime.exists_mem_finset_dvd hq_M
      refine ⟨j, hj, ?_⟩
      rw [Nat.mem_primeFactors]
      have hj_lt : j < l := mem_range.mp hj
      have hadd : n + j + (B₂ - j) = n + B₂ := by omega
      have hq_sub : q ∣ B₂ - j := by
        have : q ∣ n + j + (B₂ - j) := by rwa [hadd]
        exact (Nat.dvd_add_right hq_nj).mp this
      exact ⟨hq_p, hq_sub, by omega⟩

/-! ### Step 5: Exact factorization product and exponent bounds -/

lemma nat_eq_prod_pow_of_subset {X : ℕ} {S : Finset ℕ} (hX : X ≠ 0)
    (hsub : X.primeFactors ⊆ S) :
    (X : ℝ) = ∏ p ∈ S, (p : ℝ) ^ (X.factorization p) := by
  have h1 : (∏ p ∈ S, p ^ (X.factorization p)) = X := by
    have hsupp : X.factorization.support ⊆ S := by rwa [Nat.support_factorization]
    calc ∏ p ∈ S, p ^ (X.factorization p)
        = X.factorization.prod (fun p e => p ^ e) := by
          symm
          exact Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)
      _ = X := Nat.prod_factorization_pow_eq_self hX
  conv_lhs => rw [← h1]
  push_cast
  rfl

lemma ratio_eq_prod_zpow {X₁ X₂ : ℕ} {S : Finset ℕ}
    (hX₁ : X₁ ≠ 0) (hX₂ : X₂ ≠ 0)
    (hsub₁ : X₁.primeFactors ⊆ S) (hsub₂ : X₂.primeFactors ⊆ S)
    (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (p : ℝ) ^ ((X₂.factorization p : ℤ) - (X₁.factorization p : ℤ))) =
      (X₂ : ℝ) / (X₁ : ℝ) := by
  rw [nat_eq_prod_pow_of_subset hX₁ hsub₁, nat_eq_prod_pow_of_subset hX₂ hsub₂]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hprime p hp).ne_zero
  rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast]

lemma factorization_le_log_div_log2 {X p : ℕ} (hX : 1 ≤ X) (hp : p.Prime) :
    (X.factorization p : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := by
  have hpow : 2 ^ (X.factorization p) ≤ X := by
    calc 2 ^ (X.factorization p) ≤ p ^ (X.factorization p) :=
          Nat.pow_le_pow_left hp.two_le _
      _ ≤ X := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd X p)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpos : (0 : ℝ) < ((2 ^ (X.factorization p) : ℕ) : ℝ) := by positivity
  have hle : Real.log ((2 ^ (X.factorization p) : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hpos (by exact_mod_cast hpow)
  simpa [Real.log_pow] using hle

/-! ### Step 6: Elementary prime-factor count and AM–GM height-product bound -/

lemma card_primeFactors_le_split {B T : ℕ} (hB : 1 ≤ B) (hT : 2 ≤ T) :
    (B.primeFactors.card : ℝ) ≤ (T : ℝ) + Real.log (B : ℝ) / Real.log (T : ℝ) := by
  set S_lo := B.primeFactors.filter (fun p => p < T)
  set S_hi := B.primeFactors.filter (fun p => ¬ p < T)
  have hcard : B.primeFactors.card = S_lo.card + S_hi.card :=
    (Finset.card_filter_add_card_filter_not (s := B.primeFactors) (fun p => p < T)).symm
  have hlo : S_lo.card ≤ T := by
    calc S_lo.card ≤ (range T).card := card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = T := card_range T
  have hpow : T ^ S_hi.card ≤ B := by
    have hdvd : (∏ p ∈ S_hi, p) ∣ B := by
      refine dvd_trans ?_ (Nat.prod_primeFactors_dvd B)
      exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
    calc T ^ S_hi.card = ∏ _p ∈ S_hi, T := by simp
      _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => by
          have := (mem_filter.mp hp).2; omega
      _ ≤ B := Nat.le_of_dvd (by omega) hdvd
  have hlogT : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hhi : (S_hi.card : ℝ) ≤ Real.log (B : ℝ) / Real.log (T : ℝ) := by
    rw [le_div_iff₀ hlogT]
    have hpos : (0 : ℝ) < ((T ^ S_hi.card : ℕ) : ℝ) := by positivity
    have hle : Real.log ((T ^ S_hi.card : ℕ) : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hpow)
    simpa [Real.log_pow] using hle
  have hlo' : (S_lo.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlo
  rw [hcard, Nat.cast_add]
  linarith

lemma mul_log_div_le_of_le {r L K : ℝ} (hr : 0 < r) (hL : 0 < L) (hK : 3 ≤ K)
    (hrK : r ≤ L / K) :
    r * Real.log (L / r) ≤ (L / K) * Real.log K := by
  have hK_pos : 0 < K := by linarith
  have hlogK_ge1 : 1 ≤ Real.log K := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log K := Real.log_le_log (Real.exp_pos 1) (h3.trans hK)
  set x := (L / K) / r
  have hx_ge1 : 1 ≤ x := (one_le_div hr).mpr hrK
  have hx_pos : 0 < x := by linarith
  have hlogx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have h1 : Real.log K + Real.log x ≤ x * Real.log K := by nlinarith
  have hKx : K * x = L / r := by dsimp only [x]; field_simp
  have hrx : r * x = L / K := by dsimp only [x]; field_simp
  have hlog_eq : Real.log (L / r) = Real.log K + Real.log x := by
    rw [← hKx, Real.log_mul hK_pos.ne' hx_pos.ne']
  rw [hlog_eq]
  have h2 : r * (Real.log K + Real.log x) ≤ r * (x * Real.log K) :=
    mul_le_mul_of_nonneg_left h1 hr.le
  calc r * (Real.log K + Real.log x) ≤ r * (x * Real.log K) := h2
    _ = (r * x) * Real.log K := by ring
    _ = (L / K) * Real.log K := by rw [hrx]

lemma prod_log_odd_primeFactors_le {B : ℕ} {L K : ℝ}
    (hB : 1 ≤ B) (hL : 0 < L) (hBL : Real.log (B : ℝ) ≤ L)
    (hK : 3 ≤ K) (hcard : (B.primeFactors.card : ℝ) ≤ L / K) :
    (∏ q ∈ B.primeFactors.filter (fun p => 3 ≤ p), Real.log (q : ℝ)) ≤
      Real.exp ((Real.log K / K) * L) := by
  set U := B.primeFactors.filter (fun p => 3 ≤ p)
  have hK_pos : 0 < K := by linarith
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  by_cases hU : U.Nonempty
  · have hU_pos_nat : 0 < U.card := Finset.card_pos.mpr hU
    set r : ℝ := (U.card : ℝ)
    have hr_pos : 0 < r := Nat.cast_pos.mpr hU_pos_nat
    have hr_le : r ≤ L / K := by
      have hsub : U.card ≤ B.primeFactors.card := card_le_card (filter_subset _ _)
      have hcast : r ≤ (B.primeFactors.card : ℝ) := Nat.cast_le.mpr hsub
      exact hcast.trans hcard
    have hlog_pos : ∀ q ∈ U, 0 < Real.log (q : ℝ) := by
      intro q hq
      have h3 : 3 ≤ q := (mem_filter.mp hq).2
      exact Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hsum_le : ∑ q ∈ U, Real.log (q : ℝ) ≤ L := by
      have hdvd : (∏ q ∈ U, q) ∣ B :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
          (Nat.prod_primeFactors_dvd B)
      have hprod_le : (∏ q ∈ U, q) ≤ B := Nat.le_of_dvd (by omega) hdvd
      have hprod_pos : (0 : ℝ) < ((∏ q ∈ U, q : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun q hq => by
          have := (mem_filter.mp hq).2; omega
      have hsum_eq : ∑ q ∈ U, Real.log (q : ℝ) = Real.log ((∏ q ∈ U, q : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod]
        intro q hq
        have := (mem_filter.mp hq).2; positivity
      rw [hsum_eq]
      exact (Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)).trans hBL
    have hw_sum : ∑ _q ∈ U, (1 / r) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change r * (1 / r) = 1
      field_simp [hr_pos.ne']
    have hamgm := Real.geom_mean_le_arith_mean_weighted U (fun _ => 1 / r)
      (fun q => Real.log (q : ℝ)) (fun _ _ => by positivity) hw_sum
      (fun q hq => (hlog_pos q hq).le)
    have hgm_eq : (∏ q ∈ U, (Real.log (q : ℝ)) ^ (1 / r)) =
        (∏ q ∈ U, Real.log (q : ℝ)) ^ (1 / r) := by
      rw [Real.finsetProd_rpow _ _ (fun q hq => (hlog_pos q hq).le)]
    have ham_eq : (∑ q ∈ U, (1 / r) * Real.log (q : ℝ)) =
        (∑ q ∈ U, Real.log (q : ℝ)) / r := by
      rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
    rw [hgm_eq, ham_eq] at hamgm
    have hbase_le : (∏ q ∈ U, Real.log (q : ℝ)) ^ (1 / r) ≤ L / r :=
      hamgm.trans (div_le_div_of_nonneg_right hsum_le hr_pos.le)
    have hprod_log_pos : 0 < ∏ q ∈ U, Real.log (q : ℝ) := Finset.prod_pos hlog_pos
    have hpow_le : ∏ q ∈ U, Real.log (q : ℝ) ≤ (L / r) ^ r := by
      have h := Real.rpow_le_rpow (by positivity) hbase_le hr_pos.le
      rw [← Real.rpow_mul hprod_log_pos.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h
      exact h
    have hexp_eq : (L / r) ^ r = Real.exp (r * Real.log (L / r)) := by
      rw [Real.rpow_def_of_pos (div_pos hL hr_pos), mul_comm]
    rw [hexp_eq] at hpow_le
    refine hpow_le.trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_log_div_le_of_le hr_pos hL hK hr_le
    linarith [show (L / K) * Real.log K = (Real.log K / K) * L by ring]
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    rw [hU, Finset.prod_empty]
    exact Real.one_le_exp (by positivity)

lemma prod_log_le_filter_ge_three {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, Real.log (p : ℝ)) ≤ ∏ p ∈ S.filter (fun p => 3 ≤ p), Real.log (p : ℝ) := by
  have hsplit : (∏ p ∈ S.filter (fun p => 3 ≤ p), Real.log (p : ℝ)) *
      (∏ p ∈ S.filter (fun p => ¬ 3 ≤ p), Real.log (p : ℝ)) =
      ∏ p ∈ S, Real.log (p : ℝ) :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => 3 ≤ p) (fun p => Real.log (p : ℝ))
  rw [← hsplit]
  have h1_nonneg : 0 ≤ ∏ p ∈ S.filter (fun p => 3 ≤ p), Real.log (p : ℝ) :=
    Finset.prod_nonneg fun p hp => Real.log_nonneg (by
      have := (mem_filter.mp hp).2; exact_mod_cast (by omega : 1 ≤ p))
  have h2_le1 : ∏ p ∈ S.filter (fun p => ¬ 3 ≤ p), Real.log (p : ℝ) ≤ 1 := by
    refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
    · have hp' : p.Prime := hprime p (mem_filter.mp hp).1
      exact Real.log_nonneg (by exact_mod_cast hp'.one_le)
    · have hp' : p.Prime := hprime p (mem_filter.mp hp).1
      have hlt : ¬ 3 ≤ p := (mem_filter.mp hp).2
      have hp2 : p = 2 := by have := hp'.two_le; omega
      rw [hp2]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log ((2 : ℕ) : ℝ) = Real.log 2 := by norm_num
        _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
        _ = 1 := Real.log_exp 1
  nlinarith

lemma prod_le_prod_union_of_one_le {A B : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x ∈ A ∪ B, 1 ≤ f x) :
    ∏ x ∈ A ∪ B, f x ≤ (∏ x ∈ A, f x) * (∏ x ∈ B, f x) := by
  have heq : (∏ x ∈ A ∪ B, f x) * (∏ x ∈ A ∩ B, f x) = (∏ x ∈ A, f x) * (∏ x ∈ B, f x) :=
    Finset.prod_union_inter
  have hU_nn : 0 ≤ ∏ x ∈ A ∪ B, f x :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x hx)
  have hI_ge1 : 1 ≤ ∏ x ∈ A ∩ B, f x := by
    have : ∏ _x ∈ A ∩ B, (1 : ℝ) ≤ ∏ x ∈ A ∩ B, f x :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) fun x hx =>
        hf x (mem_union_left B (mem_inter.mp hx).1)
    simpa using this
  nlinarith

lemma prod_biUnion_le_of_one_le {ι : Type*} (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 1 ≤ f x) :
    ∏ x ∈ s.biUnion t, f x ≤ ∏ i ∈ s, ∏ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have h1 : ∀ x ∈ t a ∪ s.biUnion t, 1 ≤ f x := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact hf a (mem_insert_self a s) x h
      · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp h
        exact hf i (mem_insert_of_mem hi) x hxi
    have hta_nonneg : 0 ≤ ∏ x ∈ t a, f x :=
      Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf a (mem_insert_self a s) x hx)
    calc ∏ x ∈ t a ∪ s.biUnion t, f x
        ≤ (∏ x ∈ t a, f x) * (∏ x ∈ s.biUnion t, f x) := prod_le_prod_union_of_one_le h1
      _ ≤ (∏ x ∈ t a, f x) * (∏ i ∈ s, ∏ x ∈ t i, f x) :=
          mul_le_mul_of_nonneg_left
            (ih fun i hi x hx => hf i (mem_insert_of_mem hi) x hx) hta_nonneg

/-! ### Step 7: Elementary log-decoupling and asymptotic helper lemmas -/

lemma log_decouple {u L M : ℝ} (hu : 0 < u) (hM : 1 ≤ M)
    (hineq : u - L < M * (1 + Real.log (3 * u))) :
    u < 2 * L + 2 * M * Real.log (6 * M) := by
  have hM_pos : 0 < M := by linarith
  have hratio_pos : 0 < u / (2 * M) := by positivity
  have hlog_bound : Real.log (u / (2 * M)) ≤ u / (2 * M) - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have hlog3u : Real.log (3 * u) = Real.log (6 * M) + Real.log (u / (2 * M)) := by
    have : 3 * u = (6 * M) * (u / (2 * M)) := by field_simp; ring
    rw [this, Real.log_mul (by positivity) hratio_pos.ne']
  have hstep : M * (1 + Real.log (3 * u)) ≤ M * Real.log (6 * M) + u / 2 := by
    rw [hlog3u]
    have hmul := mul_le_mul_of_nonneg_left hlog_bound hM_pos.le
    have hMdiv : M * (u / (2 * M)) = u / 2 := by field_simp
    nlinarith
  linarith

lemma tendsto_log_div_rpow_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero

lemma tendsto_log_div_id_zero :
    Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa [Real.rpow_one] using tendsto_log_div_rpow_zero (r := 1) zero_lt_one

lemma tendsto_pow_log_div_rpow_zero (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ r) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp only [Real.rpow_natCast]

lemma exists_K_exponent_lt_half (l : ℕ) (_hl : 1 ≤ l) :
    ∃ K : ℝ, 3 ≤ K ∧ (2 * (l : ℝ) * (Real.log 30 + Real.log K)) / K ≤ 1 / 2 := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := tendsto_log_div_id_zero
  have h2 : Tendsto (fun x : ℝ => Real.log 30 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ => (Real.log 30 + Real.log x) / x) atTop (𝓝 0) := by
    have heq : (fun x : ℝ => (Real.log 30 + Real.log x) / x) =
        fun x => Real.log 30 / x + Real.log x / x := by ext x; ring
    rw [heq]
    simpa using h2.add h1
  have h4 : Tendsto (fun x : ℝ => (2 * (l : ℝ) * (Real.log 30 + Real.log x)) / x) atTop (𝓝 0) := by
    have heq : (fun x : ℝ => (2 * (l : ℝ) * (Real.log 30 + Real.log x)) / x) =
        fun x => (2 * (l : ℝ)) * ((Real.log 30 + Real.log x) / x) := by ext x; ring
    rw [heq]
    simpa using h3.const_mul (2 * (l : ℝ))
  have hev : ∀ᶠ x in atTop, (2 * (l : ℝ) * (Real.log 30 + Real.log x)) / x ≤ 1 / 2 :=
    h4.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨K, hK3, hKineq⟩ := ((eventually_ge_atTop (3 : ℝ)).and hev).exists
  exact ⟨K, hK3, hKineq⟩

lemma exists_theta_linear_lower :
    ∃ P_cheb : ℕ, ∀ P : ℕ, P_cheb ≤ P →
      (Real.log 2 / 2) * (P : ℝ) ≤ θ ((P - 1 : ℕ) : ℝ) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := tendsto_log_div_id_zero
  have hsqrt_log : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_log_div_rpow_zero (by norm_num)
  have hcomb : Tendsto (fun x : ℝ =>
      (Real.log 2 + Real.log x + 2 * Real.sqrt x * Real.log x) / x) atTop (𝓝 0) := by
    have hconst : Tendsto (fun x : ℝ => Real.log 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun x : ℝ => 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using hsqrt_log.const_mul 2
    have hsum : Tendsto (fun x : ℝ =>
        Real.log 2 / x + Real.log x / x + 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hconst.add hlog).add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
    have hsq_rpow : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
    have hsq_ne : x ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    have hx_split : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [← hsq_rpow, hsq]
    have hmul : 2 * Real.sqrt x * Real.log x / x = 2 * (Real.log x / x ^ (1 / 2 : ℝ)) := by
      have hcalc : 2 * x ^ (1 / 2 : ℝ) * Real.log x / (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) =
          2 * (Real.log x / x ^ (1 / 2 : ℝ)) := by
        field_simp [hsq_ne]
      rw [hsq_rpow]
      rw [← hx_split] at hcalc
      exact hcalc
    rw [add_div, add_div, hmul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := hcomb.eventually (ge_mem_nhds (show (0 : ℝ) < Real.log 2 / 2 by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨Nat.ceil (max X 4) + 2, fun P hP => ?_⟩
  have hP_ge2 : 2 ≤ P := by omega
  have hP_geX : X ≤ (P : ℝ) :=
    (le_max_left X 4).trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max X 4) ≤ P)))
  have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) :=
    (le_max_right X 4).trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max X 4) ≤ P)))
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hsmall := hX (P : ℝ) hP_geX
  have hsmall' : Real.log 2 + Real.log (P : ℝ) + 2 * Real.sqrt (P : ℝ) * Real.log (P : ℝ) ≤
      (Real.log 2 / 2) * (P : ℝ) := by
    rwa [div_le_iff₀ hP_pos] at hsmall
  have hcheb := Chebyshev.theta_ge (P - 1)
  have hcast1 : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]
  have hcast2 : (((P - 1 : ℕ) : ℝ) + 1) = (P : ℝ) := by linarith
  have hsqrt_le : Real.sqrt ((P - 1 : ℕ) : ℝ) ≤ Real.sqrt (P : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hlog_le : Real.log ((P - 1 : ℕ) : ℝ) ≤ Real.log (P : ℝ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((P - 1 : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hprod_le : Real.sqrt ((P - 1 : ℕ) : ℝ) * Real.log ((P - 1 : ℕ) : ℝ) ≤
      Real.sqrt (P : ℝ) * Real.log (P : ℝ) :=
    mul_le_mul hsqrt_le hlog_le hlog_nn (Real.sqrt_nonneg _)
  have hcheb' : ((P : ℝ) - 1) * Real.log 2 - Real.log (P : ℝ) -
      2 * Real.sqrt ((P - 1 : ℕ) : ℝ) * Real.log ((P - 1 : ℕ) : ℝ) ≤ θ ((P - 1 : ℕ) : ℝ) := by
    have h1 := hcheb
    rw [hcast2] at h1
    linarith [show ((P - 1 : ℕ) : ℝ) * Real.log 2 = ((P : ℝ) - 1) * Real.log 2 by rw [hcast1]]
  linarith

/-! ### Step 8: Modular Matveev application and cutoff construction -/

lemma matveev_ratio_bound (hMatveev : MatveevPrimesBound)
    {n P₁ P₂ B₁ B₂ : ℕ} {S : Finset ℕ}
    (hP₂ : P₂.Prime) (hP₁₂ : P₁ < P₂) (hP₂_le_n : P₂ ≤ n)
    (hB₁_pos : 1 ≤ B₁) (hB₁_lt : B₁ < P₁) (hB₂_pos : 1 ≤ B₂) (hB₂_lt : B₂ < P₂)
    (hB_ne : B₁ ≠ B₂) (hS_nonempty : S.Nonempty) (hS_prime : ∀ p ∈ S, p.Prime)
    (hX₁_sub : (n + B₁).primeFactors ⊆ S) (hX₂_sub : (n + B₂).primeFactors ⊆ S) :
    Real.log (n : ℝ) - Real.log (P₂ : ℝ) <
      (1.4 * (30 : ℝ) ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) *
        (∏ p ∈ S, Real.log (p : ℝ))) * (1 + Real.log (3 * Real.log (n : ℝ))) := by
  set X₁ := n + B₁
  set X₂ := n + B₂
  have hX₁_ne0 : X₁ ≠ 0 := by omega
  have hX₂_ne0 : X₂ ≠ 0 := by omega
  have hn_ge2 : 2 ≤ n := by have := hP₂.two_le; omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  set b : ℕ → ℤ := fun p => (X₂.factorization p : ℤ) - (X₁.factorization p : ℤ)
  have hratio : (∏ p ∈ S, (p : ℝ) ^ (b p)) = (X₂ : ℝ) / (X₁ : ℝ) :=
    ratio_eq_prod_zpow hX₁_ne0 hX₂_ne0 hX₁_sub hX₂_sub hS_prime
  have hratio_ne1 : (∏ p ∈ S, (p : ℝ) ^ (b p)) ≠ 1 := by
    rw [hratio]
    intro heq
    have hX₁_pos : (0 : ℝ) < (X₁ : ℝ) := by positivity
    have hEqR : (X₂ : ℝ) = (X₁ : ℝ) := (div_eq_one_iff_eq hX₁_pos.ne').mp heq
    have hEqN : X₂ = X₁ := by exact_mod_cast hEqR
    exact hB_ne (by omega)
  set B_exp : ℝ := 3 * Real.log (n : ℝ)
  have hlogn_ge_log2 : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn_ge2)
  have hB_ge1 : 1 ≤ B_exp := by dsimp only [B_exp]; linarith
  have hb_le : ∀ p ∈ S, (|b p| : ℝ) ≤ B_exp := by
    intro p hp
    have hp' := hS_prime p hp
    have h1 : (X₁.factorization p : ℝ) ≤ Real.log (X₁ : ℝ) / Real.log 2 :=
      factorization_le_log_div_log2 (by omega) hp'
    have h2 : (X₂.factorization p : ℝ) ≤ Real.log (X₂ : ℝ) / Real.log 2 :=
      factorization_le_log_div_log2 (by omega) hp'
    have hX1_le : (X₁ : ℝ) ≤ 2 * (n : ℝ) := by
      have : X₁ ≤ 2 * n := by omega
      exact_mod_cast this
    have hX2_le : (X₂ : ℝ) ≤ 2 * (n : ℝ) := by
      have : X₂ ≤ 2 * n := by omega
      exact_mod_cast this
    have hlog2n : Real.log (2 * (n : ℝ)) / Real.log 2 ≤ B_exp := by
      rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self hlog2_pos.ne']
      rw [show 1 + Real.log (n : ℝ) / Real.log 2 ≤ B_exp ↔
            Real.log (n : ℝ) / Real.log 2 ≤ B_exp - 1 by constructor <;> intro h <;> linarith]
      rw [div_le_iff₀ hlog2_pos]
      dsimp only [B_exp]
      -- Need: log n ≤ (3 * log n - 1) * log 2. Since log 2 > 0.69 and log n > 0.69,
      -- (3 * log n - 1) * log 2 > (3 * log n - 1) * 0.69 = 2.07 * log n - 0.69 > log n!
      nlinarith
    have h1' : (X₁.factorization p : ℝ) ≤ B_exp :=
      h1.trans ((div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hX1_le) hlog2_pos.le).trans hlog2n)
    have h2' : (X₂.factorization p : ℝ) ≤ B_exp :=
      h2.trans ((div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hX2_le) hlog2_pos.le).trans hlog2n)
    have hcast : (|b p| : ℝ) = |(X₂.factorization p : ℝ) - (X₁.factorization p : ℝ)| := by
      dsimp only [b]; push_cast; rfl
    rw [hcast, abs_le]
    have hnn1 : (0 : ℝ) ≤ (X₁.factorization p : ℝ) := Nat.cast_nonneg _
    have hnn2 : (0 : ℝ) ≤ (X₂.factorization p : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  have hMat := hMatveev S b B_exp hS_nonempty hS_prime hb_le hB_ge1 hratio_ne1
  have hLam_pos : 0 < |(∏ p ∈ S, (p : ℝ) ^ (b p)) - 1| :=
    abs_pos.mpr (sub_ne_zero.mpr hratio_ne1)
  have hLam_lt : |(∏ p ∈ S, (p : ℝ) ^ (b p)) - 1| < (P₂ : ℝ) / (n : ℝ) := by
    rw [hratio]
    have hX1_pos : (0 : ℝ) < (X₁ : ℝ) := by positivity
    have hdiff : (X₂ : ℝ) / (X₁ : ℝ) - 1 = ((B₂ : ℝ) - (B₁ : ℝ)) / (X₁ : ℝ) := by
      have h1 : (X₁ : ℝ) = (n : ℝ) + (B₁ : ℝ) := by exact_mod_cast rfl
      have h2 : (X₂ : ℝ) = (n : ℝ) + (B₂ : ℝ) := by exact_mod_cast rfl
      field_simp [hX1_pos.ne']
      linarith
    rw [hdiff, abs_div, abs_of_pos hX1_pos]
    have hnum : |(B₂ : ℝ) - (B₁ : ℝ)| < (P₂ : ℝ) := by
      rw [abs_lt]
      have hB1_p : (0 : ℝ) < (B₁ : ℝ) := by exact_mod_cast (by omega : 0 < B₁)
      have hB2_p : (0 : ℝ) < (B₂ : ℝ) := by exact_mod_cast (by omega : 0 < B₂)
      have hB1_l : (B₁ : ℝ) < (P₂ : ℝ) := by exact_mod_cast (lt_trans hB₁_lt hP₁₂)
      have hB2_l : (B₂ : ℝ) < (P₂ : ℝ) := by exact_mod_cast hB₂_lt
      constructor <;> linarith
    have hden : (n : ℝ) < (X₁ : ℝ) := by exact_mod_cast (by omega : n < X₁)
    have hn_pos' : (0 : ℝ) < (n : ℝ) := by positivity
    calc |(B₂ : ℝ) - (B₁ : ℝ)| / (X₁ : ℝ)
        < (P₂ : ℝ) / (X₁ : ℝ) := div_lt_div_of_pos_right hnum hX1_pos
      _ ≤ (P₂ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (by positivity) hn_pos' hden.le
  have hP₂_pos' : (0 : ℝ) < (P₂ : ℝ) := by exact_mod_cast hP₂.pos
  have hn_pos' : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_lt : Real.log |(∏ p ∈ S, (p : ℝ) ^ (b p)) - 1| < Real.log (P₂ : ℝ) - Real.log (n : ℝ) := by
    have := Real.log_lt_log hLam_pos hLam_lt
    rwa [Real.log_div hP₂_pos'.ne' hn_pos'.ne'] at this
  linarith [show (1.4 : ℝ) * 30 ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) *
      (1 + Real.log B_exp) * (∏ p ∈ S, Real.log (p : ℝ)) =
      (1.4 * 30 ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) *
        (∏ p ∈ S, Real.log (p : ℝ))) * (1 + Real.log (3 * Real.log (n : ℝ))) by ring]

lemma exists_asymptotic_cutoff (l : ℕ) (hl : 1 ≤ l) (K : ℝ) (_hK3 : 3 ≤ K) (T P_cheb : ℕ) :
    let C_l : ℝ := 1.4 * (30 : ℝ) ^ 5 * (2 + 2 * (l : ℝ) / K) ^ 5
    let c_l : ℝ := Real.log 2 / (8 * (l : ℝ))
    ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      (max (P_cheb : ℝ) (max (l : ℝ) (max (Real.exp (max 1 (2 * K * (T : ℝ)))) 4)) ≤ x) ∧
      (C_l * (Real.log x) ^ 7 * x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ)) ∧
      (2 * Real.log x + 2 * x ^ (3 / 4 : ℝ) * Real.log (6 * x ^ (3 / 4 : ℝ)) < c_l * x) ∧
      (Real.log x ≤ (Real.log 2 / 4) * x ∧
       (l : ℝ) * Real.log (2 * x) ≤ (Real.log 2 / 8) * x ∧
       (l : ℝ) * Real.log 2 ≤ (Real.log 2 / 8) * x) := by
  intro C_l c_l
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcl_pos : 0 < c_l := by positivity
  have hM_dom : ∀ᶠ x : ℝ in atTop,
      C_l * (Real.log x) ^ 7 * x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
    have hlim : Tendsto (fun x : ℝ => C_l * ((Real.log x) ^ 7 / x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_pow_log_div_rpow_zero 7 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C_l
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx1 hle
    have hx_pos : 0 < x := by linarith
    have hsplit : x ^ (3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [hsplit]
    have hpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have h1 : C_l * (Real.log x) ^ 7 ≤ x ^ (1 / 4 : ℝ) := by
      have hdiv : (C_l * (Real.log x) ^ 7) / x ^ (1 / 4 : ℝ) ≤ 1 := by
        simpa [mul_div_assoc] using hle
      rwa [div_le_one hpos] at hdiv
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _)
  have hcontra_dom : ∀ᶠ x : ℝ in atTop,
      2 * Real.log x + 2 * x ^ (3 / 4 : ℝ) * Real.log (6 * x ^ (3 / 4 : ℝ)) < c_l * x := by
    have h1 : Tendsto (fun x : ℝ => 2 * (Real.log x / x)) atTop (𝓝 0) := by
      simpa using tendsto_log_div_id_zero.const_mul 2
    have h2 : Tendsto (fun x : ℝ => (2 * Real.log 6) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have h3 : Tendsto (fun x : ℝ => (3 / 2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_div_rpow_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (3 / 2 : ℝ)
    have hsum : Tendsto (fun x : ℝ =>
        2 * (Real.log x / x) + (2 * Real.log 6) / x ^ (1 / 4 : ℝ) +
          (3 / 2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.add h2).add h3
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hsum.eventually (gt_mem_nhds hcl_pos)] with x hx1 hlt
    have hx_pos : 0 < x := by linarith
    have hx34_pos : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hx14_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hlog6 : Real.log (6 * x ^ (3 / 4 : ℝ)) = Real.log 6 + (3 / 4 : ℝ) * Real.log x := by
      rw [Real.log_mul (by norm_num) hx34_pos.ne', Real.log_rpow hx_pos]
    have hxsplit : x = x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hdiv_eq : (2 * Real.log x + 2 * x ^ (3 / 4 : ℝ) * Real.log (6 * x ^ (3 / 4 : ℝ))) / x =
        2 * (Real.log x / x) + (2 * Real.log 6) / x ^ (1 / 4 : ℝ) +
          (3 / 2 : ℝ) * (Real.log x / x ^ (1 / 4 : ℝ)) := by
      rw [hlog6, add_div]
      have hterm1 : 2 * Real.log x / x = 2 * (Real.log x / x) := by ring
      have hterm2 : 2 * x ^ (3 / 4 : ℝ) * (Real.log 6 + 3 / 4 * Real.log x) / x =
          2 * Real.log 6 / x ^ (1 / 4 : ℝ) + 3 / 2 * (Real.log x / x ^ (1 / 4 : ℝ)) := by
        have hcalc : 2 * x ^ (3 / 4 : ℝ) * (Real.log 6 + 3 / 4 * Real.log x) /
            (x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) =
            2 * Real.log 6 / x ^ (1 / 4 : ℝ) + 3 / 2 * (Real.log x / x ^ (1 / 4 : ℝ)) := by
          field_simp [hx34_pos.ne', hx14_pos.ne']
          ring
        rw [← hxsplit] at hcalc
        exact hcalc
      rw [hterm1, hterm2, add_assoc]
    rw [← div_lt_iff₀ hx_pos, hdiv_eq]
    exact hlt
  have hlog_small : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ (Real.log 2 / 4) * x ∧
      (l : ℝ) * Real.log (2 * x) ≤ (Real.log 2 / 8) * x ∧
      (l : ℝ) * Real.log 2 ≤ (Real.log 2 / 8) * x := by
    have h2 : Tendsto (fun x : ℝ => (l : ℝ) * (Real.log 2 / x + Real.log x / x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => Real.log 2 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (h0.add tendsto_log_div_id_zero).const_mul (l : ℝ)
    have h3 : Tendsto (fun x : ℝ => (l : ℝ) * Real.log 2 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_div_id_zero.eventually (ge_mem_nhds (show (0 : ℝ) < Real.log 2 / 4 by positivity)),
      h2.eventually (ge_mem_nhds (show (0 : ℝ) < Real.log 2 / 8 by positivity)),
      h3.eventually (ge_mem_nhds (show (0 : ℝ) < Real.log 2 / 8 by positivity))] with x hx1 ha hb hc
    have hx_pos : 0 < x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rwa [div_le_iff₀ hx_pos] at ha
    · have : Real.log (2 * x) = Real.log 2 + Real.log x :=
        Real.log_mul (by norm_num) hx_pos.ne'
      rw [this, ← div_le_iff₀ hx_pos]
      convert hb using 1; ring
    · rwa [div_le_iff₀ hx_pos] at hc
  have hall := (eventually_ge_atTop
    (max (P_cheb : ℝ) (max (l : ℝ) (max (Real.exp (max 1 (2 * K * (T : ℝ)))) 4)))).and
    (hM_dom.and (hcontra_dom.and hlog_small))
  rw [Filter.eventually_atTop] at hall
  exact hall

lemma bound_M_val_large_P2 {l P₁ P₂ B₁ B₂ T : ℕ} {K : ℝ}
    (hl : 1 ≤ l) (hK3 : 3 ≤ K) (hT_ge2 : 2 ≤ T)
    (hK_exp : (2 * (l : ℝ) * (Real.log 30 + Real.log K)) / K ≤ 1 / 2)
    (hlogT_ge : 2 * K ≤ Real.log (T : ℝ))
    (hP₁ : P₁.Prime) (hP₂ : P₂.Prime) (hP₁₂ : P₁ < P₂)
    (hB₁_ge : l ≤ B₁) (hB₁_lt : B₁ < P₁) (hB₂_ge : l ≤ B₂) (hB₂_lt : B₂ < P₂)
    (hP₂_ge_exp : Real.exp (max 1 (2 * K * (T : ℝ))) ≤ (P₂ : ℝ)) :
    let S₁_sub := (range l).biUnion (fun j => (B₁ - j).primeFactors)
    let S₂_sub := (range l).biUnion (fun j => (B₂ - j).primeFactors)
    let S := ({P₁, P₂} : Finset ℕ) ∪ (S₁_sub ∪ S₂_sub)
    let C_l : ℝ := 1.4 * (30 : ℝ) ^ 5 * (2 + 2 * (l : ℝ) / K) ^ 5
    1.4 * (30 : ℝ) ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) * (∏ p ∈ S, Real.log (p : ℝ)) ≤
      C_l * (Real.log (P₂ : ℝ)) ^ 7 * (P₂ : ℝ) ^ (1 / 2 : ℝ) := by
  intro S₁_sub S₂_sub S C_l
  have hK_pos : 0 < K := by linarith
  have hP₂_pos : (0 : ℝ) < (P₂ : ℝ) := by exact_mod_cast hP₂.pos
  set L : ℝ := Real.log (P₂ : ℝ)
  have hL_ge : max 1 (2 * K * (T : ℝ)) ≤ L := by
    calc max 1 (2 * K * (T : ℝ)) = Real.log (Real.exp (max 1 (2 * K * (T : ℝ)))) :=
          (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) hP₂_ge_exp
  have hL_ge1 : 1 ≤ L := (le_max_left _ _).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL_ge_2KT : 2 * K * (T : ℝ) ≤ L := (le_max_right _ _).trans hL_ge
  have hS_nonempty : S.Nonempty := ⟨P₁, mem_union_left _ (mem_insert_self P₁ {P₂})⟩
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, S₁_sub, S₂_sub, mem_union, mem_insert, mem_singleton, mem_biUnion] at hp
    rcases hp with (rfl | rfl) | (⟨j, _, hj⟩ | ⟨j, _, hj⟩)
    · exact hP₁
    · exact hP₂
    · exact Nat.prime_of_mem_primeFactors hj
    · exact Nat.prime_of_mem_primeFactors hj
  -- Elementary ω(B) ≤ L / K for every 1 ≤ B < P₂
  have homega_le : ∀ B : ℕ, 1 ≤ B → B < P₂ → (B.primeFactors.card : ℝ) ≤ L / K := by
    intro B hB1 hB_lt
    have hsp := card_primeFactors_le_split hB1 hT_ge2
    have hlogB : Real.log (B : ℝ) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast hB_lt.le)
    have hT_le : (T : ℝ) ≤ L / (2 * K) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hdiv_le : Real.log (B : ℝ) / Real.log (T : ℝ) ≤ L / (2 * K) := by
      calc Real.log (B : ℝ) / Real.log (T : ℝ)
          ≤ L / Real.log (T : ℝ) := div_le_div_of_nonneg_right hlogB (by linarith)
        _ ≤ L / (2 * K) := div_le_div_of_nonneg_left hL_pos.le (by positivity) hlogT_ge
    calc (B.primeFactors.card : ℝ) ≤ (T : ℝ) + Real.log (B : ℝ) / Real.log (T : ℝ) := hsp
      _ ≤ L / (2 * K) + L / (2 * K) := add_le_add hT_le hdiv_le
      _ = L / K := by ring
  -- Bound S.card ≤ 2 + 2 * l * (L / K)
  have hS_card : (S.card : ℝ) ≤ 2 + 2 * (l : ℝ) * (L / K) := by
    have hc1 : S.card ≤ ({P₁, P₂} : Finset ℕ).card + (S₁_sub.card + S₂_sub.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have hpair : ({P₁, P₂} : Finset ℕ).card ≤ 2 := card_le_two
    have hc_sub1 : (S₁_sub.card : ℝ) ≤ (l : ℝ) * (L / K) := by
      have h1 : (S₁_sub.card : ℝ) ≤ ∑ j ∈ range l, ((B₁ - j).primeFactors.card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range l) (t := fun j => (B₁ - j).primeFactors))
      calc (S₁_sub.card : ℝ) ≤ ∑ j ∈ range l, ((B₁ - j).primeFactors.card : ℝ) := h1
        _ ≤ ∑ _j ∈ range l, (L / K) := Finset.sum_le_sum fun j hj => by
            rw [mem_range] at hj; exact homega_le (B₁ - j) (by omega) (by omega)
        _ = (l : ℝ) * (L / K) := by simp
    have hc_sub2 : (S₂_sub.card : ℝ) ≤ (l : ℝ) * (L / K) := by
      have h1 : (S₂_sub.card : ℝ) ≤ ∑ j ∈ range l, ((B₂ - j).primeFactors.card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range l) (t := fun j => (B₂ - j).primeFactors))
      calc (S₂_sub.card : ℝ) ≤ ∑ j ∈ range l, ((B₂ - j).primeFactors.card : ℝ) := h1
        _ ≤ ∑ _j ∈ range l, (L / K) := Finset.sum_le_sum fun j hj => by
            rw [mem_range] at hj; exact homega_le (B₂ - j) (by omega) (by omega)
        _ = (l : ℝ) * (L / K) := by simp
    have hc1' : (S.card : ℝ) ≤ (({P₁, P₂} : Finset ℕ).card : ℝ) + ((S₁_sub.card : ℝ) + (S₂_sub.card : ℝ)) := by
      exact_mod_cast hc1
    have hpair' : (({P₁, P₂} : Finset ℕ).card : ℝ) ≤ 2 := by exact_mod_cast hpair
    linarith
  -- Bound ∏ p ∈ S, log p ≤ L^2 * exp((2 * l * log K / K) * L)
  have hprod_log_le : (∏ p ∈ S, Real.log (p : ℝ)) ≤
      L ^ 2 * Real.exp ((2 * (l : ℝ) * Real.log K / K) * L) := by
    have h1 := prod_log_le_filter_ge_three hS_prime
    set S_odd := S.filter (fun p => 3 ≤ p)
    set A_odd := ({P₁, P₂} : Finset ℕ).filter (fun p => 3 ≤ p)
    set U₁ := (range l).biUnion (fun j => (B₁ - j).primeFactors.filter (fun p => 3 ≤ p))
    set U₂ := (range l).biUnion (fun j => (B₂ - j).primeFactors.filter (fun p => 3 ≤ p))
    have hS_odd_eq : S_odd = A_odd ∪ (U₁ ∪ U₂) := by
      ext p
      simp only [S_odd, A_odd, U₁, U₂, S, S₁_sub, S₂_sub, mem_filter, mem_union, mem_biUnion]
      constructor
      · rintro ⟨hmem, h3⟩
        rcases hmem with hA | (⟨j, hj, hqj⟩ | ⟨j, hj, hqj⟩)
        · exact Or.inl ⟨hA, h3⟩
        · exact Or.inr (Or.inl ⟨j, hj, hqj, h3⟩)
        · exact Or.inr (Or.inr ⟨j, hj, hqj, h3⟩)
      · rintro (⟨hA, h3⟩ | ⟨j, hj, hqj, h3⟩ | ⟨j, hj, hqj, h3⟩)
        · exact ⟨Or.inl hA, h3⟩
        · exact ⟨Or.inr (Or.inl ⟨j, hj, hqj⟩), h3⟩
        · exact ⟨Or.inr (Or.inr ⟨j, hj, hqj⟩), h3⟩
    have hge1 : ∀ x : ℕ, 3 ≤ x → 1 ≤ Real.log (x : ℝ) := by
      intro x hx
      have h3e : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos 1) (h3e.trans (by exact_mod_cast hx))
    have hA_le : ∏ p ∈ A_odd, Real.log (p : ℝ) ≤ L ^ 2 := by
      have hle_L : ∀ p ∈ A_odd, Real.log (p : ℝ) ≤ L := by
        intro p hp
        have hmem := (mem_filter.mp hp).1
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact Real.log_le_log (by exact_mod_cast hP₁.pos) (by exact_mod_cast hP₁₂.le)
        · exact le_rfl
      calc ∏ p ∈ A_odd, Real.log (p : ℝ)
          ≤ ∏ _p ∈ A_odd, L := Finset.prod_le_prod (fun p hp => by linarith [hge1 p (mem_filter.mp hp).2]) hle_L
        _ = L ^ A_odd.card := by simp
        _ ≤ L ^ 2 := pow_le_pow_right₀ hL_ge1 ((card_le_card (filter_subset _ _)).trans card_le_two)
    have hU₁_le : ∏ p ∈ U₁, Real.log (p : ℝ) ≤ Real.exp ((l : ℝ) * (Real.log K / K) * L) := by
      refine (prod_biUnion_le_of_one_le (range l)
        (fun j => (B₁ - j).primeFactors.filter (fun p => 3 ≤ p)) (fun p => Real.log (p : ℝ))
        (fun j _ x hx => hge1 x (mem_filter.mp hx).2)).trans ?_
      calc ∏ j ∈ range l, ∏ x ∈ (B₁ - j).primeFactors.filter (fun p => 3 ≤ p), Real.log (x : ℝ)
          ≤ ∏ _j ∈ range l, Real.exp ((Real.log K / K) * L) := by
            refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx => by
              linarith [hge1 x (mem_filter.mp hx).2]) fun j hj => ?_
            rw [mem_range] at hj
            exact prod_log_odd_primeFactors_le (by omega) hL_pos
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < B₁ - j))
                (by exact_mod_cast (by omega : B₁ - j ≤ P₂)))
              hK3 (homega_le (B₁ - j) (by omega) (by omega))
        _ = (Real.exp ((Real.log K / K) * L)) ^ l := by simp
        _ = Real.exp ((l : ℝ) * (Real.log K / K) * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hU₂_le : ∏ p ∈ U₂, Real.log (p : ℝ) ≤ Real.exp ((l : ℝ) * (Real.log K / K) * L) := by
      refine (prod_biUnion_le_of_one_le (range l)
        (fun j => (B₂ - j).primeFactors.filter (fun p => 3 ≤ p)) (fun p => Real.log (p : ℝ))
        (fun j _ x hx => hge1 x (mem_filter.mp hx).2)).trans ?_
      calc ∏ j ∈ range l, ∏ x ∈ (B₂ - j).primeFactors.filter (fun p => 3 ≤ p), Real.log (x : ℝ)
          ≤ ∏ _j ∈ range l, Real.exp ((Real.log K / K) * L) := by
            refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx => by
              linarith [hge1 x (mem_filter.mp hx).2]) fun j hj => ?_
            rw [mem_range] at hj
            exact prod_log_odd_primeFactors_le (by omega) hL_pos
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < B₂ - j))
                (by exact_mod_cast (by omega : B₂ - j ≤ P₂)))
              hK3 (homega_le (B₂ - j) (by omega) (by omega))
        _ = (Real.exp ((Real.log K / K) * L)) ^ l := by simp
        _ = Real.exp ((l : ℝ) * (Real.log K / K) * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hS_odd_ge1 : ∀ x ∈ A_odd ∪ (U₁ ∪ U₂), 1 ≤ Real.log (x : ℝ) := by
      intro x hx; rw [← hS_odd_eq] at hx; exact hge1 x (mem_filter.mp hx).2
    have hU12_ge1 : ∀ x ∈ U₁ ∪ U₂, 1 ≤ Real.log (x : ℝ) :=
      fun x hx => hS_odd_ge1 x (mem_union_right _ hx)
    have h1' : ∏ p ∈ S_odd, Real.log (p : ℝ) ≤
        (∏ p ∈ A_odd, Real.log (p : ℝ)) *
        ((∏ p ∈ U₁, Real.log (p : ℝ)) * (∏ p ∈ U₂, Real.log (p : ℝ))) := by
      rw [hS_odd_eq]
      refine (prod_le_prod_union_of_one_le hS_odd_ge1).trans ?_
      exact mul_le_mul_of_nonneg_left (prod_le_prod_union_of_one_le hU12_ge1)
        (Finset.prod_nonneg fun x hx => by linarith [hge1 x (mem_filter.mp hx).2])
    refine h1.trans (h1'.trans ?_)
    have hU_nn1 : 0 ≤ ∏ p ∈ U₁, Real.log (p : ℝ) :=
      Finset.prod_nonneg fun x hx => by linarith [hU12_ge1 x (mem_union_left _ hx)]
    have hU_nn2 : 0 ≤ ∏ p ∈ U₂, Real.log (p : ℝ) :=
      Finset.prod_nonneg fun x hx => by linarith [hU12_ge1 x (mem_union_right _ hx)]
    calc (∏ p ∈ A_odd, Real.log (p : ℝ)) *
            ((∏ p ∈ U₁, Real.log (p : ℝ)) * (∏ p ∈ U₂, Real.log (p : ℝ)))
        ≤ L ^ 2 * (Real.exp ((l : ℝ) * (Real.log K / K) * L) *
            Real.exp ((l : ℝ) * (Real.log K / K) * L)) :=
          mul_le_mul hA_le (mul_le_mul hU₁_le hU₂_le hU_nn2 (Real.exp_pos _).le)
            (mul_nonneg hU_nn1 hU_nn2) (sq_nonneg L)
      _ = L ^ 2 * Real.exp ((2 * (l : ℝ) * Real.log K / K) * L) := by
          rw [← Real.exp_add]; congr 2; ring
  -- Combine 30^(S.card + 3), S.card^(9/2), and ∏ log p
  have h30_le : (30 : ℝ) ^ (S.card + 3) ≤
      (30 : ℝ) ^ 5 * Real.exp ((2 * (l : ℝ) * Real.log 30 / K) * L) := by
    have hpow_r : (30 : ℝ) ^ (S.card + 3) = (30 : ℝ) ^ ((S.card : ℝ) + 3) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [hpow_r]
    calc (30 : ℝ) ^ ((S.card : ℝ) + 3)
        ≤ (30 : ℝ) ^ (5 + 2 * (l : ℝ) * (L / K)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (30 : ℝ) ^ (5 : ℝ) * (30 : ℝ) ^ (2 * (l : ℝ) * (L / K)) :=
          Real.rpow_add (by norm_num) _ _
      _ = (30 : ℝ) ^ 5 * Real.exp ((2 * (l : ℝ) * Real.log 30 / K) * L) := by
          congr 1
          · norm_cast
          · rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 30)]
            congr 1; ring
  have hcard_le : (S.card : ℝ) ^ (9 / 2 : ℝ) ≤ (2 + 2 * (l : ℝ) / K) ^ 5 * L ^ 5 := by
    have hSc_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hS_nonempty
    have hSc_le : (S.card : ℝ) ≤ (2 + 2 * (l : ℝ) / K) * L := by
      calc (S.card : ℝ) ≤ 2 + 2 * (l : ℝ) * (L / K) := hS_card
        _ ≤ 2 * L + 2 * (l : ℝ) * (L / K) := by linarith
        _ = (2 + 2 * (l : ℝ) / K) * L := by ring
    calc (S.card : ℝ) ^ (9 / 2 : ℝ) ≤ (S.card : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hSc_ge1 (by norm_num)
      _ = (S.card : ℝ) ^ 5 := by norm_cast
      _ ≤ ((2 + 2 * (l : ℝ) / K) * L) ^ 5 := pow_le_pow_left₀ (by positivity) hSc_le 5
      _ = (2 + 2 * (l : ℝ) / K) ^ 5 * L ^ 5 := mul_pow _ _ 5
  have hexp_comb : Real.exp ((2 * (l : ℝ) * Real.log 30 / K) * L) *
      Real.exp ((2 * (l : ℝ) * Real.log K / K) * L) ≤ (P₂ : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.exp_add, Real.rpow_def_of_pos hP₂_pos]
    apply Real.exp_le_exp.mpr
    have hsum : (2 * (l : ℝ) * Real.log 30 / K) * L + (2 * (l : ℝ) * Real.log K / K) * L =
        ((2 * (l : ℝ) * (Real.log 30 + Real.log K)) / K) * L := by ring
    rw [hsum]
    calc ((2 * (l : ℝ) * (Real.log 30 + Real.log K)) / K) * L
        ≤ (1 / 2 : ℝ) * L := mul_le_mul_of_nonneg_right hK_exp hL_pos.le
      _ = L * (1 / 2 : ℝ) := by ring
  have hprod_nn : 0 ≤ ∏ p ∈ S, Real.log (p : ℝ) :=
    Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
  dsimp only [C_l]
  calc 1.4 * (30 : ℝ) ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) * (∏ p ∈ S, Real.log (p : ℝ))
      ≤ 1.4 * ((30 : ℝ) ^ 5 * Real.exp ((2 * (l : ℝ) * Real.log 30 / K) * L)) *
        ((2 + 2 * (l : ℝ) / K) ^ 5 * L ^ 5) *
        (L ^ 2 * Real.exp ((2 * (l : ℝ) * Real.log K / K) * L)) := by
        have hA := mul_le_mul_of_nonneg_left h30_le (by norm_num : (0 : ℝ) ≤ 1.4)
        have hB := mul_le_mul hA hcard_le (by positivity) (by positivity)
        exact mul_le_mul hB hprod_log_le hprod_nn (by positivity)
    _ = (1.4 * (30 : ℝ) ^ 5 * (2 + 2 * (l : ℝ) / K) ^ 5) * L ^ 7 *
        (Real.exp ((2 * (l : ℝ) * Real.log 30 / K) * L) *
         Real.exp ((2 * (l : ℝ) * Real.log K / K) * L)) := by ring
    _ ≤ (1.4 * (30 : ℝ) ^ 5 * (2 + 2 * (l : ℝ) / K) ^ 5) * L ^ 7 * (P₂ : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)

/-! ### Step 9: Main Theorems -/

/--
**Main Generalized Theorem (Erdős Problem #889, arbitrary shift `l ≥ 1`).**
Assuming Matveev's Theorem for rational primes (`MatveevPrimesBound`), for every fixed
integer `l ≥ 1` there are only finitely many natural numbers `n` with `v_l(n) = 1`.
-/
theorem erdos_889_v_l_eq_1_finite (hMatveev : MatveevPrimesBound) (l : ℕ) (hl : 1 ≤ l) :
    {n : ℕ | Erdos889.v_l l n = 1}.Finite := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK3, hK_exp⟩ := exists_K_exponent_lt_half l hl
  set T : ℕ := Nat.ceil (Real.exp (2 * K)) + 2
  have hT_ge2 : 2 ≤ T := by omega
  have hlogT_ge : 2 * K ≤ Real.log (T : ℝ) := by
    have h1 : Real.exp (2 * K) ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp (2 * K)) ≤ T))
    calc 2 * K = Real.log (Real.exp (2 * K)) := (Real.log_exp _).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨P_cheb, hP_cheb⟩ := exists_theta_linear_lower
  obtain ⟨X₀, hX₀⟩ := exists_asymptotic_cutoff l hl K hK3 T P_cheb
  set P₀ : ℕ := Nat.ceil (max X₀ 4) + 1
  have hP₀_geX₀ : X₀ ≤ (P₀ : ℝ) :=
    (le_max_left X₀ 4).trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max X₀ 4) ≤ P₀)))
  set m_max : ℕ := 2 + 2 * l * P₀
  set M_small : ℝ := max 1 (1.4 * (30 : ℝ) ^ (m_max + 3) * (m_max : ℝ) ^ (9 / 2 : ℝ) *
    (max 1 (Real.log (P₀ : ℝ))) ^ m_max)
  set U_bound : ℝ := 2 * Real.log (P₀ : ℝ) + 2 * M_small * Real.log (6 * M_small)
  set N₀ : ℕ := max (max P₀ l) (Nat.ceil (Real.exp U_bound) + 1)
  refine (Set.finite_Iic N₀).subset fun n hn => ?_
  change Erdos889.v_l l n = 1 at hn
  change n ≤ N₀
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, v_l_zero l hl] at hn
    exact zero_ne_one hn
  by_cases hsmall_n : n ≤ max P₀ l
  · exact le_trans hsmall_n (le_max_left _ _)
  push Not at hsmall_n
  have hn_gt_P₀ : P₀ < n := lt_of_le_of_lt (le_max_left _ _) hsmall_n
  have hn_gt_l : l < n := lt_of_le_of_lt (le_max_right _ _) hsmall_n
  set M := ∏ j ∈ range l, (n + j)
  have hM_ne0 : M ≠ 0 := (Finset.prod_pos fun j _ => by omega).ne'
  obtain ⟨P₁, P₂, hP₁, hP₂, hP₁₂, hP₁_nd, hP₂_nd, hmin₁, hmin₂⟩ :=
    exists_two_least_nondiv_primes M hM_ne0
  set B₁ := P₁ - n % P₁
  set B₂ := P₂ - n % P₂
  have ⟨hB₁_ge, hB₁_lt, hP₁_dvd⟩ := shift_ge_l hP₁ hP₁_nd hl
  have ⟨hB₂_ge, hB₂_lt, hP₂_dvd⟩ := shift_ge_l hP₂ hP₂_nd hl
  have hB_ne : B₁ ≠ B₂ := shift_ne hl hn hP₁ hP₂ hP₁₂ hB₁_ge hB₁_lt hP₁_dvd hP₂_dvd
  set S₁_sub := (range l).biUnion (fun j => (B₁ - j).primeFactors)
  set S₂_sub := (range l).biUnion (fun j => (B₂ - j).primeFactors)
  set S : Finset ℕ := ({P₁, P₂} : Finset ℕ) ∪ (S₁_sub ∪ S₂_sub)
  have hS_nonempty : S.Nonempty := ⟨P₁, mem_union_left _ (mem_insert_self P₁ {P₂})⟩
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, S₁_sub, S₂_sub, mem_union, mem_insert, mem_singleton, mem_biUnion] at hp
    rcases hp with (rfl | rfl) | (⟨j, _, hj⟩ | ⟨j, _, hj⟩)
    · exact hP₁
    · exact hP₂
    · exact Nat.prime_of_mem_primeFactors hj
    · exact Nat.prime_of_mem_primeFactors hj
  have hX₁_sub : (n + B₁).primeFactors ⊆ S := by
    intro q hq
    rcases prime_support_X1 hn hP₁ hB₁_ge hB₁_lt hP₁_dvd hmin₁ hq with hqP | ⟨j, hj, hqj⟩
    · rw [hqP]; exact mem_union_left _ (mem_insert_self P₁ {P₂})
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨j, hj, hqj⟩))
  have hX₂_sub : (n + B₂).primeFactors ⊆ S := by
    intro q hq
    rcases prime_support_X2 hn hP₂ hB₂_ge hB₂_lt hP₂_dvd hmin₂ hq with hqP₁ | hqP₂ | ⟨j, hj, hqj⟩
    · rw [hqP₁]; exact mem_union_left _ (mem_insert_self P₁ {P₂})
    · rw [hqP₂]; exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self P₂))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hqj⟩))
  by_cases hP₂_big : P₀ ≤ P₂
  · exfalso
    have hP₂_geX₀ : X₀ ≤ (P₂ : ℝ) := hP₀_geX₀.trans (by exact_mod_cast hP₂_big)
    obtain ⟨hP₂_min, hM_le, hcontra, hlog_lt1, hlog_lt2, hlog_lt3⟩ := hX₀ (P₂ : ℝ) hP₂_geX₀
    have hP₂_ge_cheb : P_cheb ≤ P₂ := by
      have : (P_cheb : ℝ) ≤ (P₂ : ℝ) := (le_max_left _ _).trans hP₂_min
      exact_mod_cast this
    have hP₂_ge_l : l ≤ P₂ := by
      have : (l : ℝ) ≤ (P₂ : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hP₂_min
      exact_mod_cast this
    have hP₂_ge_exp : Real.exp (max 1 (2 * K * (T : ℝ))) ≤ (P₂ : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hP₂_min
    have hP₂_ge4 : (4 : ℝ) ≤ (P₂ : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hP₂_min
    have hcheb_P₂ := hP_cheb P₂ hP₂_ge_cheb
    have htheta_ub := theta_le_log_bound hn_pos hP₁.pos hP₁₂ hmin₂
    have hl_lognl : (Real.log 2 / 4) * (P₂ : ℝ) ≤ (l : ℝ) * Real.log ((n + l : ℕ) : ℝ) := by
      linarith
    have hP₂_le_n : P₂ ≤ n := by
      by_contra hlt
      push Not at hlt
      have hnl_le : ((n + l : ℕ) : ℝ) ≤ 2 * (P₂ : ℝ) := by
        have : n + l ≤ 2 * P₂ := by omega
        exact_mod_cast this
      have : (l : ℝ) * Real.log ((n + l : ℕ) : ℝ) ≤ (l : ℝ) * Real.log (2 * (P₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hnl_le) hl_pos.le
      have : (Real.log 2 / 4) * (P₂ : ℝ) ≤ (Real.log 2 / 8) * (P₂ : ℝ) := by linarith
      nlinarith
    have hlogn_lb : (Real.log 2 / (8 * (l : ℝ))) * (P₂ : ℝ) ≤ Real.log (n : ℝ) := by
      have hnl_le_2n : ((n + l : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : n + l ≤ 2 * n := by omega
        exact_mod_cast this
      have hlog_nl : Real.log ((n + l : ℕ) : ℝ) ≤ Real.log 2 + Real.log (n : ℝ) := by
        calc Real.log ((n + l : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
              Real.log_le_log (by positivity) hnl_le_2n
          _ = Real.log 2 + Real.log (n : ℝ) := Real.log_mul (by norm_num) (by positivity)
      have hstep : (Real.log 2 / 8) * (P₂ : ℝ) ≤ (l : ℝ) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_nl hl_pos.le
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (l : ℝ))]
      linarith
    have hM_val_le := (bound_M_val_large_P2 hl hK3 hT_ge2 hK_exp hlogT_ge hP₁ hP₂ hP₁₂
      hB₁_ge hB₁_lt hB₂_ge hB₂_lt hP₂_ge_exp).trans hM_le
    have hmat := matveev_ratio_bound hMatveev hP₂ hP₁₂ hP₂_le_n
      (by omega) hB₁_lt (by omega) hB₂_lt hB_ne hS_nonempty hS_prime hX₁_sub hX₂_sub
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have : 0 < (Real.log 2 / (8 * (l : ℝ))) * (P₂ : ℝ) := by positivity
      linarith
    have hP₂34_ge1 : 1 ≤ (P₂ : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hlog3_nn : 0 ≤ 1 + Real.log (3 * Real.log (n : ℝ)) := by
      have h1 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith [Real.log_le_log (by norm_num) hn2, Real.log_two_gt_d9]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 * Real.log (n : ℝ) by linarith)]
    have hineq_big : Real.log (n : ℝ) - Real.log (P₂ : ℝ) <
        (P₂ : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log (3 * Real.log (n : ℝ))) :=
      lt_of_lt_of_le hmat (mul_le_mul_of_nonneg_right hM_val_le hlog3_nn)
    have hdec := log_decouple hlogn_pos hP₂34_ge1 hineq_big
    linarith
  · push Not at hP₂_big
    have hP₂_le_n : P₂ ≤ n := le_of_lt (lt_trans hP₂_big hn_gt_P₀)
    have hmat := matveev_ratio_bound hMatveev hP₂ hP₁₂ hP₂_le_n
      (by omega) hB₁_lt (by omega) hB₂_lt hB_ne hS_nonempty hS_prime hX₁_sub hX₂_sub
    have hS_le_m : S.card ≤ m_max := by
      have h1 : S.card ≤ ({P₁, P₂} : Finset ℕ).card + (S₁_sub.card + S₂_sub.card) :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
      have hsub1 : S₁_sub.card ≤ l * P₀ := by
        calc S₁_sub.card ≤ ∑ j ∈ range l, (B₁ - j).primeFactors.card := card_biUnion_le
          _ ≤ ∑ _j ∈ range l, P₀ := Finset.sum_le_sum fun j hj => by
              rw [mem_range] at hj
              have hsub : (B₁ - j).primeFactors ⊆ range P₀ := fun p hp => by
                rw [mem_range]
                have hd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
                omega
              exact (card_le_card hsub).trans (by simp)
          _ = l * P₀ := by simp
      have hsub2 : S₂_sub.card ≤ l * P₀ := by
        calc S₂_sub.card ≤ ∑ j ∈ range l, (B₂ - j).primeFactors.card := card_biUnion_le
          _ ≤ ∑ _j ∈ range l, P₀ := Finset.sum_le_sum fun j hj => by
              rw [mem_range] at hj
              have hsub : (B₂ - j).primeFactors ⊆ range P₀ := fun p hp => by
                rw [mem_range]
                have hd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
                omega
              exact (card_le_card hsub).trans (by simp)
          _ = l * P₀ := by simp
      have hpair : ({P₁, P₂} : Finset ℕ).card ≤ 2 := card_le_two
      have hmul2 : 2 * l * P₀ = l * P₀ + l * P₀ := by ring
      dsimp only [m_max]; omega
    have hp_le_P₀ : ∀ p ∈ S, p ≤ P₀ := by
      intro p hp
      simp only [S, S₁_sub, S₂_sub, mem_union, mem_insert, mem_singleton, mem_biUnion] at hp
      rcases hp with (rfl | rfl) | (⟨j, hj, hqj⟩ | ⟨j, hj, hqj⟩)
      · omega
      · omega
      · rw [mem_range] at hj
        have hd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqj)
        omega
      · rw [mem_range] at hj
        have hd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hqj)
        omega
    have hM_le_small : 1.4 * (30 : ℝ) ^ (S.card + 3) * (S.card : ℝ) ^ (9 / 2 : ℝ) *
        (∏ p ∈ S, Real.log (p : ℝ)) ≤ M_small := by
      have hprod_le : (∏ p ∈ S, Real.log (p : ℝ)) ≤ (max 1 (Real.log (P₀ : ℝ))) ^ m_max := by
        calc ∏ p ∈ S, Real.log (p : ℝ)
            ≤ ∏ _p ∈ S, max 1 (Real.log (P₀ : ℝ)) := by
              refine Finset.prod_le_prod (fun p hp =>
                Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)) fun p hp => ?_
              exact (Real.log_le_log (by exact_mod_cast (hS_prime p hp).pos)
                (by exact_mod_cast hp_le_P₀ p hp)).trans (le_max_right _ _)
          _ = (max 1 (Real.log (P₀ : ℝ))) ^ S.card := by simp
          _ ≤ (max 1 (Real.log (P₀ : ℝ))) ^ m_max :=
              pow_le_pow_right₀ (le_max_left _ _) hS_le_m
      have h30 : (30 : ℝ) ^ (S.card + 3) ≤ (30 : ℝ) ^ (m_max + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hcard_r : (S.card : ℝ) ^ (9 / 2 : ℝ) ≤ (m_max : ℝ) ^ (9 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_m) (by norm_num)
      have hprod_nn : 0 ≤ ∏ p ∈ S, Real.log (p : ℝ) :=
        Finset.prod_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (hS_prime p hp).one_le)
      refine le_trans ?_ (le_max_right _ _)
      have hA := mul_le_mul_of_nonneg_left h30 (by norm_num : (0 : ℝ) ≤ 1.4)
      have hB := mul_le_mul hA hcard_r (by positivity) (by positivity)
      exact mul_le_mul hB hprod_le hprod_nn (by positivity)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hlog3_nn : 0 ≤ 1 + Real.log (3 * Real.log (n : ℝ)) := by
      have h1 : (1 / 2 : ℝ) < Real.log (n : ℝ) := by
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        linarith [Real.log_le_log (by norm_num) hn2, Real.log_two_gt_d9]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 * Real.log (n : ℝ) by linarith)]
    have hlogP₂_le : Real.log (P₂ : ℝ) ≤ Real.log (P₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hP₂.pos) (by exact_mod_cast hP₂_big.le)
    have hineq : Real.log (n : ℝ) - Real.log (P₀ : ℝ) <
        M_small * (1 + Real.log (3 * Real.log (n : ℝ))) := by
      have hstep := lt_of_lt_of_le hmat (mul_le_mul_of_nonneg_right hM_le_small hlog3_nn)
      linarith
    have hlogn_lt : Real.log (n : ℝ) < U_bound :=
      log_decouple hlogn_pos (le_max_left _ _) hineq
    have hn_lt_exp : (n : ℝ) < Real.exp U_bound := by
      rw [← Real.exp_log (show (0 : ℝ) < (n : ℝ) by positivity)]
      exact Real.exp_lt_exp.mpr hlogn_lt
    have hn_le_ceil : n ≤ Nat.ceil (Real.exp U_bound) :=
      Nat.le_ceil _ |> fun h => by
        exact_mod_cast (le_trans hn_lt_exp.le h)
    exact le_trans (by omega : n ≤ Nat.ceil (Real.exp U_bound) + 1) (le_max_right _ _)

/--
**Erdős Problem #889 (`erdos_889.variants.v1_eq_1_finite`).**
Assuming Matveev's Theorem for rational primes (`MatveevPrimesBound`),
there are only finitely many `n : ℕ` with `v_1(n) = 1`.
-/
theorem erdos_889_v1_eq_1_finite (hMatveev : MatveevPrimesBound) :
    {n : ℕ | Erdos889.v_l 1 n = 1}.Finite :=
  erdos_889_v_l_eq_1_finite hMatveev 1 le_rfl

/-- Every positive integer `n ≥ 1` satisfies `1 ≤ v_l(n)` for every `l`. -/
lemma one_le_v_l {l n : ℕ} (hn : 1 ≤ n) : (1 : ℕ∞) ≤ Erdos889.v_l l n := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (n + l + 1)
  have hk_ge : l ≤ p - n := by omega
  have hnk : n + (p - n) = p := by omega
  have hp_mem : p ∈ (n + (p - n)).primeFactors.filter (fun q => p - n < q) := by
    rw [mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, by rw [hnk], by rw [hnk]; exact hp.ne_zero⟩, by omega⟩
  have hv_ge1 : 1 ≤ Erdos889.v n (p - n) := by
    rw [v_eq_card_primeFactors_gt]
    exact Finset.card_pos.mpr ⟨p, hp_mem⟩
  have hle : (Erdos889.v n (p - n) : ℕ∞) ≤ Erdos889.v_l l n := by
    unfold Erdos889.v_l
    exact le_iSup₂_of_le (p - n) hk_ge le_rfl
  exact le_trans (by exact_mod_cast hv_ge1) hle

/--
**Corollary (Erdős–Selfridge 1967, arbitrary shift `l ≥ 1`).**
For every fixed `l ≥ 1`, `v_l(n) ≥ 2` for all sufficiently large `n`.
In particular, `v_1(n) ≥ 2` for all sufficiently large `n`.
-/
theorem erdos_889_v_l_eventually_ge_two (hMatveev : MatveevPrimesBound) (l : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ n in atTop, (2 : ℕ∞) ≤ Erdos889.v_l l n := by
  have hfin := erdos_889_v_l_eq_1_finite hMatveev l hl
  obtain ⟨N, hN⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨max N 1 + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hge1 : (1 : ℕ∞) ≤ Erdos889.v_l l n := one_le_v_l hn1
  have hne1 : Erdos889.v_l l n ≠ 1 := by
    intro heq
    have hle : n ≤ N := hN heq
    omega
  cases hval : Erdos889.v_l l n with
  | top => simp
  | coe m =>
    rw [hval] at hge1 hne1
    have hm_ge1 : 1 ≤ m := by exact_mod_cast hge1
    have hm_ne1 : m ≠ 1 := by exact_mod_cast hne1
    have hm_ge2 : 2 ≤ m := by omega
    exact_mod_cast hm_ge2

#print axioms erdos_889_v_l_eq_1_finite
#print axioms erdos_889_v1_eq_1_finite
#print axioms erdos_889_v_l_eventually_ge_two

end Erdos889Proof
