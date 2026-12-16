import Mathlib

/-!
# Mertens-type bounds with explicit constants (Erdős 872 Theorem A, Lemma 2.1)

This file formalizes Lemma 2.1 of the effective-rate proof with fully explicit constants:

* `sum_log_div_prime_le` (E2): for `n ≥ 2`, `∑_{p ≤ n} (log p)/p ≤ log n + log 4`;
* `primeReciprocalSum_le_loglog` (E3): for real `x ≥ 2`,
  `∑_{p ≤ x} 1/p ≤ log (log x) + 337/100`;
* `shiftedPrimeReciprocalSum_le` (E4): for real `B ≥ 2`,
  `∑_{p ≤ B} 1/(p − 3/2) ≤ log (log B) + 551/100`.

E2 uses `∑_{p≤n} ⌊n/p⌋·log p ≤ ∑_{k≤n} log k ≤ n·log n` (the product of the distinct
prime divisors of `k` divides `k`) together with Chebyshev's `θ(n) ≤ n·log 4`.  E3 is
Abel summation (`Mathlib`'s `sum_mul_eq_sub_integral_mul₁`) applied to the weighted
prime indicator `c n = if n.Prime then log n / n else 0` with `f t = 1/log t` — the
pen's route through `R(t) = ∑_{p≤t} (log p)/p`, which keeps every constant explicit.
The final constant `3 − log log 2 ≤ 337/100` reduces to `log 2 ≥ 173/250` and
`log (250/173) ≤ 37/100`, i.e. to the exact rational comparisons
`(2.7182818286 : ℝ)^173 ≤ 2^250` and `(250/173)^100 ≤ (2.7182818283 : ℝ)^37`, both
machine-checked by `norm_num` via the 10-digit bounds `2.7182818283 < e < 2.7182818286`.
-/

namespace Erdos872R177.ThmA

noncomputable section

/-! ### Numeric lemmas about `log 2` -/

/-- `log 2 ≥ 173/250`, from `e < 2.7182818286` and `(2.7182818286)^173 ≤ 2^250`. -/
theorem log_two_ge_173_250 : (173 / 250 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hpow : (Real.exp 1 : ℝ) ^ 173 ≤ (2 : ℝ) ^ 250 :=
    (pow_le_pow_left₀ (by positivity) he 173).trans (by norm_num)
  have h : (173 : ℝ) ≤ 250 * Real.log 2 := by
    have h0 := Real.log_le_log_iff (by positivity) (by positivity) |>.mpr hpow
    rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h0
    exact h0
  linarith

/-- `log (250/173) ≤ 37/100`, from `(250/173)^100 ≤ (2.7182818283)^37 ≤ e^37`. -/
private theorem log_250_173_le_37_100 : Real.log (250 / 173 : ℝ) ≤ 37 / 100 := by
  have he : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have hpow : (250 / 173 : ℝ) ^ 100 ≤ (2.7182818283 : ℝ) ^ 37 := by norm_num
  have htot : (250 / 173 : ℝ) ^ 100 ≤ (Real.exp 1 : ℝ) ^ 37 :=
    hpow.trans (pow_le_pow_left₀ (by positivity) he 37)
  have h : (100 : ℝ) * Real.log (250 / 173 : ℝ) ≤ 37 := by
    have h0 := Real.log_le_log_iff (by positivity) (by positivity) |>.mpr htot
    rw [Real.log_pow, Real.log_pow, Real.log_exp, mul_one] at h0
    exact h0
  linarith

/-! ### E2: the weighted prime logarithm sum -/

/-- **Lemma 2.1, first part** (E2): for `n ≥ 2`,
`∑_{p ≤ n} (log p)/p ≤ log n + log 4`. -/
theorem sum_log_div_prime_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (Finset.Icc 2 n).filter (fun p => p.Prime), Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  set P : Finset ℕ := (Finset.Icc 2 n).filter (fun p => p.Prime) with hP
  have hmem : ∀ p ∈ P, 2 ≤ p ∧ p.Prime := by
    intro p hp
    rw [hP] at hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_Icc.mp h1.1
    exact ⟨h2.1, h1.2⟩
  have hnR : (0 : ℝ) < (n : ℝ) :=
    by exact_mod_cast lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hn
  -- Division with remainder: `(n : ℝ)/p ≤ ⌊n/p⌋ + 1`.
  have hdiv : ∀ p ∈ P, (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
    intro p hp
    have hp2p : 2 ≤ p := (hmem p hp).1
    have hp0 : (0 : ℝ) < (p : ℝ) :=
      by exact_mod_cast lt_of_lt_of_le zero_lt_two hp2p
    have hmod : n % p < p := Nat.mod_lt n (lt_of_lt_of_le zero_lt_two hp2p)
    have h0 : ((p * (n / p) + n % p : ℕ) : ℝ) = (n : ℝ) :=
      congrArg Nat.cast (Nat.div_add_mod n p)
    have hr : ((n % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
    push_cast at h0
    rw [mul_comm] at h0
    rw [div_le_iff₀ hp0, add_mul, one_mul]
    linarith
  -- Multiply the target sum by `n` and split off the floor terms.
  have hmul : (n : ℝ) * (∑ p ∈ P, Real.log p / p) = ∑ p ∈ P, (n : ℝ) / p * Real.log p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hlognn : ∀ p ∈ P, (0 : ℝ) ≤ Real.log p := fun p hp =>
    Real.log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (by exact_mod_cast (hmem p hp).1))
  have hsplit : ∑ p ∈ P, (n : ℝ) / p * Real.log p ≤
      ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ P, Real.log p := by
    calc ∑ p ∈ P, (n : ℝ) / p * Real.log p
        ≤ ∑ p ∈ P, (((n / p : ℕ) : ℝ) + 1) * Real.log p :=
          Finset.sum_le_sum fun p hp =>
            mul_le_mul_of_nonneg_right (hdiv p hp) (hlognn p hp)
      _ = ∑ p ∈ P, (((n / p : ℕ) : ℝ) * Real.log p + Real.log p) :=
          Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ P, Real.log p :=
          Finset.sum_add_distrib
  -- Each `⌊n/p⌋` counts the multiples of `p` up to `n`.
  have hmult : ∀ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p =
      ∑ k ∈ (Finset.Ioc 0 n).filter (fun k => p ∣ k), (Real.log p : ℝ) := by
    intro p hp
    simp only [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  -- The product of the distinct prime divisors of `k` divides `k`.
  have hproddvd : ∀ k ∈ Finset.Ioc 0 n, (∏ q ∈ P.filter (fun q => q ∣ k), q) ∣ k := by
    intro k hk
    have hk0 : k ≠ 0 := ne_of_gt (Finset.mem_Ioc.mp hk).1
    have hsub : P.filter (fun q => q ∣ k) ⊆ k.factorization.support := by
      intro q hq
      have hqk := Finset.mem_filter.mp hq
      exact (Finsupp.mem_support_iff).mpr
        (ne_of_gt (Nat.Prime.factorization_pos_of_dvd (hmem q hqk.1).2 hk0 hqk.2))
    have step1 : (∏ q ∈ P.filter (fun q => q ∣ k), q) ∣
        ∏ q ∈ P.filter (fun q => q ∣ k), q ^ k.factorization q := by
      refine Finset.prod_dvd_prod_of_dvd (fun q => q) (fun q => q ^ k.factorization q) ?_
      intro q hq
      have hqk := Finset.mem_filter.mp hq
      exact dvd_pow_self q
        (ne_of_gt (Nat.Prime.factorization_pos_of_dvd (hmem q hqk.1).2 hk0 hqk.2))
    have step2 : (∏ q ∈ P.filter (fun q => q ∣ k), q ^ k.factorization q) ∣
        ∏ q ∈ k.factorization.support, q ^ k.factorization q :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have step3 : ∏ q ∈ k.factorization.support, q ^ k.factorization q = k :=
      Nat.factorization_prod_pow_eq_self hk0
    exact step1.trans (step2.trans (by rw [step3]))
  -- Swap the sums and bound termwise by `log k`.
  have hperk : ∀ k ∈ Finset.Ioc 0 n,
      ∑ p ∈ P.filter (fun q => q ∣ k), (Real.log p : ℝ) ≤ Real.log (k : ℝ) := by
    intro k hk
    have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hk).1
    have hprod := hproddvd k hk
    have hle : (∏ p ∈ P.filter (fun q => q ∣ k), (p : ℝ)) ≤ (k : ℝ) := by
      have h : ((∏ p ∈ P.filter (fun q => q ∣ k), p : ℕ) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_dvd (Finset.mem_Ioc.mp hk).1 hprod)
      rw [Nat.cast_prod] at h
      exact h
    have hposR : ∀ p ∈ P.filter (fun q => q ∣ k), (0 : ℝ) < (p : ℝ) := by
      intro p hp
      exact_mod_cast Nat.Prime.pos (hmem p (Finset.mem_filter.mp hp).1).2
    have hpprod : (0 : ℝ) < ∏ p ∈ P.filter (fun q => q ∣ k), (p : ℝ) :=
      Finset.prod_pos hposR
    calc ∑ p ∈ P.filter (fun q => q ∣ k), Real.log p
        = Real.log (∏ p ∈ P.filter (fun q => q ∣ k), (p : ℝ)) :=
          (Real.log_prod (fun p hp => ne_of_gt (hposR p hp))).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log_iff hpprod hk1 |>.mpr hle
  have hswap : ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p ≤ (n : ℝ) * Real.log (n : ℝ) := by
    calc ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p
        = ∑ p ∈ P, ∑ k ∈ (Finset.Ioc 0 n).filter (fun k => p ∣ k), (Real.log p : ℝ) :=
          Finset.sum_congr rfl fun p hp => hmult p hp
      _ = ∑ p ∈ P, ∑ k ∈ Finset.Ioc 0 n, (if p ∣ k then (Real.log p : ℝ) else 0) :=
          Finset.sum_congr rfl fun p _ =>
            Finset.sum_filter (fun k => p ∣ k) (fun _ => (Real.log p : ℝ))
      _ = ∑ k ∈ Finset.Ioc 0 n, ∑ p ∈ P, (if p ∣ k then (Real.log p : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Ioc 0 n, ∑ p ∈ P.filter (fun q => q ∣ k), (Real.log p : ℝ) :=
          Finset.sum_congr rfl fun k _ =>
            (Finset.sum_filter (fun q => q ∣ k) (fun q => (Real.log q : ℝ))).symm
      _ ≤ ∑ k ∈ Finset.Ioc 0 n, Real.log (k : ℝ) := Finset.sum_le_sum hperk
      _ ≤ ∑ _k ∈ Finset.Ioc 0 n, Real.log (n : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk0 : 0 < k := (Finset.mem_Ioc.mp hk).1
          have hkn : k ≤ n := (Finset.mem_Ioc.mp hk).2
          rcases Nat.lt_or_ge k 2 with hk1 | hk2
          · have hk' : k = 1 := by omega
            subst hk'
            simp only [Nat.cast_one, Real.log_one]
            exact Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) hn)
          · exact Real.log_le_log_iff (by exact_mod_cast hk0) hnR |>.mpr
              (by exact_mod_cast hkn)
      _ = (Finset.Ioc 0 n).card • Real.log (n : ℝ) := Finset.sum_const _
      _ = (n : ℝ) * Real.log (n : ℝ) := by
          rw [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
  -- `∑ log p = θ n ≤ n log 4`.
  have hthetaEq : ∑ p ∈ P, (Real.log p : ℝ) = Chebyshev.theta (n : ℝ) := by
    rw [hP, Chebyshev.theta, Nat.floor_natCast]
    congr 1
    apply Finset.ext; intro p
    constructor
    · intro hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Icc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, h2.2⟩, h1.2⟩
    · intro hp
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_Ioc.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.Prime.two_le h1.2, h2.2⟩, h1.2⟩
  have htheta : ∑ p ∈ P, (Real.log p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    rw [hthetaEq]
    exact Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
  -- Combine and divide by `n`.
  have hcomb : (n : ℝ) * (∑ p ∈ P, Real.log p / p) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by
    calc (n : ℝ) * (∑ p ∈ P, Real.log p / p) = ∑ p ∈ P, (n : ℝ) / p * Real.log p := hmul
      _ ≤ ∑ p ∈ P, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ P, Real.log p := hsplit
      _ ≤ (n : ℝ) * Real.log (n : ℝ) + Real.log 4 * (n : ℝ) := by linarith [hswap, htheta]
      _ = (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by ring
  exact le_of_mul_le_mul_left hcomb hnR

/-! ### Helpers for E3 -/

/-- A sum over `Icc 0 m` equals the sum over `Icc 2 m` when the `0`- and `1`-terms vanish. -/
private theorem ite_sum_Icc0_eq (m : ℕ) (hm : 2 ≤ m) {F : ℕ → ℝ} (h0 : F 0 = 0) (h1 : F 1 = 0) :
    ∑ n ∈ Finset.Icc 0 m, F n = ∑ n ∈ Finset.Icc 2 m, F n := by
  have hkey : Finset.Icc 0 m = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨h0j, hmj⟩
      rcases lt_or_ge j 2 with hj | hj
      · omega
      · exact Or.inr (Or.inr ⟨hj, hmj⟩)
    · rintro (h | h | ⟨h2, hmj⟩)
      · omega
      · omega
      · omega
  rw [hkey, Finset.sum_insert (by simp : ¬ (0 : ℕ) ∈ insert 1 (Finset.Icc 2 m)),
    Finset.sum_insert (by simp : ¬ (1 : ℕ) ∈ Finset.Icc 2 m), h0, h1]
  ring

/-- E2 in the ite-`Icc 0` form used by Abel summation. -/
private theorem sum_log_div_prime_le_ite (m : ℕ) (hm : 2 ≤ m) :
    ∑ n ∈ Finset.Icc 0 m, (if n.Prime then (Real.log n : ℝ) / n else 0)
      ≤ Real.log m + Real.log 4 := by
  rw [ite_sum_Icc0_eq m hm (F := fun n => if n.Prime then (Real.log n : ℝ) / n else 0)
    (by simp [Nat.not_prime_zero]) (by simp [Nat.not_prime_one]), ← Finset.sum_filter]
  exact sum_log_div_prime_le m hm

/-- `∫ 1/(t·log t) = log log b − log log a` on `1 < a ≤ b` (copied from the r177
development's `A3/PrimeReciprocal.lean`). -/
private theorem integral_one_div_mul_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, 1 / (t * Real.log t)) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (Real.log t)
  let f' : ℝ → ℝ := fun t ↦ 1 / (t * Real.log t)
  have hderiv : Set.EqOn (deriv f) f' (Set.uIcc a b) := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    change deriv (fun y : ℝ ↦ Real.log (Real.log y)) t = 1 / (t * Real.log t)
    convert (Real.hasDerivAt_log ht0).log hlog0 |>.deriv using 1
    field
  have hdiff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ((Real.hasDerivAt_log ht0).log hlog0).differentiableAt
  have hcont : ContinuousOn f' (Set.uIcc a b) := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt <| by
      simp only [f']
      exact continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log ht0))
        (mul_ne_zero ht0 hlog0)
  have hf'int : IntervalIntegrable f' MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable hcont
  have hdint : IntervalIntegrable (deriv f) MeasureTheory.volume a b :=
    hf'int.congr (hderiv.symm.mono Set.uIoc_subset_uIcc)
  calc
    (∫ t in a..b, 1 / (t * Real.log t)) = ∫ t in a..b, f' t := by rfl
    _ = ∫ t in a..b, deriv f t :=
      intervalIntegral.integral_congr hderiv.symm
    _ = f b - f a := intervalIntegral.integral_deriv_eq_sub hdiff hdint
    _ = Real.log (Real.log b) - Real.log (Real.log a) := by rfl

/-- `∫ 1/(t·log²t) = 1/log a − 1/log b` on `1 < a ≤ b` (antiderivative `−(log t)⁻¹`). -/
private theorem integral_one_div_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫ t in a..b, 1 / (t * Real.log t ^ 2)) = 1 / Real.log a - 1 / Real.log b := by
  let f : ℝ → ℝ := fun t ↦ -(Real.log t)⁻¹
  let f' : ℝ → ℝ := fun t ↦ 1 / (t * Real.log t ^ 2)
  have hmem : ∀ t ∈ Set.uIcc a b, 1 < t := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht <;> linarith
  have hderiv : Set.EqOn (deriv f) f' (Set.uIcc a b) := by
    intro t ht
    have ht1 := hmem t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    change deriv (fun y : ℝ ↦ -(Real.log y)⁻¹) t = 1 / (t * Real.log t ^ 2)
    rw [show deriv (fun y : ℝ ↦ -(Real.log y)⁻¹) t = _ from
      ((Real.hasDerivAt_log ht0).inv hlog0).neg.deriv]
    field
  have hdiff : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 := hmem t ht
    exact (((Real.hasDerivAt_log (by linarith : t ≠ 0)).inv
      (Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith))).neg).differentiableAt
  have hcont : ContinuousOn f' (Set.uIcc a b) := by
    intro t ht
    have ht1 := hmem t ht
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt <| by
      simp only [f']
      exact continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlog0))
  have hf'int : IntervalIntegrable f' MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable hcont
  have hdint : IntervalIntegrable (deriv f) MeasureTheory.volume a b :=
    hf'int.congr (hderiv.symm.mono Set.uIoc_subset_uIcc)
  calc
    (∫ t in a..b, 1 / (t * Real.log t ^ 2)) = ∫ t in a..b, f' t := by rfl
    _ = ∫ t in a..b, deriv f t :=
      intervalIntegral.integral_congr hderiv.symm
    _ = f b - f a := intervalIntegral.integral_deriv_eq_sub hdiff hdint
    _ = -(Real.log b)⁻¹ - -(Real.log a)⁻¹ := by rfl
    _ = 1 / Real.log a - 1 / Real.log b := by field

/-! ### E3: Mertens' second theorem, explicit -/

/-- For primes, the `Icc 0 m` and `Icc 2 m` filter sets agree. -/
private theorem primeFilter_Icc0_eq_Icc2 (m : ℕ) :
    (Finset.Icc 0 m).filter (fun p => p.Prime) = (Finset.Icc 2 m).filter (fun p => p.Prime) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, hmj⟩, hp⟩
    exact ⟨⟨hp.two_le, hmj⟩, hp⟩
  · rintro ⟨⟨h2j, hmj⟩, hp⟩
    exact ⟨⟨by omega, hmj⟩, hp⟩

/-- E3: `Σ_{p ≤ x} 1/p ≤ log log x + 3.37` for `x ≥ 2` (Lemma 2.1, second part). -/
theorem primeReciprocalSum_le_loglog (x : ℝ) (hx : 2 ≤ x) :
    ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime), (1 : ℝ) / p
      ≤ Real.log (Real.log x) + 337 / 100 := by
  have hfloor2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hlogxpos : (0 : ℝ) < Real.log x := Real.log_pos hx1
  have hlogx0 : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog20 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]
    ring
  set c : ℕ → ℝ := fun k => if k.Prime then (Real.log k : ℝ) / k else 0 with hc
  have hc0 : c 0 = 0 := by simp [hc, Nat.not_prime_zero]
  have hc1 : c 1 = 0 := by simp [hc, Nat.not_prime_one]
  have hRgen : ∀ m : ℕ, 2 ≤ m → ∑ k ∈ Finset.Icc 0 m, c k ≤ Real.log (m : ℝ) + Real.log 4 := by
    intro m hm
    simp only [hc, ← Finset.sum_filter, primeFilter_Icc0_eq_Icc2]
    exact sum_log_div_prime_le m hm
  have hR : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k ≤ Real.log x + Real.log 4 := by
    have h3 : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := by
      have hpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := lt_of_lt_of_le zero_lt_two (by exact_mod_cast hfloor2)
      rw [Real.log_le_log_iff hpos (by linarith : (0 : ℝ) < x)]
      exact Nat.floor_le (by linarith)
    linarith [hRgen ⌊x⌋₊ hfloor2]
  have hterm : ∀ k : ℕ, ((Real.log k : ℝ)⁻¹) * c k = if k.Prime then (1 : ℝ) / k else 0 := by
    intro k
    simp only [hc]
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp [Nat.not_prime_zero, Nat.not_prime_one]
    · have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hlogk : Real.log k ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
      by_cases hp : k.Prime
      · rw [if_pos hp, if_pos hp]
        field_simp
      · rw [if_neg hp, if_neg hp]
        ring
  have hLHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((Real.log k : ℝ)⁻¹) * c k
      = ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime), (1 : ℝ) / p := by
    have h1 : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((Real.log k : ℝ)⁻¹) * c k
        = ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (if k.Prime then (1 : ℝ) / k else 0) :=
      Finset.sum_congr rfl fun k _ => hterm k
    rw [h1, ← Finset.sum_filter, primeFilter_Icc0_eq_Icc2]
  have hA : ((Real.log x)⁻¹) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
      ≤ 1 + Real.log 4 / Real.log x := by
    have h1 : ((Real.log x)⁻¹) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
        ≤ ((Real.log x)⁻¹) * (Real.log x + Real.log 4) :=
      mul_le_mul_of_nonneg_left hR (inv_pos.mpr hlogxpos).le
    have h2 : ((Real.log x)⁻¹) * (Real.log x + Real.log 4)
        = 1 + Real.log 4 / Real.log x := by
      rw [inv_eq_one_div (Real.log x)]
      field_simp
    rw [h2] at h1
    exact h1
  have h2x : (2 : ℝ) ≤ x := by linarith
  have hbridge : ∀ F : ℝ → ℝ, ∫ t in Set.Ioc 2 x, F t = ∫ t in (2 : ℝ)..x, F t :=
    fun F => (intervalIntegral.integral_of_le h2x).symm
  have hdiff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ (fun t : ℝ => (Real.log t)⁻¹) t := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ((Real.hasDerivAt_log ht0).inv hlog0).differentiableAt
  have hderivEq : deriv (fun t : ℝ => (Real.log t)⁻¹) = fun t : ℝ => -t⁻¹ / Real.log t ^ 2 := by
    funext t
    exact Real.deriv_inv_log
  have hf_int : MeasureTheory.IntegrableOn (deriv fun t : ℝ => (Real.log t)⁻¹)
      (Set.Icc 2 x) MeasureTheory.volume := by
    rw [hderivEq]
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht2 : (2 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.div (ContinuousAt.neg (ContinuousAt.inv₀ continuousAt_id ht0))
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hlog0))
  have hab : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((Real.log k : ℝ)⁻¹) * c k
      = ((Real.log x)⁻¹) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
        - ∫ t in Set.Ioc 2 x, (deriv fun t : ℝ => (Real.log t)⁻¹) t
            * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k :=
    sum_mul_eq_sub_integral_mul₁ (c := c) (f := fun t : ℝ => (Real.log t)⁻¹) hc0 hc1 x hdiff
      hf_int
  have hSle : ∀ t ∈ Set.Ioc 2 x, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤ Real.log t + Real.log 4 := by
    intro t ht
    have ht2 : (2 : ℝ) < t := (Set.mem_Ioc.mp ht).1
    have htf2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor (le_of_lt ht2)
    have hlogtf : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := by
      have hpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := lt_of_lt_of_le zero_lt_two (by exact_mod_cast htf2)
      rw [Real.log_le_log_iff hpos (by linarith : (0 : ℝ) < t)]
      exact Nat.floor_le (by linarith)
    linarith [hRgen ⌊t⌋₊ htf2]
  have hden : ∀ t ∈ Set.Icc 2 x, (0 : ℝ) < t * Real.log t ^ 2 := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    have ht0 : (0 : ℝ) < t := by linarith
    have hl : (0 : ℝ) < Real.log t := Real.log_pos (by linarith)
    exact mul_pos ht0 (pow_pos hl 2)
  have hg1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      (Set.Ioc 2 x) MeasureTheory.volume := by
    have hg : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / (t * Real.log t ^ 2))
        (Set.Icc 2 x) MeasureTheory.volume := by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht2 : (2 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
          (mul_ne_zero ht0 (pow_ne_zero 2 hlog0)))
    exact (integrableOn_mul_sum_Icc (a := 2) (b := x) (m := 0) c (by norm_num) hg).mono_set
      Set.Ioc_subset_Icc_self
  have hg2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4))
      (Set.Ioc 2 x) MeasureTheory.volume := by
    refine (ContinuousOn.integrableOn_Icc
      (f := fun t : ℝ => (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4)) ?_).mono_set
      Set.Ioc_subset_Icc_self
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := (Set.mem_Icc.mp ht).1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.mul (ContinuousAt.div continuousAt_const
        (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
        (mul_ne_zero ht0 (pow_ne_zero 2 hlog0)))
        ((Real.continuousAt_log ht0).add continuousAt_const))
  have hI1 : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t)) MeasureTheory.volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t)) (Set.uIcc 2 x) := by
      intro t ht
      have ht2 : (1 : ℝ) < t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> linarith
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.div continuousAt_const
          (continuousAt_id.mul (Real.continuousAt_log ht0)) (mul_ne_zero ht0 hlog0))
    exact ContinuousOn.intervalIntegrable hcont
  have hI2 : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t * Real.log t ^ 2)) (Set.uIcc 2 x) := by
      intro t ht
      have ht2 : (1 : ℝ) < t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> linarith
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
          (mul_ne_zero ht0 (pow_ne_zero 2 hlog0)))
    exact ContinuousOn.intervalIntegrable hcont
  have hintEq : -∫ t in Set.Ioc 2 x, (deriv fun t : ℝ => (Real.log t)⁻¹) t
        * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      = ∫ t in Set.Ioc 2 x, (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    have hpt : Set.EqOn
        (fun t : ℝ => (deriv fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        (fun t : ℝ => -((1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k))
        (Set.uIcc 2 x) := by
      intro t ht
      show (deriv fun t : ℝ => (Real.log t)⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
          = -((1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
      have ht2 : (2 : ℝ) ≤ t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> linarith
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith)
        (by linarith)
      rw [Real.deriv_inv_log]
      field_simp
    rw [hbridge (fun t : ℝ => (deriv fun t : ℝ => (Real.log t)⁻¹) t
        * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k),
      hbridge (fun t : ℝ => (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)]
    rw [intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_neg, neg_neg]
  have hpt : ∀ t ∈ Set.Ioc 2 x,
      (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
        ≤ (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4) := by
    intro t ht
    have hd := hden t (Set.mem_Icc.mpr ⟨(Set.mem_Ioc.mp ht).1.le, (Set.mem_Ioc.mp ht).2⟩)
    exact mul_le_mul_of_nonneg_left (hSle t ht) (le_of_lt (div_pos one_pos hd))
  have hmonoSet : ∫ t in Set.Ioc 2 x, (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
      ≤ ∫ t in Set.Ioc 2 x, (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4) :=
    MeasureTheory.setIntegral_mono_on hg1 hg2 measurableSet_Ioc hpt
  have hI2' : IntervalIntegrable (fun t : ℝ => Real.log 4 * (1 / (t * Real.log t ^ 2)))
      MeasureTheory.volume 2 x := by
    have hcont : ContinuousOn (fun t : ℝ => Real.log 4 * (1 / (t * Real.log t ^ 2)))
        (Set.uIcc 2 x) := by
      intro t ht
      have ht2 : (1 : ℝ) < t := by
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> linarith
      have ht0 : t ≠ 0 := by linarith
      have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith)
        (by linarith)
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const
          (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2))
          (mul_ne_zero ht0 (pow_ne_zero 2 hlog0))))
    exact ContinuousOn.intervalIntegrable hcont
  have hsplitpt : Set.EqOn
      (fun t : ℝ => (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4))
      (fun t : ℝ => 1 / (t * Real.log t) + Real.log 4 * (1 / (t * Real.log t ^ 2)))
      (Set.uIcc 2 x) := by
    intro t ht
    show (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4)
        = 1 / (t * Real.log t) + Real.log 4 * (1 / (t * Real.log t ^ 2))
    have ht2 : (2 : ℝ) ≤ t := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith)
      (by linarith)
    field_simp
  have hG : ∫ t in (2 : ℝ)..x, (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4)
      = (Real.log (Real.log x) - Real.log (Real.log 2))
        + Real.log 4 * (1 / Real.log 2 - 1 / Real.log x) := by
    have e1 := integral_one_div_mul_log (a := 2) (b := x) (by norm_num) (by linarith)
    have e2 := integral_one_div_mul_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
    rw [intervalIntegral.integral_congr hsplitpt, intervalIntegral.integral_add hI1 hI2',
      intervalIntegral.integral_const_mul, e1, e2]
  calc ∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun p => p.Prime), (1 : ℝ) / p
      = ((Real.log x)⁻¹) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
          - ∫ t in Set.Ioc 2 x, (deriv fun t : ℝ => (Real.log t)⁻¹) t
              * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
        rw [← hLHS, hab]
    _ = ((Real.log x)⁻¹) * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
          + ∫ t in Set.Ioc 2 x, (1 / (t * Real.log t ^ 2)) * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
        rw [sub_eq_add_neg, hintEq]
    _ ≤ (1 + Real.log 4 / Real.log x)
          + ∫ t in Set.Ioc 2 x, (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4) :=
        add_le_add hA hmonoSet
    _ ≤ (1 + Real.log 4 / Real.log x)
          + ((Real.log (Real.log x) - Real.log (Real.log 2))
              + Real.log 4 * (1 / Real.log 2 - 1 / Real.log x)) := by
        rw [hbridge (fun t => (1 / (t * Real.log t ^ 2)) * (Real.log t + Real.log 4)), hG]
    _ ≤ Real.log (Real.log x) + 337 / 100 := by
        have hcancel : (1 : ℝ) + Real.log 4 / Real.log x
            + ((Real.log (Real.log x) - Real.log (Real.log 2))
                + Real.log 4 * (1 / Real.log 2 - 1 / Real.log x))
            = 3 + Real.log (Real.log x) - Real.log (Real.log 2) := by
          rw [hlog4]
          field_simp
          ring
        have hnegloglog2 : -(Real.log (Real.log 2)) ≤ 37 / 100 := by
          have h1 : (173 / 250 : ℝ) ≤ Real.log 2 := log_two_ge_173_250
          have h2 : Real.log (173 / 250 : ℝ) ≤ Real.log (Real.log 2) :=
            (Real.log_le_log_iff (by positivity) hlog2pos).mpr h1
          have h3 : Real.log (173 / 250 : ℝ) = -(Real.log ((250 : ℝ) / 173)) := by
            rw [show (173 / 250 : ℝ) = ((250 : ℝ) / 173)⁻¹ from by norm_num, Real.log_inv]
          have h4 := log_250_173_le_37_100
          linarith
        rw [hcancel]
        linarith

end

/-- E4: shifted prime reciprocal sum. For B ≥ 2,
Σ_{p ≤ B} 1/(p − 3/2) ≤ log log B + 551/100, via 1/(p − 3/2) = 1/p + (3/2)/(p(p − 3/2)),
the bound Σ_p 1/(p(p − 3/2)) ≤ 1.424 (small primes 2, 3, 5, 7 exactly; tail by
telescoping 1/(n − 5/2) − 1/(n − 3/2) over n ≥ 11), and E3. -/
theorem shiftedPrimeReciprocalSum_le (B : ℝ) (hB : 2 ≤ B) :
    ∑ p ∈ (Finset.Icc 2 ⌊B⌋₊).filter (fun p => p.Prime), (1 : ℝ) / (p - 3 / 2)
      ≤ Real.log (Real.log B) + 551 / 100 := by
  have e3 := primeReciprocalSum_le_loglog B hB
  set S : Finset ℕ := (Finset.Icc 2 ⌊B⌋₊).filter (fun p => p.Prime) with hSdef
  -- pointwise shift identity
  have hshift : ∀ p ∈ S, (1 : ℝ) / (p - 3 / 2) = 1 / p + 3 / 2 / (p * (p - 3 / 2)) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hq1 : (p : ℝ) - 3 / 2 ≠ 0 := by linarith
    have hq2 : (p : ℝ) * 2 - 3 ≠ 0 := by linarith
    field_simp
    ring
  -- split off the 3/2 factor
  have hmul : ∑ p ∈ S, (3 : ℝ) / 2 / (↑p * (↑p - 3 / 2))
      = 3 / 2 * ∑ p ∈ S, (1 : ℝ) / (↑p * (↑p - 3 / 2)) := by
    have h1 : ∀ p ∈ S, (3 : ℝ) / 2 / (↑p * (↑p - 3 / 2))
        = (3 : ℝ) / 2 * ((1 : ℝ) / (↑p * (↑p - 3 / 2))) := fun p _ => by ring
    calc ∑ p ∈ S, (3 : ℝ) / 2 / (↑p * (↑p - 3 / 2))
        = ∑ p ∈ S, (3 : ℝ) / 2 * ((1 : ℝ) / (↑p * (↑p - 3 / 2))) :=
      Finset.sum_congr rfl h1
      _ = (3 : ℝ) / 2 * ∑ p ∈ S, (1 : ℝ) / (↑p * (↑p - 3 / 2)) :=
      (Finset.mul_sum S (fun p => (1 : ℝ) / (↑p * (↑p - 3 / 2))) (3 / 2)).symm
  -- bound of the shifted reciprocal sum over primes
  have hsecond : ∑ p ∈ S, (1 : ℝ) / (↑p * (↑p - 3 / 2)) ≤ 1424 / 1000 := by
    have hsplit2 := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p < 11)
      (fun p => (1 : ℝ) / (↑p * (↑p - 3 / 2)))
    -- small primes
    have hsmall : ∑ p ∈ S.filter (fun p => p < 11), (1 : ℝ) / (↑p * (↑p - 3 / 2))
        ≤ 1 + 2 / 9 + 2 / 35 + 2 / 77 := by
      have hsub : S.filter (fun p => p < 11) ⊆ {2, 3, 5, 7} := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hp11 : p < 11 := h1.2
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_Icc.mp h2.1
        have hpPr : p.Prime := h2.2
        interval_cases p
        all_goals simp_all
        all_goals (try exact absurd hpPr (by decide))
      have hs : ∑ p ∈ S.filter (fun p => p < 11), (1 : ℝ) / (↑p * (↑p - 3 / 2))
          ≤ ∑ x ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / (↑x * (↑x - 3 / 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
      have hval : ∑ x ∈ ({2, 3, 5, 7} : Finset ℕ), (1 : ℝ) / (↑x * (↑x - 3 / 2))
          = 1 + 2 / 9 + 2 / 35 + 2 / 77 := by
        rw [Finset.sum_insert (by simp : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
          Finset.sum_insert (by simp : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
          Finset.sum_insert (by simp : (5 : ℕ) ∉ ({7} : Finset ℕ)), Finset.sum_singleton]
        norm_num
      rw [hval] at hs
      exact hs
    -- tail
    have hbig : ∑ p ∈ S.filter (fun p => ¬(p < 11)), (1 : ℝ) / (↑p * (↑p - 3 / 2))
        ≤ 2 / 17 := by
      have hS2sub : S.filter (fun p => ¬(p < 11)) ⊆ Finset.Ico 11 (⌊B⌋₊ + 1) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hpge : ¬(p < 11) := h1.2
        have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_Icc.mp h2.1
        simp only [Finset.mem_Ico]
        omega
      rcases Nat.lt_or_ge ⌊B⌋₊ 10 with hM10 | hM10
      · have hempty : S.filter (fun p => ¬(p < 11)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          have h1 := Finset.mem_filter.mp hp
          have hpge : ¬(p < 11) := h1.2
          have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_Icc.mp h2.1
          omega
        rw [hempty, Finset.sum_empty]
        norm_num
      · have hstep : ∑ p ∈ S.filter (fun p => ¬(p < 11)), (1 : ℝ) / (↑p * (↑p - 3 / 2))
          ≤ ∑ n ∈ Finset.Ico 11 (⌊B⌋₊ + 1), (1 : ℝ) / (↑n * (↑n - 3 / 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS2sub (fun n hn _ => by
            have hn11 : (11 : ℝ) ≤ n := by
              exact_mod_cast (Finset.mem_Ico.mp hn).1
            exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith)))
        have hdom : ∀ n ∈ Finset.Ico 11 (⌊B⌋₊ + 1),
            (1 : ℝ) / (↑n * (↑n - 3 / 2))
              ≤ (1 : ℝ) / (↑n - 5 / 2) - 1 / (↑n - 3 / 2) := by
          intro n hn
          have hn11 : (11 : ℝ) ≤ n := by
            exact_mod_cast (Finset.mem_Ico.mp hn).1
          have hnA : (0 : ℝ) < ↑n * (↑n - 3 / 2) := mul_pos (by linarith) (by linarith)
          have hnB : (0 : ℝ) < (↑n - 5 / 2) * (↑n - 3 / 2) :=
            mul_pos (by linarith) (by linarith)
          have hBA : ((n : ℝ) - 5 / 2) * ((n : ℝ) - 3 / 2)
              ≤ (n : ℝ) * ((n : ℝ) - 3 / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have h52 : (↑n : ℝ) - 5 / 2 ≠ 0 := by linarith
          have h32 : (↑n : ℝ) - 3 / 2 ≠ 0 := by linarith
          have h52b : (n : ℝ) * 2 - 5 ≠ 0 := by linarith
          have h32b : (n : ℝ) * 2 - 3 ≠ 0 := by linarith
          have heq : (1 : ℝ) / (↑n - 5 / 2) - 1 / (↑n - 3 / 2)
              = 1 / ((↑n - 5 / 2) * (↑n - 3 / 2)) := by
            field_simp [h52, h32, h52b, h32b]
            ring
          rw [heq, one_div, one_div]
          exact (inv_le_inv₀ hnA hnB).mpr hBA
        -- telescoping over the integer range
        have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K,
            ((1 : ℝ) / (↑(11 + k) - 5 / 2) - 1 / (↑(11 + (k + 1)) - 5 / 2))
            = 1 / ((11 : ℝ) - 5 / 2) - 1 / (↑(11 + K) - 5 / 2) := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        have hIco : ∑ n ∈ Finset.Ico 11 (⌊B⌋₊ + 1),
            ((1 : ℝ) / (↑n - 5 / 2) - 1 / (↑n - 3 / 2))
            = 1 / ((11 : ℝ) - 5 / 2) - 1 / (((⌊B⌋₊ + 1 : ℕ) : ℝ) - 5 / 2) := by
          have hc : ∀ k : ℕ, (↑(11 + k) : ℝ) - 3 / 2 = ↑(11 + (k + 1)) - 5 / 2 := by
            intro k
            push_cast
            ring
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [hc]
          rw [htel ((⌊B⌋₊ + 1) - 11),
            show (11 : ℕ) + ((⌊B⌋₊ + 1) - 11) = ⌊B⌋₊ + 1 from by omega]
        have hcomb : ∑ p ∈ S.filter (fun p => ¬(p < 11)), (1 : ℝ) / (↑p * (↑p - 3 / 2))
            ≤ 2 / 17 := by
          calc ∑ p ∈ S.filter (fun p => ¬(p < 11)), (1 : ℝ) / (↑p * (↑p - 3 / 2))
              ≤ ∑ n ∈ Finset.Ico 11 (⌊B⌋₊ + 1), (1 : ℝ) / (↑n * (↑n - 3 / 2)) := hstep
            _ ≤ ∑ n ∈ Finset.Ico 11 (⌊B⌋₊ + 1),
                  ((1 : ℝ) / (↑n - 5 / 2) - 1 / (↑n - 3 / 2)) := Finset.sum_le_sum hdom
            _ = 1 / ((11 : ℝ) - 5 / 2) - 1 / (((⌊B⌋₊ + 1 : ℕ) : ℝ) - 5 / 2) := hIco
            _ ≤ 2 / 17 := by
                have hge : (10 : ℝ) ≤ ((⌊B⌋₊ + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : (10 : ℕ) ≤ ⌊B⌋₊ + 1)
                have hpos : (0 : ℝ) ≤ 1 / (((⌊B⌋₊ + 1 : ℕ) : ℝ) - 5 / 2) :=
                  div_nonneg zero_le_one (by linarith)
                have h11 : (1 : ℝ) / ((11 : ℝ) - 5 / 2) = 2 / 17 := by norm_num
                linarith
        exact hcomb
    rw [← hsplit2]
    have htot : (1 : ℝ) + 2 / 9 + 2 / 35 + 2 / 77 + 2 / 17 ≤ 1424 / 1000 := by norm_num
    linarith
  -- assemble
  rw [Finset.sum_congr rfl (fun p hp => hshift p hp), Finset.sum_add_distrib, hmul]
  linarith

end Erdos872R177.ThmA
