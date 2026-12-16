module

public import Mathlib
public import ThmA.Master
public import ThmA.Numeric

/-!
# E8: one level of the recursion at the Theorem-A schedule

This file proves Proposition 3.1 of the effective-rate proof instantiated at the
explicit Theorem-A schedule.  For `N` with `lam := log log N ≥ 150` put

* `Ksched N := ⌈√(log N)⌉` (as a real),
* `Asched N := ⌈exp(√(log (Ksched N)))⌉` (as a natural number),
* `δ := Asched N ⁻¹²`, `γ := 1/2`, `Err_S := smallAKError (Ksched N) (Asched N)`.

The main result `tailSup_step_A` is

    M_b(N) ≤ M_{b+1}(Asched N)/2 + 1.75/√lam + (b+1)·N^(-1/4).

The proof fixes `m ≥ N`, applies the master inequality (1.1) and the E7
exceptional-set bound to the board `m` with the parameters computed from `N`
(the side conditions `Kδ > 1` and `m^γ < δm` reduce to `A² < K` and `A² < √m`),
divides by `m`, bounds each error term by its value at `N`, and takes the
supremum over `m ≥ N`.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-! ### Elementary log/exp encasement helpers -/

/-- `log t ≤ t` for `t > 0`. -/
theorem log_le_self' {t : ℝ} (ht : 0 < t) : Real.log t ≤ t := by
  have h := Real.log_le_sub_one_of_pos ht
  linarith

/-- `1 + x ≤ exp x` for `x ≥ 0`. -/
theorem one_add_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ Real.exp x := by
  have h1 : Real.log (1 + x) ≤ x := by
    have h0 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
    linarith
  have h2 : (1 : ℝ) + x = Real.exp (Real.log (1 + x)) :=
    (Real.exp_log (show (0 : ℝ) < 1 + x by linarith)).symm
  calc (1 : ℝ) + x = Real.exp (Real.log (1 + x)) := h2
    _ ≤ Real.exp x := Real.exp_le_exp.mpr h1

/-- Two-sided `mul_le_mul` built from the one-sided monotonicity lemmas. -/
theorem mul_le_mul_of_ineqs {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d)
    (hbb : 0 ≤ b) (hcc : 0 ≤ c) : a * b ≤ c * d := by
  have t1 : a * b ≤ c * b := mul_le_mul_of_nonneg_right hac hbb
  have t2 : c * b ≤ c * d := mul_le_mul_of_nonneg_left hbd hcc
  linarith

/-- `y ≤ √x` from `y * y ≤ x`. -/
theorem sq_le_sqrt {x y : ℝ} (hx : 0 ≤ x) (h : y * y ≤ x) : y ≤ Real.sqrt x := by
  rcases le_or_gt y (Real.sqrt x) with hle | hlt
  · exact hle
  · exfalso
    have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have h2 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hy0 : (0 : ℝ) < y := lt_of_le_of_lt h2 hlt
    have h3 : x ≤ y * Real.sqrt x := by
      calc x = Real.sqrt x * Real.sqrt x := h1.symm
        _ ≤ y * Real.sqrt x := mul_le_mul_of_nonneg_right hlt.le h2
    have h4 : y * Real.sqrt x < y * y := mul_lt_mul_of_pos_left hlt hy0
    exact lt_irrefl (y * y) (lt_of_le_of_lt h (lt_of_le_of_lt h3 h4))

/-- `2 ≤ √x` from `4 ≤ x`. -/
theorem two_le_sqrt {x : ℝ} (hx : 4 ≤ x) : (2 : ℝ) ≤ Real.sqrt x :=
  sq_le_sqrt (by positivity) (show (2 : ℝ) * 2 ≤ x by linarith)

/-- `2 < √x` from `4 < x`. -/
theorem two_lt_sqrt {x : ℝ} (hx : 0 ≤ x) (h : 4 < x) : (2 : ℝ) < Real.sqrt x := by
  rcases le_or_gt (Real.sqrt x) 2 with hle | hgt
  · exfalso
    have h1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx
    have h2 : (0 : ℝ) ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h3 : Real.sqrt x * Real.sqrt x ≤ (2 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hle h2
    have h4 : (2 : ℝ) * Real.sqrt x ≤ (2 : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    have h5 : x ≤ 4 := by linarith
    linarith
  · exact hgt

/-- Numeric lower bounds for `e^k` built from the `d9` literal for `e`. -/
theorem exp_pows_bounds :
    (7.389 : ℝ) < Real.exp 2 ∧ (20.085 : ℝ) < Real.exp 3 ∧ (54.59 : ℝ) < Real.exp 4 ∧
      (148.4 : ℝ) < Real.exp 5 ∧ (1096 : ℝ) < Real.exp 7 := by
  have h27 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 from by norm_num, Real.exp_add]
  have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by
    rw [show (3 : ℝ) = 2 + 1 from by norm_num, Real.exp_add]
  have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [show (4 : ℝ) = 2 + 2 from by norm_num, Real.exp_add]
  have h5 : Real.exp 5 = Real.exp 3 * Real.exp 2 := by
    rw [show (5 : ℝ) = 3 + 2 from by norm_num, Real.exp_add]
  have h7 : Real.exp 7 = Real.exp 5 * Real.exp 2 := by
    rw [show (7 : ℝ) = 5 + 2 from by norm_num, Real.exp_add]
  have e2 : (7.389 : ℝ) < Real.exp 2 := by
    rw [h2]
    nlinarith [h27]
  have e3 : (20.085 : ℝ) < Real.exp 3 := by
    rw [h3]
    have t1 : (7.389 : ℝ) * (2.7182818283 : ℝ) ≤ Real.exp 2 * (2.7182818283 : ℝ) :=
      mul_le_mul_of_nonneg_right e2.le (by positivity)
    have t2 : Real.exp 2 * (2.7182818283 : ℝ) ≤ Real.exp 2 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left h27.le (by positivity)
    linarith
  have e4 : (54.59 : ℝ) < Real.exp 4 := by
    rw [h4]
    nlinarith [e2]
  have e5 : (148.4 : ℝ) < Real.exp 5 := by
    rw [h5]
    have t1 : (20.085 : ℝ) * (7.389 : ℝ) ≤ Real.exp 3 * (7.389 : ℝ) :=
      mul_le_mul_of_nonneg_right e3.le (by positivity)
    have t2 : Real.exp 3 * (7.389 : ℝ) ≤ Real.exp 3 * Real.exp 2 :=
      mul_le_mul_of_nonneg_left e2.le (by positivity)
    linarith
  have e7 : (1096 : ℝ) < Real.exp 7 := by
    rw [h7]
    have t1 : (148.4 : ℝ) * (7.389 : ℝ) ≤ Real.exp 5 * (7.389 : ℝ) :=
      mul_le_mul_of_nonneg_right e5.le (by positivity)
    have t2 : Real.exp 5 * (7.389 : ℝ) ≤ Real.exp 5 * Real.exp 2 :=
      mul_le_mul_of_nonneg_left e2.le (by positivity)
    linarith
  exact ⟨e2, e3, e4, e5, e7⟩

/-- `log 2 ≤ 7/10`, from `e^7 > 2^10`. -/
theorem log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have hpow : Real.exp ((7 : ℝ) / 10) ^ 10 = Real.exp 7 := by
    rw [(Real.exp_nat_mul ((7 : ℝ) / 10) 10).symm]
    norm_num
  have hkey : (1024 : ℝ) < Real.exp ((7 : ℝ) / 10) ^ 10 := by
    rw [hpow]
    obtain ⟨_, _, _, _, h7⟩ := exp_pows_bounds
    linarith
  have hx2 : (2 : ℝ) < Real.exp (7 / 10) := by
    by_contra hcon
    push_neg at hcon
    have hle : Real.exp (7 / 10) ^ 10 ≤ (2 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hcon 10
    linarith
  have h1 : Real.log 2 ≤ Real.log (Real.exp (7 / 10)) :=
    Real.log_le_log (by norm_num) hx2.le
  rw [Real.log_exp] at h1
  exact h1

/-! ### The Theorem-A schedule -/

/-- The `K` of the Theorem-A schedule: `⌈√(log N)⌉` as a real. -/
def Ksched (N : ℕ) : ℝ := ((⌈Real.sqrt (Real.log (N : ℝ))⌉₊ : ℕ) : ℝ)

/-- The `A` of the Theorem-A schedule: `⌈exp(√(log (Ksched N)))⌉`. -/
def Asched (N : ℕ) : ℕ := ⌈Real.exp (Real.sqrt (Real.log (Ksched N)))⌉₊

/-- The basic schedule encasements, with `lam = log log N ≥ 150`,
`ell = log N`, `K = Ksched N` and `s = √(log K)`. -/
theorem schedule_facts {N : ℕ} (hN : 2 ≤ N)
    (hlam : (150 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    {lam ell K s : ℝ} (h_lam : lam = Real.log (Real.log (N : ℝ)))
    (h_ell : ell = Real.log (N : ℝ)) (h_K : K = Ksched N)
    (h_s : s = Real.sqrt (Real.log K)) :
    (150 : ℝ) ≤ lam ∧
    (0 : ℝ) < K ∧ (2 : ℝ) < K ∧
    ell = Real.exp lam ∧
    (1 : ℝ) ≤ ell ∧
    (4 : ℝ) ≤ ell ∧
    lam / 2 ≤ Real.log K ∧
    Real.log K ≤ 51 / 100 * lam ∧
    (75 : ℝ) ≤ Real.log K ∧
    Real.log K = s ^ 2 ∧
    Real.sqrt (75 : ℝ) ≤ s ∧
    (8 : ℝ) ≤ s ∧
    (2 : ℝ) * s ≤ lam ∧
    K = Real.exp (s ^ 2) ∧
    K ≤ 2 * Real.sqrt ell ∧
    (2 : ℕ) ≤ Asched N ∧
    Real.exp s ≤ (Asched N : ℝ) ∧
    (Asched N : ℝ) ≤ 2 * Real.exp s ∧
    Real.log (Asched N : ℝ) ≤ Real.log 2 + s ∧
    ((Asched N : ℝ)) ^ 2 < K ∧
    ((Asched N : ℝ)) ^ 2 < Real.sqrt (N : ℝ) := by
  classical
  have hlam150 : (150 : ℝ) ≤ lam := by rw [h_lam]; exact hlam
  have hlampos : (0 : ℝ) < lam := lt_of_lt_of_le (show (0 : ℝ) < 150 by norm_num) hlam150
  have hellpos : (0 : ℝ) < ell := by
    rw [h_ell]
    exact Real.log_pos (by exact_mod_cast (show (1 : ℕ) < N by omega))
  have hlamdef : lam = Real.log ell := by rw [h_ell, h_lam]
  have hellexp : ell = Real.exp lam := by
    rw [hlamdef, Real.exp_log hellpos]
  have hell1 : (1 : ℝ) ≤ ell := by
    rw [hellexp]
    calc (1 : ℝ) = Real.exp 0 := by rw [Real.exp_zero]
      _ ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
  have hell4 : (4 : ℝ) ≤ ell := by
    obtain ⟨_, _, he4, _, _⟩ := exp_pows_bounds
    have t : Real.exp 4 ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
    rw [hellexp]
    linarith
  -- K basics
  have hKdef : K = ((⌈Real.sqrt ell⌉₊ : ℕ) : ℝ) := by
    rw [h_K, h_ell]
    rfl
  have hKge : Real.sqrt ell ≤ K := by
    rw [hKdef]
    have := Nat.le_ceil (Real.sqrt ell)
    exact_mod_cast this
  have hsqrt2 : (2 : ℝ) < Real.sqrt ell := by
    have hell4lt : (4 : ℝ) < ell := by
      obtain ⟨_, _, he4, _, _⟩ := exp_pows_bounds
      have t : Real.exp 4 ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
      rw [hellexp]
      linarith
    exact two_lt_sqrt hellpos.le hell4lt
  have hK2 : (2 : ℝ) < K := lt_of_lt_of_le hsqrt2 hKge
  have hK0 : (0 : ℝ) < K := by linarith
  -- log K encasement
  have hlogKlo : lam / 2 ≤ Real.log K := by
    have h1 : Real.log (Real.sqrt ell) ≤ Real.log K :=
      Real.log_le_log (Real.sqrt_pos.mpr hellpos) hKge
    rw [Real.log_sqrt hellpos.le] at h1
    rw [hlamdef]
    linarith
  have hKub : K ≤ Real.sqrt ell + 1 := by
    have h1 : (⌈Real.sqrt ell⌉₊ : ℕ) ≤ (⌊Real.sqrt ell⌋₊ : ℕ) + 1 :=
      Nat.ceil_le_floor_add_one (Real.sqrt ell)
    have h2 : ((⌊Real.sqrt ell⌋₊ : ℕ) : ℝ) ≤ Real.sqrt ell := Nat.floor_le (by linarith)
    have h3 : (((⌊Real.sqrt ell⌋₊ : ℕ) + 1 : ℕ) : ℝ) = ((⌊Real.sqrt ell⌋₊ : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hKdef]
    calc ((⌈Real.sqrt ell⌉₊ : ℕ) : ℝ) ≤ (((⌊Real.sqrt ell⌋₊ : ℕ) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ((⌊Real.sqrt ell⌋₊ : ℕ) : ℝ) + 1 := h3
      _ ≤ Real.sqrt ell + 1 := by linarith
  have hK2sqrt : K ≤ 2 * Real.sqrt ell := by linarith
  have hlogKhi : Real.log K ≤ 51 / 100 * lam := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ell :=
      sq_le_sqrt hellpos.le (show (1 : ℝ) * 1 ≤ ell by linarith)
    have hstep1 : Real.sqrt ell + 1 ≤ 2 * Real.sqrt ell := by linarith
    have hlog1 : Real.log K ≤ Real.log (2 * Real.sqrt ell) :=
      Real.log_le_log hK0 (by linarith)
    have hlog2 : Real.log (2 * Real.sqrt ell) = Real.log 2 + (1 / 2) * Real.log ell := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_sqrt hellpos.le]
      ring
    rw [hlamdef]
    linarith [hlog1, hlog2, log_two_le_seven_tenths]
  have hlogK75 : (75 : ℝ) ≤ Real.log K := by linarith
  have hlogKsq : Real.log K = s ^ 2 := by
    rw [h_s, pow_two, Real.mul_self_sqrt (by linarith)]
  -- s encasement
  have hs75 : Real.sqrt (75 : ℝ) ≤ s := by
    rw [h_s]
    exact Real.sqrt_le_sqrt hlogK75
  have hs8 : (8 : ℝ) ≤ s :=
    le_trans (sq_le_sqrt (by norm_num) (show (8 : ℝ) * 8 ≤ 75 by norm_num)) hs75
  have hs2lam : (2 : ℝ) * s ≤ lam := by
    have h1 : s ≤ Real.sqrt (51 / 100 * lam) := by
      rw [h_s]
      exact Real.sqrt_le_sqrt hlogKhi
    have h2 : (2 : ℝ) ≤ Real.sqrt (51 / 100 * lam) := two_le_sqrt (by linarith)
    have h3 : (2 : ℝ) * Real.sqrt (51 / 100 * lam) ≤
        Real.sqrt (51 / 100 * lam) * Real.sqrt (51 / 100 * lam) :=
      mul_le_mul_of_ineqs h2 le_rfl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt (51 / 100 * lam) * Real.sqrt (51 / 100 * lam) = 51 / 100 * lam :=
      Real.mul_self_sqrt (by linarith)
    linarith
  -- K = e^{s²}
  have hKe : K = Real.exp (s ^ 2) := by
    rw [← Real.exp_log hK0, hlogKsq]
  -- A basics
  have hAcast : (Asched N : ℝ) = ⌈Real.exp s⌉₊ := by
    show ((⌈Real.exp (Real.sqrt (Real.log (Ksched N)))⌉₊ : ℕ) : ℝ) = ⌈Real.exp s⌉₊
    rw [h_s, h_K]
  have hAge : Real.exp s ≤ (Asched N : ℝ) := by
    rw [hAcast]
    have := Nat.le_ceil (Real.exp s)
    exact_mod_cast this
  have hA2exp : (2 : ℝ) ≤ Real.exp s := by
    have t : Real.exp 1 ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith)
    have one : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
    linarith
  have hA2 : (2 : ℕ) ≤ Asched N := by
    have := hA2exp.trans hAge
    exact_mod_cast this
  have hAle : (Asched N : ℝ) ≤ 2 * Real.exp s := by
    rw [hAcast]
    have h2 : (Real.exp s : ℝ) ≤ (⌊Real.exp s⌋₊ : ℝ) + 1 :=
      le_of_lt (Nat.lt_floor_add_one (Real.exp s))
    have h4 : (⌊Real.exp s⌋₊ : ℝ) ≤ Real.exp s := Nat.floor_le (by positivity)
    have h3c : (⌈Real.exp s⌉₊ : ℝ) ≤ (⌊Real.exp s⌋₊ : ℝ) + 1 := by
      exact_mod_cast Nat.ceil_le_floor_add_one (Real.exp s)
    linarith
  -- A² < K and A² < √N
  have hlogA : Real.log (Asched N : ℝ) ≤ Real.log 2 + s := by
    have h1 : Real.log (Asched N : ℝ) ≤ Real.log (2 * Real.exp s) :=
      Real.log_le_log (by positivity) hAle
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos s)), Real.log_exp] at h1
    linarith
  have hAsqK : ((Asched N : ℝ)) ^ 2 < K := by
    have hlog4 : Real.log 4 ≤ 7 / 5 := by
      have h4eq : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]
        norm_num
      linarith [h4eq, log_two_le_seven_tenths]
    have hexp : ((Asched N : ℝ)) ^ 2 ≤ Real.exp (2 * (Real.log 2 + s)) := by
      have h1 : ((Asched N : ℝ)) ^ 2 = Real.exp (Real.log (Asched N : ℝ) * 2) := by
        have hpos : (0 : ℝ) < (Asched N : ℝ) := by positivity
        have hE : Real.exp (Real.log ((Asched N : ℝ) * (Asched N : ℝ))) =
            (Asched N : ℝ) * (Asched N : ℝ) := Real.exp_log (by positivity)
        rw [Real.log_mul (ne_of_gt hpos) (ne_of_gt hpos)] at hE
        rw [pow_two, ← hE]
        exact congrArg Real.exp (show Real.log (Asched N : ℝ) + Real.log (Asched N : ℝ) =
          Real.log (Asched N : ℝ) * 2 from by ring)
      calc ((Asched N : ℝ)) ^ 2 = Real.exp (Real.log (Asched N : ℝ) * 2) := h1
        _ ≤ Real.exp ((Real.log 2 + s) * 2) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right hlogA (by norm_num)
        _ = Real.exp (2 * (Real.log 2 + s)) :=
          congrArg Real.exp (mul_comm (Real.log 2 + s) 2)
    have hkey : Real.exp (2 * (Real.log 2 + s)) < Real.exp (s ^ 2) := by
      apply Real.exp_lt_exp.mpr
      have h76 : (7 : ℝ) ≤ s - 1 := by linarith
      have hp : (7 : ℝ) * (7 : ℝ) ≤ (s - 1) * (s - 1) :=
        mul_le_mul_of_ineqs h76 h76 (by norm_num) (by linarith)
      have hsq : (s - 1) * (s - 1) = s ^ 2 - 2 * s + 1 := by ring
      linarith [hp, hsq, log_two_le_seven_tenths]
    calc ((Asched N : ℝ)) ^ 2 ≤ Real.exp (2 * (Real.log 2 + s)) := hexp
      _ < Real.exp (s ^ 2) := hkey
      _ = K := hKe.symm
  have hAsqsqrtN : ((Asched N : ℝ)) ^ 2 < Real.sqrt (N : ℝ) := by
    have hL : Real.log (((Asched N : ℝ)) ^ 2) = 2 * Real.log (Asched N : ℝ) := by
      rw [Real.log_pow]
      ring
    have hR : Real.log (Real.sqrt (N : ℝ)) = ell / 2 := by
      rw [Real.log_sqrt (show (0 : ℝ) ≤ (N : ℝ) from by exact_mod_cast Nat.zero_le N), h_ell]
    have h1 : (2 : ℝ) * Real.log (Asched N : ℝ) ≤ 2 * (Real.log 2 + s) :=
      mul_le_mul_of_nonneg_left hlogA (by norm_num)
    have h2 : (2 : ℝ) * (Real.log 2 + s) ≤ 2 * (7 / 10) + lam := by
      linarith [log_two_le_seven_tenths]
    have hexp_lb : (lam + 7 / 5 : ℝ) < ell / 2 := by
      have e1 : Real.exp lam = Real.exp 1 * Real.exp (lam - 1) := by
        rw [← Real.exp_add]
        congr 1
        linarith
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
      have hlogle : (lam - 1 : ℝ) ≤ Real.exp (lam - 1) := by
        have h0 := log_le_self' (Real.exp_pos (lam - 1))
        rwa [Real.log_exp] at h0
      have hp : (2.7 : ℝ) * (lam - 1) ≤ Real.exp 1 * Real.exp (lam - 1) := by
        have t1 : (2.7 : ℝ) * (lam - 1) ≤ Real.exp 1 * (lam - 1) :=
          mul_le_mul_of_nonneg_right h27 (by linarith)
        have t2 : Real.exp 1 * (lam - 1) ≤ Real.exp 1 * Real.exp (lam - 1) :=
          mul_le_mul_of_nonneg_left hlogle (by positivity)
        linarith
      rw [hellexp]
      linarith [hp, e1]
    have hloglt : Real.log (((Asched N : ℝ)) ^ 2) < Real.log (Real.sqrt (N : ℝ)) := by
      rw [hL, hR]
      linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have hnpos : (0 : ℕ) < N := by omega
      exact_mod_cast hnpos
    have h3 : Real.exp (Real.log ((Asched N : ℝ) ^ 2)) <
        Real.exp (Real.log (Real.sqrt (N : ℝ))) := Real.exp_lt_exp.mpr hloglt
    rwa [Real.exp_log (show (0 : ℝ) < (Asched N : ℝ) ^ 2 from by positivity),
      Real.exp_log (Real.sqrt_pos.mpr hNpos)] at h3
  exact ⟨hlam150, hK0, hK2, hellexp, hell1, hell4, hlogKlo, hlogKhi, hlogK75, hlogKsq,
    hs75, hs8, hs2lam, hKe, hK2sqrt, hA2, hAge, hAle, hlogA, hAsqK, hAsqsqrtN⟩

/-! ### E8 helpers: exp/rpow encasements promoted from the scratch development -/

/-- For `x ≥ 0`, `a ≤ b` gives `a^r ≤ b^r`. -/
theorem rpow_base_mono {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r) : a ^ r ≤ b ^ r := by
  have hla := Real.rpow_def_of_pos ha r
  have hlb := Real.rpow_def_of_pos (ha.trans_le hab) r
  rw [hla, hlb]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Real.log_le_log ha hab) hr.le)

/-- If `x^p ≤ y^q` with `p,q > 0` then `x^(p/q) ≤ y`. -/
theorem rpow_div_le_of_pow {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {p q : ℕ} (hq : 0 < q)
    (h : x ^ p ≤ y ^ q) : x ^ ((p : ℝ) / q) ≤ y := by
  by_contra hcon
  push_neg at hcon
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsplit : (x ^ ((p:ℝ)/q)) ^ ((q:ℝ)) = (x:ℝ) ^ p := by
    rw [← Real.rpow_mul hx.le, show ((p:ℝ)/q) * (q:ℝ) = (p:ℝ) from by field_simp,
      Real.rpow_natCast]
  have hstrict : y ^ ((q:ℝ)) < (x ^ ((p:ℝ)/q)) ^ ((q:ℝ)) := by
    have hla := Real.rpow_def_of_pos hy (q:ℝ)
    have hlb := Real.rpow_def_of_pos (lt_trans hy hcon) (q:ℝ)
    rw [hla, hlb]
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Real.log_lt_log hy hcon) hq0)
  rw [Real.rpow_natCast, hsplit] at hstrict
  exact absurd hstrict (not_lt.mpr h)

/-- `e^x ≥ (x/2)²` for `x ≥ 0`. -/
theorem exp_ge_sq_half {x : ℝ} (hx : 0 ≤ x) : (x / 2)^2 ≤ Real.exp x := by
  have h1 : (1:ℝ) + x/2 ≤ Real.exp (x/2) := one_add_le_exp (by linarith)
  have hx2 : (x:ℝ)/2 ≤ Real.exp (x/2) := by linarith
  have he : (x:ℝ) = (2:ℕ) * (x/2) := by ring
  have h2 : Real.exp x = (Real.exp (x/2))^2 := by
    calc Real.exp x = Real.exp ((2:ℕ) * (x/2)) := congrArg Real.exp he
      _ = (Real.exp (x/2))^2 := Real.exp_nat_mul _ 2
  calc (x/2)^2 ≤ (Real.exp (x/2))^2 := pow_le_pow_left₀ (by linarith) hx2 2
    _ = Real.exp x := h2.symm

/-- `e^s ≥ (e^8/8)·s` for `s ≥ 8`. -/
theorem exp_ge_eight_eighth_mul_s {s : ℝ} (hs : (8:ℝ) ≤ s) :
    ((2980/8) : ℝ) * s ≤ Real.exp s := by
  have h4 : (54.59:ℝ) < Real.exp 4 := exp_pows_bounds.2.2.1
  have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
    rw [show (8:ℝ) = 4 + 4 from by norm_num, Real.exp_add]
  have h8e : (2980:ℝ) ≤ Real.exp 8 := by rw [h8]; nlinarith
  have hx0 : (0:ℝ) ≤ s - 8 := by linarith
  have hshift : (1:ℝ) + (s-8) ≤ Real.exp (s-8) := one_add_le_exp hx0
  have hstep : ((s:ℝ)/8) ≤ Real.exp (s - 8) := by linarith
  have hs8 : Real.exp s = Real.exp 8 * Real.exp (s-8) := by
    rw [← Real.exp_add, show (8:ℝ) + (s-8) = s from by ring]
  calc (2980/8) * s = 2980 * (s/8) := by ring
    _ ≤ Real.exp 8 * (s/8) := mul_le_mul_of_nonneg_right h8e (by positivity)
    _ ≤ Real.exp 8 * Real.exp (s-8) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = Real.exp s := hs8.symm

/-- `e^{1/5} ≥ 6/5`. -/
theorem exp_fifth_ge_six_fifths : (6:ℝ)/5 ≤ Real.exp ((1:ℝ)/5) := by
  have hd9 : (2.7182818283:ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h5 : Real.exp 1 = (Real.exp ((1:ℝ)/5))^5 := by
    calc Real.exp 1 = Real.exp ((5:ℕ) * ((1:ℝ)/5)) := by norm_num
      _ = (Real.exp ((1:ℝ)/5))^5 := Real.exp_nat_mul _ 5
  by_contra hcon
  push_neg at hcon
  have hle : (Real.exp ((1:ℝ)/5))^5 ≤ (6/5)^5 := pow_le_pow_left₀ (by positivity) hcon.le 5
  rw [← h5] at hle
  norm_num at hle ⊢
  linarith

/-- `e^{3/5} ≥ 9/5`. -/
theorem exp_three_fifths_ge_nine_fifths : (9:ℝ)/5 ≤ Real.exp ((3:ℝ)/5) := by
  have h1 : Real.exp ((6:ℝ)/5) = Real.exp 1 * Real.exp ((1:ℝ)/5) := by
    rw [← Real.exp_add, show (6:ℝ)/5 = 1 + (1:ℝ)/5 from by norm_num]
  have hd9 : (2.7182818283:ℝ) ≤ Real.exp 1 := le_of_lt Real.exp_one_gt_d9
  have h15 := exp_fifth_ge_six_fifths
  have hp : (2.7182818283:ℝ) * (6/5) ≤ Real.exp 1 * Real.exp ((1:ℝ)/5) :=
    mul_le_mul_of_ineqs hd9 h15 (by norm_num) (by positivity)
  rw [← h1] at hp
  have hsq : (Real.exp ((3:ℝ)/5))^2 = Real.exp ((6:ℝ)/5) := by
    rw [pow_two, ← Real.exp_add, show ((3:ℝ)/5) + ((3:ℝ)/5) = (6:ℝ)/5 from by ring]
  rw [← hsq] at hp
  have h9 : (9:ℝ)/5 = Real.sqrt (81/25) := by norm_num
  have h81 : (81:ℝ)/25 ≤ 2.7182818283 * (6/5) := by norm_num
  calc (9:ℝ)/5 = Real.sqrt (81/25) := h9
    _ ≤ Real.sqrt ((Real.exp ((3:ℝ)/5))^2) := Real.sqrt_le_sqrt (h81.trans hp)
    _ = Real.exp ((3:ℝ)/5) := Real.sqrt_sq (Real.exp_pos _).le

/-- `e^{63/5} ≥ 54.59³ · 9/5`. -/
theorem exp_sixthreefifths : (54.59:ℝ)^3 * (9/5) ≤ Real.exp ((63:ℝ)/5) := by
  have h12 : Real.exp 12 = (Real.exp 4)^3 := by
    rw [show (12:ℝ) = ((3:ℕ) * 4 : ℝ) from by norm_num, Real.exp_nat_mul]
  have hadd : Real.exp ((63:ℝ)/5) = Real.exp 12 * Real.exp ((3:ℝ)/5) := by
    rw [← Real.exp_add]
    norm_num
  have hpow := pow_le_pow_left₀ (by norm_num)
    (le_of_lt (exp_pows_bounds.2.2.1)) 3
  have h35 := exp_three_fifths_ge_nine_fifths
  have hp : (54.59:ℝ)^3 * (9/5) ≤ (Real.exp 4)^3 * Real.exp ((3:ℝ)/5) :=
    mul_le_mul_of_ineqs hpow h35 (by positivity) (by positivity)
  rw [← h12, ← hadd] at hp
  exact hp

/-- `e^lam ≥ 2.04·lam` for `lam ≥ 150`. -/
theorem exp_ge_204_lam {lam : ℝ} (hlam : (150 : ℝ) ≤ lam) : (51 / 25) * lam ≤ Real.exp lam := by
  have hsq := exp_ge_sq_half (by linarith)
  nlinarith

/-- Antitonicity of `rpow` in the exponent for bases in `(0,1]`. -/
theorem rpow_antitone_base {x r₁ r₂ : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (h : r₁ ≤ r₂) :
    x ^ r₂ ≤ x ^ r₁ := by
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
  have h1 : x ^ r₂ = Real.exp (Real.log x * r₂) := Real.rpow_def_of_pos hx r₂
  have h2 : x ^ r₁ = Real.exp (Real.log x * r₁) := Real.rpow_def_of_pos hx r₁
  rw [h1, h2]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h hlog)

set_option exponentiation.threshold 1000 in
/-- `2.08^{21/250} ≤ 27/25`, proved from the integer inequality `52^21 ≤ 27^250·25^21`. -/
theorem two08_pow_2125_le : (2.08 : ℝ) ^ ((21 : ℝ) / 250) ≤ 27 / 25 := by
  refine rpow_div_le_of_pow (by norm_num) (by norm_num) (by norm_num) ?_
  have hd1 : (0 : ℝ) < (25 : ℝ) ^ 21 := by positivity
  have hd2 : (0 : ℝ) < (25 : ℝ) ^ 250 := by positivity
  have h2 : (2.08 : ℝ) ^ 21 ≤ ((27 : ℝ) / 25) ^ 250 := by
    have e1 : ((27 : ℝ) / 25) ^ 250 = (27 : ℝ) ^ 250 / (25 : ℝ) ^ 250 := by rw [div_pow]
    have e2 : (2.08 : ℝ) ^ 21 = (52 : ℝ) ^ 21 / (25 : ℝ) ^ 21 := by
      have h52 : (2.08 : ℝ) = (52 : ℝ) / 25 := by norm_num
      rw [h52, div_pow]
    rw [e1, e2, div_le_div_iff₀ hd1 hd2]
    exact_mod_cast (show (52:ℕ)^21 * 25^250 ≤ (27:ℕ)^250 * 25^21 from by decide)
  exact h2

/-- Merging `x^a · x^{1/2} = x^b` when `a + 1/2 = b`. -/
theorem rpow_merge {x a b : ℝ} (hx : 0 < x) (h : a + (1 : ℝ) / 2 = b) :
    x ^ a * x ^ ((1 : ℝ) / 2) = x ^ b := by
  calc x ^ a * x ^ ((1 : ℝ) / 2)
      = x ^ (a + (1 : ℝ) / 2) := (Real.rpow_add hx a ((1 : ℝ) / 2)).symm
    _ = x ^ b := by rw [h]

/-- Splitting `(c·lam·e^{-lam})^{21/250}` into factors. -/
theorem rpow_exp_split {lam : ℝ} (hlam : (150 : ℝ) ≤ lam) :
    ((2.08 : ℝ) * lam * Real.exp (-lam)) ^ ((21 : ℝ) / 250)
      = (2.08 : ℝ) ^ ((21 : ℝ) / 250) * lam ^ ((21 : ℝ) / 250)
          * Real.exp (-((21 : ℝ) / 250) * lam) := by
  have hlam0 : (0 : ℝ) ≤ lam := le_trans (by norm_num) hlam
  have hlam2 : (0 : ℝ) ≤ (2.08 : ℝ) * lam := mul_nonneg (by norm_num) hlam0
  have hexp0 : (0 : ℝ) ≤ Real.exp (-lam) := le_of_lt (Real.exp_pos (-lam))
  have step1 : (((2.08 : ℝ) * lam) * Real.exp (-lam)) ^ ((21 : ℝ) / 250)
      = ((2.08 : ℝ) * lam) ^ ((21 : ℝ) / 250) * (Real.exp (-lam)) ^ ((21 : ℝ) / 250) :=
    Real.mul_rpow hlam2 hexp0
  have step2 : ((2.08 : ℝ) * lam) ^ ((21 : ℝ) / 250)
      = (2.08 : ℝ) ^ ((21 : ℝ) / 250) * lam ^ ((21 : ℝ) / 250) :=
    Real.mul_rpow (by norm_num) hlam0
  have hexp : (Real.exp (-lam)) ^ ((21 : ℝ) / 250)
      = Real.exp (-((21 : ℝ) / 250) * lam) := by
    have hd : Real.log (Real.exp (-lam)) = -lam := Real.log_exp (-lam)
    rw [Real.rpow_def_of_pos (Real.exp_pos (-lam)) ((21 : ℝ) / 250), hd]
    exact congrArg Real.exp (by ring)
  rw [step1, step2, hexp]

/-- `√x ≤ y` from `x ≤ y²`. -/
theorem sqrt_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y * y) : Real.sqrt x ≤ y := by
  have h2 : Real.sqrt (y * y) = y := by
    rw [← pow_two, Real.sqrt_sq hy]
  calc Real.sqrt x ≤ Real.sqrt (y * y) := Real.sqrt_le_sqrt h
    _ = y := h2

/-- `√(e^t) = e^{t/2}`. -/
theorem sqrt_exp {t : ℝ} : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
  have hp : (0 : ℝ) < Real.sqrt (Real.exp t) := Real.sqrt_pos.mpr (Real.exp_pos t)
  have hl : Real.log (Real.sqrt (Real.exp t)) = t / 2 := by
    rw [Real.log_sqrt (Real.exp_pos t).le, Real.log_exp]
  calc Real.sqrt (Real.exp t) = Real.exp (Real.log (Real.sqrt (Real.exp t))) :=
        (Real.exp_log hp).symm
    _ = Real.exp (t / 2) := congrArg Real.exp hl

/-- `√(√N) = e^{ell/4}` when `ell = log N`. -/
theorem sqrt_sqrt_exp {N : ℕ} (hN2 : 2 ≤ N) (ell : ℝ) (h_ell : ell = Real.log (N : ℝ)) :
    Real.sqrt (Real.sqrt (N : ℝ)) = Real.exp (ell / 4) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
  have hNp : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < N from lt_of_lt_of_le (by norm_num) hN2)
  have h1 : Real.sqrt (N : ℝ) = Real.exp (Real.log (N : ℝ) / 2) := by
    have hp : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNp
    have hl : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 := by
      rw [Real.log_sqrt hN0]
    calc Real.sqrt (N : ℝ) = Real.exp (Real.log (Real.sqrt (N : ℝ))) := (Real.exp_log hp).symm
      _ = Real.exp (Real.log (N : ℝ) / 2) := congrArg Real.exp hl
  have he : (Real.log (N : ℝ) / 2) / 2 = Real.log (N : ℝ) / 4 := by ring
  rw [h_ell, h1, sqrt_exp, he]

/-! ### E8 chains: the five one-level estimates -/

/-- Chain c1: the sieve-cover term `(1 + log A)/log K ≤ (17/10)/√lam`. -/
theorem c1 {lam s K A : ℝ} (_hK0 : 0 < K) (hKsq : Real.log K = s ^ 2)
    (hs : (17 : ℝ) / 2 ≤ s) (hsl : Real.sqrt lam ≤ Real.sqrt 2 * s)
    (hlam0 : (0 : ℝ) < lam) (hlogA : (1 : ℝ) + Real.log A ≤ 17 / 10 + s) :
    (1 + Real.log A) / Real.log K ≤ 17 / 10 / Real.sqrt lam := by
  have hsp : (0 : ℝ) < s := lt_of_lt_of_le (by norm_num) hs
  have hsq0 : (0 : ℝ) < s ^ 2 := pow_pos hsp 2
  have hsqrtlam0 : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hp : (17 : ℝ) / 2 * s ≤ s ^ 2 := by nlinarith
  have step1 : (17 / 10 + s) / s ^ 2 ≤ 6 / 5 / s := by
    rw [div_le_div_iff₀ hsq0 hsp]
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 17 / 12 := sqrt_le_sq (by norm_num) (by norm_num)
  have step2 : 6 / 5 / s ≤ 17 / 10 / Real.sqrt lam := by
    rw [div_le_div_iff₀ hsp hsqrtlam0]
    have h1 : Real.sqrt lam ≤ (17 : ℝ) / 12 * s :=
      le_trans hsl (mul_le_mul_of_nonneg_right hsqrt2 (le_of_lt hsp))
    linarith
  calc (1 + Real.log A) / Real.log K ≤ (17 / 10 + s) / s ^ 2 := by
        rw [hKsq, div_le_div_iff₀ hsq0 hsq0]
        exact mul_le_mul_of_nonneg_right hlogA hsq0.le
    _ ≤ 6 / 5 / s := step1
    _ ≤ 17 / 10 / Real.sqrt lam := step2

/-- Chain c2: `1/m + A⁻² + 3/(2A) ≤ 1/(100·√lam)`. -/
theorem c2 {N m : ℕ} (hmN : N ≤ m) (hm0 : (0 : ℝ) < (m : ℝ)) {lam ell s A : ℝ}
    (h2s : 2 * s ≤ lam) (hlelam : lam ≤ ell) (hell : ell = Real.log (N : ℝ))
    (hN0 : (0 : ℝ) < (N : ℝ)) (hs8 : (8 : ℝ) ≤ s) (hAge : Real.exp s ≤ A)
    (hsl : Real.sqrt lam ≤ Real.sqrt 2 * s) (hlam0 : (0 : ℝ) < lam) :
    (1 : ℝ) / (m : ℝ) + 1 / A ^ 2 + 3 / (2 * A) ≤ 1 / (100 * Real.sqrt lam) := by
  have hA0 : (0 : ℝ) < A := lt_of_lt_of_le (Real.exp_pos s) hAge
  have hNexp : (N : ℝ) = Real.exp ell :=
    ((congrArg Real.exp hell).trans (Real.exp_log hN0)).symm
  have hmem : Real.exp (2 * s) ≤ (m : ℝ) := by
    calc Real.exp (2 * s) ≤ Real.exp ell := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := hNexp.symm
      _ ≤ (m : ℝ) := by exact_mod_cast hmN
  have hinv : (1 : ℝ) / (m : ℝ) ≤ (Real.exp (2 * s))⁻¹ := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hm0 (Real.exp_pos (2 * s))).mpr (by linarith)
  have h2s2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [show (2 : ℝ) * s = s + s from by ring, Real.exp_add]
  have hAinv : (1 : ℝ) / A ^ 2 ≤ (Real.exp (2 * s))⁻¹ := by
    have h1 : Real.exp (2 * s) ≤ A ^ 2 := by
      have hp := pow_le_pow_left₀ (Real.exp_pos s).le hAge 2
      rw [pow_two, pow_two] at hp
      rw [← h2s2] at hp
      rwa [pow_two]
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ (pow_pos hA0 2) (Real.exp_pos (2 * s))).mpr (by linarith)
  have hge4 : (4 : ℝ) ≤ Real.exp s := by
    have := exp_ge_eight_eighth_mul_s (show (8 : ℝ) ≤ s from by linarith)
    have h8m : ((2980 : ℝ) / 8) * 8 ≤ ((2980 : ℝ) / 8) * s :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hterm3 : 3 / (2 * A) ≤ 3 / (2 * Real.exp s) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hA0)
      (mul_pos (by norm_num) (Real.exp_pos s))]
    linarith
  have hq0 : (0 : ℝ) ≤ (Real.exp s)⁻¹ := by positivity
  have hq : (4 : ℝ) * (Real.exp s)⁻¹ ≤ 1 := by
    have heq : (4 : ℝ) * (Real.exp s)⁻¹ = 4 / Real.exp s := by ring
    rw [heq, div_le_iff₀ (Real.exp_pos s)]
    linarith
  have hstep : (4 : ℝ) * (Real.exp s)⁻¹ * (Real.exp s)⁻¹ ≤ 1 * (Real.exp s)⁻¹ :=
    mul_le_mul_of_nonneg_right hq hq0
  have e2 : (Real.exp (2 * s))⁻¹ = (Real.exp s)⁻¹ * (Real.exp s)⁻¹ := by
    rw [h2s2, mul_inv]
  have h2 : (2 : ℝ) * (Real.exp (2 * s))⁻¹ ≤ (1 : ℝ) / 2 * (Real.exp s)⁻¹ := by
    nlinarith [hstep, e2]
  have h3 : 3 / (2 * Real.exp s) ≤ 3 / 2 * (Real.exp s)⁻¹ := by
    ring_nf
    exact le_refl _
  have hsum : (1 : ℝ) / (m : ℝ) + 1 / A ^ 2 + 3 / (2 * A) ≤ 2 * (Real.exp s)⁻¹ := by
    have h1 : (1 : ℝ) / (m : ℝ) + 1 / A ^ 2 ≤ 2 * (Real.exp (2 * s))⁻¹ := by linarith
    linarith
  have hfin : (2 : ℝ) * (Real.exp s)⁻¹ ≤ 1 / (100 * Real.sqrt lam) := by
    have heq2 : (2 : ℝ) * (Real.exp s)⁻¹ = 2 / Real.exp s := by ring
    rw [heq2, div_le_div_iff₀ (Real.exp_pos s)
      (mul_pos (by norm_num : (0 : ℝ) < 100) (Real.sqrt_pos.mpr hlam0))]
    have h1 : Real.sqrt lam ≤ (3 : ℝ) / 2 * s :=
      le_trans hsl (mul_le_mul_of_nonneg_right (sqrt_le_sq (by norm_num) (by norm_num))
        (by nlinarith))
    have h3 : (200 : ℝ) * Real.sqrt lam ≤ (2980 : ℝ) / 8 * s := by
      have t1 : (200 : ℝ) * Real.sqrt lam ≤ (200 : ℝ) * ((3 : ℝ) / 2 * s) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      linarith
    linarith [exp_ge_eight_eighth_mul_s (show (8 : ℝ) ≤ s from by linarith)]
  linarith

set_option exponentiation.threshold 1000 in
/-- Chain c4: the exceptional-set tail term
`16·√T·(4T/log m)^κ ≤ 1/(100·√lam)`. -/
theorem c4 {N m : ℕ} (_hmN : N ≤ m) (hN2 : 2 ≤ N) {lam ell s T : ℝ}
    (h150 : (150 : ℝ) ≤ lam) (hs : (17 : ℝ) / 2 ≤ s) (hKsq : T = s ^ 2)
    (hKhi : T ≤ 51 / 100 * lam) (hell : ell = Real.log (N : ℝ))
    (hexp : ell = Real.exp lam) (hlogm : Real.log (N : ℝ) ≤ Real.log (m : ℝ)) :
    16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ kappaThmA
      ≤ 1 / (100 * Real.sqrt lam) := by
  have hlam0 : (0 : ℝ) < lam := lt_of_lt_of_le (by norm_num) h150
  have hsqrtlam0 : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hT0 : (0 : ℝ) < T := by rw [hKsq]; exact pow_pos (by linarith) 2
  have hseq : Real.sqrt T = s := by rw [hKsq, Real.sqrt_sq hs0]
  have hNpos : (1 : ℕ) < N := lt_of_lt_of_le (by norm_num) hN2
  have hN1 : (0 : ℕ) < N := lt_trans (by norm_num) hNpos
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hln0 : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos hN1r
  have hlm0 : (0 : ℝ) < Real.log (m : ℝ) := lt_of_lt_of_le hln0 hlogm
  have hellm : ell ≤ Real.log (m : ℝ) := by rw [hell]; exact hlogm
  have hell0 : (0 : ℝ) < ell := by rw [hell]; exact hln0
  have h4T : (4 : ℝ) * T ≤ (51 : ℝ) / 25 * lam := by linarith
  have hbase1le : 4 * T / Real.log (m : ℝ) ≤ 4 * T / ell := by
    rw [div_le_div_iff₀ hlm0 hell0]
    exact mul_le_mul_of_nonneg_left hellm (by nlinarith)
  have hbase1pos : (0 : ℝ) < 4 * T / Real.log (m : ℝ) := div_pos (by nlinarith) hlm0
  have hbase1le1 : 4 * T / Real.log (m : ℝ) ≤ 1 :=
    le_trans hbase1le
      ((div_le_iff₀ hell0).mpr (by linarith [h4T, exp_ge_204_lam h150, hexp]))
  have hbase2 : 4 * T / ell ≤ (2.08 : ℝ) * lam * Real.exp (-lam) := by
    have hexpneg : Real.exp (-lam) = (Real.exp lam)⁻¹ := Real.exp_neg lam
    have hshape : ((2.08 : ℝ) * lam) * Real.exp (-lam) = (2.08 : ℝ) * lam / ell := by
      rw [hexpneg, div_eq_mul_inv, ← hexp]
    have hdiv : 4 * T / ell ≤ (2.08 : ℝ) * lam / ell := by
      rw [div_le_div_iff₀ hell0 hell0]
      exact mul_le_mul_of_nonneg_right (by linarith) hell0.le
    rwa [hshape]
  have hstep1 : (4 * T / Real.log (m : ℝ)) ^ kappaThmA
      ≤ (4 * T / Real.log (m : ℝ)) ^ ((21 : ℝ) / 250) :=
    rpow_antitone_base hbase1pos hbase1le1 (le_of_lt kappa_gt)
  have hstep2 : (4 * T / Real.log (m : ℝ)) ^ ((21 : ℝ) / 250)
      ≤ ((2.08 : ℝ) * lam * Real.exp (-lam)) ^ ((21 : ℝ) / 250) :=
    rpow_base_mono hbase1pos (le_trans hbase1le hbase2) (by norm_num)
  have hstep3 : ((2.08 : ℝ) * lam * Real.exp (-lam)) ^ ((21 : ℝ) / 250)
      = (2.08 : ℝ) ^ ((21 : ℝ) / 250) * lam ^ ((21 : ℝ) / 250)
          * Real.exp (-((21 : ℝ) / 250) * lam) :=
    rpow_exp_split h150
  have hslam : s ≤ (361 : ℝ) / 500 * Real.sqrt lam := by
    have h2 : Real.sqrt T ≤ Real.sqrt ((51 : ℝ) / 100 * lam) := Real.sqrt_le_sqrt hKhi
    rw [hseq] at h2
    have h3 : Real.sqrt ((51 : ℝ) / 100 * lam) = Real.sqrt ((51 : ℝ) / 100) * Real.sqrt lam :=
      Real.sqrt_mul (by norm_num) lam
    rw [h3] at h2
    have h4 : Real.sqrt ((51 : ℝ) / 100) ≤ (361 : ℝ) / 500 :=
      sqrt_le_sq (by norm_num) (by norm_num)
    exact le_trans h2 (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg lam))
  have hchain : 16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ kappaThmA
      ≤ 16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * lam ^ ((73 : ℝ) / 125)
          * Real.exp (-((21 : ℝ) / 250) * lam) := by
    calc 16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ kappaThmA
        ≤ 16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ ((21 : ℝ) / 250) :=
          mul_le_mul_of_nonneg_left hstep1
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))
      _ ≤ 16 * Real.sqrt T * ((2.08 : ℝ) * lam * Real.exp (-lam)) ^ ((21 : ℝ) / 250) :=
          mul_le_mul_of_nonneg_left hstep2
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg T))
      _ = 16 * Real.sqrt T * ((2.08 : ℝ) ^ ((21 : ℝ) / 250) * lam ^ ((21 : ℝ) / 250)
              * Real.exp (-((21 : ℝ) / 250) * lam)) := by rw [hstep3]
      _ ≤ 16 * ((361 : ℝ) / 500) * Real.sqrt lam
              * ((2.08 : ℝ) ^ ((21 : ℝ) / 250) * lam ^ ((21 : ℝ) / 250)
                  * Real.exp (-((21 : ℝ) / 250) * lam)) := by
          refine mul_le_mul_of_ineqs ?_ le_rfl ?_ ?_
          · rw [hseq]; linarith [hslam]
          · exact mul_nonneg
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg hlam0.le _)) (Real.exp_nonneg _)
          · exact mul_nonneg (by norm_num) (Real.sqrt_nonneg lam)
      _ ≤ 16 * ((361 : ℝ) / 500) * Real.sqrt lam * (((27 : ℝ) / 25) * lam ^ ((21 : ℝ) / 250)
              * Real.exp (-((21 : ℝ) / 250) * lam)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg lam))
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_right two08_pow_2125_le
            (Real.rpow_nonneg hlam0.le _)
      _ = 16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * (lam ^ ((21 : ℝ) / 250)
              * lam ^ ((1 : ℝ) / 2)) * Real.exp (-((21 : ℝ) / 250) * lam) := by
          rw [Real.sqrt_eq_rpow]; ring
      _ = 16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * lam ^ ((73 : ℝ) / 125)
              * Real.exp (-((21 : ℝ) / 250) * lam) :=
          by rw [rpow_merge hlam0 (show (21 : ℝ) / 250 + (1 : ℝ) / 2 = (73 : ℝ) / 125 from by norm_num)]
  have hsqrtlam : Real.sqrt lam = lam ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow lam
  have h150rpow : ((150 : ℝ)) ^ ((271 : ℝ) / 250) ≤ 229 := by
    refine rpow_div_le_of_pow (by norm_num) (by norm_num) (by norm_num) ?_
    exact_mod_cast (show (150 : ℕ) ^ 271 ≤ (229 : ℕ) ^ 250 by decide)
  have htpow {t : ℝ} (ht1 : 1 ≤ t) :
      t ^ ((271 : ℝ) / 250) ≤ Real.exp (((63 : ℝ) / 5) * (t - 1)) := by
    have htp : (0 : ℝ) < t := by linarith
    calc t ^ ((271 : ℝ) / 250)
        = Real.exp (Real.log t * ((271 : ℝ) / 250)) := Real.rpow_def_of_pos htp ((271 : ℝ) / 250)
      _ ≤ Real.exp (((63 : ℝ) / 5) * (t - 1)) := by
          apply Real.exp_le_exp.mpr
          have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htp
          nlinarith
  have htlam : lam ^ ((271 : ℝ) / 250) * Real.exp (-((21 : ℝ) / 250) * lam)
      ≤ 229 * Real.exp (-(63 : ℝ) / 5) := by
    have ht1 : (1 : ℝ) ≤ lam / 150 := by linarith
    have htp : (0 : ℝ) < lam / 150 := by linarith
    have hsplit : lam ^ ((271 : ℝ) / 250)
        = ((150 : ℝ)) ^ ((271 : ℝ) / 250) * ((lam / 150) ^ ((271 : ℝ) / 250)) := by
      rw [← Real.mul_rpow (show (0 : ℝ) ≤ (150 : ℝ) by norm_num) (by linarith)]
      congr 1
      field_simp
    have hcomb : Real.exp (((63 : ℝ) / 5) * (lam / 150 - 1)) * Real.exp (-((21 : ℝ) / 250) * lam)
        = Real.exp (-(63 : ℝ) / 5) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc lam ^ ((271 : ℝ) / 250) * Real.exp (-((21 : ℝ) / 250) * lam)
        = ((150 : ℝ)) ^ ((271 : ℝ) / 250) * ((lam / 150) ^ ((271 : ℝ) / 250))
            * Real.exp (-((21 : ℝ) / 250) * lam) := by rw [hsplit]
      _ ≤ 229 * Real.exp (((63 : ℝ) / 5) * (lam / 150 - 1))
            * Real.exp (-((21 : ℝ) / 250) * lam) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact mul_le_mul_of_ineqs h150rpow (htpow ht1)
            (Real.rpow_nonneg (by linarith) _) (by norm_num)
      _ ≤ 229 * Real.exp (-(63 : ℝ) / 5) := by
          have h1 : Real.exp (((63 : ℝ) / 5) * (lam / 150 - 1))
                * Real.exp (-((21 : ℝ) / 250) * lam) = Real.exp (-(63 : ℝ) / 5) := hcomb
          rw [mul_assoc, h1]
  have hstepA : (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * lam ^ ((271 : ℝ) / 250)
      * Real.exp (-((21 : ℝ) / 250) * lam)
      ≤ (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * 229 * Real.exp (-(63 : ℝ) / 5) := by
    calc (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * lam ^ ((271 : ℝ) / 250)
        * Real.exp (-((21 : ℝ) / 250) * lam)
        = (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * (lam ^ ((271 : ℝ) / 250)
            * Real.exp (-((21 : ℝ) / 250) * lam)) := by ring
      _ ≤ (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * (229 * Real.exp (-(63 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_left htlam (by norm_num)
      _ = (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * 229 * Real.exp (-(63 : ℝ) / 5) := by ring
  have hstepB : (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * 229 * Real.exp (-(63 : ℝ) / 5)
      ≤ (1 : ℝ) / 100 := by
    have hcore : (16 : ℝ) * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * 229
        ≤ (1 / 100) * (54.59 : ℝ) ^ 3 * (9 / 5) := by norm_num
    have hexpmul : Real.exp ((63 : ℝ) / 5) * Real.exp (-(63 : ℝ) / 5) = 1 := by
      rw [← Real.exp_add, show ((63 : ℝ) / 5) + (-(63 : ℝ) / 5) = 0 from by ring,
        Real.exp_zero]
    have hneg0 : (0 : ℝ) ≤ Real.exp (-(63 : ℝ) / 5) := le_of_lt (Real.exp_pos _)
    have hp : ((1 : ℝ) / 100 * (54.59 : ℝ) ^ 3 * (9 / 5))
        ≤ ((1 : ℝ) / 100) * Real.exp ((63 : ℝ) / 5) := by
      calc (1 : ℝ) / 100 * (54.59 : ℝ) ^ 3 * (9 / 5)
          = (1 : ℝ) / 100 * ((54.59 : ℝ) ^ 3 * (9 / 5)) := by ring
        _ ≤ (1 : ℝ) / 100 * Real.exp ((63 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left exp_sixthreefifths (by norm_num)
    have h2 : ((1 : ℝ) / 100 * (54.59 : ℝ) ^ 3 * (9 / 5)) * Real.exp (-(63 : ℝ) / 5)
        ≤ (1 : ℝ) / 100 := by
      calc ((1 : ℝ) / 100 * (54.59 : ℝ) ^ 3 * (9 / 5)) * Real.exp (-(63 : ℝ) / 5)
          ≤ ((1 : ℝ) / 100) * Real.exp ((63 : ℝ) / 5) * Real.exp (-(63 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right hp (le_of_lt (Real.exp_pos _))
        _ = ((1 : ℝ) / 100) * (Real.exp ((63 : ℝ) / 5) * Real.exp (-(63 : ℝ) / 5)) := by ring
        _ = (1 : ℝ) / 100 := by rw [hexpmul, mul_one]
    calc (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * 229 * Real.exp (-(63 : ℝ) / 5)
        = (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * 229) * Real.exp (-(63 : ℝ) / 5) := by ring
      _ ≤ ((1 : ℝ) / 100 * (54.59 : ℝ) ^ 3 * (9 / 5)) * Real.exp (-(63 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hcore hneg0
      _ ≤ (1 : ℝ) / 100 := h2
  have hmul : (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * lam ^ ((73 : ℝ) / 125)
      * Real.exp (-((21 : ℝ) / 250) * lam)) * Real.sqrt lam ≤ (1 : ℝ) / 100 := by
    have hre : (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * lam ^ ((73 : ℝ) / 125)
        * Real.exp (-((21 : ℝ) / 250) * lam)) * Real.sqrt lam
        = (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25)) * lam ^ ((271 : ℝ) / 250)
            * Real.exp (-((21 : ℝ) / 250) * lam) := by
      rw [hsqrtlam, ← rpow_merge hlam0
        (show (73 : ℝ) / 125 + (1 : ℝ) / 2 = (271 : ℝ) / 250 from by norm_num)]
      ring
    rw [hre]
    exact hstepA.trans hstepB
  have hfin0 : 16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ kappaThmA * Real.sqrt lam
      ≤ (1 : ℝ) / 100 :=
    calc 16 * Real.sqrt T * (4 * T / Real.log (m : ℝ)) ^ kappaThmA * Real.sqrt lam
        ≤ (16 * ((361 : ℝ) / 500) * ((27 : ℝ) / 25) * lam ^ ((73 : ℝ) / 125)
            * Real.exp (-((21 : ℝ) / 250) * lam)) * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right hchain (Real.sqrt_nonneg lam)
      _ ≤ (1 : ℝ) / 100 := hmul
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 100) hsqrtlam0)]
  nlinarith [hfin0, hsqrtlam0.le]

/-- Chain c5: `(1/2)·B·A²/√m ≤ B/√(√N)`. -/
theorem c5 {N m : ℕ} (hmN : N ≤ m) (hN2 : 2 ≤ N) (hm0 : (0 : ℝ) < (m : ℝ))
    {lam ell s A B : ℝ} (h2s : 2 * s ≤ lam) (hs : (17 : ℝ) / 2 ≤ s)
    (hell : ell = Real.log (N : ℝ)) (hexp : ell = Real.exp lam)
    (hAle : A ≤ 2 * Real.exp s) (hA0 : (0 : ℝ) ≤ A) (hB0 : (0 : ℝ) ≤ B) :
    (1 : ℝ) / 2 * B * (A ^ 2 / Real.sqrt ((m : ℝ)))
      ≤ B / Real.sqrt (Real.sqrt ((N : ℝ))) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (0 : ℕ) < N from lt_of_lt_of_le (by norm_num) hN2)
  have hss : Real.sqrt (Real.sqrt ((N : ℝ))) = Real.exp (ell / 4) :=
    sqrt_sqrt_exp hN2 ell hell
  have he2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by
    rw [show (2 : ℝ) * s = s + s from by ring, Real.exp_add]
  have hA2 : A ^ 2 ≤ 4 * Real.exp (2 * s) := by
    have h1 : A * A ≤ (2 * Real.exp s) * (2 * Real.exp s) :=
      mul_le_mul hAle hAle (by nlinarith) (by nlinarith)
    nlinarith [h1, he2]
  have hsqub : (17 : ℝ) / 2 * ((17 : ℝ) / 2) ≤ s * s := by
    have := mul_le_mul hs hs (by norm_num) (by linarith)
    nlinarith
  have hlamge : Real.exp lam ≥ s ^ 2 := by
    have h1 : s ^ 2 ≤ Real.exp (2 * s) := by
      nlinarith [exp_ge_sq_half (show (0 : ℝ) ≤ 2 * s by nlinarith)]
    have h2 : Real.exp (2 * s) ≤ Real.exp lam := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hbig : (8 : ℝ) * s + 14 / 5 ≤ Real.exp lam := by
    have h1 : (17 : ℝ) / 2 * s ≤ s * s := mul_le_mul hs le_rfl (by linarith) (by linarith)
    nlinarith [h1, hlamge]
  have hll : (2 : ℝ) * s + 7 / 10 ≤ ell / 4 := by
    linarith [hbig, hexp]
  have h2ge : (2 : ℝ) * Real.exp (2 * s) ≤ Real.exp (ell / 4) := by
    have h2le : (2 : ℝ) ≤ Real.exp ((7 : ℝ) / 10) := by
      have h := log_two_le_seven_tenths
      have u : Real.exp (Real.log 2) ≤ Real.exp ((7 : ℝ) / 10) := Real.exp_le_exp.mpr h
      rwa [Real.exp_log (show (0 : ℝ) < 2 by norm_num)] at u
    calc (2 : ℝ) * Real.exp (2 * s) ≤ Real.exp (2 * s) * Real.exp ((7 : ℝ) / 10) := by
          nlinarith [h2le, (Real.exp_pos (2 * s))]
      _ = Real.exp (2 * s + (7 : ℝ) / 10) := (Real.exp_add (2 * s) ((7 : ℝ) / 10)).symm
      _ ≤ Real.exp (ell / 4) := Real.exp_le_exp.mpr (by nlinarith [hll])
  have hA2ss : A ^ 2 ≤ 2 * Real.sqrt (Real.sqrt ((N : ℝ))) := by
    calc A ^ 2 ≤ 4 * Real.exp (2 * s) := hA2
      _ ≤ 2 * (2 * Real.exp (2 * s)) := by nlinarith
      _ ≤ 2 * Real.exp (ell / 4) := by nlinarith [h2ge]
      _ = 2 * Real.sqrt (Real.sqrt ((N : ℝ))) := by rw [hss]
  have hsm0 : (0 : ℝ) < Real.sqrt ((m : ℝ)) := Real.sqrt_pos.mpr hm0
  have hsq0 : (0 : ℝ) < Real.sqrt (Real.sqrt ((N : ℝ))) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN0)
  have hd : A ^ 2 / Real.sqrt ((m : ℝ))
      ≤ 2 * Real.sqrt (Real.sqrt ((N : ℝ))) / Real.sqrt ((m : ℝ)) := by
    rw [div_le_div_iff₀ hsm0 hsm0]
    exact mul_le_mul_of_nonneg_right hA2ss hsm0.le
  calc (1 : ℝ) / 2 * B * (A ^ 2 / Real.sqrt ((m : ℝ)))
      ≤ (1 : ℝ) / 2 * B * (2 * Real.sqrt (Real.sqrt ((N : ℝ))) / Real.sqrt ((m : ℝ))) :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) hB0)
    _ = B * (Real.sqrt (Real.sqrt ((N : ℝ))) / Real.sqrt ((m : ℝ))) := by ring
    _ ≤ B * (1 / Real.sqrt (Real.sqrt ((N : ℝ)))) := by
        have hkey : Real.sqrt (Real.sqrt ((N : ℝ))) * Real.sqrt (Real.sqrt ((N : ℝ)))
            ≤ Real.sqrt ((m : ℝ)) := by
          rw [Real.mul_self_sqrt (Real.sqrt_nonneg ((N : ℝ)))]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hmN)
        exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hsm0 hsq0).mpr (by linarith [hkey]))
          hB0
    _ = B / Real.sqrt (Real.sqrt ((N : ℝ))) := by ring

set_option maxHeartbeats 1000000 in
/-- Chain c3: the smallAKError term over `m`,
`E/m ≤ 3/(100·√lam)` for `E ≤ A·(KA)^{KA}`. -/
theorem c3 {N m : ℕ} (hmN : N ≤ m) (hN2 : 2 ≤ N) (hm0 : (0 : ℝ) < (m : ℝ))
    {lam ell s K A E : ℝ} (h150 : (150 : ℝ) ≤ lam) (hlelam : lam ≤ ell)
    (hell : ell = Real.log (N : ℝ)) (hexp : ell = Real.exp lam)
    (hK2 : (2 : ℝ) < K) (hA2 : (2 : ℝ) ≤ A) (hK0 : (0 : ℝ) < K) (hA0 : (0 : ℝ) < A)
    (hKsq : Real.log K = s ^ 2) (hKhi : Real.log K ≤ 51 / 100 * lam)
    (hs8 : (8 : ℝ) ≤ s) (hlogA : Real.log A ≤ s + 1 / 1000)
    (_hE0 : (0 : ℝ) ≤ E) (hE : E ≤ A * (K * A) ^ (K * A)) :
    E / (m : ℝ) ≤ 3 / (100 * Real.sqrt lam) := by
  have hlam0 : (0 : ℝ) < lam := lt_of_lt_of_le (by norm_num) h150
  have hsqrtlam0 : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hKA : (0 : ℝ) < K * A := mul_pos hK0 hA0
  have hKA1 : (1 : ℝ) < K * A := by nlinarith
  have hlogKApos : (0 : ℝ) < Real.log (K * A) := Real.log_pos hKA1
  -- s ≤ (51/800)·lam
  have hss : s * 8 ≤ s ^ 2 := by
    have hs0 : (0 : ℝ) ≤ s := by linarith
    nlinarith
  have hss2 : s ^ 2 ≤ 51 / 100 * lam := by rw [← hKsq]; exact hKhi
  have hslam8 : s ≤ 51 / 800 * lam := by linarith [hss, hss2]
  -- log(K·A) ≤ (83/125)·lam
  have hlogKA : Real.log (K * A) ≤ 83 / 125 * lam := by
    have h1 : Real.log (K * A) = Real.log K + Real.log A := Real.log_mul hK0.ne' hA0.ne'
    rw [h1]
    have h3 : (1 : ℝ) / 1000 ≤ 361 / 4000 * lam := by linarith
    linarith [hKhi, hlogA, hslam8, h3]
  have hKArpow : K * A ≤ Real.exp (83 / 125 * lam) := by
    have h1 : K * A = Real.exp (Real.log (K * A)) := (Real.exp_log hKA).symm
    rw [h1]
    exact Real.exp_le_exp.mpr hlogKA
  have hKAlogKA : (K * A) * Real.log (K * A)
      ≤ Real.exp (83 / 125 * lam) * (83 / 125 * lam) :=
    mul_le_mul hKArpow hlogKA hlogKApos.le (by nlinarith)
  have hEpos : (0 : ℝ) < A * (K * A) ^ (K * A) :=
    mul_pos hA0 (Real.rpow_pos_of_pos hKA _)
  have hpow : (0 : ℝ) < (K * A) ^ (K * A) := Real.rpow_pos_of_pos hKA _
  have hlogbig : Real.log (A * (K * A) ^ (K * A))
      = Real.log A + (K * A) * Real.log (K * A) := by
    rw [Real.log_mul hA0.ne' (ne_of_gt hpow), Real.log_rpow hKA (K * A)]
  -- log(A·(KA)^(KA)) ≤ ell/4
  have hbig_le : Real.log (A * (K * A) ^ (K * A)) ≤ ell / 4 := by
    rw [hlogbig]
    have hq : (2 : ℝ) * lam ≤ Real.exp lam := by
      nlinarith [exp_ge_sq_half (show (0 : ℝ) ≤ lam from by linarith)]
    have hpart1 : s + 1 / 1000 ≤ Real.exp lam / 8 := by
      have ht : (1 : ℝ) / 1000 ≤ lam / 8 := by linarith
      linarith [hslam8, ht, hq]
    have hs336 : (42 : ℝ) / 125 * lam ≥ 8 := by linarith
    have hge := exp_ge_eight_eighth_mul_s hs336
    have h8mul : (8 : ℝ) * (83 / 125 * lam) ≤ (2980 : ℝ) / 8 * (42 / 125 * lam) := by
      linarith
    have hstep1 : (8 : ℝ) * (83 / 125 * lam) * Real.exp (83 / 125 * lam)
        ≤ ((2980 : ℝ) / 8 * (42 / 125 * lam)) * Real.exp (83 / 125 * lam) :=
      mul_le_mul_of_nonneg_right h8mul (Real.exp_nonneg _)
    have hstep2 : ((2980 : ℝ) / 8 * (42 / 125 * lam)) * Real.exp (83 / 125 * lam)
        ≤ Real.exp (42 / 125 * lam) * Real.exp (83 / 125 * lam) :=
      mul_le_mul_of_nonneg_right hge (Real.exp_nonneg _)
    have hsplit : Real.exp (83 / 125 * lam) * Real.exp (42 / 125 * lam)
        = Real.exp lam := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpart2 : (8 : ℝ) * (83 / 125 * lam) * Real.exp (83 / 125 * lam)
        ≤ Real.exp lam := by
      linarith [hstep1, hstep2, hsplit]
    have hpart3 : (83 / 125 * lam) * Real.exp (83 / 125 * lam) ≤ Real.exp lam / 8 := by
      linarith [hpart2]
    rw [hexp]
    linarith [hpart1, hpart3, hKAlogKA]
  have hE4 : E ≤ Real.exp (ell / 4) := by
    calc E ≤ A * (K * A) ^ (K * A) := hE
      _ = Real.exp (Real.log (A * (K * A) ^ (K * A))) :=
          (Real.exp_log hEpos).symm
      _ ≤ Real.exp (ell / 4) := Real.exp_le_exp.mpr hbig_le
  have hNpos : (0 : ℕ) < N := lt_of_lt_of_le (by norm_num) hN2
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNexp : (N : ℝ) = Real.exp ell :=
    ((congrArg Real.exp hell).trans (Real.exp_log hN0)).symm
  have hme : Real.exp ell ≤ (m : ℝ) := by rw [← hNexp]; exact_mod_cast hmN
  have hdiv1 : Real.exp (ell / 4) / (m : ℝ) ≤ Real.exp (ell / 4) / Real.exp ell := by
    rw [div_le_div_iff₀ hm0 (Real.exp_pos ell)]
    exact mul_le_mul_of_nonneg_left hme (Real.exp_nonneg _)
  have hdiv2 : Real.exp (ell / 4) / Real.exp ell = Real.exp (-((3 : ℝ) / 4 * ell)) := by
    rw [← Real.exp_sub, show (ell / 4 - ell : ℝ) = -((3 : ℝ) / 4 * ell) from by ring]
  have hdiv3 : Real.exp (-((3 : ℝ) / 4 * ell)) ≤ Real.exp (-((3 : ℝ) / 4 * lam)) :=
    Real.exp_le_exp.mpr (by linarith [hlelam])
  have hsq := exp_ge_sq_half (show (0 : ℝ) ≤ (3 : ℝ) / 4 * lam from by nlinarith)
  have h9 : (9 : ℝ) / 64 * (lam * lam) ≤ Real.exp ((3 : ℝ) / 4 * lam) := by
    have hr : (9 : ℝ) / 64 * (lam * lam) = ((3 : ℝ) / 4 * lam / 2) ^ 2 := by ring
    rw [hr]; exact hsq
  have h9pos : (0 : ℝ) < (9 : ℝ) / 64 * (lam * lam) :=
    mul_pos (by norm_num) (mul_pos hlam0 hlam0)
  have hinv : Real.exp (-((3 : ℝ) / 4 * lam)) ≤ 64 / (9 * (lam * lam)) := by
    rw [Real.exp_neg]
    have hinv2 := (inv_le_inv₀ (Real.exp_pos _) h9pos).mpr h9
    have hshape : (((9 : ℝ) / 64 * (lam * lam))⁻¹ : ℝ) = 64 / (9 * (lam * lam)) := by ring
    rwa [hshape] at hinv2
  have hsqlam : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam0.le
  have h12 : (12 : ℝ) ≤ Real.sqrt lam := by
    have h := Real.sqrt_le_sqrt (show (144 : ℝ) ≤ lam from by linarith)
    norm_num at h
    linarith
  have h1sq : (1 : ℝ) ≤ Real.sqrt lam := le_trans (by norm_num) h12
  have hsqle : Real.sqrt lam ≤ lam := by
    have h : Real.sqrt lam * 1 ≤ Real.sqrt lam * Real.sqrt lam :=
      mul_le_mul_of_nonneg_left h1sq (Real.sqrt_nonneg lam)
    rwa [mul_one, hsqlam] at h
  have hp : (12 : ℝ) * Real.sqrt lam ≤ lam := by
    have h : (12 : ℝ) * Real.sqrt lam ≤ Real.sqrt lam * Real.sqrt lam :=
      mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg lam)
    rwa [hsqlam] at h
  have hlamsqlam : (150 : ℝ) * Real.sqrt lam ≤ lam * Real.sqrt lam :=
    mul_le_mul_of_nonneg_right h150 (Real.sqrt_nonneg lam)
  have hlamsqlam2 : (12 : ℝ) * (lam * Real.sqrt lam) ≤ lam * lam := by
    have h := mul_le_mul_of_nonneg_left hp (by linarith : (0 : ℝ) ≤ lam)
    linarith [h]
  have h6400 : (6400 : ℝ) * Real.sqrt lam ≤ 27 * (lam * lam) := by
    have h43 : (43 : ℝ) * Real.sqrt lam ≤ 27 * lam := by
      have h327 : (43 : ℝ) ≤ 27 * Real.sqrt lam := by linarith
      have h2 : (43 : ℝ) * Real.sqrt lam ≤ 27 * Real.sqrt lam * Real.sqrt lam :=
        mul_le_mul_of_nonneg_right h327 (Real.sqrt_nonneg lam)
      rw [mul_assoc, hsqlam] at h2
      exact h2
    calc (6400 : ℝ) * Real.sqrt lam ≤ 43 * lam * Real.sqrt lam :=
          mul_le_mul_of_nonneg_right (show (6400 : ℝ) ≤ 43 * lam from by linarith)
            (Real.sqrt_nonneg lam)
      _ = lam * (43 * Real.sqrt lam) := by ring
      _ ≤ lam * (27 * lam) := mul_le_mul_of_nonneg_left h43 (by linarith)
      _ = 27 * (lam * lam) := by ring
  calc (E : ℝ) / (m : ℝ) ≤ Real.exp (ell / 4) / (m : ℝ) := by
        rw [div_le_div_iff₀ hm0 hm0]
        exact mul_le_mul_of_nonneg_right hE4 hm0.le
    _ ≤ Real.exp (ell / 4) / Real.exp ell := hdiv1
    _ ≤ Real.exp (-((3 : ℝ) / 4 * lam)) := by rw [hdiv2]; exact hdiv3
    _ ≤ 64 / (9 * (lam * lam)) := hinv
    _ ≤ 3 / (100 * Real.sqrt lam) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (mul_pos hlam0 hlam0))
          (mul_pos (by norm_num) hsqrtlam0)]
        linarith [h6400]

/-! ### E8: the one-level tail step at the Theorem-A schedule -/

set_option maxHeartbeats 1000000 in
/-- E8 (Lemma 3.1 of the effective-rate proof): at the Theorem-A schedule
`K = Ksched N`, `A = Asched N`, for `lam = log log N ≥ 150` and `b ≥ 1`,
one level of the tail recursion satisfies
`M_b(N) ≤ M_{b+1}(A)/2 + 7/(4·√lam) + (b+1)/√(√N)`. -/
theorem tailSup_step_A {N : ℕ} (hN : 2 ≤ N)
    (hlam : (150 : ℝ) ≤ Real.log (Real.log (N : ℝ))) {b : ℕ} (hb : 1 ≤ b) :
    Erdos872.robustTailSup Erdos872R177.V b N
      ≤ Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2
        + 7 / 4 / Real.sqrt (Real.log (Real.log (N : ℝ)))
        + ((b + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt (N : ℝ)) := by
  classical
  obtain ⟨hlam150, hK0, hK2, hellexp, hell1, hell4, hlogKlo, hlogKhi, hlogK75, hlogKsq,
    hs75, hs8, hs2lam, hKe, hK2sqrt, hA2, hAge, hAle, hlogA, hAsqK, hAsqsqrtN⟩ :=
    schedule_facts (lam := Real.log (Real.log (N : ℝ))) (ell := Real.log (N : ℝ))
      (K := Ksched N) (s := Real.sqrt (Real.log (Ksched N))) hN hlam rfl rfl rfl rfl
  set lam := Real.log (Real.log (N : ℝ)) with hlamdef
  set ell := Real.log (N : ℝ) with helldef
  set K := Ksched N with hKdef
  set s := Real.sqrt (Real.log K) with hsdef
  set A := (Asched N : ℝ) with hAdef
  -- basic positivity and casts
  have hNpos : (0 : ℕ) < N := lt_of_lt_of_le (by norm_num) hN
  have hN1pos : (1 : ℕ) < N := lt_of_lt_of_le (by norm_num) hN
  have hN0r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hA0r : (0 : ℝ) < A := by
    have h : (0 : ℕ) < Asched N := lt_of_lt_of_le (by norm_num) hA2
    rw [hAdef]
    exact_mod_cast h
  have hA2r : (2 : ℝ) ≤ A := by
    rw [hAdef]
    exact_mod_cast hA2
  have hellpos : (0 : ℝ) < ell := by
    rw [helldef]
    exact Real.log_pos (by exact_mod_cast hN1pos)
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hlam0 : (0 : ℝ) < lam := lt_of_lt_of_le (by norm_num) hlam150
  -- lam ≤ ell
  have hlamleell : lam ≤ ell := by
    have h1 : Real.log ell = lam := by rw [hellexp]; exact Real.log_exp lam
    have h2 : Real.log ell ≤ ell - 1 := Real.log_le_sub_one_of_pos hellpos
    linarith
  -- √lam ≤ √2·s and 17/2 ≤ s
  have hslam2 : Real.sqrt (lam / 2) ≤ s := by
    have h2 : Real.sqrt (lam / 2) ≤ Real.sqrt (s ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [hlogKlo, hlogKsq])
    rwa [Real.sqrt_sq hs0] at h2
  have hsl : Real.sqrt lam ≤ Real.sqrt 2 * s := by
    have h1 : Real.sqrt lam = Real.sqrt (2 * (lam / 2)) := by
      congr 1
      ring
    rw [h1, Real.sqrt_mul (show (0 : ℝ) ≤ (2 : ℝ) from by norm_num)]
    exact mul_le_mul_of_nonneg_left hslam2 (Real.sqrt_nonneg 2)
  have h175 : (17 : ℝ) / 2 ≤ s := by
    have h : Real.sqrt (((17 : ℝ) / 2) ^ 2) ≤ Real.sqrt 75 :=
      Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_sq (show (0 : ℝ) ≤ (17 : ℝ) / 2 from by norm_num)] at h
    exact le_trans h hs75
  have hlogA' : (1 : ℝ) + Real.log A ≤ 17 / 10 + s := by
    linarith [hlogA, log_two_le_seven_tenths]
  -- the ceil-of-K identity and the A-sharp bounds
  have hKceil : ((⌈K⌉₊ : ℕ) : ℝ) = K := by
    rw [hKdef]
    show ((⌈((⌈Real.sqrt (Real.log (N : ℝ))⌉₊ : ℕ) : ℝ)⌉₊ : ℕ) : ℝ)
        = ((⌈Real.sqrt (Real.log (N : ℝ))⌉₊ : ℕ) : ℝ)
    rw [Nat.ceil_natCast]
  have hAcast : A = ((⌈Real.exp s⌉₊ : ℕ) : ℝ) := rfl
  have hAub : A ≤ Real.exp s + 1 := by
    have h1 : (⌈Real.exp s⌉₊ : ℕ) ≤ (⌊Real.exp s⌋₊ : ℕ) + 1 :=
      Nat.ceil_le_floor_add_one (Real.exp s)
    have h2 : ((⌊Real.exp s⌋₊ : ℕ) : ℝ) ≤ Real.exp s := Nat.floor_le (by linarith)
    have h3 : (((⌊Real.exp s⌋₊ : ℕ) + 1 : ℕ) : ℝ) = ((⌊Real.exp s⌋₊ : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    calc A = ((⌈Real.exp s⌉₊ : ℕ) : ℝ) := hAcast
      _ ≤ (((⌊Real.exp s⌋₊ : ℕ) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((⌊Real.exp s⌋₊ : ℕ) : ℝ) + 1 := h3
      _ ≤ Real.exp s + 1 := by linarith
  have he1000 : (1000 : ℝ) ≤ Real.exp s := by
    have h := exp_ge_eight_eighth_mul_s hs8
    linarith
  have hlogA1000 : Real.log A ≤ s + 1 / 1000 := by
    have h1 : A ≤ Real.exp s * (1 + 1 / 1000) := by
      have h3 : (1 : ℝ) ≤ Real.exp s / 1000 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr (by linarith)
      linarith [hAub, h3]
    have h4 : Real.log A ≤ Real.log (Real.exp s * (1 + 1 / 1000)) :=
      Real.log_le_log hA0r h1
    have h5 : Real.log (Real.exp s * (1 + 1 / 1000)) = s + Real.log (1 + 1 / 1000) := by
      rw [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by norm_num), Real.log_exp s]
    have h6 : Real.log (1 + 1 / 1000) ≤ (1 + 1 / 1000) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 1000)
    linarith [h4, h5, h6]
  -- δ = 1/A²: positivity and bounds
  have hAsq0 : (0 : ℝ) < A ^ 2 := pow_pos hA0r 2
  have hδ0 : (0 : ℝ) < 1 / A ^ 2 := div_pos (by norm_num) hAsq0
  have hδ1 : 1 / A ^ 2 < 1 := (div_lt_one₀ hAsq0).mpr (by nlinarith)
  have hH : (1 : ℝ) < K * (1 / A ^ 2) := by
    have h1 : (1 : ℝ) < K / A ^ 2 := (one_lt_div₀ hAsq0).mpr hAsqK
    have h2 : K * (1 / A ^ 2) = K / A ^ 2 := by ring
    rw [h2]
    exact h1
  -- the tail-supremum step
  rw [Erdos872.robustTailSup, Erdos872.tailSup]
  apply csSup_le (Erdos872.tail_image_nonempty (Erdos872.robustRatio Erdos872R177.V b) N)
  rintro _ ⟨m, hm, rfl⟩
  have hmN : N ≤ m := Set.mem_Ici.mp hm
  show ((Erdos872R177.V b m : ℝ) / (m : ℝ)) ≤ _
  have hm2 : (2 : ℕ) ≤ m := le_trans hN hm
  have hmp : (0 : ℕ) < m := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hm2
  have hm0r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmp
  have hmne : (m : ℝ) ≠ 0 := hm0r.ne'
  have h1m : (1 : ℝ) < (m : ℝ) :=
    by exact_mod_cast (show (1 : ℕ) < m from lt_of_lt_of_le (by norm_num) hm2)
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN1pos
  have hsqm : (0 : ℝ) < Real.sqrt ((m : ℝ)) := Real.sqrt_pos.mpr hm0r
  have hsqmN : Real.sqrt ((N : ℝ)) ≤ Real.sqrt ((m : ℝ)) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hmN)
  have hmsqrt : ((m : ℝ) ^ ((1 : ℝ) / 2)) = Real.sqrt ((m : ℝ)) :=
    (Real.sqrt_eq_rpow ((m : ℝ))).symm
  have hlarge : ((m : ℝ) ^ ((1 : ℝ) / 2)) < (1 / A ^ 2) * (m : ℝ) := by
    rw [hmsqrt]
    have hkey : Real.sqrt ((m : ℝ)) * A ^ 2 < (m : ℝ) := by
      have h1 : Real.sqrt ((m : ℝ)) * A ^ 2
          < Real.sqrt ((m : ℝ)) * Real.sqrt ((N : ℝ)) :=
        mul_lt_mul_of_pos_left hAsqsqrtN hsqm
      have h2 : Real.sqrt ((m : ℝ)) * Real.sqrt ((N : ℝ))
          ≤ Real.sqrt ((m : ℝ)) * Real.sqrt ((m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqmN (Real.sqrt_nonneg _)
      have h3 : Real.sqrt ((m : ℝ)) * Real.sqrt ((m : ℝ)) = (m : ℝ) :=
        Real.mul_self_sqrt hm0r.le
      linarith [h1, h2, h3]
    have h4 : Real.sqrt ((m : ℝ)) < (m : ℝ) / A ^ 2 := (lt_div_iff₀ hAsq0).mpr hkey
    have h5 : (1 / A ^ 2) * (m : ℝ) = (m : ℝ) / A ^ 2 := by ring
    rw [h5]
    exact h4
  -- the master inequality at m, K, A, δ = 1/A², γ = 1/2
  have hmaster := V_le_master_simple (b := b) (A := Asched N) (N := m) (K := K)
    (δ := 1 / A ^ 2) (γ := (1 : ℝ) / 2) hb hA2 hK2 hδ0 hδ1 (by norm_num) (by norm_num)
    hH hlarge
  rw [← hAdef] at hmaster
  -- the exceptional-set bound and the error term
  have hexc := exceptionalSet_card_le (K := K) (δ := 1 / A ^ 2) (A := Asched N) hK2 hA2 hδ0 hm2
  rw [← hAdef] at hexc
  have hE0' : (0 : ℝ) ≤ Erdos872.A3.smallAKError K (Asched N) := by
    have hrfl : Erdos872.A3.smallAKError K (Asched N)
        = ∑ a ∈ Finset.Icc 1 (Asched N),
            (((Nat.floor (K * (a : ℝ))).factorial.totient : ℕ) : ℝ) := rfl
    rw [hrfl]
    exact Finset.sum_nonneg (fun a _ => Nat.cast_nonneg _)
  have hErr := smallAKError_le_pow (K := K) (A := Asched N) hK2 hA2
  rw [← hAdef] at hErr
  -- log ⌈K⌉₊ = log K = s²
  have hTeq : Real.log ((⌈K⌉₊ : ℕ) : ℝ) = Real.log K := by rw [hKceil]
  have hTsq : Real.log ((⌈K⌉₊ : ℕ) : ℝ) = s ^ 2 := by rw [hTeq]; exact hlogKsq
  have hTKhi : Real.log ((⌈K⌉₊ : ℕ) : ℝ) ≤ 51 / 100 * lam := by rw [hTeq]; exact hlogKhi
  have hlogm : Real.log ((N : ℝ)) ≤ Real.log ((m : ℝ)) :=
    Real.log_le_log hN0r (by exact_mod_cast hmN)
  -- the five chains
  have hc1 := c1 (lam := lam) (s := s) (K := K) (A := A) hK0 hlogKsq h175 hsl hlam0 hlogA'
  have hc2 := c2 (lam := lam) (ell := ell) (s := s) (A := A) hmN hm0r hs2lam hlamleell
    helldef hN0r hs8 hAge hsl hlam0
  have hc3 := c3 (lam := lam) (ell := ell) (s := s) (K := K) (A := A)
    (E := Erdos872.A3.smallAKError K (Asched N)) hmN hN hm0r hlam150 hlamleell helldef
    hellexp hK2 hA2r hK0 hA0r hlogKsq hlogKhi hs8 hlogA1000 hE0' hErr
  have hc4 := c4 (lam := lam) (ell := ell) (s := s) (T := Real.log ((⌈K⌉₊ : ℕ) : ℝ))
    hmN hN hlam150 h175 hTsq hTKhi helldef hellexp hlogm
  have hc5 := c5 (lam := lam) (ell := ell) (s := s) (A := A) (B := ((b + 1 : ℕ) : ℝ))
    hmN hN hm0r hs2lam h175 helldef hellexp hAle hA0r.le (Nat.cast_nonneg _)
  -- dividing the exceptional-set bound by m
  have hcarddiv : (((Erdos872.exceptionalSet K (Asched N) (1 / A ^ 2) (1 / 2) m).card : ℝ))
      / (m : ℝ)
      ≤ 1 / (m : ℝ) + 1 / A ^ 2 + (1 + Real.log A) / Real.log K
        + Erdos872.A3.smallAKError K (Asched N) / (m : ℝ)
        + 16 * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
            * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA := by
    have cmulR : ∀ x : ℝ, (x * (m : ℝ)) / (m : ℝ) = x := by
      intro x
      rw [mul_div_cancel_right₀ _ hmne]
    have cmulL : ∀ x : ℝ, ((m : ℝ) * x) / (m : ℝ) = x := by
      intro x
      rw [mul_div_cancel_left₀ _ hmne]
    have cmulL2 : ∀ y z : ℝ, ((m : ℝ) * y / z) / (m : ℝ) = y / z := by
      intro y z
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hmne]
    have hz : (16 * (m : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
          * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA) / (m : ℝ)
        = 16 * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
            * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA := by
      have hshape : (16 * (m : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
            * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA)
          = (m : ℝ) * (16 * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
              * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA) := by
        ring
      rw [hshape, cmulL]
    calc (((Erdos872.exceptionalSet K (Asched N) (1 / A ^ 2) (1 / 2) m).card : ℝ)) / (m : ℝ)
        ≤ (1 + (1 / A ^ 2) * (m : ℝ)
            + (m : ℝ) * (1 + Real.log A) / Real.log K
            + Erdos872.A3.smallAKError K (Asched N)
            + 16 * (m : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
                * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA)
          / (m : ℝ) :=
          (div_le_div_iff₀ hm0r hm0r).mpr (mul_le_mul_of_nonneg_right hexc hm0r.le)
      _ = 1 / (m : ℝ) + ((1 / A ^ 2) * (m : ℝ)) / (m : ℝ)
            + ((m : ℝ) * (1 + Real.log A) / Real.log K) / (m : ℝ)
            + Erdos872.A3.smallAKError K (Asched N) / (m : ℝ)
            + (16 * (m : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
                  * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA)
              / (m : ℝ) := by
          rw [add_div, add_div, add_div, add_div]
      _ = 1 / (m : ℝ) + 1 / A ^ 2 + (1 + Real.log A) / Real.log K
            + Erdos872.A3.smallAKError K (Asched N) / (m : ℝ)
            + 16 * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
                * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log ((m : ℝ))) ^ kappaThmA := by
          rw [cmulR, cmulL2, hz]
  -- dividing the master inequality by m
  have hdiv : ((Erdos872R177.V b m : ℝ) / (m : ℝ))
      ≤ ((Erdos872.exceptionalSet K (Asched N) (1 / A ^ 2) (1 / 2) m).card : ℝ) / (m : ℝ)
        + 3 / (2 * A)
        + (1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ) * (A ^ 2 / Real.sqrt ((m : ℝ))))
        + Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2 := by
    have e2 : (3 / 2 * ((m : ℝ) / A)) / (m : ℝ) = 3 / (2 * A) := by
      field_simp
    have e3 : ((1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ)
            * ((m : ℝ) ^ ((1 : ℝ) / 2) / (1 / A ^ 2)))) / (m : ℝ)
        = (1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ) * (A ^ 2 / Real.sqrt ((m : ℝ)))) := by
      have hsq2 : Real.sqrt ((m : ℝ)) ^ 2 = (m : ℝ) := by
        rw [pow_two]
        exact Real.mul_self_sqrt hm0r.le
      have h1 : Real.sqrt ((m : ℝ)) / (1 / A ^ 2) = Real.sqrt ((m : ℝ)) * A ^ 2 := by
        rw [div_eq_iff (one_div_ne_zero (pow_ne_zero 2 hA0r.ne')), mul_assoc,
          mul_one_div_cancel (pow_ne_zero 2 hA0r.ne'), mul_one]
      have h2 : Real.sqrt ((m : ℝ)) * A ^ 2 / (m : ℝ)
          = A ^ 2 / Real.sqrt ((m : ℝ)) := by
        rw [div_eq_iff hmne, div_mul_eq_mul_div, eq_div_iff_mul_eq hsqm.ne',
          mul_comm (Real.sqrt ((m : ℝ)) * A ^ 2) (Real.sqrt ((m : ℝ))), ← mul_assoc,
          ← pow_two, hsq2, mul_comm (m : ℝ) (A ^ 2)]
      rw [hmsqrt, h1, ← h2, mul_div_assoc ((1 : ℝ) / 2),
        mul_div_assoc ((b + 1 : ℕ) : ℝ)]
    have e4 : (Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2 * (m : ℝ))
          / (m : ℝ)
        = Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2 := by
      field_simp
    calc (Erdos872R177.V b m : ℝ) / (m : ℝ)
        ≤ (((Erdos872.exceptionalSet K (Asched N) (1 / A ^ 2) (1 / 2) m).card : ℝ)
              + 3 / 2 * ((m : ℝ) / A)
              + (1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ)
                  * ((m : ℝ) ^ ((1 : ℝ) / 2) / (1 / A ^ 2)))
              + Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2 * (m : ℝ))
          / (m : ℝ) :=
          (div_le_div_iff₀ hm0r hm0r).mpr (mul_le_mul_of_nonneg_right hmaster hm0r.le)
      _ = ((Erdos872.exceptionalSet K (Asched N) (1 / A ^ 2) (1 / 2) m).card : ℝ) / (m : ℝ)
            + 3 / (2 * A)
            + (1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ) * (A ^ 2 / Real.sqrt ((m : ℝ))))
            + Erdos872.robustTailSup Erdos872R177.V (b + 1) (Asched N) / 2 := by
          rw [add_div, add_div, add_div, e2, e3, e4]
  -- the numeric sum of the four √lam coefficients
  have hsumlam : 1 / (100 * Real.sqrt lam) + 17 / 10 / Real.sqrt lam
      + 3 / (100 * Real.sqrt lam) + 1 / (100 * Real.sqrt lam) ≤ 7 / 4 / Real.sqrt lam := by
    have hq : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have e2 : (17 : ℝ) / 10 / Real.sqrt lam = 170 / (100 * Real.sqrt lam) := by
      field_simp [hq.ne']
      norm_num
    have e4 : (7 : ℝ) / 4 / Real.sqrt lam = 175 / (100 * Real.sqrt lam) := by
      field_simp [hq.ne']
      norm_num
    rw [e2, e4]
    simp only [div_eq_mul_inv]
    linarith
  linarith [hdiv, hcarddiv, hsumlam, hc1, hc2, hc3, hc4, hc5]

end

end Erdos872R177.ThmA
