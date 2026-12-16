module

public import Mathlib
public import ThmA.Tower
public import ThmA.Numeric
public import ThmA.Master
public import ThmA.OneLevel
public import ThmA.Iterate

/-!
# F8/E10: depth bookkeeping and the final Theorem A

Theorem A (`L_le_tower`): for `n` with `logStar n ≥ 16`,

    L n ≤ 2 * n / 2 ^ (logStar n / 4).

Structure (depth bookkeeping):

* the Theorem-A schedule `schedN n j` (`N₀ = n`, `N_{j+1} = Asched Nⱼ`), with
  opening budget `b = j + 1` at level `j`;
* depth bookkeeping (`depth_chain`): for `k = logStar n ≥ 16` and every
  level `j ≤ k/4`, `E_{k-3-2j} ≤ log log Nⱼ`, so in particular the boards
  stay `≥ 2` and `log log Nⱼ ≥ 150`; hence the one-level inequality
  `tailSup_step_A` applies at every level below the depth `r = k/4`;
* the abstract unrolling `tailSup_unroll` (E9) with the weights `2^{-j}`
  gives `M₁(n) ≤ (7/2)/√E_m + 6·exp(−e^{E_m}/4) + 2^{-r}`, where
  `m = ⌈k/2⌉ − 3 ≥ 5`;
* since `E_m ≥ 128·2^m` (`towerE_ge_128_two_pow`) and `2^{2r} ≤ 2^{m+3}`,
  the two error sums are at most `(7/8)·2^{-r}` and `(1/8)·2^{-r}`, hence
  `M₁(n) ≤ 2·2^{-r}`, i.e. `L n ≤ 2n / 2^{k/4}`.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-! ### Tower and exponential helpers -/

/-- `log E_i = E_{i-1}` for `i ≥ 1`. -/
theorem tower_log {i : ℕ} (hi : 1 ≤ i) : Real.log (towerE i) = towerE (i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [towerE_succ, Real.log_exp, Nat.add_sub_cancel]

/-- `2^m ≥ m + 1` in `ℝ`. -/
theorem two_pow_ge_add_one (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
    rw [h]
    push_cast
    linarith

/-- `E₅ ≥ 4096`. -/
theorem towerE_five_ge : (4096 : ℝ) ≤ towerE 5 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := one_add_le_exp (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at h
    exact h
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hE : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 from by ring, Real.exp_add]
    have hp : (2 * 2:ℝ) ≤ Real.exp 1 * Real.exp 1 :=
      mul_le_mul h1 h1 (by norm_num) (le_of_lt (Real.exp_pos 1))
    norm_num at hp
    linarith
  have he4 : (16 : ℝ) ≤ Real.exp 4 := by
    have hE : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
      rw [show (4 : ℝ) = 2 + 2 from by ring, Real.exp_add]
    have hp : (4 * 4:ℝ) ≤ Real.exp 2 * Real.exp 2 :=
      mul_le_mul he2 he2 (by norm_num) (le_of_lt (Real.exp_pos 2))
    norm_num at hp
    linarith
  have he16 : (65536 : ℝ) ≤ Real.exp 16 := by
    have hE8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by
      rw [show (8 : ℝ) = 4 + 4 from by ring, Real.exp_add]
    have hE16 : Real.exp 16 = Real.exp 8 * Real.exp 8 := by
      rw [show (16 : ℝ) = 8 + 8 from by ring, Real.exp_add]
    have h256 : (16 * 16:ℝ) ≤ Real.exp 4 * Real.exp 4 :=
      mul_le_mul he4 he4 (by norm_num) (le_of_lt (Real.exp_pos 4))
    norm_num at h256
    have h8 : (256:ℝ) ≤ Real.exp 8 := by linarith
    have hp : (256 * 256:ℝ) ≤ Real.exp 8 * Real.exp 8 :=
      mul_le_mul h8 h8 (by norm_num) (le_of_lt (Real.exp_pos 8))
    norm_num at hp
    linarith
  have t2 : (4 : ℝ) ≤ towerE 2 := by
    show (4 : ℝ) ≤ Real.exp (towerE 1)
    have hm : Real.exp 2 ≤ Real.exp (towerE 1) := Real.exp_le_exp.mpr h1
    linarith
  have t3 : (16 : ℝ) ≤ towerE 3 := by
    show (16 : ℝ) ≤ Real.exp (towerE 2)
    have hm : Real.exp 4 ≤ Real.exp (towerE 2) := Real.exp_le_exp.mpr t2
    linarith
  have t4 : (65536 : ℝ) ≤ towerE 4 := by
    show (65536 : ℝ) ≤ Real.exp (towerE 3)
    have hm : Real.exp 16 ≤ Real.exp (towerE 3) := Real.exp_le_exp.mpr t3
    linarith
  show (4096 : ℝ) ≤ Real.exp (towerE 4)
  have hm : Real.exp 65536 ≤ Real.exp (towerE 4) := Real.exp_le_exp.mpr t4
  have h1x := one_add_le_exp (show (0 : ℝ) ≤ 65536 by norm_num)
  linarith

/-- `1 ≤ 2^k` in `ℝ`. -/
theorem two_pow_ge_one (k : ℕ) : (1:ℝ) ≤ (2:ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; linarith

/-- `32 ≤ 2^m` for `m ≥ 5`. -/
theorem two_pow_ge_32 (m : ℕ) (hm : 5 ≤ m) : (32:ℝ) ≤ (2:ℝ) ^ m := by
  have key : ∀ c : ℕ, (32:ℝ) ≤ (2:ℝ) ^ (5 + c) := by
    intro c
    induction c with
    | zero => norm_num
    | succ c ih =>
      rw [show 5 + (c + 1) = (5 + c) + 1 from by omega, pow_succ]
      have h1 := two_pow_ge_one (5 + c)
      nlinarith
  have h5 : m = 5 + (m - 5) := by omega
  rw [h5]
  exact key (m - 5)

/-- `E_m ≥ 128·2^m` for `m ≥ 5`. -/
theorem towerE_ge_128_two_pow {m : ℕ} (hm : 5 ≤ m) : (128 : ℝ) * 2 ^ m ≤ towerE m := by
  have key : ∀ t : ℕ, (128 : ℝ) * 2 ^ (5 + t) ≤ towerE (5 + t) := by
    intro t
    induction t with
    | zero =>
      rw [show ((2 : ℝ) ^ (5 + 0)) = 32 from by norm_num]
      linarith [towerE_five_ge]
    | succ t ih =>
      rw [show 5 + (t + 1) = (5 + t) + 1 from by omega]
      have hA32 : (32 : ℝ) ≤ 2 ^ (5 + t) := two_pow_ge_32 (5 + t) (by omega)
      have hA0 : (0 : ℝ) ≤ 2 ^ (5 + t) := pow_nonneg (by norm_num) _
      have hA2 : (32 : ℝ) * 2 ^ (5 + t) ≤ 2 ^ (5 + t) * 2 ^ (5 + t) :=
        mul_le_mul_of_nonneg_right hA32 hA0
      have hhalf : (64 : ℝ) * 2 ^ (5 + t) ≤ towerE (5 + t) / 2 := by linarith
      have hmul : (64 : ℝ) * 2 ^ (5 + t) * (64 * 2 ^ (5 + t))
          ≤ towerE (5 + t) / 2 * (towerE (5 + t) / 2) :=
        mul_le_mul hhalf hhalf (by linarith) (by linarith)
      rw [pow_succ, towerE_succ]
      calc (128 : ℝ) * (2 ^ (5 + t) * 2) = (256 : ℝ) * 2 ^ (5 + t) := by ring
        _ ≤ (64 : ℝ) * 2 ^ (5 + t) * (64 * 2 ^ (5 + t)) := by linarith
        _ ≤ towerE (5 + t) / 2 * (towerE (5 + t) / 2) := hmul
        _ = (towerE (5 + t) / 2) ^ 2 := (pow_two _).symm
        _ ≤ Real.exp (towerE (5 + t)) := exp_ge_sq_half (by linarith)
  have h5 : m = 5 + (m - 5) := by omega
  rw [h5]
  exact key (m - 5)

/-- `E_m ≥ 4096` for `m ≥ 5`. -/
theorem towerE_m_ge_4096 {m : ℕ} (hm : 5 ≤ m) : (4096 : ℝ) ≤ towerE m := by
  have h := towerE_ge_128_two_pow hm
  have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ m := two_pow_ge_32 m hm
  linarith

/-- `2^a ≤ 2^b` for `a ≤ b` (monotonicity of the base-2 power). -/
theorem two_pow_le_pow {a b : ℕ} (h : a ≤ b) : (2:ℝ) ^ a ≤ (2:ℝ) ^ b := by
  have key : ∀ c a : ℕ, (2:ℝ) ^ a ≤ (2:ℝ) ^ (a + c) := by
    intro c
    induction c with
    | zero => intro a; rw [Nat.add_zero]
    | succ c ih =>
      intro a
      rw [show a + (c + 1) = (a + c) + 1 from by omega, pow_succ]
      linarith [ih a, two_pow_ge_one (a + c)]
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  exact key c a

/-- Fixed numerator, larger denominator gives a smaller quotient. -/
theorem div_le_div_of_le_denom {a X Y : ℝ} (ha : 0 ≤ a) (hY0 : 0 < Y) (h : Y ≤ X) :
    a / X ≤ a / Y := by
  have h1 : (1:ℝ) / X ≤ 1 / Y := one_div_le_one_div_of_le hY0 h
  calc a / X = a * (1 / X) := by ring
    _ ≤ a * (1 / Y) := mul_le_mul_of_nonneg_left h1 ha
    _ = a / Y := by ring

/-- `√E_m ≥ 4·2^r` when `5 ≤ m` and `2r ≤ m+3`. -/
theorem sqrt_towerE_ge_four {r m : ℕ} (hm : 5 ≤ m) (hr : 2 * r ≤ m + 3) :
    (4:ℝ) * (2:ℝ)^r ≤ Real.sqrt (towerE m) := by
  have h1 : (2:ℝ)^(2*r) ≤ (2:ℝ)^(m+3) := two_pow_le_pow hr
  have h2 := towerE_ge_128_two_pow hm
  have h3 : (16:ℝ) * (2:ℝ)^(m+3) = (128:ℝ) * 2^m := by
    rw [pow_add]; ring
  have h4 : (16:ℝ) * (2:ℝ)^(2*r) ≤ towerE m := by
    calc (16:ℝ) * (2:ℝ)^(2*r) ≤ (16:ℝ) * (2:ℝ)^(m+3) := by linarith
      _ = (128:ℝ) * 2^m := h3
      _ ≤ towerE m := h2
  have hpow : (2:ℝ)^(2*r) = (2:ℝ)^r * (2:ℝ)^r := by
    rw [show (2:ℝ)^(2*r) = (2:ℝ)^(r+r) from by rw [show 2*r = r+r from by omega], pow_add]
  have hx2 : (4 * (2:ℝ)^r)^2 ≤ towerE m := by
    have hexp : (4 * (2:ℝ)^r)^2 = 16 * ((2:ℝ)^r * (2:ℝ)^r) := by ring
    rw [hexp, ← hpow]
    exact h4
  have hsq : Real.sqrt ((4 * (2:ℝ)^r)^2) ≤ Real.sqrt (towerE m) := Real.sqrt_le_sqrt hx2
  rwa [Real.sqrt_sq (by positivity : (0:ℝ) ≤ 4 * (2:ℝ)^r)] at hsq

/-- T1: `(7/2)/√E_m ≤ (7/8)/2^r` when `5 ≤ m` and `2r ≤ m+3`. -/
theorem t1_bound {r m : ℕ} (hm : 5 ≤ m) (hr : 2 * r ≤ m + 3) :
    (7:ℝ)/2/Real.sqrt (towerE m) ≤ (7:ℝ)/8/(2:ℝ)^r := by
  have h4 := sqrt_towerE_ge_four hm hr
  have hE0 : (0:ℝ) < Real.sqrt (towerE m) := Real.sqrt_pos.mpr (towerE_pos m)
  have hr0 : (0:ℝ) < (2:ℝ)^r := by positivity
  rw [div_le_div_iff₀ hE0 hr0]
  linarith

/-- T2: `6/e^{e^{E_m}/4} ≤ (1/8)/2^r` when `5 ≤ m` and `2r ≤ m+3`. -/
theorem t2_bound {r m : ℕ} (hm : 5 ≤ m) (hr : 2 * r ≤ m + 3) :
    (6:ℝ) / Real.exp (Real.exp (towerE m) / 4) ≤ (1:ℝ)/8/(2:ℝ)^r := by
  have hlog48 : Real.log 48 ≤ (21:ℝ)/5 := by
    have h1 : (48:ℝ) ≤ (64:ℝ) := by norm_num
    have h2 : Real.log 48 ≤ Real.log 64 :=
      (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr h1
    have h3 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64:ℝ) = (2:ℝ)^6 from by norm_num, Real.log_pow]
      norm_num
    rw [h3] at h2
    have h4 := log_two_le_seven_tenths
    linarith
  have hexpbig : (21:ℝ)/5 + ((m:ℝ)+3)/2 * ((7:ℝ)/10) ≤ Real.exp (towerE m) / 4 := by
    have h1 := one_add_le_exp (show (0:ℝ) ≤ towerE m by linarith [towerE_pos m])
    have h2 := towerE_ge_128_two_pow hm
    have h3 := two_pow_ge_add_one m
    linarith
  have hlogsum : Real.log 48 + (r:ℝ) * Real.log 2 ≤ Real.exp (towerE m) / 4 := by
    have hrc : (r:ℝ) ≤ ((m:ℝ)+3)/2 := by
      have h2r : (2:ℝ) * (r:ℝ) ≤ (m:ℝ) + 3 := by exact_mod_cast hr
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    have hlog2pos : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hterm : (r:ℝ) * Real.log 2 ≤ ((m:ℝ)+3)/2 * ((7:ℝ)/10) := by
      have hp1 : (r:ℝ) * Real.log 2 ≤ ((m:ℝ)+3)/2 * Real.log 2 :=
        mul_le_mul_of_nonneg_right hrc hlog2pos
      have hp2 : ((m:ℝ)+3)/2 * Real.log 2 ≤ ((m:ℝ)+3)/2 * ((7:ℝ)/10) :=
        mul_le_mul_of_nonneg_left log_two_le_seven_tenths (by positivity)
      linarith
    linarith [hlog48, hterm, hexpbig]
  have hlogsum' : Real.log ((48:ℝ) * (2:ℝ)^r) ≤ Real.exp (towerE m) / 4 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    exact hlogsum
  have h48r : (48:ℝ) * (2:ℝ)^r ≤ Real.exp (Real.exp (towerE m) / 4) := by
    have h0 : (0:ℝ) < (48:ℝ) * (2:ℝ)^r := by positivity
    exact (Real.log_le_iff_le_exp h0).mp hlogsum'
  have hθ0 : (0:ℝ) < Real.exp (Real.exp (towerE m) / 4) := Real.exp_pos _
  have hr0 : (0:ℝ) < (2:ℝ)^r := by positivity
  rw [div_le_div_iff₀ hθ0 hr0]
  linarith

/-- For `u ≥ 9`, `e^u ≥ 2u + log 2`. -/
theorem exp_ge_two_u_add_log2 {u : ℝ} (hu : 9 ≤ u) :
    2 * u + Real.log 2 ≤ Real.exp u := by
  have hsq : (u / 2) ^ 2 ≤ Real.exp u := exp_ge_sq_half (by linarith)
  have h9u : (9 : ℝ) * u ≤ u * u := by
    have h3 : (0:ℝ) ≤ u * (u - 9) := mul_nonneg (by linarith) (by linarith)
    have h4 : u * u - 9 * u = u * (u - 9) := by ring
    linarith
  have hlog2 : Real.log 2 ≤ 7 / 10 := log_two_le_seven_tenths
  linarith

/-- `∑_{j<r} 2^{-j} ≤ 2`. -/
theorem geom_half_sum_le_two (r : ℕ) :
    (∑ j ∈ Finset.range r, (1:ℝ) / (2:ℝ) ^ j) ≤ 2 := by
  have key : ∀ t : ℕ, (∑ j ∈ Finset.range t, (1:ℝ) / (2:ℝ) ^ j)
      + ((1:ℝ) / (2:ℝ) ^ t + (1:ℝ) / (2:ℝ) ^ t) = 2 := by
    intro t
    induction t with
    | zero => norm_num [Finset.sum_range_zero, pow_zero]
    | succ t ih =>
      have hr0 : ((2:ℝ) ^ t : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsum : (∑ j ∈ Finset.range (t+1), (1:ℝ) / (2:ℝ) ^ j)
          = (∑ j ∈ Finset.range t, (1:ℝ) / (2:ℝ) ^ j) + (1:ℝ) / (2:ℝ) ^ t :=
        Finset.sum_range_succ (fun j => (1:ℝ) / (2:ℝ) ^ j) t
      have hshift : (1:ℝ) / (2:ℝ)^(t+1) + (1:ℝ) / (2:ℝ)^(t+1) = (1:ℝ) / (2:ℝ)^t := by
        rw [pow_succ]
        field_simp [hr0]
        norm_num
      rw [hsum, hshift]
      linarith
  have hApos : (0:ℝ) ≤ (1:ℝ) / (2:ℝ) ^ r := by positivity
  linarith [key r, hApos]

/-! ### The Theorem-A schedule -/

/-- The Theorem-A board schedule: `N₀ = n`, `N_{j+1} = A(Nⱼ)` with `A = Asched`. -/
noncomputable def schedN (n : ℕ) : ℕ → ℕ
  | 0 => n
  | (j + 1) => Asched (schedN n j)

@[simp] theorem schedN_zero (n : ℕ) : schedN n 0 = n := rfl

@[simp] theorem schedN_succ (n j : ℕ) : schedN n (j + 1) = Asched (schedN n j) := rfl

/-- The tail suprema along the schedule at opening budget `j + 1`. -/
noncomputable def Sched (n j : ℕ) : ℝ :=
  Erdos872.robustTailSup Erdos872R177.V (j + 1) (schedN n j)

/-- The per-level error: `7/(4·√λⱼ) + (j+2)/√√Nⱼ` with `λⱼ = log log Nⱼ`,
exactly the two error terms of `tailSup_step_A` at budget `b = j + 1`. -/
noncomputable def ErrA (n j : ℕ) : ℝ :=
  (7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))
    + ((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))

/-! ### E10: the depth bookkeeping -/

/-- Depth bookkeeping: for `k = logStar n ≥ 16` and every level `j ≤ k/4`,
the board `Nⱼ = schedN n j` satisfies `2 ≤ Nⱼ` and `E_{k-3-2j} ≤ log log Nⱼ`.
In particular `log log Nⱼ ≥ E₅ > 150` on the whole range of the unrolling. -/
theorem depth_chain (n : ℕ) (hk : 16 ≤ logStar n) :
    ∀ j ≤ logStar n / 4,
      (2:ℕ) ≤ schedN n j ∧
      towerE (logStar n - 3 - 2 * j) ≤ Real.log (Real.log ((schedN n j : ℝ))) := by
  intro j
  induction j with
  | zero =>
    intro _
    obtain ⟨hlo, _⟩ := tower_bounds n (by omega)
    have hk1 : 1 ≤ logStar n - 1 := by omega
    have hk2 : 1 ≤ logStar n - 2 := by omega
    -- n ≥ E_{k-1} ≥ E_1 = e ≥ 2
    have hbase2 : (2:ℝ) ≤ (n:ℝ) := by
      have hmono : towerE 1 ≤ towerE (logStar n - 1) := towerE_mono_le (by omega)
      have h1 := towerE_ge_succ 1
      norm_num at h1
      linarith
    have h2N : (2:ℕ) ≤ schedN n 0 := by
      show (2:ℕ) ≤ n
      exact_mod_cast hbase2
    -- log n > E_{k-2}
    have h1 : towerE (logStar n - 2) < Real.log ((n:ℝ)) := by
      have hmono := Real.log_lt_log (towerE_pos _) hlo
      rwa [tower_log hk1] at hmono
    -- log log n ≥ E_{k-3}
    have h2 : towerE (logStar n - 3) ≤ Real.log (Real.log ((n:ℝ))) := by
      have hpos : (0:ℝ) < Real.log ((n:ℝ)) := lt_trans (towerE_pos _) h1
      have hmono := (Real.log_le_log_iff (towerE_pos _) hpos).mpr (le_of_lt h1)
      rwa [tower_log hk2] at hmono
    exact ⟨h2N, h2⟩
  | succ j ih =>
    intro hj
    obtain ⟨h2N, hih⟩ := ih (by omega)
    -- λⱼ = log log Nⱼ ≥ E_{k-3-2j} ≥ E₅ ≥ 4096 ≥ 150
    have h150 : (150 : ℝ) ≤ Real.log (Real.log ((schedN n j : ℝ))) := by
      have h4096 := towerE_m_ge_4096 (m := logStar n - 3 - 2 * j) (by omega)
      linarith
    -- schedule facts at Nⱼ
    obtain ⟨_, _, _, _, _, _, hlogKlo, _, _, _, _, _, _, _, _, hA2, hAge, _, _, _, _⟩ :=
      schedule_facts h2N h150 (lam := Real.log (Real.log ((schedN n j : ℝ))))
        (ell := Real.log ((schedN n j : ℝ))) (K := Ksched (schedN n j))
        (s := Real.sqrt (Real.log (Ksched (schedN n j)))) rfl rfl rfl rfl
    have hA0 : (0:ℝ) < (Asched (schedN n j) : ℝ) := by
      have h : (2:ℝ) ≤ (Asched (schedN n j) : ℝ) := by exact_mod_cast hA2
      linarith
    -- log Asched N ≥ √(log K) ≥ √(λⱼ/2)
    have hlogAge : Real.sqrt (Real.log (Ksched (schedN n j)))
        ≤ Real.log ((Asched (schedN n j) : ℝ)) := by
      have hmono := (Real.log_le_log_iff (Real.exp_pos _) hA0).mpr hAge
      rwa [Real.log_exp] at hmono
    have hlam2pos : (0:ℝ) < Real.log (Real.log ((schedN n j : ℝ))) / 2 := by linarith
    have hsqpos : (0:ℝ) < Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))) / 2) :=
      Real.sqrt_pos.mpr hlam2pos
    have hAge2 : Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))) / 2)
        ≤ Real.log ((Asched (schedN n j) : ℝ)) := by
      have h : Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))) / 2)
          ≤ Real.sqrt (Real.log (Ksched (schedN n j))) := Real.sqrt_le_sqrt hlogKlo
      linarith
    have hlogApos : (0:ℝ) < Real.log ((Asched (schedN n j) : ℝ)) :=
      lt_of_lt_of_le hsqpos hAge2
    -- one level costs two logarithms: log log Asched N ≥ log(λⱼ/2)/2
    have hstep : Real.log (Real.log ((Asched (schedN n j) : ℝ)))
        ≥ Real.log (Real.log (Real.log ((schedN n j : ℝ))) / 2) / 2 := by
      have h1 := (Real.log_le_log_iff hsqpos hlogApos).mpr hAge2
      rw [Real.log_sqrt (le_of_lt hlam2pos)] at h1
      exact h1
    refine ⟨?_, ?_⟩
    · show (2:ℕ) ≤ Asched (schedN n j)
      exact hA2
    · rw [schedN_succ]
      have hidx : logStar n - 3 - 2 * (j + 1) = logStar n - 5 - 2 * j := by omega
      rw [hidx]
      -- (a) E_{k-4-2j} - log 2 ≤ log(λⱼ/2)
      have ha : towerE (logStar n - 4 - 2 * j) - Real.log 2
          ≤ Real.log (Real.log (Real.log ((schedN n j : ℝ))) / 2) := by
        have hEd2 : (0:ℝ) < towerE (logStar n - 3 - 2 * j) / 2 := by
          have hp := towerE_pos (logStar n - 3 - 2 * j)
          linarith
        have hge : towerE (logStar n - 3 - 2 * j) / 2
            ≤ Real.log (Real.log ((schedN n j : ℝ))) / 2 := by linarith
        have hmono := (Real.log_le_log_iff hEd2 hlam2pos).mpr hge
        rw [Real.log_div (towerE_pos _).ne.symm (by norm_num)] at hmono
        have htl : Real.log (towerE (logStar n - 3 - 2 * j))
            = towerE (logStar n - 3 - 2 * j - 1) := tower_log (by omega)
        rw [htl] at hmono
        have hidx2 : logStar n - 3 - 2 * j - 1 = logStar n - 4 - 2 * j := by omega
        rw [hidx2] at hmono
        exact hmono
      -- (b) 2·E_{k-5-2j} + log 2 ≤ E_{k-4-2j}
      have hb : (2:ℝ) * towerE (logStar n - 5 - 2 * j) + Real.log 2
          ≤ towerE (logStar n - 4 - 2 * j) := by
        have hu : (9:ℝ) ≤ towerE (logStar n - 5 - 2 * j) := by
          have h4096 := towerE_m_ge_4096 (m := logStar n - 5 - 2 * j) (by omega)
          linarith
        have hexp := exp_ge_two_u_add_log2 hu
        have hidx2 : logStar n - 5 - 2 * j + 1 = logStar n - 4 - 2 * j := by omega
        rw [← hidx2, towerE_succ]
        exact hexp
      calc towerE (logStar n - 5 - 2 * j)
          ≤ (towerE (logStar n - 4 - 2 * j) - Real.log 2) / 2 := by linarith
        _ ≤ Real.log (Real.log (Real.log ((schedN n j : ℝ))) / 2) / 2 := by linarith
        _ ≤ Real.log (Real.log ((Asched (schedN n j) : ℝ))) := hstep

/-! ### E10: Theorem A -/

/-- The one-level step of the Theorem-A schedule: for `j < logStar n / 4`,
`S_j ≤ S_{j+1}/2 + err j`, i.e. `tailSup_step_A` instantiated at `N = schedN n j`,
budget `b = j + 1`. -/
theorem sched_step (n : ℕ) (hk : 16 ≤ logStar n) (j : ℕ) (hj : j < logStar n / 4) :
    Sched n j ≤ Sched n (j + 1) / 2 + ErrA n j := by
  obtain ⟨h2N, _hih⟩ := depth_chain n hk j (by omega)
  have h150 : (150:ℝ) ≤ Real.log (Real.log ((schedN n j : ℝ))) := by
    have h4096 := towerE_m_ge_4096 (m := logStar n - 3 - 2 * j) (by omega)
    linarith
  have h : Erdos872.robustTailSup Erdos872R177.V (j + 1) (schedN n j)
      ≤ Erdos872.robustTailSup Erdos872R177.V (j + 1 + 1) (Asched (schedN n j)) / 2
        + 7 / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))
        + ((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ))) :=
    tailSup_step_A h2N h150 (b := j + 1) (by omega)
  simp only [Sched, ErrA, schedN_succ]
  linarith

/-! ### E10a: the opening-budget series -/

/-- The log-log part of the opening series: `∑_{j<r} (7/4)/√λ_j / 2^j ≤ (7/8)/2^r`,
where `r = logStar n / 4`, using the per-level floor `λ_j ≥ E_{k-3-2j} ≥ E_{k-1-2r}`. -/
theorem e1_sum_le (n : ℕ) (hk : 16 ≤ logStar n) :
    ∑ j ∈ Finset.range (logStar n / 4),
      ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
      ≤ (7:ℝ) / 8 / (2:ℝ) ^ (logStar n / 4) := by
  set r := logStar n / 4 with hr
  set m := logStar n - 1 - 2 * r with hm
  have hper : ∀ j ∈ Finset.range r,
      ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
      ≤ ((7:ℝ) / 4 / Real.sqrt (towerE m)) / (2:ℝ) ^ j := by
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    obtain ⟨_, hlam⟩ := depth_chain n hk j (by omega)
    have hidx : towerE m ≤ towerE (logStar n - 3 - 2 * j) := towerE_mono_le (by omega)
    have hfl : towerE m ≤ Real.log (Real.log ((schedN n j : ℝ))) := le_trans hidx hlam
    have h1 : (1:ℝ) / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))
        ≤ 1 / Real.sqrt (towerE m) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (towerE_pos m)) (Real.sqrt_le_sqrt hfl)
    have h2a : (7:ℝ) / 4 * (1 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ)))))
        ≤ (7:ℝ) / 4 * (1 / Real.sqrt (towerE m)) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    rw [show ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
        = (7:ℝ) / 4 * (1 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ)))))
          * (1 / (2:ℝ) ^ j) from by ring,
      show ((7:ℝ) / 4 / Real.sqrt (towerE m)) / (2:ℝ) ^ j
        = (7:ℝ) / 4 * (1 / Real.sqrt (towerE m)) * (1 / (2:ℝ) ^ j) from by ring]
    exact mul_le_mul_of_nonneg_right h2a (by positivity)
  calc ∑ j ∈ Finset.range r,
        ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
      ≤ ∑ j ∈ Finset.range r, ((7:ℝ) / 4 / Real.sqrt (towerE m)) / (2:ℝ) ^ j :=
        Finset.sum_le_sum hper
    _ = (7:ℝ) / 4 / Real.sqrt (towerE m) * ∑ j ∈ Finset.range r, (1:ℝ) / (2:ℝ) ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ (7:ℝ) / 4 / Real.sqrt (towerE m) * 2 :=
        mul_le_mul_of_nonneg_left (geom_half_sum_le_two r)
          (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = (7:ℝ) / 2 / Real.sqrt (towerE m) := by ring
    _ ≤ (7:ℝ) / 8 / (2:ℝ) ^ r := t1_bound (r := r) (m := m) (by omega) (by omega)

/-- The board-size part of the opening series:
`∑_{j<r} (j+2)/√√N_j / 2^j ≤ (1/8)/2^r`, using the per-level floor
`√√N_j ≥ e^{e^{E_{k-3-2j}}/4} ≥ e^{e^{E_m}/4}` with `m = k-1-2r`. -/
theorem e2_sum_le (n : ℕ) (hk : 16 ≤ logStar n) :
    ∑ j ∈ Finset.range (logStar n / 4),
      (((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j
      ≤ (1:ℝ) / 8 / (2:ℝ) ^ (logStar n / 4) := by
  set r := logStar n / 4 with hr
  set m := logStar n - 1 - 2 * r with hm
  have hper : ∀ j ∈ Finset.range r,
      (((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j
      ≤ (((j + 1 + 1 : ℕ) : ℝ) / (2:ℝ) ^ j) * (1 / Real.exp (Real.exp (towerE m) / 4)) := by
    intro j hj
    have hjlt : j < r := Finset.mem_range.mp hj
    obtain ⟨h2N, hlam⟩ := depth_chain n hk j (by omega)
    have hidx : towerE m ≤ towerE (logStar n - 3 - 2 * j) := towerE_mono_le (by omega)
    have h2cast : (1:ℕ) < schedN n j := lt_of_lt_of_le (by norm_num) h2N
    have hlnpos : (0:ℝ) < Real.log ((schedN n j : ℝ)) := Real.log_pos (by exact_mod_cast h2cast)
    have h1 : Real.exp (towerE m) ≤ Real.log ((schedN n j : ℝ)) := by
      have h2 := Real.exp_le_exp.mpr (le_trans hidx hlam)
      rw [Real.exp_log hlnpos] at h2
      exact h2
    have hsqrtpos : (0:ℝ) < Real.sqrt (Real.sqrt ((schedN n j : ℝ))) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hlog4 : Real.log (Real.sqrt (Real.sqrt ((schedN n j : ℝ))))
        = Real.log ((schedN n j : ℝ)) / 4 := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by positivity)]
      ring
    have hkey : Real.exp (Real.exp (towerE m) / 4)
        ≤ Real.sqrt (Real.sqrt ((schedN n j : ℝ))) := by
      have h2 : Real.log (Real.exp (Real.exp (towerE m) / 4))
          ≤ Real.log (Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) := by
        rw [Real.log_exp, hlog4]
        linarith
      exact (Real.log_le_log_iff (Real.exp_pos _) hsqrtpos).mp h2
    have hinv : (1:ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))
        ≤ 1 / Real.exp (Real.exp (towerE m) / 4) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hkey
    rw [show (((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j
        = ((j + 1 + 1 : ℕ) : ℝ) * (1 / Real.sqrt (Real.sqrt ((schedN n j : ℝ))))
          * (1 / (2:ℝ) ^ j) from by ring,
      show (((j + 1 + 1 : ℕ) : ℝ) / (2:ℝ) ^ j) * (1 / Real.exp (Real.exp (towerE m) / 4))
        = ((j + 1 + 1 : ℕ) : ℝ) * (1 / Real.exp (Real.exp (towerE m) / 4))
          * (1 / (2:ℝ) ^ j) from by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by positivity)) (by positivity)
  calc ∑ j ∈ Finset.range r,
        (((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j
      ≤ ∑ j ∈ Finset.range r, (((j + 1 + 1 : ℕ) : ℝ) / (2:ℝ) ^ j)
          * (1 / Real.exp (Real.exp (towerE m) / 4)) := Finset.sum_le_sum hper
    _ = (∑ j ∈ Finset.range r, ((j + 1 + 1 : ℕ) : ℝ) / (2:ℝ) ^ j)
          * (1 / Real.exp (Real.exp (towerE m) / 4)) := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j ∈ Finset.range r, ((j + 2 : ℕ) : ℝ) / (2:ℝ) ^ j)
          * (1 / Real.exp (Real.exp (towerE m) / 4)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_le_sum (fun j _ => le_of_eq rfl)
    _ ≤ (6:ℝ) * (1 / Real.exp (Real.exp (towerE m) / 4)) := by
        exact mul_le_mul_of_nonneg_right (sum_opening_le_six r) (by positivity)
    _ = (6:ℝ) / Real.exp (Real.exp (towerE m) / 4) := by ring
    _ ≤ (1:ℝ) / 8 / (2:ℝ) ^ r := t2_bound (r := r) (m := m) (by omega) (by omega)

/-- The full opening series `∑_{j<r} err_j / 2^j` is at most `1/2^r`. -/
theorem sum_ErrA_le (n : ℕ) (hk : 16 ≤ logStar n) :
    ∑ j ∈ Finset.range (logStar n / 4), ErrA n j / ((2:ℝ) ^ j)
      ≤ 1 / (2:ℝ) ^ (logStar n / 4) := by
  have h1 := e1_sum_le n hk
  have h2 := e2_sum_le n hk
  have hsplit : ∀ j ∈ Finset.range (logStar n / 4),
      ErrA n j / ((2:ℝ) ^ j)
      = ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
        + (((j + 1 + 1 : ℕ) : ℝ) / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j := by
    intro j _
    simp only [ErrA, add_div]
  calc ∑ j ∈ Finset.range (logStar n / 4), ErrA n j / ((2:ℝ) ^ j)
      = ∑ j ∈ Finset.range (logStar n / 4),
          (((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j
            + (((j + 1 + 1 : ℕ) : ℝ)
              / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j) :=
        Finset.sum_congr rfl (fun j hj => by rw [hsplit j hj])
    _ = (∑ j ∈ Finset.range (logStar n / 4),
          ((7:ℝ) / 4 / Real.sqrt (Real.log (Real.log ((schedN n j : ℝ))))) / (2:ℝ) ^ j)
        + (∑ j ∈ Finset.range (logStar n / 4),
          (((j + 1 + 1 : ℕ) : ℝ)
            / Real.sqrt (Real.sqrt ((schedN n j : ℝ)))) / (2:ℝ) ^ j) :=
        Finset.sum_add_distrib
    _ ≤ (7:ℝ) / 8 / (2:ℝ) ^ (logStar n / 4) + (1:ℝ) / 8 / (2:ℝ) ^ (logStar n / 4) :=
        add_le_add h1 h2
    _ = 1 / (2:ℝ) ^ (logStar n / 4) := by ring

/-! ### E10b: Theorem A -/

/-- **Erdős 872, Theorem A**: for every `n` with `logStar n ≥ 16`,
`L(n) ≤ 2n / 2^(logStar n / 4)`. -/
theorem L_le_tower (n : ℕ) (hk : 16 ≤ logStar n) :
    (L n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4) := by
  have hun := tailSup_unroll (logStar n / 4) (S := Sched n) (err := ErrA n)
    (fun j hj => sched_step n hk j hj)
    (robustTailSup_le_one V_le (logStar n / 4 + 1)
      (schedN n (logStar n / 4)))
  have hsum := sum_ErrA_le n hk
  have hS : Sched n 0 ≤ (2:ℝ) / (2:ℝ) ^ (logStar n / 4) := by
    have h3 : Sched n 0 ≤ (1:ℝ) / (2:ℝ) ^ (logStar n / 4)
        + (1:ℝ) / (2:ℝ) ^ (logStar n / 4) := by linarith
    rwa [show ((1:ℝ) / (2:ℝ) ^ (logStar n / 4) + (1:ℝ) / (2:ℝ) ^ (logStar n / 4))
        = (2:ℝ) / (2:ℝ) ^ (logStar n / 4) from by ring] at h3
  have hV : (V 1 n : ℝ) ≤ Sched n 0 * (n:ℝ) := by
    have hbdd : BddAbove (Set.range (Erdos872.robustRatio Erdos872R177.V 1)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (Erdos872.robustRatio_bounds Erdos872R177.V V_le 1 m).2⟩
    have hratio := Erdos872.le_tailSup hbdd (le_refl n)
    have h2n : (2:ℕ) ≤ n := (depth_chain n hk 0 (by omega)).1
    have hn0 : (0:ℝ) < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h2n)
    rw [show Erdos872.robustRatio Erdos872R177.V 1 n
        = ((V 1 n : ℕ) : ℝ) / (n:ℝ) from rfl] at hratio
    rw [div_le_iff₀ hn0] at hratio
    exact hratio
  calc ((L n : ℕ) : ℝ) ≤ (V 1 n : ℝ) := by exact_mod_cast (L_le_V_one_all n)
    _ ≤ Sched n 0 * (n:ℝ) := hV
    _ ≤ ((2:ℝ) / (2:ℝ) ^ (logStar n / 4)) * (n:ℝ) :=
        mul_le_mul_of_nonneg_right hS (by exact_mod_cast (Nat.zero_le n))
    _ = 2 * (n:ℝ) / (2:ℝ) ^ (logStar n / 4) := by ring

end

end Erdos872R177.ThmA
