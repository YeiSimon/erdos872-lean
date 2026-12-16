module

public import Mathlib
public import ThmA.Mertens
public import ThmA.Numeric
public import Erdos872R177.A3.DensePrefixTail
public import Erdos872R177.A3.FinitePrimeMoment

/-!
# E5: the large-prefix tail with explicit constants (Erdős 872 Theorem A, Lemma 2.2)

This file formalizes Lemma 2.2 of the effective-rate proof on top of Buddhdev's verified
r177 development (`Erdos872.A3`):

* `largeAKSet_card_le_of_cutoff`: if the `r`-dense cutoff `L ^ 2 ^ r` already sits
  below `N ^ γ`, then the number of `n ≤ N` whose `A(K)`-prefix exceeds `N ^ γ` is at
  most `16·N·√(log L)·(2√2/3)^r`, where `ρ = 2√2/3` is `rhoThmA`;
* `largeAKSet_card_le` (Lemma 2.2): for `K > 2`, `γ > 0`, `N ≥ 2`, with
  `L = ⌈K⌉₊` and `κ = kappaThmA = -log ρ / log 2`,

    `(largeAKSet K γ N).card ≤ 16·N·√(log L)·(2 log L / (γ log N))^κ`.

Every constant is explicit: `16`, `ρ = 2√2/3` and `κ` come from `Numeric.lean`, the
Mertens constant `551/100` from `Mertens.lean` (E4), and `2·log ρ/log 2`-style
comparisons reduce to `log 2 ≥ 173/250` (E2).  The pen's hypothesis `γ < 1` is not
needed: in the case `L > N^γ` the factor `2 log L / (γ log N)` already exceeds `2`.

Proof skeleton (mirrors `Erdos872.A3.eventually_largeAKSet_card_le`):

1. `largeAKSet K γ N ⊆ H`, `H = {n ≤ N : r ≤ ∑_{p ≤ B} factorization n p}`, by
   `Erdos872.A3.aK_large_implies_smallOmega`;
2. `H.card · q^r ≤ N · ∏ finiteEulerFactor` at `q = 3/2`
   (`Erdos872.A3.highSmallOmega_card_mul_pow_le`);
3. `∏ finiteEulerFactor ≤ exp((1/2)·∑ 1/(p − 3/2)) ≤ exp((1/2)·(log log B + 551/100))`
   (`Erdos872.A3.finiteEulerProduct_le_exp` + E4);
4. `exp((1/2)·(log log B + 551/100)) = (√2)^r·√(log L)·e^{551/200} ≤ 16·√2^r·√(log L)`,
   and `√2^r·(2/3)^r = (2√2/3)^r = rhoThmA^r`.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-! ### Arithmetic helpers for E5 -/

/-- `exp` of half a logarithm is the square root. -/
theorem exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp ((1 / 2) * Real.log x) = Real.sqrt x := by
  rw [show ((1 : ℝ) / 2) * Real.log x = Real.log (Real.sqrt x) from by
    rw [Real.log_sqrt hx.le]
    ring, Real.exp_log (show 0 < Real.sqrt x by positivity)]

/-- The density identity turning `(√2)^r·(2/3)^r` into `rhoThmA^r`. -/
theorem sqrt_two_mul_two_third_pow (r : ℕ) :
    (Real.sqrt 2) ^ r * ((2 : ℝ) / 3) ^ r = rhoThmA ^ r := by
  rw [← mul_pow]
  congr 1
  unfold rhoThmA
  ring

/-- The Mertens constant `e^{551/200} ≤ 16` (`551/200 = 2.755 ≤ 2.768 = 4·173/250`,
from E2's explicit `log 2 ≥ 173/250`). -/
theorem exp_551_200_le_16 : Real.exp (551 / 200) ≤ 16 := by
  rw [← Real.exp_log (show (0 : ℝ) < 16 by norm_num), Real.exp_le_exp,
    show (16 : ℝ) = 2 ^ 4 from by norm_num, Real.log_pow 2 4]
  linarith [log_two_ge_173_250]

/-- The κ-comparison: for `x ≤ 2^{k+1}`, `rhoThmA^k ≤ (2/x)^kappaThmA`.
This is the pen's `2^{-κr} < (2 log L/(γ log N))^κ`, i.e. the choice
`r > γ log N/(2 log L) - 1`. -/
theorem rho_pow_le_kappa {x : ℝ} (hx : 0 < x) (k : ℕ)
    (h : x ≤ 2 * ((2 ^ k : ℕ) : ℝ)) : rhoThmA ^ k ≤ (2 / x) ^ kappaThmA := by
  have hlogρ : Real.log rhoThmA < 0 := by
    have hlt := Real.log_lt_log rho_pos rho_lt_one
    rwa [Real.log_one] at hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h2k0 : ((2 ^ k : ℕ) : ℝ) ≠ 0 := ne_of_gt h2k
  have hlogx : Real.log x ≤ Real.log 2 + (k : ℝ) * Real.log 2 := by
    have h1 : Real.log x ≤ Real.log (2 * ((2 ^ k : ℕ) : ℝ)) := Real.log_le_log hx h
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h2k0] at h1
    have h2kr : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rw [h2kr, Real.log_pow 2 k] at h1
    linarith
  have hstep : ((k : ℝ) * Real.log 2) * Real.log rhoThmA
      ≤ (Real.log x - Real.log 2) * Real.log rhoThmA :=
    mul_le_mul_of_nonpos_right (by linarith) hlogρ.le
  rw [← Real.exp_log (pow_pos rho_pos k),
    ← Real.exp_log
      (Real.rpow_pos_of_pos (div_pos (by norm_num) hx) kappaThmA), Real.exp_le_exp,
    Real.log_pow rhoThmA k, Real.log_rpow (div_pos (by norm_num) hx),
    show kappaThmA = -Real.log rhoThmA / Real.log 2 from rfl]
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2,
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)]
  linear_combination hstep

/-- The dyadic choice of `r`: for `x ≥ 1` there is `k` with `2^k ≤ x < 2^{k+1}`. -/
theorem exists_pow2_split {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, ((2 ^ k : ℕ) : ℝ) ≤ x ∧ x < 2 * ((2 ^ k : ℕ) : ℝ) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hm1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hm0 : ⌊x⌋₊ ≠ 0 := by omega
  refine ⟨Nat.log 2 ⌊x⌋₊, ?_, ?_⟩
  · have h1 := Nat.pow_log_le_self 2 hm0
    have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    linarith
  · have h2 := Nat.lt_pow_of_log_lt Nat.one_lt_two
      (show Nat.log 2 ⌊x⌋₊ < Nat.log 2 ⌊x⌋₊ + 1 from by omega)
    have h6 : 2 ^ (Nat.log 2 ⌊x⌋₊ + 1) = 2 * 2 ^ Nat.log 2 ⌊x⌋₊ := by ring
    have h5 : (⌊x⌋₊ : ℕ) < 2 * 2 ^ Nat.log 2 ⌊x⌋₊ := by rw [← h6]; exact h2
    have h8 : (⌊x⌋₊ : ℕ) + 1 ≤ 2 * 2 ^ Nat.log 2 ⌊x⌋₊ := by omega
    have h9 : x < (((⌊x⌋₊ : ℕ) + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one x
    have h10 : (((⌊x⌋₊ : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast h8
    linarith

/-! ### The r-parametric core -/

/-- The cutoff `L ^ 2 ^ k` in exponential form: if `log L · 2^k ≤ γ·log N` then
`L ^ 2 ^ k ≤ N ^ γ`. -/
theorem densePrimeCutoff_le_rpow {L N : ℕ} {γ : ℝ} (k : ℕ)
    (hL : 2 ≤ L) (hN : 2 ≤ N)
    (h : Real.log (L : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ Real.log (N : ℝ) * γ) :
    ((Erdos872.A3.densePrimeCutoff L k : ℕ) : ℝ) ≤ (N : ℝ) ^ γ := by
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  show ((L ^ 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) ^ γ
  rw [Nat.cast_pow, ← Real.rpow_natCast,
    Real.rpow_def_of_pos hL0, Real.rpow_def_of_pos hN0, Real.exp_le_exp]
  exact h

/-- E5 core: if the `r`-dense cutoff already sits below `N ^ γ`, the large-prefix tail
is at most `16·N·√(log L)·rhoThmA ^ r`. -/
theorem largeAKSet_card_le_of_cutoff {K γ : ℝ} {L r N : ℕ}
    (hK : 2 < K) (hL : L = ⌈K⌉₊) (hγ : 0 < γ)
    (hcut : ((Erdos872.A3.densePrimeCutoff L r : ℕ) : ℝ) ≤ (N : ℝ) ^ γ) :
    ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
      ≤ 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) * rhoThmA ^ r := by
  classical
  have hL2 : 2 ≤ L := by
    have hceil : K ≤ (L : ℝ) := by
      rw [hL]
      exact Nat.le_ceil K
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL1 : (1 : ℝ) < (L : ℝ) := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    linarith
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos hL1
  -- the filter of integers with at least `r` prime factors below the cutoff
  let B : ℕ := Erdos872.A3.densePrimeCutoff L r
  have hB2 : 2 ≤ B := by
    show 2 ≤ L ^ 2 ^ r
    have h20 : (2 : ℕ) ≠ 0 := by norm_num
    have h2r0 : (2 ^ r : ℕ) ≠ 0 := pow_ne_zero r h20
    have h2lt : (1 : ℕ) < 2 ^ (2 ^ r) := Nat.one_lt_pow h2r0 (by norm_num)
    have h2 : (2 : ℕ) ≤ 2 ^ (2 ^ r) := by omega
    have h3 : (2 : ℕ) ^ (2 ^ r) ≤ L ^ 2 ^ r := Nat.pow_le_pow_left hL2 (2 ^ r)
    omega
  have hBcast : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  have hPprime : ∀ p ∈ Erdos872.A3.primesUpTo B, p.Prime := by
    intro p hp
    exact (Erdos872.A3.mem_primesUpTo.mp hp).2.2
  let H : Finset ℕ := (Finset.Ioc 0 N).filter fun x ↦
    r ≤ ∑ p ∈ Erdos872.A3.primesUpTo B, x.factorization p
  have hsubset : Erdos872.A3.largeAKSet K γ N ⊆ H := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxIoc := Finset.mem_Ioc.mp hx'.1
    apply Finset.mem_filter.mpr
    refine ⟨hx'.1, ?_⟩
    have hsmall := Erdos872.A3.aK_large_implies_smallOmega
      (K := K) (gamma := γ) (L := L) (r := r) (N := N) (x := x)
      hK hL hγ (by simpa [B] using hcut) hxIoc.1 hx'.2
    simpa [B] using hsmall
  have hcard : (Erdos872.A3.largeAKSet K γ N).card ≤ H.card :=
    Finset.card_le_card hsubset
  have hqp : ∀ p ∈ Erdos872.A3.primesUpTo B, ((3 : ℝ) / 2) < (p : ℝ) := by
    intro p hp
    have hpP : p.Prime := hPprime p hp
    have hp2 : 2 ≤ p := hpP.two_le
    calc ((3 : ℝ) / 2) < (2 : ℝ) := by norm_num
      _ ≤ (p : ℝ) := by exact_mod_cast hp2
  have hFEF : ∏ p ∈ Erdos872.A3.primesUpTo B, Erdos872.A3.finiteEulerFactor ((3 : ℝ) / 2) r p
      ≤ Real.exp (((1 : ℝ) / 2) * ∑ p ∈ Erdos872.A3.primesUpTo B, 1 / ((p : ℝ) - 3 / 2)) := by
    have h := Erdos872.A3.finiteEulerProduct_le_exp (show (1 : ℝ) ≤ 3 / 2 by norm_num) r
      (Erdos872.A3.primesUpTo B) hqp
    rwa [show ((3 : ℝ) / 2 - 1) = (1 : ℝ) / 2 from by norm_num] at h
  have hsum : ∑ p ∈ Erdos872.A3.primesUpTo B, (1 : ℝ) / ((p : ℝ) - 3 / 2)
      ≤ Real.log (Real.log (B : ℝ)) + 551 / 100 := by
    have hE4 := shiftedPrimeReciprocalSum_le (B : ℝ) hBcast
    rw [Nat.floor_natCast] at hE4
    exact hE4
  have hkey : Real.exp (((1 : ℝ) / 2) * ((r : ℝ) * Real.log 2 + Real.log (Real.log (L : ℝ)) + 551 / 100))
      = (Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) := by
    have h2 : (0 : ℝ) < (Real.sqrt 2) ^ r := by positivity
    have hsplit : ((1 : ℝ) / 2) * ((r : ℝ) * Real.log 2 + Real.log (Real.log (L : ℝ)) + 551 / 100)
        = Real.log ((Real.sqrt 2) ^ r) + ((1 : ℝ) / 2) * Real.log (Real.log (L : ℝ)) + 551 / 200 := by
      rw [Real.log_pow (Real.sqrt 2) r, Real.log_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      ring
    rw [hsplit, Real.exp_add, Real.exp_add]
    rw [show ((1 : ℝ) / 2) * Real.log (Real.log (L : ℝ))
        = Real.log (Real.sqrt (Real.log (L : ℝ))) from by
        rw [Real.log_sqrt hlogL.le]; ring]
    rw [Real.exp_log (show 0 < Real.sqrt (Real.log (L : ℝ)) by positivity), Real.exp_log h2]
  have hexpub : Real.exp (((1 : ℝ) / 2) * ∑ p ∈ Erdos872.A3.primesUpTo B, 1 / ((p : ℝ) - 3 / 2))
      ≤ (Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) := by
    have hmono : ((1 : ℝ) / 2) * ∑ p ∈ Erdos872.A3.primesUpTo B, 1 / ((p : ℝ) - 3 / 2)
        ≤ ((1 : ℝ) / 2) * (Real.log (Real.log (B : ℝ)) + 551 / 100) := by
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    rw [Erdos872.A3.log_log_densePrimeCutoff L r hL2] at hmono
    calc Real.exp (((1 : ℝ) / 2) * ∑ p ∈ Erdos872.A3.primesUpTo B, 1 / ((p : ℝ) - 3 / 2))
        ≤ Real.exp (((1 : ℝ) / 2) * ((r : ℝ) * Real.log 2 + Real.log (Real.log (L : ℝ)) + 551 / 100)) :=
          Real.exp_le_exp.mpr hmono
      _ = (Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) := hkey
  have hqpos : (0 : ℝ) < ((3 : ℝ) / 2) ^ r := pow_pos (by norm_num) r
  have hchain : ((Erdos872.A3.largeAKSet K γ N).card : ℝ) * ((3 : ℝ) / 2) ^ r
      ≤ (N : ℝ) * ((Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200)) := by
    calc ((Erdos872.A3.largeAKSet K γ N).card : ℝ) * ((3 : ℝ) / 2) ^ r
        ≤ (H.card : ℝ) * ((3 : ℝ) / 2) ^ r :=
          mul_le_mul_of_nonneg_right (by
            have hcardR : ((Erdos872.A3.largeAKSet K γ N).card : ℝ) ≤ (H.card : ℝ) := by
              exact_mod_cast hcard
            exact hcardR) hqpos.le
      _ ≤ (N : ℝ) * ∏ p ∈ Erdos872.A3.primesUpTo B, Erdos872.A3.finiteEulerFactor ((3 : ℝ) / 2) r p := by
          simpa only [H] using
            Erdos872.A3.highSmallOmega_card_mul_pow_le (by norm_num : (1 : ℝ) ≤ 3 / 2) r N
              (Erdos872.A3.primesUpTo B) hPprime
      _ ≤ (N : ℝ) * Real.exp (((1 : ℝ) / 2) * ∑ p ∈ Erdos872.A3.primesUpTo B, 1 / ((p : ℝ) - 3 / 2)) :=
          mul_le_mul_of_nonneg_left hFEF (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * ((Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200)) :=
          mul_le_mul_of_nonneg_left hexpub (Nat.cast_nonneg N)
  have hqmul : ((3 : ℝ) / 2) ^ r * ((2 : ℝ) / 3) ^ r = 1 := by
    rw [← mul_pow]
    have hbase : ((3 : ℝ) / 2) * ((2 : ℝ) / 3) = 1 := by norm_num
    rw [hbase, one_pow]
  have hstep1 : ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
      ≤ (N : ℝ) * (Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) * rhoThmA ^ r) := by
    have h1 : ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
        = ((Erdos872.A3.largeAKSet K γ N).card : ℝ) * (((3 : ℝ) / 2) ^ r * ((2 : ℝ) / 3) ^ r) := by
      rw [hqmul, mul_one]
    rw [h1]
    calc ((Erdos872.A3.largeAKSet K γ N).card : ℝ) * (((3 : ℝ) / 2) ^ r * ((2 : ℝ) / 3) ^ r)
        ≤ ((Erdos872.A3.largeAKSet K γ N).card : ℝ) * ((3 : ℝ) / 2) ^ r * ((2 : ℝ) / 3) ^ r := by
          rw [mul_assoc]
      _ ≤ (N : ℝ) * ((Real.sqrt 2) ^ r * Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200))
            * ((2 : ℝ) / 3) ^ r :=
          mul_le_mul_of_nonneg_right hchain (pow_pos (by norm_num : (0 : ℝ) < 2 / 3) r).le
      _ = (N : ℝ) * (((Real.sqrt 2) ^ r * ((2 : ℝ) / 3) ^ r)
            * (Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200))) := by ring
      _ = (N : ℝ) * (rhoThmA ^ r * (Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200))) := by
          rw [sqrt_two_mul_two_third_pow]
      _ = (N : ℝ) * (Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) * rhoThmA ^ r) := by ring
  have h16 := exp_551_200_le_16
  calc ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
      ≤ (N : ℝ) * (Real.sqrt (Real.log (L : ℝ)) * Real.exp (551 / 200) * rhoThmA ^ r) := hstep1
    _ ≤ (N : ℝ) * (Real.sqrt (Real.log (L : ℝ)) * 16 * rhoThmA ^ r) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h16 (Real.sqrt_nonneg (Real.log (L : ℝ))))
            (pow_pos rho_pos r).le)
          (Nat.cast_nonneg N)
    _ = 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) * rhoThmA ^ r := by ring

/-! ### E5: the large-prefix tail bound (Lemma 2.2) -/

/-- E5 (Lemma 2.2 of the effective-rate proof): for `K > 2`, `γ > 0` and `N ≥ 2`, the number
of `n ≤ N` whose `A(K)`-prefix exceeds `N ^ γ` is at most
`16·N·√(log ⌈K⌉₊)·(2 log ⌈K⌉₊ / (γ log N))^κ` with `κ = kappaThmA`.  The pen's
hypothesis `γ < 1` is not needed: when `L > N ^ γ` the factor `2 log L/(γ log N)`
already exceeds `2`. -/
theorem largeAKSet_card_le {K γ : ℝ} (hK : 2 < K) (hγ : 0 < γ) {N : ℕ} (hN : 2 ≤ N) :
    ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
      ≤ 16 * (N : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ)) *
        (2 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA := by
  classical
  set L : ℕ := ⌈K⌉₊ with hLdef
  have hL2 : 2 ≤ L := by
    have hceil : K ≤ (L : ℝ) := by
      rw [hLdef]
      exact Nat.le_ceil K
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL2r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hγN : (0 : ℝ) < γ * Real.log (N : ℝ) := mul_pos hγ hlogN
  rcases le_or_gt (L : ℝ) ((N : ℝ) ^ γ) with hcase | hcase
  · -- Case 2: `L ≤ N ^ γ` — choose `r` dyadically and apply the core
    have hxltpos : (0 : ℝ) < γ * Real.log (N : ℝ) / Real.log (L : ℝ) := div_pos hγN hlogL
    have hx1 : (1 : ℝ) ≤ γ * Real.log (N : ℝ) / Real.log (L : ℝ) := by
      have h1 : Real.log (L : ℝ) ≤ Real.log ((N : ℝ) ^ γ) :=
        Real.log_le_log (by linarith) hcase
      rw [Real.log_rpow hNpos] at h1
      rw [le_div_iff₀ hlogL]
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_pow2_split hx1
    have hA : Real.log (L : ℝ) * ((2 ^ r : ℕ) : ℝ) ≤ Real.log (N : ℝ) * γ := by
      have h2r := (le_div_iff₀ hlogL).mp hr1
      rw [mul_comm (Real.log (L : ℝ)), mul_comm (Real.log (N : ℝ))]
      exact h2r
    have hcore := largeAKSet_card_le_of_cutoff hK hLdef.symm hγ
      (densePrimeCutoff_le_rpow r hL2 hN hA)
    have hcmp := rho_pow_le_kappa hxltpos r hr2.le
    rw [show (2 : ℝ) / (γ * Real.log (N : ℝ) / Real.log (L : ℝ))
        = 2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ)) from by field_simp] at hcmp
    calc ((Erdos872.A3.largeAKSet K γ N).card : ℝ)
        ≤ 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) * rhoThmA ^ r := hcore
      _ ≤ 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) *
            (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA :=
            mul_le_mul_of_nonneg_left hcmp (by positivity)
  · -- Case 1: `N ^ γ < L` — the right side already exceeds `N`
    have hcardN : ((Erdos872.A3.largeAKSet K γ N).card : ℝ) ≤ (N : ℝ) := by
      have hsub : Erdos872.A3.largeAKSet K γ N ⊆ Finset.Ioc (0 : ℕ) N := fun x hx =>
        (Finset.mem_filter.mp hx).1
      have h2 := Finset.card_le_card hsub
      simpa using h2
    have hstrict : (1 : ℝ) < 2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ)) := by
      have hlt := Real.log_lt_log (Real.rpow_pos_of_pos hNpos γ) hcase
      rw [Real.log_rpow hNpos] at hlt
      rw [one_lt_div hγN]
      linarith
    have hpow : (1 : ℝ) ≤ (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA :=
      le_of_lt (Real.one_lt_rpow hstrict kappa_pos)
    have h16sqrt : (1 : ℝ) ≤ 16 * Real.sqrt (Real.log (L : ℝ)) := by
      have h12 : (1 : ℝ) / 2 ≤ Real.log (L : ℝ) := by
        have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [log_two_ge_173_250]
        have h3 : Real.log 2 ≤ Real.log (L : ℝ) :=
          Real.log_le_log (by norm_num) hL2r
        linarith
      have h14 : (1 : ℝ) / 2 ≤ Real.sqrt (Real.log (L : ℝ)) := by
        have h5 : ((1 : ℝ) / 2) ^ 2 ≤ Real.log (L : ℝ) := by linarith
        have h6 : ((1 : ℝ) / 2) ≤ Real.sqrt (Real.log (L : ℝ)) ↔
            ((1 : ℝ) / 2) ^ 2 ≤ Real.log (L : ℝ) :=
          Real.le_sqrt (by norm_num) (le_of_lt hlogL)
        exact h6.mpr h5
      linarith
    have hgoal : (N : ℝ) ≤ 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) *
        (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA := by
      have hA : (1 : ℝ) ≤ 16 * Real.sqrt (Real.log (L : ℝ)) := h16sqrt
      have hB : (1 : ℝ) ≤ (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA := hpow
      have hC : (N : ℝ) ≤ (N : ℝ) *
          (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA := by
        simpa using mul_le_mul_of_nonneg_left hB hNpos.le
      calc (N : ℝ) = (1 : ℝ) * (N : ℝ) := by ring
        _ ≤ (16 * Real.sqrt (Real.log (L : ℝ))) *
              ((N : ℝ) * (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA) :=
              mul_le_mul hA hC hNpos.le (by positivity)
        _ = 16 * (N : ℝ) * Real.sqrt (Real.log (L : ℝ)) *
              (2 * Real.log (L : ℝ) / (γ * Real.log (N : ℝ))) ^ kappaThmA := by ring
    exact le_trans hcardN hgoal

end

end Erdos872R177.ThmA
