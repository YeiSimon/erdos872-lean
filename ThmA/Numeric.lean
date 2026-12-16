module

public import Mathlib

/-!
# The exponent `κ` and elementary numeric helpers

`kappaThmA` is the tail exponent of Lemma 2.2 of the effective-rate proof:
`κ = −log₂ ρ` with `ρ = 2√2/3 < 1`, so `ρ^r = 2^(-κ·r)`.  Numerically
`κ = 0.08496…`.  Downstream only the encasements `21/250 < κ < 1/11` are
used; they reduce to the exact rational power comparisons `(8/9)^11 > 1/4`
(i.e. `2^35 > 3^22`) and `(8/9)^125 < 1/2^21` (i.e. `3^250 > 2^396`).
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-- `ρ = 2√2/3 ≈ 0.9428`. -/
def rhoThmA : ℝ := 2 * Real.sqrt 2 / 3

/-- `κ = −log₂ ρ ≈ 0.08496`, the exponent in the large-prefix tail bound. -/
def kappaThmA : ℝ := -Real.log rhoThmA / Real.log 2

theorem rho_pos : (0 : ℝ) < rhoThmA := by
  unfold rhoThmA; positivity

theorem rho_sq : rhoThmA ^ 2 = (8 : ℝ) / 9 := by
  have hx2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold rhoThmA
  rw [div_pow, mul_pow, hx2]
  norm_num

theorem rho_lt_one : rhoThmA < 1 := by
  have h8 : Real.sqrt 8 = Real.sqrt 2 * 2 := by
    rw [show ((8 : ℝ) = 2 * 4) by norm_num, Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have h89 : Real.sqrt 8 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 9 = 3 := by norm_num
  have hmain : (2 : ℝ) * Real.sqrt 2 < 3 := by
    calc (2 : ℝ) * Real.sqrt 2 = Real.sqrt 2 * 2 := by ring
      _ = Real.sqrt 8 := h8.symm
      _ < Real.sqrt 9 := h89
      _ = 3 := h3
  unfold rhoThmA
  rw [div_lt_iff₀ (show (0 : ℝ) < 3 by norm_num), one_mul]
  exact hmain

theorem kappa_pos : (0 : ℝ) < kappaThmA := by
  unfold kappaThmA
  exact div_pos (neg_pos.mpr (Real.log_neg rho_pos rho_lt_one))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- `κ < 1/11`, from the exact comparison `(8/9)^11 > 1/4` (i.e. `2^35 > 3^22`). -/
theorem kappa_lt : kappaThmA < (1 : ℝ) / 11 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : (1 : ℝ) / 4 < rhoThmA ^ 22 := by
    rw [show ((22 : ℕ) = 2 * 11) by norm_num, pow_mul, rho_sq, div_pow]
    norm_num
  have hlog : Real.log ((1 : ℝ) / 4) < Real.log (rhoThmA ^ 22) :=
    Real.log_lt_log (by norm_num) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h4 : Real.log ((1 : ℝ) / 4) = -(2 : ℝ) * Real.log 2 := by
    have e1 : Real.log ((4 : ℝ)⁻¹) = -Real.log (4 : ℝ) := Real.log_inv 4
    have e2 : Real.log (4 : ℝ) = Real.log (2 : ℝ) + Real.log (2 : ℝ) := by
      rw [show ((4 : ℝ) = 2 * 2) by norm_num,
        Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) (show (2 : ℝ) ≠ 0 by norm_num)]
    rw [show ((1 : ℝ) / 4 = (4 : ℝ)⁻¹) by norm_num, e1, e2]
    ring
  rw [h4] at hlog
  -- hlog : -(2:ℝ) * log 2 < 22 * log ρ
  unfold kappaThmA
  rw [div_lt_iff₀ hl2]
  linarith

/-- `21/250 < κ`, from the exact comparison `(8/9)^125 < 1/2^21` (i.e. `3^250 > 2^396`). -/
theorem kappa_gt : (21 : ℝ) / 250 < kappaThmA := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hpow : rhoThmA ^ 250 < (1 : ℝ) / 2 ^ 21 := by
    rw [show ((250 : ℕ) = 2 * 125) by norm_num, pow_mul, rho_sq, div_pow]
    have hnat : (8 : ℕ) ^ 125 * 2 ^ 21 < 9 ^ 125 := by decide
    have hreal : ((8 : ℝ) ^ 125) * ((2 : ℝ) ^ 21) < (9 : ℝ) ^ 125 := by exact_mod_cast hnat
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpos : (0 : ℝ) < rhoThmA ^ 250 := pow_pos rho_pos 250
  have hlog : Real.log (rhoThmA ^ 250) < Real.log ((1 : ℝ) / 2 ^ 21) :=
    Real.log_lt_log hpos hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h21 : Real.log ((1 : ℝ) / 2 ^ 21) = -(21 : ℝ) * Real.log 2 := by
    rw [show ((1 : ℝ) / 2 ^ 21 = ((2 : ℝ) ^ 21)⁻¹) by norm_num, Real.log_inv, Real.log_pow]
    ring
  rw [h21] at hlog
  -- hlog : 250 * log ρ < -(21:ℝ) * log 2
  unfold kappaThmA
  rw [lt_div_iff₀ hl2]
  linarith

end

end Erdos872R177.ThmA
