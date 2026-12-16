module

public import Mathlib
public import ThmA.SmallPrefix
public import Erdos872R177.ConcreteSweep
public import Erdos872R177.TailSup

/-!
# E1: the finite master inequality, pointwise in `N`

This file unwraps the r177 master inequality into the two pointwise forms used by
the effective-rate development :

* `V_le_master_pointwise` — the finite master inequality (FM): for `b ≥ 1`,
  `A ≥ 2`, `K > 2`, `0 < δ < 1`, `0 < γ < 1` with `Kδ > 1` and `N^γ < δN`,
  `V_b(N) ≤ |E_N| + N/A + (M_{b+1}(A)/2)·(N + N/A + (b+1)·N^γ/δ)`,
  where `M_{b+1}(A) = robustTailSup V (b+1) A` and
  `E_N = exceptionalSet K A δ γ N`.  This is `V_cast_le_master_of_sweeps`
  instantiated at r177's `concreteSweepFamily`, whose only size condition is
  `N^γ < δN` — so the pointwise form is immediate.
* `V_le_master_simple` — (1.1), the version used downstream: inserting
  `M ≤ 1` turns (FM) into
  `V_b(N) ≤ |E_N| + (3/2)·N/A + (b+1)·N^γ/(2δ) + (M_{b+1}(A)/2)·N`.
* `robustTailSup_le_one` — the `M ≤ 1` input: `V_b(N) ≤ N` (`V_le`) forces
  `M_b(A) ≤ 1` for every `A`.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-! ### E1a: the tail supremum is at most 1 -/

/-- E1a: for any value function bounded by the board size, the tail supremum
`M_b(A) = sup_{m ≥ A} V_b(m)/m` is at most 1. -/
theorem robustTailSup_le_one {W : ℕ → ℕ → ℕ} (hW : ∀ b N : ℕ, W b N ≤ N) (b A : ℕ) :
    Erdos872.robustTailSup W b A ≤ 1 := by
  have hbdd : BddAbove (Set.range (Erdos872.robustRatio W b)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (Erdos872.robustRatio_bounds W hW b n).2⟩
  have hdef : Erdos872.robustTailSup W b A
      = sSup (Set.image (Erdos872.robustRatio W b) (Set.Ici A)) := rfl
  rw [hdef]
  apply csSup_le (Erdos872.tail_image_nonempty _ _)
  rintro _ ⟨m, hm, rfl⟩
  exact (Erdos872.robustRatio_bounds W hW b m).2

/-- E1a: the tail supremum is nonnegative. -/
theorem robustTailSup_nonneg {W : ℕ → ℕ → ℕ} (hW : ∀ b N : ℕ, W b N ≤ N) (b A : ℕ) :
    (0 : ℝ) ≤ Erdos872.robustTailSup W b A := by
  have hbdd : BddAbove (Set.range (Erdos872.robustRatio W b)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (Erdos872.robustRatio_bounds W hW b n).2⟩
  have hle : Erdos872.robustRatio W b A ≤ Erdos872.robustTailSup W b A :=
    Erdos872.le_tailSup hbdd le_rfl
  have h0 := (Erdos872.robustRatio_bounds W hW b A).1
  linarith

/-! ### E1b: the finite master inequality (FM), pointwise in N -/

/-- E1b (FM, manuscript 4.7): for `b ≥ 1`, `A ≥ 2`, `K > 2`, `0 < δ < 1`,
`0 < γ < 1` with `Kδ > 1` and `N^γ < δN`,
`V_b(N) ≤ |E_N| + N/A + (M_{b+1}(A)/2)·(N + N/A + (b+1)·N^γ/δ)`.
This is `V_cast_le_master_of_sweeps` at r177's `concreteSweepFamily`. -/
theorem V_le_master_pointwise {b A N : ℕ} {K δ γ : ℝ}
    (hb : 1 ≤ b) (hA : 2 ≤ A) (hK : 2 < K) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hH : 1 < K * δ)
    (hlarge : (N : ℝ) ^ γ < δ * (N : ℝ)) :
    (Erdos872R177.V b N : ℝ)
      ≤ ((Erdos872.exceptionalSet K A δ γ N).card : ℝ) + (N : ℝ) / (A : ℝ)
        + Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2
            * ((N : ℝ) + (N : ℝ) / (A : ℝ)
                + ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ)) := by
  exact V_cast_le_master_of_sweeps (by omega)
    (concreteSweepFamily b A K δ γ hb hA hK hδ₀ hδ₁ hγ₀ hγ₁ hH N hlarge)

/-! ### E1c: the simplified master inequality (1.1) -/

/-- E1c (manuscript 1.1): inserting `M_{b+1}(A) ≤ 1` into (FM) gives
`V_b(N) ≤ |E_N| + (3/2)·N/A + (b+1)·N^γ/(2δ) + (M_{b+1}(A)/2)·N`. -/
theorem V_le_master_simple {b A N : ℕ} {K δ γ : ℝ}
    (hb : 1 ≤ b) (hA : 2 ≤ A) (hK : 2 < K) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hH : 1 < K * δ)
    (hlarge : (N : ℝ) ^ γ < δ * (N : ℝ)) :
    (Erdos872R177.V b N : ℝ)
      ≤ ((Erdos872.exceptionalSet K A δ γ N).card : ℝ)
        + 3 / 2 * ((N : ℝ) / (A : ℝ))
        + (1 / 2 : ℝ) * (((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ))
        + Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2 * (N : ℝ) := by
  classical
  have hM1 := robustTailSup_le_one Erdos872R177.V_le (b + 1) A
  have hM0 := robustTailSup_nonneg Erdos872R177.V_le (b + 1) A
  have hmain := V_le_master_pointwise hb hA hK hδ₀ hδ₁ hγ₀ hγ₁ hH hlarge
  have hNA : (0 : ℝ) ≤ (N : ℝ) / (A : ℝ) :=
    div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg A)
  have hX : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) γ)
      hδ₀.le)
  have hMle : Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2 ≤ (1 : ℝ) / 2 := by
    linarith
  have hsplit : Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2
        * ((N : ℝ) + (N : ℝ) / (A : ℝ) + ((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ))
      = Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2 * (N : ℝ)
        + Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2 * ((N : ℝ) / (A : ℝ))
        + Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2
            * (((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ)) := by
    ring
  have h1 : Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2 * ((N : ℝ) / (A : ℝ))
      ≤ (1 : ℝ) / 2 * ((N : ℝ) / (A : ℝ)) :=
    mul_le_mul_of_nonneg_right hMle hNA
  have h2 : Erdos872.robustTailSup Erdos872R177.V (b + 1) A / 2
        * (((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ))
      ≤ (1 : ℝ) / 2 * (((b + 1 : ℕ) : ℝ) * ((N : ℝ) ^ γ / δ)) :=
    mul_le_mul_of_nonneg_right hMle hX
  rw [hsplit] at hmain
  linarith

end

end Erdos872R177.ThmA
