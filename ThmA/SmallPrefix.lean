module

public import Mathlib
public import ThmA.Mertens
public import ThmA.Numeric
public import ThmA.LargePrefix
public import Erdos872R177.A3.ExceptionalSet

/-!
# E6a/E7: the small-prefix error and the exceptional-set bound (Prop 2.4 at γ = 1/2)

This file formalizes the remaining pieces of Lemma 2.3 of the effective-rate proof with
fully explicit constants, on top of the r177 fork:

* `smallAKError_le_pow` (E6a): the fixed residue-block error satisfies
  `Erdos872.A3.smallAKError K A ≤ A·(K·A)^(K·A)` — the Lean-only route for `Err_S`
  (each `φ(⌊K·a⌋!) ≤ ⌊K·a⌋! ≤ (K·a)^⌊K·a⌋ ≤ (K·A)^(K·A)`, `A` terms);
* `exceptionalSet_card_le` (E7): for `K > 2`, `A ≥ 2`, `δ > 0`, `N ≥ 2`,
  `|E_N| ≤ 1 + δN + N(1 + log A)/log K + smallAKError K A
     + 16·N·√(log ⌈K⌉₊)·(4 log ⌈K⌉₊/log N)^κ`,
  i.e. Proposition 2.4 at `γ = 1/2` with `Err_S = smallAKError K A` kept explicit.
  It assembles r177's `exceptionalSet_card_le_cover`, `lowSet_card_le`,
  `smallAKSet_card_le` with the E5 bound `largeAKSet_card_le` (where `γ = 1/2`
  turns `2 log ⌈K⌉₊/(γ log N)` into `4 log ⌈K⌉₊/log N`).

The pen's hypothesis `δ < 1` is not needed for the cardinality bound.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-! ### E6a: the factorial-sieve error bound -/

/-- E6a: the fixed residue-block error after summing over `a ≤ A` is at most
`A·(K·A)^(K·A)`. -/
theorem smallAKError_le_pow {K : ℝ} {A : ℕ} (hK : 2 < K) (hA : 2 ≤ A) :
    Erdos872.A3.smallAKError K A ≤ (A : ℝ) * (K * (A : ℝ)) ^ (K * (A : ℝ)) := by
  classical
  have hKpos : (0 : ℝ) < K := lt_trans (by norm_num) hK
  have hKA2 : (1 : ℝ) ≤ K * (A : ℝ) := by
    have hAcast : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  have hKAle (a : ℕ) (haA : (a : ℝ) ≤ (A : ℝ)) : K * (a : ℝ) ≤ K * (A : ℝ) :=
    mul_le_mul_of_nonneg_left haA hKpos.le
  have hterm (a : ℕ) (ha : a ∈ Finset.Icc 1 A) :
      ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ)
        ≤ (K * (A : ℝ)) ^ (K * (A : ℝ)) := by
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have haA : (a : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp ha).2
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    have hKapos : (0 : ℝ) ≤ K * (a : ℝ) := mul_nonneg hKpos.le (Nat.cast_nonneg a)
    have hKle : K ≤ K * (a : ℝ) := le_mul_of_one_le_right hKpos.le h1a
    set m := Nat.floor (K * (a : ℝ)) with hmdef
    have hmtot : ((m.factorial.totient : ℕ) : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le m.factorial
    have hmpow : ((m.factorial : ℕ) : ℝ) ≤ ((m : ℝ)) ^ m := by
      have h1 : ((m.factorial : ℕ) : ℝ) ≤ ((m ^ m : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_le_pow m
      rwa [Nat.cast_pow] at h1
    have hmle : ((m : ℕ) : ℝ) ≤ K * (a : ℝ) := Nat.floor_le hKapos
    have hstep1 : ((m : ℝ)) ^ m ≤ (K * (a : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hmle m
    have hstep2 : (K * (a : ℝ)) ^ m ≤ (K * (A : ℝ)) ^ m :=
      pow_le_pow_left₀ hKapos (hKAle a haA) m
    have hKAle' : K * (a : ℝ) ≤ K * (A : ℝ) := hKAle a haA
    have hstep3 : (K * (A : ℝ)) ^ m ≤ (K * (A : ℝ)) ^ (K * (A : ℝ)) := by
      rw [← Real.rpow_natCast (K * (A : ℝ)) m]
      exact Real.rpow_le_rpow_of_exponent_le hKA2 (by linarith)
    calc ((m.factorial.totient : ℕ) : ℝ) ≤ ((m.factorial : ℕ) : ℝ) := hmtot
      _ ≤ ((m : ℝ)) ^ m := hmpow
      _ ≤ (K * (a : ℝ)) ^ m := hstep1
      _ ≤ (K * (A : ℝ)) ^ m := hstep2
      _ ≤ (K * (A : ℝ)) ^ (K * (A : ℝ)) := hstep3
  calc Erdos872.A3.smallAKError K A
      = ∑ a ∈ Finset.Icc 1 A, ((Nat.floor (K * (a : ℝ))).factorial.totient : ℝ) := rfl
    _ ≤ ∑ a ∈ Finset.Icc 1 A, (K * (A : ℝ)) ^ (K * (A : ℝ)) := Finset.sum_le_sum hterm
    _ = (A : ℝ) * (K * (A : ℝ)) ^ (K * (A : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp

/-! ### E7: the exceptional-set bound (Prop 2.4 at γ = 1/2) -/

/-- E7 (Proposition 2.4 of the effective-rate proof at `γ = 1/2`): for `K > 2`, `A ≥ 2`,
`δ > 0` and `N ≥ 2`, the exceptional set has cardinality at most
`1 + δN + N(1 + log A)/log K + smallAKError K A
   + 16·N·√(log ⌈K⌉₊)·(4 log ⌈K⌉₊/log N)^κ`.
This assembles r177's `exceptionalSet_card_le_cover` with `lowSet_card_le`,
`smallAKSet_card_le` and the E5 bound. The pen's `Err_S` is kept explicit as
`smallAKError K A` (bounded by E6a in downstream use). -/
theorem exceptionalSet_card_le {K δ : ℝ} {A : ℕ} (hK : 2 < K) (hA : 2 ≤ A)
    (hδ : 0 < δ) {N : ℕ} (hN : 2 ≤ N) :
    ((Erdos872.exceptionalSet K A δ (1 / 2) N).card : ℝ)
      ≤ 1 + δ * (N : ℝ) + (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K
        + Erdos872.A3.smallAKError K A
        + 16 * (N : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
            * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log (N : ℝ)) ^ kappaThmA := by
  classical
  have hcover : ((Erdos872.exceptionalSet K A δ (1 / 2) N).card : ℝ)
      ≤ 1 + ((Erdos872.A3.lowSet δ N).card : ℝ) + ((Erdos872.A3.smallAKSet K A N).card : ℝ)
        + ((Erdos872.A3.largeAKSet K (1 / 2) N).card : ℝ) := by
    exact_mod_cast Erdos872.A3.exceptionalSet_card_le_cover
  have hlow : ((Erdos872.A3.lowSet δ N).card : ℝ) ≤ δ * (N : ℝ) :=
    Erdos872.A3.lowSet_card_le hδ N
  have hsmall : ((Erdos872.A3.smallAKSet K A N).card : ℝ)
      ≤ (N : ℝ) * (1 + Real.log (A : ℝ)) / Real.log K + Erdos872.A3.smallAKError K A :=
    Erdos872.A3.smallAKSet_card_le hK hA
  have hlarge : ((Erdos872.A3.largeAKSet K (1 / 2) N).card : ℝ)
      ≤ 16 * (N : ℝ) * Real.sqrt (Real.log ((⌈K⌉₊ : ℕ) : ℝ))
          * (4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log (N : ℝ)) ^ kappaThmA := by
    have h := largeAKSet_card_le (K := K) (γ := (1 / 2 : ℝ)) hK (by norm_num) hN
    have hfrac : (2 : ℝ) * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / ((1 / 2 : ℝ) * Real.log (N : ℝ))
        = 4 * Real.log ((⌈K⌉₊ : ℕ) : ℝ) / Real.log (N : ℝ) := by
      field_simp
      ring
    rwa [hfrac] at h
  linarith

end

end Erdos872R177.ThmA
