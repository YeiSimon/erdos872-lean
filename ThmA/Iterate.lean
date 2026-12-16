module

public import Mathlib

/-!
# E9: the tail-supremum unrolling (Lemma 3.2 of the effective-rate proof)

Abstract iteration lemma: if a real sequence `S` satisfies the one-level step
`S j ≤ S (j+1) / 2 + err j` for all `j < r` and the base bound `S r ≤ 1`, then

    S 0 ≤ ∑_{j < r} err j / 2^j + 1 / 2^r.

Together with the opening-budget series bound `∑_{j<r} (j+2)/2^j ≤ 6` this is
Lemma 3.2 used in §5 (Theorem A).
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-- Lemma 3.2 (iteration), abstract form. -/
theorem tailSup_unroll {S err : ℕ → ℝ} (r : ℕ) :
    (∀ j < r, S j ≤ S (j + 1) / 2 + err j) → S r ≤ 1 →
    S 0 ≤ (∑ j ∈ Finset.range r, err j / ((2 : ℝ) ^ j)) + 1 / (2 : ℝ) ^ r := by
  induction r generalizing S err with
  | zero =>
    intro _ hbase
    simpa using hbase
  | succ r ih =>
    intro hstep hbase
    have h0 : S 0 ≤ S 1 / 2 + err 0 := hstep 0 (by omega)
    have hstep' : ∀ j < r, S (j + 1) ≤ S (j + 1 + 1) / 2 + err (j + 1) := fun j hj =>
      hstep (j + 1) (by omega)
    have hun : S 1 ≤ (∑ j ∈ Finset.range r, err (j + 1) / ((2 : ℝ) ^ j))
        + 1 / (2 : ℝ) ^ r :=
      ih (S := fun j => S (j + 1)) (err := fun j => err (j + 1)) hstep' hbase
    -- hun : S 1 ≤ ∑_{j ∈ range r} err (j+1) / 2^j + 1 / 2^r
    have hshift : (∑ j ∈ Finset.range (r + 1), err j / ((2 : ℝ) ^ j))
        = err 0 / ((2 : ℝ) ^ 0)
          + ∑ j ∈ Finset.range r, err (j + 1) / ((2 : ℝ) ^ (j + 1)) := by
      rw [Finset.sum_range_succ']
      ring
    have hmul : (∑ j ∈ Finset.range r, err (j + 1) / ((2 : ℝ) ^ j)) / 2
        = ∑ j ∈ Finset.range r, err (j + 1) / ((2 : ℝ) ^ (j + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      have hj0 : ((2 : ℝ) ^ j : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hj0]
    have hsq0 : err 0 / ((2 : ℝ) ^ 0) = err 0 := by
      rw [pow_zero, div_one]
    have hhalf : 1 / ((2 : ℝ) ^ r) / 2 = 1 / ((2 : ℝ) ^ (r + 1)) := by
      rw [pow_succ]
      have hr0 : ((2 : ℝ) ^ r : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hr0]
    linarith [h0, hun, hshift, hmul, hsq0, hhalf]

/-- The opening-budget series: `∑_{j<r} (j+2)/2^j ≤ 6`, the constant used in
§5 of the effective-rate proof (the infinite series is exactly 6). -/
theorem sum_opening_le_six (r : ℕ) :
    (∑ j ∈ Finset.range r, (((j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ j)) ≤ 6 := by
  have key : ∀ n : ℕ, (∑ j ∈ Finset.range n, (((j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ j))
      + ((n + 3 : ℕ) : ℝ) * 2 / (2 : ℝ) ^ n = 6 := by
    intro n
    induction n with
    | zero =>
      simp
      norm_num
    | succ n ih =>
      have hr0 : ((2 : ℝ) ^ n : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsum : (∑ j ∈ Finset.range (n + 1), (((j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ j))
          = (∑ j ∈ Finset.range n, (((j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ j))
            + ((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
        Finset.sum_range_succ (fun j => (((j + 2 : ℕ) : ℝ) / (2 : ℝ) ^ j)) n
      have hshift' : ((n + 1 + 3 : ℕ) : ℝ) * 2 / (2 : ℝ) ^ (n + 1)
          = ((n + 1 + 3 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        rw [pow_succ]
        field_simp [hr0]
      have hnew : ((n + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n
          + ((n + 1 + 3 : ℕ) : ℝ) / (2 : ℝ) ^ n
          = ((n + 3 : ℕ) : ℝ) * 2 / (2 : ℝ) ^ n := by
        field_simp [hr0]
        push_cast
        ring
      rw [hsum, hshift']
      linarith
  have hslack0 : (0 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) * 2 / (2 : ℝ) ^ r :=
    div_nonneg (by positivity) (pow_nonneg (by norm_num) r)
  linarith [key r, hslack0]

end

end Erdos872R177.ThmA
