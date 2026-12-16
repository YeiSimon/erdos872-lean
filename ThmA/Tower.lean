module

public import Mathlib

/-!
# The exponential tower and the iterated-logarithm index `logStar`

`towerE k` is the tower `E_k` with `E_0 = 1`, `E_{k+1} = e^{E_k}`.
`logStar n` is the least `k` with `n ≤ E_k`, so `E_{k-1} < n ≤ E_k` for
`k = logStar n ≥ 1`; this is the `log*` of the effective-rate proof §5.
-/

@[expose] public section

namespace Erdos872R177.ThmA

noncomputable section

/-- The exponential tower `E_0 = 1`, `E_{k+1} = e^{E_k}`. -/
def towerE : ℕ → ℝ
  | 0 => 1
  | (k + 1) => Real.exp (towerE k)

@[simp]
theorem towerE_zero : towerE 0 = 1 := rfl

theorem towerE_succ (k : ℕ) : towerE (k + 1) = Real.exp (towerE k) := rfl

theorem towerE_pos (k : ℕ) : 0 < towerE k := by
  induction k with
  | zero => norm_num [towerE]
  | succ k ih => rw [towerE_succ]; exact Real.exp_pos _

/-- The tower is strictly increasing. -/
theorem towerE_lt_succ (k : ℕ) : towerE k < towerE (k + 1) := by
  rw [towerE_succ]
  have h := Real.add_one_le_exp (towerE k)
  linarith

theorem towerE_mono_le {i j : ℕ} (h : i ≤ j) : towerE i ≤ towerE j := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq; rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (towerE_lt_succ j).le

/-- `towerE k ≥ k + 1`, so the tower eventually dominates every `n`. -/
theorem towerE_ge_succ (k : ℕ) : (k : ℝ) + 1 ≤ towerE k := by
  induction k with
  | zero => norm_num [towerE]
  | succ k ih =>
    push_cast
    calc ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 := by ring
      _ ≤ towerE k + 1 := by linarith
      _ ≤ towerE (k + 1) := by
          rw [towerE_succ]
          have h := Real.add_one_le_exp (towerE k)
          linarith

/-- The least `k` with `n ≤ towerE k`. -/
noncomputable def logStar (n : ℕ) : ℕ := sInf {k : ℕ | (n : ℝ) ≤ towerE k}

theorem le_tower_of_logStar (n : ℕ) : (n : ℝ) ≤ towerE (logStar n) := by
  have hmem : (n : ℝ) ≤ towerE (sInf {k : ℕ | (n : ℝ) ≤ towerE k}) :=
    Nat.sInf_mem (s := {k : ℕ | (n : ℝ) ≤ towerE k}) ⟨n, by
      show (n : ℝ) ≤ towerE n
      linarith [towerE_ge_succ n]⟩
  exact hmem

/-- Minimality: no `m < logStar n` satisfies `n ≤ towerE m`. -/
theorem lt_tower_of_lt_logStar {n m : ℕ} (hm : m < logStar n) : towerE m < (n : ℝ) := by
  by_contra hcon
  have hmem : m ∈ {k : ℕ | (n : ℝ) ≤ towerE k} := not_lt.mp hcon
  have hle : logStar n ≤ m := Nat.sInf_le hmem
  omega

theorem logStar_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < logStar n := by
  by_contra h
  have h0 : logStar n = 0 := by omega
  have hle := le_tower_of_logStar n
  rw [h0, towerE_zero] at hle
  have hle' : (n : ℕ) ≤ 1 := by exact_mod_cast hle
  omega

/-- The defining tower inequality: `E_{k-1} < n ≤ E_k` when `k = logStar n ≥ 1`. -/
theorem tower_bounds (n : ℕ) (hk : 0 < logStar n) :
    towerE (logStar n - 1) < (n : ℝ) ∧ (n : ℝ) ≤ towerE (logStar n) :=
  ⟨lt_tower_of_lt_logStar (by omega), le_tower_of_logStar n⟩

end

end Erdos872R177.ThmA
