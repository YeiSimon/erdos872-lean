module

public import Erdos872R177.OriginalValue
public import Erdos872R177.Bridge
public import ThmA.Final
public import Mathlib.NumberTheory.Bertrand

/-!
# Proposition 8.1 (Q3 Upper Bound): `L_S(n) ≤ 1 + V₁(n)` and Theorem A for `L_S(n) - 1`

This file formalizes Proposition 8.1 for Erdős Problem 872 Q3 on top of the
existing `Erdos872R177` game kernel and `Erdos872R177.ThmA.Final` (without
modifying any existing file):

* `L_S n` — Shortener-first minimax value of the primitive-set saturation game
  on `{2, …, n}`, reusing `Erdos872R177.originalValue` and `originalBoard`.
* `L_S_le_one_add_v_one_full` — `L_S n ≤ 1 + v 1 (board n)` for all `n`.
* `L_S_le_one_add_V_one` / `prop_8_1` — `L_S n ≤ 1 + V 1 n` (for all `n`, and
  in particular `n ≥ 3`).
* `V_one_le_tower` — `(V 1 n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4)` for
  `16 ≤ logStar n`, extracted from the public lemmas of `ThmA.Final`.
* `L_S_sub_one_le_tower` / `L_S_natSub_one_le_tower` — Theorem A holds for
  `L_S(n) - 1`.
-/

@[expose] public section

namespace Erdos872R177.Q2Q3

open Finset Erdos872R177

noncomputable section

/-- Shortener-first minimax value of the Erdős 872 game on `{2, …, n}`. -/
def L_S (n : ℕ) : ℕ :=
  originalValue Player.shortener (originalBoard n)

/-- For every `n ≥ 2`, Bertrand's postulate supplies a prime `p ∈ {2, …, n}`
with `2 * p > n`, hence isolated in the divisibility poset on `{2, …, n}`. -/
lemma exists_isolated_prime (n : ℕ) (hn : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∈ originalBoard n ∧ n < 2 * p := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  refine ⟨p, hp, ?_, by omega⟩
  exact Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩

/-- Selecting an isolated prime `p` (prime with `2p > n`) from `{2, …, n}`
removes only `p` itself. -/
lemma afterSelect_originalBoard_isolated_prime {n p : ℕ}
    (hp : Nat.Prime p) (h2p : n < 2 * p) :
    afterSelect (originalBoard n) p = (originalBoard n).erase p := by
  ext y
  simp only [afterSelect, mem_filter, mem_erase, originalBoard, mem_Icc,
    Comparable, not_or]
  constructor
  · rintro ⟨⟨hy2, hyn⟩, hpy, -⟩
    refine ⟨?_, hy2, hyn⟩
    rintro rfl
    exact hpy dvd_rfl
  · rintro ⟨hyne, hy2, hyn⟩
    refine ⟨⟨hy2, hyn⟩, ?_, ?_⟩
    · rintro ⟨k, rfl⟩
      rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · simp at hy2
      · exact hyne (by simp)
      · have : 2 * p ≤ p * k := by nlinarith
        exact absurd (this.trans hyn) (not_le_of_gt h2p)
    · intro hyp
      rcases hp.eq_one_or_self_of_dvd y hyp with h1 | hself
      · rw [h1] at hy2
        exact absurd hy2 (by decide)
      · exact hyne hself

/-- For a prime `p ∈ {2, …, n}` with `2p > n`, the singleton `{p}` is an
upset of the full board `[n] = {1, …, n}`. -/
lemma singleton_isUpset_of_two_mul_gt {n p : ℕ}
    (hp : p ∈ originalBoard n) (h2p : n < 2 * p) :
    IsUpset (board n) {p} := by
  obtain ⟨hp2, hpn⟩ := Finset.mem_Icc.mp hp
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [mem_singleton.mp hu]
    exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hp2, hpn⟩
  · intro u hu v hv huv
    rw [mem_singleton.mp hu] at huv
    rw [mem_singleton]
    obtain ⟨hv1, hvn⟩ := Finset.mem_Icc.mp hv
    obtain ⟨k, rfl⟩ := huv
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · simp at hv1
    · simp
    · have : 2 * p ≤ p * k := by nlinarith
      exact absurd (this.trans hvn) (not_le_of_gt h2p)

/-- Erasing `{p}` from the initial empty state on `[n]` leaves `[n] \ {p}` live. -/
lemma liveLegal_eraseState_singleton {n p : ℕ} (hp : p ∈ board n) :
    liveLegal (board n) (eraseState (board n) emptyState {p}) = (board n).erase p := by
  ext y
  simp only [liveLegal, eraseState, emptyState, mem_filter, mem_union, mem_inter,
    mem_singleton, mem_erase, notMem_empty, not_false_eq_true, false_or, true_and,
    forall_false, implies_true, and_true, not_and]
  constructor
  · rintro ⟨hyB, hnot⟩
    refine ⟨?_, hyB⟩
    rintro rfl
    exact hnot hp rfl
  · rintro ⟨hyne, hyB⟩
    exact ⟨hyB, fun _ hy => hyne hy⟩

/-- After selecting `x ∈ {2, …, n} \ {p}`, the remaining legal set is the same
whether `1` was initially present or not. -/
lemma afterSelect_board_erase_eq {n p x : ℕ}
    (hp : p ∈ originalBoard n) (_hx : x ∈ (originalBoard n).erase p) :
    afterSelect ((board n).erase p) x = afterSelect ((originalBoard n).erase p) x := by
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
  ext y
  by_cases hcomp : Comparable x y
  · simp [afterSelect, hcomp]
  · have hyne1 : y ≠ 1 := by
      intro h1
      subst h1
      exact hcomp (Or.inr (one_dvd x))
    simp only [afterSelect, mem_filter, mem_erase, board, originalBoard, mem_Icc,
      hcomp, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hyp, hy1, hyn⟩
      exact ⟨hyp, Nat.lt_of_le_of_ne hy1 (Ne.symm hyne1), hyn⟩
    · rintro ⟨hyp, hy2, hyn⟩
      exact ⟨hyp, le_trans (by decide : 1 ≤ 2) hy2, hyn⟩

/-- The Prolonger-first game on `{2, …, n} \ {p}` (for an isolated prime `p`) is
dominated by the one-opening robust value `v 1 (board n)`: Eraser deletes `{p}`
at the initial `Stage.beforeErase`, Prolonger makes one opening move `x ≥ 2`
(killing `1`), performs a null erasure, ends the opening, and then plays
regularly. -/
theorem originalValue_erase_isolated_le_v_one {n p : ℕ}
    (hp : p ∈ originalBoard n) (h2p : n < 2 * p) :
    originalValue Player.prolonger ((originalBoard n).erase p) ≤ v 1 (board n) := by
  obtain ⟨hp2, hpn⟩ := Finset.mem_Icc.mp hp
  have hpFull : p ∈ board n := Finset.mem_Icc.mpr ⟨by omega, hpn⟩
  let sE : CoreState := eraseState (board n) emptyState {p}
  let p0 : Pos := ⟨Phase.opening 1, Stage.beforeErase, emptyState⟩
  let p1 : Pos := ⟨Phase.opening 1, Stage.actorAction, sE⟩
  have hFullLive : (liveLegal (board n) emptyState).Nonempty := by
    refine ⟨p, ?_⟩
    simpa [liveLegal, emptyState] using hpFull
  have hUp : {p} ∈ globalUpsets (board n) := by
    classical
    simp only [globalUpsets, mem_filter, mem_powerset]
    exact ⟨Finset.singleton_subset_iff.mpr hpFull, singleton_isUpset_of_two_mul_gt hp h2p⟩
  have hEraseLegal : Action.erase {p} ∈ legalActions (board n) p0 := by
    simp [p0, legalActions, Finset.Nonempty.ne_empty hFullLive, erasureActions, hUp]
  have hEraseActor : actorAt (board n) p0 = some Actor.eraser := by
    simp [p0, actorAt, Finset.Nonempty.ne_empty hFullLive]
  have hFirstErase : gameValue (board n) p1 ≤ gameValue (board n) p0 := by
    have h := continuation_le_gameValue_of_max (board n) p0
      (Action.erase {p}) hEraseLegal (Or.inl hEraseActor)
    simpa [p0, p1, sE, score, step] using h
  have hLiveSE : liveLegal (board n) sE = (board n).erase p :=
    liveLegal_eraseState_singleton hpFull
  by_cases hRem : ((originalBoard n).erase p).Nonempty
  · rw [originalValue.eq_def]
    simp only [dif_pos hRem]
    refine le_trans ?_ (by simpa [v, initialPos, p0] using hFirstErase)
    apply Finset.sup'_le
    intro x _hxAttach
    have hxOrig : x.1 ∈ (originalBoard n).erase p := x.2
    obtain ⟨hx2, hxn⟩ := Finset.mem_Icc.mp (Finset.mem_erase.mp hxOrig).2
    have hxSE : x.1 ∈ liveLegal (board n) sE := by
      rw [hLiveSE]
      exact Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hxOrig).1,
          Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hx2, hxn⟩⟩
    have hSELive : (liveLegal (board n) sE).Nonempty := ⟨x.1, hxSE⟩
    let sEX : CoreState := selectState sE x.1
    let p2 : Pos := ⟨Phase.opening 0, Stage.beforeErase, sEX⟩
    let p3 : Pos := ⟨Phase.opening 0, Stage.actorAction, sEX⟩
    let p4 : Pos := ⟨Phase.regular Player.shortener, Stage.beforeErase, sEX⟩
    have hSelectLegal : Action.select x.1 ∈ legalActions (board n) p1 := by
      simp [p1, legalActions, Finset.Nonempty.ne_empty hSELive, selectionActions, hxSE]
    have hOpeningActor : actorAt (board n) p1 = some Actor.prolonger := by
      simp [p1, actorAt, Finset.Nonempty.ne_empty hSELive]
    have hFirstSelect : 1 + gameValue (board n) p2 ≤ gameValue (board n) p1 := by
      have h := continuation_le_gameValue_of_max (board n) p1
        (Action.select x.1) hSelectLegal (Or.inr hOpeningActor)
      simpa [p1, p2, sEX, score, step] using h
    have hLiveEq :
        liveLegal (board n) sEX = afterSelect ((originalBoard n).erase p) x.1 := by
      calc
        liveLegal (board n) sEX = afterSelect (liveLegal (board n) sE) x.1 :=
          liveLegal_selectState_eq_afterSelect (board n) sE x.1
        _ = afterSelect ((board n).erase p) x.1 := by rw [hLiveSE]
        _ = afterSelect ((originalBoard n).erase p) x.1 :=
          afterSelect_board_erase_eq hp hxOrig
    have hChildToP2 :
        originalValue Player.shortener (afterSelect ((originalBoard n).erase p) x.1) ≤
          gameValue (board n) p2 := by
      by_cases hRemaining : (liveLegal (board n) sEX).Nonempty
      · have hSecondErase : gameValue (board n) p3 ≤ gameValue (board n) p2 := by
          simpa [p2, p3] using
            gameValue_after_empty_erasure_le (board n) sEX (Phase.opening 0) hRemaining
        have hEndLegal : Action.endOpening ∈ legalActions (board n) p3 := by
          simp [p3, legalActions, Finset.Nonempty.ne_empty hRemaining]
        have hEndActor : actorAt (board n) p3 = some Actor.prolonger := by
          simp [p3, actorAt, Finset.Nonempty.ne_empty hRemaining]
        have hEnd : gameValue (board n) p4 ≤ gameValue (board n) p3 := by
          have h := continuation_le_gameValue_of_max (board n) p3
            Action.endOpening hEndLegal (Or.inr hEndActor)
          simpa [p3, p4, score, step] using h
        have hContinuation :
            originalValue Player.shortener (afterSelect ((originalBoard n).erase p) x.1) ≤
              gameValue (board n) p4 := by
          have h := originalValue_le_regular_gameValue (board n) sEX Player.shortener
          simpa [p4, hLiveEq] using h
        exact hContinuation.trans (hEnd.trans hSecondErase)
      · have hEmpty : liveLegal (board n) sEX = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hRemaining
        have hChildZero :
            originalValue Player.shortener (afterSelect ((originalBoard n).erase p) x.1) = 0 := by
          rw [← hLiveEq, hEmpty, originalValue.eq_def]
          simp
        rw [hChildZero]
        exact Nat.zero_le _
    exact (Nat.add_le_add_left hChildToP2 1).trans hFirstSelect
  · rw [originalValue.eq_def]
    simp only [dif_neg hRem]
    exact Nat.zero_le _

/-- For all `n`, `L_S(n) ≤ 1 + v₁([n])`. -/
theorem L_S_le_one_add_v_one_full (n : ℕ) :
    L_S n ≤ 1 + v 1 (board n) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨p, hp, hpMem, h2p⟩ := exists_isolated_prime n hn
    have hNonempty : (originalBoard n).Nonempty := ⟨p, hpMem⟩
    have hShort : L_S n ≤ 1 + originalValue Player.prolonger (afterSelect (originalBoard n) p) := by
      unfold L_S
      rw [originalValue.eq_def]
      simp only [dif_pos hNonempty]
      let pp : {x // x ∈ originalBoard n} := ⟨p, hpMem⟩
      exact Finset.inf'_le
        (fun z : {x // x ∈ originalBoard n} =>
          1 + originalValue Player.prolonger (afterSelect (originalBoard n) z.1))
        (show pp ∈ (originalBoard n).attach by simp [pp])
    rw [afterSelect_originalBoard_isolated_prime hp h2p] at hShort
    exact hShort.trans (Nat.add_le_add_left (originalValue_erase_isolated_le_v_one hpMem h2p) 1)
  · have hempty : originalBoard n = ∅ := originalBoard_eq_empty_of_lt_two (by omega)
    have hzero : L_S n = 0 := by
      unfold L_S
      rw [hempty, originalValue.eq_def]
      simp
    rw [hzero]
    exact Nat.zero_le _

/-- For all `n`, `L_S(n) ≤ 1 + V₁(n)`. -/
theorem L_S_le_one_add_V_one (n : ℕ) : L_S n ≤ 1 + V 1 n :=
  (L_S_le_one_add_v_one_full n).trans (Nat.add_le_add_left (v_full_board_le_V 1 n) 1)

/-- **Proposition 8.1 (Q3)**: for every `n ≥ 3`,
`L_S(n) ≤ 1 + V₁(n)`. -/
theorem prop_8_1 (n : ℕ) (_hn : 3 ≤ n) : L_S n ≤ 1 + V 1 n :=
  L_S_le_one_add_V_one n

/-- Theorem A's tower bound holds for `V₁(n)` directly (extracted from the
public lemmas of `Erdos872R177.ThmA.Final` without modifying it). -/
theorem V_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (V 1 n : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  have hun := ThmA.tailSup_unroll (ThmA.logStar n / 4) (S := ThmA.Sched n) (err := ThmA.ErrA n)
    (fun j hj => ThmA.sched_step n hk j hj)
    (ThmA.robustTailSup_le_one V_le (ThmA.logStar n / 4 + 1)
      (ThmA.schedN n (ThmA.logStar n / 4)))
  have hsum := ThmA.sum_ErrA_le n hk
  have hS : ThmA.Sched n 0 ≤ (2 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4) := by
    have h3 : ThmA.Sched n 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4)
        + (1 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4) := by linarith
    rwa [show ((1 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4)
        + (1 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4))
        = (2 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4) from by ring] at h3
  have hV : (V 1 n : ℝ) ≤ ThmA.Sched n 0 * (n : ℝ) := by
    have hbdd : BddAbove (Set.range (Erdos872.robustRatio Erdos872R177.V 1)) :=
      ⟨1, by rintro _ ⟨m, rfl⟩; exact (Erdos872.robustRatio_bounds Erdos872R177.V V_le 1 m).2⟩
    have hratio := Erdos872.le_tailSup hbdd (le_refl n)
    have h2n : (2 : ℕ) ≤ n := (ThmA.depth_chain n hk 0 (by omega)).1
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) h2n)
    rw [show Erdos872.robustRatio Erdos872R177.V 1 n
        = ((V 1 n : ℕ) : ℝ) / (n : ℝ) from rfl] at hratio
    rw [div_le_iff₀ hn0] at hratio
    exact hratio
  calc (V 1 n : ℝ) ≤ ThmA.Sched n 0 * (n : ℝ) := hV
    _ ≤ ((2 : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hS (by exact_mod_cast (Nat.zero_le n))
    _ = 2 * (n : ℝ) / (2 : ℝ) ^ (ThmA.logStar n / 4) := by ring

/-- **Theorem A corollary for `L_S(n) - 1`** (Q3):
for every `n` with `logStar n ≥ 16`, `L_S(n) - 1 ≤ 2n / 2^(logStar n / 4)`. -/
theorem L_S_sub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  have h1 : (L_S n : ℝ) ≤ 1 + (V 1 n : ℝ) := by
    exact_mod_cast L_S_le_one_add_V_one n
  have h2 := V_one_le_tower n hk
  linarith

/-- Natural-subtraction version of Theorem A for `L_S(n) - 1`. -/
theorem L_S_natSub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    ((L_S n - 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  have hnat : L_S n - 1 ≤ V 1 n := by
    have := L_S_le_one_add_V_one n
    omega
  exact le_trans (by exact_mod_cast hnat) (V_one_le_tower n hk)

end

end Erdos872R177.Q2Q3
