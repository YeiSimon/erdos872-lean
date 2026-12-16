module

public import Q2Q3.FC872Port
public import Q2Q3.Upper
public import ThmA.Final

/-!
# Equivalence Bridge between `FormalConjectures`' `Erdos872` and `Erdos872R177`

Proves that the fuelled minimax definitions `Erdos872.L` and `Erdos872.L_S`
(ported verbatim from `FormalConjectures/ErdosProblems/872.lean` in
`Q2Q3.FC872Port`) agree identically with `Erdos872R177.L` and
`Erdos872R177.Q2Q3.L_S` for all `n : ℕ`:

* `fc_L_eq_r177_L : ∀ n, Erdos872.L n = Erdos872R177.L n`
* `fc_L_S_eq_r177_L_S : ∀ n, Erdos872.L_S n = Erdos872R177.Q2Q3.L_S n`

and transports Theorem A and Proposition 8.1 directly to `Erdos872.L` and
`Erdos872.L_S`:

* `fc_L_le_tower` — `(Erdos872.L n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4)`
* `fc_L_S_le_one_add_V_one` — `Erdos872.L_S n ≤ 1 + V 1 n`
* `fc_L_S_sub_one_le_tower` — `(Erdos872.L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (logStar n / 4)`
* `fc_L_S_natSub_one_le_tower` — `((Erdos872.L_S n - 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4)`
-/

@[expose] public section

namespace Erdos872R177.Q2Q3.FCBridge

open Finset Erdos872R177

noncomputable section

/-- Turn flag of `FormalConjectures` (`true` = Prolonger) as an `Erdos872R177.Player`. -/
def pl : Bool → Player
  | true => Player.prolonger
  | false => Player.shortener

lemma isPrimitive_insert {n : ℕ} {A : Finset ℕ} {y : ℕ} (hy : y ∉ A) :
    Erdos872.IsPrimitive n (insert y A) ↔
      Erdos872.IsPrimitive n A ∧ y ∈ Finset.Icc 2 n ∧ ∀ a ∈ A, ¬ Comparable y a := by
  unfold Erdos872.IsPrimitive
  constructor
  · rintro ⟨hsub, h⟩
    refine ⟨⟨fun a ha => hsub (mem_insert_of_mem ha),
      fun a ha b hb hab => h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab⟩,
      hsub (mem_insert_self _ _), fun a ha hc => ?_⟩
    have hne : y ≠ a := fun e => hy (e ▸ ha)
    rcases hc with hc | hc
    · exact h y (mem_insert_self _ _) a (mem_insert_of_mem ha) hne hc
    · exact h a (mem_insert_of_mem ha) y (mem_insert_self _ _) hne.symm hc
  · rintro ⟨⟨hsub, h⟩, hyI, hc⟩
    refine ⟨insert_subset hyI hsub, ?_⟩
    intro a ha b hb hab hdvd
    rcases mem_insert.mp ha with hay | haA
    · rcases mem_insert.mp hb with hby | hbA
      · exact hab (hay.trans hby.symm)
      · rw [hay] at hdvd
        exact hc b hbA (Or.inl hdvd)
    · rcases mem_insert.mp hb with hby | hbA
      · rw [hby] at hdvd
        exact hc a haA (Or.inr hdvd)
      · exact h a haA b hbA hab hdvd

/-- One `FormalConjectures` move acts on the legal-move set identically to `afterSelect`. -/
lemma legalMoves_applyMove {n : ℕ} (p : Erdos872.GamePos n)
    (hd : Disjoint p.claimed p.pool) {x : ℕ} (hx : x ∈ Erdos872.legalMoves p) :
    Erdos872.legalMoves (Erdos872.applyMove p x) =
      afterSelect (Erdos872.legalMoves p) x := by
  have hxp : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
  have hxP : Erdos872.IsPrimitive n (insert x p.claimed) := (Erdos872.mem_legalMoves.mp hx).2
  have hxc : x ∉ p.claimed := Finset.disjoint_right.mp hd hxp
  ext y
  simp only [afterSelect, mem_filter, Erdos872.mem_legalMoves, Erdos872.applyMove, mem_erase]
  constructor
  · rintro ⟨⟨hyx, hyp⟩, hP⟩
    have hyc : y ∉ p.claimed := Finset.disjoint_right.mp hd hyp
    have hy' : y ∉ insert x p.claimed := by
      intro hmem
      rcases mem_insert.mp hmem with e | e
      · exact hyx e
      · exact hyc e
    obtain ⟨_, hyI, hcomp⟩ := (isPrimitive_insert hy').mp hP
    refine ⟨⟨hyp, (isPrimitive_insert hyc).mpr
      ⟨((isPrimitive_insert hxc).mp hxP).1, hyI,
        fun a ha => hcomp a (mem_insert_of_mem ha)⟩⟩, ?_⟩
    intro hc
    exact hcomp x (mem_insert_self _ _) (Or.symm hc)
  · rintro ⟨⟨hyp, hP⟩, hnc⟩
    have hyx : y ≠ x := by
      rintro rfl
      exact hnc (Or.inl dvd_rfl)
    have hyc : y ∉ p.claimed := Finset.disjoint_right.mp hd hyp
    have hy' : y ∉ insert x p.claimed := by
      intro hmem
      rcases mem_insert.mp hmem with e | e
      · exact hyx e
      · exact hyc e
    obtain ⟨_, hyI, hcomp⟩ := (isPrimitive_insert hyc).mp hP
    refine ⟨⟨hyx, hyp⟩, (isPrimitive_insert hy').mpr ⟨hxP, hyI, ?_⟩⟩
    intro a ha
    rcases mem_insert.mp ha with e | ha
    · subst e
      exact fun hc => hnc (Or.symm hc)
    · exact hcomp a ha

lemma max'_image_eq {s : Finset ℕ} (hs : s.Nonempty) (f g : ℕ → ℕ) (c : ℕ)
    (hfg : ∀ x ∈ s, f x = c + g x) (h' : (s.image f).Nonempty) :
    (s.image f).max' h' = c + s.attach.sup' hs.attach (fun x => g x.1) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    rw [hfg x hx]
    exact Nat.add_le_add_left
      (Finset.le_sup' (fun x : {x // x ∈ s} => g x.1) (mem_attach s ⟨x, hx⟩)) c
  · obtain ⟨x, _, hx⟩ :=
      Finset.exists_mem_eq_sup' hs.attach (fun x : {x // x ∈ s} => g x.1)
    rw [hx, ← hfg x.1 x.2]
    exact Finset.le_max' _ _ (mem_image_of_mem f x.2)

lemma min'_image_eq {s : Finset ℕ} (hs : s.Nonempty) (f g : ℕ → ℕ) (c : ℕ)
    (hfg : ∀ x ∈ s, f x = c + g x) (h' : (s.image f).Nonempty) :
    (s.image f).min' h' = c + s.attach.inf' hs.attach (fun x => g x.1) := by
  apply le_antisymm
  · obtain ⟨x, _, hx⟩ :=
      Finset.exists_mem_eq_inf' hs.attach (fun x : {x // x ∈ s} => g x.1)
    rw [hx, ← hfg x.1 x.2]
    exact Finset.min'_le _ _ (mem_image_of_mem f x.2)
  · apply Finset.le_min'
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    rw [hfg x hx]
    exact Nat.add_le_add_left
      (Finset.inf'_le (fun x : {x // x ∈ s} => g x.1) (mem_attach s ⟨x, hx⟩)) c

/-- Core identity: the fuelled `FormalConjectures` minimax equals `claimed.card`
plus `Erdos872R177.originalValue` on the current legal-move set. -/
theorem gameValueAux_eq {n : ℕ} (fuel : ℕ) :
    ∀ (turn : Bool) (p : Erdos872.GamePos n), Disjoint p.claimed p.pool →
      (Erdos872.legalMoves p).card ≤ fuel →
      Erdos872.gameValueAux fuel turn p =
        p.claimed.card + originalValue (pl turn) (Erdos872.legalMoves p) := by
  induction fuel with
  | zero =>
    intro turn p _ hc
    have hempty : Erdos872.legalMoves p = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
    rw [hempty, originalValue.eq_def]
    simp [Erdos872.gameValueAux]
  | succ fuel ih =>
    intro turn p hd hc
    by_cases h : (Erdos872.legalMoves p).Nonempty
    · have key : ∀ x ∈ Erdos872.legalMoves p,
          Erdos872.gameValueAux fuel (!turn) (Erdos872.applyMove p x) =
            p.claimed.card +
              (1 + originalValue (pl (!turn)) (afterSelect (Erdos872.legalMoves p) x)) := by
        intro x hx
        have hxp : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
        have hxc : x ∉ p.claimed := Finset.disjoint_right.mp hd hxp
        have hd' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
          simp only [Erdos872.applyMove]
          rw [Finset.disjoint_insert_left]
          exact ⟨Finset.notMem_erase x _, hd.mono_right (Finset.erase_subset _ _)⟩
        have hlm := legalMoves_applyMove p hd hx
        have hcard : (Erdos872.legalMoves (Erdos872.applyMove p x)).card ≤ fuel := by
          rw [hlm]
          have := afterSelect_card_lt (Erdos872.legalMoves p) x hx
          omega
        rw [ih _ _ hd' hcard, hlm]
        simp only [Erdos872.applyMove]
        rw [Finset.card_insert_of_notMem hxc]
        omega
      rw [originalValue.eq_def]
      simp only [dif_pos h]
      cases turn with
      | true =>
        simp only [Erdos872.gameValueAux, dif_pos h, if_true]
        exact max'_image_eq h _
          (fun x => 1 + originalValue Player.shortener
            (afterSelect (Erdos872.legalMoves p) x)) _ key _
      | false =>
        simp only [Erdos872.gameValueAux, dif_pos h, Bool.false_eq_true, if_false]
        exact min'_image_eq h _
          (fun x => 1 + originalValue Player.prolonger
            (afterSelect (Erdos872.legalMoves p) x)) _ key _
    · have hempty : Erdos872.legalMoves p = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [originalValue.eq_def]
      simp only [Erdos872.gameValueAux, dif_neg h]
      simp

lemma legalMoves_startPos (n : ℕ) :
    Erdos872.legalMoves (Erdos872.startPos n) = originalBoard n := by
  ext x
  simp only [Erdos872.mem_legalMoves, Erdos872.startPos, originalBoard]
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · exact hx
      · exact absurd ha (Finset.notMem_empty _)
    · intro a ha b hb hab
      simp only [Finset.insert_empty, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab

/-- The Prolonger-first game values `Erdos872.L` and `Erdos872R177.L` are equal for all `n`. -/
theorem fc_L_eq_r177_L (n : ℕ) : Erdos872.L n = Erdos872R177.L n := by
  unfold Erdos872.L Erdos872.gameLength Erdos872R177.L
  have hd : Disjoint (Erdos872.startPos n).claimed (Erdos872.startPos n).pool := by
    simp [Erdos872.startPos]
  have hc : (Erdos872.legalMoves (Erdos872.startPos n)).card ≤
      (Erdos872.startPos n).pool.card := by
    rw [legalMoves_startPos]
    exact le_of_eq rfl
  rw [gameValueAux_eq _ true _ hd hc, legalMoves_startPos]
  simp [Erdos872.startPos, pl]

/-- The Shortener-first game values `Erdos872.L_S` and `Erdos872R177.Q2Q3.L_S` are equal for all `n`. -/
theorem fc_L_S_eq_r177_L_S (n : ℕ) : Erdos872.L_S n = Erdos872R177.Q2Q3.L_S n := by
  unfold Erdos872.L_S Erdos872R177.Q2Q3.L_S
  have hd : Disjoint (Erdos872.startPos n).claimed (Erdos872.startPos n).pool := by
    simp [Erdos872.startPos]
  have hc : (Erdos872.legalMoves (Erdos872.startPos n)).card ≤
      (Erdos872.startPos n).pool.card := by
    rw [legalMoves_startPos]
    exact le_of_eq rfl
  rw [gameValueAux_eq _ false _ hd hc, legalMoves_startPos]
  simp [Erdos872.startPos, pl]

/-- **Theorem A for `FormalConjectures`' `Erdos872.L`**: for every `n` with `logStar n ≥ 16`,
`Erdos872.L n ≤ 2 * n / 2 ^ (logStar n / 4)`. -/
theorem fc_L_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (Erdos872.L n : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  rw [fc_L_eq_r177_L]
  exact ThmA.L_le_tower n hk

/-- **Proposition 8.1 for `FormalConjectures`' `Erdos872.L_S`**: for all `n`,
`Erdos872.L_S n ≤ 1 + V 1 n`. -/
theorem fc_L_S_le_one_add_V_one (n : ℕ) : Erdos872.L_S n ≤ 1 + V 1 n := by
  rw [fc_L_S_eq_r177_L_S]
  exact L_S_le_one_add_V_one n

/-- **Theorem A for `FormalConjectures`' `Erdos872.L_S - 1`**: for every `n` with `logStar n ≥ 16`,
`(Erdos872.L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (logStar n / 4)`. -/
theorem fc_L_S_sub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (Erdos872.L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  rw [fc_L_S_eq_r177_L_S]
  exact L_S_sub_one_le_tower n hk

/-- Natural-subtraction version of Theorem A for `FormalConjectures`' `Erdos872.L_S - 1`. -/
theorem fc_L_S_natSub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    ((Erdos872.L_S n - 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4) := by
  rw [fc_L_S_eq_r177_L_S]
  exact L_S_natSub_one_le_tower n hk

end

end Erdos872R177.Q2Q3.FCBridge
