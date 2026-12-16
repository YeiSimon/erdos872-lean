module

public import FormalConjectures.ErdosProblems.«872»

/-!
# Erdős Problem 872: every play of the primitive-set game lasts at least π(n) moves

`Erdos872.L n` is the Prolonger-first minimax value of the primitive-set saturation game on
`{2, …, n}`. This file proves `#{p prime, p ≤ n} ≤ L n`.

* `card_primes_le_of_maximal`: a maximal primitive subset `A` of `{2, …, n}` has at least as many
  elements as there are primes in `{2, …, n}`. For each prime `q ≤ n` let `q ^ k` be its largest
  power `≤ n`; maximality gives `a ∈ A` comparable with `q ^ k`, and no `a ≤ n` is comparable with
  the top powers of two different primes. (The argument is old-bielefelder's, recorded in the
  docstring of the upstream statement `Erdos872.erdos_872.variants.prime_question`.)
* `floor_le_gameValueAux`: under the invariant `Inv` (claimed set primitive, every unclaimed element
  of `{2, …, n}` still in the pool), every leaf of the minimax recursion is a maximal primitive set,
  so the bound holds at every node, for both players and for every fuel `≥ pool.card`.
* `primeCount_le_L`: the bound for `L n`.
* `primePairCount_le_L`: `#{p prime, n/6 < p ≤ n/3} ≤ L n`, as a corollary.
* `prime_question_holds`: the upstream variant `erdos_872.variants.prime_question`.

No strategy is used: the bound holds for every play, so it is also a floor for the Shortener-first
value. It gives `L n = Ω(n / log n)`, not the linear bound that part (i) asks for.
-/

@[expose] public section

namespace OMA.Erdos872PrimeFloor

open Erdos872

/-- The top power `q ^ log_q n` of `q` that is at most `n`. -/
def topPow (n q : ℕ) : ℕ := q ^ Nat.log q n

lemma topPow_le {n q : ℕ} (hn : n ≠ 0) : topPow n q ≤ n := Nat.pow_log_le_self q hn

lemma lt_topPow_mul {n q : ℕ} (hq : 1 < q) : n < topPow n q * q := by
  have := Nat.lt_pow_succ_log_self hq n
  rwa [pow_succ] at this

lemma log_pos_of_prime {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) : 0 < Nat.log q n :=
  Nat.log_pos hq.one_lt hqn

lemma prime_dvd_topPow {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) : q ∣ topPow n q :=
  dvd_pow_self q (log_pos_of_prime hq hqn).ne'

/-- An element `a ≥ 2` comparable with the top power of a prime `q ≤ n` is divisible by `q`. -/
lemma prime_dvd_of_comparable {n q a : ℕ} (hq : q.Prime) (hqn : q ≤ n) (ha : 2 ≤ a)
    (h : a ∣ topPow n q ∨ topPow n q ∣ a) : q ∣ a := by
  rcases h with h | h
  · obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hq).1 h
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      simp at ha
    · exact dvd_pow_self q hi.ne'
  · exact (prime_dvd_topPow hq hqn).trans h

/-- No `a ≤ n` with `2 ≤ a` is comparable with the top powers of two distinct primes `≤ n`. -/
lemma eq_of_comparable {n q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (hqn : q ≤ n) (hrn : r ≤ n)
    (ha : 2 ≤ a) (han : a ≤ n)
    (hqa : a ∣ topPow n q ∨ topPow n q ∣ a) (hra : a ∣ topPow n r ∨ topPow n r ∣ a) :
    q = r := by
  by_contra hne
  have hqd : q ∣ a := prime_dvd_of_comparable hq hqn ha hqa
  have hrd : r ∣ a := prime_dvd_of_comparable hr hrn ha hra
  rcases hqa with hqa | hqa
  · have : r ∣ q := hr.dvd_of_dvd_pow (hrd.trans hqa)
    exact hne ((Nat.prime_dvd_prime_iff_eq hr hq).1 this).symm
  rcases hra with hra | hra
  · have : q ∣ r := hq.dvd_of_dvd_pow (hqd.trans hra)
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).1 this)
  have hcop : Nat.Coprime (topPow n q) (topPow n r) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hr).2 hne)
  have hprod : topPow n q * topPow n r ≤ n :=
    (Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd hqa hra)).trans han
  have hq1 : q ≤ topPow n q := Nat.le_of_dvd (pow_pos hq.pos _) (prime_dvd_topPow hq hqn)
  have hr1 : r ≤ topPow n r := Nat.le_of_dvd (pow_pos hr.pos _) (prime_dvd_topPow hr hrn)
  rcases le_total q r with h | h
  · have h1 := lt_topPow_mul (n := n) hq.one_lt
    have h2 : topPow n q * q ≤ topPow n q * topPow n r :=
      Nat.mul_le_mul_left _ (h.trans hr1)
    omega
  · have h1 := lt_topPow_mul (n := n) hr.one_lt
    have h2 : topPow n r * r ≤ topPow n q * topPow n r := by
      rw [Nat.mul_comm (topPow n q)]
      exact Nat.mul_le_mul_left _ (h.trans hq1)
    omega

/-- A maximal primitive subset of `{2, …, n}` meets every comparability class of a top prime
power, so it has at least as many elements as there are primes in `{2, …, n}`. -/
theorem card_primes_le_of_maximal (n : ℕ) (A : Finset ℕ) (hA : Maximal (IsPrimitive n) A) :
    ((Finset.Icc 2 n).filter Nat.Prime).card ≤ A.card := by
  classical
  have hcomp : ∀ q ∈ (Finset.Icc 2 n).filter Nat.Prime,
      ∃ a ∈ A, a ∣ topPow n q ∨ topPow n q ∣ a := by
    intro q hq
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.1 hq
    have hqn : q ≤ n := (Finset.mem_Icc.1 hqI).2
    have hq2 : 2 ≤ q := (Finset.mem_Icc.1 hqI).1
    have hn : n ≠ 0 := by omega
    have hxI : topPow n q ∈ Finset.Icc 2 n := by
      refine Finset.mem_Icc.2 ⟨?_, topPow_le hn⟩
      exact hqp.two_le.trans (Nat.le_of_dvd (pow_pos hqp.pos _) (prime_dvd_topPow hqp hqn))
    by_cases hxA : topPow n q ∈ A
    · exact ⟨_, hxA, Or.inl dvd_rfl⟩
    by_contra hno
    simp only [not_exists, not_and, not_or] at hno
    have hprim : IsPrimitive n (insert (topPow n q) A) := by
      refine ⟨Finset.insert_subset hxI hA.1.1, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd rfl hab
        · exact (hno b hb).2
      · rcases Finset.mem_insert.1 hb with rfl | hb
        · exact (hno a ha).1
        · exact hA.1.2 a ha b hb hab
    exact hxA (hA.2 hprim (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  choose! f hfA hfc using hcomp
  refine Finset.card_le_card_of_injOn f (fun q hq => hfA q hq) ?_
  intro q hq r hr hqr
  have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
  have hr' := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
  have hfI := Finset.mem_Icc.1 (hA.1.1 (hfA q (Finset.mem_coe.1 hq)))
  have hrc := hfc r (Finset.mem_coe.1 hr)
  rw [← hqr] at hrc
  exact eq_of_comparable hq'.2 hr'.2 (Finset.mem_Icc.1 hq'.1).2 (Finset.mem_Icc.1 hr'.1).2
    hfI.1 hfI.2 (hfc q (Finset.mem_coe.1 hq)) hrc

/-- The invariant of every reachable position: the claimed set is primitive and every element of
`{2, …, n}` that is not claimed is still in the pool. -/
def Inv {n : ℕ} (p : GamePos n) : Prop :=
  IsPrimitive n p.claimed ∧ ∀ x ∈ Finset.Icc 2 n, x ∉ p.claimed → x ∈ p.pool

lemma inv_startPos (n : ℕ) : Inv (startPos n) := by
  refine ⟨⟨Finset.empty_subset _, ?_⟩, fun x hx _ => hx⟩
  intro a ha
  simp [startPos] at ha

lemma inv_applyMove {n : ℕ} {p : GamePos n} {x : ℕ} (hp : Inv p) (hx : x ∈ legalMoves p) :
    Inv (applyMove p x) := by
  obtain ⟨-, hprim⟩ := mem_legalMoves.1 hx
  refine ⟨hprim, fun y hy hyc => ?_⟩
  have hyx : y ≠ x := fun h => hyc (h ▸ Finset.mem_insert_self _ _)
  have hyc' : y ∉ p.claimed := fun h => hyc (Finset.mem_insert_of_mem h)
  exact Finset.mem_erase.2 ⟨hyx, hp.2 y hy hyc'⟩

/-- A position satisfying `Inv` with no legal move has a maximal primitive claimed set. -/
lemma maximal_of_terminal {n : ℕ} {p : GamePos n} (hp : Inv p)
    (hend : ¬ (legalMoves p).Nonempty) : Maximal (IsPrimitive n) p.claimed := by
  refine ⟨hp.1, fun B hB hAB x hxB => ?_⟩
  by_contra hx
  have hxI : x ∈ Finset.Icc 2 n := hB.1 hxB
  have hsub : insert x p.claimed ⊆ B := Finset.insert_subset hxB hAB
  have hprim : IsPrimitive n (insert x p.claimed) :=
    ⟨hsub.trans hB.1, fun a ha b hb hab => hB.2 a (hsub ha) b (hsub hb) hab⟩
  exact hend ⟨x, mem_legalMoves.2 ⟨hp.2 x hxI hx, hprim⟩⟩

/-- The prime floor holds at every node of the minimax recursion that satisfies `Inv` and has
enough fuel, for either player to move. -/
theorem floor_le_gameValueAux (n : ℕ) :
    ∀ (fuel : ℕ) (turn : Bool) (p : GamePos n), p.pool.card ≤ fuel → Inv p →
      ((Finset.Icc 2 n).filter Nat.Prime).card ≤ gameValueAux fuel turn p := by
  intro fuel
  induction fuel with
  | zero =>
    intro turn p hfuel hp
    have hpool : p.pool = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hfuel)
    have hend : ¬ (legalMoves p).Nonempty := by
      rintro ⟨x, hx⟩
      have := (mem_legalMoves.1 hx).1
      simp [hpool] at this
    simp only [gameValueAux]
    exact card_primes_le_of_maximal n _ (maximal_of_terminal hp hend)
  | succ fuel ih =>
    intro turn p hfuel hp
    have key : ∀ x ∈ legalMoves p, ((Finset.Icc 2 n).filter Nat.Prime).card ≤
        gameValueAux fuel (!turn) (applyMove p x) := by
      intro x hx
      have hxpool : x ∈ p.pool := (mem_legalMoves.1 hx).1
      have hcard : (applyMove p x).pool.card ≤ fuel := by
        have := Finset.card_erase_of_mem hxpool
        simp only [applyMove]
        omega
      exact ih (!turn) (applyMove p x) hcard (inv_applyMove hp hx)
    simp only [gameValueAux]
    split_ifs with h ht
    · obtain ⟨x, hx⟩ := h
      exact (key x hx).trans (Finset.le_max' _ _
        (Finset.mem_image_of_mem (fun x => gameValueAux fuel (!turn) (applyMove p x)) hx))
    · refine Finset.le_min' _ _ _ ?_
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact key x hx
    · exact card_primes_le_of_maximal n _ (maximal_of_terminal hp h)

/-- **Prime floor for the Erdős 872 game value**: `L n` is at least the number of primes in
`{2, …, n}`. -/
theorem primeCount_le_L (n : ℕ) : ((Finset.Icc 2 n).filter Nat.Prime).card ≤ L n :=
  floor_le_gameValueAux n _ true (startPos n) le_rfl (inv_startPos n)

/-- The same floor for the Shortener-first value of the game. -/
theorem primeCount_le_shortenerFirst (n : ℕ) :
    ((Finset.Icc 2 n).filter Nat.Prime).card ≤
      gameValueAux (startPos n).pool.card false (startPos n) :=
  floor_le_gameValueAux n _ false (startPos n) le_rfl (inv_startPos n)

/-- Corollary: `L n` is at least the number of primes in `(n/6, n/3]`. -/
theorem primePairCount_le_L (n : ℕ) :
    ((Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime).card ≤ L n := by
  refine (Finset.card_le_card ?_).trans (primeCount_le_L n)
  intro p hp
  obtain ⟨hI, hpp⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, ?_⟩, hpp⟩
  exact (Finset.mem_Ioc.1 hI).2.trans (Nat.div_le_self n 3)

/-- The upstream variant `Erdos872.erdos_872.variants.prime_question`. -/
theorem prime_question_holds : type_of% @Erdos872.erdos_872.variants.prime_question :=
  fun n _ A hA => card_primes_le_of_maximal n A hA

end OMA.Erdos872PrimeFloor
