module

public import OMA.PrimeFloor

/-!
# Propositions 7.1 (Q2) and 8.2 (Q3 Lower Bound) on top of `OMA.PrimeFloor`

This file proves the finite lower bounds for Erdős Problem 872 Q2 and Q3 for
`Erdos872.L` (Prolonger-first) and `L_S` (Shortener-first), directly reusing
`FormalConjectures.ErdosProblems.«872»` and `OMA.PrimeFloor`:

* `BandConfig` & `card_maximal_ge_add_missed` — unified structural/counting
  lemma: for distinct primes `u, v`, a band `S` of primes `p > max(u, v, 2)`
  with `p² > n`, `up ≤ n < 2up`, `vp ≤ n < 3vp`, and any maximal primitive
  `A ⊆ {2, …, n}` with `u, v ∉ A`, we have `|A| ≥ π(n) + |S \ A|`.
* `race_lower_bound` — unified minimax race lemma: from any reachable position
  where `u, v` are already blocked, Prolonger protects `u * p` for live `p ∈ S`
  and guarantees `gameValueAux fuel turn p ≥ π(n) + m / 2`.
* `prop_7_1` — for `n ≥ 36`, `π(n) + ⌊(π(n/3) - π(n/6)) / 2⌋ ≤ Erdos872.L n`.
* `prop_8_2_sharp` / `prop_8_2` — for `n ≥ 36`,
  `π(n) + ⌊(π(n/5) - π(n/6) - 1) / 2⌋ ≤ L_S n` and
  `π(n) + ⌊(π(n/5) - π(n/6)) / 2⌋ - 1 ≤ L_S n`.
-/

@[expose] public section

namespace OMA.Erdos872Q2Q3

open Erdos872 OMA.Erdos872PrimeFloor

noncomputable section

/-- Number of primes in `{2, …, n}` (matching `PrimeFloor.lean`). -/
def primeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter Nat.Prime).card

/-- Shortener-first minimax value of the Erdős 872 game (matching
`PrimeFloor.primeCount_le_shortenerFirst`). -/
def L_S (n : ℕ) : ℕ :=
  gameValueAux (startPos n).pool.card false (startPos n)

/-- `primeCount n` coincides with Mathlib's `Nat.primeCounting n`. -/
lemma primeCount_eq_primeCounting (n : ℕ) : primeCount n = Nat.primeCounting n := by
  unfold primeCount Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpn⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨hpn, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp⟩

/-- The number of primes in `(a, b]` equals `primeCount b - primeCount a` for `a ≤ b`. -/
lemma band_card_eq_sub {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = primeCount b - primeCount a := by
  have hsub : (Finset.Icc 2 a).filter Nat.Prime ⊆ (Finset.Icc 2 b).filter Nat.Prime := by
    intro p hp
    obtain ⟨hI, hpp⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hI).1,
      (Finset.mem_Icc.1 hI).2.trans hab⟩, hpp⟩
  have hsdiff :
      (Finset.Icc 2 b).filter Nat.Prime \ (Finset.Icc 2 a).filter Nat.Prime =
        (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpb⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, hpb⟩, hp⟩
      by_contra hle
      exact hnot ⟨⟨hp.two_le, by omega⟩, hp⟩
    · rintro ⟨⟨hap, hpb⟩, hp⟩
      exact ⟨⟨⟨hp.two_le, hpb⟩, hp⟩, fun h => by omega⟩
  rw [← hsdiff, Finset.card_sdiff_of_subset hsub]
  rfl

/-- If `p` is prime with `p ≤ n < p * p`, then `p` is its own top power in `{2, …, n}`. -/
lemma topPow_eq_self {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) (hsq : n < p * p) :
    topPow n p = p := by
  have h1 : 1 ≤ Nat.log p n := log_pos_of_prime hp hpn
  have hn0 : n ≠ 0 := by have := hp.two_le; omega
  have h2 : Nat.log p n < 2 := by
    by_contra hge
    have hge' : 2 ≤ Nat.log p n := Nat.le_of_not_lt hge
    have hpow : p ^ 2 ≤ topPow n p := Nat.pow_le_pow_right hp.pos hge'
    have hle : topPow n p ≤ n := topPow_le hn0
    have hsq2 : p * p = p ^ 2 := by ring
    omega
  have hlog : Nat.log p n = 1 := by omega
  simp [topPow, hlog]

/-- Divisors `≥ 2` of a product `q * r` of two primes are `q`, `r`, or `q * r`. -/
lemma dvd_prime_mul_prime {q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (ha2 : 2 ≤ a)
    (h : a ∣ q * r) : a = q ∨ a = r ∨ a = q * r := by
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.1 h
  rcases hq.eq_one_or_self_of_dvd d₁ hd₁ with h1 | h1 <;>
    rcases hr.eq_one_or_self_of_dvd d₂ hd₂ with h2 | h2
  · rw [h1, h2] at ha2; omega
  · rw [h1, h2]; exact Or.inr (Or.inl (one_mul r))
  · rw [h1, h2]; exact Or.inl (mul_one q)
  · rw [h1, h2]; exact Or.inr (Or.inr rfl)

/-- Unified band configuration capturing Prop 7.1 (`(u, v) = (3, 2)` on `(n/6, n/3]`)
and all four cases of Prop 8.2 (`(3, 2)` on `(n/6, n/3]`, `(3, 5)` and `(5, 2)` on
`(n/6, n/5]`). -/
structure BandConfig (n : ℕ) where
  u : ℕ
  v : ℕ
  S : Finset ℕ
  hu_prime : u.Prime
  hv_prime : v.Prime
  huv_ne : u ≠ v
  hS_prime : ∀ p ∈ S, p.Prime
  hS_gt_u : ∀ p ∈ S, u < p
  hS_gt_v : ∀ p ∈ S, v < p
  hS_gt_two : ∀ p ∈ S, 2 < p
  hS_sq_gt : ∀ p ∈ S, n < p * p
  hS_u_le : ∀ p ∈ S, u * p ≤ n
  hS_two_u_gt : ∀ p ∈ S, n < 2 * (u * p)
  hS_v_le : ∀ p ∈ S, v * p ≤ n
  hS_three_v_gt : ∀ p ∈ S, n < 3 * (v * p)

namespace BandConfig

lemma p_le_n {n : ℕ} (cfg : BandConfig n) {p : ℕ} (hp : p ∈ cfg.S) : p ≤ n := by
  have hu : 1 ≤ cfg.u := cfg.hu_prime.pos
  have h1 : p ≤ cfg.u * p := Nat.le_mul_of_pos_left p hu
  exact h1.trans (cfg.hS_u_le p hp)

lemma comparable_u_mul {n : ℕ} (cfg : BandConfig n) {p a : ℕ} (hp : p ∈ cfg.S)
    (haI : a ∈ Finset.Icc 2 n) (hcomp : a ∣ cfg.u * p ∨ cfg.u * p ∣ a) :
    a = cfg.u ∨ a = p ∨ a = cfg.u * p := by
  have ha2 : 2 ≤ a := (Finset.mem_Icc.1 haI).1
  have han : a ≤ n := (Finset.mem_Icc.1 haI).2
  rcases hcomp with h | h
  · exact dvd_prime_mul_prime cfg.hu_prime (cfg.hS_prime p hp) ha2 h
  · obtain ⟨k, rfl⟩ := h
    have hgt := cfg.hS_two_u_gt p hp
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · simp at ha2
    · exact Or.inr (Or.inr (mul_one _))
    · have : 2 * (cfg.u * p) ≤ cfg.u * p * k := by nlinarith
      omega

lemma comparable_v_mul {n : ℕ} (cfg : BandConfig n) {p a : ℕ} (hp : p ∈ cfg.S)
    (haI : a ∈ Finset.Icc 2 n) (hcomp : a ∣ cfg.v * p ∨ cfg.v * p ∣ a) :
    a = cfg.v ∨ a = p ∨ a = cfg.v * p ∨ a = 2 * (cfg.v * p) := by
  have ha2 : 2 ≤ a := (Finset.mem_Icc.1 haI).1
  have han : a ≤ n := (Finset.mem_Icc.1 haI).2
  rcases hcomp with h | h
  · rcases dvd_prime_mul_prime cfg.hv_prime (cfg.hS_prime p hp) ha2 h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨k, rfl⟩ := h
    have hgt := cfg.hS_three_v_gt p hp
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · simp at ha2
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · have : 3 * (cfg.v * p) ≤ cfg.v * p * k := by nlinarith
      omega

/-- Maximality of `A` yields an element comparable with any `x ∈ {2, …, n}`. -/
lemma exists_comparable_of_maximal {n : ℕ} {A : Finset ℕ} (hA : Maximal (IsPrimitive n) A)
    {x : ℕ} (hxI : x ∈ Finset.Icc 2 n) :
    ∃ a ∈ A, a ∣ x ∨ x ∣ a := by
  by_cases hxA : x ∈ A
  · exact ⟨x, hxA, Or.inl dvd_rfl⟩
  by_contra hno
  simp only [not_exists, not_and, not_or] at hno
  have hprim : IsPrimitive n (insert x A) := by
    refine ⟨Finset.insert_subset hxI hA.1.1, ?_⟩
    intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with rfl | haA
    · rcases Finset.mem_insert.1 hb with rfl | hbA
      · exact absurd rfl hab
      · exact (hno b hbA).2
    · rcases Finset.mem_insert.1 hb with rfl | hbA
      · exact (hno a haA).1
      · exact hA.1.2 a haA b hbA hab
  exact hxA (hA.2 hprim (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))

lemma u_mul_mem_of_maximal {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : Maximal (IsPrimitive n) A) (huA : cfg.u ∉ A) {p : ℕ} (hp : p ∈ cfg.S \ A) :
    cfg.u * p ∈ A := by
  obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.1 hp
  have hxI : cfg.u * p ∈ Finset.Icc 2 n := by
    have hu2 := cfg.hu_prime.two_le
    have hp2 := (cfg.hS_prime p hpS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_u_le p hpS⟩
  obtain ⟨a, haA, hcomp⟩ := exists_comparable_of_maximal hA hxI
  rcases cfg.comparable_u_mul hpS (hA.1.1 haA) hcomp with rfl | rfl | rfl
  · exact absurd haA huA
  · exact absurd haA hpA
  · exact haA

lemma exists_v_extra_of_maximal {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : Maximal (IsPrimitive n) A) (hvA : cfg.v ∉ A) {p : ℕ} (hp : p ∈ cfg.S \ A) :
    ∃ e ∈ A, e = cfg.v * p ∨ e = 2 * (cfg.v * p) := by
  obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.1 hp
  have hxI : cfg.v * p ∈ Finset.Icc 2 n := by
    have hv2 := cfg.hv_prime.two_le
    have hp2 := (cfg.hS_prime p hpS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_v_le p hpS⟩
  obtain ⟨a, haA, hcomp⟩ := exists_comparable_of_maximal hA hxI
  rcases cfg.comparable_v_mul hpS (hA.1.1 haA) hcomp with rfl | rfl | rfl | rfl
  · exact absurd haA hvA
  · exact absurd haA hpA
  · exact ⟨_, haA, Or.inl rfl⟩
  · exact ⟨_, haA, Or.inr rfl⟩

/-- **Unified counting theorem**: any maximal primitive `A ⊆ {2, …, n}` missing
both `u` and `v` satisfies `|A| ≥ π(n) + |S \ A|`. -/
theorem card_maximal_ge_add_missed {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : Maximal (IsPrimitive n) A) (huA : cfg.u ∉ A) (hvA : cfg.v ∉ A) :
    primeCount n + (cfg.S \ A).card ≤ A.card := by
  classical
  let P : Finset ℕ := (Finset.Icc 2 n).filter Nat.Prime
  have hcomp : ∀ q ∈ P, ∃ a ∈ A, a ∣ topPow n q ∨ topPow n q ∣ a := by
    intro q hq
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.1 hq
    have hqn : q ≤ n := (Finset.mem_Icc.1 hqI).2
    have hn : n ≠ 0 := by have := hqp.two_le; omega
    have hxI : topPow n q ∈ Finset.Icc 2 n := by
      refine Finset.mem_Icc.2 ⟨?_, topPow_le hn⟩
      exact hqp.two_le.trans (Nat.le_of_dvd (pow_pos hqp.pos _) (prime_dvd_topPow hqp hqn))
    exact exists_comparable_of_maximal hA hxI
  choose! g hgA hgc using hcomp
  let f : ℕ → ℕ := fun q => if q ∈ cfg.S \ A then cfg.u * q else g q
  have hfA : ∀ q ∈ P, f q ∈ A := by
    intro q hq
    dsimp only [f]
    split_ifs with hqS
    · exact cfg.u_mul_mem_of_maximal hA huA hqS
    · exact hgA q hq
  have hfc : ∀ q ∈ P, f q ∣ topPow n q ∨ topPow n q ∣ f q := by
    intro q hq
    dsimp only [f]
    split_ifs with hqS
    · have hpS : q ∈ cfg.S := (Finset.mem_sdiff.1 hqS).1
      rw [topPow_eq_self (cfg.hS_prime q hpS) (cfg.p_le_n hpS) (cfg.hS_sq_gt q hpS)]
      exact Or.inr (dvd_mul_left q cfg.u)
    · exact hgc q hq
  have hf_inj : Set.InjOn f (P : Set ℕ) := by
    intro q hq r hr hqr
    have hq' := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    have hr' := Finset.mem_filter.1 (Finset.mem_coe.1 hr)
    have hfI := Finset.mem_Icc.1 (hA.1.1 (hfA q (Finset.mem_coe.1 hq)))
    have hrc := hfc r (Finset.mem_coe.1 hr)
    rw [← hqr] at hrc
    exact eq_of_comparable hq'.2 hr'.2 (Finset.mem_Icc.1 hq'.1).2 (Finset.mem_Icc.1 hr'.1).2
      hfI.1 hfI.2 (hfc q (Finset.mem_coe.1 hq)) hrc
  choose! e heA heEq using fun p (hp : p ∈ cfg.S \ A) =>
    cfg.exists_v_extra_of_maximal hA hvA hp
  have he_inj : Set.InjOn e ((cfg.S \ A : Finset ℕ) : Set ℕ) := by
    intro p hp p' hp' hpp'
    have hpS : p ∈ cfg.S := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp)).1
    have hp'S : p' ∈ cfg.S := (Finset.mem_sdiff.1 (Finset.mem_coe.1 hp')).1
    have hpp : p.Prime := cfg.hS_prime p hpS
    have hp'p : p'.Prime := cfg.hS_prime p' hp'S
    have hpdvd : p ∣ e p' := by
      rw [← hpp']
      rcases heEq p (Finset.mem_coe.1 hp) with h | h <;> rw [h]
      · exact dvd_mul_left p cfg.v
      · exact (dvd_mul_left p cfg.v).trans (dvd_mul_left _ 2)
    have hpdvd' : p ∣ p' := by
      rcases heEq p' (Finset.mem_coe.1 hp') with h | h <;> rw [h] at hpdvd
      · rcases hpp.dvd_mul.1 hpdvd with hv | hp'
        · have : p ≤ cfg.v := Nat.le_of_dvd cfg.hv_prime.pos hv
          have := cfg.hS_gt_v p hpS
          omega
        · exact hp'
      · rcases hpp.dvd_mul.1 hpdvd with h2 | hvp'
        · have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
          have := cfg.hS_gt_two p hpS
          omega
        · rcases hpp.dvd_mul.1 hvp' with hv | hp'
          · have : p ≤ cfg.v := Nat.le_of_dvd cfg.hv_prime.pos hv
            have := cfg.hS_gt_v p hpS
            omega
          · exact hp'
    exact (Nat.prime_dvd_prime_iff_eq hpp hp'p).1 hpdvd'
  have hdisj : Disjoint (P.image f) ((cfg.S \ A).image e) := by
    rw [Finset.disjoint_left]
    intro x hxf hxe
    obtain ⟨q, hqP, hfq⟩ := Finset.mem_image.1 hxf
    obtain ⟨p, hpSA, hep⟩ := Finset.mem_image.1 hxe
    have hpS : p ∈ cfg.S := (Finset.mem_sdiff.1 hpSA).1
    have hq' := Finset.mem_filter.1 hqP
    have hpp : p.Prime := cfg.hS_prime p hpS
    have hpn : p ≤ n := cfg.p_le_n hpS
    have hxI := Finset.mem_Icc.1 (hA.1.1 (heA p hpSA))
    have hpc : e p ∣ topPow n p ∨ topPow n p ∣ e p := by
      rw [topPow_eq_self hpp hpn (cfg.hS_sq_gt p hpS)]
      rcases heEq p hpSA with h | h <;> rw [h]
      · exact Or.inr (dvd_mul_left p cfg.v)
      · exact Or.inr ((dvd_mul_left p cfg.v).trans (dvd_mul_left _ 2))
    have hqc : e p ∣ topPow n q ∨ topPow n q ∣ e p := by
      rw [hep, ← hfq]
      exact hfc q hqP
    have hqp : q = p := eq_of_comparable hq'.2 hpp (Finset.mem_Icc.1 hq'.1).2 hpn
      hxI.1 hxI.2 hqc hpc
    subst hqp
    have hfe : cfg.u * q = e q := by
      have hfval : f q = cfg.u * q := by
        dsimp only [f]
        split_ifs
        rfl
      omega
    rcases heEq q hpSA with h | h
    · rw [h] at hfe
      have := Nat.eq_of_mul_eq_mul_right hpp.pos hfe
      exact cfg.huv_ne this
    · rw [h] at hfe
      have hmul : cfg.u * q = (2 * cfg.v) * q := by linarith
      have hu2v : cfg.u = 2 * cfg.v := Nat.eq_of_mul_eq_mul_right hpp.pos hmul
      have hdvd : cfg.v ∣ cfg.u := ⟨2, by linarith⟩
      rcases cfg.hu_prime.eq_one_or_self_of_dvd cfg.v hdvd with h1 | hself
      · exact cfg.hv_prime.ne_one h1
      · exact cfg.huv_ne hself.symm
  have hsub : P.image f ∪ (cfg.S \ A).image e ⊆ A := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hx
      exact hfA q hqP
    · intro x hx
      obtain ⟨p, hpSA, rfl⟩ := Finset.mem_image.1 hx
      exact heA p hpSA
  calc primeCount n + (cfg.S \ A).card
      = P.card + (cfg.S \ A).card := rfl
    _ = (P.image f).card + ((cfg.S \ A).image e).card := by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_image_of_injOn he_inj]
    _ = (P.image f ∪ (cfg.S \ A).image e).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ A.card := Finset.card_le_card hsub

end BandConfig

/- ### Reachable-position invariant and unified minimax race -/

/-- Strengthened game-position invariant: `Inv p` plus disjointness of `claimed` and `pool`. -/
def Inv' {n : ℕ} (p : GamePos n) : Prop :=
  Inv p ∧ Disjoint p.claimed p.pool

lemma inv'_startPos (n : ℕ) : Inv' (startPos n) :=
  ⟨inv_startPos n, by simp [startPos]⟩

lemma inv'_applyMove {n : ℕ} {p : GamePos n} {x : ℕ} (hp : Inv' p) (hx : x ∈ legalMoves p) :
    Inv' (applyMove p x) := by
  refine ⟨inv_applyMove hp.1 hx, ?_⟩
  simp only [applyMove, Finset.disjoint_insert_left]
  exact ⟨Finset.notMem_erase x p.pool, hp.2.mono_right (Finset.erase_subset _ _)⟩

lemma not_mem_claimed_of_dvd_claimed {n : ℕ} {A : Finset ℕ} (hA : IsPrimitive n A)
    {w x : ℕ} (hw : w ∈ A) (hdvd : x ∣ w) (hne : x ≠ w) : x ∉ A :=
  fun hx => hA.2 x hx w hw hne hdvd

lemma legalMoves_applyMove_subset {n : ℕ} {p : GamePos n} {x : ℕ} :
    legalMoves (applyMove p x) ⊆ legalMoves p := by
  intro y hy
  obtain ⟨hyp, hprim⟩ := mem_legalMoves.1 hy
  simp only [applyMove] at hyp hprim
  refine mem_legalMoves.2 ⟨Finset.mem_of_mem_erase hyp, ?_⟩
  have hsub : insert y p.claimed ⊆ insert y (insert x p.claimed) := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha)
  exact ⟨hsub.trans hprim.1, fun a ha b hb hab => hprim.2 a (hsub ha) b (hsub hb) hab⟩

/-- Band primes still legal at position `p`. -/
def liveS {n : ℕ} (cfg : BandConfig n) (p : GamePos n) : Finset ℕ :=
  cfg.S ∩ legalMoves p

/-- Band primes already killed (neither claimed nor legal) at position `p`. -/
def killedS {n : ℕ} (cfg : BandConfig n) (p : GamePos n) : Finset ℕ :=
  (cfg.S \ p.claimed) \ legalMoves p

lemma liveS_applyMove_subset {n : ℕ} (cfg : BandConfig n) (p : GamePos n) (x : ℕ) :
    liveS cfg (applyMove p x) ⊆ liveS cfg p :=
  Finset.inter_subset_inter_left legalMoves_applyMove_subset

lemma killedS_subset_applyMove {n : ℕ} (cfg : BandConfig n) {p : GamePos n} {x : ℕ}
    (hx : x ∈ legalMoves p) :
    killedS cfg p ⊆ killedS cfg (applyMove p x) := by
  intro q hq
  simp only [killedS, Finset.mem_sdiff, applyMove, Finset.mem_insert, not_or] at hq ⊢
  refine ⟨⟨hq.1.1, ?_, hq.1.2⟩, fun h => hq.2 (legalMoves_applyMove_subset h)⟩
  rintro rfl
  exact hq.2 hx

lemma liveS_sdiff_subset {n : ℕ} (cfg : BandConfig n) {p : GamePos n} (hp : Inv' p) (x : ℕ) :
    liveS cfg p \ liveS cfg (applyMove p x) ⊆
      insert x (killedS cfg (applyMove p x) \ killedS cfg p) := by
  intro q hq
  obtain ⟨hqLive, hqNotLive'⟩ := Finset.mem_sdiff.1 hq
  obtain ⟨hqS, hqL⟩ := Finset.mem_inter.1 hqLive
  by_cases hqx : q = x
  · exact Finset.mem_insert.2 (Or.inl hqx)
  · refine Finset.mem_insert.2 (Or.inr (Finset.mem_sdiff.2 ⟨?_, ?_⟩))
    · have hqPool : q ∈ p.pool := (mem_legalMoves.1 hqL).1
      have hqNotClaimed : q ∉ p.claimed := Finset.disjoint_right.1 hp.2 hqPool
      have hqNotLegal' : q ∉ legalMoves (applyMove p x) :=
        fun h => hqNotLive' (Finset.mem_inter.2 ⟨hqS, h⟩)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hqS, ?_⟩, hqNotLegal'⟩
      simp only [applyMove, Finset.mem_insert, not_or]
      exact ⟨hqx, hqNotClaimed⟩
    · intro hcontra
      exact (Finset.mem_sdiff.1 hcontra).2 hqL

lemma liveS_sdiff_subset_of_not_mem {n : ℕ} (cfg : BandConfig n) {p : GamePos n} (hp : Inv' p)
    {x : ℕ} (hxS : x ∉ cfg.S) :
    liveS cfg p \ liveS cfg (applyMove p x) ⊆
      killedS cfg (applyMove p x) \ killedS cfg p := by
  intro q hq
  have h1 := liveS_sdiff_subset cfg hp x hq
  rcases Finset.mem_insert.1 h1 with rfl | h2
  · exact absurd (Finset.mem_inter.1 (Finset.mem_sdiff.1 hq).1).1 hxS
  · exact h2

/-- If `q ∈ liveS cfg p` and `u ∉ p.claimed`, then Prolonger's protective move `u * q` is legal. -/
lemma u_mul_mem_legalMoves {n : ℕ} (cfg : BandConfig n) {p : GamePos n} (hp : Inv' p)
    (huC : cfg.u ∉ p.claimed) {q : ℕ} (hq : q ∈ liveS cfg p) :
    cfg.u * q ∈ legalMoves p := by
  obtain ⟨hqS, hqL⟩ := Finset.mem_inter.1 hq
  have hqPool : q ∈ p.pool := (mem_legalMoves.1 hqL).1
  have hqPrim : IsPrimitive n (insert q p.claimed) := (mem_legalMoves.1 hqL).2
  have hqC : q ∉ p.claimed := Finset.disjoint_right.1 hp.2 hqPool
  have huqI : cfg.u * q ∈ Finset.Icc 2 n := by
    have hu2 := cfg.hu_prime.two_le
    have hq2 := (cfg.hS_prime q hqS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_u_le q hqS⟩
  have huqNeq : q ≠ cfg.u * q := by
    have hu2 := cfg.hu_prime.two_le
    have hq2 := (cfg.hS_prime q hqS).two_le
    nlinarith
  have huqC : cfg.u * q ∉ p.claimed := by
    intro hmem
    exact hqPrim.2 q (Finset.mem_insert_self _ _) (cfg.u * q)
      (Finset.mem_insert_of_mem hmem) huqNeq (dvd_mul_left q cfg.u)
  refine mem_legalMoves.2 ⟨hp.1.2 _ huqI huqC, Finset.insert_subset huqI hp.1.1.1, ?_⟩
  intro a ha b hb hab hdvd
  rcases Finset.mem_insert.1 ha with rfl | haC
  · rcases Finset.mem_insert.1 hb with rfl | hbC
    · exact absurd rfl hab
    · rcases cfg.comparable_u_mul hqS (hp.1.1.1 hbC) (Or.inr hdvd) with h | h | h
      · exact huC (h ▸ hbC)
      · exact hqC (h ▸ hbC)
      · exact huqC (h ▸ hbC)
  · rcases Finset.mem_insert.1 hb with rfl | hbC
    · rcases cfg.comparable_u_mul hqS (hp.1.1.1 haC) (Or.inl hdvd) with h | h | h
      · exact huC (h ▸ haC)
      · exact hqC (h ▸ haC)
      · exact huqC (h ▸ haC)
    · exact hp.1.1.2 a haC b hbC hab hdvd

/-- Potential invariant for the race on `cfg.S` with target `m`. -/
def RaceInv {n : ℕ} (cfg : BandConfig n) (m : ℕ) (turn : Bool) (p : GamePos n) : Prop :=
  if turn then
    m ≤ 2 * (killedS cfg p).card + (liveS cfg p).card + 1
  else
    ((liveS cfg p).card = 0 ∧ m ≤ 2 * (killedS cfg p).card + 1) ∨
      m ≤ 2 * (killedS cfg p).card + (liveS cfg p).card

/-- **Unified race theorem**: from any reachable position where `u` and `v` are
already blocked and `RaceInv cfg m turn p` holds, the minimax game value is at
least `π(n) + ⌊m / 2⌋`. -/
theorem race_lower_bound {n : ℕ} (cfg : BandConfig n) (m : ℕ) :
    ∀ (fuel : ℕ) (turn : Bool) (p : GamePos n),
      p.pool.card ≤ fuel → Inv' p →
      (∃ w ∈ p.claimed, cfg.u ∣ w ∧ cfg.u ≠ w) →
      (∃ w ∈ p.claimed, cfg.v ∣ w ∧ cfg.v ≠ w) →
      RaceInv cfg m turn p →
      primeCount n + m / 2 ≤ gameValueAux fuel turn p := by
  intro fuel
  induction fuel with
  | zero =>
    intro turn p hfuel hp hbu hbv hinv
    have hpool : p.pool = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hfuel)
    have hend : ¬ (legalMoves p).Nonempty := by
      rintro ⟨x, hx⟩
      have := (mem_legalMoves.1 hx).1
      simp [hpool] at this
    have hlive0 : (liveS cfg p).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro q hq
      exact hend ⟨q, (Finset.mem_inter.1 hq).2⟩
    have hm : m ≤ 2 * (killedS cfg p).card + 1 := by
      cases turn
      · simp only [RaceInv, Bool.false_eq_true, ite_false, hlive0] at hinv
        rcases hinv with ⟨-, h⟩ | h <;> omega
      · simp only [RaceInv, ite_true, hlive0] at hinv
        omega
    have hk : m / 2 ≤ (cfg.S \ p.claimed).card := by
      have hsub : killedS cfg p ⊆ cfg.S \ p.claimed := Finset.sdiff_subset
      have := Finset.card_le_card hsub
      omega
    obtain ⟨wu, hwu, hdu, hneu⟩ := hbu
    obtain ⟨wv, hwv, hdv, hnev⟩ := hbv
    have hmax := maximal_of_terminal hp.1 hend
    have hcnt := cfg.card_maximal_ge_add_missed hmax
      (not_mem_claimed_of_dvd_claimed hp.1.1 hwu hdu hneu)
      (not_mem_claimed_of_dvd_claimed hp.1.1 hwv hdv hnev)
    simp only [gameValueAux]
    omega
  | succ fuel ih =>
    intro turn p hfuel hp hbu hbv hinv
    obtain ⟨wu, hwu, hdu, hneu⟩ := hbu
    obtain ⟨wv, hwv, hdv, hnev⟩ := hbv
    have hbu' : ∀ x, ∃ w ∈ (applyMove p x).claimed, cfg.u ∣ w ∧ cfg.u ≠ w :=
      fun x => ⟨wu, Finset.mem_insert_of_mem hwu, hdu, hneu⟩
    have hbv' : ∀ x, ∃ w ∈ (applyMove p x).claimed, cfg.v ∣ w ∧ cfg.v ≠ w :=
      fun x => ⟨wv, Finset.mem_insert_of_mem hwv, hdv, hnev⟩
    have hcard_next : ∀ x ∈ legalMoves p, (applyMove p x).pool.card ≤ fuel := by
      intro x hx
      have hxpool : x ∈ p.pool := (mem_legalMoves.1 hx).1
      have := Finset.card_erase_of_mem hxpool
      simp only [applyMove]
      omega
    simp only [gameValueAux]
    split_ifs with h hturn
    · -- Prolonger's turn (`turn = true`) with nonempty legal moves
      subst hturn
      simp only [RaceInv, ite_true] at hinv
      by_cases hlive : (liveS cfg p).Nonempty
      · -- Play protective move `u * q` for some live `q ∈ liveS cfg p`
        obtain ⟨q, hq⟩ := hlive
        have huC : cfg.u ∉ p.claimed := not_mem_claimed_of_dvd_claimed hp.1.1 hwu hdu hneu
        have hxL : cfg.u * q ∈ legalMoves p := u_mul_mem_legalMoves cfg hp huC hq
        let p' := applyMove p (cfg.u * q)
        have hnotS : cfg.u * q ∉ cfg.S := by
          intro hmem
          have hpr := cfg.hS_prime _ hmem
          have hqS := (Finset.mem_inter.1 hq).1
          exact (Nat.not_prime_mul cfg.hu_prime.ne_one (cfg.hS_prime q hqS).ne_one) hpr
        have hqNotL' : q ∉ liveS cfg p' := by
          intro hq'
          have hqL' := (Finset.mem_inter.1 hq').2
          have hprim' := (mem_legalMoves.1 hqL').2
          have hqS := (Finset.mem_inter.1 hq).1
          have hne : q ≠ cfg.u * q := by
            have := cfg.hu_prime.two_le; have := (cfg.hS_prime q hqS).two_le; nlinarith
          exact hprim'.2 q (Finset.mem_insert_self _ _) (cfg.u * q)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hne (dvd_mul_left q cfg.u)
        have hsubKL := liveS_sdiff_subset_of_not_mem cfg hp hnotS
        have hdK_ge1 : 1 ≤ (killedS cfg p' \ killedS cfg p).card := by
          refine Finset.card_pos.2 ⟨q, hsubKL (Finset.mem_sdiff.2 ⟨hq, hqNotL'⟩)⟩
        have hdL_le_dK : (liveS cfg p \ liveS cfg p').card ≤
            (killedS cfg p' \ killedS cfg p).card := Finset.card_le_card hsubKL
        have hL_eq : (liveS cfg p \ liveS cfg p').card + (liveS cfg p').card = (liveS cfg p).card :=
          Finset.card_sdiff_add_card_eq_card (liveS_applyMove_subset cfg p _)
        have hK_eq : (killedS cfg p' \ killedS cfg p).card + (killedS cfg p).card =
            (killedS cfg p').card :=
          Finset.card_sdiff_add_card_eq_card (killedS_subset_applyMove cfg hxL)
        have hinv' : RaceInv cfg m false p' := by
          simp only [RaceInv, Bool.false_eq_true, ite_false]
          exact Or.inr (by omega)
        have hrec := ih false p' (hcard_next _ hxL) (inv'_applyMove hp hxL)
          (hbu' _) (hbv' _) hinv'
        exact hrec.trans (Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun x => gameValueAux fuel false (applyMove p x)) hxL))
      · -- No live band primes left: play any legal move
        obtain ⟨x, hx⟩ := h
        let p' := applyMove p x
        have hlive0 : liveS cfg p = ∅ := Finset.not_nonempty_iff_eq_empty.1 hlive
        have hlive0' : liveS cfg p' = ∅ :=
          Finset.subset_empty.1 ((liveS_applyMove_subset cfg p x).trans (by rw [hlive0]))
        have hK_le : (killedS cfg p).card ≤ (killedS cfg p').card :=
          Finset.card_le_card (killedS_subset_applyMove cfg hx)
        have hinv' : RaceInv cfg m false p' := by
          simp only [RaceInv, Bool.false_eq_true, ite_false]
          refine Or.inl ⟨by simp [hlive0'], ?_⟩
          simp only [hlive0, Finset.card_empty] at hinv
          omega
        have hrec := ih false p' (hcard_next x hx) (inv'_applyMove hp hx)
          (hbu' x) (hbv' x) hinv'
        exact hrec.trans (Finset.le_max' _ _
          (Finset.mem_image_of_mem (fun x => gameValueAux fuel false (applyMove p x)) hx))
    · -- Shortener's turn (`turn = false`) with nonempty legal moves
      have htf : turn = false := by cases turn <;> simp_all
      subst htf
      simp only [RaceInv, Bool.false_eq_true, ite_false] at hinv
      refine Finset.le_min' _ _ _ ?_
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      let p' := applyMove p x
      have hK_le : (killedS cfg p).card ≤ (killedS cfg p').card :=
        Finset.card_le_card (killedS_subset_applyMove cfg hx)
      have hL_eq : (liveS cfg p \ liveS cfg p').card + (liveS cfg p').card = (liveS cfg p).card :=
        Finset.card_sdiff_add_card_eq_card (liveS_applyMove_subset cfg p x)
      have hK_eq : (killedS cfg p' \ killedS cfg p).card + (killedS cfg p).card =
          (killedS cfg p').card :=
        Finset.card_sdiff_add_card_eq_card (killedS_subset_applyMove cfg hx)
      have hdL : (liveS cfg p \ liveS cfg p').card ≤
          (killedS cfg p' \ killedS cfg p).card + 1 := by
        exact (Finset.card_le_card (liveS_sdiff_subset cfg hp x)).trans (Finset.card_insert_le _ _)
      have hinv' : RaceInv cfg m true p' := by
        simp only [RaceInv, ite_true]
        rcases hinv with ⟨hl0, hmk⟩ | hml
        · omega
        · omega
      exact ih true p' (hcard_next x hx) (inv'_applyMove hp hx) (hbu' x) (hbv' x) hinv'
    · -- Terminal node (`¬ (legalMoves p).Nonempty`)
      have hlive0 : (liveS cfg p).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        exact h ⟨q, (Finset.mem_inter.1 hq).2⟩
      have hm : m ≤ 2 * (killedS cfg p).card + 1 := by
        cases turn
        · simp only [RaceInv, Bool.false_eq_true, ite_false, hlive0] at hinv
          rcases hinv with ⟨-, h1⟩ | h1 <;> omega
        · simp only [RaceInv, ite_true, hlive0] at hinv
          omega
      have hk : m / 2 ≤ (cfg.S \ p.claimed).card := by
        have hsub : killedS cfg p ⊆ cfg.S \ p.claimed := Finset.sdiff_subset
        have := Finset.card_le_card hsub
        omega
      have hmax := maximal_of_terminal hp.1 h
      have hcnt := cfg.card_maximal_ge_add_missed hmax
        (not_mem_claimed_of_dvd_claimed hp.1.1 hwu hdu hneu)
        (not_mem_claimed_of_dvd_claimed hp.1.1 hwv hdv hnev)
      omega

/- ### Band instances for `n ≥ 36` -/

/-- Band `(n/6, n/3]` with `(u, v) = (3, 2)` for any subset `S ⊆ (n/6, n/3] ∩ Primes`. -/
def cfg32 {n : ℕ} (hn : 36 ≤ n) (S : Finset ℕ)
    (hS : S ⊆ (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime) : BandConfig n where
  u := 3
  v := 2
  S := S
  hu_prime := by decide
  hv_prime := by decide
  huv_ne := by decide
  hS_prime := fun p hp => (Finset.mem_filter.1 (hS hp)).2
  hS_gt_u := fun p hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1; omega
  hS_gt_v := fun p hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1; omega
  hS_gt_two := fun p hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1; omega
  hS_sq_gt := fun p hp => by
    have hlo := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1).1
    have h6 : n < 6 * p := by omega
    nlinarith
  hS_u_le := fun p hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1).2; omega
  hS_two_u_gt := fun p hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1).1; omega
  hS_v_le := fun p hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1).2; omega
  hS_three_v_gt := fun p hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 (hS hp)).1).1; omega

/-- Band `(n/6, n/5]` with `(u, v) = (3, 5)`. -/
def cfg35 {n : ℕ} (hn : 36 ≤ n) : BandConfig n where
  u := 3
  v := 5
  S := (Finset.Ioc (n / 6) (n / 5)).filter Nat.Prime
  hu_prime := by decide
  hv_prime := by decide
  huv_ne := by decide
  hS_prime := fun _ hp => (Finset.mem_filter.1 hp).2
  hS_gt_u := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_gt_v := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_gt_two := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_sq_gt := fun p hp => by
    have hlo := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
    have h6 : n < 6 * p := by omega
    nlinarith
  hS_u_le := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2; omega
  hS_two_u_gt := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1; omega
  hS_v_le := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2; omega
  hS_three_v_gt := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1; omega

/-- Band `(n/6, n/5]` with `(u, v) = (5, 2)`. -/
def cfg52 {n : ℕ} (hn : 36 ≤ n) : BandConfig n where
  u := 5
  v := 2
  S := (Finset.Ioc (n / 6) (n / 5)).filter Nat.Prime
  hu_prime := by decide
  hv_prime := by decide
  huv_ne := by decide
  hS_prime := fun _ hp => (Finset.mem_filter.1 hp).2
  hS_gt_u := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_gt_v := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_gt_two := fun _ hp => by have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1; omega
  hS_sq_gt := fun p hp => by
    have hlo := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
    have h6 : n < 6 * p := by omega
    nlinarith
  hS_u_le := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2; omega
  hS_two_u_gt := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1; omega
  hS_v_le := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2; omega
  hS_three_v_gt := fun _ hp => by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1; omega

/-- Helper: if `S ⊆ legalMoves p`, then `liveS = S`, so `RaceInv cfg S.card false p` holds. -/
lemma raceInv_short_of_subset {n : ℕ} (cfg : BandConfig n) {p : GamePos n}
    (hsub : cfg.S ⊆ legalMoves p) : RaceInv cfg cfg.S.card false p := by
  have hlive : liveS cfg p = cfg.S := Finset.inter_eq_left.2 hsub
  simp only [RaceInv, Bool.false_eq_true, ite_false, hlive]
  exact Or.inr (by omega)

/-- Helper: if `S ⊆ legalMoves p`, then `RaceInv cfg (S.card + 1) true p` holds. -/
lemma raceInv_prol_of_subset {n : ℕ} (cfg : BandConfig n) {p : GamePos n}
    (hsub : cfg.S ⊆ legalMoves p) : RaceInv cfg (cfg.S.card + 1) true p := by
  have hlive : liveS cfg p = cfg.S := Finset.inter_eq_left.2 hsub
  simp only [RaceInv, ite_true, hlive]
  omega

/-- Helper: opening a Prolonger turn with a legal move `x` yields a lower bound from the child. -/
lemma le_gameValueAux_prol_of_move {n : ℕ} {fuel : ℕ} {p : GamePos n} {x k : ℕ}
    (hx : x ∈ legalMoves p) (hfuel : 1 ≤ fuel)
    (hk : k ≤ gameValueAux (fuel - 1) false (applyMove p x)) :
    k ≤ gameValueAux fuel true p := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hk
  have hne : (legalMoves p).Nonempty := ⟨x, hx⟩
  simp only [gameValueAux, hne, dite_true, ite_true]
  exact hk.trans (Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun y => gameValueAux f false (applyMove p y)) hx))

/-- Any element `x ∈ {2, …, n}` is legal at `startPos n`. -/
lemma mem_legalMoves_startPos {n x : ℕ} (hx : x ∈ Finset.Icc 2 n) :
    x ∈ legalMoves (startPos n) := by
  refine mem_legalMoves.2 ⟨hx, ?_, ?_⟩
  · intro a ha
    simp only [startPos, Finset.insert_empty, Finset.mem_singleton] at ha
    rwa [ha]
  · intro a ha b hb hab
    simp only [startPos, Finset.insert_empty, Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab

/-- Helper: `y ∈ legalMoves p` if `Inv' p`, `y ∈ {2..n}`, and `y` is incomparable with
every element of `p.claimed`. -/
lemma mem_legalMoves_of_incomp {n : ℕ} {p : GamePos n} (hp : Inv' p) {y : ℕ}
    (hyI : y ∈ Finset.Icc 2 n)
    (hinc : ∀ a ∈ p.claimed, ¬ (a ∣ y) ∧ ¬ (y ∣ a)) :
    y ∈ legalMoves p := by
  have hyC : y ∉ p.claimed := fun h => (hinc y h).1 dvd_rfl
  refine mem_legalMoves.2 ⟨hp.1.2 y hyI hyC, Finset.insert_subset hyI hp.1.1.1, ?_⟩
  intro a ha b hb hab hdvd
  rcases Finset.mem_insert.1 ha with rfl | haC
  · rcases Finset.mem_insert.1 hb with rfl | hbC
    · exact absurd rfl hab
    · exact (hinc b hbC).2 hdvd
  · rcases Finset.mem_insert.1 hb with rfl | hbC
    · exact (hinc a haC).1 hdvd
    · exact hp.1.1.2 a haC b hbC hab hdvd

/-- A prime `p > m` is incomparable with every `a` whose prime factors are `≤ m`
(in particular `a ∈ {2, 3, 6, 10, 15}` when `p ≥ 7`). -/
lemma prime_incomp_of_lt {p a : ℕ} (hp : p.Prime) (ha2 : 2 ≤ a) (hpa : ∀ d, d.Prime → d ∣ a → d < p) :
    ¬ (a ∣ p) ∧ ¬ (p ∣ a) := by
  refine ⟨?_, ?_⟩
  · intro hap
    rcases hp.eq_one_or_self_of_dvd a hap with h1 | h2
    · omega
    · exact lt_irrefl p (hpa p hp (h2 ▸ dvd_rfl))
  · intro hpa'
    exact lt_irrefl p (hpa p hp hpa')

lemma prime_ge_7_incomp_6 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ (6 ∣ p) ∧ ¬ (p ∣ 6) :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d ≤ 6 := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_2 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ (2 ∣ p) ∧ ¬ (p ∣ 2) :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d ≤ 2 := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_3 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ (3 ∣ p) ∧ ¬ (p ∣ 3) :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d ≤ 3 := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_10 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ (10 ∣ p) ∧ ¬ (p ∣ 10) :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have hle : d ≤ 10 := Nat.le_of_dvd (by decide) h
    have : d = 2 ∨ d = 5 := by
      have : d ∣ 2 * 5 := h
      rcases hd.dvd_mul.1 this with h2 | h5
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 h2)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h5)
    omega)

lemma prime_ge_7_incomp_15 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ (15 ∣ p) ∧ ¬ (p ∣ 15) :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d = 3 ∨ d = 5 := by
      have : d ∣ 3 * 5 := h
      rcases hd.dvd_mul.1 this with h3 | h5
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h3)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h5)
    omega)

/- ### Proposition 7.1 (Q2 Lower Bound) -/

/-- **Proposition 7.1 (Q2 lower bound)**: for every `n ≥ 36`,
`L(n) ≥ π(n) + ⌊(π(n/3) - π(n/6)) / 2⌋`. -/
theorem prop_7_1 (n : ℕ) (hn : 36 ≤ n) :
    primeCount n + (primeCount (n / 3) - primeCount (n / 6)) / 2 ≤ Erdos872.L n := by
  let B3 : Finset ℕ := (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime
  have hB3_card : B3.card = primeCount (n / 3) - primeCount (n / 6) :=
    band_card_eq_sub (by omega)
  rw [← hB3_card]
  unfold Erdos872.L Erdos872.gameLength
  have h6I : 6 ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨by decide, by omega⟩
  have h6L : 6 ∈ legalMoves (startPos n) := mem_legalMoves_startPos h6I
  have hfuel : 1 ≤ (startPos n).pool.card := Finset.card_pos.2 ⟨6, h6I⟩
  refine le_gameValueAux_prol_of_move h6L hfuel ?_
  let p1 := applyMove (startPos n) 6
  have hp1 : Inv' p1 := inv'_applyMove (inv'_startPos n) h6L
  have hfuel1 : p1.pool.card ≤ (startPos n).pool.card - 1 := by
    simp only [p1, applyMove, startPos]
    rw [Finset.card_erase_of_mem h6I]
  let cfg := cfg32 hn B3 (Finset.Subset.refl _)
  have hsub : cfg.S ⊆ legalMoves p1 := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
    refine mem_legalMoves_of_incomp hp1 (Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩) ?_
    intro a ha
    simp only [p1, applyMove, startPos, Finset.insert_empty, Finset.mem_singleton] at ha
    subst ha
    exact prime_ge_7_incomp_6 hpp h7
  exact race_lower_bound cfg B3.card _ false p1 hfuel1 hp1
    ⟨6, by simp [p1, applyMove], ⟨2, rfl⟩, show (3 : ℕ) ≠ 6 by decide⟩
    ⟨6, by simp [p1, applyMove], ⟨3, rfl⟩, show (2 : ℕ) ≠ 6 by decide⟩
    (raceInv_short_of_subset cfg hsub)

/-- Proposition 7.1 stated directly in terms of Mathlib's `Nat.primeCounting`. -/
theorem prop_7_1_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤
      Erdos872.L n := by
  simpa only [primeCount_eq_primeCounting] using prop_7_1 n hn

/- ### Proposition 8.2 (Q3 Lower Bound) -/

/-- At most one prime `p > √n` can divide a given `x ∈ {2, …, n}`. -/
lemma filter_not_dvd_card_ge {n x : ℕ} (hx : x ∈ Finset.Icc 2 n) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ n < p * p) :
    B.card - 1 ≤ (B.filter (fun p => ¬ p ∣ x)).card := by
  have hdiv_le : (B.filter (fun p => p ∣ x)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro p hp q hq
    by_contra hne
    obtain ⟨hpB, hpx⟩ := Finset.mem_filter.1 hp
    obtain ⟨hqB, hqx⟩ := Finset.mem_filter.1 hq
    have hcop : Nat.Coprime p q := (Nat.coprime_primes (hB p hpB).1 (hB q hqB).1).2 hne
    have hmul : p * q ∣ x := hcop.mul_dvd_of_dvd_of_dvd hpx hqx
    have hle : p * q ≤ n := (Nat.le_of_dvd (by have := (Finset.mem_Icc.1 hx).1; omega) hmul).trans
      (Finset.mem_Icc.1 hx).2
    have hp2 := (hB p hpB).2
    have hq2 := (hB q hqB).2
    rcases le_total p q with h | h <;> nlinarith
  have hsum : (B.filter (fun p => p ∣ x)).card + (B.filter (fun p => ¬ p ∣ x)).card = B.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∣ x)
  omega

/-- **Sharpened Proposition 8.2**: for every `n ≥ 36`,
`L_S(n) ≥ π(n) + ⌊(π(n/5) - π(n/6) - 1) / 2⌋`. -/
theorem prop_8_2_sharp (n : ℕ) (hn : 36 ≤ n) :
    primeCount n + (primeCount (n / 5) - primeCount (n / 6) - 1) / 2 ≤ L_S n := by
  let B3 : Finset ℕ := (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime
  let B5 : Finset ℕ := (Finset.Ioc (n / 6) (n / 5)).filter Nat.Prime
  have hB5_card : B5.card = primeCount (n / 5) - primeCount (n / 6) :=
    band_card_eq_sub (by omega)
  have hB5_sub_B3 : B5 ⊆ B3 := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hpI).1, by
      have := (Finset.mem_Ioc.1 hpI).2; omega⟩, hpp⟩
  have hB5_le_B3 : B5.card ≤ B3.card := Finset.card_le_card hB5_sub_B3
  rw [← hB5_card]
  unfold L_S
  have hpool_pos : 2 ≤ (startPos n).pool.card := by
    simp only [startPos, Nat.card_Icc]
    omega
  obtain ⟨f, hf⟩ : ∃ f, (startPos n).pool.card = f + 1 := ⟨(startPos n).pool.card - 1, by omega⟩
  rw [hf]
  have hne : (legalMoves (startPos n)).Nonempty :=
    ⟨2, mem_legalMoves_startPos (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)⟩
  simp only [gameValueAux, hne, dite_true, Bool.false_eq_true, ite_false]
  refine Finset.le_min' _ _ _ ?_
  intro v hv
  obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.1 hv
  have hxI : x ∈ Finset.Icc 2 n := (mem_legalMoves.1 hxL).1
  have hx2 : 2 ≤ x := (Finset.mem_Icc.1 hxI).1
  have hxn : x ≤ n := (Finset.mem_Icc.1 hxI).2
  let p1 := applyMove (startPos n) x
  have hp1 : Inv' p1 := inv'_applyMove (inv'_startPos n) hxL
  have hp1_card : p1.pool.card = f := by
    have h1 : p1.pool.card = (startPos n).pool.card - 1 := by
      simp only [p1, applyMove]
      exact Finset.card_erase_of_mem hxI
    omega
  -- Exhaustive 4-way case split on Shortener's first move `x`
  by_cases hx2eq : x = 2
  · -- Case 3: x = 2, Prolonger replies 15 and races on B5 with (u, v) = (3, 5)
    subst hx2eq
    have h15I : 15 ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨by decide, by omega⟩
    have h15L : 15 ∈ legalMoves p1 := by
      refine mem_legalMoves_of_incomp hp1 h15I ?_
      intro a ha
      simp only [p1, applyMove, startPos, Finset.insert_empty, Finset.mem_singleton] at ha
      subst ha
      decide
    refine le_gameValueAux_prol_of_move h15L (by omega) ?_
    let p2 := applyMove p1 15
    have hp2 : Inv' p2 := inv'_applyMove hp1 h15L
    have hfuel2 : p2.pool.card ≤ f - 1 := by
      have h15p : 15 ∈ p1.pool := (mem_legalMoves.1 h15L).1
      simp only [p2, applyMove]
      rw [Finset.card_erase_of_mem h15p, hp1_card]
    let cfg := cfg35 hn
    have hsub : cfg.S ⊆ legalMoves p2 := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
      have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
      refine mem_legalMoves_of_incomp hp2 (Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩) ?_
      intro a ha
      simp only [p2, p1, applyMove, startPos, Finset.insert_empty, Finset.mem_insert,
        Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact prime_ge_7_incomp_15 hpp h7
      · exact prime_ge_7_incomp_2 hpp h7
    have hbound := race_lower_bound cfg B5.card (f - 1) false p2 hfuel2 hp2
      ⟨15, by simp [p2, applyMove], ⟨5, rfl⟩, show (3 : ℕ) ≠ 15 by decide⟩
      ⟨15, by simp [p2, applyMove], ⟨3, rfl⟩, show (5 : ℕ) ≠ 15 by decide⟩
      (raceInv_short_of_subset cfg hsub)
    have hmono : (B5.card - 1) / 2 ≤ B5.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    exact (Nat.add_le_add_left hmono _).trans hbound
  · by_cases hx3eq : x = 3
    · -- Case 4: x = 3, Prolonger replies 10 and races on B5 with (u, v) = (5, 2)
      subst hx3eq
      have h10I : 10 ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨by decide, by omega⟩
      have h10L : 10 ∈ legalMoves p1 := by
        refine mem_legalMoves_of_incomp hp1 h10I ?_
        intro a ha
        simp only [p1, applyMove, startPos, Finset.insert_empty, Finset.mem_singleton] at ha
        subst ha
        decide
      refine le_gameValueAux_prol_of_move h10L (by omega) ?_
      let p2 := applyMove p1 10
      have hp2 : Inv' p2 := inv'_applyMove hp1 h10L
      have hfuel2 : p2.pool.card ≤ f - 1 := by
        have h10p : 10 ∈ p1.pool := (mem_legalMoves.1 h10L).1
        simp only [p2, applyMove]
        rw [Finset.card_erase_of_mem h10p, hp1_card]
      let cfg := cfg52 hn
      have hsub : cfg.S ⊆ legalMoves p2 := by
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
        have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
        refine mem_legalMoves_of_incomp hp2 (Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩) ?_
        intro a ha
        simp only [p2, p1, applyMove, startPos, Finset.insert_empty, Finset.mem_insert,
          Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact prime_ge_7_incomp_10 hpp h7
        · exact prime_ge_7_incomp_3 hpp h7
      have hbound := race_lower_bound cfg B5.card (f - 1) false p2 hfuel2 hp2
        ⟨10, by simp [p2, applyMove], ⟨2, rfl⟩, show (5 : ℕ) ≠ 10 by decide⟩
        ⟨10, by simp [p2, applyMove], ⟨5, rfl⟩, show (2 : ℕ) ≠ 10 by decide⟩
        (raceInv_short_of_subset cfg hsub)
      have hmono : (B5.card - 1) / 2 ≤ B5.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
      exact (Nat.add_le_add_left hmono _).trans hbound
    · by_cases h6x : 6 ∣ x
      · -- Case 2: 6 ∣ x; 2 and 3 are already dead, Prolonger moves first on B3!
        have hx6 : 6 ≤ x := Nat.le_of_dvd (by omega) h6x
        let cfg := cfg32 hn B3 (Finset.Subset.refl _)
        have hsub : cfg.S ⊆ legalMoves p1 := by
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
          have hlo := (Finset.mem_Ioc.1 hpI).1
          have h7 : 7 ≤ p := by omega
          refine mem_legalMoves_of_incomp hp1 (Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩) ?_
          intro a ha
          simp only [p1, applyMove, startPos, Finset.insert_empty, Finset.mem_singleton] at ha
          rw [ha]
          refine ⟨?_, ?_⟩
          · intro hxp
            rcases hpp.eq_one_or_self_of_dvd x hxp with h1 | h2
            · omega
            · exact (prime_ge_7_incomp_6 hpp h7).1 (h2 ▸ h6x)
          · intro hpx
            have hcop : Nat.Coprime 6 p := by
              rw [Nat.coprime_comm]
              exact hpp.coprime_iff_not_dvd.2 (prime_ge_7_incomp_6 hpp h7).2
            have h6p : 6 * p ∣ x := hcop.mul_dvd_of_dvd_of_dvd h6x hpx
            have hle : 6 * p ≤ n := (Nat.le_of_dvd (by omega) h6p).trans hxn
            omega
        have hbound := race_lower_bound cfg (B3.card + 1) f true p1 (by omega) hp1
          ⟨x, by simp [p1, applyMove], dvd_trans ⟨2, rfl⟩ h6x, show (3 : ℕ) ≠ x by omega⟩
          ⟨x, by simp [p1, applyMove], dvd_trans ⟨3, rfl⟩ h6x, show (2 : ℕ) ≠ x by omega⟩
          (raceInv_prol_of_subset cfg hsub)
        have hmono : (B5.card - 1) / 2 ≤ (B3.card + 1) / 2 := Nat.div_le_div_right (by omega)
        exact (Nat.add_le_add_left hmono _).trans hbound
      · -- Case 1: x is not comparable with 6; Prolonger replies 6 and races on S = {p ∈ B3 | ¬ p ∣ x}
        have hxNotDvd6 : ¬ x ∣ 6 := by
          intro hd
          have hle : x ≤ 6 := Nat.le_of_dvd (by decide) hd
          rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl
          · exact hx2eq rfl
          · exact hx3eq rfl
          · exact absurd hd (by decide)
          · exact absurd hd (by decide)
          · exact h6x dvd_rfl
        have h6I : 6 ∈ Finset.Icc 2 n := Finset.mem_Icc.2 ⟨by decide, by omega⟩
        have h6L : 6 ∈ legalMoves p1 := by
          refine mem_legalMoves_of_incomp hp1 h6I ?_
          intro a ha
          simp only [p1, applyMove, startPos, Finset.insert_empty, Finset.mem_singleton] at ha
          rw [ha]
          exact ⟨hxNotDvd6, h6x⟩
        refine le_gameValueAux_prol_of_move h6L (by omega) ?_
        let p2 := applyMove p1 6
        have hp2 : Inv' p2 := inv'_applyMove hp1 h6L
        have hfuel2 : p2.pool.card ≤ f - 1 := by
          have h6p : 6 ∈ p1.pool := (mem_legalMoves.1 h6L).1
          simp only [p2, applyMove]
          rw [Finset.card_erase_of_mem h6p, hp1_card]
        let S := B3.filter (fun p => ¬ p ∣ x)
        let cfg := cfg32 hn S (Finset.filter_subset _ _)
        have hS_card : B3.card - 1 ≤ S.card := by
          refine filter_not_dvd_card_ge hxI B3 ?_
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
          have hlo := (Finset.mem_Ioc.1 hpI).1
          have h6 : n < 6 * p := by omega
          exact ⟨hpp, by nlinarith⟩
        have hsub : cfg.S ⊆ legalMoves p2 := by
          intro p hp
          obtain ⟨hpB3, hnpx⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hpB3
          have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
          refine mem_legalMoves_of_incomp hp2 (Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩) ?_
          intro a ha
          simp only [p2, p1, applyMove, startPos, Finset.insert_empty, Finset.mem_insert,
            Finset.mem_singleton] at ha
          rcases ha with ha6 | hax
          · rw [ha6]; exact prime_ge_7_incomp_6 hpp h7
          · rw [hax]
            refine ⟨?_, hnpx⟩
            intro hxp
            rcases hpp.eq_one_or_self_of_dvd x hxp with h1 | h2
            · omega
            · exact hnpx (h2 ▸ dvd_rfl)
        have hbound := race_lower_bound cfg S.card (f - 1) false p2 hfuel2 hp2
          ⟨6, by simp [p2, applyMove], ⟨2, rfl⟩, show (3 : ℕ) ≠ 6 by decide⟩
          ⟨6, by simp [p2, applyMove], ⟨3, rfl⟩, show (2 : ℕ) ≠ 6 by decide⟩
          (raceInv_short_of_subset cfg hsub)
        have hmono : (B5.card - 1) / 2 ≤ S.card / 2 := Nat.div_le_div_right (by omega)
        exact (Nat.add_le_add_left hmono _).trans hbound

/-- **Proposition 8.2 (Q3 lower bound)**: for every `n ≥ 36`,
`L_S(n) ≥ π(n) + ⌊(π(n/5) - π(n/6)) / 2⌋ - 1`. -/
theorem prop_8_2 (n : ℕ) (hn : 36 ≤ n) :
    primeCount n + (primeCount (n / 5) - primeCount (n / 6)) / 2 - 1 ≤ L_S n := by
  have h := prop_8_2_sharp n hn
  omega

/-- Proposition 8.2 stated directly in terms of Mathlib's `Nat.primeCounting`. -/
theorem prop_8_2_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6)) / 2 - 1 ≤
      L_S n := by
  simpa only [primeCount_eq_primeCounting] using prop_8_2 n hn

theorem prop_8_2_sharp_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤
      L_S n := by
  simpa only [primeCount_eq_primeCounting] using prop_8_2_sharp n hn

end

end OMA.Erdos872Q2Q3
