module

public import Erdos872R177.OriginalValue
public import Q2Q3.Upper
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Propositions 7.1 (Q2) and 8.2 (Q3 Lower Bound) for `Erdos872R177.L` and `L_S`

This file proves the finite lower bounds for Erdős Problem 872 Q2 and Q3
directly for `Erdos872R177.L` and `Erdos872R177.Q2Q3.L_S` (using the same
top-prime-power injection as `OMA/PrimeFloor.lean` and the unified `(u, v, S)`
race theorem):

* `prop_7_1` — for `n ≥ 36`,
  `Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤ L n`.
* `prop_8_2_sharp` — for `n ≥ 36`,
  `Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤ L_S n`.
* `prop_8_2` — for `n ≥ 36`,
  `Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6)) / 2 - 1 ≤ L_S n`.
-/

@[expose] public section

namespace Erdos872R177.Q2Q3

open Finset Erdos872R177

noncomputable section

/-! ### Prime counting & top prime power (following `OMA/PrimeFloor.lean`) -/

/-- Number of primes in `{2, …, n}`. -/
def primeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter Nat.Prime).card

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

/-- Primitive (antichain) subset of `{2, …, n}`. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ originalBoard n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/-- The top power `q ^ log_q n` of `q` at most `n` (as in `OMA/PrimeFloor.lean`). -/
def topPow (n q : ℕ) : ℕ := q ^ Nat.log q n

lemma topPow_le {n q : ℕ} (hn : n ≠ 0) : topPow n q ≤ n := Nat.pow_log_le_self q hn

lemma lt_topPow_mul {n q : ℕ} (hq : 1 < q) : n < topPow n q * q := by
  have := Nat.lt_pow_succ_log_self hq n
  rwa [pow_succ] at this

lemma log_pos_of_prime {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) : 0 < Nat.log q n :=
  Nat.log_pos hq.one_lt hqn

lemma prime_dvd_topPow {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) : q ∣ topPow n q :=
  dvd_pow_self q (log_pos_of_prime hq hqn).ne'

lemma prime_dvd_of_comparable {n q a : ℕ} (hq : q.Prime) (hqn : q ≤ n) (ha : 2 ≤ a)
    (h : a ∣ topPow n q ∨ topPow n q ∣ a) : q ∣ a := by
  rcases h with h | h
  · obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hq).1 h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp at ha
    · exact dvd_pow_self q hi.ne'
  · exact (prime_dvd_topPow hq hqn).trans h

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

lemma dvd_prime_mul_prime {q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (ha2 : 2 ≤ a)
    (h : a ∣ q * r) : a = q ∨ a = r ∨ a = q * r := by
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.1 h
  rcases hq.eq_one_or_self_of_dvd d₁ hd₁ with h1 | h1 <;>
    rcases hr.eq_one_or_self_of_dvd d₂ hd₂ with h2 | h2
  · rw [h1, h2] at ha2; omega
  · rw [h1, h2]; exact Or.inr (Or.inl (one_mul r))
  · rw [h1, h2]; exact Or.inl (mul_one q)
  · rw [h1, h2]; exact Or.inr (Or.inr rfl)

/-! ### Unified band configuration & maximal-set counting -/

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

lemma p_le_n {n : ℕ} (cfg : BandConfig n) {p : ℕ} (hp : p ∈ cfg.S) : p ≤ n :=
  (Nat.le_mul_of_pos_left p cfg.hu_prime.pos).trans (cfg.hS_u_le p hp)

lemma comparable_u_mul {n : ℕ} (cfg : BandConfig n) {p a : ℕ} (hp : p ∈ cfg.S)
    (haI : a ∈ originalBoard n) (hcomp : Comparable a (cfg.u * p)) :
    a = cfg.u ∨ a = p ∨ a = cfg.u * p := by
  obtain ⟨ha2, han⟩ := Finset.mem_Icc.1 haI
  rcases hcomp with h | h
  · exact dvd_prime_mul_prime cfg.hu_prime (cfg.hS_prime p hp) ha2 h
  · obtain ⟨k, rfl⟩ := h
    have hgt := cfg.hS_two_u_gt p hp
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
    · simp at ha2
    · exact Or.inr (Or.inr (mul_one _))
    · have : 2 * (cfg.u * p) ≤ cfg.u * p * k := by nlinarith
      exact absurd (this.trans han) (not_le_of_gt hgt)

lemma comparable_v_mul {n : ℕ} (cfg : BandConfig n) {p a : ℕ} (hp : p ∈ cfg.S)
    (haI : a ∈ originalBoard n) (hcomp : Comparable a (cfg.v * p)) :
    a = cfg.v ∨ a = p ∨ a = cfg.v * p ∨ a = 2 * (cfg.v * p) := by
  obtain ⟨ha2, han⟩ := Finset.mem_Icc.1 haI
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
      exact absurd (this.trans han) (not_le_of_gt hgt)

/-- Remaining legal board after claiming `A`. -/
def remBoard (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (originalBoard n).filter fun x => ∀ a ∈ A, ¬ Comparable x a

lemma exists_comparable_of_remBoard_empty {n : ℕ} {A : Finset ℕ}
    (hrem : remBoard n A = ∅) {x : ℕ} (hxI : x ∈ originalBoard n) :
    ∃ a ∈ A, Comparable x a := by
  by_contra hno
  push_neg at hno
  have hmem : x ∈ remBoard n A := Finset.mem_filter.2 ⟨hxI, hno⟩
  simp [hrem] at hmem

lemma u_mul_mem_of_terminal {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : IsPrimitive n A) (hrem : remBoard n A = ∅) (huA : cfg.u ∉ A)
    {p : ℕ} (hp : p ∈ cfg.S \ A) : cfg.u * p ∈ A := by
  obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.1 hp
  have hxI : cfg.u * p ∈ originalBoard n := by
    have hu2 := cfg.hu_prime.two_le
    have hp2 := (cfg.hS_prime p hpS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_u_le p hpS⟩
  obtain ⟨a, haA, hcomp⟩ := exists_comparable_of_remBoard_empty hrem hxI
  rcases cfg.comparable_u_mul hpS (hA.1 haA) hcomp.symm with rfl | rfl | rfl
  · exact absurd haA huA
  · exact absurd haA hpA
  · exact haA

lemma exists_v_extra_of_terminal {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : IsPrimitive n A) (hrem : remBoard n A = ∅) (hvA : cfg.v ∉ A)
    {p : ℕ} (hp : p ∈ cfg.S \ A) :
    ∃ e ∈ A, e = cfg.v * p ∨ e = 2 * (cfg.v * p) := by
  obtain ⟨hpS, hpA⟩ := Finset.mem_sdiff.1 hp
  have hxI : cfg.v * p ∈ originalBoard n := by
    have hv2 := cfg.hv_prime.two_le
    have hp2 := (cfg.hS_prime p hpS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_v_le p hpS⟩
  obtain ⟨a, haA, hcomp⟩ := exists_comparable_of_remBoard_empty hrem hxI
  rcases cfg.comparable_v_mul hpS (hA.1 haA) hcomp.symm with rfl | rfl | rfl | rfl
  · exact absurd haA hvA
  · exact absurd haA hpA
  · exact ⟨_, haA, Or.inl rfl⟩
  · exact ⟨_, haA, Or.inr rfl⟩

/-- **Unified counting theorem**: at any terminal primitive `A` (`remBoard n A = ∅`)
missing `u` and `v`, `|A| ≥ π(n) + |S \ A|`. -/
theorem card_terminal_ge_add_missed {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hA : IsPrimitive n A) (hrem : remBoard n A = ∅) (huA : cfg.u ∉ A) (hvA : cfg.v ∉ A) :
    primeCount n + (cfg.S \ A).card ≤ A.card := by
  classical
  let P : Finset ℕ := (Finset.Icc 2 n).filter Nat.Prime
  have hcomp : ∀ q ∈ P, ∃ a ∈ A, a ∣ topPow n q ∨ topPow n q ∣ a := by
    intro q hq
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.1 hq
    have hqn : q ≤ n := (Finset.mem_Icc.1 hqI).2
    have hn : n ≠ 0 := by have := hqp.two_le; omega
    have hxI : topPow n q ∈ originalBoard n := by
      refine Finset.mem_Icc.2 ⟨?_, topPow_le hn⟩
      exact hqp.two_le.trans (Nat.le_of_dvd (pow_pos hqp.pos _) (prime_dvd_topPow hqp hqn))
    obtain ⟨a, haA, hc⟩ := exists_comparable_of_remBoard_empty hrem hxI
    exact ⟨a, haA, hc.symm⟩
  choose! g hgA hgc using hcomp
  let f : ℕ → ℕ := fun q => if q ∈ cfg.S \ A then cfg.u * q else g q
  have hfA : ∀ q ∈ P, f q ∈ A := by
    intro q hq
    dsimp only [f]
    split_ifs with hqS
    · exact cfg.u_mul_mem_of_terminal hA hrem huA hqS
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
    obtain ⟨hf2, hfn⟩ := Finset.mem_Icc.1 (hA.1 (hfA q (Finset.mem_coe.1 hq)))
    have hrc := hfc r (Finset.mem_coe.1 hr)
    rw [← hqr] at hrc
    exact eq_of_comparable hq'.2 hr'.2 (Finset.mem_Icc.1 hq'.1).2 (Finset.mem_Icc.1 hr'.1).2
      hf2 hfn (hfc q (Finset.mem_coe.1 hq)) hrc
  choose! e heA heEq using fun p (hp : p ∈ cfg.S \ A) =>
    cfg.exists_v_extra_of_terminal hA hrem hvA hp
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
    obtain ⟨hx2, hxn⟩ := Finset.mem_Icc.1 (hA.1 (heA p hpSA))
    have hpc : e p ∣ topPow n p ∨ topPow n p ∣ e p := by
      rw [topPow_eq_self hpp hpn (cfg.hS_sq_gt p hpS)]
      rcases heEq p hpSA with h | h <;> rw [h]
      · exact Or.inr (dvd_mul_left p cfg.v)
      · exact Or.inr ((dvd_mul_left p cfg.v).trans (dvd_mul_left _ 2))
    have hqc : e p ∣ topPow n q ∨ topPow n q ∣ e p := by
      rw [hep, ← hfq]
      exact hfc q hqP
    have hqp : q = p := eq_of_comparable hq'.2 hpp (Finset.mem_Icc.1 hq'.1).2 hpn
      hx2 hxn hqc hpc
    subst hqp
    have hfe : cfg.u * q = e q := by
      have hfval : f q = cfg.u * q := by
        dsimp only [f]
        split_ifs
        rfl
      omega
    rcases heEq q hpSA with h | h
    · rw [h] at hfe
      exact cfg.huv_ne (Nat.eq_of_mul_eq_mul_right hpp.pos hfe)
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

/-! ### `remBoard` transitions & unified race for `originalValue` -/

open BandConfig

lemma remBoard_empty (n : ℕ) : remBoard n ∅ = originalBoard n := by
  ext x
  simp [remBoard]

lemma afterSelect_remBoard (n : ℕ) (A : Finset ℕ) (x : ℕ) :
    afterSelect (remBoard n A) x = remBoard n (insert x A) := by
  ext y
  simp only [afterSelect, remBoard, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨⟨hyI, hA⟩, hyx⟩
    refine ⟨hyI, ?_⟩
    rintro a (rfl | ha)
    · exact fun hc => hyx hc.symm
    · exact hA a ha
  · rintro ⟨hyI, hA⟩
    refine ⟨⟨hyI, fun a ha => hA a (Or.inr ha)⟩, ?_⟩
    exact fun hc => hA x (Or.inl rfl) hc.symm

lemma not_mem_of_mem_remBoard {n : ℕ} {A : Finset ℕ} {x : ℕ} (hx : x ∈ remBoard n A) :
    x ∉ A := by
  intro hxA
  exact (Finset.mem_filter.1 hx).2 x hxA (Or.inl dvd_rfl)

lemma isPrimitive_insert_of_mem_remBoard {n : ℕ} {A : Finset ℕ} (hA : IsPrimitive n A)
    {x : ℕ} (hx : x ∈ remBoard n A) : IsPrimitive n (insert x A) := by
  obtain ⟨hxI, hinc⟩ := Finset.mem_filter.1 hx
  refine ⟨Finset.insert_subset hxI hA.1, ?_⟩
  intro a ha b hb hab hdvd
  rcases Finset.mem_insert.1 ha with rfl | haA
  · rcases Finset.mem_insert.1 hb with rfl | hbA
    · exact absurd rfl hab
    · exact hinc b hbA (Or.inl hdvd)
  · rcases Finset.mem_insert.1 hb with rfl | hbA
    · exact hinc a haA (Or.inr hdvd)
    · exact hA.2 a haA b hbA hab hdvd

lemma not_mem_of_dvd_mem {n : ℕ} {A : Finset ℕ} (hA : IsPrimitive n A)
    {w x : ℕ} (hw : w ∈ A) (hdvd : x ∣ w) (hne : x ≠ w) : x ∉ A :=
  fun hx => hA.2 x hx w hw hne hdvd

def liveS {n : ℕ} (cfg : BandConfig n) (A : Finset ℕ) : Finset ℕ :=
  cfg.S ∩ remBoard n A

def killedS {n : ℕ} (cfg : BandConfig n) (A : Finset ℕ) : Finset ℕ :=
  (cfg.S \ A) \ remBoard n A

lemma remBoard_insert_subset (n : ℕ) (A : Finset ℕ) (x : ℕ) :
    remBoard n (insert x A) ⊆ remBoard n A := by
  rw [← afterSelect_remBoard]
  exact afterSelect_subset _ _

lemma liveS_insert_subset {n : ℕ} (cfg : BandConfig n) (A : Finset ℕ) (x : ℕ) :
    liveS cfg (insert x A) ⊆ liveS cfg A :=
  Finset.inter_subset_inter_left (remBoard_insert_subset n A x)

lemma killedS_subset_insert {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ} {x : ℕ}
    (hx : x ∈ remBoard n A) : killedS cfg A ⊆ killedS cfg (insert x A) := by
  intro q hq
  obtain ⟨hqSA, hqNR⟩ := Finset.mem_sdiff.1 hq
  obtain ⟨hqS, hqNA⟩ := Finset.mem_sdiff.1 hqSA
  refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hqS, ?_⟩,
    fun h => hqNR (remBoard_insert_subset n A x h)⟩
  simp only [Finset.mem_insert, not_or]
  exact ⟨fun hqx => hqNR (hqx ▸ hx), hqNA⟩

lemma liveS_sdiff_subset {n : ℕ} (cfg : BandConfig n) (A : Finset ℕ) (x : ℕ) :
    liveS cfg A \ liveS cfg (insert x A) ⊆
      insert x (killedS cfg (insert x A) \ killedS cfg A) := by
  intro q hq
  obtain ⟨hqLive, hqNotLive'⟩ := Finset.mem_sdiff.1 hq
  obtain ⟨hqS, hqR⟩ := Finset.mem_inter.1 hqLive
  by_cases hqx : q = x
  · exact Finset.mem_insert.2 (Or.inl hqx)
  · refine Finset.mem_insert.2 (Or.inr (Finset.mem_sdiff.2 ⟨?_, ?_⟩))
    · have hqNA : q ∉ A := not_mem_of_mem_remBoard hqR
      have hqNR' : q ∉ remBoard n (insert x A) :=
        fun h => hqNotLive' (Finset.mem_inter.2 ⟨hqS, h⟩)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hqS, ?_⟩, hqNR'⟩
      simp only [Finset.mem_insert, not_or]
      exact ⟨hqx, hqNA⟩
    · intro hcontra
      exact (Finset.mem_sdiff.1 hcontra).2 hqR

lemma liveS_sdiff_subset_of_not_mem {n : ℕ} (cfg : BandConfig n) (A : Finset ℕ)
    {x : ℕ} (hxS : x ∉ cfg.S) :
    liveS cfg A \ liveS cfg (insert x A) ⊆
      killedS cfg (insert x A) \ killedS cfg A := by
  intro q hq
  rcases Finset.mem_insert.1 (liveS_sdiff_subset cfg A x hq) with rfl | h2
  · exact absurd (Finset.mem_inter.1 (Finset.mem_sdiff.1 hq).1).1 hxS
  · exact h2

lemma u_mul_mem_remBoard {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ} (hA : IsPrimitive n A)
    (huA : cfg.u ∉ A) {q : ℕ} (hq : q ∈ liveS cfg A) :
    cfg.u * q ∈ remBoard n A := by
  obtain ⟨hqS, hqR⟩ := Finset.mem_inter.1 hq
  have hqNA : q ∉ A := not_mem_of_mem_remBoard hqR
  have hqinc := (Finset.mem_filter.1 hqR).2
  have huqI : cfg.u * q ∈ originalBoard n := by
    have hu2 := cfg.hu_prime.two_le
    have hq2 := (cfg.hS_prime q hqS).two_le
    exact Finset.mem_Icc.2 ⟨by nlinarith, cfg.hS_u_le q hqS⟩
  refine Finset.mem_filter.2 ⟨huqI, ?_⟩
  intro a ha hc
  rcases cfg.comparable_u_mul hqS (hA.1 ha) hc.symm with h | h | h
  · exact huA (h ▸ ha)
  · exact hqNA (h ▸ ha)
  · exact hqinc a ha (Or.inl (h ▸ dvd_mul_left q cfg.u))

def RaceInv {n : ℕ} (cfg : BandConfig n) (m : ℕ) (who : Player) (A : Finset ℕ) : Prop :=
  match who with
  | Player.prolonger => m ≤ 2 * (killedS cfg A).card + (liveS cfg A).card + 1
  | Player.shortener =>
      ((liveS cfg A).card = 0 ∧ m ≤ 2 * (killedS cfg A).card + 1) ∨
        m ≤ 2 * (killedS cfg A).card + (liveS cfg A).card

/-- **Unified race theorem** for `Erdos872R177.originalValue`. -/
theorem race_lower_bound {n : ℕ} (cfg : BandConfig n) (m : ℕ) :
    ∀ (k : ℕ) (who : Player) (A : Finset ℕ),
      (remBoard n A).card = k → IsPrimitive n A →
      (∃ w ∈ A, cfg.u ∣ w ∧ cfg.u ≠ w) →
      (∃ w ∈ A, cfg.v ∣ w ∧ cfg.v ≠ w) →
      RaceInv cfg m who A →
      primeCount n + m / 2 ≤ A.card + originalValue who (remBoard n A) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro who A hk hA hbu hbv hinv
    obtain ⟨wu, hwu, hdu, hneu⟩ := hbu
    obtain ⟨wv, hwv, hdv, hnev⟩ := hbv
    have hbu' : ∀ x, ∃ w ∈ insert x A, cfg.u ∣ w ∧ cfg.u ≠ w :=
      fun x => ⟨wu, Finset.mem_insert_of_mem hwu, hdu, hneu⟩
    have hbv' : ∀ x, ∃ w ∈ insert x A, cfg.v ∣ w ∧ cfg.v ≠ w :=
      fun x => ⟨wv, Finset.mem_insert_of_mem hwv, hdv, hnev⟩
    by_cases hne : (remBoard n A).Nonempty
    · cases who with
      | prolonger =>
        simp only [RaceInv] at hinv
        have hstep : ∀ x (hx : x ∈ remBoard n A),
            RaceInv cfg m Player.shortener (insert x A) →
            primeCount n + m / 2 ≤ A.card + originalValue Player.prolonger (remBoard n A) := by
          intro x hx hinv'
          have hxNA : x ∉ A := not_mem_of_mem_remBoard hx
          have hlt : (remBoard n (insert x A)).card < k := by
            rw [← hk, ← afterSelect_remBoard]
            exact afterSelect_card_lt _ x hx
          have hrec := ih _ hlt Player.shortener (insert x A) rfl
            (isPrimitive_insert_of_mem_remBoard hA hx) (hbu' x) (hbv' x) hinv'
          rw [Finset.card_insert_of_notMem hxNA, ← afterSelect_remBoard] at hrec
          have hle : 1 + originalValue Player.shortener (afterSelect (remBoard n A) x) ≤
              originalValue Player.prolonger (remBoard n A) := by
            conv_rhs => rw [originalValue.eq_def]
            simp only [dif_pos hne]
            let xx : {y // y ∈ remBoard n A} := ⟨x, hx⟩
            exact Finset.le_sup'
              (fun z : {y // y ∈ remBoard n A} =>
                1 + originalValue Player.shortener (afterSelect (remBoard n A) z.1))
              (show xx ∈ (remBoard n A).attach by simp [xx])
          omega
        by_cases hlive : (liveS cfg A).Nonempty
        · obtain ⟨q, hq⟩ := hlive
          have huA : cfg.u ∉ A := not_mem_of_dvd_mem hA hwu hdu hneu
          have hxR : cfg.u * q ∈ remBoard n A := u_mul_mem_remBoard cfg hA huA hq
          have hnotS : cfg.u * q ∉ cfg.S := by
            intro hmem
            have hqS := (Finset.mem_inter.1 hq).1
            exact (Nat.not_prime_mul cfg.hu_prime.ne_one (cfg.hS_prime q hqS).ne_one)
              (cfg.hS_prime _ hmem)
          have hqNotL' : q ∉ liveS cfg (insert (cfg.u * q) A) := by
            intro hq'
            have hqR' := (Finset.mem_inter.1 hq').2
            exact (Finset.mem_filter.1 hqR').2 (cfg.u * q) (Finset.mem_insert_self _ _)
              (Or.inl (dvd_mul_left q cfg.u))
          have hsubKL := liveS_sdiff_subset_of_not_mem cfg A hnotS
          have hdK_ge1 : 1 ≤ (killedS cfg (insert (cfg.u * q) A) \ killedS cfg A).card :=
            Finset.card_pos.2 ⟨q, hsubKL (Finset.mem_sdiff.2 ⟨hq, hqNotL'⟩)⟩
          have hdL_le_dK : (liveS cfg A \ liveS cfg (insert (cfg.u * q) A)).card ≤
              (killedS cfg (insert (cfg.u * q) A) \ killedS cfg A).card :=
            Finset.card_le_card hsubKL
          have hL_eq : (liveS cfg A \ liveS cfg (insert (cfg.u * q) A)).card +
              (liveS cfg (insert (cfg.u * q) A)).card = (liveS cfg A).card :=
            Finset.card_sdiff_add_card_eq_card (liveS_insert_subset cfg A _)
          have hK_eq : (killedS cfg (insert (cfg.u * q) A) \ killedS cfg A).card +
              (killedS cfg A).card = (killedS cfg (insert (cfg.u * q) A)).card :=
            Finset.card_sdiff_add_card_eq_card (killedS_subset_insert cfg hxR)
          exact hstep _ hxR (Or.inr (by omega))
        · obtain ⟨x, hx⟩ := hne
          have hlive0 : liveS cfg A = ∅ := Finset.not_nonempty_iff_eq_empty.1 hlive
          have hlive0' : liveS cfg (insert x A) = ∅ :=
            Finset.subset_empty.1 ((liveS_insert_subset cfg A x).trans (by rw [hlive0]))
          have hK_le : (killedS cfg A).card ≤ (killedS cfg (insert x A)).card :=
            Finset.card_le_card (killedS_subset_insert cfg hx)
          refine hstep x hx (Or.inl ⟨by simp [hlive0'], ?_⟩)
          simp only [hlive0, Finset.card_empty] at hinv
          omega
      | shortener =>
        simp only [RaceInv] at hinv
        have hinf : ∀ x ∈ (remBoard n A).attach,
            primeCount n + m / 2 ≤ A.card +
              (1 + originalValue Player.prolonger (afterSelect (remBoard n A) x.1)) := by
          intro x _
          have hxR : x.1 ∈ remBoard n A := x.2
          have hxNA : x.1 ∉ A := not_mem_of_mem_remBoard hxR
          have hK_le : (killedS cfg A).card ≤ (killedS cfg (insert x.1 A)).card :=
            Finset.card_le_card (killedS_subset_insert cfg hxR)
          have hL_eq : (liveS cfg A \ liveS cfg (insert x.1 A)).card +
              (liveS cfg (insert x.1 A)).card = (liveS cfg A).card :=
            Finset.card_sdiff_add_card_eq_card (liveS_insert_subset cfg A x.1)
          have hK_eq : (killedS cfg (insert x.1 A) \ killedS cfg A).card +
              (killedS cfg A).card = (killedS cfg (insert x.1 A)).card :=
            Finset.card_sdiff_add_card_eq_card (killedS_subset_insert cfg hxR)
          have hdL : (liveS cfg A \ liveS cfg (insert x.1 A)).card ≤
              (killedS cfg (insert x.1 A) \ killedS cfg A).card + 1 :=
            (Finset.card_le_card (liveS_sdiff_subset cfg A x.1)).trans (Finset.card_insert_le _ _)
          have hinv' : RaceInv cfg m Player.prolonger (insert x.1 A) := by
            simp only [RaceInv]
            rcases hinv with ⟨hl0, hmk⟩ | hml <;> omega
          have hlt : (remBoard n (insert x.1 A)).card < k := by
            rw [← hk, ← afterSelect_remBoard]
            exact afterSelect_card_lt _ x.1 hxR
          have hrec := ih _ hlt Player.prolonger (insert x.1 A) rfl
            (isPrimitive_insert_of_mem_remBoard hA hxR) (hbu' x.1) (hbv' x.1) hinv'
          rw [Finset.card_insert_of_notMem hxNA, ← afterSelect_remBoard] at hrec
          omega
        conv_rhs => rw [originalValue.eq_def]
        simp only [dif_pos hne]
        have hmin : primeCount n + m / 2 - A.card ≤
            (remBoard n A).attach.inf' hne.attach
              (fun z => 1 + originalValue Player.prolonger (afterSelect (remBoard n A) z.1)) := by
          apply Finset.le_inf'
          intro z hz
          have := hinf z hz
          omega
        exact Nat.sub_le_iff_le_add'.1 hmin
    · have hrem : remBoard n A = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have hlive0 : (liveS cfg A).card = 0 := by simp [liveS, hrem]
      have hm : m ≤ 2 * (killedS cfg A).card + 1 := by
        cases who
        · simp only [RaceInv, hlive0] at hinv; omega
        · simp only [RaceInv, hlive0] at hinv
          rcases hinv with ⟨-, h1⟩ | h1 <;> omega
      have hk_le : m / 2 ≤ (cfg.S \ A).card := by
        have hsub : (killedS cfg A).card ≤ (cfg.S \ A).card :=
          Finset.card_le_card Finset.sdiff_subset
        omega
      have hcnt := cfg.card_terminal_ge_add_missed hA hrem
        (not_mem_of_dvd_mem hA hwu hdu hneu)
        (not_mem_of_dvd_mem hA hwv hdv hnev)
      have hzero : originalValue who (remBoard n A) = 0 := by
        rw [hrem, originalValue.eq_def]
        simp
      rw [hzero]
      omega

/-! ### Band instances and Propositions 7.1 & 8.2 -/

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

lemma prime_incomp_of_lt {p a : ℕ} (hp : p.Prime) (ha2 : 2 ≤ a)
    (hpa : ∀ d, d.Prime → d ∣ a → d < p) : ¬ Comparable p a := by
  rintro (hpa' | hap)
  · exact lt_irrefl p (hpa p hp hpa')
  · rcases hp.eq_one_or_self_of_dvd a hap with h1 | h2
    · omega
    · exact lt_irrefl p (hpa p hp (h2 ▸ dvd_rfl))

lemma prime_ge_7_incomp_6 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ Comparable p 6 :=
  prime_incomp_of_lt hp (by decide) (fun d _ h => by have := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_2 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ Comparable p 2 :=
  prime_incomp_of_lt hp (by decide) (fun d _ h => by have := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_3 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ Comparable p 3 :=
  prime_incomp_of_lt hp (by decide) (fun d _ h => by have := Nat.le_of_dvd (by decide) h; omega)

lemma prime_ge_7_incomp_10 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ Comparable p 10 :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d ∣ 2 * 5 := h
    rcases hd.dvd_mul.1 this with h2 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h5; omega)

lemma prime_ge_7_incomp_15 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : ¬ Comparable p 15 :=
  prime_incomp_of_lt hp (by decide) (fun d hd h => by
    have : d ∣ 3 * 5 := h
    rcases hd.dvd_mul.1 this with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h3; omega
    · have := (Nat.prime_dvd_prime_iff_eq hd (by decide)).1 h5; omega)

lemma raceInv_short_of_subset {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hsub : cfg.S ⊆ remBoard n A) : RaceInv cfg cfg.S.card Player.shortener A := by
  have hlive : liveS cfg A = cfg.S := Finset.inter_eq_left.2 hsub
  simp only [RaceInv, hlive]
  exact Or.inr (by omega)

lemma raceInv_prol_of_subset {n : ℕ} (cfg : BandConfig n) {A : Finset ℕ}
    (hsub : cfg.S ⊆ remBoard n A) : RaceInv cfg (cfg.S.card + 1) Player.prolonger A := by
  have hlive : liveS cfg A = cfg.S := Finset.inter_eq_left.2 hsub
  simp only [RaceInv, hlive]
  omega

lemma le_originalValue_prol_of_move {n : ℕ} {A : Finset ℕ} {x k : ℕ}
    (hx : x ∈ remBoard n A)
    (hk : k ≤ (insert x A).card + originalValue Player.shortener (remBoard n (insert x A))) :
    k ≤ A.card + originalValue Player.prolonger (remBoard n A) := by
  have hxNA : x ∉ A := not_mem_of_mem_remBoard hx
  have hne : (remBoard n A).Nonempty := ⟨x, hx⟩
  rw [Finset.card_insert_of_notMem hxNA, ← afterSelect_remBoard] at hk
  have hle : 1 + originalValue Player.shortener (afterSelect (remBoard n A) x) ≤
      originalValue Player.prolonger (remBoard n A) := by
    conv_rhs => rw [originalValue.eq_def]
    simp only [dif_pos hne]
    let xx : {y // y ∈ remBoard n A} := ⟨x, hx⟩
    exact Finset.le_sup'
      (fun z : {y // y ∈ remBoard n A} =>
        1 + originalValue Player.shortener (afterSelect (remBoard n A) z.1))
      (show xx ∈ (remBoard n A).attach by simp [xx])
  omega

/-- **Proposition 7.1 (Q2 lower bound)** for `Erdos872R177.L`:
for `n ≥ 36`, `L(n) ≥ π(n) + ⌊(π(n/3) - π(n/6)) / 2⌋`. -/
theorem prop_7_1 (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤ L n := by
  simp only [← primeCount_eq_primeCounting]
  let B3 : Finset ℕ := (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime
  have hB3_card : B3.card = primeCount (n / 3) - primeCount (n / 6) :=
    band_card_eq_sub (by omega)
  rw [← hB3_card]
  have h6R : 6 ∈ remBoard n ∅ := by
    rw [remBoard_empty]
    exact Finset.mem_Icc.2 ⟨by decide, by omega⟩
  have hL : L n = (∅ : Finset ℕ).card + originalValue Player.prolonger (remBoard n ∅) := by
    simp [L, remBoard_empty]
  rw [hL]
  refine le_originalValue_prol_of_move h6R ?_
  have hprim1 : IsPrimitive n {6} :=
    isPrimitive_insert_of_mem_remBoard ⟨Finset.empty_subset _, fun _ ha => by simp at ha⟩ h6R
  let cfg := cfg32 hn B3 (Finset.Subset.refl _)
  have hsub : cfg.S ⊆ remBoard n {6} := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩, ?_⟩
    intro a ha
    rw [Finset.mem_singleton.1 ha]
    exact prime_ge_7_incomp_6 hpp h7
  exact race_lower_bound cfg B3.card _ Player.shortener {6} rfl hprim1
    ⟨6, Finset.mem_singleton_self _, ⟨2, rfl⟩, show (3 : ℕ) ≠ 6 by decide⟩
    ⟨6, Finset.mem_singleton_self _, ⟨3, rfl⟩, show (2 : ℕ) ≠ 6 by decide⟩
    (raceInv_short_of_subset cfg hsub)

lemma filter_not_dvd_card_ge {n x : ℕ} (hx : x ∈ originalBoard n) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ n < p * p) :
    B.card - 1 ≤ (B.filter (fun p => ¬ p ∣ x)).card := by
  obtain ⟨hx2, hxn⟩ := Finset.mem_Icc.1 hx
  have hdiv_le : (B.filter (fun p => p ∣ x)).card ≤ 1 := by
    refine Finset.card_le_one.2 ?_
    intro p hp q hq
    by_contra hne
    obtain ⟨hpB, hpx⟩ := Finset.mem_filter.1 hp
    obtain ⟨hqB, hqx⟩ := Finset.mem_filter.1 hq
    have hcop : Nat.Coprime p q := (Nat.coprime_primes (hB p hpB).1 (hB q hqB).1).2 hne
    have hmul : p * q ∣ x := hcop.mul_dvd_of_dvd_of_dvd hpx hqx
    have hle : p * q ≤ n := (Nat.le_of_dvd (by omega) hmul).trans hxn
    have hp2 := (hB p hpB).2
    have hq2 := (hB q hqB).2
    rcases le_total p q with h | h <;> nlinarith
  have hsum : (B.filter (fun p => p ∣ x)).card + (B.filter (fun p => ¬ p ∣ x)).card = B.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∣ x)
  omega

/-- **Sharpened Proposition 8.2** for `Erdos872R177.Q2Q3.L_S`:
for `n ≥ 36`, `L_S(n) ≥ π(n) + ⌊(π(n/5) - π(n/6) - 1) / 2⌋`. -/
theorem prop_8_2_sharp (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤
      L_S n := by
  simp only [← primeCount_eq_primeCounting]
  let B3 : Finset ℕ := (Finset.Ioc (n / 6) (n / 3)).filter Nat.Prime
  let B5 : Finset ℕ := (Finset.Ioc (n / 6) (n / 5)).filter Nat.Prime
  have hB5_card : B5.card = primeCount (n / 5) - primeCount (n / 6) :=
    band_card_eq_sub (by omega)
  have hB5_le_B3 : B5.card ≤ B3.card := by
    refine Finset.card_le_card ?_
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨(Finset.mem_Ioc.1 hpI).1, by
      have := (Finset.mem_Ioc.1 hpI).2; omega⟩, hpp⟩
  rw [← hB5_card]
  have hne : (originalBoard n).Nonempty := ⟨2, Finset.mem_Icc.2 ⟨le_rfl, show 2 ≤ n by omega⟩⟩
  unfold L_S
  rw [originalValue.eq_def]
  simp only [dif_pos hne]
  apply Finset.le_inf'
  rintro ⟨x0, hx0⟩ _
  dsimp only
  suffices hmain : ∀ x : ℕ, x ∈ Finset.Icc 2 n →
      primeCount n + (B5.card - 1) / 2 ≤
        1 + originalValue Player.prolonger (afterSelect (originalBoard n) x) by
    exact hmain x0 hx0
  intro x hxI
  obtain ⟨hx2, hxn⟩ := Finset.mem_Icc.1 hxI
  have hxR : x ∈ remBoard n ∅ := by rw [remBoard_empty]; exact hxI
  have hprim1 : IsPrimitive n {x} :=
    isPrimitive_insert_of_mem_remBoard ⟨Finset.empty_subset _, fun _ ha => by simp at ha⟩ hxR
  have hgoal_eq : 1 + originalValue Player.prolonger (afterSelect (originalBoard n) x) =
      ({x} : Finset ℕ).card + originalValue Player.prolonger (remBoard n {x}) := by
    rw [Finset.card_singleton, ← remBoard_empty, afterSelect_remBoard]
    rfl
  rw [hgoal_eq]
  by_cases hx2eq : x = 2
  · subst hx2eq
    have h15R : 15 ∈ remBoard n {2} := by
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by decide, by omega⟩, ?_⟩
      intro a ha
      rw [Finset.mem_singleton.1 ha]
      decide
    refine le_originalValue_prol_of_move h15R ?_
    let A2 : Finset ℕ := insert 15 {2}
    have hprim2 : IsPrimitive n A2 := isPrimitive_insert_of_mem_remBoard hprim1 h15R
    let cfg := cfg35 hn
    have hsub : cfg.S ⊆ remBoard n A2 := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
      have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩, ?_⟩
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha'
      · exact prime_ge_7_incomp_15 hpp h7
      · rw [Finset.mem_singleton.1 ha']; exact prime_ge_7_incomp_2 hpp h7
    have hbound := race_lower_bound cfg B5.card _ Player.shortener A2 rfl hprim2
      ⟨15, Finset.mem_insert_self _ _, ⟨5, rfl⟩, show (3 : ℕ) ≠ 15 by decide⟩
      ⟨15, Finset.mem_insert_self _ _, ⟨3, rfl⟩, show (5 : ℕ) ≠ 15 by decide⟩
      (raceInv_short_of_subset cfg hsub)
    have hmono : (B5.card - 1) / 2 ≤ B5.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    exact (Nat.add_le_add_left hmono _).trans hbound
  · by_cases hx3eq : x = 3
    · subst hx3eq
      have h10R : 10 ∈ remBoard n {3} := by
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by decide, by omega⟩, ?_⟩
        intro a ha
        rw [Finset.mem_singleton.1 ha]
        decide
      refine le_originalValue_prol_of_move h10R ?_
      let A2 : Finset ℕ := insert 10 {3}
      have hprim2 : IsPrimitive n A2 := isPrimitive_insert_of_mem_remBoard hprim1 h10R
      let cfg := cfg52 hn
      have hsub : cfg.S ⊆ remBoard n A2 := by
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
        have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩, ?_⟩
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · exact prime_ge_7_incomp_10 hpp h7
        · rw [Finset.mem_singleton.1 ha']; exact prime_ge_7_incomp_3 hpp h7
      have hbound := race_lower_bound cfg B5.card _ Player.shortener A2 rfl hprim2
        ⟨10, Finset.mem_insert_self _ _, ⟨2, rfl⟩, show (5 : ℕ) ≠ 10 by decide⟩
        ⟨10, Finset.mem_insert_self _ _, ⟨5, rfl⟩, show (2 : ℕ) ≠ 10 by decide⟩
        (raceInv_short_of_subset cfg hsub)
      have hmono : (B5.card - 1) / 2 ≤ B5.card / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
      exact (Nat.add_le_add_left hmono _).trans hbound
    · by_cases h6x : 6 ∣ x
      · have hx6 : 6 ≤ x := Nat.le_of_dvd (by omega) h6x
        let cfg := cfg32 hn B3 (Finset.Subset.refl _)
        have hsub : cfg.S ⊆ remBoard n {x} := by
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
          have hlo := (Finset.mem_Ioc.1 hpI).1
          have h7 : 7 ≤ p := by omega
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩, ?_⟩
          intro a ha
          rw [Finset.mem_singleton.1 ha]
          rintro (hpx | hxp)
          · have hcop : Nat.Coprime 6 p := by
              rw [Nat.coprime_comm]
              exact hpp.coprime_iff_not_dvd.2 (fun h => prime_ge_7_incomp_6 hpp h7 (Or.inl h))
            have h6p : 6 * p ∣ x := hcop.mul_dvd_of_dvd_of_dvd h6x hpx
            have hle : 6 * p ≤ n := (Nat.le_of_dvd (by omega) h6p).trans hxn
            omega
          · rcases hpp.eq_one_or_self_of_dvd x hxp with h1 | h2
            · omega
            · exact prime_ge_7_incomp_6 hpp h7 (Or.inr (h2 ▸ h6x))
        have hbound := race_lower_bound cfg (B3.card + 1) _ Player.prolonger {x} rfl hprim1
          ⟨x, Finset.mem_singleton_self _, dvd_trans ⟨2, rfl⟩ h6x, show (3 : ℕ) ≠ x by omega⟩
          ⟨x, Finset.mem_singleton_self _, dvd_trans ⟨3, rfl⟩ h6x, show (2 : ℕ) ≠ x by omega⟩
          (raceInv_prol_of_subset cfg hsub)
        have hmono : (B5.card - 1) / 2 ≤ (B3.card + 1) / 2 := Nat.div_le_div_right (by omega)
        exact (Nat.add_le_add_left hmono _).trans hbound
      · have hxNotDvd6 : ¬ x ∣ 6 := by
          intro hd
          have hle : x ≤ 6 := Nat.le_of_dvd (by decide) hd
          rcases (show x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 by omega) with
            h | h | h | h | h
          · exact hx2eq h
          · exact hx3eq h
          · rw [h] at hd; exact absurd hd (by decide)
          · rw [h] at hd; exact absurd hd (by decide)
          · rw [h] at h6x; exact h6x dvd_rfl
        have h6R : 6 ∈ remBoard n {x} := by
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by decide, by omega⟩, ?_⟩
          intro a ha
          rw [Finset.mem_singleton.1 ha]
          rintro (h | h)
          · exact h6x h
          · exact hxNotDvd6 h
        refine le_originalValue_prol_of_move h6R ?_
        let A2 : Finset ℕ := insert 6 {x}
        have hprim2 : IsPrimitive n A2 := isPrimitive_insert_of_mem_remBoard hprim1 h6R
        let S := B3.filter (fun p => ¬ p ∣ x)
        let cfg := cfg32 hn S (Finset.filter_subset _ _)
        have hS_card : B3.card - 1 ≤ S.card := by
          refine filter_not_dvd_card_ge hxI B3 ?_
          intro p hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
          have hlo := (Finset.mem_Ioc.1 hpI).1
          have h6 : n < 6 * p := by omega
          exact ⟨hpp, by nlinarith⟩
        have hsub : cfg.S ⊆ remBoard n A2 := by
          intro p hp
          obtain ⟨hpB3, hnpx⟩ := Finset.mem_filter.1 hp
          obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hpB3
          have h7 : 7 ≤ p := by have := (Finset.mem_Ioc.1 hpI).1; omega
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpp.two_le, cfg.p_le_n hp⟩, ?_⟩
          intro a ha
          rcases Finset.mem_insert.1 ha with rfl | ha'
          · exact prime_ge_7_incomp_6 hpp h7
          · rw [Finset.mem_singleton.1 ha']
            rintro (hpx | hxp)
            · exact hnpx hpx
            · rcases hpp.eq_one_or_self_of_dvd x hxp with h1 | h2
              · omega
              · exact hnpx (h2 ▸ dvd_rfl)
        have hbound := race_lower_bound cfg S.card _ Player.shortener A2 rfl hprim2
          ⟨6, Finset.mem_insert_self _ _, ⟨2, rfl⟩, show (3 : ℕ) ≠ 6 by decide⟩
          ⟨6, Finset.mem_insert_self _ _, ⟨3, rfl⟩, show (2 : ℕ) ≠ 6 by decide⟩
          (raceInv_short_of_subset cfg hsub)
        have hmono : (B5.card - 1) / 2 ≤ S.card / 2 := Nat.div_le_div_right (by omega)
        exact (Nat.add_le_add_left hmono _).trans hbound

/-- **Proposition 8.2 (Q3)** for `Erdos872R177.Q2Q3.L_S`:
for `n ≥ 36`, `L_S(n) ≥ π(n) + ⌊(π(n/5) - π(n/6)) / 2⌋ - 1`. -/
theorem prop_8_2 (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6)) / 2 - 1 ≤
      L_S n := by
  have h := prop_8_2_sharp n hn
  omega

end

end Erdos872R177.Q2Q3
