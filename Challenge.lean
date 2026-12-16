/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Lattice.Nat
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Challenge: Quantitative Bounds for Erdős Problem 872

The primitive-set saturation game on $\{2, \dots, n\}$ (`IsPrimitive`, `GamePos`, `legalMoves`,
`applyMove`, `startPos`, `gameValueAux`, `gameLength`, `L`) is copied verbatim from
`FormalConjectures/ErdosProblems/872.lean` in `google-deepmind/formal-conjectures`, together
with the Shortener-first minimax value `L_S` and the iterated-logarithm index `logStar`.

The four target theorems are:
1. `erdos_872.variants.prolonger_band_lower` (Proposition 7.1):
   $L(n) \ge \pi(n) + \lfloor (\pi(n/3) - \pi(n/6)) / 2 \rfloor$ for all $n \ge 36$.
2. `erdos_872.variants.shortener_band_lower` (sharpened Proposition 8.2):
   $L_S(n) \ge \pi(n) + \lfloor (\pi(n/5) - \pi(n/6) - 1) / 2 \rfloor$ for all $n \ge 36$.
3. `erdos_872.variants.prolonger_tower_upper` (Theorem A for $L$):
   $L(n) \le 2n / 2^{\lfloor \log^* n / 4 \rfloor}$ for all $n$ with $\log^* n \ge 16$.
4. `erdos_872.variants.shortener_tower_upper` (Theorem A for $L_S - 1$):
   $L_S(n) - 1 \le 2n / 2^{\lfloor \log^* n / 4 \rfloor}$ for all $n$ with $\log^* n \ge 16$.
-/

@[expose] public section

namespace Erdos872

noncomputable section

/-- A primitive subset of $\{2, \dots, n\}$ is a set in which no element divides another.
The quantified divisibility condition is one-sided because the variables range over all ordered
pairs of distinct elements. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/-- A game position consists of the already claimed set and the still unclaimed pool. -/
structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

/-- The legal moves from a position: unclaimed elements whose insertion preserves primitiveness. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- Apply a move by claiming `x` and removing it from the unclaimed pool. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- The empty starting position on $\{2, \dots, n\}$. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Auxiliary finite minimax recursion with an explicit fuel bound.

At a Prolonger turn (`turn = true`) the recursion takes the maximum over legal moves; at a
Shortener turn (`turn = false`) it takes the minimum. -/
def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

/-- The minimax value of the primitive-set saturation game from `p`, with Prolonger to move. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- The Erdős primitive-set game length on $\{2, \dots, n\}$. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

/-- The Erdős primitive-set game length on $\{2, \dots, n\}$ when Shortener moves first. -/
def L_S (n : ℕ) : ℕ := gameValueAux (startPos n).pool.card false (startPos n)

/-- The exponential tower $E_0 = 1$, $E_{k+1} = e^{E_k}$. -/
def towerE : ℕ → ℝ
  | 0 => 1
  | k + 1 => Real.exp (towerE k)

/-- The iterated-logarithm index $\log^* n$: the least $k \in \mathbb{N}$ such that
$n \le E_k$. -/
def logStar (n : ℕ) : ℕ := sInf {k : ℕ | (n : ℝ) ≤ towerE k}

/-- Prolonger-first prime-band lower bound (Proposition 7.1): for every $n \ge 36$,
$$L(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/3) - \pi(n/6)}{2} \right\rfloor.$$ -/
theorem erdos_872.variants.prolonger_band_lower :
    ∀ n ≥ 36,
      Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤ L n := by
  sorry

/-- Shortener-first prime-band lower bound (sharpened Proposition 8.2): for every $n \ge 36$,
$$L_S(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/5) - \pi(n/6) - 1}{2} \right\rfloor.$$ -/
theorem erdos_872.variants.shortener_band_lower :
    ∀ n ≥ 36,
      Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤
        L_S n := by
  sorry

/-- Effective upper bound for the Prolonger-first game length (Theorem A): for every $n$ with
$\log^* n \ge 16$,
$$L(n) \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$ -/
theorem erdos_872.variants.prolonger_tower_upper :
    ∀ n, 16 ≤ logStar n → (L n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4) := by
  sorry

/-- Effective upper bound for the Shortener-first game length (Proposition 8.1 + Theorem A):
for every $n$ with $\log^* n \ge 16$,
$$L_S(n) - 1 \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$ -/
theorem erdos_872.variants.shortener_tower_upper :
    ∀ n, 16 ≤ logStar n → (L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (logStar n / 4) := by
  sorry

end

end Erdos872
