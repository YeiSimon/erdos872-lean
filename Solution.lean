module

public import Q2Q3.FC872Port
public import Q2Q3.FCBridge
public import Q2Q3.Lower
public import ThmA.Final

/-!
# Solution: Quantitative Bounds for Erdős Problem 872

Proves all four challenge theorems in `Challenge.lean` using the formalizations in `ThmA` and
`Q2Q3` together with the minimax equivalence bridge `Q2Q3.FCBridge`.
-/

@[expose] public section

namespace Erdos872

noncomputable section

lemma towerE_eq_thmA : ∀ k : ℕ, towerE k = Erdos872R177.ThmA.towerE k
  | 0 => rfl
  | k + 1 => congrArg Real.exp (towerE_eq_thmA k)

lemma logStar_eq_thmA (n : ℕ) : logStar n = Erdos872R177.ThmA.logStar n := by
  unfold logStar Erdos872R177.ThmA.logStar
  congr 1
  ext k
  simp [towerE_eq_thmA]

/-- Prolonger-first prime-band lower bound (Proposition 7.1): for every $n \ge 36$,
$$L(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/3) - \pi(n/6)}{2} \right\rfloor.$$ -/
theorem erdos_872.variants.prolonger_band_lower :
    ∀ n ≥ 36,
      Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤ L n := by
  intro n hn
  rw [Erdos872R177.Q2Q3.FCBridge.fc_L_eq_r177_L]
  exact Erdos872R177.Q2Q3.prop_7_1 n hn

/-- Shortener-first prime-band lower bound (sharpened Proposition 8.2): for every $n \ge 36$,
$$L_S(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/5) - \pi(n/6) - 1}{2} \right\rfloor.$$ -/
theorem erdos_872.variants.shortener_band_lower :
    ∀ n ≥ 36,
      Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤
        L_S n := by
  intro n hn
  rw [Erdos872R177.Q2Q3.FCBridge.fc_L_S_eq_r177_L_S]
  exact Erdos872R177.Q2Q3.prop_8_2_sharp n hn

/-- Effective upper bound for the Prolonger-first game length (Theorem A): for every $n$ with
$\log^* n \ge 16$,
$$L(n) \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$ -/
theorem erdos_872.variants.prolonger_tower_upper :
    ∀ n, 16 ≤ logStar n → (L n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4) := by
  intro n hk
  rw [logStar_eq_thmA] at hk ⊢
  exact Erdos872R177.Q2Q3.FCBridge.fc_L_le_tower n hk

/-- Effective upper bound for the Shortener-first game length (Proposition 8.1 + Theorem A):
for every $n$ with $\log^* n \ge 16$,
$$L_S(n) - 1 \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$ -/
theorem erdos_872.variants.shortener_tower_upper :
    ∀ n, 16 ≤ logStar n → (L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (logStar n / 4) := by
  intro n hk
  rw [logStar_eq_thmA] at hk ⊢
  exact Erdos872R177.Q2Q3.FCBridge.fc_L_S_sub_one_le_tower n hk

end

end Erdos872
