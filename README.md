# Erdős Problem 872 — Effective Rate and Q2/Q3 Bounds in Lean 4

Lean 4 formalizations and exact numeric checks for **Erdős Problem 872** (the divisor-antichain / primitive-set saturation game on $\{2, \dots, n\}$).

## The Game

Two players, **Prolonger** (maximizing game length) and **Shortener** (minimizing game length), alternately select numbers from $\{2, \dots, n\}$ such that the chosen set remains *primitive* (no chosen number divides another). The game ends when no legal move remains.

- $L(n)$: minimax game length with **Prolonger** moving first.
- $L_S(n)$: minimax game length with **Shortener** moving first.
- $\pi(n)$: number of primes $\le n$ (`Nat.primeCounting n`).
- $\log^* n$: least $k \in \mathbb{N}$ such that $n \le E_k$, where $E_0 = 1$ and $E_{k+1} = e^{E_k}$ (`Erdos872R177.ThmA.logStar`).

Building on Om Buddhdev's Lean-verified proof that $L(n) = o(n)$ ([`xa8zz/erdos-harness`](https://github.com/xa8zz/erdos-harness)) and the problem definitions in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), this repository formalizes four quantitative results with **0 `sorry`**, **0 `native_decide`**, and **only the three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem A (effective upper bound for $L(n) = o(n)$):** For every $n$ with $\log^* n \ge 16$,
   $$L(n) \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$
   Every constant and threshold is explicit (replacing asymptotic `∀ᶠ` bounds with an explicit Mertens inequality $\sum_{p \le x} 1/p \le \log\log x + 3.37$, explicit Rankin tail at $q = 3/2$, and an explicit tower recursion).

2. **Proposition 7.1 (Q2 lower bound):** For every $n \ge 36$,
   $$L(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/3) - \pi(n/6)}{2} \right\rfloor \quad \left(= \left(1 + \frac{1}{12} - o(1)\right)\frac{n}{\log n}\right).$$
   Formalized on both `Erdos872R177.L` and `FormalConjectures`' `Erdos872.L`.

3. **Proposition 8.1 (Q3 upper bound & Theorem A for $L_S(n) - 1$):** For every $n \in \mathbb{N}$ (in particular $n \ge 3$),
   $$L_S(n) \le 1 + V_1(n),$$
   where $V_1(n)$ is the one-opening robust game value of `Erdos872R177`. Consequently, for $\log^* n \ge 16$,
   $$L_S(n) - 1 \le \frac{2n}{2^{\lfloor \log^* n / 4 \rfloor}}.$$

4. **Proposition 8.2 (Q3 lower bound):** For every $n \ge 36$,
   $$L_S(n) \ge \pi(n) + \left\lfloor \frac{\pi(n/5) - \pi(n/6) - 1}{2} \right\rfloor \ge \pi(n) + \left\lfloor \frac{\pi(n/5) - \pi(n/6)}{2} \right\rfloor - 1 \quad \left(= \left(1 + \frac{1}{60} - o(1)\right)\frac{n}{\log n}\right).$$
   Formalized on both `Erdos872R177.Q2Q3.L_S` and `FormalConjectures`' Shortener-first minimax value.

5. **Prime floor (`formal_conjectures/OMA/PrimeFloor.lean`):** For every $n$, $\pi(n) \le L(n)$, $\pi(n) \le L_S(n)$, and `Erdos872.erdos_872.variants.prime_question` holds (implementing the top-prime-power injection argument of `old-bielefelder` / Elsakhawy [El23]).

---

## Exact Lean Theorem Statements

### Root package (`ThmA/` and `Q2Q3/`, Lean `v4.28.0`)

```lean
-- ThmA/Final.lean
theorem Erdos872R177.ThmA.L_le_tower (n : ℕ) (hk : 16 ≤ logStar n) :
    (L n : ℝ) ≤ 2 * n / 2 ^ (logStar n / 4)

-- Q2Q3/Upper.lean
theorem Erdos872R177.Q2Q3.L_S_le_one_add_V_one (n : ℕ) :
    L_S n ≤ 1 + V 1 n

theorem Erdos872R177.Q2Q3.prop_8_1 (n : ℕ) (_hn : 3 ≤ n) :
    L_S n ≤ 1 + V 1 n

theorem Erdos872R177.Q2Q3.V_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (V 1 n : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)

theorem Erdos872R177.Q2Q3.L_S_sub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)

theorem Erdos872R177.Q2Q3.L_S_natSub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    ((L_S n - 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)

-- Q2Q3/Lower.lean
theorem Erdos872R177.Q2Q3.prop_7_1 (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤ L n

theorem Erdos872R177.Q2Q3.prop_8_2_sharp (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤ L_S n

theorem Erdos872R177.Q2Q3.prop_8_2 (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6)) / 2 - 1 ≤ L_S n

-- Q2Q3/FCBridge.lean (equivalence with FormalConjectures' fuelled minimax definitions)
theorem Erdos872R177.Q2Q3.FCBridge.fc_L_eq_r177_L (n : ℕ) :
    Erdos872.L n = Erdos872R177.L n

theorem Erdos872R177.Q2Q3.FCBridge.fc_L_S_eq_r177_L_S (n : ℕ) :
    Erdos872.L_S n = Erdos872R177.Q2Q3.L_S n

theorem Erdos872R177.Q2Q3.FCBridge.fc_L_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (Erdos872.L n : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)

theorem Erdos872R177.Q2Q3.FCBridge.fc_L_S_le_one_add_V_one (n : ℕ) :
    Erdos872.L_S n ≤ 1 + V 1 n

theorem Erdos872R177.Q2Q3.FCBridge.fc_L_S_sub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    (Erdos872.L_S n : ℝ) - 1 ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)

theorem Erdos872R177.Q2Q3.FCBridge.fc_L_S_natSub_one_le_tower (n : ℕ) (hk : 16 ≤ ThmA.logStar n) :
    ((Erdos872.L_S n - 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ (ThmA.logStar n / 4)
```

### `formal_conjectures/` subpackage (`OMA/`, Lean `v4.33.1`)

```lean
-- formal_conjectures/OMA/PrimeFloor.lean
theorem OMA.Erdos872PrimeFloor.primeCount_le_L (n : ℕ) :
    ((Finset.Icc 2 n).filter Nat.Prime).card ≤ Erdos872.L n

theorem OMA.Erdos872PrimeFloor.primeCount_le_shortenerFirst (n : ℕ) :
    ((Finset.Icc 2 n).filter Nat.Prime).card ≤
      Erdos872.gameValueAux (Erdos872.startPos n).pool.card false (Erdos872.startPos n)

theorem OMA.Erdos872PrimeFloor.prime_question_holds :
    type_of% @Erdos872.erdos_872.variants.prime_question

-- formal_conjectures/OMA/Q2Q3Lower.lean
theorem OMA.Erdos872Q2Q3.prop_7_1_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 3) - Nat.primeCounting (n / 6)) / 2 ≤
      Erdos872.L n

theorem OMA.Erdos872Q2Q3.prop_8_2_sharp_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6) - 1) / 2 ≤
      L_S n

theorem OMA.Erdos872Q2Q3.prop_8_2_primeCounting (n : ℕ) (hn : 36 ≤ n) :
    Nat.primeCounting n + (Nat.primeCounting (n / 5) - Nat.primeCounting (n / 6)) / 2 - 1 ≤
      L_S n
```

---

## Repository Layout

The two upstream dependencies target different Lean/Mathlib releases (`v4.28.0` for `Erdos872R177` and `v4.33.1` for `formal-conjectures`), so the repository is organized into two self-contained Lake packages plus standalone numeric checks:

```text
.
├── lean-toolchain               # leanprover/lean4:v4.28.0
├── lakefile.toml                # pins mathlib v4.28.0 and xa8zz/erdos-harness
├── lake-manifest.json
├── ThmA/                        # Effective Theorem A (L_le_tower)
│   ├── Tower.lean               # towerE, logStar
│   ├── Numeric.lean             # tail exponent κ and helper inequalities
│   ├── Mertens.lean             # explicit Σ_{p≤x} 1/p ≤ log log x + 3.37
│   ├── LargePrefix.lean         # explicit Rankin bound at q = 3/2
│   ├── SmallPrefix.lean         # factorial sieve error & exceptional-set bound
│   ├── Master.lean              # pointwise finite master inequality
│   ├── OneLevel.lean            # one-level tailSup recursion at Theorem-A schedule
│   ├── Iterate.lean             # recursion unrolling
│   └── Final.lean               # depth bookkeeping and L_le_tower
├── Q2Q3/
│   ├── Upper.lean               # Prop 8.1 (L_S ≤ 1 + V₁) and Thm A for L_S - 1
│   ├── Lower.lean               # Prop 7.1 and Prop 8.2 for Erdos872R177.L / L_S
│   ├── FC872Port.lean           # Verbatim Apache-2.0 port of FormalConjectures 872.lean defs
│   ├── FCBridge.lean            # fc_L_eq_r177_L, fc_L_S_eq_r177_L_S, Theorem A for Erdos872.L / L_S
│   └── Audit.lean               # #print axioms for all root theorems
├── formal_conjectures/          # Subpackage against google-deepmind/formal-conjectures
│   ├── lean-toolchain           # leanprover/lean4:v4.33.1
│   ├── lakefile.toml            # pins google-deepmind/formal-conjectures
│   ├── lake-manifest.json
│   └── OMA/
│       ├── PrimeFloor.lean      # π(n) floor and prime_question_holds
│       ├── Q2Q3Lower.lean       # Prop 7.1 and Prop 8.2 for Erdos872.L / L_S
│       └── Q2Q3Audit.lean       # #print axioms for all FC theorems
├── numerics/
│   ├── minimax_iso.cpp          # exact minimax solver with isolated-vertex peeling
│   ├── minimax_table_2_48.txt   # exact L(n) and L_S(n) for n = 2..48
│   ├── verify_bounds.py         # checks Prop 7.1 & 8.2 on n = 2..48
│   ├── check_v1.py              # exact v₁([n]) and V₁(n) for n = 1..9
│   ├── check_v1_le9.log
│   ├── sim_strategies.py        # Prop 7.1 & 8.2 strategy simulations up to n = 300
│   └── sim_strategies_le300.log
├── LICENSE                      # Apache-2.0
└── README.md
```

---

## How to Build and Audit

### 1. Root package (`ThmA` and `Q2Q3`, Lean `v4.28.0`)

```bash
lake exe cache get
lake build
lake env lean Q2Q3/Audit.lean
```

### 2. `formal_conjectures/` subpackage (`OMA`, Lean `v4.33.1`)

```bash
cd formal_conjectures
lake exe cache get
lake build
lake env lean OMA/Q2Q3Audit.lean
```

### 3. Numeric checks

```bash
g++ -O3 -o numerics/minimax_iso numerics/minimax_iso.cpp
./numerics/minimax_iso 2 48
python3 numerics/verify_bounds.py
python3 numerics/check_v1.py
python3 numerics/sim_strategies.py
```

---

## Axiom Audit Output

Clean builds verify zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and zero compiler warnings on all files in this repository.

### `lake env lean Q2Q3/Audit.lean` (Lean `v4.28.0`)

```text
'Erdos872R177.ThmA.L_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.prop_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.prop_8_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.L_S_le_one_add_V_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.V_one_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.L_S_sub_one_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.L_S_natSub_one_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.prop_8_2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.prop_8_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_eq_r177_L' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_S_eq_r177_L_S' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_S_le_one_add_V_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_S_sub_one_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos872R177.Q2Q3.FCBridge.fc_L_S_natSub_one_le_tower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `cd formal_conjectures && lake env lean OMA/Q2Q3Audit.lean` (Lean `v4.33.1`)

```text
'OMA.Erdos872PrimeFloor.card_primes_le_of_maximal' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872PrimeFloor.primeCount_le_L' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872PrimeFloor.primeCount_le_shortenerFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872PrimeFloor.prime_question_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_7_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_7_1_primeCounting' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_8_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_8_2_primeCounting' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_8_2_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.Erdos872Q2Q3.prop_8_2_sharp_primeCounting' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Credits, Upstream Dependencies, and Licensing

All original files in this repository are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE)), matching Mathlib and `google-deepmind/formal-conjectures`. `Q2Q3/FC872Port.lean` carries the original Apache-2.0 copyright header of The Formal Conjectures Authors for the verbatim port of lines 39–153 of `FormalConjectures/ErdosProblems/872.lean` (`f35ed296`). All other upstream dependencies are fetched by pinned Git commit via `lakefile.toml` rather than vendored:

| Dependency | Repository | Pinned Commit / Version | License | Role |
|---|---|---|---|---|
| `Erdos872R177` (`r177_verification`) | [xa8zz/erdos-harness](https://github.com/xa8zz/erdos-harness) (`erdos-872/lean/r177_verification`) | `8d0da3cd6495dd1f5cad36f4a74a0ddcbf460976` | Dual: MIT (code) / CC BY 4.0 (research artifacts), Om Buddhdev (2026) | Game kernel, robust value `V`, sweep ledger, finite master inequality, dense-prefix lemmas |
| `formal_conjectures` | [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | `f35ed296fa0afc69dbb1706cc6f8f0120698d24e` | Apache-2.0 | `FormalConjectures.ErdosProblems.«872»` definitions (`Erdos872.L`, `gameValueAux`, `IsPrimitive`) |
| `mathlib` | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | `v4.28.0` (root), `v4.33.1` (`formal_conjectures/`) | Apache-2.0 | Analytic/number-theoretic library (Chebyshev bounds, Bertrand's postulate, Finset/Real API) |

### Mathematical Credits
- **Om Buddhdev** (2026), *"Erdős Problem 872: the divisor-antichain game has $o(n)$ guaranteed length"* (DOI `10.5281/zenodo.21545919`; repository DOI `10.5281/zenodo.21545889`), for the robust-game framework, sweep architecture, and Lean 4 formalization `Erdos872R177` on which Theorem A and Proposition 8.1 build.
- **The Formal Conjectures Authors** (2026), for `FormalConjectures/ErdosProblems/872.lean`.
- **`old-bielefelder`** (erdosproblems.com forum, May 2026) and **S. Elsakhawy**, *"Independence and domination in divisor graph and mod-difference graphs"*, *J. Egyptian Math. Soc.* 31 (2023), Theorem 2.3(i), for the top-prime-power injection argument formalized in `OMA/PrimeFloor.lean` and extended in `Q2Q3/Lower.lean` and `OMA/Q2Q3Lower.lean`.
