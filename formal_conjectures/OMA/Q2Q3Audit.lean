module

public import OMA.PrimeFloor
public import OMA.Q2Q3Lower

/-!
# Axiom audit for `OMA.PrimeFloor` and `OMA.Q2Q3Lower`

Verifies that all exported theorems on `FormalConjectures.ErdosProblems.«872»`
depend only on the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

#print axioms OMA.Erdos872PrimeFloor.card_primes_le_of_maximal
#print axioms OMA.Erdos872PrimeFloor.primeCount_le_L
#print axioms OMA.Erdos872PrimeFloor.primeCount_le_shortenerFirst
#print axioms OMA.Erdos872PrimeFloor.prime_question_holds
#print axioms OMA.Erdos872Q2Q3.prop_7_1
#print axioms OMA.Erdos872Q2Q3.prop_7_1_primeCounting
#print axioms OMA.Erdos872Q2Q3.prop_8_2
#print axioms OMA.Erdos872Q2Q3.prop_8_2_primeCounting
#print axioms OMA.Erdos872Q2Q3.prop_8_2_sharp
#print axioms OMA.Erdos872Q2Q3.prop_8_2_sharp_primeCounting
