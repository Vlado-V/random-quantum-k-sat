/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Pairwise

/-!
# Finite incidence conditions

Clause labels keep repeated supports distinct. A pool at the set of sites
`U` can be used for all subsets of `U` in one step of the rank argument.
-/

@[expose] public section

open Finset
namespace QubitThreshold

variable {V I : Type} [DecidableEq V]

/-- Every nonempty collection of at most `cap` clauses has more than
`k - 5/4` sites per clause in its union. -/
def tinySparse (e : I → Finset V) (k cap : ℕ) : Prop :=
  ∀ B : Finset I, B.Nonempty → B.card ≤ cap →
    (4 * k - 5) * B.card < 4 * (B.biUnion e).card

/-- A pool of crossing clauses. Each site in `J` has at least `d` choices.
The fresh parts are mutually disjoint, and no unselected clause can meet the
union of all the fresh parts in two or more sites. -/
structure CleanPool (e : I → Finset V) (C U J : Finset V) (d : ℕ)
    (P : Finset I) : Prop where
  old : J ⊆ U
  degree : ∀ j ∈ J, d ≤ (P.filter fun i => j ∈ e i).card
  inside : P.biUnion e ⊆ C
  crosses : ∀ i ∈ P, ∃ j ∈ J, e i ∩ U = {j}
  separate : (P : Set I).PairwiseDisjoint (fun i => e i \ U)
  outside : ∀ i ∉ P, (e i ∩ (P.biUnion e \ U)).card ≤ 1

/-- A family comprising one crossing clause at each site in `J`. -/
structure CleanFamily (e : I → Finset V) (C U J : Finset V) (k : ℕ)
    (B : Finset I) : Prop where
  size : B.card = J.card
  inside : B.biUnion e ⊆ C
  meets : (B.biUnion e) ∩ U = J
  crosses : ∀ i ∈ B, ∃ j ∈ J, e i ∩ U = {j}
  disjoint : (B : Set I).PairwiseDisjoint e
  fresh_card : (B.biUnion e \ U).card = J.card * (k - 1)
  outside : ∀ i ∉ B, (e i ∩ (B.biUnion e \ U)).card ≤ 1

end QubitThreshold
