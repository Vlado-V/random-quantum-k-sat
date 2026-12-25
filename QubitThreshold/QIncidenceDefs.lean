/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Shearer

/-! # Incidence inequalities for weighted clause families -/

@[expose] public section

namespace RandomQSAT

open QubitThreshold Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]

/-- The activity inequalities at one value of the interpolation parameter.
Each incidence has its own site bound while its clause is absent. -/
structure IncidenceBound (e : I → Finset V) (p : I → ℝ) (A : Finset I)
    (t : ℝ) (a : V → ℝ) (b : V → I → ℝ) : Prop where
  site : ∀ v, 1 ≤ a v
  incidence : ∀ i ∈ A, ∀ v ∈ e i, 1 ≤ b v i
  full : ∀ v, (∑ j ∈ A.filter (fun j => v ∈ e j),
    t * p j * ∏ w ∈ (e j).erase v, b w j) ≤ 1 - 1 / a v
  omitted : ∀ i ∈ A, ∀ v ∈ e i, (∑ j ∈ (A.filter (fun j => v ∈ e j)).erase i,
    t * p j * ∏ w ∈ (e j).erase v, b w j) ≤ 1 - 1 / b v i

end RandomQSAT
