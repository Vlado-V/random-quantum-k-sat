/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel

/-! # Small families of clauses at a root -/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I : Type} [DecidableEq V]

/-- Every family of at most `K` clauses including the root has at least
one more site than `k - 1` per clause. This includes disconnected families. -/
def TreeLike (e : I → Finset V) (k K : ℕ) (i : I) : Prop :=
  ∀ B : Finset I, i ∈ B → B.card ≤ K → (k - 1) * B.card < (B.biUnion e).card

/-- The roots failing the finite test on unions of supports. -/
noncomputable def badRoots [Fintype I] (e : I → Finset V) (k K : ℕ) : Finset I := by
  classical
  exact univ.filter fun i => ¬ TreeLike e k K i

@[simp] theorem mem_badRoots [Fintype I] {e : I → Finset V} {k K : ℕ} {i : I} :
    i ∈ badRoots e k K ↔ ¬ TreeLike e k K i := by
  classical
  simp [badRoots]

end RandomQSAT
