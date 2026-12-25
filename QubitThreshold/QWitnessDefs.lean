/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import Mathlib.Algebra.Ring.Fin

/-! # Product elimination certificates

Each step joins two already solved branches at one common site. The child
must retain just its attachment as a mismatch, so that a difference of the
two factors at this site eliminates it exactly.
-/

@[expose] public section

open Finset
namespace RandomQSAT

variable {V I : Type} [DecidableEq V] {q r : ℕ} [NeZero q]

/-- A partial elimination certificate. A row `f` has been extended to `E`, with
only sites in `M` still carrying its predecessor factors. Grafting a child
removes the attachment from this set. The row names must differ only where
they meet, and labels from the same clause are permitted. -/
inductive Resolves (e : I → Finset V) (a : I → Fin r → Word q V) (σ : Word q V) :
    (I × Fin r) → Finset V → Finset V → Prop where
  | row {f : I × Fin r} {M : Finset V} (hM : M ⊆ e f.1)
      (ha : ∀ j ∈ e f.1, a f.1 f.2 j = if j ∈ M then σ j - 1 else σ j) :
      Resolves e a σ f (e f.1) M
  | graft {f g : I × Fin r} {E D M : Finset V} {j : V}
      (left : Resolves e a σ f E M) (right : Resolves e a σ g D {j})
      (hj : j ∈ M) (hd : f ≠ g) (hi : E ∩ D ⊆ {j}) :
      Resolves e a σ f (E ∪ D) (M.erase j)

/-- A word admits a certificate with no unresolved sites. -/
def Witness (e : I → Finset V) (a : I → Fin r → Word q V) (σ : Word q V) : Prop :=
  ∃ f E, Resolves e a σ f E ∅

variable {e : I → Finset V} {a : I → Fin r → Word q V} {σ : Word q V}
  {f : I × Fin r} {E M : Finset V}

theorem Resolves.subset (h : Resolves e a σ f E M) : M ⊆ E := by
  induction h with
  | row hM _ => exact hM
  | graft _ _ _ _ _ ih _ => exact (erase_subset _ _).trans (ih.trans subset_union_left)

theorem Resolves.root_subset (h : Resolves e a σ f E M) : e f.1 ⊆ E := by
  induction h with
  | row => exact Subset.refl _
  | graft _ _ _ _ _ ih _ => exact ih.trans subset_union_left

theorem Witness.of_row (f : I × Fin r)
    (h : ∀ j ∈ e f.1, a f.1 f.2 j = σ j) : Witness e a σ :=
  ⟨f, _, .row (empty_subset _) (by simpa using h)⟩

end RandomQSAT
