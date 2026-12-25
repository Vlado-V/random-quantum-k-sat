/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWitnessDefs

/-! # Reindexing certificates and restricting to the remaining words -/

@[expose] public section
open Finset
namespace RandomQSAT

variable {V I J : Type} [DecidableEq V] {q r : ℕ} [NeZero q]
  {e : I → Finset V} {a : I → Fin r → Word q V}
  {d : J → Finset V} {b : J → Fin r → Word q V} {σ : Word q V}

/-- Inserting other clauses preserves a certificate. The preferred letters
need only agree on the actual supports. -/
theorem Resolves.map {f : I × Fin r} {E M : Finset V} (h : Resolves e a σ f E M)
    (u : I ↪ J) (he : ∀ i, d (u i) = e i)
    (ha : ∀ i l, ∀ v ∈ e i, b (u i) l v = a i l v) :
    Resolves d b σ (u f.1, f.2) E M := by
  induction h with
  | @row f M hM hf =>
    rw [← he f.1]
    refine .row ?_ ?_
    · simpa only [he] using hM
    · intro j hj
      rw [he] at hj
      exact (ha _ _ _ hj).trans (hf j hj)
  | graft _ _ hj hd hi ih ih' =>
    refine .graft ih ih' hj (fun h => hd ?_) hi
    exact Prod.ext (u.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem Witness.map (h : Witness e a σ) (u : I ↪ J) (he : ∀ i, d (u i) = e i)
    (ha : ∀ i l, ∀ v ∈ e i, b (u i) l v = a i l v) :
    Witness d b σ := by
  obtain ⟨_, _, hr⟩ := h
  exact ⟨_, _, hr.map u he ha⟩

variable [Fintype V]

/-- All words for which no certificate exists. -/
noncomputable def residualWords (e : I → Finset V) (a : I → Fin r → Word q V) :
    Finset (Word q V) := by
  classical
  exact univ.filter fun σ => ¬ Witness e a σ

@[simp] theorem mem_residualWords : σ ∈ residualWords e a ↔ ¬ Witness e a σ := by
  classical
  simp [residualWords]

theorem residualWords_subset (u : I ↪ J) (he : ∀ i, d (u i) = e i)
    (ha : ∀ i l, ∀ v ∈ e i, b (u i) l v = a i l v) :
    residualWords d b ⊆ residualWords e a :=
  fun _ h => mem_residualWords.mpr fun hσ => mem_residualWords.mp h (hσ.map u he ha)

end RandomQSAT
