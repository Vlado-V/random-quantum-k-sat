/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingDefs
public import QubitThreshold.QDim
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Inclusion and reindexing of labelled supports

A minimizing assignment on a subfamily extends to the whole family.
Every solution for the latter solves the original subfamily.
-/

@[expose] public section
open QubitThreshold
namespace RandomQSAT

variable {V I J : Type} [Fintype V] [DecidableEq V]

theorem gDim_le_comp (q r : ℕ) (e : J → Finset V) (u : I ↪ J) :
    gDim q r e ≤ gDim q r (e ∘ u) := by
  obtain ⟨c, hc, hd⟩ := exists_gDim q r (e ∘ u)
  let b := Function.extend u c 0
  have hb : ∀ j a, LocalOn (e j) (b j a) := by
    intro j a
    by_cases h : ∃ i, u i = j
    · obtain ⟨i, rfl⟩ := h
      unfold b
      rw [u.injective.extend_apply]
      exact hc i a
    · unfold b
      rw [Function.extend_apply' _ _ _ h]
      exact fun _ _ _ => rfl
  refine (gDim_le e b hb).trans (le_trans (Submodule.finrank_mono ?_) hd.le)
  intro ψ hψ
  refine mem_solution.mpr fun i a => ?_
  have h := mem_solution.mp hψ (u i) a
  unfold b at h
  rw [u.injective.extend_apply] at h
  exact h

theorem pDim_le_comp (q r : ℕ) (e : J → Finset V) (u : I ↪ J) :
    pDim q r e ≤ pDim q r (e ∘ u) := by
  obtain ⟨f, hd⟩ := exists_pDim q r (e ∘ u)
  let b := Function.extend u f 0
  refine (pDim_le e b).trans (le_trans (Submodule.finrank_mono ?_) hd.le)
  intro ψ hψ
  refine mem_solution.mpr fun i a => ?_
  have h := mem_solution.mp hψ (u i) a
  unfold prodRows b at h
  rw [u.injective.extend_apply] at h
  exact h

theorem gDim_reindex (q r : ℕ) (e : J → Finset V) (u : I ≃ J) :
    gDim q r (e ∘ u) = gDim q r e := by
  refine le_antisymm ?_ (gDim_le_comp q r e u.toEmbedding)
  simpa [Function.comp_def] using gDim_le_comp q r (e ∘ u) u.symm.toEmbedding

theorem pDim_reindex (q r : ℕ) (e : J → Finset V) (u : I ≃ J) :
    pDim q r (e ∘ u) = pDim q r e := by
  refine le_antisymm ?_ (pDim_le_comp q r e u.toEmbedding)
  simpa [Function.comp_def] using pDim_le_comp q r (e ∘ u) u.symm.toEmbedding

/-- The general dimension is the smaller of the two generic dimensions. -/
theorem RowModel.bounds (d : RowModel) (q r : ℕ) (e : I → Finset V) :
    gDim q r e ≤ d.select (gDim q r e) (pDim q r e) ∧
    d.select (gDim q r e) (pDim q r e) ≤ pDim q r e := by
  cases d
  · exact ⟨le_rfl, gDim_le_pDim q r e⟩
  · exact ⟨gDim_le_pDim q r e, le_rfl⟩

theorem RowModel.le_comp (d : RowModel) (q r : ℕ) (e : J → Finset V) (u : I ↪ J) :
    d.select (gDim q r e) (pDim q r e) ≤ d.select (gDim q r (e ∘ u)) (pDim q r (e ∘ u)) := by
  cases d
  · exact gDim_le_comp q r e u
  · exact pDim_le_comp q r e u

end RandomQSAT
