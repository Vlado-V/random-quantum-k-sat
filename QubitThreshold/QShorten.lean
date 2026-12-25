/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QShortenBlocks
public import QubitThreshold.QShortenLift
public import QubitThreshold.Regularity

/-!
# Reducing to clauses outside the marked set

A disjoint block assignment solves the marked subsystem. For every
other clause, fixing its marked letters gives a family of rows supported
outside the marked set. The resulting system is still written on the
full set of sites, so we divide its dimension by the number of words
on the marked set.
-/

@[expose] public section

open QubitThreshold Finset Module

namespace RandomQSAT

open Blocks

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] {q r k : ℕ}

/-- Slicing the rows at the marked sites gives a sufficiently small
system on the exterior, with at most a factor `q ^ H.card` lost in dimension. -/
theorem exists_reduced_system {e : I → Finset V} {H : Finset V}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hr : r * q < q ^ (k - 1)) (hu : ∀ i, (e i).card = k)
    (hp : ∃ P : I → Finset V,
      (∀ i ∈ internal e H, P i ⊆ e i) ∧
      (∀ i ∈ internal e H, (P i).card = k - 1) ∧
      ((internal e H : Finset I) : Set I).PairwiseDisjoint P)
    (c : I → Fin r → Vec q V) (hc : ∀ i a, LocalOn (e i) (c i a)) :
    ∃ c' : (i : I) → SliceRows q r e H i → Vec q V,
      (∀ i a, LocalOn (e i \ H) (c' i a)) ∧
      finrank ℂ (clauseSpace ⊤ (fun i => e i \ H) c' (internal e H)ᶜ) ≤
        q ^ H.card * finrank ℂ (solution e c) := by
  obtain ⟨P, hsub, hs, hd⟩ := hp
  have hi : ∀ i ∈ internal e H, e i ⊆ H := fun _ h => (mem_filter.mp h).2
  let x₀ : Word q V := fun _ => ⟨0, by omega⟩
  obtain ⟨φ, hφ, hn, hsol⟩ := exists_internal_state x₀ hk hr hu hi hsub hs hd c hc
  let c' : (i : I) → SliceRows q r e H i → Vec q V :=
    fun i b => sliceRow (e i) H (c i b.1) b.2
  refine ⟨c', fun i b => sliceRow_local (hc i b.1) b.2, finrank_le_of_splice hφ hn ?_⟩
  intro y ψ hψ
  apply mem_solution.mpr
  intro i a
  by_cases h : i ∈ internal e H
  · exact splice_internal (hi i h) (hsol i h a) y ψ
  · exact splice_exterior (hc i a) hφ
      (fun b => (mem_clauseSpace.mp hψ).2 i (mem_compl.mpr h) (a, b)) y

end RandomQSAT
