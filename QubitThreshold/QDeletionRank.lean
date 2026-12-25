/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDeletionDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank loss for a family of rows on one support

A contraction is constant along its support. Interleaving one output for
each local word recovers all those outputs in a single vector. Stability
under local matrix units ensures that each interleaved row belongs to the
initial plane. This gives the rank bound for all rows at once.
-/

@[expose] public section

open Finset Module

namespace RandomQSAT

variable {V J : Type} [DecidableEq V] [Fintype V] {q : ℕ}
  {E F : Finset V} {W : Plane q V} {c : Vec q V}

@[simp] theorem contraction_overwrite (E : Finset V) (c ψ : Vec q V) (a : ↥E → Fin q)
    (x : Word q V) : contraction E c ψ (overwrite E a x) = contraction E c ψ x := by
  simp only [contraction_eq_sum_overwrite, overwrite_overwrite]

/-- A contraction commutes with local operations on a disjoint support. -/
theorem contraction_localUnit_comm (h : Disjoint E F) (hc : LocalOn E c)
    (a b : ↥F → Fin q) (ψ : Vec q V) :
    contraction E c (localUnit F a b ψ) = localUnit F a b (contraction E c ψ) := by
  funext x
  rw [contraction_eq_sum_overwrite, localUnit_apply, contraction_eq_sum_overwrite]
  by_cases hx : restrictTo F x = a
  · rw [ite_eq_left hx]
    refine sum_congr rfl fun d _ => ?_
    rw [localUnit_apply, restrictTo_overwrite_disjoint h.symm, ite_eq_left hx,
      overwrite_comm h.symm b d x]
    congr 1
    exact hc _ _ fun _ hv => by rw [overwrite_mem _ _ hv, overwrite_mem _ _ hv]
  · simp [localUnit_apply, restrictTo_overwrite_disjoint h.symm, hx]

/-- Assemble the supplied contraction outputs by the local word. -/
theorem StableOn.interleave (hw : StableOn E W) (hq : 0 < q) (hc : LocalOn E c)
    (f : (↥E → Fin q) → Vec q V) (hf : ∀ a, f a ∈ W.map (contraction E c)) :
    (fun x => f (restrictTo E x) x) ∈ W := by
  choose ψ hψ hEq using fun a => show ∃ ψ ∈ W, contraction E c ψ = f a from hf a
  let y : Word q V := fun _ => ⟨0, hq⟩
  have heq : (fun x => f (restrictTo E x) x) =
      ∑ a, ∑ b, c (overwrite E b y) • localUnit E a b (ψ a) := by
    funext x
    rw [Finset.sum_apply, Fintype.sum_eq_single (restrictTo E x)]
    · rw [← hEq _, contraction_eq_sum_overwrite, Finset.sum_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, localUnit_apply, ite_eq_left rfl]
      congr 1
      exact hc _ _ fun _ hv => by rw [overwrite_mem _ _ hv, overwrite_mem _ _ hv]
    · intro a ha
      simp [Finset.sum_apply, localUnit_apply, Ne.symm ha]
  rw [heq]
  exact W.sum_mem fun a _ => W.sum_mem fun b _ =>
    W.smul_mem _ (hw a b _ (hψ a))

/-- The outputs of every row of one clause. -/
noncomputable def rowContractions (E : Finset V) (c : J → Vec q V) :
    Vec q V →ₗ[ℂ] (J → Vec q V) :=
  LinearMap.pi (fun i => contraction E (c i))

theorem rowContractions_apply (E : Finset V) (c : J → Vec q V) (ψ : Vec q V) (i : J) :
    rowContractions E c ψ i = contraction E (c i) ψ := rfl

variable {c' : J → Vec q V}

theorem row_mem_map {z : J → Vec q V} (hz : z ∈ W.map (rowContractions E c'))
    (i : J) : z i ∈ W.map (contraction E (c' i)) := by
  obtain ⟨ψ, hψ, rfl⟩ := hz
  exact ⟨ψ, hψ, rfl⟩

theorem map_contraction_overwrite {z : Vec q V} (hz : z ∈ W.map (contraction E c))
    (a : ↥E → Fin q) (x : Word q V) : z (overwrite E a x) = z x := by
  obtain ⟨ψ, _, rfl⟩ := hz
  exact contraction_overwrite E c ψ a x

/-- On a plane free on `E`, the rank lost by imposing the rows is at most
the fraction given by the number of rows divided by the local dimension. -/
theorem StableOn.rank_bound [Fintype J] (hw : StableOn E W) (hq : 0 < q)
    (hc : ∀ i, LocalOn E (c' i)) :
    q ^ E.card * finrank ℂ (W.map (rowContractions E c')) ≤ Fintype.card J * finrank ℂ W := by
  let Y := W.map (rowContractions E c')
  let L : ((↥E → Fin q) → Y) →ₗ[ℂ] (J → W) :=
    { toFun := fun z i => ⟨fun x => (z (restrictTo E x)).val i x,
        hw.interleave hq (hc i) (fun a => (z a).val i) (fun a => row_mem_map (z a).property i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    intro z z' h
    funext a
    apply Subtype.ext
    funext i x
    have h' := congrArg (fun u : J → W => (u i).val (overwrite E a x)) h
    change (z (restrictTo E (overwrite E a x))).val i (overwrite E a x) =
      (z' (restrictTo E (overwrite E a x))).val i (overwrite E a x) at h'
    rw [restrictTo_overwrite,
      map_contraction_overwrite (row_mem_map (z a).property i),
      map_contraction_overwrite (row_mem_map (z' a).property i)] at h'
    exact h'
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hdim
  simpa [Y, Fintype.card_fun] using hdim

end RandomQSAT
