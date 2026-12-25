/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A triangular dimension inequality

Each family of labels has a space of attainable outputs. A witness for
one family must be annihilated by every map whose label set is not contained
in that family. Peeling off a family of maximum cardinality gives rank
and nullity bounds on complementary contributions.
-/

@[expose] public section

open Finset Module

namespace QubitThreshold

variable {K U Z I : Type*} [DivisionRing K] [AddCommGroup U] [Module K U]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K U]

/-- Rank-nullity for a restriction, with both terms in the original spaces. -/
theorem finrank_inf_ker_add_map (M : Submodule K U) (f : U →ₗ[K] Z) :
    finrank K (M ⊓ LinearMap.ker f : Submodule K U) + finrank K (M.map f) = finrank K M := by
  have h := (f.comp M.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, LinearMap.ker_comp, ← Submodule.finrank_map_subtype_eq M,
    Submodule.map_comap_eq, Submodule.range_subtype, add_comm] at h
  exact h

/-- The common kernel and the individual output spaces contribute independent
dimensions. Families of the same size do not need to be disjoint. -/
theorem triangular_finrank_le (H : Finset (Finset I)) (M W : Submodule K U)
    (L : Finset I → U →ₗ[K] Z) (T : Finset I → Submodule K Z)
    (hle : W ≤ M) (hker : ∀ F ∈ H, W ≤ LinearMap.ker (L F))
    (hlift : ∀ F ∈ H, ∀ y ∈ T F, ∃ x ∈ M, L F x = y ∧
      ∀ G ∈ H, ¬ G ⊆ F → L G x = 0) :
    finrank K W + (∑ F ∈ H, finrank K (T F)) ≤ finrank K M := by
  classical
  induction H using Finset.strongInductionOn generalizing M with
  | _ H ih =>
    by_cases hH : H.Nonempty
    · obtain ⟨F, hF, hmax⟩ := H.exists_max_image Finset.card hH
      have hmap : T F ≤ M.map (L F) := by
        intro y hy
        obtain ⟨x, hx, hxy, _⟩ := hlift F hF y hy
        exact ⟨x, hx, hxy⟩
      have hk : W ≤ M ⊓ LinearMap.ker (L F) := le_inf hle (hker F hF)
      have rem := ih (H.erase F) (erase_ssubset hF) _ hk
        (fun G hG => hker G (mem_of_mem_erase hG)) (by
          intro G hG y hy
          obtain ⟨hne, hg⟩ := mem_erase.mp hG
          obtain ⟨x, hx, heq, hz⟩ := hlift G hg y hy
          have hnot : ¬ F ⊆ G :=
            fun hsub => hne (eq_of_subset_of_card_le hsub (hmax G hg)).symm
          exact ⟨x, ⟨hx, hz F hF hnot⟩, heq, fun A hA => hz A (mem_of_mem_erase hA)⟩)
      rw [← H.sum_erase_add (fun A => finrank K (T A)) hF, ← add_assoc]
      exact (Nat.add_le_add rem (Submodule.finrank_mono hmap)).trans_eq
        (finrank_inf_ker_add_map M (L F))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hH, sum_empty, add_zero]
      exact Submodule.finrank_mono hle

end QubitThreshold
