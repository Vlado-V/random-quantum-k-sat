/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDeletionDefs

/-!
# Row counts for a sliced system

A row of the reduced problem fixes one local word on the marked part of
the original clause. The assigned blocks use the same word count, with
one equation for each original row and letter at the unassigned site.
-/

@[expose] public section

open Finset Module
namespace RandomQSAT

variable {I V : Type} [DecidableEq V]

/-- Rows of a shortened clause are indexed by original rows and marked letters. -/
abbrev SliceRows (q r : ℕ) (e : I → Finset V) (H : Finset V) (i : I) :=
  Fin r × (↥(e i ∩ H) → Fin q)

theorem card_sliceRows (q r : ℕ) (e : I → Finset V) (H : Finset V) (i : I) :
    Fintype.card (SliceRows q r e H i) = r * q ^ (e i ∩ H).card := by
  simp [SliceRows]

namespace Blocks

/-- A system with strictly fewer rows than columns has a nonzero solution. -/
theorem exists_local_kernel {α β : Type} [Fintype α] [Fintype β]
    (c : β → α → ℂ) (h : Fintype.card β < Fintype.card α) :
    ∃ ξ : α → ℂ, ξ ≠ 0 ∧ ∀ b, ∑ a, c b a * ξ a = 0 := by
  let F : (α → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun ξ b => ∑ a, c b a * ξ a
      map_add' := by
        intro ξ η
        funext b
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro z ξ
        funext b
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have hn : ¬Function.Injective F := by
    intro hF
    have hle := LinearMap.finrank_le_finrank_of_injective hF
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    exact h.not_ge hle
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp hn
  have hz : F (u - v) = 0 := by rw [map_sub, huv, sub_self]
  exact ⟨u - v, sub_ne_zero.mpr hne, fun b => congrFun hz b⟩

/-- Summing over the remaining local letters preserves a zero contraction.
The coefficients may depend on the letters outside the smaller block. -/
theorem contraction_zero_of_subset [Fintype V] {q : ℕ} {P E : Finset V}
    (hp : P ⊆ E) {c ψ : Vec q V} (h : contraction P c ψ = 0) :
    contraction E c ψ = 0 := by
  funext x
  rw [contraction_apply, ← sum_fiberwise _ (restrictTo (E \ P)) _]
  change _ = (0 : ℂ)
  apply sum_eq_zero
  intro a _
  have hs : ((univ.filter fun t : Word q V => Agrees Eᶜ t x).filter
      fun t => restrictTo (E \ P) t = a) =
      univ.filter fun t => Agrees Pᶜ t (overwrite (E \ P) a x) := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ht, ha⟩ v hv
      by_cases he : v ∈ E
      · have hm := mem_sdiff.mpr ⟨he, mem_compl.mp hv⟩
        rw [overwrite_mem _ _ hm]
        exact congrFun ha ⟨v, hm⟩
      · rw [overwrite_notMem _ _ (fun h => he (mem_sdiff.mp h).1)]
        exact ht _ (mem_compl.mpr he)
    · intro ht
      constructor
      · intro v hv
        have he := mem_compl.mp hv
        have h' := ht v (mem_compl.mpr (fun h => he (hp h)))
        exact h'.trans (overwrite_notMem _ _ fun h => he (mem_sdiff.mp h).1)
      · funext v
        exact (ht v (mem_compl.mpr (mem_sdiff.mp v.property).2)).trans
          (overwrite_mem _ _ v.property)
  rw [hs, ← contraction_apply, h]
  rfl

end Blocks
end RandomQSAT
