/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWitnessDefs

/-! # Lifting and cancelling product factors

A contraction annihilates every state exactly when every product extension
of its defining factors does. Two such products sharing one site can be
combined by subtracting their factors at that site.
-/

@[expose] public section

open Finset
namespace RandomQSAT.Elimination

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {W : Plane q V} {E D : Finset V} {u v : V → Fin q → ℂ} {j : V}

/-- Every product formed by extending these factors vanishes on `W`. -/
def Lifts (W : Plane q V) (E : Finset V) (u : V → Fin q → ℂ) : Prop :=
  ∀ h : V → Fin q → ℂ, (∀ i ∈ E, h i = u i) →
    ∀ ψ ∈ W, ∑ x : Word q V, (∏ i, h i (x i)) * ψ x = 0

/-- Partition the full pairing by the exterior coordinates. Each summand
is a scalar multiple of one of the vanishing contraction coefficients. -/
theorem lifts_of_contraction (hw : ∀ ψ ∈ W, contraction E (prodRow E u) ψ = 0) :
    Lifts W E u := by
  intro h hh ψ hψ
  let g : Word q V → (↥(Eᶜ) → Fin q) := fun x i => x i
  have hg : ∀ x ∈ (univ : Finset (Word q V)), g x ∈ univ.image g :=
    fun x hx => mem_image_of_mem g hx
  rw [← sum_fiberwise_of_maps_to hg]
  apply sum_eq_zero
  intro y hy
  obtain ⟨z, _, rfl⟩ := mem_image.mp hy
  have he : (univ.filter fun x => g x = g z) =
      univ.filter (fun x => Agrees Eᶜ x z) := by
    apply filter_congr
    intro x _
    constructor
    · exact fun h i hi => congrFun h ⟨i, hi⟩
    · exact fun h => funext fun i => h i.val i.property
  rw [he]
  have hc := congrFun (hw ψ hψ) z
  rw [contraction_apply, Pi.zero_apply] at hc
  calc
    _ = (∏ i ∈ Eᶜ, h i (z i)) *
        (∑ x ∈ univ.filter (fun x => Agrees Eᶜ x z), prodRow E u x * ψ x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have h₁ : ∏ i ∈ E, h i (x i) = prodRow E u x :=
        prod_congr rfl fun i hi => congrFun (hh i hi) _
      have h₂ : ∏ i ∈ Eᶜ, h i (x i) = ∏ i ∈ Eᶜ, h i (z i) :=
        prod_congr rfl fun i hi => congrArg (h i) ((mem_filter.mp hx).2 i hi)
      rw [← prod_mul_prod_compl E, h₁, h₂, mul_comm (prodRow E u x), mul_assoc]
    _ = 0 := by rw [hc, mul_zero]

theorem prod_update (h : V → Fin q → ℂ) (j : V) (a : Fin q → ℂ) (x : Word q V) :
    (∏ i, Function.update h j a i (x i)) =
      a (x j) * ∏ i ∈ univ.erase j, h i (x i) := by
  rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => congrFun (Function.update_of_ne (mem_erase.mp hi).1 a h) _

/-- Cancel the common-site factors. The remaining factors need only be
compatible with a common extension away from the cancelled site. -/
theorem Lifts.cancel (hu : Lifts W E u) (hv : Lifts W D v)
    {w : V → Fin q → ℂ} (hj : j ∈ E)
    (hE : ∀ i ∈ E, i ≠ j → w i = u i) (hD : ∀ i ∈ D, i ≠ j → w i = v i)
    {z : ℂ} (hz : z ≠ 0) (hd : ∀ b, u j b - v j b = z * w j b) :
    Lifts W (E ∪ D) w := by
  intro h hh ψ hψ
  have hp : ∀ i ∈ E, Function.update h j (u j) i = u i := by
    intro i hi
    by_cases he : i = j
    · subst i
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne he, hh i (mem_union_left _ hi), hE i hi he]
  have hq : ∀ i ∈ D, Function.update h j (v j) i = v i := by
    intro i hi
    by_cases he : i = j
    · subst i
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne he, hh i (mem_union_right _ hi), hD i hi he]
  refine (mul_eq_zero.mp (show z * _ = 0 from ?_)).resolve_left hz
  calc
    _ = (∑ x : Word q V, (∏ i, Function.update h j (u j) i (x i)) * ψ x) -
        (∑ x : Word q V, (∏ i, Function.update h j (v j) i (x i)) * ψ x) := by
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [prod_update, prod_update, ← sub_mul, ← sub_mul, hd, ← hh j (mem_union_left _ hj),
        ← mul_prod_erase _ (fun i => h i (x i)) (mem_univ j)]
      simp only [mul_assoc]
    _ = 0 := by rw [hu _ hp ψ hψ, hv _ hq ψ hψ, sub_zero]

end RandomQSAT.Elimination
