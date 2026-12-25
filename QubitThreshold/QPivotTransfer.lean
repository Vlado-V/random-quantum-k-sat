/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPivotVander
public import QubitThreshold.Pencil

/-!
# Transferring product rank from leading coordinates

Rescale a leading vector by nonnegative powers of one parameter. At zero the
vector becomes its leading coordinate. Away from zero the same operation is
a product of diagonal changes of basis followed by a scalar normalization.
The diagonal factors on a clause support enter its product rows, while those
on the exterior act on the output. Independence persists near zero.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology Module
namespace RandomQSAT.Pivot

variable {V : Type} [Fintype V] {q r : ℕ}

private noncomputable def deform (b : Word q V) (ψ : Vec q V) (t : ℂ) : Vec q V :=
  fun y => t ^ (code univ y - code univ b) * ψ y

private theorem continuous_deform (b : Word q V) (ψ : Vec q V) :
    Continuous (deform b ψ) :=
  continuous_pi fun y => (continuous_pow (code univ y - code univ b)).mul continuous_const

private noncomputable def vary (f : Fin r → V → Fin q → ℂ) (t : ℂ) :
    Fin r → V → Fin q → ℂ :=
  fun i v a => f i v a * t ^ digit v a

private theorem prodRow_vary (E : Finset V) (f : Fin r → V → Fin q → ℂ) (t : ℂ)
    (i : Fin r) (x : Word q V) :
    prodRow E (vary f t i) x = prodRow E (f i) x * t ^ code E x := by
  unfold prodRow vary code
  rw [prod_mul_distrib, prod_pow_eq_pow_sum]

private theorem deform_zero (hq : 2 ≤ q) (b : Word q V) (ψ : Vec q V) (hb : ψ b = 1)
    (hlead : ∀ y, code univ y < code univ b → ψ y = 0) :
    deform b ψ 0 = Pi.single b 1 := by
  funext y
  unfold deform
  by_cases he : y = b
  · simp [he, hb]
  rw [Pi.single_eq_of_ne he]
  rcases lt_or_gt_of_ne (fun h => he (code_injective hq h)) with hlt | hgt
  · rw [hlead _ hlt, mul_zero]
  · rw [zero_pow (Nat.sub_pos_of_lt hgt).ne', zero_mul]

variable [DecidableEq V]

private noncomputable def exterior (E : Finset V) (t : ℂ) :
    (Fin r → Vec q V) →ₗ[ℂ] (Fin r → Vec q V) where
  toFun z i x := t ^ code Eᶜ x * z i x
  map_add' _ _ := by
    funext i x
    exact mul_add _ _ _
  map_smul' _ _ := by
    funext i x
    exact mul_left_comm _ _ _

private theorem transport (E : Finset V) (f : Fin r → V → Fin q → ℂ) (t : ℂ)
    (b : Word q V) (ψ : Vec q V) (hlead : ∀ y, code univ y < code univ b → ψ y = 0) :
    t ^ code univ b • rowsMap E f (deform b ψ t) =
      exterior E t (rowsMap E (vary f t) ψ) := by
  funext i x
  change t ^ code univ b * contraction E (prodRow E (f i)) (deform b ψ t) x =
    t ^ code Eᶜ x * contraction E (prodRow E (vary f t i)) ψ x
  rw [contraction_apply, contraction_apply, mul_sum, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [prodRow_vary, ← code_agrees (mem_filter.mp hy).2]
  unfold deform
  rcases lt_or_ge (code univ y) (code univ b) with hl | hl
  · simp [hlead _ hl]
  have heq : t ^ code univ b * t ^ (code univ y - code univ b) =
      t ^ code E y * t ^ code Eᶜ y := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hl, code_add_compl]
  calc
    _ = t ^ code univ b * t ^ (code univ y - code univ b) *
          (prodRow E (f i) y * ψ y) := by ring
    _ = _ := by rw [heq]; ring

private theorem independent_single {B : Finset (Word q V)} (E : Finset V)
    (f : Fin r → V → Fin q → ℂ)
    (hker : LinearMap.ker ((rowsMap E f).domRestrict (coordPlane B)) = ⊥) :
    LinearIndependent ℂ (fun b : ↥B => rowsMap E f (Pi.single b.val 1)) := by
  let u : ↥B → ↥(coordPlane B) := fun b =>
    ⟨Pi.single b.val 1, mem_coordPlane.mpr fun y hy =>
      Pi.single_eq_of_ne (fun he : y = b.val => hy (he.symm ▸ b.property)) _⟩
  have hu : LinearIndependent ℂ u := by
    apply LinearIndependent.of_comp (coordPlane B).subtype
    exact (Pi.linearIndependent_single_one (Word q V) ℂ).comp
      (fun b : ↥B => b.val) Subtype.val_injective
  exact hu.map' ((rowsMap E f).domRestrict (coordPlane B)) hker

/-- A family of pivot words, truncated at the number of available rows in each
fiber, gives a lower bound for the rank of some actual product contraction. -/
theorem transfer (hq : 2 ≤ q) {W : Plane q V} {B : Finset (Word q V)} {E : Finset V}
    (hB : ∀ b ∈ B, Leading W b) (hcap : ∀ x, (wordFiber B E x).card ≤ r) :
    ∃ f : Fin r → V → Fin q → ℂ, B.card ≤ finrank ℂ (W.map (rowsMap E f)) := by
  let f : Fin r → V → Fin q → ℂ := vRows q r
  have h : ∀ b : ↥B, ∃ ψ ∈ W, ψ b.val = 1 ∧
      ∀ y, code univ y < code univ b.val → ψ y = 0 := fun b => hB b.val b.property
  choose ψ hψ hb hlead using h
  let G (t : ℂ) (b : ↥B) := rowsMap E f (deform b.val (ψ b) t)
  have h₀ : LinearIndependent ℂ (G 0) := by
    have he : G 0 = (fun b : ↥B => rowsMap E f (Pi.single b.val 1)) :=
      funext fun b => congrArg (rowsMap E f) (deform_zero hq b.val (ψ b) (hb b) (hlead b))
    rw [he]
    exact independent_single E f (ker_vRows hq hcap)
  have hc : ContinuousAt G 0 := by
    refine continuousAt_pi.mpr fun b => ?_
    exact ((rowsMap E f).continuous_of_finiteDimensional.comp
      (continuous_deform b.val (ψ b))).continuousAt
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), LinearIndependent ℂ (G t) :=
    (hc.eventually h₀.eventually).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hi, ht⟩ := (he.and eventually_mem_nhdsWithin).exists
  have ht' : t ≠ 0 := ht
  let U := (W.map (rowsMap E (vary f t))).map (exterior E t)
  have hmem (b : ↥B) : G t b ∈ U := by
    apply (U.smul_mem_iff (pow_ne_zero (code univ b.val) ht')).mp
    exact Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr ⟨_, hψ b, rfl⟩,
      (transport E f t b.val (ψ b) (hlead b)).symm⟩
  have hli : LinearIndependent ℂ (fun b : ↥B => (⟨G t b, hmem b⟩ : ↥U)) :=
    LinearIndependent.of_comp U.subtype hi
  refine ⟨vary f t, ?_⟩
  have hd := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hd
  exact hd.trans (Submodule.finrank_map_le _ _)

end RandomQSAT.Pivot
