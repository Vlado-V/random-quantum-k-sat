/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QModel
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.List.Indexes
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Leading coordinates of a subspace of words

Number the sites from zero and encode each word by its base-`q` expansion.
For every nonzero vector its first nonzero coordinate in this order determines
a pivot. Restriction to all such coordinates is injective, so we can keep a
number of them equal to the dimension of the subspace.
-/
@[expose] public section

open QubitThreshold Finset Module
namespace RandomQSAT.Pivot

variable {V : Type} [Fintype V] {q : ℕ}

/-- The contribution of a single letter to the integer code of a word. -/
noncomputable def digit (v : V) (a : Fin q) : ℕ :=
  a.val * q ^ (Fintype.equivFin V v).val

/-- The contribution of the letters on a support. -/
noncomputable def code (E : Finset V) (x : Word q V) : ℕ :=
  ∑ v ∈ E, digit v (x v)

theorem code_add_compl [DecidableEq V] (E : Finset V) (x : Word q V) :
    code E x + code Eᶜ x = code univ x :=
  sum_add_sum_compl E (fun v => digit v (x v))

theorem code_agrees {E : Finset V} {x y : Word q V} (h : Agrees E x y) :
    code E x = code E y := by
  exact sum_congr rfl fun v hv => congrArg (digit v) (h v hv)

open List in
private theorem base_injective {n : ℕ} (hq : 2 ≤ q) {x y : Fin n → Fin q}
    (h : (∑ i, (x i).val * q ^ i.val) = ∑ i, (y i).val * q ^ i.val) : x = y := by
  have hlo (a : Fin n → Fin q) : ∀ j ∈ ofFn (fun i => (a i).val), j < q := by
    intro j hj
    obtain ⟨i, rfl⟩ := mem_ofFn.mp hj
    exact (a i).isLt
  have heq : ofFn (fun i => (x i).val) = ofFn (fun i => (y i).val) := by
    apply Nat.ofDigits_inj_of_len_eq hq (by simp) (hlo x) (hlo y)
    simpa only [Nat.ofDigits_eq_sum_mapIdx, mapIdx_eq_ofFn, get_ofFn, length_ofFn,
      Fin.val_cast, sum_ofFn] using! h
  exact funext fun i => Fin.ext (congrFun (ofFn_inj.mp heq) i)

theorem code_injective (hq : 2 ≤ q) : Function.Injective (code (q := q) (V := V) univ) := by
  intro x y h
  let e := Fintype.equivFin V
  have h' (z : Word q V) : code univ z =
      ∑ i, (z (e.symm i)).val * q ^ i.val := by
    rw [← e.sum_comp]
    simp [code, digit, e]
  rw [h', h'] at h
  have heq : (fun i => x (e.symm i)) = fun i => y (e.symm i) := base_injective hq h
  exact funext fun v => by simpa using congrFun heq (e v)

def Leading (W : Plane q V) (x : Word q V) : Prop :=
  ∃ ψ ∈ W, ψ x = 1 ∧ ∀ y, code univ y < code univ x → ψ y = 0

private theorem leading_mem {A : Finset (Word q V)} {W : Plane q V}
    (hW : W ≤ coordPlane A) {x : Word q V} (hx : Leading W x) : x ∈ A := by
  obtain ⟨ψ, hψ, he, _⟩ := hx
  by_contra h
  exact one_ne_zero (he.symm.trans (mem_coordPlane.mp (hW hψ) _ h))

private theorem leading_of_nonzero {W : Plane q V} {ψ : Vec q V} (hψ : ψ ∈ W)
    (hn : ψ ≠ 0) : ∃ x, Leading W x ∧ ψ x ≠ 0 := by
  classical
  let S := univ.filter fun x => ψ x ≠ 0
  have hs : S.Nonempty := by
    by_contra h
    apply hn
    funext x
    by_contra hx
    exact h ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hmin⟩ := exists_min_image S (code univ) hs
  have hnz : ψ x ≠ 0 := (mem_filter.mp hx).2
  refine ⟨x, ⟨(ψ x)⁻¹ • ψ, W.smul_mem _ hψ, ?_, ?_⟩, hnz⟩
  · exact inv_mul_cancel₀ hnz
  · intro y hy
    have hz : ψ y = 0 := by
      by_contra hne
      exact hy.not_ge (hmin y (mem_filter.mpr ⟨mem_univ _, hne⟩))
    simp [hz]

theorem exists_leading {W : Plane q V} {A : Finset (Word q V)}
    (hW : W ≤ coordPlane A) :
    ∃ F ⊆ A, F.card = finrank ℂ W ∧ ∀ x ∈ F, Leading W x := by
  classical
  let G := A.filter (Leading W)
  let L : W →ₗ[ℂ] (↥G → ℂ) :=
    { toFun := fun ψ x => ψ.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ
    apply Subtype.ext
    by_contra hn
    obtain ⟨x, hlea, hnz⟩ := leading_of_nonzero ψ.property hn
    exact hnz (congrFun hψ ⟨x, mem_filter.mpr ⟨leading_mem hW hlea, hlea⟩⟩)
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi, Fintype.card_coe] at hd
  obtain ⟨F, hF, hcard⟩ := exists_subset_card_eq hd
  exact ⟨F, hF.trans (filter_subset _ _), hcard,
    fun x hx => (mem_filter.mp (hF hx)).2⟩

end RandomQSAT.Pivot
