/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Local

/-!
# Matrix units on qubits

On a set of sites `E`, a matrix unit reads the coefficients at one string
and places them at a second string, leaving the other sites untouched.
The span of the resulting states is `orbit E W`. The largest subspace on
which these operations keep the state in `W` is `freed E W`.
-/

@[expose] public section

open Finset
namespace QubitThreshold

variable {V : Type} [DecidableEq V] {E F a b c d : Finset V} {W W' : Sub V} {ψ : Ket V}

theorem fiberRead_apply (E b : Finset V) (ψ : Ket V) (x : Finset V) :
    fiberRead E b ψ x = ψ ((x \ E) ∪ b) := rfl

theorem fiberMask_apply (E a : Finset V) (ψ : Ket V) (x : Finset V) :
    fiberMask E a ψ x = if x ∩ E = a then ψ x else 0 := rfl

theorem matrixUnit_apply (E a b : Finset V) (ψ : Ket V) (x : Finset V) :
    matrixUnit E a b ψ x = if x ∩ E = a then ψ ((x \ E) ∪ b) else 0 := rfl

theorem contract_eq_sum (E : Finset V) (u ψ : Ket V) :
    contract E u ψ = ∑ b ∈ E.powerset, u b • fiberRead E b ψ := by
  funext x
  erw [Finset.sum_apply]
  rfl

theorem contract_single (hb : b ⊆ E) : contract E (Pi.single b 1) = fiberRead E b := by
  ext ψ x
  rw [contract_eq_sum, sum_eq_single_of_mem b (mem_powerset.mpr hb)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]

theorem mem_freed : ψ ∈ freed E W ↔ ∀ a ⊆ E, ∀ b ⊆ E, matrixUnit E a b ψ ∈ W := by
  simp only [freed, Submodule.mem_iInf, Submodule.mem_comap, mem_powerset]

theorem matrixUnit_mem_orbit (ha : a ⊆ E) (hb : b ⊆ E) (hψ : ψ ∈ W) :
    matrixUnit E a b ψ ∈ orbit E W := by
  exact (le_iSup₂_of_le a (mem_powerset.mpr ha)
    (le_iSup₂_of_le b (mem_powerset.mpr hb) le_rfl) :
    W.map (matrixUnit E a b) ≤ orbit E W) ⟨ψ, hψ, rfl⟩

theorem fiberRead_mem_shadow (hb : b ⊆ E) (hψ : ψ ∈ W) :
    fiberRead E b ψ ∈ shadow E W := by
  exact (le_iSup₂_of_le b (mem_powerset.mpr hb) le_rfl :
    W.map (fiberRead E b) ≤ shadow E W) ⟨ψ, hψ, rfl⟩

theorem map_contract_le_shadow (E : Finset V) (u : Ket V) (W : Sub V) :
    W.map (contract E u) ≤ shadow E W := by
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [contract_eq_sum]
  exact Submodule.sum_mem _ fun b hb =>
    Submodule.smul_mem _ _ (fiberRead_mem_shadow (mem_powerset.mp hb) hψ)

theorem orbit_le_iff : orbit E W ≤ W' ↔ ∀ a ⊆ E, ∀ b ⊆ E, ∀ ψ ∈ W, matrixUnit E a b ψ ∈ W' := by
  constructor
  · exact fun h _ ha _ hb _ hψ => h (matrixUnit_mem_orbit ha hb hψ)
  · intro h
    refine iSup₂_le fun a ha => iSup₂_le fun b hb => ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact h a (mem_powerset.mp ha) b (mem_powerset.mp hb) ψ hψ

theorem orbit_le_iff_le_freed : orbit E W ≤ W' ↔ W ≤ freed E W' := by
  rw [orbit_le_iff]
  exact ⟨fun h ψ hψ => mem_freed.mpr fun a ha b hb => h a ha b hb ψ hψ,
    fun h a ha b hb ψ hψ => mem_freed.mp (h hψ) a ha b hb⟩

theorem sum_matrixUnit_diag (E : Finset V) (ψ : Ket V) :
    ∑ a ∈ E.powerset, matrixUnit E a a ψ = ψ := by
  funext x
  have hx : x ∩ E ∈ E.powerset := mem_powerset.mpr inter_subset_right
  erw [Finset.sum_apply, sum_eq_single_of_mem (x ∩ E) hx]
  · simp only [matrixUnit_apply, ite_true]
    congr 1
    ext i
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  · intro b _ hb
    simp [matrixUnit_apply, Ne.symm hb]

theorem le_orbit (E : Finset V) (W : Sub V) : W ≤ orbit E W := by
  intro ψ hψ
  rw [← sum_matrixUnit_diag E ψ]
  exact Submodule.sum_mem _ fun _ ha =>
    matrixUnit_mem_orbit (mem_powerset.mp ha) (mem_powerset.mp ha) hψ

theorem freed_le (E : Finset V) (W : Sub V) : freed E W ≤ W :=
  (le_orbit E _).trans (orbit_le_iff_le_freed.mpr le_rfl)

theorem orbit_mono (h : W ≤ W') : orbit E W ≤ orbit E W' :=
  orbit_le_iff_le_freed.mpr (h.trans (orbit_le_iff_le_freed.mp le_rfl))

theorem freed_mono (h : W ≤ W') : freed E W ≤ freed E W' :=
  orbit_le_iff_le_freed.mp ((orbit_le_iff_le_freed.mpr le_rfl).trans h)

theorem shadow_mono (h : W ≤ W') : shadow E W ≤ shadow E W' :=
  iSup₂_mono fun _ _ => Submodule.map_mono h

@[simp] theorem matrixUnit_empty (ψ : Ket V) : matrixUnit ∅ ∅ ∅ ψ = ψ := by
  funext x
  simp [matrixUnit_apply]

@[simp] theorem orbit_empty (W : Sub V) : orbit ∅ W = W := by
  refine le_antisymm (orbit_le_iff.mpr ?_) (le_orbit _ _)
  simp

@[simp] theorem freed_empty (W : Sub V) : freed ∅ W = W :=
  le_antisymm (freed_le _ _) (orbit_le_iff_le_freed.mp (orbit_empty W).le)

theorem sdiff_union_inter_eq (x : Finset V) (hb : b ⊆ E) :
    ((x \ E) ∪ b) ∩ E = b := by
  ext i
  have hi : i ∈ b → i ∈ E := fun h => hb h
  simp only [mem_inter, mem_union, mem_sdiff]
  tauto

theorem sdiff_union_sdiff_eq (x : Finset V) (hb : b ⊆ E) :
    ((x \ E) ∪ b) \ E = x \ E := by
  ext i
  have hi : i ∈ b → i ∈ E := fun h => hb h
  simp only [mem_union, mem_sdiff]
  tauto

theorem fiberRead_shadow (hFE : F ⊆ E) (hb : b ⊆ F) (hψ : ψ ∈ shadow E W) :
    fiberRead F b ψ = ψ := by
  have h : shadow E W ≤ LinearMap.ker (fiberRead F b - LinearMap.id) := by
    refine iSup₂_le fun c _ => ?_
    rintro _ ⟨v, _, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    funext x
    simp only [fiberRead_apply]
    have hdiff : ((x \ F) ∪ b) \ E = x \ E := by
      ext i
      have h1 : i ∈ b → i ∈ F := fun hi => hb hi
      have h2 : i ∈ F → i ∈ E := fun hi => hFE hi
      simp only [mem_union, mem_sdiff]
      tauto
    rw [hdiff]
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] using h hψ

theorem matrixUnit_mul (hb : b ⊆ E) (ψ : Ket V) :
    matrixUnit E a b (matrixUnit E c d ψ) = if b = c then matrixUnit E a d ψ else 0 := by
  funext x
  simp only [matrixUnit_apply, sdiff_union_inter_eq x hb, sdiff_union_sdiff_eq x hb]
  by_cases h : b = c <;> simp [h, matrixUnit_apply]

theorem orbit_orbit (E : Finset V) (W : Sub V) : orbit E (orbit E W) = orbit E W := by
  refine le_antisymm (orbit_le_iff.mpr ?_) (le_orbit _ _)
  intro a ha b hb v hv
  suffices h : orbit E W ≤ (orbit E W).comap (matrixUnit E a b) from h hv
  refine orbit_le_iff.mpr ?_
  intro c _ d hd ψ hψ
  rw [Submodule.mem_comap, matrixUnit_mul hb]
  split
  · exact matrixUnit_mem_orbit ha hd hψ
  · exact zero_mem _

theorem orbit_freed_le (E : Finset V) (W : Sub V) : orbit E (freed E W) ≤ W :=
  orbit_le_iff_le_freed.mpr le_rfl

theorem orbit_freed (E : Finset V) (W : Sub V) : orbit E (freed E W) = freed E W := by
  refine le_antisymm (orbit_le_iff_le_freed.mp ?_) (le_orbit _ _)
  rw [orbit_orbit]
  exact orbit_freed_le _ _

theorem freed_freed (E : Finset V) (W : Sub V) : freed E (freed E W) = freed E W :=
  le_antisymm (freed_le _ _) (orbit_le_iff_le_freed.mp (orbit_freed _ _).le)

theorem freed_orbit (E : Finset V) (W : Sub V) : freed E (orbit E W) = orbit E W :=
  le_antisymm (freed_le _ _) (orbit_le_iff_le_freed.mp (orbit_orbit _ _).le)

theorem matrixUnit_mem_freed (ha : a ⊆ E) (hb : b ⊆ E) (hψ : ψ ∈ freed E W) :
    matrixUnit E a b ψ ∈ freed E W :=
  (orbit_freed E W).le (matrixUnit_mem_orbit ha hb hψ)

/-! ## Disjoint operations -/

theorem fiberRead_union (h : Disjoint E F) (hb : b ⊆ E) (d : Finset V) (ψ : Ket V) :
    fiberRead (E ∪ F) (b ∪ d) ψ = fiberRead E b (fiberRead F d ψ) := by
  funext x
  simp only [fiberRead_apply]
  congr 1
  ext i
  have hi : i ∈ b → i ∉ F := fun h' => Finset.disjoint_left.mp h (hb h')
  simp only [mem_union, mem_sdiff]
  tauto

theorem fiberRead_comm (h : Disjoint E F) (hb : b ⊆ E) (hd : d ⊆ F) (ψ : Ket V) :
    fiberRead E b (fiberRead F d ψ) = fiberRead F d (fiberRead E b ψ) := by
  rw [← fiberRead_union h hb, ← fiberRead_union h.symm hd, union_comm E F, union_comm b d]

theorem fiberRead_mask_comm (h : Disjoint E F) (hb : b ⊆ E) (c : Finset V) (ψ : Ket V) :
    fiberRead E b (fiberMask F c ψ) = fiberMask F c (fiberRead E b ψ) := by
  funext x
  have hx : ((x \ E) ∪ b) ∩ F = x ∩ F := by
    ext i
    have hi : i ∈ E → i ∉ F := fun h' => Finset.disjoint_left.mp h h'
    have hi' : i ∈ b → i ∈ E := fun h' => hb h'
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  simp only [fiberRead_apply, fiberMask_apply, hx]

theorem fiberRead_matrixUnit_comm (h : Disjoint E F) (hb : b ⊆ E) (hd : d ⊆ F)
    (c : Finset V) (ψ : Ket V) :
    fiberRead E b (matrixUnit F c d ψ) = matrixUnit F c d (fiberRead E b ψ) := by
  simp only [matrixUnit, LinearMap.comp_apply, fiberRead_mask_comm h hb, fiberRead_comm h hb hd]

theorem contract_matrixUnit_comm (h : Disjoint E F) (_ha : a ⊆ F) (hb : b ⊆ F)
    (u ψ : Ket V) :
    contract E u (matrixUnit F a b ψ) = matrixUnit F a b (contract E u ψ) := by
  rw [contract_eq_sum, contract_eq_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, fiberRead_matrixUnit_comm h (mem_powerset.mp hi) hb]

theorem contract_fiberRead_comm (h : Disjoint E F) (hb : b ⊆ F) (u ψ : Ket V) :
    contract E u (fiberRead F b ψ) = fiberRead F b (contract E u ψ) := by
  rw [contract_eq_sum, contract_eq_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, fiberRead_comm h (mem_powerset.mp hi) hb]

theorem contract_fiberMask_comm (h : Disjoint E F) (a : Finset V) (u ψ : Ket V) :
    contract E u (fiberMask F a ψ) = fiberMask F a (contract E u ψ) := by
  rw [contract_eq_sum, contract_eq_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, fiberRead_mask_comm h (mem_powerset.mp hi)]

theorem contract_comm (h : Disjoint E F) (u v ψ : Ket V) :
    contract E u (contract F v ψ) = contract F v (contract E u ψ) := by
  rw [contract_eq_sum F, contract_eq_sum F, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_smul, contract_fiberRead_comm h (mem_powerset.mp hi)]

private theorem inter_union_iff (h : Disjoint E F) (ha : a ⊆ E) (hc : c ⊆ F)
    (x : Finset V) :
    x ∩ (E ∪ F) = a ∪ c ↔ x ∩ E = a ∧ x ∩ F = c := by
  constructor
  · intro hx
    constructor <;> ext i <;> have hi := Finset.ext_iff.mp hx i <;>
      have he : i ∈ E → i ∉ F := fun ht => Finset.disjoint_left.mp h ht
    all_goals
      have hi' : i ∈ a → i ∈ E := fun ht => ha ht
      have hi'' : i ∈ c → i ∈ F := fun ht => hc ht
      simp only [mem_union, mem_inter] at hi ⊢
      tauto
  · rintro ⟨rfl, rfl⟩
    ext i
    simp only [mem_inter, mem_union]
    tauto

theorem fiberMask_union (h : Disjoint E F) (ha : a ⊆ E) (hc : c ⊆ F) (ψ : Ket V) :
    fiberMask (E ∪ F) (a ∪ c) ψ = fiberMask E a (fiberMask F c ψ) := by
  funext x
  by_cases hx : x ∩ E = a <;> simp [fiberMask_apply, inter_union_iff h ha hc, hx]

theorem matrixUnit_union (h : Disjoint E F) (ha : a ⊆ E) (hb : b ⊆ E)
    (hc : c ⊆ F) (_hd : d ⊆ F) (ψ : Ket V) :
    matrixUnit (E ∪ F) (a ∪ c) (b ∪ d) ψ = matrixUnit E a b (matrixUnit F c d ψ) := by
  simp only [matrixUnit, LinearMap.comp_apply, fiberMask_union h ha hc,
    fiberRead_union h hb, fiberRead_mask_comm h hb]

theorem matrixUnit_comm (h : Disjoint E F) (ha : a ⊆ E) (hb : b ⊆ E)
    (hc : c ⊆ F) (hd : d ⊆ F) (ψ : Ket V) :
    matrixUnit E a b (matrixUnit F c d ψ) = matrixUnit F c d (matrixUnit E a b ψ) := by
  rw [← matrixUnit_union h ha hb hc hd, ← matrixUnit_union h.symm hc hd ha hb,
    union_comm E F, union_comm a c, union_comm b d]

theorem matrixUnit_union_split (h : Disjoint E F) (ha : a ⊆ E ∪ F) (hb : b ⊆ E ∪ F)
    (ψ : Ket V) : matrixUnit (E ∪ F) a b ψ =
      matrixUnit E (a ∩ E) (b ∩ E) (matrixUnit F (a ∩ F) (b ∩ F) ψ) := by
  have split {t : Finset V} (ht : t ⊆ E ∪ F) : (t ∩ E) ∪ (t ∩ F) = t := by
    ext i
    have h' : i ∈ t → i ∈ E ∨ i ∈ F := fun hi => mem_union.mp (ht hi)
    simp only [mem_union, mem_inter]
    tauto
  rw [← matrixUnit_union h inter_subset_right inter_subset_right
    inter_subset_right inter_subset_right, split ha, split hb]

theorem orbit_union (h : Disjoint E F) (W : Sub V) : orbit (E ∪ F) W = orbit E (orbit F W) := by
  apply le_antisymm
  · refine orbit_le_iff.mpr fun a ha b hb ψ hψ => ?_
    rw [matrixUnit_union_split h ha hb]
    exact matrixUnit_mem_orbit inter_subset_right inter_subset_right
      (matrixUnit_mem_orbit inter_subset_right inter_subset_right hψ)
  · refine orbit_le_iff.mpr fun a ha b hb v hv => ?_
    suffices H : orbit F W ≤ (orbit (E ∪ F) W).comap (matrixUnit E a b) from H hv
    refine orbit_le_iff.mpr fun c hc d hd ψ hψ => ?_
    rw [Submodule.mem_comap, ← matrixUnit_union h ha hb hc hd]
    exact matrixUnit_mem_orbit (union_subset_union ha hc) (union_subset_union hb hd) hψ

theorem freed_union (h : Disjoint E F) (W : Sub V) : freed (E ∪ F) W = freed E (freed F W) := by
  apply le_antisymm
  · rw [← orbit_le_iff_le_freed, ← orbit_le_iff_le_freed, ← orbit_union h.symm,
      union_comm F E]
    exact orbit_freed_le _ _
  · rw [← orbit_le_iff_le_freed, union_comm E F, orbit_union h.symm, orbit_le_iff_le_freed,
      orbit_le_iff_le_freed]

theorem orbit_mono_sites (h : E ⊆ F) : orbit E W ≤ orbit F W := by
  have hd : Disjoint E (F \ E) := disjoint_sdiff_self_right
  calc
    orbit E W ≤ orbit E (orbit (F \ E) W) := orbit_mono (le_orbit _ _)
    _ = orbit F W := by rw [← orbit_union hd, union_sdiff_of_subset h]

theorem freed_anti_sites (h : E ⊆ F) : freed F W ≤ freed E W :=
  orbit_le_iff_le_freed.mp ((orbit_mono_sites h).trans (orbit_freed_le F W))

theorem matrixUnit_mem_orbit_of_subset (h : F ⊆ E) (ha : a ⊆ F) (hb : b ⊆ F)
    (hψ : ψ ∈ orbit E W) : matrixUnit F a b ψ ∈ orbit E W :=
  (orbit_orbit E W).le (orbit_mono_sites h (matrixUnit_mem_orbit ha hb hψ))

theorem matrixUnit_mem_freed_of_subset (h : F ⊆ E) (ha : a ⊆ F) (hb : b ⊆ F)
    (hψ : ψ ∈ freed E W) : matrixUnit F a b ψ ∈ freed E W :=
  (orbit_freed E W).le (orbit_mono_sites h (matrixUnit_mem_orbit ha hb hψ))

end QubitThreshold
