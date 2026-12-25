/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDeletionRank
public import QubitThreshold.IndependenceLinear

/-!
# Quantum deletion inequality

Keeping the clauses disjoint from a given support leaves a plane that
is free there. The rank lost on a smaller plane is bounded by the rank
on this free plane. Normalizing by the initial dimension gives the
one-clause inequality for the incidence comparison.
-/

@[expose] public section

open Finset Module

namespace RandomQSAT

variable {V I : Type} [DecidableEq V] [Fintype V] {q : ℕ}
  {R : I → Type} {W : Plane q V} {e : I → Finset V}
  {c : (i : I) → R i → Vec q V} {S A : Finset I}

theorem stableOn_clauseSpace {E : Finset V} (hw : StableOn E W)
    (hd : ∀ i ∈ S, Disjoint (e i) E) (hc : ∀ i ∈ S, ∀ a, LocalOn (e i) (c i a)) :
    StableOn E (clauseSpace W e c S) := by
  intro a b ψ hψ
  obtain ⟨hW, hg⟩ := mem_clauseSpace.mp hψ
  refine mem_clauseSpace.mpr ⟨hw a b ψ hW, fun i hi j => ?_⟩
  rw [contraction_localUnit_comm (hd i hi) (hc i hi j), hg i hi j, map_zero]

variable [DecidableEq I]

theorem clauseSpace_erase {i : I} (hi : i ∈ S) :
    clauseSpace W e c S = clauseSpace W e c (S.erase i) ⊓
      LinearMap.ker (rowContractions (e i) (c i)) := by
  apply le_antisymm
  · refine le_inf (clauseSpace_anti (erase_subset _ _)) fun ψ hψ => ?_
    exact LinearMap.mem_ker.mpr (funext (mem_clauseSpace.mp hψ |>.2 i hi))
  · intro ψ hψ
    obtain ⟨hψ', hψi⟩ := Submodule.mem_inf.mp hψ
    obtain ⟨hw, hg⟩ := mem_clauseSpace.mp hψ'
    refine mem_clauseSpace.mpr ⟨hw, fun j hj => ?_⟩
    rcases eq_or_ne j i with rfl | hji
    · exact fun a => congrFun (LinearMap.mem_ker.mp hψi) a
    · exact hg j (mem_erase.mpr ⟨hji, hj⟩)

variable [∀ i, Fintype (R i)]

/-- Unnormalized loss upon imposing one more clause. The number of rows
and the size of the support may vary across clauses. -/
theorem clauseSpace_deletion (hq : 0 < q) {i : I} (hi : i ∈ S) (he : (e i).Nonempty)
    (hw : StableOn (e i) W) (hc : ∀ j ∈ S, ∀ a, LocalOn (e j) (c j a))
    {p : ℝ} (hp : (Fintype.card (R i) : ℝ) ≤ p * (q : ℝ) ^ (e i).card) :
    (finrank ℂ (clauseSpace W e c (S.erase i)) : ℝ) -
      p * finrank ℂ (clauseSpace W e c (S.filter fun j => Disjoint (e j) (e i))) ≤
        finrank ℂ (clauseSpace W e c S) := by
  let D := S.filter fun j => Disjoint (e j) (e i)
  let T := clauseSpace W e c (S.erase i)
  let B := clauseSpace W e c D
  let f := rowContractions (e i) (c i)
  have hD : D ⊆ S.erase i := by
    intro j hj
    obtain ⟨hj', hd⟩ := mem_filter.mp hj
    refine mem_erase.mpr ⟨?_, hj'⟩
    rintro rfl
    obtain ⟨v, hv⟩ := he
    exact Finset.disjoint_left.mp hd hv hv
  have hTB : T ≤ B := clauseSpace_anti hD
  have hB : StableOn (e i) B := stableOn_clauseSpace hw
    (fun _ hj => (mem_filter.mp hj).2) (fun j hj => hc j (mem_filter.mp hj).1)
  have hr : (finrank ℂ (T.map f) : ℝ) ≤ p * finrank ℂ B := by
    refine le_trans ?_ (show (finrank ℂ (B.map f) : ℝ) ≤ p * finrank ℂ B from ?_)
    · exact_mod_cast (Submodule.finrank_mono (Submodule.map_mono hTB) :
        finrank ℂ (T.map f) ≤ finrank ℂ (B.map f))
    · apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (q : ℝ) ^ (e i).card by positivity)
      calc
        _ ≤ (Fintype.card (R i) : ℝ) * finrank ℂ B := by
          exact_mod_cast hB.rank_bound hq (hc i hi)
        _ ≤ (p * (q : ℝ) ^ (e i).card) * finrank ℂ B :=
          mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
        _ = _ := by rw [mul_comm p, mul_assoc]
  have hsplit : (finrank ℂ (clauseSpace W e c S) : ℝ) + finrank ℂ (T.map f) =
      finrank ℂ T := by
    rw [clauseSpace_erase hi]
    exact_mod_cast QubitThreshold.finrank_inf_ker_add_map T f
  exact sub_le_iff_le_add.mpr (hsplit.ge.trans (add_le_add_right hr _))

/-- Relative dimensions obey the deletion inequality for every subfamily. -/
theorem relDim_deletion {p : I → ℝ} (hq : 0 < q) (he : ∀ i ∈ A, (e i).Nonempty)
    (hw : ∀ i ∈ A, StableOn (e i) W)
    (hc : ∀ i ∈ A, ∀ a, LocalOn (e i) (c i a))
    (hp : ∀ i ∈ A, (Fintype.card (R i) : ℝ) ≤ p i * (q : ℝ) ^ (e i).card) :
    ∀ S ⊆ A, ∀ i ∈ S, relDim W e c (S.erase i) -
      p i * relDim W e c (S.filter fun j => Disjoint (e j) (e i)) ≤ relDim W e c S := by
  intro S hS i hi
  unfold relDim
  rw [← mul_div_assoc, ← sub_div]
  exact div_le_div_of_nonneg_right
    (clauseSpace_deletion hq hi (he i (hS hi)) (hw i (hS hi))
      (fun j hj => hc j (hS hj)) (hp i (hS hi))) (Nat.cast_nonneg _)

end RandomQSAT
