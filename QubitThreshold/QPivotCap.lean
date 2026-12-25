/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberDefs

/-!
# Truncation of exterior fibers

Keep at most one pivot per available equation in each exterior fiber. The
number retained, multiplied by the scale, accounts for the entire truncated
exponential moment of the fiber deficit.
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Pivot

variable {V : Type} [Fintype V] [DecidableEq V] {q r : ℕ}

private theorem capped_size (N : ℝ) (hr : 0 < r) (l : ℕ) :
    (l : ℝ) * min (N / r) (N / l) ≤ N / r * ((min r l : ℕ) : ℝ) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rcases le_total l r with hl | hl
  · rw [min_eq_right hl, mul_comm (N / r)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg l)
  · have hl' : 0 < (l : ℝ) := by exact_mod_cast hr.trans_le hl
    rw [min_eq_left hl, div_mul_cancel₀ _ hr'.ne']
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hl'.le).trans
      (mul_div_cancel₀ N hl'.ne').le

private theorem fiber_class {F : Finset (Word q V)} {E : Finset V}
    {G : Finset (Word q V)} (hG : G ∈ F.image (wordFiber F E)) (x : Word q V) :
    x ∈ G ↔ x ∈ F ∧ wordFiber F E x = G := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hG
  constructor
  · intro hx
    exact ⟨(mem_wordFiber.mp hx).1, wordFiber_eq hx⟩
  · rintro ⟨hx, he⟩
    rw [← he]
    exact self_mem_wordFiber E hx

/-- Truncate each fiber to its first `r` places, in any order. -/
theorem exists_capped (F : Finset (Word q V)) (E : Finset V) (hr : 0 < r) :
    ∃ B ⊆ F, (∀ x, (wordFiber B E x).card ≤ r) ∧
      (∑ x ∈ F, min (scale q r E.card) ((q : ℝ)^E.card / (wordFiber F E x).card)) ≤
        scale q r E.card * B.card := by
  classical
  choose keep hkeep hsize using fun G : Finset (Word q V) =>
    exists_subset_card_eq (min_le_right r G.card)
  let C := F.image (wordFiber F E)
  let B := C.biUnion keep
  have cover {x : Word q V} (hx : x ∈ B) : x ∈ F ∧ x ∈ keep (wordFiber F E x) := by
    obtain ⟨G, hG, hxG⟩ := mem_biUnion.mp hx
    obtain ⟨hxF, he⟩ := (fiber_class hG x).mp (hkeep G hxG)
    exact ⟨hxF, he.symm ▸ hxG⟩
  have disj : (C : Set (Finset (Word q V))).PairwiseDisjoint keep := by
    intro G hG G' hG' hne
    refine Finset.disjoint_left.mpr fun x hx hx' => hne ?_
    exact ((fiber_class hG x).mp (hkeep G hx)).2.symm.trans
      ((fiber_class hG' x).mp (hkeep G' hx')).2
  refine ⟨B, fun _ hx => (cover hx).1, ?_, ?_⟩
  · intro x
    have hsub : wordFiber B E x ⊆ keep (wordFiber F E x) := by
      intro y hy
      obtain ⟨hyB, he⟩ := mem_wordFiber.mp hy
      have hy' : y ∈ wordFiber F E x := mem_wordFiber.mpr ⟨(cover hyB).1, he⟩
      rw [← wordFiber_eq hy']
      exact (cover hyB).2
    exact (card_le_card hsub).trans ((hsize _).le.trans (min_le_left _ _))
  · have hmap : ∀ x ∈ F, wordFiber F E x ∈ C := fun x hx => mem_image_of_mem _ hx
    unfold B
    rw [← sum_fiberwise_of_maps_to hmap, card_biUnion disj, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun G hG => ?_
    have hg : F.filter (fun y => wordFiber F E y = G) = G := by
      ext y
      exact mem_filter.trans (fiber_class hG y).symm
    rw [hg, hsize]
    have hc : ∀ x ∈ G, wordFiber F E x = G := fun x hx => ((fiber_class hG x).mp hx).2
    refine (sum_congr rfl (g := fun _ => min (scale q r E.card) ((q : ℝ)^E.card / G.card))
      (fun x hx => by rw [hc x hx])).le.trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact capped_size _ hr G.card

end RandomQSAT.Pivot
