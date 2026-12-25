/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPathDefs
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-! # Disjoint refresh blocks

Start from any packing of the blocks and randomize its coordinates with one
uniform permutation. Each block is marginally uniform over the relevant slice.
-/

@[expose] public section
noncomputable section

namespace RandomQSAT
open QubitThreshold Finset
variable {n q s P : ℕ}

/-- Embed the rectangular list of sites into the ambient vertex set. -/
def blockPacking (hfit : P * s ≤ n) : Fin P × Fin s ↪ Fin n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hfit))

/-- One row of the initial block packing. -/
def packedBlock (hfit : P * s ≤ n) (i : Fin P) : Finset (Fin n) :=
  univ.map ((Function.Embedding.sectR i (Fin s)).trans (blockPacking hfit))

/-- Randomize a fixed collection of disjoint blocks by relabelling the sites. -/
def permutedBlocks (hfit : P * s ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin P) :
    Finset (Fin n) :=
  (packedBlock hfit i).map π.toEmbedding

theorem permutedBlocks_card (hfit : P * s ≤ n) (π : Equiv.Perm (Fin n)) (i : Fin P) :
    (permutedBlocks hfit π i).card = s := by
  simp [permutedBlocks, packedBlock]

theorem permutedBlocks_disjoint (hfit : P * s ≤ n) (π : Equiv.Perm (Fin n)) :
    Pairwise (Function.onFun Disjoint (permutedBlocks hfit π)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro v hi hj
  unfold permutedBlocks packedBlock at hi hj
  obtain ⟨a, _, ha⟩ := mem_map.mp (mem_map_equiv.mp hi)
  obtain ⟨b, _, hb⟩ := mem_map.mp (mem_map_equiv.mp hj)
  have h : blockPacking hfit (i, a) = blockPacking hfit (j, b) := ha.trans hb.symm
  exact hij (congrArg Prod.fst ((blockPacking hfit).injective h))

private def permuteEdges (π : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n s) where
  toFun B := ⟨B.val.map π.toEmbedding, by rw [card_map, B.property]⟩
  invFun B := ⟨B.val.map π.symm.toEmbedding, by rw [card_map, B.property]⟩
  left_inv B := by
    apply Subtype.ext
    ext v
    simp [mem_map_equiv]
  right_inv B := by
    apply Subtype.ext
    ext v
    simp [mem_map_equiv]

private theorem permuteBlocks_sum_eq {B T : Finset (Fin n)} (h : B.card = T.card)
    (g : Finset (Fin n) → ℝ) :
    (∑ π : Equiv.Perm (Fin n), g (B.map π.toEmbedding)) =
      ∑ π : Equiv.Perm (Fin n), g (T.map π.toEmbedding) := by
  let e : B ≃ T := Finset.equivOfCardEq h
  let ρ := e.extendSubtype
  have he : B.map ρ.toEmbedding = T := by
    apply eq_of_subset_of_card_le _ (by rw [card_map, h])
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
    exact e.extendSubtype_mem a ha
  symm
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => ?_
  rw [← he, map_map]
  rfl

/-- Every block has the uniform marginal over all sets of the same size. -/
theorem permutedBlocks_mean (hfit : P * s ≤ n) (i : Fin P)
    (g : Finset (Fin n) → ℝ) :
    (∑ π, g (permutedBlocks hfit π i)) / Fintype.card (Equiv.Perm (Fin n)) =
      (∑ B : Edge n s, g B.val) / Fintype.card (Edge n s) := by
  have hc : (packedBlock hfit i).card = s := by simp [packedBlock]
  let _ : Nonempty (Edge n s) := ⟨⟨_, hc⟩⟩
  refine (div_eq_div_iff (Nat.cast_pos.mpr Fintype.card_pos).ne'
    (Nat.cast_pos.mpr Fintype.card_pos).ne').mpr ?_
  calc
    _ = ∑ B : Edge n s, ∑ π : Equiv.Perm (Fin n), g (B.val.map π.toEmbedding) := by
      rw [mul_comm]
      have he (B : Edge n s) :
          (∑ π, g (permutedBlocks hfit π i)) =
            ∑ π : Equiv.Perm (Fin n), g (B.val.map π.toEmbedding) :=
        permuteBlocks_sum_eq (hc.trans B.property.symm) g
      simp_rw [← he]
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm, mul_comm]
      have he (π : Equiv.Perm (Fin n)) :
          (∑ B : Edge n s, g (B.val.map π.toEmbedding)) = ∑ B : Edge n s, g B.val :=
        Fintype.sum_equiv (permuteEdges π) _ _ fun _ => rfl
      simp_rw [he]
      rw [sum_const, card_univ, nsmul_eq_mul]

/-- Although the blocks are dependent, the expected sum of their deficits
is exactly the number of steps times the one-block mean deficit. -/
theorem permutedBlocks_mean_deficit (hfit : P * s ≤ n) (F : Finset (Word q (Fin n))) :
    (∑ π, ∑ i, (∑ x ∈ F, fiberV F (permutedBlocks hfit π i) x) / F.card) /
      Fintype.card (Equiv.Perm (Fin n)) = P * avgV F s := by
  rw [sum_comm, Finset.sum_div]
  have he (i : Fin P) :
      (∑ π, (∑ x ∈ F, fiberV F (permutedBlocks hfit π i) x) / F.card) /
        Fintype.card (Equiv.Perm (Fin n)) = avgV F s :=
    permutedBlocks_mean hfit i (fun T => (∑ x ∈ F, fiberV F T x) / F.card)
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end RandomQSAT
end
