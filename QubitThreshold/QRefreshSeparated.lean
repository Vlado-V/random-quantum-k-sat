/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QRefreshDefs
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.Ring

/-!
# Extracting separated words from a refresh path

On disjoint blocks, every site changed at a retained step witnesses a
disagreement between all earlier words and all later words. Summing these
disjoint changes gives the required Hamming distance in retained order.
-/

@[expose] public section
noncomputable section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

variable {q n k P : ℕ}

/-- Sites of a block whose fresh letters differ from the initial letters. -/
def refreshChanges (S : Finset (Fin n)) (x y : Word q (Fin n)) : Finset (Fin n) :=
  S.filter fun v => x v ≠ y v

/-- Steps whose number of changes meets the separation threshold. -/
def refreshGood (k : ℕ) (S : Fin P → Finset (Fin n)) (x : Word q (Fin n))
    (y : Fin P → Word q (Fin n)) : Finset (Fin P) :=
  univ.filter fun i => 250 * (n : ℝ) / k ≤ ((refreshChanges (S i) x (y i)).card : ℝ)

private theorem refreshPath_letter {S : Fin P → Finset (Fin n)}
    (hdis : Pairwise (Function.onFun Disjoint S)) (x : Word q (Fin n))
    (y : Fin P → Word q (Fin n)) {i : Fin P} {v : Fin n} (hv : v ∈ S i) (j : ℕ) :
    refreshPath S x y j v = if i.val < j then y i v else x v := by
  induction j with
  | zero => simp [refreshPath]
  | succ j ih =>
    rw [refreshPath]
    by_cases hj : j < P
    · rw [dite_eq_left hj, refresh]
      by_cases hij : i = ⟨j, hj⟩
      · subst i
        simp [hv]
      · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
        rw [ite_eq_right (disjoint_left.mp (hdis hij) hv), ih]
        simp only [show i.val < j + 1 ↔ i.val < j by omega]
    · rw [dite_eq_right hj, ih, ite_eq_left (show i.val < j by omega),
        ite_eq_left (show i.val < j + 1 by omega)]

private theorem refresh_distance {S : Fin P → Finset (Fin n)}
    (hdis : Pairwise (Function.onFun Disjoint S)) (x : Word q (Fin n))
    (y : Fin P → Word q (Fin n)) {p : ℕ} (s : Fin p ↪o Fin P)
    (hs : ∀ i, s i ∈ refreshGood k S x y) (i j : Fin p) (hij : i ≤ j) :
    250 * (Nat.dist i.val j.val : ℝ) * n / k ≤
      ((univ.filter fun v => refreshPath S x y ((s i).val + 1) v ≠
        refreshPath S x y ((s j).val + 1) v).card : ℝ) := by
  let D := fun l => refreshChanges (S (s l)) x (y (s l))
  have hpair : (↑(Ioc i j) : Set (Fin p)).PairwiseDisjoint D := by
    intro a _ b _ hab
    exact (hdis (s.injective.ne hab)).mono (filter_subset _ _) (filter_subset _ _)
  have hsub : (Ioc i j).biUnion D ⊆ univ.filter fun v =>
      refreshPath S x y ((s i).val + 1) v ≠ refreshPath S x y ((s j).val + 1) v := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv
    have h₁ : (s i).val < (s a).val := s.strictMono (mem_Ioc.mp ha).1
    have h₂ : (s a).val ≤ (s j).val := s.monotone (mem_Ioc.mp ha).2
    obtain ⟨hv', hne⟩ := mem_filter.mp hva
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [refreshPath_letter hdis x y hv', refreshPath_letter hdis x y hv',
      ite_eq_right (show ¬ (s a).val < (s i).val + 1 by omega),
      ite_eq_left (show (s a).val < (s j).val + 1 by omega)]
    exact hne
  have hsum := sum_le_sum (s := Ioc i j)
    (fun a _ => show 250 * (n : ℝ) / k ≤ (D a).card from (mem_filter.mp (hs a)).2)
  rw [sum_const, nsmul_eq_mul, Fin.card_Ioc, ← Nat.cast_sum, ← card_biUnion hpair] at hsum
  rw [Nat.dist_eq_sub_of_le hij]
  exact le_trans (by ring_nf; exact le_rfl) (hsum.trans (Nat.cast_le.mpr (card_le_card hsub)))

/-- List the words immediately after the good steps in their original order. -/
theorem refresh_separated {S : Fin P → Finset (Fin n)}
    (hdis : Pairwise (Function.onFun Disjoint S)) (k : ℕ) (x : Word q (Fin n))
    (y : Fin P → Word q (Fin n)) :
    ∃ z : Fin (refreshGood k S x y).card → Word q (Fin n), SeparatedWords k z ∧
      ∀ A : Finset (Word q (Fin n)), (∀ j ≤ P, refreshPath S x y j ∈ A) → ∀ i, z i ∈ A := by
  let s := (refreshGood k S x y).orderEmbOfFin rfl
  have hs : ∀ i, s i ∈ refreshGood k S x y := orderEmbOfFin_mem _ rfl
  refine ⟨fun i => refreshPath S x y ((s i).val + 1), ?_, fun _ h i => h _ (s i).isLt⟩
  intro i j _
  rcases le_total i j with hij | hij
  · exact refresh_distance hdis x y s hs i j hij
  · have hh := refresh_distance hdis x y s hs j i hij
    rw [Nat.dist_comm] at hh
    simpa only [ne_comm] using hh

end RandomQSAT
end
