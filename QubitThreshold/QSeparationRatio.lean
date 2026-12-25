/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSeparationEligible

/-! # Comparing two mismatch masks in a common clause row -/

@[expose] public section

open Finset
namespace RandomQSAT

variable {q n k r : ℕ} {W Y : Finset (Fin n)}

/-- An upper bound on the ratio of mask weights when a row is shared. -/
noncomputable def overlapRatio (x y : Word q (Fin n)) (W f : Finset (Fin n)) : ℝ :=
  (2 : ℝ)^((differences x y ∩ W).card) * (1/2 : ℝ)^(f ∩ (differences x y \ W)).card

theorem overlapRatio_nonneg (x y : Word q (Fin n)) (W f : Finset (Fin n)) :
    0 ≤ overlapRatio x y W f := by
  unfold overlapRatio
  positivity

/-- An old mismatch survives at sites where the words agree, and a new mismatch
is forced at each site of disagreement outside the old mask. -/
theorem matchMask_count [NeZero q] {B : Clause n k q r} {a b : Word q (Fin n)}
    {l : Fin r} (hq : 2 ≤ q) (ha : matchMask B a l W) (hb : matchMask B b l Y) :
    W.card + (B.1.val ∩ (differences a b \ W)).card ≤
      (differences a b ∩ W).card + Y.card := by
  let D := differences a b
  have hprev : W \ D ⊆ Y := by
    intro v hv
    obtain ⟨hvW, hvD⟩ := mem_sdiff.mp hv
    have he : a v = b v := not_not.mp (fun h => hvD (mem_differences.mpr h))
    by_contra hvY
    have h := (ha.2 v (ha.1 hvW)).symm.trans (hb.2 v (ha.1 hvW))
    rw [ite_eq_left hvW, ite_eq_right hvY, he] at h
    have hn : b v - 1 ≠ b v := by simp [show q ≠ 1 by omega]
    exact hn h
  have hnew : B.1.val ∩ (D \ W) ⊆ Y := by
    intro v hv
    obtain ⟨hvB, h⟩ := mem_inter.mp hv
    obtain ⟨hvD, hvW⟩ := mem_sdiff.mp h
    by_contra hvY
    have he := (ha.2 v hvB).symm.trans (hb.2 v hvB)
    rw [ite_eq_right hvW, ite_eq_right hvY] at he
    exact (mem_differences.mp hvD) he
  have hd : Disjoint (W \ D) (B.1.val ∩ (D \ W)) :=
    disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h).2 (mem_sdiff.mp (mem_inter.mp h').2).1
  have hc := card_le_card (union_subset hprev hnew)
  rw [card_union_of_disjoint hd] at hc
  have hw := card_sdiff_add_card_inter W D
  rw [inter_comm] at hw
  change W.card + (B.1.val ∩ (D \ W)).card ≤ (D ∩ W).card + Y.card
  omega

theorem matchMask_ratio_le [NeZero q] {B : Clause n k q r} {a b : Word q (Fin n)}
    {l : Fin r} (hq : 2 ≤ q) (ha : matchMask B a l W) (hb : matchMask B b l Y) :
    (1/2 : ℝ)^Y.card / (1/2 : ℝ)^W.card ≤ overlapRatio a b W B.1.val := by
  have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (matchMask_count hq ha hb)
  rw [pow_add, pow_add] at h
  unfold overlapRatio
  simp only [one_div_pow]
  field_simp
  exact h.trans_eq (mul_comm _ _)

end RandomQSAT
