/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A weighted count of admissible masks

For an early mask there are at most `k + 1` choices for its portion outside
the marked set. Each subset of the marked sites in the support is counted
with weight `(1 / 10) ^ h`, where `h` is its size. The resulting binomial
factor has base `1 + 1 / 10` regardless of the size of the support.
-/

@[expose] public section

open Finset

namespace RandomQSAT.MaskMoment

variable {α : Type}

/-- Bound the number of subsets of size at most `h` by a weighted binomial expansion. -/
private theorem small_subsets_le (B : Finset α) (h : ℕ) :
    ((B.powerset.filter fun T => T.card ≤ h).card : ℝ) ≤
      10 ^ h * (1 + 1 / 10 : ℝ) ^ B.card := by
  let C := B.powerset.filter fun T => T.card ≤ h
  calc
    _ = ∑ _T ∈ C, (1 : ℝ) := by simp [C]
    _ ≤ ∑ T ∈ C, (10 : ℝ) ^ h * (1 / 10) ^ T.card := by
      refine sum_le_sum fun T hT => ?_
      have he : T.card ≤ h := (mem_filter.mp hT).2
      rw [one_div_pow, ← mul_div_assoc, mul_one]
      exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) he)
    _ ≤ ∑ T ∈ B.powerset, (10 : ℝ) ^ h * (1 / 10) ^ T.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by
      rw [← mul_sum]
      simpa only [prod_const] using congrArg (fun x : ℝ => (10 : ℝ) ^ h * x)
        (prod_one_add (f := fun _ : α => (1 / 10 : ℝ)) B).symm

variable [DecidableEq α]

/-- Split every early mask into its portions off and on the marked sites. -/
theorem early_count_le (A : Finset (Finset α)) (f S : Finset α) (h : ℕ)
    (hA : ∀ W ∈ A, W.card ≤ h ∧ (W \ S).card ≤ 1) :
    ((A.filter fun W => W ⊆ f).card : ℝ) ≤
      (f.card + 1 : ℝ) * 10 ^ h * (1 + 1 / 10 : ℝ) ^ (f ∩ S).card := by
  let C := insert ∅ (f.image fun v => ({v} : Finset α))
  let D := (f ∩ S).powerset.filter fun T => T.card ≤ h
  have hC : C.card ≤ f.card + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
  have hsub : (A.filter fun W => W ⊆ f).card ≤ (C ×ˢ D).card := by
    refine card_le_card_of_injOn (fun W => (W \ S, W ∩ S)) ?_ ?_
    · intro W hW
      obtain ⟨hWA, hWf⟩ := mem_filter.mp hW
      obtain ⟨hsize, hoff⟩ := hA W hWA
      refine mem_product.mpr ⟨?_, mem_filter.mpr ⟨mem_powerset.mpr
        (inter_subset_inter hWf (Subset.refl _)), (card_le_card inter_subset_left).trans hsize⟩⟩
      rcases (W \ S).eq_empty_or_nonempty with he | hne
      · exact mem_insert.mpr (.inl he)
      obtain ⟨v, hv⟩ := hne
      have he : W \ S = {v} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hv)
        exact fun w hw => mem_singleton.mpr (card_le_one_iff.mp hoff hw hv)
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨v, hWf (mem_sdiff.mp hv).1, he.symm⟩))
    · intro W _ W' _ he
      simpa only [sdiff_union_inter] using
        congrArg (fun p : Finset α × Finset α => p.1 ∪ p.2) he
  rw [card_product] at hsub
  calc
    _ ≤ (C.card : ℝ) * D.card := by exact_mod_cast hsub
    _ ≤ (f.card + 1 : ℝ) * (10 ^ h * (1 + 1 / 10 : ℝ) ^ (f ∩ S).card) :=
      mul_le_mul (by exact_mod_cast hC) (small_subsets_le (f ∩ S) h)
        (by positivity) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- Late masks are entirely contained in the marked sites. -/
theorem late_count_le (A : Finset (Finset α)) (f S : Finset α) (hA : ∀ W ∈ A, W ⊆ S) :
    ((A.filter fun W => W ⊆ f).card : ℝ) ≤ (2 : ℝ) ^ (f ∩ S).card := by
  have hsub : (A.filter fun W => W ⊆ f) ⊆ (f ∩ S).powerset := by
    intro W hW
    obtain ⟨hWA, hWf⟩ := mem_filter.mp hW
    exact mem_powerset.mpr (subset_inter hWf (hA W hWA))
  have h := card_le_card hsub
  rw [card_powerset] at h
  exact_mod_cast h

end RandomQSAT.MaskMoment
