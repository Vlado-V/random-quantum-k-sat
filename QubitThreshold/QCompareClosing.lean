/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCompareProduct
public import QubitThreshold.QWindowLimitsClosing
public import QubitThreshold.QPattern

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic closing families

For a selected word, put all the mass on the family of full-size masks
inside its marked set. For every other word use the empty family.
The product of the no-hit factors is then exactly the indicator that
one clause closes none of the selected words.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

namespace Compare

variable {n k q r p : ℕ} [NeZero q] {x : Fin p → Word q (Fin n)}
    {A : Finset (Fin p)} {s : Fin p → Finset (Fin n)}

/-- The family used in the final batch for each word. -/
def closingFamily (k : ℕ) (A : Finset (Fin p)) (s : Fin p → Finset (Fin n)) (i : Fin p) :
    Masks n := if i ∈ A then (s i).powersetCard (cutoff k) else ∅

def closingLaw (k : ℕ) (A : Finset (Fin p)) (s : Fin p → Finset (Fin n)) (i : Fin p) :
    Masks n → ℝ := pointLaw (closingFamily k A s i)

theorem closing_isLaw (k : ℕ) (A : Finset (Fin p)) (s : Fin p → Finset (Fin n)) (i : Fin p) :
    IsLaw (closingLaw k A s i) := isLaw_pointLaw _

omit [NeZero q] in
theorem closing_support
    (hs : ∀ i ∈ A, s i ⊆ eligible k x i ∧ (s i).card = goalSize n k)
    (i : Fin p) (S : Masks n) (hi : closingLaw k A s i S ≠ 0) :
    (∀ W ∈ S, W ⊆ eligible k x i ∧ W.card ≤ cutoff k) ∧
    ∃ M : Finset (Fin n), M.card ≤ goalSize n k ∧ ∀ W ∈ S, W.card ≤ cutoff k ∧ W ⊆ M := by
  have he : S = closingFamily k A s i := by
    by_contra hne
    exact hi (ite_eq_right hne)
  subst S
  unfold closingFamily
  by_cases h : i ∈ A
  · rw [ite_eq_left h]
    refine ⟨?_, s i, (hs i h).2.le, ?_⟩
    · intro W hW
      obtain ⟨hw, hc⟩ := mem_powersetCard.mp hW
      exact ⟨hw.trans (hs i h).1, hc.le⟩
    · intro W hW
      obtain ⟨hw, hc⟩ := mem_powersetCard.mp hW
      exact ⟨hc.le, hw⟩
  · rw [ite_eq_right h]
    exact ⟨by simp, ∅, by simp, by simp⟩

theorem closing_product (x : Fin p → Word q (Fin n)) (A : Finset (Fin p))
    (s : Fin p → Finset (Fin n)) (B : Clause n k q r) :
    (∏ i, (1 - mass (closingLaw k A s i) (hits B (x i)))) =
      1 - if ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k)) then (1 : ℝ) else 0 := by
  by_cases h : ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k))
  · rw [ite_eq_left h, sub_self]
    obtain ⟨i, hi, hh⟩ := h
    refine prod_eq_zero (mem_univ i) ?_
    rw [closingLaw, mass_pointLaw, closingFamily, ite_eq_left hi, ite_eq_left hh, sub_self]
  · rw [ite_eq_right h, sub_zero]
    refine prod_eq_one ?_
    intro i _
    have hn : ¬ hits B (x i) (closingFamily k A s i) := by
      unfold closingFamily
      split
      · next hi => exact fun hh => h ⟨i, hi, hh⟩
      · simp [hits]
    rw [closingLaw, mass_pointLaw, ite_eq_right hn, sub_zero]

theorem closing_expect (hk : k ≤ n) (x : Fin p → Word q (Fin n)) (A : Finset (Fin p))
    (s : Fin p → Finset (Fin n)) :
    (𝔼 B : Clause n k q r, ∏ i, (1 - mass (closingLaw k A s i) (hits B (x i)))) =
      1 - qprob (fun B : Clause n k q r =>
        ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k))) := by
  have : Nonempty (Edge n k) := edge_nonempty hk
  simp only [closing_product, expect_sub_distrib, Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card, qprob_eq_sum]

theorem closing_linear (h : WindowSize k) (hn : 1000 * k ≤ n) (hq : 2 ≤ q)
    (hr : 1 ≤ r) (hs : ∀ i ∈ A, s i ⊆ eligible k x i ∧ (s i).card = goalSize n k) :
    (A.card : ℝ) * k / scale q r k ≤
      ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (closingLaw k A s i) := by
  have hkn : k ≤ n := by omega
  have hL : 0 < scale q r k := by unfold scale; positivity
  calc
    _ = ∑ _i ∈ A, (1 / scale q r k) * k := by
      rw [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ∑ i ∈ A, 𝔼 B : Clause n k q r, linB B (x i) (closingLaw k A s i) := by
      refine sum_le_sum ?_
      intro i hi
      rw [closingLaw, expect_linB_pointLaw hq hkn, closingFamily, ite_eq_left hi]
      apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hL.le)
      apply (h.closing hn).trans
      have hc (W) (hW : W ∈ (s i).powersetCard (cutoff k)) :
          (k.choose W.card : ℝ) / n.choose W.card =
          (k.choose (cutoff k) : ℝ) / n.choose (cutoff k) := by
        rw [(mem_powersetCard.mp hW).2]
      rw [sum_congr rfl hc, sum_const, card_powersetCard, (hs i hi).2,
        nsmul_eq_mul, ← mul_div_assoc, mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      expect_nonneg fun B _ => lin_nonneg (closing_isLaw k A s i) B (x i)

end Compare

end RandomQSAT
end
