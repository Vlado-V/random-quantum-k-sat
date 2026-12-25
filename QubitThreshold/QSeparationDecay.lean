/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSeparationRatio
public import QubitThreshold.QCondEdge

/-!
# Exponential decay of shared-row contributions

Write `a = |D ∩ W|` and `d = |D|`. Eligibility implies `1000 a n ≤ k d`,
uniformly for both near and far words. Thus `|D ∖ W| ≥ d/2`, and the
cost `a log 2` fits within the decay available from sampling the remaining
sites. The resulting bound is geometric in the distance between the indices.
-/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT

variable {q n k p : ℕ} {x : Fin p → Word q (Fin n)} {W : Finset (Fin n)}

/-- The mask misses the disagreement set entirely in the near case. -/
theorem eligible_inter_bound (hk : 0 < k) (i j : Fin p)
    (he : W ⊆ eligible k x i) (hw : W.card ≤ cutoff k) :
    1000 * ((differences (x i) (x j) ∩ W).card : ℝ) * n ≤
      k * ((differences (x i) (x j)).card : ℝ) := by
  let D := differences (x i) (x j)
  by_cases hc : (D.card : ℝ) ≤ 1000 * cutoff k * n / k
  · have hd : D ∩ W = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr fun v hv hvW =>
        (mem_differences.mp hv) ((mem_eligible_iff.mp (he hvW)) j hc)
    change 1000 * ((D ∩ W).card : ℝ) * n ≤ k * (D.card : ℝ)
    rw [hd, card_empty, Nat.cast_zero, mul_zero, zero_mul]
    positivity
  · have h₁ : ((D ∩ W).card : ℝ) ≤ cutoff k :=
      Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hw)
    have h₂ := (div_lt_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp (lt_of_not_ge hc)
    rw [mul_comm (D.card : ℝ)] at h₂
    refine le_trans ?_ h₂.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity)

private theorem decay_scalar {a b d h k n t : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hh : 0 ≤ h) (hw : 2 * h ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : b + a = d)
    (hc : 1000 * a * n ≤ k * d) (hs : 250 * t * n ≤ d * k) :
    a * Real.log 2 + -(k - h) * b / (2 * (n - h)) ≤ -25 * t := by
  have hn := hk.trans_le hkn
  have hd₀ : 0 ≤ d := by linarith
  have hab : d ≤ 2 * b := by
    have ha' : 1000 * a * k ≤ k * d :=
      (mul_le_mul_of_nonneg_left hkn (by positivity : 0 ≤ 1000 * a)).trans hc
    rw [mul_comm (1000 * a)] at ha'
    have := (mul_le_mul_iff_right₀ hk).mp ha'
    linarith
  have h₁ : k * d / 4 ≤ (k - h) * b := by
    nlinarith [mul_le_mul_of_nonneg_left hab hk.le, mul_le_mul_of_nonneg_right hw hb]
  have h₂ : 0 < n - h := by linarith
  have h₃ : k * d / 8 ≤ (k - h) * b / (2 * (n - h)) * n := by
    have hk' : 0 ≤ k - h := by linarith
    refine le_trans (b := (k - h) * b / (2 * (n - h)) * (n - h)) ?_
      (mul_le_mul_of_nonneg_left (sub_le_self _ hh) (by positivity))
    field_simp
    linarith
  have h₄ : a * Real.log 2 * n ≤ a * n := by
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha ?_) hn.le
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [neg_mul, neg_div]
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [h₃, h₄, hc, hs, mul_nonneg hk.le hd₀]

/-- Conditional on containing the mask, the expected ratio for word `j` is at
most `exp (-25 |i-j|)`. The probability of the conditioning event is retained. -/
theorem overlapRatio_mean_le (hk : 0 < k) (hkn : k ≤ n) (hcut : 2 * cutoff k ≤ k)
    (hx : SeparatedWords k x) {i j : Fin p} (hij : i ≠ j)
    (he : W ⊆ eligible k x i) (hw : W.card ≤ cutoff k) :
    (𝔼 f : Edge n k, if W ⊆ f.val then overlapRatio (x i) (x j) W f.val else 0) ≤
      Real.exp (-25 * (Nat.dist i.val j.val : ℝ)) * qprob (fun f : Edge n k => W ⊆ f.val) := by
  let D := differences (x i) (x j)
  have hW : W.card ≤ k := by omega
  have hN : W.card < n := by omega
  have hd : ((D \ W).card : ℝ) + (D ∩ W).card = D.card := by
    exact_mod_cast card_sdiff_add_card_inter D W
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).mp (hx i j hij)
  have hdec := decay_scalar (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hkn)
    (Nat.cast_nonneg W.card) (by exact_mod_cast (show 2 * W.card ≤ k by omega))
    (by positivity) (by positivity) hd (eligible_inter_bound hk i j he hw) hs
  have hpow : (2 : ℝ)^(D ∩ W).card *
      Real.exp (-((k : ℝ) - W.card) * (D \ W).card / (2 * ((n : ℝ) - W.card))) ≤
      Real.exp (-25 * (Nat.dist i.val j.val : ℝ)) := by
    have h := Real.exp_le_exp.mpr hdec
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    exact h
  have hfact (f : Edge n k) :
      (if W ⊆ f.val then overlapRatio (x i) (x j) W f.val else 0) =
      (2 : ℝ)^(D ∩ W).card *
        (if W ⊆ f.val then (1/2 : ℝ)^(f.val ∩ (D \ W)).card else 0) := by
    split <;> simp [overlapRatio, D]
  simp_rw [hfact, ← mul_expect, Fintype.expect_eq_sum_div_card]
  refine (mul_le_mul_of_nonneg_left (edge_contains_half_le hkn D W hW hN)
    (by positivity : 0 ≤ (2 : ℝ)^(D ∩ W).card)).trans ?_
  rw [mul_left_comm, mul_comm (Real.exp (-25 * (Nat.dist i.val j.val : ℝ)))]
  exact mul_le_mul_of_nonneg_left hpow (qprob_nonneg _)

end RandomQSAT
