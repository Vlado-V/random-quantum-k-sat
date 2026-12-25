/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVariancePrefix
public import QubitThreshold.Hypergeom

/-! # The second moment of a sum on a random set of sites -/

@[expose] public section

open QubitThreshold Finset
open scoped BigOperators

namespace RandomQSAT.Predictor

variable {n k : ℕ}

private noncomputable def hit (T : Edge n k) (i : Fin n) : ℝ :=
  if i ∈ T.val then 1 else 0

private theorem hit_mean (hkn : k ≤ n) (i : Fin n) :
    (𝔼 T : Edge n k, hit T i) = (k : ℝ) / n := by
  rw [Fintype.expect_eq_sum_div_card, ← qprob_mem_edge hkn i, qprob_eq_sum]
  rfl

private theorem hit_pair (hk : 2 ≤ k) (hkn : k ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (𝔼 T : Edge n k, hit T i * hit T j) = (k.choose 2 : ℝ) / n.choose 2 := by
  have he (T : Edge n k) : hit T i * hit T j = ((T.val ∩ {i,j}).card.choose 2 : ℝ) := by
    by_cases hi : i ∈ T.val <;> by_cases hj : j ∈ T.val <;>
      simp [hit, hi, hj, hij]
  simp_rw [he]
  rw [Fintype.expect_eq_sum_div_card, hypergeom_choose_mean hkn _ hk,
    card_pair hij, Nat.choose_self, Nat.cast_one]
  ring

private theorem sample_hit (T : Edge n k) (d : Fin n → ℝ) :
    (∑ i ∈ T.val, d i) = ∑ i, hit T i * d i := by
  simp only [hit, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]

theorem sample_mean (hkn : k ≤ n) (d : Fin n → ℝ) :
    (𝔼 T : Edge n k, ∑ i ∈ T.val, d i) = (k : ℝ) / n * ∑ i, d i := by
  simp_rw [sample_hit, expect_sum_comm, ← expect_mul, hit_mean hkn, mul_sum]

/-- The off-diagonal coefficient is the probability of hitting two prescribed
distinct sites. It is bounded above by the corresponding probability with replacement. -/
theorem sample_second (hk : 2 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) :
    (𝔼 T : Edge n k, (∑ i ∈ T.val, d i) ^ 2) ≤
      ((k : ℝ) / n * ∑ i, d i)^2 + (k : ℝ) / n * ∑ i, d i ^ 2 := by
  let a := (k : ℝ) / n
  let p := (k.choose 2 : ℝ) / n.choose 2
  have hT (T : Edge n k) :
      (∑ i ∈ T.val, d i)^2 = ∑ i, ∑ j, (hit T i * hit T j) * (d i * d j) := by
    rw [sample_hit, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have he (i j : Fin n) : (𝔼 T : Edge n k, hit T i * hit T j) * (d i * d j) =
      p * (d i * d j) + (if i = j then (a - p) * d i ^ 2 else 0) := by
    by_cases h : i = j
    · subst j
      have hh (T : Edge n k) : hit T i * hit T i = hit T i := by
        unfold hit
        split <;> simp
      simp only [hh, hit_mean hkn, ↓reduceIte]
      unfold a
      ring
    · rw [hit_pair hk hkn h, ite_eq_right h, add_zero]
  calc
    _ = p * (∑ i, d i)^2 + (a - p) * ∑ i, d i ^ 2 := by
      simp_rw [hT, expect_sum_comm, ← expect_mul, he, sum_add_distrib]
      rw [sq (∑ i, d i), sum_mul_sum]
      simp only [sum_ite_eq, mem_univ, ite_true, mul_sum]
    _ ≤ _ := by
      rw [mul_pow]
      have hp : p ≤ ((k : ℝ) / n)^2 := choose_ratio_le_pow hkn (hk.trans hkn) (by omega)
      exact add_le_add (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (sub_le_self a (by unfold p; positivity))
          (sum_nonneg fun _ _ => sq_nonneg _))

end RandomQSAT.Predictor
