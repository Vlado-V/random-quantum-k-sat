/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Weighted pair estimates for rows shared by several test words -/

@[expose] public section

open Finset
open scoped BigOperators

namespace RandomQSAT.SameRow

/-- Charge each endpoint according to the ratio of the two mask weights. -/
theorem weighted_pair {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    2 * (a * b) ≤ a ^ 2 * (v / u) + b ^ 2 * (u / v) := by
  field_simp
  nlinarith only [sq_nonneg (a * v - b * u)]

/-- Summing over ordered pairs makes the two directed contributions equal. -/
theorem ordered_pairs {I : Type} [Fintype I] [DecidableEq I]
    (f g : I → I → ℝ) (h : ∀ i j, 2 * f i j ≤ g i j + g j i) :
    (∑ i, ∑ j ∈ univ.erase i, f i j) ≤ ∑ i, ∑ j ∈ univ.erase i, g i j := by
  have hs : (∑ i, ∑ j ∈ univ.erase i, g j i) = ∑ i, ∑ j ∈ univ.erase i, g i j :=
    sum_comm' fun i j => by simp [ne_comm]
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ = ∑ i, ∑ j ∈ univ.erase i, 2 * f i j := by simp only [mul_sum]
    _ ≤ ∑ i, ∑ j ∈ univ.erase i, (g i j + g j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp only [sum_add_distrib, hs, two_mul]

/-- For each row, first take expectations, then sum over the other words. -/
theorem sum_rows {I J Ω : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype Ω]
    (b : Ω → I → J → ℝ) (c : Ω → I → I → J → ℝ) (K : ℝ)
    (hpair : ∀ ω i j l, 2 * (b ω i l * b ω j l) ≤ c ω i j l + c ω j i l)
    (havg : ∀ i l, (∑ j ∈ univ.erase i, 𝔼 ω, c ω i j l) ≤ K * 𝔼 ω, (b ω i l)^2) :
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, 𝔼 ω, b ω i l * b ω j l) ≤
      K * ∑ i, 𝔼 ω, ∑ l, (b ω i l)^2 := by
  refine le_trans (ordered_pairs _ (fun i j => ∑ l, 𝔼 ω, c ω i j l) ?_) ?_
  · intro i j
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun ω _ => hpair ω i j l
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm, expect_sum_comm, mul_sum]
    exact sum_le_sum fun l _ => havg i l

end RandomQSAT.SameRow
