/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDifferentSum
public import QubitThreshold.QMaskMomentDefs
public import QubitThreshold.QPatternRows
import Mathlib.Tactic.FieldSimp

/-!
# Distinct-row overlap estimate

Conditioning on the support leaves the two rows independent. We average the
fixed-family estimate against the appropriate laws, sharing the sampled
family for a duplicate hit and taking two independent samples for products
of the marginal hit probabilities.
-/

@[expose] public section

open Finset QubitThreshold
open scoped BigOperators Classical
namespace RandomQSAT

namespace Different

variable {n k q r : ℕ} {K : ℝ}

private theorem mask_sum (S : Masks n) (f : Edge n k) :
    (∑ W ∈ f.1.powerset, if W ∈ S then (1 : ℝ) else 0) = maskCount S f := by
  rw [← Finset.sum_filter, maskCount, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext W
  simp [and_comm]

private theorem fixed_moment {S T : Masks n} (q : ℕ)
    (hm : (∑ f : Edge n k, maskCount S f * maskCount T f) ≤ K * ∑ f : Edge n k, maskCount S f) :
    (𝔼 f : Edge n k, maskCount S f * maskCount T f / ((q : ℝ) ^ k)^2) ≤
      K / (q : ℝ) ^ k * 𝔼 f : Edge n k, maskCount S f / (q : ℝ) ^ k := by
  rw [← expect_div, ← expect_div, div_mul_div_comm, ← pow_two,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm (by positivity)) (by positivity)

/-- The mixed moment on supports controls the probability that two rows
hit the prescribed families. -/
theorem fixed [NeZero q] (hq : 2 ≤ q) (x y : Word q (Fin n)) (S T : Masks n)
    (hm : (∑ f : Edge n k, maskCount S f * maskCount T f) ≤ K * ∑ f : Edge n k, maskCount S f)
    {l m : Fin r} (hl : l ≠ m) :
    (𝔼 B : Clause n k q r, flag (HitRow B x l S) * flag (HitRow B y m T)) ≤
      K / (q : ℝ) ^ k * 𝔼 B : Clause n k q r, flag (HitRow B x l S) := by
  rw [expect_clause, expect_clause (fun B => flag (HitRow B x l S))]
  simp_rw [flag, ← rowWeight_indicator hq, expect_rowWeight_mul_rowWeight _ _ _ _ _ hl,
    expect_rowWeight, mask_sum]
  exact fixed_moment q hm

end Different

/-- Joint bound for duplicate hits and products of hit probabilities on
different rows, stated for a common support moment bound. -/
theorem different_bound {n k q r p P : ℕ} [NeZero q] {K : ℝ}
    (hq : 2 ≤ q) (hr : 0 < r) (hp : p ≤ P) (hK : 0 ≤ K)
    (x : Fin p → Word q (Fin n)) (π : Fin p → Masks n → ℝ)
    (hπ : ∀ i, IsLaw (π i))
    (hmom : ∀ i j S T, 0 < π i S → 0 < π j T →
      (∑ f : Edge n k, maskCount S f * maskCount T f) ≤ K * ∑ f : Edge n k, maskCount S f) :
    (∑ i, 𝔼 B : Clause n k q r, dupB B (x i) (π i)) +
    (∑ i, ∑ j ∈ univ.erase i, ∑ l, ∑ m ∈ univ.erase l,
      𝔼 B : Clause n k q r, rowB B (x i) (π i) l * rowB B (x j) (π j) m) ≤
    (((P : ℝ) + 1) * K / scale q r k) *
      ∑ i, 𝔼 B : Clause n k q r, linB B (x i) (π i) := by
  have hcoeff : ((P : ℝ) + 1) * K / scale q r k =
      ((P : ℝ) + 1) * (r * (K / (q : ℝ) ^ k)) := by
    have hq' : 0 < q := by omega
    rw [scale]
    field_simp
  rw [hcoeff]
  refine Different.aggregate (by positivity) hp x π hπ ?_
  intro i j S T hS hT l m hl
  exact Different.fixed hq (x i) (x j) S T (hmom i j S T hS hT) hl

end RandomQSAT
