/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Numerical certificates for rank growth

A schedule supplies lower bounds for the support ratios at each depth and type.
Its last inequality absorbs the loss in passing from the trial kernel to the
rank of a contraction on the original space.
-/

@[expose] public section

open Finset

namespace QubitThreshold

/-- A scalar induction with at most `Q` blocks at any node, branching
parameter `d` and `h` rounds. The desired rank fraction is `G / 2^k`. -/
def GrowthSchedule (k Q d h : ℕ) (G : ℝ) : Prop :=
  ∃ B : ℕ → ℕ → ℝ,
    (∀ t, ∀ p ∈ Icc 1 Q, 0 ≤ B t p) ∧
    (∀ p ∈ Icc 1 Q, B 0 p ≤ 1) ∧
    (∀ t < h, ∀ p ∈ Icc 1 Q, ∀ m : ℕ, p * (k - 1) ≤ m →
      ∀ τ : ℝ, τ ≤ 1 / (k : ℝ) ^ 2 → ∀ R : ℝ, 1 ≤ R →
      1 + ∑ r ∈ Icc 1 Q, ((m.choose r : ℝ) * ((d : ℝ) / 2 ^ k) ^ r) *
          max 0 (1 - 3 * (r : ℝ) / m * (R - 1) - (3 * (r : ℝ) + (4 : ℝ) ^ r) * τ * R) *
          B t r ≤ R →
      B (t + 1) p ≤ R) ∧
    G ≤ B h 1 * (1 - G / 2 ^ k)

/-- One final step at a root of arbitrary size `m` in the range
`√k ≤ m ≤ k`, given the lower bound `S` at its children. -/
def RootRamp (k d : ℕ) (S b : ℝ) : Prop :=
  ∀ m : ℕ, k ≤ m ^ 2 → m ≤ k → ∀ τ : ℝ, τ ≤ 1 / (k : ℝ) ^ 2 →
  ∀ R : ℝ, 1 ≤ R →
  1 + (m : ℝ) * ((d : ℝ) / 2 ^ k) * max 0 (1 - 3 / (m : ℝ) * (R - 1) - 7 * τ * R) * S ≤ R →
  b * m ≤ R * (1 - b * m / 2 ^ m)

end QubitThreshold
