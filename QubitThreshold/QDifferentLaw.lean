/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averaging simultaneous hits over random families

A duplicate hit is measured against one realization of the random family.
When the two hit probabilities are multiplied, the two realizations are
independent. A common bound on pairs of fixed families passes through both
averages.
-/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators Classical
namespace RandomQSAT.Different

variable {Ω A : Type} [Fintype Ω] [Fintype A] {p q : A → ℝ} {c : ℝ}

def flag (P : Prop) : ℝ := if P then 1 else 0

private theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P <;> simp [flag, h]

private theorem mass_eq (p : A → ℝ) (P : A → Prop) :
    mass p P = ∑ a, p a * flag (P a) := by
  simp [mass, flag]

private theorem expect_mass (p : A → ℝ) (P : Ω → A → Prop) :
    (𝔼 b, mass p (P b)) = ∑ a, p a * 𝔼 b, flag (P b a) := by
  simp_rw [mass_eq, expect_sum_comm, ← mul_expect]

private theorem expect_mass_mul (p : A → ℝ) (P : Ω → A → Prop) (f : Ω → ℝ) :
    (𝔼 b, mass p (P b) * f b) = ∑ a, p a * 𝔼 b, flag (P b a) * f b := by
  simp_rw [mass_eq, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect]

private theorem expect_mul_mass (p : A → ℝ) (P : Ω → A → Prop) (f : Ω → ℝ) :
    (𝔼 b, f b * mass p (P b)) = ∑ a, p a * 𝔼 b, f b * flag (P b a) := by
  simp_rw [mass_eq, mul_sum, mul_left_comm (f _) (p _), expect_sum_comm, ← mul_expect]

/-- Both rows must hit the same family. -/
theorem shared (hp : IsLaw p) (P Q : Ω → A → Prop)
    (h : ∀ a, 0 < p a →
      (𝔼 b, flag (P b a) * flag (Q b a)) ≤ c * 𝔼 b, flag (P b a)) :
    (𝔼 b, mass p (fun a => P b a ∧ Q b a)) ≤ c * 𝔼 b, mass p (P b) := by
  rw [expect_mass p (fun b a => P b a ∧ Q b a), expect_mass p P, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (hp.1 a).eq_or_lt with ha | ha
  · simp [← ha]
  simp_rw [flag_and]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (h a ha) ha.le

/-- The two families are sampled independently. -/
theorem separate (hp : IsLaw p) (hq : IsLaw q) (P Q : Ω → A → Prop)
    (h : ∀ a d, 0 < p a → 0 < q d →
      (𝔼 b, flag (P b a) * flag (Q b d)) ≤ c * 𝔼 b, flag (P b a)) :
    (𝔼 b, mass p (P b) * mass q (Q b)) ≤ c * 𝔼 b, mass p (P b) := by
  rw [expect_mass_mul p P (fun b => mass q (Q b)), expect_mass p P, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rcases (hp.1 a).eq_or_lt with ha | ha
  · simp [← ha]
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [expect_mul_mass q Q (fun b => flag (P b a))]
  calc
    _ ≤ ∑ d, q d * (c * 𝔼 b, flag (P b a)) := by
      refine sum_le_sum fun d _ => ?_
      rcases (hq.1 d).eq_or_lt with hd | hd
      · simp [← hd]
      exact mul_le_mul_of_nonneg_left (h a d ha hd) hd.le
    _ = _ := by rw [← sum_mul, hq.2, one_mul]

end RandomQSAT.Different
end
