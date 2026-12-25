/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateAtDefs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Combining the word derivatives

The factor for each word has derivative proportional to its current
value. Writing the equation multiplicatively also covers histories for
which one or more words have already succeeded.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

namespace Interpolation

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

/-- Replace the lost fraction in one common physical trial by derivatives
of independent completion probabilities. -/
theorem product_step (g : ι → ℝ → ℝ) (g' R : Ω → ι → ℝ) (D : ι → ℝ)
    {c d τ t : ℝ} (hτ : 0 ≤ τ) (hc : c ≤ τ * (-d))
    (hg : ∀ i, 0 ≤ g i t) (hg' : ∀ B i, 0 ≤ g' B i) (hD : ∀ i, 0 ≤ D i)
    (hd : ∀ i, HasDerivAt (g i) (g i t * (c * D i)) t)
    (hr : ∀ B i, g' B i ≤ g i t * R B i)
    (hcmp : (𝔼 B, ∏ i, R B i) ≤ 1 + d * ∑ i, D i) :
    ∃ z, HasDerivAt (fun s => ∏ i, g i s) z t ∧
      z ≤ τ * ((∏ i, g i t) - 𝔼 B, ∏ i, g' B i) := by
  let G := ∏ i, g i t
  let S := ∑ i, D i
  have hG : 0 ≤ G := prod_nonneg (fun i _ => hg i)
  have hS : 0 ≤ S := sum_nonneg (fun i _ => hD i)
  refine ⟨G * (c * S), ?_, ?_⟩
  · have h := HasDerivAt.fun_finsetProd (u := univ) (f := g)
      (f' := fun i => g i t * (c * D i)) (fun i _ => hd i)
    have heq : (∑ i, (∏ j ∈ univ.erase i, g j t) • (g i t * (c * D i))) = G * (c * S) := by
      unfold S
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun i hi => by
        rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ (fun j => g j t) hi]
    rw [← heq]
    exact h
  have htrial : (𝔼 B, ∏ i, g' B i) ≤ G * (1 + d * S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcmp hG)
    rw [mul_expect]
    refine expect_le_expect fun B _ => ?_
    unfold G
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => hg' B i) (fun i _ => hr B i)
  calc
    G * (c * S) ≤ G * (τ * (-d) * S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hS) hG
    _ = τ * (G - G * (1 + d * S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left htrial G) hτ

end Interpolation

end RandomQSAT
end
