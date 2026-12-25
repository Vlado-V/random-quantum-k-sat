/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowUnion
public import QubitThreshold.QSeparationEligible

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous early failure

Eligibility depends on the full list, even when the interpolation inequality
is applied to a sublist. The losses from interpolation and from enumerating
sublists are independent of the number of sites.
-/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Window

variable {n k q r p : ℕ} [NeZero q] {L : ℝ} {x : Fin p → Word q (Fin n)}

/-- Uniform prefactor for all admissible list sizes at a fixed arity. -/
noncomputable def overhead (k : ℕ) (L : ℝ) : ℝ :=
  2 ^ refreshCount k L * ((1 / Real.exp 1 + 4 * width k L) / width k L)

theorem qprob_not_enough (hk : 0 < k) (hn : 0 < n)
    (hL : 0 < L) (hd : 0 < width k L)
    (hcmp : Interpolation n k L) (hs : SingleBound n k L)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hscale : L = scale q r k)
    (hp : p ≤ refreshCount k L) (hx : SeparatedWords k x) :
    qprob (fun w : Fin (count n k L (1 / Real.exp 1 + 4 * width k L)) → Clause n k q r =>
      ¬ Enough L x w) ≤
      overhead k L * Real.exp (-(p : ℝ) * width k L ^ 2 * n / (2000 * k)) := by
  let M := count n k L (1 / Real.exp 1 + 4 * width k L)
  let D := (1 / Real.exp 1 + 4 * width k L) / width k L
  let z := width k L ^ 2 * n / (500 * k)
  let F := fun (i : Fin p) (w : Fin M → Clause n k q r) =>
    certFail (earlyRules w (x i) (eligible k x i)) (rounds k L) (goalSize n k)
  have hD : 0 ≤ D := by unfold D; positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hsub (A : Finset (Fin p)) (ha : p ≤ 2 * A.card) :
      qprob (fun w => ∀ i ∈ A, F i w) ≤ D * Real.exp (-(p : ℝ) * z / 4) := by
    have hfactor := interpolation_factor hk hn hd hL
    have he := hcmp x A hq hr hscale hp hx
    refine (le_mul_of_one_le_left (qprob_nonneg _) hfactor).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (he.trans ?_) hD
    exact sqrt_prod_le hz (fun i => hs _ (eligible_card hk hn hx i)) A ha
  refine (qprob_half_le F (mul_nonneg hD (Real.exp_pos _).le) hsub).trans ?_
  rw [← mul_assoc, show -(p : ℝ) * z / 4 = -(p : ℝ) * width k L ^ 2 * n / (2000 * k) by
    unfold z; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) hp) hD) (Real.exp_pos _).le

end RandomQSAT.Window
