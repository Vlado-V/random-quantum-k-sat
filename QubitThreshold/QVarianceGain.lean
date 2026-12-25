/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QVariancePrefix

/-!
# The second moment of the prediction gain

On a fixed past, averaging the reciprocal of the likelihood ratio costs at most
one. The missing letters give the slack in this inequality. Squaring the tangent
inequality at half the exponent bounds the second moment in terms of the mean.
-/

@[expose] public section

open Finset

namespace RandomQSAT.Predictor

variable {q n : ℕ} {F : Finset (Word q (Fin n))}

/-- Each possible next letter contributes at most one to the sum of the
reciprocals of the numbers of extensions. -/
private theorem extensions_le (F : Finset (Word q (Fin n))) (i : Fin n)
    (y : Word q (Fin n)) :
    (∑ x ∈ past F i.val y, (1 : ℝ) / (past F (i.val + 1) x).card) ≤ q := by
  rw [← sum_fiberwise _ (fun x => x i)]
  calc
    _ ≤ ∑ _ : Fin q, (1 : ℝ) := by
      refine sum_le_sum fun a _ => ?_
      let C := (past F i.val y).filter fun x => x i = a
      have he (x : Word q (Fin n)) (hx : x ∈ C) : past F (i.val + 1) x = C := by
        obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
        rw [past_succ, past_eq (mem_past.mp h₁).2, h₂]
      calc
        _ = ∑ _ ∈ C, (1 : ℝ) / C.card := by
          exact sum_congr rfl fun x hx => by rw [he x hx]
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
          exact div_self_le_one _
    _ = _ := by simp

theorem exp_neg_gain_sum (hq : 0 < q) (F : Finset (Word q (Fin n))) (i : Fin n) :
    (∑ x ∈ F, Real.exp (-gain F i x)) ≤ F.card := by
  have hs : ∀ x ∈ F, past F i.val x ⊆ F := fun _ _ => filter_subset _ _
  have hr : ∀ x ∈ F, ∀ y ∈ F, y ∈ past F i.val x ↔ x ∈ past F i.val y := by
    intro x hx y hy
    rw [mem_past, mem_past]
    exact ⟨fun h => ⟨hx, fun j hj => (h.2 j hj).symm⟩,
      fun h => ⟨hy, fun j hj => (h.2 j hj).symm⟩⟩
  refine (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mp ?_
  rw [mul_sum]
  calc
    _ = ∑ x ∈ F, (past F i.val x).card * ((1 : ℝ) / (past F (i.val + 1) x).card) := by
      refine sum_congr rfl fun x hx => ?_
      rw [Real.exp_neg, gain, Real.exp_log (mul_pos (by positivity) (nextProb_pos i hx)),
        nextProb, mul_inv, mul_inv_cancel_left₀ (by positivity : (q : ℝ) ≠ 0)]
      simp [div_eq_mul_inv]
    _ = ∑ y ∈ F, ∑ x ∈ past F i.val y, (1 : ℝ) / (past F (i.val + 1) x).card :=
      sum_swap_class _ hs hr _
    _ ≤ ∑ _ ∈ F, (q : ℝ) := sum_le_sum fun y _ => extensions_le F i y
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private theorem gain_scalar {d b : ℝ} (hb : 0 ≤ b) (hd : d ≤ b) :
    d ^ 2 ≤ 4 * (1 + b) * (d - 1 + Real.exp (-d)) := by
  rcases le_or_gt d 2 with h | h
  · have hs := sq_le_sq₀ (by linarith : 0 ≤ -d / 2 + 1)
      (Real.exp_pos (-d / 2)).le |>.mpr (Real.add_one_le_exp _)
    rw [sq (Real.exp _), ← Real.exp_add, show -d / 2 + -d / 2 = -d by ring] at hs
    have h₀ : 0 ≤ d - 1 + Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
    nlinarith [mul_nonneg hb h₀]
  · have h₀ : d ≤ 2 * (d - 1 + Real.exp (-d)) := by linarith [Real.exp_pos (-d)]
    calc
      d ^ 2 ≤ (2 * (1 + b)) * (2 * (d - 1 + Real.exp (-d))) := by
        rw [sq]
        exact mul_le_mul (by linarith) h₀ (by linarith) (by positivity)
      _ = _ := by ring

/-- The scalar information inequality, including letters of conditional probability zero. -/
theorem log_sq_weighted {t b : ℝ} (hb : 1 ≤ b) (ht : 0 ≤ t) (htb : t ≤ b) :
    t * Real.log t ^ 2 ≤ 4 * (1 + Real.log b) * (t * Real.log t - t + 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · have hlog := Real.log_nonneg hb
    simp only [zero_mul, sub_zero, zero_add, mul_one]
    positivity
  have h := gain_scalar (Real.log_nonneg hb) (Real.log_le_log ht htb)
  rw [Real.exp_neg, Real.exp_log ht] at h
  refine (mul_le_mul_of_nonneg_left h ht.le).trans_eq ?_
  field_simp

theorem gain_sq_sum (hq : 0 < q) (F : Finset (Word q (Fin n))) (i : Fin n) :
    (∑ x ∈ F, (gain F i x) ^ 2) ≤ 4 * (1 + Real.log q) * ∑ x ∈ F, gain F i x := by
  have hlog := Real.log_natCast_nonneg q
  calc
    _ ≤ ∑ x ∈ F, 4 * (1 + Real.log q) *
        (gain F i x - 1 + Real.exp (-gain F i x)) :=
      sum_le_sum fun x hx => gain_scalar hlog (gain_le hq i hx)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (by linarith [exp_neg_gain_sum hq F i]) (by positivity)

theorem gain_sq_total (hq : 0 < q) (F : Finset (Word q (Fin n))) :
    (∑ x ∈ F, ∑ i, (gain F i x)^2) ≤
      F.card * (4 * (1 + Real.log q) * Real.log ((q : ℝ)^n / F.card)) := by
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => gain_sq_sum hq F i)).trans_eq ?_
  rw [← mul_sum, sum_comm, sum_congr rfl (fun _ hx => gain_sum hq hx), sum_const, nsmul_eq_mul]
  ring

end RandomQSAT.Predictor
