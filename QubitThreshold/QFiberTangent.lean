/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberDefs

/-! # An affine lower bound for capped exponentials of fiber deficits -/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset

variable {q n k : ℕ} {F : Finset (Word q (Fin n))}
  {g h : Finset (Fin n) → Word q (Fin n) → ℝ}

theorem fiberMean_le (hgh : ∀ T : Edge n k, ∀ x ∈ F, g T.val x ≤ h T.val x) :
    fiberMean F k g ≤ fiberMean F k h :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun T _ => div_le_div_of_nonneg_right
      (sum_le_sum (hgh T)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem fiberMean_const (hF : F.Nonempty) (hk : k ≤ n) (c : ℝ) :
    fiberMean F k (fun _ _ => c) = c := by
  have hf : (F.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hF)).ne'
  have he : (Fintype.card (Edge n k) : ℝ) ≠ 0 := by
    rw [edge_card]
    exact (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  simp only [fiberMean, sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀ _ hf,
    mul_div_cancel_left₀ _ he]

theorem fiberMean_add (F : Finset (Word q (Fin n))) (k : ℕ)
    (g h : Finset (Fin n) → Word q (Fin n) → ℝ) :
    fiberMean F k (fun T x => g T x + h T x) = fiberMean F k g + fiberMean F k h := by
  simp only [fiberMean, sum_add_distrib, add_div]

theorem fiberMean_sub (F : Finset (Word q (Fin n))) (k : ℕ)
    (g h : Finset (Fin n) → Word q (Fin n) → ℝ) :
    fiberMean F k (fun T x => g T x - h T x) = fiberMean F k g - fiberMean F k h := by
  simp only [fiberMean, sum_sub_distrib, sub_div]

theorem fiberMean_mul (F : Finset (Word q (Fin n))) (k : ℕ)
    (c : ℝ) (g : Finset (Fin n) → Word q (Fin n) → ℝ) :
    fiberMean F k (fun T x => c * g T x) = c * fiberMean F k g := by
  simp only [fiberMean, ← mul_sum, mul_div_assoc]

theorem fiberV_le {V : Type} [Fintype V] [DecidableEq V] {A : Finset (Word q V)}
    (T : Finset V) {x : Word q V} (hx : x ∈ A) :
    fiberV A T x ≤ T.card * Real.log q := by
  refine sub_le_self _ (Real.log_nonneg ?_)
  exact_mod_cast wordFiber_pos T hx

/-- The exponential tangent is still a lower bound after capping at
`L` as long as it remains below the cap at the largest deficit. -/
theorem fiberMean_tangent {L u EI : ℝ} (hF : F.Nonempty) (hk : k ≤ n)
    (hu : 0 ≤ u) (hL : Real.exp u * (1 + k * Real.log q) ≤ L) (hEI : EI ≤ avgV F k) :
    Real.exp u * (1 + EI - u) ≤ avgMin F k L := by
  have hpt : fiberMean F k (fun T x => Real.exp u * (1 + fiberV F T x - u)) ≤
      avgMin F k L := by
    refine fiberMean_le fun T x hx => le_min ?_ ?_
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos u).le) hL
      have hv := fiberV_le T.val hx
      rw [T.property] at hv
      linarith only [hv, hu]
    · rw [show 1 + fiberV F T.val x - u = fiberV F T.val x - u + 1 by ring]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos u).le).trans_eq ?_
      rw [← Real.exp_add, add_sub_cancel]
  rw [fiberMean_mul, fiberMean_sub, fiberMean_add, fiberMean_const hF hk,
    fiberMean_const hF hk] at hpt
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add_right hEI 1) le_rfl) (Real.exp_pos u).le) hpt

theorem fiberMean_exp_le {L u : ℝ} (hF : F.Nonempty) (hk : k ≤ n)
    (hu : 0 ≤ u) (hL : Real.exp u * (1 + k * Real.log q) ≤ L)
    (hmean : u ≤ avgV F k) : Real.exp u ≤ avgMin F k L := by
  simpa only [add_sub_cancel_right, mul_one] using fiberMean_tangent hF hk hu hL hmean

end RandomQSAT
