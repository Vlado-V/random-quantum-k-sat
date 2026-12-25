/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.ShearerRatios
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A weighted bound for relative dimension

The logarithmic derivative of the independence polynomial is controlled by
the cost of deleting one support. Integrating the cost bounds the entropy
deficit of any relative dimension function satisfying the deletion inequality.
-/

@[expose] public section

open Finset MeasureTheory

namespace QubitThreshold

noncomputable section

variable {V I : Type}

namespace Shearer

variable (e : I → Finset V) (p : I → ℝ)

theorem Z_continuous (S : Finset I) : Continuous (Z e p S) := by
  unfold Z
  exact continuous_finsetSum _ fun _ _ =>
    continuous_finsetProd _ fun _ _ => continuous_id.neg.mul continuous_const

variable [DecidableEq V] [DecidableEq I]

/-- Differentiation marks one factor of each matching. -/
theorem Z_hasDerivAt (S : Finset I) (he : ∀ i ∈ S, (e i).Nonempty) (t : ℝ) :
    HasDerivAt (Z e p S) (-(∑ i ∈ S, p i * Z e p (avoid e S (e i)) t)) t := by
  let F (i : I) (T : Finset I) := (∏ j ∈ T, -t * p j) * (-p i)
  have hfactor (i : I) : HasDerivAt (fun x : ℝ => -x * p i) (-p i) t := by
    simpa only [Pi.neg_apply, neg_one_mul] using ((hasDerivAt_id' t).neg.mul_const (p i))
  have hterm (T : Finset I) :
      HasDerivAt (fun x : ℝ => ∏ i ∈ T, -x * p i) (∑ i ∈ T, F i (T.erase i)) t := by
    exact HasDerivAt.fun_finsetProd (f := fun i x => -x * p i) (f' := fun i => -p i)
      (fun i _ => hfactor i)
  have hsum : (∑ T ∈ matchings e S, ∑ i ∈ T, F i (T.erase i)) =
      -(∑ i ∈ S, p i * Z e p (avoid e S (e i)) t) := by
    rw [sum_marked e S he F, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold F Z
    rw [← sum_mul]
    ring
  rw [← hsum]
  exact HasDerivAt.fun_sum (A := fun T x => ∏ i ∈ T, -x * p i)
    (A' := fun T => ∑ i ∈ T, F i (T.erase i)) (fun T _ => hterm T)

/-- The entropy cost up to time one. -/
theorem log_bound (A : Finset I) {k : ℕ} (a : ℝ → ℝ)
    (he : ∀ i ∈ A, (e i).Nonempty) (hcard : ∀ i ∈ A, (e i).card ≤ k)
    (hp : ∀ i ∈ A, 0 ≤ p i)
    (hc : ContinuousOn a (Set.Icc 0 1)) (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ a t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ S ⊆ A, 0 < Z e p S t ∧
      ∀ v, Z e p (avoid e S {v}) t ≤ Z e p S t * a t) :
    -Real.log (Z e p A 1) ≤ (∑ i ∈ A, p i) * ∫ t in (0 : ℝ)..1, (a t) ^ k := by
  let R (t : ℝ) := (∑ i ∈ A, p i * Z e p (avoid e A (e i)) t) / Z e p A t
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < Z e p A t :=
    (hb t ht A Subset.rfl).1
  have hD (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => -Real.log (Z e p A u)) (R t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    simpa only [R, neg_div, neg_neg] using
      ((Z_hasDerivAt e p A he t).log (hpos t ht).ne').fun_neg
  have hr : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
    have hnum : Continuous (fun t => ∑ i ∈ A, p i * Z e p (avoid e A (e i)) t) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (Z_continuous e p _)
    exact hnum.continuousOn.div (Z_continuous e p A).continuousOn fun t ht => (hpos t ht).ne'
  have hri : IntervalIntegrable R volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hr
  have hci : IntervalIntegrable (fun t => (∑ i ∈ A, p i) * (a t)^k) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (continuousOn_const.mul (hc.pow k))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hri
  rw [Z_zero, Real.log_one, neg_zero, sub_zero] at hint
  rw [← hint, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one hri hci ?_
  intro t ht
  unfold R
  apply (div_le_iff₀ (hpos t ht)).mpr
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hp i hi)
  have hrem (U : Finset I) (hU : U ⊆ A) := (hb t ht U hU).2
  apply le_trans (avoid_many e (fun S => Z e p S t) (zero_le_one.trans (ha t ht)) A hrem (e i))
  rw [mul_comm ((a t) ^ k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ha t ht) (hcard i hi)) (hpos t ht).le

end Shearer

/-- Weighted Shearer estimate for an indexed family of quantum clauses.
The parameter function bounds the loss incurred by deleting one site's
incident labels at each intermediate activity. -/
theorem weightedShearer [DecidableEq V] [DecidableEq I]
    (e : I → Finset V) (p : I → ℝ) (d : Finset I → ℝ) (A : Finset I)
    (k : ℕ) (y : ℝ) (a : ℝ → ℝ) (_hk : 1 ≤ k)
    (he : ∀ i ∈ A, (e i).Nonempty) (hcard : ∀ i ∈ A, (e i).card ≤ k)
    (hp : ∀ i ∈ A, 0 ≤ p i)
    (hload : ∀ v, (∑ i ∈ A.filter (fun i => v ∈ e i), p i) ≤ y / k)
    (hd0 : d ∅ = 1)
    (hd : ∀ S ⊆ A, ∀ i ∈ S,
      d (S.erase i) - p i * d (S.filter (fun j => Disjoint (e j) (e i))) ≤ d S)
    (hc : ContinuousOn a (Set.Icc 0 1)) (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ a t)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 / a t ≤ 1 - t * (y / k) * (a t) ^ (k - 1)) :
    0 < d A ∧ -Real.log (d A) ≤ (∑ i ∈ A, p i) * ∫ t in (0 : ℝ)..1, (a t) ^ k := by
  have hb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    Shearer.Z_bounds e p A he hcard hp hload ht.1 (ha t ht) (hs t ht)
  have hz (S : Finset I) (hS : S ⊆ A) :=
    (hb 1 (Set.right_mem_Icc.mpr zero_le_one) S hS).1
  have hpos := hz A Subset.rfl
  have hle := Shearer.Z_le_dimension e p A d he hp hd0 hd hz
  exact ⟨hpos.trans_le hle, (neg_le_neg (Real.log_le_log hpos hle)).trans
    (Shearer.log_bound e p A a he hcard hp hc ha hb)⟩

end
end QubitThreshold
