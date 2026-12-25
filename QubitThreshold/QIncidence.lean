/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QIncidenceRatios

/-!
# Incidence Shearer estimate

For each time the activity certificate gives a bound on the logarithmic
derivative. The vertices used first, and even the certificates, may vary
with time. Only the scalar majorant needs to be continuous.
-/

@[expose] public section

namespace RandomQSAT

open QubitThreshold Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]

open QubitThreshold.Shearer MeasureTheory

/-- A continuous bound on the sum of the individual costs controls the
entropy deficit of any normalized function satisfying the deletion inequality. -/
theorem incidenceShearer (e : I → Finset V) (p : I → ℝ) (d : Finset I → ℝ)
    (A : Finset I) (g : ℝ → ℝ)
    (he : ∀ i ∈ A, (e i).Nonempty) (hp : ∀ i ∈ A, 0 ≤ p i)
    (hd0 : d ∅ = 1)
    (hd : ∀ S ⊆ A, ∀ i ∈ S,
      d (S.erase i) - p i * d (S.filter (fun j => Disjoint (e j) (e i))) ≤ d S)
    (hg : ContinuousOn g (Set.Icc 0 1))
    (ht : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (a : V → ℝ) (b : V → I → ℝ) (c : I → ℝ),
      IncidenceBound e p A t a b ∧
      (∀ i ∈ A, ∃ v ∈ e i, a v * (∏ w ∈ (e i).erase v, b w i) ≤ c i) ∧
      (∑ i ∈ A, p i * c i) ≤ g t) :
    0 < d A ∧ -Real.log (d A) ≤ ∫ t in (0 : ℝ)..1, g t := by
  have hz (t : ℝ) (ht' : t ∈ Set.Icc (0 : ℝ) 1) (S : Finset I) (hS : S ⊆ A) :
      0 < Z e p S t := by
    obtain ⟨a, b, c, H, _⟩ := ht t ht'
    exact (H.ratios he hp ht'.1 S hS).pos
  have hpos (t : ℝ) (ht' : t ∈ Set.Icc (0 : ℝ) 1) : 0 < Z e p A t :=
    hz t ht' A Subset.rfl
  have h1 := hpos 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hle := Z_le_dimension e p A d he hp hd0 hd (hz 1 (Set.right_mem_Icc.mpr zero_le_one))
  refine ⟨h1.trans_le hle, (neg_le_neg (Real.log_le_log h1 hle)).trans ?_⟩
  let R (t : ℝ) := (∑ i ∈ A, p i * Z e p (avoid e A (e i)) t) / Z e p A t
  have hD (t : ℝ) (ht' : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => -Real.log (Z e p A u)) (R t) t := by
    rw [Set.uIcc_of_le zero_le_one] at ht'
    simpa only [R, neg_div, neg_neg] using
      ((Z_hasDerivAt e p A he t).log (hpos t ht').ne').fun_neg
  have hr : ContinuousOn R (Set.Icc (0 : ℝ) 1) := by
    have hnum : Continuous (fun t => ∑ i ∈ A, p i * Z e p (avoid e A (e i)) t) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (Z_continuous e p _)
    exact hnum.continuousOn.div (Z_continuous e p A).continuousOn fun t h => (hpos t h).ne'
  have hri : IntervalIntegrable R volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hr
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hri
  rw [Z_zero, Real.log_one, neg_zero, sub_zero] at hint
  rw [← hint]
  refine intervalIntegral.integral_mono_on zero_le_one hri
    (ContinuousOn.intervalIntegrable_of_Icc zero_le_one hg) ?_
  intro t ht'
  obtain ⟨a, b, c, H, hc, hsum⟩ := ht t ht'
  refine le_trans ?_ hsum
  unfold R
  apply (div_le_iff₀ (hpos t ht')).mpr
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc, mul_comm (c i)]
  obtain ⟨v, hv, hcost⟩ := hc i hi
  exact mul_le_mul_of_nonneg_left ((H.support he hp ht'.1 hi hv).trans
    (mul_le_mul_of_nonneg_left hcost (hpos t ht').le)) (hp i hi)

end RandomQSAT
