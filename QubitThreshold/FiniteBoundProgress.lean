/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.FiniteBoundCost
public import QubitThreshold.ThresholdAnalysisProgress

/-!
# A schedule at fixed clause arity

The variable of integration is the deficit fraction, running from zero
to one. A small positive increase of the local cost fits into the strict
density budget, including at terminal deficit. Each step can therefore
use a rate strictly below the ideal logarithmic rate.
-/

@[expose] public section

open Set MeasureTheory

namespace QubitThreshold

/-- A strict budget for a deficit increment allows a strict rank margin. -/
private theorem finiteCost_rate {k : ℕ} (hk : 0 < k) {r s u v : ℝ}
    (hrs : r < s) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hc : (v - u) * finiteCost k (1 - u) < s - r) :
    ∃ R : ℝ, 0 < R ∧ 1 - Real.exp (-R) < ((1 + u) / 2) ^ k ∧
      (v - u) * Real.log 2 < (s - r) * R := by
  have hs : 1 - u ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.mpr (huv.trans_le hv), sub_le_self _ hu⟩
  let B : ℝ := 1 - (1 - (1 - u) / 2) ^ k
  have hB : 0 < B := (finite_survival_mem hk hs).1
  have hR : 0 < -Real.log B := finite_rate_pos hk hs
  have hcost : (v - u) * Real.log 2 / (s - r) < -Real.log B := by
    rw [div_lt_iff₀ (sub_pos.mpr hrs), mul_comm (-Real.log B)]
    apply (div_lt_iff₀ hR).mp
    rw [mul_div_assoc]
    exact hc
  obtain ⟨R, hlo, hhi⟩ := exists_between hcost
  have hpos := div_pos (mul_pos (sub_pos.mpr huv) (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
    (sub_pos.mpr hrs)
  refine ⟨R, hpos.trans hlo, ?_, ?_⟩
  · have hx : B < Real.exp (-R) := by
      calc
        _ = Real.exp (Real.log B) := (Real.exp_log hB).symm
        _ < Real.exp (-R) := Real.exp_lt_exp.mpr (by linarith)
    rw [show (1 + u) / 2 = 1 - (1 - u) / 2 by ring]
    unfold B at hx
    linarith
  · rw [mul_comm (s - r)]
    exact (div_lt_iff₀ (sub_pos.mpr hrs)).mp hlo

/-- Integrate local progress on the original scaled time and deficit axes.
The total density is α, so the final scaled time is α k² / 2^k. -/
theorem finiteCost_induction {k : ℕ} (hk : 0 < k) {α : ℝ}
    (hα : (∫ s in (0 : ℝ)..1, finiteCost k s) < α)
    {P : ℝ → ℝ → Prop} (hzero : P 0 0)
    (hstep : ∀ x y u v R : ℝ, 0 ≤ x → x < y → y ≤ α * (k : ℝ)^2 / 2^k →
      0 ≤ u → u < v → v ≤ k → 0 < R → 1 - Real.exp (-R) < ((1 + u / k) / 2) ^ k →
      (v - u) * Real.log 2 * k < (y - x) * 2^k * R → P x u → P y v) :
    P (α * (k : ℝ)^2 / 2^k) k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hα' : 0 < α :=
    (intervalIntegral.integral_nonneg zero_le_one (fun _ hs => finiteCost_nonneg hk hs)).trans_lt hα
  let δ : ℝ := (α - ∫ s in (0 : ℝ)..1, finiteCost k s) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hα)
  let f (u : ℝ) := finiteCost k (1 - u)
  have hsub : MapsTo (fun z : ℝ => 1 - z) (Icc 0 1) (Icc 0 1) :=
    fun _ hz => ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  have hf : ContinuousOn f (Icc 0 1) :=
    (finiteCost_continuousOn hk).comp (continuousOn_const.sub continuousOn_id) hsub
  have hm : AntitoneOn f (Icc 0 1) :=
    fun _ hr _ hs hrs => finiteCost_monotoneOn hk (hsub hs) (hsub hr) (sub_le_sub_left hrs 1)
  have hpos (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 < f u + δ :=
    add_pos_of_nonneg_of_pos (finiteCost_nonneg hk (hsub hu)) hδ
  have hb : (∫ z in (0 : ℝ)..1, f z + δ) < (α - 0) * 1 := by
    have hf' : IntervalIntegrable f volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf
    rw [intervalIntegral.integral_add hf' intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul, sub_zero, mul_one]
    unfold f δ
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    linarith
  let clock (x : ℝ) := x * (k : ℝ)^2 / 2^k
  have hclock : StrictMono clock := fun _ _ h =>
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h (sq_pos_of_pos hk')) (by positivity)
  have hclock0 : clock 0 = 0 := by simp [clock]
  let Q (x z : ℝ) := P (clock x) (z * k)
  have hinit : Q 0 0 := by simpa only [Q, hclock0, zero_mul] using hzero
  suffices Q α 1 by simpa only [Q, one_mul] using this
  refine progress_of_integral_cost hα' zero_lt_one (hf.add_const δ) (hm.add_const δ)
    hpos hb ?_ hinit
  intro r s u v hr hrs hs hu huv hv hcost hprev
  have hc : (v - u) * f u < s - r := by
    rw [mul_one] at hcost
    exact lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hδ) (sub_pos.mpr huv)) hcost
  obtain ⟨R, hR, hdec, htime⟩ := finiteCost_rate hk hrs hu huv hv hc
  have hcr : 0 ≤ clock r := hclock0 ▸ hclock.monotone hr
  refine hstep (clock r) (clock s) (u * k) (v * k) R hcr (hclock hrs) (hclock.monotone hs)
    (mul_nonneg hu hk'.le) (mul_lt_mul_of_pos_right huv hk') (mul_le_of_le_one_left hk'.le hv)
    hR ?_ ?_ hprev
  · rw [mul_div_cancel_right₀ _ hk'.ne']
    exact hdec
  · have Δ : (clock s - clock r) * 2^k = (s - r) * (k : ℝ)^2 := by
      unfold clock
      rw [← sub_div, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ k ≠ 0), sub_mul]
    rw [Δ]
    calc
      _ = ((v - u) * Real.log 2) * (k : ℝ)^2 := by ring
      _ < ((s - r) * R) * (k : ℝ)^2 := mul_lt_mul_of_pos_right htime (sq_pos_of_pos hk')
      _ = _ := by ring

end QubitThreshold
