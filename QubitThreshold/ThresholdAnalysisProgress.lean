/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.ThresholdAnalysis
public import Mathlib.Order.Interval.Set.Monotone

/-!
# Combining the two finite partitions

A local implication advances the deficit from `u` to `v` within a time window.
We first vary the deficit on a partition of one such window. We then apportion
the total cost among finitely many successive windows of increasing rates.
This argument applies to any predicate `P k x z` satisfying the local implication,
in particular a statement holding with high probability at fixed `k`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace QubitThreshold

/-- Place grid points at fractions of the length proportional to the supplied weights. -/
private theorem proportional_partition {n : ℕ} {w : ℕ → ℝ} (hn : 0 < n)
    (hw : ∀ i < n, 0 < w i) {a b : ℝ} (hab : a < b) :
    ∃ t : ℕ → ℝ, t 0 = a ∧ t n = b ∧
      ∀ i < n, t i < t (i + 1) ∧
        (t (i + 1) - t i) * (∑ j ∈ Finset.range n, w j) = (b - a) * w i := by
  let S := ∑ j ∈ Finset.range n, w j
  have hS : 0 < S := Finset.sum_pos (fun i hi => hw i (Finset.mem_range.mp hi))
    ⟨0, Finset.mem_range.mpr hn⟩
  let t := fun i : ℕ => a + ((b - a) * (∑ j ∈ Finset.range i, w j)) / S
  refine ⟨t, by simp [t], ?_, ?_⟩
  · change a + (b - a) * S / S = b
    rw [mul_div_cancel_right₀ _ hS.ne', add_sub_cancel]
  · intro i hi
    have he : (t (i + 1) - t i) * S = (b - a) * w i := by
      dsimp only [t]
      rw [Finset.sum_range_succ]
      field_simp
      ring
    refine ⟨sub_pos.mp ?_, he⟩
    exact pos_of_mul_pos_left (he.symm ▸ mul_pos (sub_pos.mpr hab) (hw i hi)) hS.le

private theorem grid_membership {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i < n, t i < t (i + 1)) {i : ℕ} (hi : i ≤ n) :
    t i ∈ Icc (t 0) (t n) := by
  have hm : StrictMonoOn t (Iic n) := strictMonoOn_Iic_of_lt_succ ht
  exact ⟨hm.monotoneOn (Nat.zero_le n) hi (Nat.zero_le i),
    hm.monotoneOn hi self_mem_Iic hi⟩

/-- A decreasing positive local cost per unit deficit can be integrated by
using one time step for each subinterval of a sufficiently fine upper sum. -/
theorem progress_of_integral_cost {P : ℝ → ℝ → Prop} {x y a b q : ℝ} {f : ℝ → ℝ}
    (hxy : x < y) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hm : AntitoneOn f (Icc a b))
    (hp : ∀ z ∈ Icc a b, 0 < f z)
    (hbudget : (∫ z in a..b, f z) < (y - x) * q)
    (hstep : ∀ r s u v : ℝ, x ≤ r → r < s → s ≤ y → a ≤ u → u < v → v ≤ b →
      (v - u) * f u < (s - r) * q → P r u → P s v)
    (hinit : P x a) : P y b := by
  obtain ⟨n, z, hz₀, hzn, hz, hsum⟩ := exists_upper_partition hab.le hc hm hp hbudget
  have hn : 0 < n := Nat.pos_iff_ne_zero.mpr fun he =>
    hab.ne (hz₀.symm.trans ((congrArg z he.symm).trans hzn))
  have hmem (i : ℕ) (hi : i ≤ n) : z i ∈ Icc a b := by
    rw [← hz₀, ← hzn]
    exact grid_membership hz hi
  let w := fun i => (z (i + 1) - z i) * f (z i)
  have hw (i : ℕ) (hi : i < n) : 0 < w i :=
    mul_pos (sub_pos.mpr (hz i hi)) (hp _ (hmem i hi.le))
  obtain ⟨nxt, he, hn', ht⟩ := proportional_partition hn hw hxy
  have htime (i : ℕ) (hi : i ≤ n) : nxt i ∈ Icc x y := by
    rw [← he, ← hn']
    exact grid_membership (fun j hj => (ht j hj).1) hi
  have run (i : ℕ) (hi : i ≤ n) : P (nxt i) (z i) := by
    induction i with
    | zero => simpa only [he, hz₀]
    | succ i ih =>
      obtain ⟨hdt, heq⟩ := ht i hi
      refine hstep _ _ _ _ (htime i (Nat.le_of_succ_le hi)).1 hdt (htime _ hi).2
        (hmem i (Nat.le_of_succ_le hi)).1 (hz i hi) (hmem _ hi).2 ?_
        (ih (Nat.le_of_succ_le hi))
      have hmul := mul_lt_mul_of_pos_left hsum (sub_pos.mpr hdt)
      change (nxt (i+1) - nxt i) * (∑ j ∈ Finset.range n, w j) <
        (nxt (i+1) - nxt i) * ((y - x) * q) at hmul
      rw [heq, mul_left_comm _ (y - x) q] at hmul
      exact lt_of_mul_lt_mul_left hmul (sub_nonneg.mpr hxy.le)
  simpa only [hn', hzn] using run n le_rfl

/-- Allocate a total increase in the continuous cost to a finite list of windows.
Every increase is strictly below its window's capacity. -/
theorem progress_of_rate_sum {P : ℝ → ℝ → Prop} {n : ℕ} {t q : ℕ → ℝ}
    {b : ℝ} {F : ℝ → ℝ} (hb : 0 < b)
    (hc : ContinuousOn F (Icc 0 b)) (hm : StrictMonoOn F (Icc 0 b))
    (ht : ∀ i < n, t i < t (i + 1) ∧ 0 < q i)
    (hbudget : F b - F 0 < ∑ i ∈ Finset.range n, (t (i+1) - t i) * q i)
    (hstep : ∀ i < n, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ b →
      F v - F u < (t (i+1) - t i) * q i → P (t i) u → P (t (i+1)) v)
    (hinit : P (t 0) 0) : P (t n) b := by
  have hc₀ := hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  let w := fun i => (t (i + 1) - t i) * q i
  have hsum : 0 < ∑ i ∈ Finset.range n, w i := (sub_pos.mpr hc₀).trans hbudget
  have hn : 0 < n := by
    by_contra! hn'
    simp [Nat.eq_zero_of_le_zero hn'] at hsum
  have hw (i : ℕ) (hi : i < n) : 0 < w i :=
    mul_pos (sub_pos.mpr (ht i hi).1) (ht i hi).2
  obtain ⟨v, hv₀, hvn, hv⟩ := proportional_partition hn hw hc₀
  have hmem (i : ℕ) (hi : i ≤ n) : v i ∈ Icc (F 0) (F b) := by
    rw [← hv₀, ← hvn]
    exact grid_membership (fun j hj => (hv j hj).1) hi
  have run (i : ℕ) (hi : i ≤ n) (z : ℝ) (hz : z ∈ Icc 0 b)
      (hez : F z = v i) : P (t i) z := by
    induction i generalizing z with
    | zero =>
      rw [hm.injOn hz (left_mem_Icc.mpr hb.le) (hez.trans hv₀)]
      exact hinit
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨u, hu, heu⟩ := intermediate_value_Icc hb.le hc (hmem i hi')
      obtain ⟨hdt, heq⟩ := hv i hi
      have huz : u < z := hm.lt_iff_lt hu hz |>.mp (by rwa [heu, hez])
      refine hstep i hi u z hu.1 huz hz.2 ?_ (ih hi' u hu heu)
      rw [hez, heu]
      apply lt_of_mul_lt_mul_right _ hsum.le
      rw [heq, mul_comm (w i)]
      exact mul_lt_mul_of_pos_right hbudget (hw i hi)
  exact run n le_rfl b (right_mem_Icc.mpr hb.le) hvn.symm

/-- For `X > C`, the local split estimate implies that all of the deficit can
be traversed by time `X`. Only the first partition must be uniform in `k`. -/
theorem eventually_threshold_progress {C X : ℝ}
    (hC : 1 < C) (hc : C - 1 - Real.log C = 9 * Real.log 2) (hX : C < X)
    {P : ℕ → ℝ → ℝ → Prop}
    (hstart : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioc (1 : ℝ) X, P k t 0)
    (hstep : ∀ s ∈ Ioo (1 : ℝ) X, ∀ q ∈ Ioo 0 (thresholdRate s),
      ∀ᶠ k : ℕ in atTop, ∀ x y u v : ℝ, s ≤ x → x < y → y ≤ X →
      0 ≤ u → u < v → v ≤ k →
      (v - u) * Real.log 2 < (y - x) * q * splitFactor k u →
      P k x u → P k y v) :
    ∀ᶠ k : ℕ in atTop, P k X k := by
  have hX₁ := hC.trans hX
  obtain ⟨n, t, q, h₀, hn, ht, hsum⟩ := exists_lower_partition hX₁
    (continuousOn_thresholdRate.mono Icc_subset_Ici_self)
    (monotoneOn_thresholdRate.mono Icc_subset_Ici_self)
    (fun _ hx => thresholdRate_pos hx.1) (integral_thresholdRate_gt hC hc hX)
  have hg : StrictMonoOn t (Iic n) :=
    strictMonoOn_Iic_of_lt_succ fun i hi => (ht i hi).1
  have htime (i : ℕ) (hi : i < n) : t i ∈ Ioo 1 X := by
    rw [← hn]
    exact ⟨h₀.trans_le (hg.monotoneOn (Nat.zero_le n) hi.le (Nat.zero_le i)),
      hg hi.le self_mem_Iic hi⟩
  have hlocal : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range n,
      ∀ x y u v : ℝ, t i ≤ x → x < y → y ≤ X → 0 ≤ u → u < v → v ≤ k →
      (v - u) * Real.log 2 < (y - x) * q i * splitFactor k u → P k x u → P k y v := by
    refine (eventually_all_finset _).mpr ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact hstep _ (htime i hi') _ (ht i hi').2
  filter_upwards [hstart, hlocal, tendsto_thresholdCost.eventually_lt_const hsum,
    eventually_ge_atTop 1] with k hinit hmove hkbudget hk
  have hk₀ : (0 : ℝ) < k := by positivity
  rw [← hn]
  refine progress_of_rate_sum (t := t) (q := q) hk₀
    (continuous_thresholdCost k).continuousOn ((strictMono_thresholdCost k).strictMonoOn _)
    (fun i hi => ⟨(ht i hi).1, (ht i hi).2.1⟩)
    (by simpa only [thresholdCost_zero, sub_zero] using hkbudget) ?_
    (hinit _ ⟨h₀, hn ▸ hg.monotoneOn (Nat.zero_le n) self_mem_Iic (Nat.zero_le n)⟩)
  intro i hi a b ha hab hb hbudget
  let f := fun z : ℝ => Real.log 2 * (splitFactor k z)⁻¹
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf : Continuous f := continuous_const.mul (continuous_inv_splitFactor k)
  have hpos (z : ℝ) : 0 < f z := mul_pos hlog (inv_pos.mpr (splitFactor_pos k z))
  have hm : AntitoneOn f (Icc a b) := by
    intro x hx y hy hxy
    apply mul_le_mul_of_nonneg_left _ hlog.le
    simpa only [one_div] using one_div_le_one_div_of_le (splitFactor_pos k x)
      (monotoneOn_splitFactor k (ha.trans hx.1) (ha.trans hy.1) hxy)
  have hcost : (∫ z in a..b, f z) < (t (i+1) - t i) * q i := by
    simpa only [f, thresholdCost_sub, intervalIntegral.integral_const_mul] using hbudget
  refine progress_of_integral_cost (P := P k) (ht i hi).1 hab hf.continuousOn hm (fun z _ => hpos z) hcost ?_
  intro x y u v hx hxy hy hu huv hv h
  have htX : t (i + 1) ≤ X := hn ▸ hg.monotoneOn hi self_mem_Iic hi
  refine hmove i (Finset.mem_range.mpr hi) x y u v hx hxy (hy.trans htX) (ha.trans hu)
    huv (hv.trans hb) ?_
  apply (div_lt_iff₀ (splitFactor_pos k u)).mp
  simpa only [f, div_eq_mul_inv, mul_assoc] using h

end QubitThreshold
