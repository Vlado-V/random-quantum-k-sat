/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import QubitThreshold.QLimitGrowth
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated exponential estimates for the early rounds

A geometric tilt bounds the omitted terms uniformly on the compact
interval. Past that interval the first seven terms already give the
linear bound for continuing the process.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
namespace RandomQSAT

/-- Multiply each omitted term by `a^(s-h) ≥ 1`, then sum the full
exponential series at `u*a`. -/
theorem exp_sub_tilt_le {u a : ℝ} (hu : 0 ≤ u) (ha : 1 ≤ a) (h : ℕ) :
    Real.exp u - Real.exp (u * a) / a^h ≤ ∑ s ∈ range h, u^s / (s.factorial : ℝ) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hs : HasSum (fun s : ℕ => u^s / (s.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  rw [sub_le_iff_le_add]
  refine le_of_tendsto hs.tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop h] with m hm
  rw [← sum_range_add_sum_Ico _ hm, add_le_add_iff_left, le_div_iff₀ (by positivity), sum_mul]
  calc
    _ ≤ ∑ s ∈ Ico h m, (u * a)^s / (s.factorial : ℝ) := by
      refine sum_le_sum fun s hs => ?_
      rw [mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (mem_Ico.mp hs).1) (by positivity))
        (by positivity)
    _ ≤ ∑ s ∈ range m, (u * a)^s / (s.factorial : ℝ) :=
      sum_le_sum_of_subset_of_nonneg
        (fun s hs => mem_range.mpr (mem_Ico.mp hs).2) (fun _ _ _ => by positivity)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) _

/-- The tilt `a = (exp 100)^d` supplies any fixed power of `k`.
The numerator is constant across arities, scales and rounds. -/
theorem earlyCut_exp_error {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 3) (d : ℕ) :
    Real.exp u - Real.exp (3 * Real.exp 100 ^ d) / (k : ℝ)^d ≤
      ∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ) := by
  have hk₀ : 0 < (k : ℝ) := by positivity
  have hp : (k : ℝ) ≤ Real.exp 100 ^ earlyCut k := by
    rw [← Real.exp_nat_mul]
    exact (Real.exp_log hk₀).symm.le.trans (Real.exp_le_exp.mpr
      ((div_le_iff₀ (by norm_num : (0 : ℝ) < 100)).mp (Nat.le_ceil _)))
  have hd := pow_le_pow_left₀ hk₀.le hp d
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hd
  have ha : 1 ≤ Real.exp 100 ^ d := one_le_pow₀ (Real.one_le_exp (by norm_num))
  refine le_trans (sub_le_sub_left ?_ _) (exp_sub_tilt_le hu ha (earlyCut k))
  exact div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hu' (by positivity))) (by positivity) hd

/-- The omitted tail is `o(1/k)` even along a varying sequence of rounds. -/
theorem tendsto_earlyCut_remainder {u : ℕ → ℝ} (hu : ∀ᶠ k in atTop, u k ∈ Set.Icc 0 3) :
    Tendsto (fun k : ℕ => (k : ℝ) * (Real.exp (u k) -
      ∑ s ∈ range (earlyCut k), u k ^ s / (s.factorial : ℝ))) atTop (𝓝 0) := by
  let C := Real.exp (3 * Real.exp 100 ^ 2)
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hu] with k huk
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Real.sum_le_exp_of_nonneg huk.1 _))
  filter_upwards [eventually_gt_atTop 0, hu] with k hk huk
  have hb := sub_le_comm.mp (earlyCut_exp_error hk huk.1 huk.2 2)
  refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)).trans_eq ?_
  change (k : ℝ) * (C / (k : ℝ)^2) = C * (1 / k)
  field_simp

/-- The uniform `O(1/k)` error fits into the width for all large arities. -/
theorem Growth.earlyCut_exp {L : ℕ → ℝ} (_h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, 0 ≤ u → u ≤ 3 →
      Real.exp u - width k (L k) / 100 ≤
        ∑ s ∈ range (earlyCut k), u^s / (s.factorial : ℝ) := by
  let C := Real.exp (3 * Real.exp 100)
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hlog.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C^2))]
      with k hk hl hc
  intro u hu hu'
  have he := earlyCut_exp_error hk hu hu' 1
  rw [pow_one, pow_one] at he
  refine le_trans (sub_le_sub_left ?_ _) he
  have hk₀ : 0 < (k : ℝ) := by positivity
  have hs : C / k ≤ Real.sqrt (Real.log k / k) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    calc
      _ ≤ (k : ℝ) / (k : ℝ)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)
      _ = 1 / (k : ℝ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hl hk₀.le
  apply hs.trans
  have hx : 0 ≤ (k : ℝ) * Real.sqrt (Real.log k / L k) := by positivity
  unfold width
  linarith only [hx, Real.sqrt_nonneg (Real.log k / k)]

/-- The sixth-order Taylor polynomial grows faster than the required
linear function on the entire interval `u ≥ 3`. -/
theorem exp_poly_six {u : ℝ} (hu : 3 ≤ u) :
    2.2 * Real.exp 1 * u ≤ ∑ s ∈ range 7, u^s / (s.factorial : ℝ) := by
  have he : 2.2 * Real.exp 1 ≤ 6 := by linarith only [Real.exp_one_lt_d9]
  refine le_trans (mul_le_mul_of_nonneg_right he (by linarith : 0 ≤ u)) ?_
  obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le hu
  norm_num [sum_range_succ, Nat.factorial]
  apply sub_nonneg.mp
  ring_nf
  positivity

end RandomQSAT
