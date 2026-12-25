/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.EntropyAnalysis

/-!
# The weighted finite-arity profile

Use the parameter `r = k(1 - 1/a)` in the weighted clique inequality.
Then `y = r (1 - r/k)^(k-1)` with `0 ≤ r ≤ 1`. Its logarithmic correction
to the limiting branch is between `(r - r²/2)/k` and `r/k`, including at
the endpoint. This gives the extra room above the limiting critical value.
-/

@[expose] public section

open Set Filter Topology
noncomputable section
namespace QubitThreshold

namespace EntropyTools

/-- The finite-arity branch in the unit-interval parameter. -/
def finiteBranch (k : ℕ) (r : ℝ) : ℝ := r * (1 - r / k) ^ (k - 1)

/-- Parameter corresponding to the smaller finite-arity solution. -/
def finiteParam (k : ℕ) : ℝ → ℝ := Function.invFunOn (finiteBranch k) (Icc 0 1)

/-- Logarithm of the correction factor to the limiting exponential. -/
def correction (k : ℕ) (r : ℝ) : ℝ := r + ((k : ℝ) - 1) * Real.log (1 - r / k)

variable {k : ℕ} {r : ℝ}

theorem cast_ge_two (hk : 2 ≤ k) : 2 ≤ (k : ℝ) := by exact_mod_cast hk

theorem base_ge_half (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    1 / 2 ≤ 1 - r / k := by
  have h := cast_ge_two hk
  have hp : (0 : ℝ) < k := by linarith
  linarith [(div_le_iff₀ hp).mpr (show r ≤ (1 / 2 : ℝ) * k by linarith [hr.2])]

theorem base_pos (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    0 < 1 - r / k := lt_of_lt_of_le (by norm_num) (base_ge_half hk hr)

theorem correction_deriv (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    HasDerivAt (correction k) ((1 - r) / (k - r)) r := by
  have h := cast_ge_two hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hkr : 0 < (k : ℝ) - r := by linarith [hr.2]
  have hd := (((hasDerivAt_id' r).div_const (k : ℝ)).const_sub 1).log (base_pos hk hr).ne'
  convert (hasDerivAt_id' r).add (hd.const_mul ((k : ℝ) - 1)) using 1
  · rfl
  · field_simp
    ring

theorem correction_cont (hk : 2 ≤ k) :
    ContinuousOn (correction k) (Icc 0 1) :=
  fun _ hr => (correction_deriv hk hr).continuousAt.continuousWithinAt

theorem correction_mono (hk : 2 ≤ k) :
    MonotoneOn (correction k) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (correction_cont hk)
    (fun r hr => (correction_deriv hk (interior_subset hr)).hasDerivWithinAt) ?_
  intro r hr
  have h : r ∈ Icc (0 : ℝ) 1 := interior_subset hr
  exact div_nonneg (sub_nonneg.mpr h.2) (by linarith [h.2, cast_ge_two hk])

@[simp] theorem correction_zero (k : ℕ) : correction k 0 = 0 := by simp [correction]

theorem correction_nonneg (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    0 ≤ correction k r := by
  simpa only [correction_zero] using correction_mono hk (left_mem_Icc.mpr zero_le_one) hr hr.1

/-- A quadratic lower estimate, sharp to first order at the critical load. -/
theorem correction_lower (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    (r - r ^ 2 / 2) / k ≤ correction k r := by
  have h := cast_ge_two hk
  have hp : (0 : ℝ) < k := by linarith
  let f : ℝ → ℝ := fun z => correction k z - (z - z^2 / 2) / k
  have hd : ∀ z ∈ Icc (0 : ℝ) 1,
      HasDerivAt f ((1 - z) / (k - z) - (1 - z) / k) z := by
    intro z hz
    have hq : HasDerivAt (fun v : ℝ => (v - v^2 / 2) / k) ((1 - z) / k) z := by
      convert ((hasDerivAt_id' z).sub ((hasDerivAt_pow 2 z).div_const 2)).div_const (k : ℝ)
        using 1
      norm_num
    exact (correction_deriv hk hz).sub hq
  have hm : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt) ?_
    intro z hz
    have hz' : z ∈ Icc (0 : ℝ) 1 := interior_subset hz
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (sub_nonneg.mpr hz'.2)
      (by linarith [hz'.2]) (sub_le_self _ hz'.1))
  have h0 := hm (left_mem_Icc.mpr zero_le_one) hr hr.1
  simpa [f, sub_nonneg] using h0

theorem correction_upper (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    correction k r ≤ 1 / k := by
  have h := cast_ge_two hk
  have hp : (0 : ℝ) < k := by linarith
  calc
    correction k r ≤ r + ((k : ℝ) - 1) * ((1 - r / k) - 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (base_pos hk hr)) (by linarith)) _
    _ = r / k := by field_simp; ring
    _ ≤ (1 : ℝ) / k := div_le_div_of_nonneg_right hr.2 hp.le

theorem exp_correction (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    Real.exp (correction k r - r) = (1 - r / k) ^ (k - 1) := by
  have hn : 1 ≤ k := by omega
  rw [correction, add_sub_cancel_left,
    show (k : ℝ) - 1 = ↑(k - 1) by rw [Nat.cast_sub hn, Nat.cast_one],
    Real.exp_nat_mul, Real.exp_log (base_pos hk hr)]

theorem finiteBranch_eq (hk : 2 ≤ k) (hr : r ∈ Icc 0 1) :
    finiteBranch k r = branch r * Real.exp (correction k r) := by
  rw [finiteBranch, ← exp_correction hk hr, branch, mul_assoc, ← Real.exp_add, sub_eq_neg_add]

theorem finiteBranch_mono (hk : 2 ≤ k) : StrictMonoOn (finiteBranch k) (Icc 0 1) := by
  intro r hr s hs hrs
  rw [finiteBranch_eq hk hr, finiteBranch_eq hk hs]
  exact (mul_lt_mul_of_pos_right (branch_mono hr hs hrs) (Real.exp_pos _)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (correction_mono hk hr hs hrs.le))
      (branch_maps hs).1)

theorem finiteBranch_cont (k : ℕ) : Continuous (finiteBranch k) := by
  unfold finiteBranch
  fun_prop

theorem finiteBranch_surj (k : ℕ) : SurjOn (finiteBranch k) (Icc 0 1) (Icc 0 (xi k)) := by
  simpa [SurjOn, finiteBranch, xi] using
    (intermediate_value_Icc zero_le_one (finiteBranch_cont k).continuousOn)

theorem finiteParam_mem {y : ℝ} (hy : y ∈ Icc 0 (xi k)) : finiteParam k y ∈ Icc (0 : ℝ) 1 :=
  Function.invFunOn_mem (finiteBranch_surj k hy)

theorem finiteParam_spec {y : ℝ} (hy : y ∈ Icc 0 (xi k)) :
    finiteBranch k (finiteParam k y) = y :=
  Function.invFunOn_eq (finiteBranch_surj k hy)

theorem finiteParam_cont (hk : 2 ≤ k) : ContinuousOn (finiteParam k) (Icc 0 (xi k)) :=
  continuousOn_unitInv (finiteBranch_cont k).continuousOn (finiteBranch_mono hk)
    (finiteBranch_surj k)

theorem unit_mul_mem {t x z : ℝ} (ht : t ∈ Icc 0 1) (hx : x ∈ Icc 0 z) :
    t * x ∈ Icc 0 z :=
  ⟨mul_nonneg ht.1 hx.1, (mul_le_of_le_one_left hx.1 ht.2).trans hx.2⟩

end EntropyTools

open EntropyTools

/-- The smaller solution of the weighted clique equation for `y ∈ [0,xi k]`. -/
def shearerA (k : ℕ) (y : ℝ) : ℝ := 1 / (1 - finiteParam k y / k)

theorem continuousOn_shearerA {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (shearerA k) (Icc 0 (xi k)) := by
  unfold shearerA
  exact continuousOn_const.div
    (continuousOn_const.sub ((finiteParam_cont hk).div_const _))
    (fun _ hy => (base_pos hk (finiteParam_mem hy)).ne')

theorem one_le_shearerA {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    1 ≤ shearerA k y := by
  unfold shearerA
  have hr := finiteParam_mem hy
  rw [le_div_iff₀ (base_pos hk hr), one_mul]
  exact sub_le_self _ (div_nonneg hr.1 (by positivity))

theorem shearerA_eq {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    1 - y / k * (shearerA k y) ^ (k - 1) = 1 / shearerA k y := by
  have he : finiteParam k y * (1 - finiteParam k y / k) ^ (k - 1) = y :=
    finiteParam_spec hy
  have hp := base_pos hk (finiteParam_mem hy)
  rw [shearerA, div_pow, one_pow, one_div_one_div]
  nth_rw 1 [← he]
  rw [mul_div_right_comm, mul_assoc, one_div, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]

/-- The precise hypotheses for the weighted Shearer estimate. -/
theorem shearerA_spec {k : ℕ} {y : ℝ} (hk : 2 ≤ k) (hy : y ∈ Icc 0 (xi k)) :
    ContinuousOn (fun t => shearerA k (t * y)) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ shearerA k (t * y)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 1 - t * y / k * (shearerA k (t * y)) ^ (k - 1) =
      1 / shearerA k (t * y)) := by
  exact ⟨(continuousOn_shearerA hk).comp' (f := fun t => t*y)
      (by fun_prop) (fun _ ht => unit_mul_mem ht hy),
    fun _ ht => one_le_shearerA hk (unit_mul_mem ht hy),
    fun _ ht => shearerA_eq hk (unit_mul_mem ht hy)⟩

theorem xi_eq_correction {k : ℕ} (hk : 2 ≤ k) :
    xi k = 1 / Real.exp 1 * Real.exp (correction k 1) := by
  simpa only [finiteBranch, xi, branch, one_mul, Real.exp_neg, one_div] using
    finiteBranch_eq hk (right_mem_Icc.mpr zero_le_one)

/-- A finite-arity gain of at least `1/(2ek)` over the limiting critical value. -/
theorem xi_lower {k : ℕ} (hk : 2 ≤ k) :
    1 / Real.exp 1 + (1 / Real.exp 1 / 2) / k ≤ xi k := by
  have hl := correction_lower hk (right_mem_Icc.mpr zero_le_one)
  rw [xi_eq_correction hk]
  calc
    _ = 1 / Real.exp 1 * (((1 : ℝ) - 1^2 / 2) / k + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((add_le_add_left hl 1).trans (Real.add_one_le_exp _)) (by positivity)

theorem xi_le_one {k : ℕ} (hk : 2 ≤ k) : xi k ≤ 1 := by
  exact pow_le_one₀ (base_pos hk (right_mem_Icc.mpr zero_le_one)).le
    (sub_le_self _ (by positivity))

theorem xi_pos {k : ℕ} (hk : 2 ≤ k) : 0 < xi k :=
  pow_pos (base_pos hk (right_mem_Icc.mpr zero_le_one)) _

theorem eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta; positivity

theorem eta_pos {k : ℕ} (hk : 0 < k) : 0 < eta k := by unfold eta; positivity

theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ)^k) = (Real.sqrt 2)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem tendsto_eta : Tendsto eta atTop (𝓝 0) := by
  unfold eta
  simpa only [sqrt_two_pow] using
    tendsto_pow_const_div_const_pow_of_one_lt 2 Real.one_lt_sqrt_two

theorem tendsto_mul_eta : Tendsto (fun k : ℕ => (k : ℝ) * eta k) atTop (𝓝 0) := by
  refine (tendsto_pow_const_div_const_pow_of_one_lt 3 Real.one_lt_sqrt_two).congr fun k => ?_
  rw [eta, sqrt_two_pow]
  ring

theorem eventually_xi_sub_eta :
    ∀ᶠ k : ℕ in atTop, 1 / Real.exp 1 ≤ xi k - 2 * eta k := by
  have hsmall : ∀ᶠ k : ℕ in atTop, (k : ℝ) * eta k < 1 / Real.exp 1 / 4 :=
    tendsto_mul_eta.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_ge_atTop 2, hsmall] with k hk h
  have hp : 0 < (k : ℝ) := by linarith [cast_ge_two hk]
  have hs : 2 * eta k ≤ (1 / Real.exp 1 / 2) / (k : ℝ) := by
    rw [le_div_iff₀ hp]
    linarith
  linarith [xi_lower hk]

theorem tendsto_xi : Tendsto xi atTop (𝓝 (1 / Real.exp 1)) := by
  have hc : Tendsto (fun k => correction k 1) atTop (𝓝 0) := by
    have hi : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
    refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
    · exact (eventually_ge_atTop 2).mono fun k hk => correction_nonneg hk hi
    · exact (eventually_ge_atTop 2).mono fun k hk => correction_upper hk hi
  have ht : Tendsto (fun _ : ℕ => 1 / Real.exp 1) atTop (𝓝 (1 / Real.exp 1)) :=
    tendsto_const_nhds
  have hs := ht.mul hc.rexp
  rw [Real.exp_zero, mul_one] at hs
  exact hs.congr' ((eventually_ge_atTop 2).mono fun k hk => (xi_eq_correction hk).symm)

end QubitThreshold
end
