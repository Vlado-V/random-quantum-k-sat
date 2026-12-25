/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDriftProgress

/-!
# Exponential decay with a per-clause exceptional probability

At a fixed word, each fresh clause contracts the expected weight except
for a small additive error. Its cumulative contribution is bounded by the
fixed point of the affine update. Both that contribution and the decaying
initial weight are negligible relative to the proposed target.
-/

@[expose] public section
open Filter Topology
namespace RandomQSAT

namespace WordRecursion

/-- Sum the geometric contribution of exceptional histories by comparison
with the fixed point of the affine map. -/
theorem iterate {a m : ℕ} {r e z : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (he : 0 ≤ e)
    (U : ℕ → ℝ) (hstep : ∀ j ≥ a, U (j+1) ≤ U j * r + e)
    (ha : U a ≤ z) (ham : a ≤ m) :
    U m ≤ z * r ^ (m - a) + e / (1 - r) := by
  induction m, ham using Nat.le_induction with
  | base =>
    rw [Nat.sub_self, pow_zero, mul_one]
    exact ha.trans (le_add_of_nonneg_right (div_nonneg he (sub_nonneg.mpr hr'.le)))
  | succ m ham ih =>
    have hfix : e / (1 - r) * r + e = e / (1 - r) := by
      have hne : 1 - r ≠ 0 := (sub_pos.mpr hr').ne'
      field_simp
      ring
    refine (hstep m ham).trans ((add_le_add (mul_le_mul_of_nonneg_right ih hr) le_rfl).trans ?_)
    rw [show m+1-a=m-a+1 by omega, pow_succ, add_mul, add_assoc, hfix, mul_assoc]

variable {k : ℕ} {L x y u v b c : ℝ}

private theorem cut_eq (n k : ℕ) (u : ℝ) :
    FinalDrift.cut 1 n k (u/k) = Real.exp (-(u*n/(k:ℝ)^2)) := by
  rw [FinalDrift.cut, Nat.cast_one, one_pow, one_mul]
  congr 1
  ring

/-- Normalize the initial term by the target. The strict gain in the
exponent absorbs the rounding of the clause counts. -/
theorem tendsto_initial (hk : 0 < k) (hL : 0 < L) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x < y) (hcost : v-u < (y-x)*b) :
    Tendsto (fun n : ℕ => Real.exp (-(u*n/(k:ℝ)^2)) *
      Real.exp (-(b/L)) ^ (count n k L y - count n k L x) /
        Real.exp (-(v*n/(k:ℝ)^2))) atTop (𝓝 0) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hs : (v/k-u/k)*k < b*(y-x) := by
    rw [← sub_div, div_mul_cancel₀ _ hk', mul_comm b]
    exact hcost
  refine (FinalDrift.tendsto_error (q := 1) (by decide) hk hL hx hxy.le hb hs).congr fun n => ?_
  rw [FinalDrift.error, cut_eq, cut_eq]

/-- Normalize the fixed point by the target. For fixed arity its exponent
has the required gap whenever `v < c k`. -/
theorem tendsto_exceptional (hk : 0 < k) (hv : v < c*k) (r : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (-(c*n/k)) / (1-r) /
      Real.exp (-(v*n/(k:ℝ)^2))) atTop (𝓝 0) := by
  let d := (c*k - v) / (k:ℝ)^2
  have hd : 0 < d := div_pos (sub_pos.mpr hv) (by positivity)
  have ht : Tendsto (fun n : ℕ => d * n) atTop atTop :=
    Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).div_const (1-r)
  rw [zero_div] at he
  refine he.congr fun n => ?_
  change Real.exp (-(d*n)) / (1-r) = _
  rw [div_right_comm _ (1-r) (Real.exp _), ← Real.exp_sub]
  congr 2
  unfold d
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end WordRecursion

variable {k : ℕ} {L x y u v b c : ℝ}

/-- Uniformly in the weight sequence, a strictly affordable increase in
the exponent is attained for all sufficiently large numbers of sites. -/
theorem eventually_word_recursion (hk : 0 < k) (hL : 0 < L) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x < y) (hv : v < c*k) (hcost : v-u < (y-x)*b) :
    ∀ᶠ n : ℕ in atTop, ∀ U : ℕ → ℝ,
      (∀ m ≥ count n k L x, U (m+1) ≤ U m * Real.exp (-(b/L)) + Real.exp (-(c*n/k))) →
      U (count n k L x) ≤ Real.exp (-(u*n/(k:ℝ)^2)) →
      U (count n k L y) ≤ Real.exp (-(v*n/(k:ℝ)^2)) := by
  have hr : Real.exp (-(b/L)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hb hL))
  have ht := (WordRecursion.tendsto_initial hk hL hb hx hxy hcost).add
    (WordRecursion.tendsto_exceptional hk hv (Real.exp (-(b/L))))
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))] with n hn U hs ha
  refine (WordRecursion.iterate (Real.exp_pos _).le hr (Real.exp_pos _).le
    U hs ha (FinalDrift.count_mono n k hL.le hxy.le)).trans ?_
  rw [← div_le_one (Real.exp_pos _), add_div]
  exact le_of_lt hn

end RandomQSAT
