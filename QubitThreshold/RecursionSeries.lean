/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.RecursionDefs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exponential iteration and finite truncations

The cutoff is taken to infinity at fixed depth, using finite initial segments
of the nonnegative exponential series as lower bounds. Above the critical point,
one diagonal coefficient exceeds one by the ratio test.
-/

@[expose] public section

open Filter Finset Topology
noncomputable section

namespace QubitThreshold

/-- Limit of the multiplicity of selections of `r` sites from `p` blocks. -/
def blockWeight (c : ℝ) (p r : ℕ) : ℝ :=
  (p * c) ^ r / r.factorial

lemma blockWeight_nonneg {c : ℝ} (hc : 0 ≤ c) (p r : ℕ) : 0 ≤ blockWeight c p r := by
  unfold blockWeight
  positivity

lemma blockWeight_pos {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 0 < p) (r : ℕ) :
    0 < blockWeight c p r := by
  unfold blockWeight
  positivity

/-- Iteration with at most `Q` sites selected in a round. -/
def cutGrowth (c : ℝ) (Q : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | h + 1, p => ∑ r ∈ range (Q + 1), blockWeight c p r * cutGrowth c Q h r

@[simp] lemma cutGrowth_base (c : ℝ) (Q p : ℕ) : cutGrowth c Q 0 p = 1 := rfl

@[simp] lemma cutGrowth_zero (c : ℝ) (Q h : ℕ) : cutGrowth c Q h 0 = 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cutGrowth, Finset.sum_eq_single 0]
    · simp [blockWeight, ih]
    · intro r _ hr
      simp [blockWeight, zero_pow hr]
    · simp

lemma cutGrowth_step (c : ℝ) (Q h p : ℕ) :
    cutGrowth c Q (h + 1) p =
      1 + ∑ r ∈ Icc 1 Q, blockWeight c p r * cutGrowth c Q h r := by
  have hi : Ico 1 (Q + 1) = Icc 1 Q := by
    ext k
    simp only [mem_Ico, mem_Icc, Nat.lt_succ_iff]
  rw [cutGrowth, ← hi, Finset.sum_Ico_eq_add_neg _ (Nat.succ_pos Q)]
  simp [blockWeight]

lemma cutGrowth_nonneg {c : ℝ} (hc : 0 ≤ c) (Q h p : ℕ) : 0 ≤ cutGrowth c Q h p := by
  induction h generalizing p with
  | zero => simp
  | succ h ih =>
    rw [cutGrowth]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (blockWeight_nonneg hc _ _) (ih r)

/-- Untruncated one-block iteration. -/
def expGrowth (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | h + 1 => Real.exp (c * expGrowth c h)

lemma expGrowth_pos (c : ℝ) (h : ℕ) : 0 < expGrowth c h := by
  cases h with
  | zero => exact one_pos
  | succ h => exact Real.exp_pos _

lemma expGrowth_monotone {c : ℝ} (hc : 0 ≤ c) : Monotone (expGrowth c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    rw [expGrowth, expGrowth]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hc (expGrowth_pos c 0).le)
  | succ n ih =>
    change Real.exp (c * expGrowth c n) ≤ Real.exp (c * expGrowth c (n + 1))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ih hc)

lemma exists_lt_expGrowth {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ m : ℝ, Real.exp (c * m) = m → b < m) :
    ∃ h, b < expGrowth c h := by
  by_contra! h
  have ht := tendsto_atTop_ciSup (expGrowth_monotone hc)
    (show BddAbove (Set.range (expGrowth c)) from
      ⟨b, by rintro _ ⟨n, rfl⟩; exact h n⟩)
  have hf : Real.exp (c * ⨆ n, expGrowth c n) = ⨆ n, expGrowth c n :=
    tendsto_nhds_unique (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul c))
      ((tendsto_add_atTop_iff_nat 1).mpr ht)
  exact (hb _ hf).not_ge (ciSup_le h)

private lemma expGrowth_hasSum (c : ℝ) (h p : ℕ) :
    HasSum (fun r => blockWeight c p r * expGrowth c h ^ r) (expGrowth c (h + 1) ^ p) := by
  rw [expGrowth, ← Real.exp_nat_mul, ← mul_assoc, Real.exp_eq_exp_ℝ]
  convert NormedSpace.expSeries_div_hasSum_exp ((p * c) * expGrowth c h) using 1
  ext r
  simp [blockWeight, mul_pow, div_mul_eq_mul_div]

lemma cutGrowth_le {c : ℝ} (hc : 0 ≤ c) (Q h p : ℕ) :
    cutGrowth c Q h p ≤ expGrowth c h ^ p := by
  induction h generalizing p with
  | zero => simp [expGrowth]
  | succ h ih =>
    have hs := expGrowth_hasSum c h p
    rw [cutGrowth]
    calc
      _ ≤ ∑ r ∈ range (Q + 1), blockWeight c p r * expGrowth c h ^ r :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih r) (blockWeight_nonneg hc p r)
      _ ≤ _ := by
        simpa only [hs.tsum_eq] using
          hs.summable.sum_le_tsum (range (Q + 1))
            (fun r _ => mul_nonneg (blockWeight_nonneg hc p r)
              (pow_nonneg (expGrowth_pos c h).le r))

theorem tendsto_cutGrowth {c : ℝ} (hc : 0 ≤ c) (h p : ℕ) :
    Tendsto (fun Q => cutGrowth c Q h p) atTop (𝓝 (expGrowth c h ^ p)) := by
  induction h generalizing p with
  | zero => simp [expGrowth]
  | succ h ih =>
    refine tendsto_order.mpr ⟨?_, fun b hb => Eventually.of_forall fun Q =>
      (cutGrowth_le hc Q _ _).trans_lt hb⟩
    intro a ha
    obtain ⟨M, hM⟩ := ((expGrowth_hasSum c h p).tendsto_sum_nat.eventually
      (lt_mem_nhds ha)).exists
    have ht : Tendsto (fun Q => ∑ r ∈ range M, blockWeight c p r * cutGrowth c Q h r)
        atTop (𝓝 (∑ r ∈ range M, blockWeight c p r * expGrowth c h ^ r)) :=
      tendsto_finsetSum _ (fun r _ => (ih r).const_mul (blockWeight c p r))
    filter_upwards [ht.eventually (lt_mem_nhds hM), eventually_ge_atTop M] with Q hQ hMQ
    rw [cutGrowth]
    exact hQ.trans_le (sum_le_sum_of_subset_of_nonneg
      (range_mono (hMQ.trans (Nat.le_succ _))) fun r _ _ =>
        mul_nonneg (blockWeight_nonneg hc p r) (cutGrowth_nonneg hc _ _ _))

/-- A finite cutoff and depth attain any strict lower estimate for every
fixed point of the exponential map. -/
theorem exists_lt_cutGrowth {c b : ℝ} (hc : 0 ≤ c)
    (hb : ∀ m : ℝ, Real.exp (c * m) = m → b < m) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ h : ℕ, b < cutGrowth c Q h 1 := by
  obtain ⟨h, hh⟩ := exists_lt_expGrowth hc hb
  have ht := tendsto_cutGrowth hc h 1
  rw [pow_one] at ht
  obtain ⟨Q, hQ, h₁⟩ := ((ht.eventually (lt_mem_nhds hh)).and (eventually_ge_atTop 1)).exists
  exact ⟨Q, h₁, h, hQ⟩

private lemma blockWeight_diagonal_succ (c : ℝ) {n : ℕ} (hn : 0 < n) :
    blockWeight c (n + 1) (n + 1) =
      (c * (1 + 1 / (n : ℝ)) ^ n) * blockWeight c n n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold blockWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [mul_pow (n : ℝ) c, mul_pow ((n : ℝ) + 1) c]
  rw [show 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n by field_simp, div_pow]
  field_simp

/-- Above `1/e`, the ratio of consecutive diagonal coefficients tends to
`c * e > 1`. This bypasses any factorial asymptotic estimate. -/
theorem tendsto_blockWeight_atTop {c : ℝ} (hc : 1 / Real.exp 1 < c) :
    Tendsto (fun n : ℕ => blockWeight c n n) atTop atTop := by
  have hc' : 0 < c := lt_trans (by positivity) hc
  obtain ⟨l, hl, hcl⟩ := exists_between ((div_lt_iff₀ (Real.exp_pos 1)).mp hc)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (((Real.tendsto_one_add_div_pow_exp 1).const_mul c).eventually (lt_mem_nhds hcl))
  rw [← tendsto_add_atTop_iff_nat (M + 1)]
  refine tendsto_atTop_of_geom_le
    (blockWeight_pos hc' (Nat.zero_lt_succ _) _) hl ?_
  intro n
  rw [show n + 1 + (M + 1) = n + (M + 1) + 1 by omega]
  rw [blockWeight_diagonal_succ c (by omega)]
  exact mul_le_mul_of_nonneg_right (hM _ (by omega)).le (blockWeight_nonneg hc'.le _ _)

/-- Some diagonal coefficient is strictly greater than one. -/
theorem exists_blockWeight_gt_one {c : ℝ} (hc : 1 / Real.exp 1 < c) :
    ∃ Q : ℕ, 1 ≤ Q ∧ 1 < blockWeight c Q Q := by
  have ht := tendsto_blockWeight_atTop hc
  exact (eventually_ge_atTop 1 |>.and (ht.eventually (eventually_gt_atTop 1))).exists

end QubitThreshold
