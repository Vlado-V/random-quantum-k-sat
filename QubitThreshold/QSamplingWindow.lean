/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingClose
public import QubitThreshold.QWindowDefs
public import QubitThreshold.QCycles
public import QubitThreshold.QDriftProgress

/-!
# Closing batch length and exceptional roots

The increment from four to six widths supplies at least one full width
of fresh trials after rounding. Uniformly sampled preferred words do not
alter the count of support roots with short cycles.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

variable {k n : ℕ} {δ L : ℝ}

theorem closing_batch_bounds (hk : 0 < k) (hd : 0 < δ) (hL : 0 < L)
    (hn : (k : ℝ)^2 ≤ δ * L * n) :
    count n k L (1 / Real.exp 1 + 4 * δ) ≤ count n k L (1 / Real.exp 1 + 6 * δ) ∧
    δ * L * n / (k : ℝ)^2 ≤
      ((count n k L (1 / Real.exp 1 + 6 * δ) -
        count n k L (1 / Real.exp 1 + 4 * δ) : ℕ) : ℝ) := by
  have hxy : 1 / Real.exp 1 + 4 * δ ≤ 1 / Real.exp 1 + 6 * δ := by linarith
  refine ⟨FinalDrift.count_mono n k hL.le hxy, ?_⟩
  refine le_trans ?_ (FinalDrift.count_sub_lower n k hL.le (by positivity) hxy)
  have hu : (1 : ℝ) ≤ δ * L * n / (k : ℝ)^2 := (one_le_div (by positivity)).mpr hn
  rw [show (1 / Real.exp 1 + 6 * δ - (1 / Real.exp 1 + 4 * δ)) * L * n / (k : ℝ)^2 =
    2 * (δ * L * n / (k : ℝ)^2) by ring]
  linarith only [hu]

theorem eventually_closing_batch_size (k : ℕ) (hd : 0 < δ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, (k : ℝ)^2 ≤ δ * L * n :=
  (Tendsto.const_mul_atTop (mul_pos hd hL) tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop _)

variable {q : ℕ} [NeZero q]

theorem qprob_few_badRoots_clause (hk : 1 ≤ k) (K r : ℕ) (L x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => qprob (fun w : Fin (count n k L x) → Clause n k q r =>
      ((badRoots (fun i => (w i).1.1) k K).card : ℝ) < ε * n)) atTop (𝓝 1) := by
  refine (qprob_few_badRoots_count hk K L x hε).congr fun n => ?_
  exact (qprob_forget_marks (M := Fin r → Word q (Fin n))
    (fun w : Fin (count n k L x) → Edge n k =>
      ((badRoots (supports w) k K).card : ℝ) < ε * n)).symm

theorem qprob_few_badRoots_window (hk : 1 ≤ k) (K r : ℕ) (L : ℝ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => qprob (fun w :
      Fin (count n k L (1 / Real.exp 1 + 6 * δ)) → Clause n k q r =>
        ((badRoots (fun i => (w i).1.1) k K).card : ℝ) < δ * n / (10 * k))) atTop (𝓝 1) := by
  have hε : 0 < δ / (10 * (k : ℝ)) := by positivity
  simpa only [div_mul_eq_mul_div] using
    qprob_few_badRoots_clause (q := q) hk K r L (1 / Real.exp 1 + 6 * δ) hε

end RandomQSAT
