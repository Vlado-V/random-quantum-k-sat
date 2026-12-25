/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPathBlocks
public import QubitThreshold.QPathBudget
public import QubitThreshold.QPathJensen
public import QubitThreshold.QRefresh
public import QubitThreshold.QFiber

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An entropy deficit from a path survival estimate

A common set of data with small path survival controls all sufficiently
large subfamilies at once. The logarithmic cost of the initial condition
uses five of the fifty units in the exponential rate. The remaining
forty-five force an entropy deficit in the refreshed blocks, which then
transfers to uniform supports of the original arity.
-/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset
variable {n k q P s : ℕ} {L : ℝ} {F A : Finset (Word q (Fin n))}

/-- Compare a path lower bound in the subfamily to a survival upper bound
in the whole family, keeping the exact deficit on the large blocks. -/
theorem refreshStay_deficit (hq : 0 < q) (hfit : P * s ≤ n) (hsub : F ⊆ A)
    (hsize : (q : ℝ)^n * Real.exp (-(5 * Real.log k) * n / k) ≤ (F.card : ℝ))
    (hstay : (∑ π, refreshStay (permutedBlocks hfit π) A) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ Real.exp (-50 * n * Real.log k / k)) :
    F.Nonempty ∧ 45 * n * Real.log k / k ≤ P * avgV F s := by
  have hq' : 0 < (q : ℝ)^n := pow_pos (Nat.cast_pos.mpr hq) n
  have hF : F.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos hq' (Real.exp_pos _)).trans_le hsize))
  have hlog := refreshStay_log_mean_lower hq hsub hF (permutedBlocks hfit) hstay
  rw [permutedBlocks_mean_deficit] at hlog
  have hm := Real.log_le_log (Real.exp_pos _)
    ((le_div_iff₀ hq').mpr ((mul_comm _ _).le.trans hsize))
  rw [Real.log_exp] at hm
  refine ⟨hF, ?_⟩
  simp only [div_eq_mul_inv] at hm hlog ⊢
  linarith only [hm, hlog]

/-- Small survival implies the same entropy bound for every large
subfamily. Neither the block packing nor the error depends on it. -/
theorem windowEntropy_of_refreshStay (hq : 0 < q) (hk : 2 ≤ k) (hn : k * k ≤ n)
    (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (hstay : (∑ π, refreshStay (permutedBlocks (refreshCount_fit hk hd hd' n) π) A) /
      Fintype.card (Equiv.Perm (Fin n)) ≤ Real.exp (-50 * n * Real.log k / k)) :
    WindowEntropy A k L := by
  intro F hsub hsize
  let s := ⌊1000 * (n : ℝ) / k⌋₊
  have hfit := refreshCount_fit hk hd hd' n
  obtain ⟨hF, hl⟩ := refreshStay_deficit hq hfit hsub hsize hstay
  have hp := refreshCount_pos hk hd
  have hks : k ≤ s := refresh_block_large hk hn
  have hsn : s ≤ n := (Nat.le_mul_of_pos_left s hp).trans hfit
  have hk' : 0 < k := by omega
  have hs : (s : ℝ) * k ≤ 1000 * n :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk')).mp (Nat.floor_le (by positivity))
  exact (refresh_cost_le hk' (hk'.trans_le hks) hp hs
    (refreshCount_upper hk hd hd') hl).trans (fiberMean_mono hF hks hsn)

/-- The separated-word survival estimate implies the uniform entropy bound
with an exponentially small exceptional probability. -/
theorem windowEntropy_whp {Ω : Type} [Fintype Ω] (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hn : k * k ≤ n) (hd : 0 < width k L) (hd' : width k L ≤ 1) (G : Ω → Prop)
    (A : Ω → Finset (Word q (Fin n))) (h : WindowMany k L G A) :
    qprob G - Real.exp (-50 * n * Real.log k / k) ≤
      qprob (fun w => G w ∧ WindowEntropy (A w) k L) := by
  have hfit := refreshCount_fit hk hd hd' n
  have hkn : k ≤ n := (Nat.le_mul_of_pos_left k (by omega : 0 < k)).trans hn
  have hup := refresh_whp_bound hq hk hkn hd hd' G A h (permutedBlocks hfit)
    (permutedBlocks_card hfit) (permutedBlocks_disjoint hfit)
  exact hup.trans (qprob_mono fun _ hw =>
    ⟨hw.1, windowEntropy_of_refreshStay (by omega) hk hn hd hd' hw.2⟩)

end RandomQSAT
