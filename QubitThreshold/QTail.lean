/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QTailInitial
public import QubitThreshold.QTailWitness
public import QubitThreshold.QLimitGrowth

/-!
# Typical high-degree events for random QSAT

The number of high sites is small, and no small set containing a substantial
proportion of them has too many internal labels. Both properties hold with
probability tending to one, with a common arity cutoff for all scaled densities
in the unit interval.
-/

@[expose] public section

open Filter Topology QubitThreshold
namespace RandomQSAT

theorem tendsto_highSparsity {k : ℕ} {L x : ℝ}
    (hk : 4 ≤ k) (hL : 1 ≤ L) (hl : 20 ≤ Real.log L)
    (hη : margin k L ≤ 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k L x) → Edge n k =>
      highSparsity (supports w) k L x)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 - QTail.sparsityCost k / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (QTail.sparsityCost k)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => qprob_le_one _)
  filter_upwards [eventually_ge_atTop k] with n hn
  have := edge_nonempty hn
  have hbound := QTail.sparsity_bound hk hn hL hl hη hx
  rw [qprob_not] at hbound
  exact sub_le_comm.mp hbound

theorem Growth.eventually_high {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k (L k) x) → Edge n k =>
        highSmall (supports w) k (L k) x ∧ highSparsity (supports w) k (L k) x)) atTop (𝓝 1) := by
  filter_upwards [eventually_ge_atTop 4, h.tendsto.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp h.tendsto).eventually (eventually_ge_atTop 20),
    h.tendsto_margin.eventually (gt_mem_nhds zero_lt_one)] with k hk hL hl hη
  intro x hx
  exact qprob_tendsto_and (tendsto_highSmall hk hL hl hη.le hx)
    (tendsto_highSparsity hk hL hl hη.le hx)

end RandomQSAT
