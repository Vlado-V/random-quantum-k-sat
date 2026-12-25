/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMarkClosure
public import QubitThreshold.QSmall
public import QubitThreshold.QLimitGrowth
public import QubitThreshold.QProbTendsto

/-! # From the high-degree event to a marked exceptional set -/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

/-- For fixed arity and scale, the two site sparsity estimates hold
simultaneously with any high-probability high-degree event. -/
theorem tendsto_marked_of_high {k : ℕ} {L x : ℝ}
    (hk : 16 ≤ k) (hL : (k : ℝ)^2 ≤ L) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ht : Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k L x) → Edge n k =>
      highSmall (supports w) k L x ∧ highSparsity (supports w) k L x)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => qprob (fun w : Fin (count n k L x) → Edge n k =>
      ∃ H : Finset (Fin n), Marked (supports w) k L x H)) atTop (𝓝 1) := by
  have hm : ∀ᶠ n : ℕ in atTop, (count n k L x : ℝ) ≤ L * n :=
    (eventually_ge_atTop 1).mono fun _ hn => count_le (by omega) hn hL hx
  have hs := tendsto_siteSparse hk hL (fun n => count n k L x) hm
  have hi := tendsto_siteIncident hk hL (fun n => count n k L x) hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hr : 0 < rare k L := by unfold rare; positivity
  have hb := tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8 * (k : ℝ) / rare k L))
  refine qprob_tendsto_mono ?_ (qprob_tendsto_and hs (qprob_tendsto_and hi ht))
  filter_upwards [hb] with n hn
  intro w hw
  exact exists_marked hk (fun i => (w i).2) hL
    (by rw [Fintype.card_fin, mul_comm (rare k L)]; exact (div_le_iff₀ hr).mp hn)
    hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

end RandomQSAT
