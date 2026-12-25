/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.EntropyAnalysis
public import QubitThreshold.ThresholdAnalysisProgress

/-!
# Finite accumulation of the local entropy rate

Take a strict lower sum for the continuous rate on the entire closed
subcritical interval, omitting a short initial segment. Each step may
require its own lower bound on the arity, since the partition is finite.
-/

@[expose] public section

open Set Filter Topology

namespace QubitThreshold

/-- Any target strictly below the integrated rate can be reached in finitely
many fixed time windows, with room to spare on every window. -/
theorem eventually_entropy_progress {X w : ℝ}
    (hX : X ∈ Ioc 0 (1 / Real.exp 1)) (hw : 0 < w) (hbudget : w < entropyPhi X)
    {P : ℕ → ℝ → ℝ → Prop}
    (hstart : ∀ᶠ k : ℕ in atTop, ∀ t ∈ Ioc 0 X, P k t 0)
    (hstep : ∀ s ∈ Ioo 0 X, ∀ q ∈ Ioo 0 (entropyMu s), ∀ y ∈ Ioc s X,
      ∀ᶠ k : ℕ in atTop, ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ w →
      v - u < (y - s) * q → P k s u → P k y v) :
    ∀ᶠ k : ℕ in atTop, P k X w := by
  have hsub : Icc (0 : ℝ) X ⊆ Icc 0 (1 / Real.exp 1) := Icc_subset_Icc le_rfl hX.2
  obtain ⟨n, t, q, h₀, hn, ht, hsum⟩ := exists_lower_partition hX.1
    (continuousOn_entropyMu.mono hsub) (strictMonoOn_entropyMu.monotoneOn.mono hsub)
    (fun _ _ => Real.exp_pos _) (w := w)
    (by rwa [integral_entropyMu (Ioc_subset_Icc_self hX)])
  have hg : StrictMonoOn t (Iic n) :=
    strictMonoOn_Iic_of_lt_succ fun i hi => (ht i hi).1
  have htime (i : ℕ) (hi : i < n) : t i ∈ Ioo 0 X := by
    rw [← hn]
    exact ⟨h₀.trans_le (hg.monotoneOn (Nat.zero_le n) hi.le (Nat.zero_le i)),
      hg hi.le self_mem_Iic hi⟩
  have hlocal : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range n, ∀ u v : ℝ,
      0 ≤ u → u < v → v ≤ w → v - u < (t (i+1) - t i) * q i →
      P k (t i) u → P k (t (i+1)) v := by
    refine (eventually_all_finset _).mpr ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact hstep _ (htime i hi') _ (ht i hi').2 _
      ⟨(ht i hi').1, hn ▸ hg.monotoneOn hi' self_mem_Iic hi'⟩
  filter_upwards [hstart, hlocal] with k hinit hmove
  rw [← hn]
  exact progress_of_rate_sum (t := t) (q := q) hw continuous_id.continuousOn
    (strictMono_id.strictMonoOn _) (fun i hi => ⟨(ht i hi).1, (ht i hi).2.1⟩)
    (by simpa only [id_eq, sub_zero] using hsum)
    (fun i hi => hmove i (Finset.mem_range.mpr hi))
    (hinit _ ⟨h₀, hn ▸ hg.monotoneOn (Nat.zero_le n) self_mem_Iic (Nat.zero_le n)⟩)

end QubitThreshold
