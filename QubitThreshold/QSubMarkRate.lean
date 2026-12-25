/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSubMark
public import QubitThreshold.QSubHit

/-! # Closing opportunities along a single-word trajectory -/

@[expose] public section

open QubitThreshold Filter Topology Finset
namespace RandomQSAT

/-- Every rate below the limiting one is available outside an exponentially
small family of histories. The bound includes the cost of a bad root. -/
theorem Growth.eventually_subMark_rate {L : ℕ → ℝ} (hL : Growth L) {y b : ℝ}
    (hy : y ∈ Set.Ioc 0 (1 / Real.exp 1)) (hb : 0 < b) (hb' : b < entropyMu y) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L k = scale q r k →
      ∀ x : Word q (Fin n), ∀ m : ℕ, count n k (L k) y ≤ m →
      qprob (fun w : Fin m → Clause n k q r =>
        (1 - Real.exp (-(k : ℝ))) * qprob (fun B : Clause n k q r =>
          hits B x (certSites (earlyRules w x univ) (rounds k (L k))).powerset) < b / L k) ≤
        Real.exp (-(c * n / k)) := by
  have hy' := Set.Ioc_subset_Icc_self hy
  have hu : 0 < entropyU y := by
    rw [← mul_entropyMu_eq hy']
    exact mul_pos hy.1 (Real.exp_pos _)
  obtain ⟨v, hv, hvu⟩ := exists_between (max_lt hu ((Real.log_lt_iff_lt_exp hb).mpr hb'))
  obtain ⟨hv₀, hvb⟩ := max_lt_iff.mp hv
  have hv₁ := hvu.le.trans (entropyU_mem hy').2
  obtain ⟨c, hc, hs⟩ := hL.eventually_subMark_le hy ⟨hv₀, hvu⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs, hL.eventually_sq,
      eventually_qprob_hits_discount hv₀ hv₁ hb ((Real.log_lt_iff_lt_exp hb).mp hvb)]
    with k hs' hlarge hh
  filter_upwards [hs', hh] with n hm hh'
  intro q r _ hq hr he x m hcount
  refine (qprob_mono ?_).trans (hm hq hr he x m hcount)
  intro w hbad
  apply lt_of_not_ge
  intro hmany
  have hl := hh' q r hq hr (hlarge.trans_eq he) x _ hmany
  rw [← he] at hl
  exact hbad.not_ge hl

end RandomQSAT
