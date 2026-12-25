/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWordStep
public import QubitThreshold.QWordRecursion
public import QubitThreshold.QSubMarkRate
public import QubitThreshold.QWordProject
public import QubitThreshold.EntropyAnalysisProgress

/-! # Integration of the one-word killing rate -/

@[expose] public section
open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators
noncomputable section
namespace RandomQSAT
variable {n k q r m : ℕ} [NeZero q]

variable {L : ℕ → ℝ}

/-- An exponential upper bound, uniform in the test word and alphabet. -/
def WordProgress (k : ℕ) (L x u : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ {q r : ℕ} [NeZero q], 2 ≤ q → 1 ≤ r → L = scale q r k →
    ∀ σ : Word q (Fin n), wordMean k r L σ (count n k L x) ≤ Real.exp (-(u*n/(k:ℝ)^2))

theorem wordProgress_zero (k : ℕ) (L x : ℝ) : WordProgress k L x 0 := by
  filter_upwards [eventually_ge_atTop k] with n hn
  intro q r _ _ _ _ σ
  have := edge_nonempty hn
  simp only [zero_mul, zero_div, neg_zero, Real.exp_zero]
  unfold wordMean
  exact (expect_le_expect fun w _ => (wordWeight_mem L σ w).2).trans_eq
    (Fintype.expect_const _)

theorem Growth.wordProgress (h : Growth L) {x w : ℝ}
    (hx : x ∈ Set.Ioc 0 (1 / Real.exp 1)) (hw : 0 < w) (hwx : w < entropyPhi x) :
    ∀ᶠ k : ℕ in atTop, WordProgress k (L k) x w := by
  refine eventually_entropy_progress (P := fun k => WordProgress k (L k)) hx hw hwx
    (Eventually.of_forall fun k t _ => wordProgress_zero k (L k) t) ?_
  intro s hs b hb y hy
  obtain ⟨c, hc, he⟩ := h.eventually_subMark_rate
    ⟨hs.1, hs.2.le.trans hx.2⟩ hb.1 hb.2
  have hlarge : ∀ᶠ k : ℕ in atTop, w < c*k := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (w/c))] with k hk
    rwa [mul_comm, ← div_lt_iff₀ hc]
  filter_upwards [eventually_gt_atTop 0, h.tendsto.eventually (eventually_gt_atTop 0),
    he, hlarge] with k hk hL he hlarge
  intro u v _ _ hv hcost hu
  filter_upwards [he, eventually_word_recursion hk hL hb.1 hs.1.le hy.1
    (hv.trans_lt hlarge) hcost, hu, eventually_ge_atTop k] with n he hr hu hn
  intro q r _ hq hrr hscale σ
  exact hr (wordMean k r (L k) σ)
    (fun m hm => wordMean_step hn (L k) σ (he hq hrr hscale σ m hm))
    (hu hq hrr hscale σ)

theorem WordProgress.mono {L s x u : ℝ} (h : WordProgress k L s u)
    (hL : 0 ≤ L) (hsx : s ≤ x) : WordProgress k L x u := by
  filter_upwards [h, eventually_ge_atTop k] with n hp hn
  intro q r _ hq hr he σ
  have hm : count n k L s ≤ count n k L x := by
    apply Nat.ceil_mono
    gcongr
  exact (wordMean_antitone hn r L σ hm).trans (hp hq hr he σ)

private theorem exists_lt_entropyPhi {x u : ℝ} (hx : x ∈ Set.Icc 0 (1 / Real.exp 1))
    (hu : 0 < u) (hu' : u < entropyPhi x) :
    ∃ s ∈ Set.Ioo 0 x, u < entropyPhi s := by
  have hx0 : 0 < x := hx.1.lt_of_ne (fun h => by rw [← h, entropyPhi_zero] at hu'; linarith)
  have hne : Set.Icc 0 (1 / Real.exp 1) ∈ 𝓝[<] x :=
    mem_of_superset (Icc_mem_nhdsLT hx0) (Set.Icc_subset_Icc le_rfl hx.2)
  have hc : ContinuousOn entropyPhi (Set.Icc 0 (1 / Real.exp 1)) :=
    continuousOn_entropyU.sub ((continuousOn_entropyU.pow 2).div_const 2)
  have ht := (hc x hx).mono_left (nhdsWithin_le_of_mem hne)
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx0)).and
    (ht.eventually (lt_mem_nhds hu'))).exists

/-- The lower bound on the deficit holds for product clauses already.
No restriction on the rate of approach of the densities to the endpoint is needed. -/
theorem Growth.eventually_entropy_ge (h : Growth L) {X : ℕ → ℝ} {x v : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hv : v < entropyPhi x) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => qprob (fun w : Fin (count n k (L k) (X k)) → Edge n k =>
        pDim q r (supports w) = 0 ∨
          v ≤ (k : ℝ)^2 * Real.log ((q : ℝ)^n / pDim q r (supports w)) / n)) atTop (𝓝 1) := by
  have hp : ∃ u : ℝ, v < u ∧ ∀ᶠ k : ℕ in atTop, WordProgress k (L k) (X k) u := by
    rcases lt_or_ge v 0 with hneg | hpos
    · exact ⟨0, hneg, Eventually.of_forall fun k => wordProgress_zero k _ _⟩
    obtain ⟨u, hvu, hu⟩ := exists_between hv
    obtain ⟨s, hs, hsu⟩ := exists_lt_entropyPhi hx (hpos.trans_lt hvu) hu
    refine ⟨u, hvu, ?_⟩
    filter_upwards [h.wordProgress ⟨hs.1, hs.2.le.trans hx.2⟩ (hpos.trans_lt hvu) hsu,
      hX.eventually (lt_mem_nhds hs.2), h.tendsto.eventually (eventually_ge_atTop 0)]
      with k hP hxs hL
    exact hP.mono hL hxs.le
  obtain ⟨u, hu, hP⟩ := hp
  filter_upwards [hP, eventually_ge_atTop 1] with k hk hk1 q r hq hr he
  have : NeZero q := ⟨by omega⟩
  apply qprob_word_project hk1 hu
  filter_upwards [hk] with n h'
  exact h' hq hr he

end RandomQSAT
end
