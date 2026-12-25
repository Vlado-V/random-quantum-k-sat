/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDriftFinite
public import QubitThreshold.QPathDefs

/-!
# Uniform progress from a fixed initial exposure

The error bound is independent of the residual family, so the family may
be chosen after the initial batch is revealed. The counts of fresh clauses
are differences of rounded total counts.
-/

@[expose] public section
noncomputable section
open QubitThreshold Finset Filter Topology Module
namespace RandomQSAT.FinalDrift

variable {q r k n : ℕ} {L x₀ x y u v R : ℝ}

def length (n k : ℕ) (L x₀ x : ℝ) : ℕ := count n k L x - count n k L x₀

theorem count_mono (n k : ℕ) (hL : 0 ≤ L) (h : x ≤ y) :
    count n k L x ≤ count n k L y := by
  apply Nat.ceil_mono
  gcongr

theorem length_mono (n k : ℕ) (x₀ : ℝ) (hL : 0 ≤ L) (h : x ≤ y) :
    length n k L x₀ x ≤ length n k L x₀ y :=
  Nat.sub_le_sub_right (count_mono n k hL h) _

theorem length_sub (n k : ℕ) (hL : 0 ≤ L) (hx : x₀ ≤ x) (hxy : x ≤ y) :
    length n k L x₀ y - length n k L x₀ x = count n k L y - count n k L x := by
  unfold length
  have := count_mono n k hL hx
  have := count_mono n k hL hxy
  omega

theorem count_sub_lower (n k : ℕ) (hL : 0 ≤ L) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x) * L * n / (k : ℝ)^2 - 1 ≤ ((count n k L y - count n k L x : ℕ) : ℝ) := by
  rw [Nat.cast_sub (count_mono n k hL hxy)]
  have hx' : (count n k L x : ℝ) < x * L * n / (k : ℝ)^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hy' : y * L * n / (k : ℝ)^2 ≤ (count n k L y : ℝ) := Nat.le_ceil _
  rw [sub_mul, sub_mul, sub_div]
  linarith only [hx', hy']

def error (q k : ℕ) (L x y u v R : ℝ) (n : ℕ) : ℝ :=
  cut q n k u * Real.exp (-(R / L)) ^ (count n k L y - count n k L x) / cut q n k v

/-- A strict time inequality absorbs rounding the starting count up. -/
theorem tendsto_error (hq : 0 < q) (hk : 0 < k) (hL : 0 < L)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hR : 0 < R) (hcost : (v-u)*k < R*(y-x)) :
    Tendsto (error q k L x y u v R) atTop (𝓝 0) := by
  let d := (R*(y-x) - (v-u)*k) / (k : ℝ)^2
  have hd : 0 < d := div_pos (sub_pos.mpr hcost) (by positivity)
  have ht : Tendsto (fun n : ℕ => Real.exp (R / L) * Real.exp (-(d * n))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ => d * n) atTop atTop :=
      Tendsto.const_mul_atTop hd tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).const_mul
        (Real.exp (R / L))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => by unfold error cut; positivity) ?_
  filter_upwards with n
  have hpow : (q : ℝ)^n ≠ 0 := by positivity
  rw [error, cut, cut, mul_assoc, mul_div_mul_left _ _ hpow, ← Real.exp_nat_mul,
    ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ -u*n/k + ((y-x)*L*n/(k:ℝ)^2-1)*(-(R/L)) - -v*n/k := by
      exact sub_le_sub (add_le_add le_rfl
        (mul_le_mul_of_nonpos_right (count_sub_lower n k hL.le hx hxy)
          (neg_nonpos.mpr (div_pos hR hL).le))) le_rfl
    _ = _ := by
      dsimp [d]
      have hk' : (k : ℝ) ≠ 0 := by positivity
      field_simp
      ring

/-- An error tending to zero works simultaneously for each choice of
the residual family satisfying the entropy hypothesis. -/
def Progress (q r k : ℕ) (L x₀ x u : ℝ) : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word q (Fin n)), WindowEntropy A k L →
      1 - δ n ≤ qprob (event (m := length n k L x₀ x) (k := k) r A u)

theorem progress_zero (q r k : ℕ) (L x₀ : ℝ) : Progress q r k L x₀ x₀ 0 := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hnk A _
  have := edge_nonempty hnk
  rw [sub_zero, ← qprob_true (Ω := Fin (length n k L x₀ x₀) → Edge n k)]
  exact qprob_mono fun w _ => past_zero r A w

theorem Progress.mono (h : Progress q r k L x₀ x u)
    (hL : 0 ≤ L) (hxy : x ≤ y) (hvu : v ≤ u) : Progress q r k L x₀ y v := by
  obtain ⟨δ, hδ, hp⟩ := h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp, eventually_ge_atTop k] with n hn hnk A hA
  have := edge_nonempty hnk
  exact (hn A hA).trans (event_mono r A (length_mono n k x₀ hL hxy) hvu)

theorem Progress.step (h : Progress q r k L x₀ x u) (hq : 0 < q) (hk : 0 < k)
    (hL : 0 < L) (h₀ : 0 ≤ x₀) (hx : x₀ ≤ x) (hxy : x ≤ y) (hR : 0 < R)
    (hcost : (v-u)*k < R*(y-x))
    (hd : ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word q (Fin n)), WindowEntropy A k L →
      OneStep r k A u v (R / L)) :
    Progress q r k L x₀ y v := by
  obtain ⟨δ, hδ, hp⟩ := h
  have he := tendsto_error hq hk hL (h₀.trans hx) hxy hR hcost
  refine ⟨fun n => δ n + error q k L x y u v R n, by simpa using hδ.add he, ?_⟩
  filter_upwards [hp, hd, eventually_ge_atTop k] with n hn hdn hnk A hA
  have := edge_nonempty hnk
  have hfin := finite_progress hq (length_mono n k x₀ hL.le hxy) (hdn A hA)
  rw [length_sub n k hL.le hx hxy] at hfin
  rw [← sub_sub]
  exact (sub_le_sub (hn A hA) le_rfl).trans hfin

theorem Progress.finish (hq : 2 ≤ q) (hk : 0 < k)
    (h : Progress q r k L x₀ x (k * Real.log q)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word q (Fin n)), WindowEntropy A k L →
        1 - δ n ≤ qprob (fun w : Fin (count n k L x - count n k L x₀) → Edge n k =>
          ∃ f : Fin _ → Fin r → Fin n → Fin q → ℂ,
            finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) = 0) := by
  obtain ⟨δ, hδ, hp⟩ := h
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp] with n hn A hA
  refine (hn A hA).trans (qprob_mono fun w hw => ?_)
  obtain ⟨f, hf⟩ := attained r A w
  exact ⟨f, hf.trans (Past.eq_zero hq hk hw)⟩

end RandomQSAT.FinalDrift
end
