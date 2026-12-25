/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QDriftProgress
public import QubitThreshold.QDriftRank
public import QubitThreshold.QFiber
public import QubitThreshold.QFinal
public import QubitThreshold.QVariance

/-!
# Extinction of the residual coordinate plane

Uniformly over all residual families obeying the entropy estimate, the
fresh supports reduce the minimum dimension to zero with probability
tending to one. The early estimate uses the entropy of large subfamilies.
At later times use the deficit bound for arbitrary subfamilies or the
truncated exponential estimate for large ranks.
-/

@[expose] public section
open QubitThreshold Finset Filter Topology Module
namespace RandomQSAT
open FinalDrift

variable {q n k : ℕ} {L R u v : ℝ} {A F : Finset (Word q (Fin n))}

theorem FinalRate.le_avgMin (h : FinalRate k q L (1 / 100000) u v R)
    (hq : 2 ≤ q) (hk : 100000 ≤ k) (hkn : k ≤ n) (hqL : (q : ℝ) < L)
    (hR : 0 < R) (hA : WindowEntropy A k L) (hFA : F ⊆ A)
    (hu : (F.card : ℝ) ≤ cut q n k u) (hv : cut q n k v ≤ (F.card : ℝ)) :
    R ≤ avgMin F k L := by
  have hq' : 0 < q := by omega
  have hD : 0 < F.card := by exact_mod_cast (cut_pos hq' n k v).trans_le hv
  have hF := card_pos.mp hD
  have hz := le_deficitZ hq' (by omega) (by omega) hD hu
  have half : ∀ {a : ℝ}, R ≤ a / 2 → R ≤ a := by intro a ha; linarith
  rcases h with ⟨t, ht, hcap, ⟨htu, hb⟩ | ⟨hv', hb⟩⟩ | ⟨hsmall, hzu, hb⟩
  · exact (half hb).trans (fiberMean_exp_le hF hkn ht hcap
      (htu.trans (hz.trans (fiberMean_whole hq' hF hkn))))
  · have hlarge := hA F hFA ((cut_anti q n k hv').trans hv)
    exact (half hb).trans (fiberMean_tangent hF hkn ht hcap hlarge)
  · exact (half hb).trans (avgMin_large_rank hq hk hkn hF hqL hsmall (hzu.trans hz))

/-- After the initial exposure the error in the zero dimension bound depends
on the numerical parameters only, uniformly over the residual family. -/
theorem Growth.window_drift {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 0 < r → L k = scale q r k →
      (q : ℝ) < L k →
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Word q (Fin n)), WindowEntropy A k (L k) →
          1 - δ n ≤ qprob (fun w :
            Fin (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k)) -
                 count n k (L k) (1 / Real.exp 1 + 6 * width k (L k))) → Edge n k =>
            ∃ f : Fin _ → Fin r → Fin n → Fin q → ℂ,
              finrank ℂ ↥(coordPlane A ⊓ solution (supports w) (prodRows (supports w) f)) = 0) := by
  filter_upwards [h.final_progress (c := 1 / 100000) (by norm_num),
    eventually_ge_atTop 100000] with k hprog hk q r hq hr hL hqL
  have hq' : 0 < q := by omega
  have hk' : 0 < k := by omega
  have hpos : 0 < L k := (Nat.cast_pos.mpr hq').trans hqL
  have hx₀ : 0 ≤ 1 / Real.exp 1 + 6 * width k (L k) := by
    unfold width
    positivity
  apply Progress.finish hq hk'
  refine hprog q hq hqL (Progress q r k (L k) (1 / Real.exp 1 + 6 * width k (L k)))
    (progress_zero ..) (fun _ _ _ _ _ hxy hvu h => h.mono hpos.le hxy hvu) ?_
  intro x y u v R _ _ hx hxy hR hcost hrate hp
  refine hp.step hq' hk' hpos hx₀ hx hxy.le hR hcost ?_
  filter_upwards [eventually_ge_atTop k] with n hkn A hA
  exact oneStep_of_avgMin hq hr hkn hL fun _ hFA hu hv =>
    hrate.le_avgMin hq hk hkn hqL hR hA hFA hu hv

end RandomQSAT
