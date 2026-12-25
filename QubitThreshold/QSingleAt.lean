/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSingleBound
public import QubitThreshold.QSingleLimitsSubDefs

/-! # Applying the same certificate bound above and below the transition -/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Single

variable {n k : ℕ} {L a v ρ : ℝ}

/-- The logarithmic target in the transition window. -/
theorem window (U : Finset (Fin n)) (hd : 0 < width k L) (hd' : width k L ≤ 1)
    (havg : ∀ j < rounds k L,
      (waveDepth k L j ≤ 3 → (waveDepth k L j + 3 * width k L / 2) * n / k ≤
        U.card * (1 - Real.exp (-waveMean n k L j))) ∧
      (3 ≤ waveDepth k L j → 2 * waveDepth k L j * n / k ≤
        U.card * (1 - Real.exp (-waveMean n k L j)))) :
    mass (bits (maskRate k U) ((1 / Real.exp 1 + 2 * width k L) * n / (k : ℝ)^2))
      (fun S => certFail (absRules S) (rounds k L) (goalSize n k)) ≤
        rounds k L * Real.exp (-(width k L ^ 2 * n / (100 * k))) := by
  rw [← waveTarget_rounds n k hd]
  refine shortfall U (waveTarget n k L) (waveDepth k L) (by positivity)
    hd hd' le_rfl (waveTarget_zero n k L) (waveDepth_nonneg k hd)
    (waveTarget_succ_le n k hd) ?_
  intro j hj
  split
  · exact (havg j hj).1 (by assumption)
  · exact (havg j hj).2 (by linarith)

/-- The fixed target in the subcritical interval, using only the first
⌈v/ρ⌉ rounds and monotonicity of certificate height. -/
theorem subcritical (hv : 0 < v) (hv' : v ≤ 1) (ha : 0 ≤ a)
    (hd : 0 < ρ) (hd' : ρ ≤ 1) (hj : ⌈v / ρ⌉₊ ≤ rounds k L)
    (havg : ∀ j < ⌈v / ρ⌉₊, (subDepth v ρ j + 3 * ρ / 2) * n / k ≤
      n * (1 - Real.exp (-subMean n k a v ρ j))) :
    mass (bits (maskRate k (univ : Finset (Fin n))) (a * n / (k : ℝ)^2))
      (fun S => certFail (absRules S) (rounds k L) ⌊v * n / k⌋₊) ≤
        (⌈v / ρ⌉₊ : ℝ) * Real.exp (-(ρ ^ 2 * n / (100 * k))) := by
  rw [← subTarget_rounds n k v hd]
  refine shortfall univ (subTarget n k v ρ) (subDepth v ρ) (by positivity)
    hd hd' hj (subTarget_zero n k hv ρ) (subDepth_nonneg hv hd)
    (subTarget_succ_le n k hv hd) ?_
  intro j h
  have hle : subDepth v ρ j ≤ 3 := (min_le_right _ _).trans (by linarith)
  rw [ite_eq_left hle, card_univ, Fintype.card_fin]
  exact havg j h

end RandomQSAT.Single
