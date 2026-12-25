/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QInterpolateLaw
public import QubitThreshold.QBitsBasic
public import QubitThreshold.QPivotMask

/-! # A single word completed by independent masks -/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped Classical BigOperators

noncomputable section
namespace RandomQSAT

namespace Interpolation

variable {n k q r j : ℕ} [NeZero q]

/-- Square root of the probability of failure after the independent completion. -/
def factor (active : Prop) (h m : ℕ) (x : Word q (Fin n)) (U : Finset (Fin n))
    (T : ℝ) (w : Fin j → Clause n k q r) (t : ℝ) : ℝ :=
  Real.sqrt (mass (bits (maskRate k U) (T * (1 - t))) (mixedFail active h m w x U))

/-- Total abstract rate for a random family of pivotal masks. -/
def rate (k : ℕ) (U : Finset (Fin n)) (π : Masks n → ℝ) : ℝ :=
  ∑ W, maskRate k U W * mass π (fun S => W ∈ S)

theorem maskRate_nonneg (k : ℕ) (U W : Finset (Fin n)) :
    0 ≤ maskRate k U W := by
  unfold maskRate
  split <;> positivity

theorem rate_nonneg (k : ℕ) (U : Finset (Fin n)) (π : Masks n → ℝ) (hπ : IsLaw π) :
    0 ≤ rate k U π :=
  sum_nonneg fun W _ => mul_nonneg (maskRate_nonneg k U W) (mass_nonneg hπ _)

variable (active : Prop) (h m : ℕ) (x : Word q (Fin n)) (U : Finset (Fin n)) {T : ℝ}
    (w : Fin j → Clause n k q r)

theorem factor_continuous : Continuous (factor active h m x U T w) :=
  (continuous_mass_bits_completion _ _ _).sqrt

theorem factor_snoc_le (B : Clause n k q r) :
    factor active h m x U T (Fin.snoc w B) 1 ≤ factor active h m x U T w 1 := by
  unfold factor
  rw [sub_self, mul_zero]
  exact Real.sqrt_le_sqrt (mass_mono (isLaw_bits _ (maskRate_nonneg k U) le_rfl)
    fun _ h => h.snoc)

theorem factor_one :
    factor active h m x U T w 1 =
      if active → certFail (earlyRules w x U) h m then 1 else 0 := by
  unfold factor
  rw [sub_self, mul_zero, mass_bits_zero]
  by_cases hf : active → certFail (earlyRules w x U) h m
  · rw [ite_eq_left (mixedFail_empty.mpr hf), ite_eq_left hf, Real.sqrt_one]
  · rw [ite_eq_right (mt mixedFail_empty.mp hf), ite_eq_right hf, Real.sqrt_zero]

theorem factor_zero (hT : 0 ≤ T) (w₀ : Fin 0 → Clause n k q r) :
    factor active h m x U T w₀ 0 =
      if active then Real.sqrt (mass (bits (maskRate k U) T)
        (fun S => certFail (absRules S) h m)) else 1 := by
  unfold factor
  rw [sub_zero, mul_one]
  by_cases ha : active
  · rw [ite_eq_left ha]
    exact congrArg Real.sqrt (mass_congr _ (fun S => by simp [mixedFail_zero, ha]))
  · rw [ite_eq_right ha]
    have hfail : mixedFail active h m w₀ x U = fun _ => True :=
      funext fun _ => propext (iff_true_intro (.inactive ha))
    rw [hfail, mass_true (isLaw_bits _ (maskRate_nonneg k U) hT), Real.sqrt_one]

/-- Once the physical history has succeeded, all completions succeed. -/
theorem factor_vanish (hf : ¬ mixedFail active h m w x U ∅) :
    factor active h m x U T w = fun _ => 0 := by
  have hfail : mixedFail active h m w x U = fun _ => False := by
    funext S
    exact propext (iff_false_intro (fun h => hf (h.mono (empty_subset _))))
  funext t
  rw [factor, hfail, mass_false, Real.sqrt_zero]

end Interpolation

end RandomQSAT
end
