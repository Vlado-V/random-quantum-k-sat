/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberDefs

/-! # Uniform resampling inside a fiber -/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {F : Finset (Word q V)} {A B : Finset V} {x y z : Word q V}

theorem wordFiber_symm (hx : x ∈ F) (hy : y ∈ wordFiber F A x) : x ∈ wordFiber F A y :=
  mem_wordFiber.mpr ⟨hx, fun v hv => ((mem_wordFiber.mp hy).2 v hv).symm⟩

/-- Uniform resampling inside a fiber preserves the uniform measure on the family. -/
theorem sum_wordFiber_average (F : Finset (Word q V)) (T : Finset V) (f : Word q V → ℝ) :
    (∑ x ∈ F, (∑ y ∈ wordFiber F T x, f y) / (wordFiber F T x).card) = ∑ x ∈ F, f x := by
  calc
    _ = ∑ x ∈ F, ∑ y ∈ F,
        if x ∈ wordFiber F T y then f y / (wordFiber F T y).card else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [Finset.sum_div, ← sum_filter]
      have h : (F.filter fun y => x ∈ wordFiber F T y) = wordFiber F T x := by
        ext y
        rw [mem_filter]
        exact ⟨fun h => wordFiber_symm h.1 h.2,
          fun hy => ⟨(mem_wordFiber.mp hy).1, wordFiber_symm hx hy⟩⟩
      rw [h]
      exact sum_congr rfl fun y hy => by rw [wordFiber_eq hy]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr
        (show wordFiber F T y ⊆ F from filter_subset _ _),
        sum_const, nsmul_eq_mul]
      rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (wordFiber_pos T hy)).ne']

end RandomQSAT
