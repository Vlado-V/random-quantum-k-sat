/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QPathDefs
public import QubitThreshold.QRefreshRec

/-! # Uniform refresh on one block -/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset
variable {n q : ℕ}

/-- The full cube has one completion for each assignment on the block. -/
theorem wordFiber_univ_card (T : Finset (Fin n)) (x : Word q (Fin n)) :
    (wordFiber univ T x).card = q ^ T.card := by
  let e : (↥T → Fin q) ≃ ↥(wordFiber univ T x) :=
    { toFun b := ⟨fun v => if h : v ∈ T then b ⟨v,h⟩ else x v,
        mem_wordFiber.mpr ⟨mem_univ _, fun v hv => dite_eq_right (mem_compl.mp hv)⟩⟩
      invFun y := fun v => y.val v.val
      left_inv b := by
        funext v
        exact dite_eq_left v.property
      right_inv y := by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ T
        · exact dite_eq_left hv
        · exact (dite_eq_right hv).trans
            ((mem_wordFiber.mp y.property).2 v (mem_compl.mpr hv)).symm }
  simpa [Fintype.card_fun] using (Fintype.card_congr e).symm

private theorem refresh_preimage (T : Finset (Fin n)) (x y : Word q (Fin n))
    (hy : y ∈ wordFiber univ T x) :
    (univ.filter fun z => refresh T x z = y) = wordFiber univ Tᶜ y := by
  ext z
  rw [mem_filter, mem_wordFiber, compl_compl]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h => ?_⟩
  · simpa [refresh, hv] using congrFun h v
  · funext v
    by_cases hv : v ∈ T
    · simp [refresh, hv, h v hv]
    · simp [refresh, hv, (mem_wordFiber.mp hy).2 v (mem_compl.mpr hv)]

private theorem refresh_sum (T : Finset (Fin n)) (x : Word q (Fin n))
    (f : Word q (Fin n) → ℝ) :
    (∑ z, f (refresh T x z)) = (q : ℝ) ^ Tᶜ.card * ∑ y ∈ wordFiber univ T x, f y := by
  have hmem (z : Word q (Fin n)) (_ : z ∈ univ) : refresh T x z ∈ wordFiber univ T x :=
    mem_wordFiber.mpr ⟨mem_univ _, fun _ hv => ite_eq_right (mem_compl.mp hv)⟩
  rw [← sum_fiberwise_of_maps_to hmem, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  calc
    _ = ∑ _z ∈ univ.filter (fun z => refresh T x z = y), f y :=
      sum_congr rfl fun z hz => congrArg f (mem_filter.mp hz).2
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, refresh_preimage T x y hy, wordFiber_univ_card, Nat.cast_pow]

/-- Averaging over full presampled words has exactly the same effect as
averaging over fresh letters restricted to the chosen block. -/
theorem refresh_average (hq : 0 < q) (T : Finset (Fin n)) (x : Word q (Fin n))
    (f : Word q (Fin n) → ℝ) :
    (∑ z, f (refresh T x z)) / (Fintype.card (Word q (Fin n)) : ℝ) =
      (∑ y ∈ wordFiber univ T x, f y) / (q : ℝ) ^ T.card := by
  have hc : (Fintype.card (Word q (Fin n)) : ℝ) =
      (q : ℝ) ^ Tᶜ.card * (q : ℝ) ^ T.card := by
    simpa [wordFiber_univ_card] using refresh_sum T x (fun _ => 1)
  rw [refresh_sum, hc, mul_div_mul_left _ _ (by positivity)]

/-- Keep only those completions which belong to the smaller family. -/
theorem wordFiber_sum_le_refresh_average (hq : 0 < q) (F : Finset (Word q (Fin n)))
    (T : Finset (Fin n)) (x : Word q (Fin n)) (f : Word q (Fin n) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    (∑ y ∈ wordFiber F T x, f y) / (q : ℝ) ^ T.card ≤
      (∑ z, f (refresh T x z)) / (Fintype.card (Word q (Fin n)) : ℝ) := by
  rw [refresh_average hq]
  refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
  · exact fun y hy => mem_wordFiber.mpr ⟨mem_univ _, (mem_wordFiber.mp hy).2⟩
  · exact fun y _ _ => hf y

end RandomQSAT
