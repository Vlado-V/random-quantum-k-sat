/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberSubmodular

/-!
# Deleting one coordinate of a binary pivot family

The mean deficit on a singleton determines the size of the projection
exactly, since a nonempty fiber contains either one word or two. Summing
this identity and using submodularity gives the one-site entropy bound.
-/

@[expose] public section
open Finset
namespace RandomQSAT.BinaryProjection

variable {V : Type} [DecidableEq V]

/-- Project away the sites in `T`, recording a zero at each deleted site. -/
def blank (T : Finset V) (x : Word 2 V) : Word 2 V :=
  fun i => if i ∈ T then 0 else x i

variable [Fintype V]

/-- Keep the distinct projections of words in `F`. -/
def proj (F : Finset (Word 2 V)) (T : Finset V) : Finset (Word 2 V) :=
  F.image (blank T)

theorem proj_empty (F : Finset (Word 2 V)) : proj F ∅ = F := by
  have e : blank (∅ : Finset V) = id := by funext x i; simp [blank]
  rw [proj, e, image_id]

theorem proj_union (F : Finset (Word 2 V)) (S T : Finset V) :
    proj (proj F S) T = proj F (S ∪ T) := by
  have e : blank T ∘ blank S = blank (S ∪ T) := by
    funext x i
    by_cases h : i ∈ T <;> simp [blank, h]
  rw [proj, proj, proj, image_image, e]

variable {F : Finset (Word 2 V)} {x : Word 2 V}

private theorem blank_eq_iff (T : Finset V) (x y : Word 2 V) :
    blank T x = blank T y ↔ Agrees Tᶜ x y := by
  constructor
  · intro h i hi
    simpa [blank, mem_compl.mp hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ T
    · simp [blank, hi]
    · simpa [blank, hi] using h i (mem_compl.mpr hi)

/-- Each nonempty fiber contributes one to the size of the projection. -/
theorem proj_card (F : Finset (Word 2 V)) (T : Finset V) :
    (proj F T).card = ∑ x ∈ F, (1 : ℝ) / (wordFiber F T x).card := by
  have hm : ∀ x ∈ F, blank T x ∈ proj F T := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  symm
  calc
    _ = ∑ _ ∈ proj F T, (1 : ℝ) := by
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hf : F.filter (fun z => blank T z = blank T x) = wordFiber F T x := by
        ext z
        rw [mem_filter, mem_wordFiber, blank_eq_iff]
      have hp : (0 : ℝ) < (wordFiber F T x).card := Nat.cast_pos.mpr (wordFiber_pos T hx)
      rw [hf, sum_congr rfl (g := fun _ => (1 : ℝ) / (wordFiber F T x).card)
        (fun _ hz => by rw [wordFiber_eq hz]), sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hp.ne']
    _ = _ := by simp

private theorem fiber_card_le_two (F : Finset (Word 2 V)) (i : V) (x : Word 2 V) :
    (wordFiber F {i} x).card ≤ 2 := by
  suffices (wordFiber F {i} x).card ≤ (univ : Finset (Fin 2)).card by simpa using this
  refine card_le_card_of_injOn (fun y => y i) (fun _ _ => mem_univ _) ?_
  intro y hy z hz e
  funext j
  by_cases hij : j = i
  · subst j
    exact e
  · have hj : j ∈ ({i} : Finset V)ᶜ := by simp [hij]
    exact ((mem_wordFiber.mp hy).2 j hj).trans ((mem_wordFiber.mp hz).2 j hj).symm

private theorem binary_identity (i : V) (hx : x ∈ F) :
    2 * Real.log 2 * (1 / (wordFiber F {i} x).card) =
      Real.log 2 + fiberV F {i} x := by
  have hlo := wordFiber_pos {i} hx
  have hup := fiber_card_le_two F i x
  have h : (wordFiber F {i} x).card = 1 ∨ (wordFiber F {i} x).card = 2 := by omega
  rcases h with h | h <;> norm_num [fiberV, h] <;> ring

private theorem singleton_identity (hF : F.Nonempty) (i : V) :
    2 * Real.log 2 * (proj F {i}).card =
      F.card * (Real.log 2 + blockDeficit F {i}) := by
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hF)
  rw [proj_card, mul_sum, sum_congr rfl (fun x hx => binary_identity i hx),
    sum_add_distrib, sum_const, nsmul_eq_mul, blockDeficit, mul_add, mul_div_cancel₀ _ hp.ne']

private theorem deficit_le_singletons (F : Finset (Word 2 V)) (U : Finset V) :
    blockDeficit F U ≤ ∑ i ∈ U, blockDeficit F {i} := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    have h := blockDeficit_submodular F {i} U
    have e : {i} ∩ U = (∅ : Finset V) := by
      ext j
      simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, hj⟩
      exact hi hj
    rw [e, blockDeficit_empty, add_zero, singleton_union] at h
    rw [sum_insert hi]
    exact h.trans (add_le_add le_rfl ih)

private theorem deficit_lower (hF : F.Nonempty) (U : Finset V) :
    U.card * Real.log 2 - Real.log F.card ≤ blockDeficit F U := by
  have hp : (0 : ℝ) < F.card := Nat.cast_pos.mpr (card_pos.mpr hF)
  rw [blockDeficit, le_div_iff₀ hp, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  simp only [fiberV, Nat.cast_ofNat]
  exact sub_le_sub_left (Real.log_le_log (Nat.cast_pos.mpr (wordFiber_pos U hx))
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))) _

/-- A bound on the log size per available site controls the total rank
retained by the one-site projections. -/
theorem sum_proj_ge (U : Finset V) (hF : F.Nonempty) {t : ℝ}
    (hd : Real.log F.card ≤ 2 * Real.log 2 * U.card * t) :
    U.card * (1 - t) * (F.card : ℝ) ≤ ∑ i ∈ U, ((proj F {i}).card : ℝ) := by
  have hsum := (deficit_lower hF U).trans (deficit_le_singletons F U)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.log 2 from
    mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  rw [mul_sum, sum_congr rfl (fun i _ => singleton_identity hF i), ← mul_sum,
    sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [mul_comm _ (F.card : ℝ), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end RandomQSAT.BinaryProjection
