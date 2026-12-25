/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QFiberLog

/-! # Submodularity of the mean fiber deficit

Conditioning on the exterior of a set partitions the family into fibers.
Two partitions have a common refinement given by the intersection of
their free sets. A counting inequality for this refinement, followed by
`log t ≤ t - 1`, gives the entropy inequality.
-/

@[expose] public section
namespace RandomQSAT
open QubitThreshold Finset

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {F : Finset (Word q V)} {A B : Finset V} {x y : Word q V}

private theorem wordFiber_subset_union (hy : y ∈ wordFiber F A x) :
    wordFiber F B y ⊆ wordFiber F (A ∪ B) x := by
  intro z hz
  refine mem_wordFiber.mpr ⟨(mem_wordFiber.mp hz).1, fun v hv => ?_⟩
  have h := not_or.mp (show ¬ (v ∈ A ∨ v ∈ B) from
    fun ha => mem_compl.mp hv (mem_union.mpr ha))
  exact ((mem_wordFiber.mp hz).2 v (mem_compl.mpr h.2)).trans
    ((mem_wordFiber.mp hy).2 v (mem_compl.mpr h.1))

private theorem fiber_inter_weight_le (F : Finset (Word q V)) (A B : Finset V)
    (x z : Word q V) :
    (∑ y ∈ (wordFiber F A x).filter (fun y => z ∈ wordFiber F B y),
      (1 : ℝ) / (wordFiber F (A ∩ B) y).card) ≤ 1 := by
  let U := (wordFiber F A x).filter (fun y => z ∈ wordFiber F B y)
  by_cases hU : U.Nonempty
  · obtain ⟨y, hy⟩ := hU
    have hsub : U ⊆ wordFiber F (A ∩ B) y := by
      intro w hw
      obtain ⟨hwx, hzw⟩ := mem_filter.mp hw
      obtain ⟨hyx, hzy⟩ := mem_filter.mp hy
      refine mem_wordFiber.mpr ⟨(mem_wordFiber.mp hwx).1, fun v hv => ?_⟩
      by_cases hva : v ∈ A
      · have hvb : v ∈ Bᶜ := mem_compl.mpr fun hb => mem_compl.mp hv (mem_inter.mpr ⟨hva, hb⟩)
        exact ((mem_wordFiber.mp hzw).2 v hvb).symm.trans ((mem_wordFiber.mp hzy).2 v hvb)
      · exact ((mem_wordFiber.mp hwx).2 v (mem_compl.mpr hva)).trans
          ((mem_wordFiber.mp hyx).2 v (mem_compl.mpr hva)).symm
    have hpos : (0 : ℝ) < (wordFiber F (A ∩ B) y).card :=
      Nat.cast_pos.mpr (wordFiber_pos (A ∩ B) (mem_wordFiber.mp (mem_filter.mp hy).1).1)
    calc
      _ = ∑ _w ∈ U, (1 : ℝ) / (wordFiber F (A ∩ B) y).card :=
        sum_congr rfl fun w hw => by rw [wordFiber_eq (hsub hw)]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_one hpos]
        exact Nat.cast_le.mpr (card_le_card hsub)
  · change (∑ y ∈ U, _) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hU, sum_empty]
    norm_num

/-- Within one A-fiber, each B-fiber that meets it contributes weight
one to the sum after division by its intersection size. -/
private theorem fiber_weight_le (F : Finset (Word q V)) (A B : Finset V) (x : Word q V) :
    (∑ y ∈ wordFiber F A x, (wordFiber F B y).card / ((wordFiber F (A ∩ B) y).card : ℝ)) ≤
      (wordFiber F (A ∪ B) x).card := by
  calc
    _ = ∑ y ∈ wordFiber F A x, ∑ z ∈ wordFiber F (A ∪ B) x,
        if z ∈ wordFiber F B y then (1 : ℝ) / (wordFiber F (A ∩ B) y).card else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (wordFiber_subset_union hy),
        sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ ∑ _z ∈ wordFiber F (A ∪ B) x, (1 : ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter]
      exact fiber_inter_weight_le F A B x z
    _ = _ := by simp

private noncomputable def fiberRatio (F : Finset (Word q V)) (A B : Finset V) (x : Word q V) : ℝ :=
  ((wordFiber F A x).card : ℝ) / (wordFiber F (A ∪ B) x).card *
  ((wordFiber F B x).card / ((wordFiber F (A ∩ B) x).card : ℝ))

private theorem sum_fiberRatio_le (F : Finset (Word q V)) (A B : Finset V) :
    (∑ x ∈ F, fiberRatio F A B x) ≤ F.card := by
  rw [← sum_wordFiber_average F A (fiberRatio F A B)]
  refine le_trans (b := ∑ _x ∈ F, (1 : ℝ)) (sum_le_sum ?_) (by simp)
  intro x hx
  have ha : (0 : ℝ) < (wordFiber F A x).card := Nat.cast_pos.mpr (wordFiber_pos A hx)
  have hu : (0 : ℝ) < (wordFiber F (A ∪ B) x).card :=
    Nat.cast_pos.mpr (wordFiber_pos _ hx)
  apply (div_le_one ha).mpr
  calc
    _ = ((wordFiber F A x).card : ℝ) / (wordFiber F (A ∪ B) x).card *
        ∑ y ∈ wordFiber F A x, (wordFiber F B y).card / ((wordFiber F (A ∩ B) y).card : ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hy' : y ∈ wordFiber F (A ∪ B) x :=
        wordFiber_subset_union hy (self_mem_wordFiber B (mem_wordFiber.mp hy).1)
      rw [fiberRatio, wordFiber_eq hy, wordFiber_eq hy']
    _ ≤ _ := (mul_le_mul_of_nonneg_left (fiber_weight_le F A B x)
      (div_nonneg ha.le hu.le)).trans_eq (div_mul_cancel₀ _ hu.ne')

private theorem fiberV_submodular_point (A B : Finset V) (hx : x ∈ F) :
    fiberV F (A ∪ B) x + fiberV F (A ∩ B) x - (fiberV F A x + fiberV F B x) ≤
      fiberRatio F A B x - 1 := by
  have h (T : Finset V) : (0 : ℝ) < (wordFiber F T x).card :=
    Nat.cast_pos.mpr (wordFiber_pos _ hx)
  have hr : 0 < fiberRatio F A B x :=
    mul_pos (div_pos (h _) (h _)) (div_pos (h _) (h _))
  refine le_trans (le_of_eq ?_) (Real.log_le_sub_one_of_pos hr)
  rw [fiberRatio, Real.log_mul (div_pos (h _) (h _)).ne' (div_pos (h _) (h _)).ne',
    Real.log_div (h _).ne' (h _).ne', Real.log_div (h _).ne' (h _).ne']
  unfold fiberV
  have hc : ((A ∪ B).card : ℝ) + (A ∩ B).card = (A.card : ℝ) + B.card := by
    exact_mod_cast card_union_add_card_inter A B
  linear_combination (Real.log q) * hc

/-- Mean fiber deficit as a function of the freely resampled sites. -/
noncomputable def blockDeficit (F : Finset (Word q V)) (T : Finset V) : ℝ :=
  (∑ x ∈ F, fiberV F T x) / F.card

@[simp] theorem blockDeficit_empty (F : Finset (Word q V)) : blockDeficit F ∅ = 0 := by
  unfold blockDeficit
  rw [sum_eq_zero fun x hx => by simp [fiberV, wordFiber_empty hx], zero_div]

theorem blockDeficit_submodular (F : Finset (Word q V)) (A B : Finset V) :
    blockDeficit F (A ∪ B) + blockDeficit F (A ∩ B) ≤
      blockDeficit F A + blockDeficit F B := by
  have h := sum_le_sum (s := F) fun _ hx => fiberV_submodular_point A B hx
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one] at h
  unfold blockDeficit
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right
    (sub_nonpos.mp (h.trans (sub_nonpos.mpr (sum_fiberRatio_le F A B)))) (Nat.cast_nonneg _)

end RandomQSAT
