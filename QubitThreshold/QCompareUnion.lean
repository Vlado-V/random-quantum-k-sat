/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCompareDefs
public import QubitThreshold.QMass
public import Mathlib.Algebra.Order.BigOperators.Expect

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-word estimates for one physical clause

Several rows can hit the same family. We charge such coincidences to
ordered pairs of different rows. The quadratic term in the square-root
estimate will control overlap between different words in the same row.
-/

@[expose] public section

open QubitThreshold Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace RandomQSAT

namespace Compare

variable {R : Type} [Fintype R] [DecidableEq R]

private theorem union_bounds (P : R → Prop) (w : ℝ) (hw : 0 ≤ w) :
    (if ∃ i, P i then w else 0) ≤ (∑ i, if P i then w else 0) ∧
    (∑ i, if P i then w else 0) ≤
      (if ∃ i, P i then w else 0) + ∑ i, ∑ j ∈ univ.erase i, if P i ∧ P j then w else 0 := by
  by_cases hp : ∃ i, P i
  · rw [ite_eq_left hp]
    obtain ⟨l, hl⟩ := hp
    constructor
    · simpa only [ite_eq_left hl] using
        (single_le_sum (f := fun i => if P i then w else 0)
          (fun _ _ => ite_nonneg hw le_rfl) (mem_univ l))
    · rw [← add_sum_erase _ _ (mem_univ l), ite_eq_left hl]
      apply add_le_add le_rfl
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
        (erase_subset _ _) (fun _ _ _ => sum_nonneg fun _ _ => ite_nonneg hw le_rfl))
      intro i hi
      have hli := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm, mem_univ l⟩
      apply le_trans _ (single_le_sum (f := fun j => if P i ∧ P j then w else 0)
        (fun _ _ => ite_nonneg hw le_rfl) hli)
      simp [hl]
  · simp [not_exists.mp hp]

theorem row_union {Ω : Type} [Fintype Ω] {π : Ω → ℝ} (hπ : IsLaw π)
    (P : R → Ω → Prop) :
    mass π (fun S => ∃ l, P l S) ≤ (∑ l, mass π (P l)) ∧
    (∑ l, mass π (P l)) ≤ mass π (fun S => ∃ l, P l S) +
      ∑ l, ∑ j ∈ univ.erase l, mass π (fun S => P l S ∧ P j S) := by
  have h (S : Ω) := union_bounds (fun l => P l S) (π S) (hπ.1 S)
  simp only [mass_eq_sum]
  have he :
      (∑ l, ∑ j ∈ univ.erase l, ∑ S, if P l S ∧ P j S then π S else 0) =
      (∑ S, ∑ l, ∑ j ∈ univ.erase l, if P l S ∧ P j S then π S else 0) := by
    rw [sum_comm (s := univ) (t := univ) (f := fun S l =>
      ∑ j ∈ univ.erase l, if P l S ∧ P j S then π S else 0)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, sum_comm (f := fun l S => if P l S then π S else 0), ← sum_add_distrib]
  exact ⟨sum_le_sum fun S _ => (h S).1, sum_le_sum fun S _ => (h S).2⟩

private theorem sqrt_bounds {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    Real.sqrt (1 - u) ≤ 1 ∧ 1 - Real.sqrt (1 - u) ≤ u ∧
    u / 2 + u^2 / 8 ≤ 1 - Real.sqrt (1 - u) := by
  let d := 1 - Real.sqrt (1 - u)
  have he : u = 2*d - d^2 := by
    unfold d
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr h₁)]
  have hd : u / 2 ≤ d := by nlinarith [sq_nonneg d]
  have hu : d ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have h₂ : (u / 2)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) hd _
  refine ⟨?_, ?_, ?_⟩
  · unfold d at hd
    linarith
  · change d ≤ u
    nlinarith
  · change _ ≤ d
    linarith

variable {n k q r : ℕ} [NeZero q]
    {B : Clause n k q r} {x : Word q (Fin n)} {π : Masks n → ℝ}

theorem lin_nonneg (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    0 ≤ linB B x π := sum_nonneg fun _ _ => mass_nonneg hπ _

theorem dup_nonneg (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    0 ≤ dupB B x π := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nonneg hπ _

theorem sq_le (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    sqB B x π ≤ mass π (hits B x) * linB B x π := by
  rw [linB, mul_sum]
  refine sum_le_sum ?_
  intro l _
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mass_mono hπ (fun _ hl => ⟨l, hl⟩))
    (mass_nonneg hπ _)

theorem hits_bounds (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    mass π (hits B x) ≤ linB B x π ∧
    linB B x π ≤ mass π (hits B x) + dupB B x π :=
  row_union hπ (HitRow B x)

/-- A uniform quadratic gain in terms of the single-row second moment.
The two applications use different coefficients for the linear gain. -/
structure Factor (B : Clause n k q r) (x : Word q (Fin n)) (π : Masks n → ℝ)
    (a g : ℝ) : Prop where
  nonneg : 0 ≤ g
  le_one : g ≤ 1
  lin : 1 - g ≤ linB B x π
  gain : a * linB B x π + (1/8) * sqB B x π ≤ 1 - g + dupB B x π

theorem sqrt_factor (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    Factor B x π (1/2) (Real.sqrt (1 - mass π (hits B x))) := by
  have h₀ := mass_nonneg hπ (hits B x)
  have h₁ := mass_le_one hπ (hits B x)
  have hD := dup_nonneg hπ B x
  have ⟨hul, hlu⟩ := hits_bounds hπ B x
  obtain ⟨hs, hlo, hhi⟩ := sqrt_bounds h₀ h₁
  refine ⟨Real.sqrt_nonneg _, hs, hlo.trans hul, ?_⟩
  have hm := (sq_le hπ B x).trans (mul_le_mul_of_nonneg_left hlu h₀)
  rw [mul_add, ← sq] at hm
  linarith only [hhi, hlu, hD, hm, mul_le_of_le_one_left hD h₁]

theorem linear_factor (hπ : IsLaw π) (B : Clause n k q r) (x : Word q (Fin n)) :
    Factor B x π (7/8) (1 - mass π (hits B x)) := by
  have h₀ := mass_nonneg hπ (hits B x)
  have h₁ := mass_le_one hπ (hits B x)
  obtain ⟨hul, hlu⟩ := hits_bounds hπ B x
  refine ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀, by simpa using hul, ?_⟩
  have hm := (sq_le hπ B x).trans (mul_le_of_le_one_left (lin_nonneg hπ B x) h₁)
  linarith only [hlu, hm]

end Compare

end RandomQSAT
end
