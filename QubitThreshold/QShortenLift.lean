/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QShortenDefs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Slicing and lifting across marked sites

For each original row, fix the letters on its intersection with the
marked set in all possible ways. A solution to these shorter rows can
be evaluated at any marked word and multiplied by a fixed internal
state. This gives one solution to the original system per marked word,
and together those solutions recover the vector we started with.
-/

@[expose] public section

open Finset Module

namespace RandomQSAT.Blocks

variable {V : Type} [DecidableEq V] {q : ℕ} {E H : Finset V} {c φ ψ : Vec q V}

/-- Restrict a row by prescribing its marked letters. -/
def sliceRow (E H : Finset V) (c : Vec q V) (b : ↥(E ∩ H) → Fin q) : Vec q V :=
  fun x => c (overwrite (E ∩ H) b x)

theorem sliceRow_local (hc : LocalOn E c) (b : ↥(E ∩ H) → Fin q) :
    LocalOn (E \ H) (sliceRow E H c b) := by
  intro x y h
  apply hc
  intro v hv
  by_cases hh : v ∈ H
  · simp only [overwrite_mem _ _ (mem_inter.mpr ⟨hv, hh⟩)]
  · have hn : v ∉ E ∩ H := fun h => hh (mem_inter.mp h).2
    rw [overwrite_notMem _ _ hn, overwrite_notMem _ _ hn]
    exact h v (mem_sdiff.mpr ⟨hv, hh⟩)

/-- Replace the marked part of a vector by the fixed state `φ`, reading
the exterior coefficients from its slice at `y`. -/
noncomputable def splice (H : Finset V) (φ : Vec q V) (y : ↥H → Fin q)
    (ψ : Vec q V) : Vec q V := fun x => φ x * ψ (overwrite H y x)

theorem sliceRow_eval (hc : LocalOn E c) (x : Word q V)
    (y : ↥H → Fin q) (t : ↥(E \ H) → Fin q) :
    sliceRow E H c (restrictTo (E ∩ H) x) (overwrite (E \ H) t (overwrite H y x)) =
      c (overwrite (E \ H) t x) := by
  apply hc
  intro v hv
  by_cases hh : v ∈ H
  · have hn : v ∉ E \ H := fun h => (mem_sdiff.mp h).2 hh
    rw [overwrite_mem _ _ (mem_inter.mpr ⟨hv, hh⟩), overwrite_notMem _ _ hn]
    rfl
  · have hn : v ∉ E ∩ H := fun h => hh (mem_inter.mp h).2
    rw [overwrite_notMem _ _ hn, overwrite_mem _ _ (mem_sdiff.mpr ⟨hv, hh⟩),
      overwrite_mem _ _ (mem_sdiff.mpr ⟨hv, hh⟩)]

variable [Fintype V]

theorem splice_internal (he : E ⊆ H) (h : contraction E c φ = 0)
    (y : ↥H → Fin q) (ψ : Vec q V) :
    contraction E c (splice H φ y ψ) = 0 := by
  funext x
  have hx (t : ↥E → Fin q) : overwrite H y (overwrite E t x) = overwrite H y x := by
    funext v
    by_cases hv : v ∈ H
    · simp only [overwrite_mem _ _ hv]
    · have hn : v ∉ E := fun h => hv (he h)
      simp only [overwrite_notMem _ _ hv, overwrite_notMem _ _ hn]
  rw [contraction_eq_sum_overwrite]
  simp only [splice, hx, ← mul_assoc, ← sum_mul, ← contraction_eq_sum_overwrite,
    h, Pi.zero_apply, zero_mul]

theorem splice_exterior (hc : LocalOn E c) (hφ : LocalOn H φ)
    (h : ∀ b, contraction (E \ H) (sliceRow E H c b) ψ = 0) (y : ↥H → Fin q) :
    contraction E c (splice H φ y ψ) = 0 := by
  apply contraction_zero_of_subset (Finset.sdiff_subset (t := H))
  funext x
  have hzero := congrFun (h (restrictTo (E ∩ H) x)) (overwrite H y x)
  rw [contraction_eq_sum_overwrite] at hzero ⊢
  have hrest (t : ↥(E \ H) → Fin q) : φ (overwrite (E \ H) t x) = φ x := by
    apply hφ
    exact fun _ hv => overwrite_notMem _ _ fun h => (mem_sdiff.mp h).2 hv
  calc
    _ = φ x * ∑ t, sliceRow E H c (restrictTo (E ∩ H) x)
          (overwrite (E \ H) t (overwrite H y x)) * ψ (overwrite (E \ H) t (overwrite H y x)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      rw [sliceRow_eval hc, splice, hrest, overwrite_comm Finset.disjoint_sdiff]
      exact mul_left_comm _ _ _
    _ = _ := by simp only [hzero, Pi.zero_apply, mul_zero]

/-- All the slices together are injective as long as the fixed local state
has one nonzero coefficient. The loss in dimension is at most `q ^ H.card`. -/
theorem finrank_le_of_splice {U W : Plane q V} (hφ : LocalOn H φ) (hn : ∃ x, φ x ≠ 0)
    (hw : ∀ y ψ, ψ ∈ U → splice H φ y ψ ∈ W) :
    finrank ℂ U ≤ q ^ H.card * finrank ℂ W := by
  let L : U →ₗ[ℂ] ((↥H → Fin q) → W) :=
    { toFun := fun ψ y => ⟨splice H φ y ψ.val, hw y ψ.val ψ.property⟩
      map_add' := by
        intro ψ η
        funext y
        apply Subtype.ext
        funext x
        exact mul_add _ _ _
      map_smul' := by
        intro z ψ
        funext y
        apply Subtype.ext
        funext x
        exact mul_left_comm (φ x) z (ψ.val (overwrite H y x)) }
  have hinj : Function.Injective L := by
    obtain ⟨x₀, hx₀⟩ := hn
    intro ψ η h
    apply Subtype.ext
    funext x
    let z := overwrite H (restrictTo H x₀) x
    have hz : φ z = φ x₀ := hφ _ _ fun _ hv => overwrite_mem _ _ hv
    have he : overwrite H (restrictTo H x) z = x := by
      simp [z]
    have h' := congrArg (fun u : (↥H → Fin q) → W => (u (restrictTo H x)).val z) h
    change φ z * ψ.val (overwrite H (restrictTo H x) z) =
        φ z * η.val (overwrite H (restrictTo H x) z) at h'
    rw [hz, he] at h'
    exact mul_left_cancel₀ hx₀ h'
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at hdim
  simpa using hdim

end RandomQSAT.Blocks
