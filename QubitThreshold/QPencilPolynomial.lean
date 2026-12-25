/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.Pencil
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial families of equations

Fix a parameter value and split the linear map there onto its image. The
determinant of the resulting square compression stays nonzero on a principal
Zariski open set. On this set the kernel has at most its original dimension.
-/

@[expose] public section

open QubitThreshold Filter Topology Module

namespace RandomQSAT

section Certificate

variable {X Y ι σ : Type} [Fintype ι] [AddCommGroup Y] [Module ℂ Y]

private theorem polynomial_linearForm (read : X → σ → ℂ) (f : X → ι → ℂ)
    (h : ∀ i, ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = f x i)
    (L : (ι → ℂ) →ₗ[ℂ] ℂ) :
    ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = L (f x) := by
  choose P hP using h
  let b := Pi.basisFun ℂ ι
  refine ⟨∑ i, P i * MvPolynomial.C (L (b i)), ?_⟩
  intro x
  have he := congrArg L (b.sum_repr (f x))
  simp only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr] at he
  simp only [map_sum, map_mul, hP, MvPolynomial.eval_C]
  exact he

/-- A single nonzero polynomial certifies the upper bound on the dimension
of the common kernel obtained at a given parameter. -/
theorem exists_kernel_polynomial [FiniteDimensional ℂ Y] (read : X → σ → ℂ)
    (H : X → Y →ₗ[ℂ] (ι → ℂ))
    (h : ∀ ψ i, ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p = H x ψ i)
    (y : X) :
    ∃ p : MvPolynomial σ ℂ, MvPolynomial.eval (read y) p ≠ 0 ∧
      ∀ x, MvPolynomial.eval (read x) p ≠ 0 →
        finrank ℂ (LinearMap.ker (H x)) ≤ finrank ℂ (LinearMap.ker (H y)) := by
  let W := LinearMap.range (H y)
  obtain ⟨s, hs⟩ := (H y).rangeRestrict.exists_rightInverse_of_surjective
    (H y).range_rangeRestrict
  let π := W.subtype.leftInverse
  let T := fun x => π.comp ((H x).comp s)
  have hy : T y = (1 : Module.End ℂ W) := by
    apply LinearMap.ext
    intro w
    have he : H y (s w) = (w : ι → ℂ) := congrArg Subtype.val (LinearMap.congr_fun hs w)
    change π (H y (s w)) = w
    rw [he]
    exact LinearMap.leftInverse_apply_of_inj W.ker_subtype w
  let b := finBasis ℂ W
  have hentry (i j : Fin (finrank ℂ W)) :
      ∃ p : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval (read x) p =
        LinearMap.toMatrix b b (T x) i j := by
    simpa only [LinearMap.toMatrix_apply, Basis.coord_apply, LinearMap.comp_apply, T] using
      polynomial_linearForm read (fun x => H x (s (b j))) (h _) ((b.coord i).comp π)
  choose P hP using hentry
  let M := Matrix.of P
  have hdet (x : X) : MvPolynomial.eval (read x) M.det = LinearMap.det (T x) := by
    have he : (MvPolynomial.eval (read x)).mapMatrix M = LinearMap.toMatrix b b (T x) := by
      ext i j
      exact hP i j x
    rw [RingHom.map_det, he, LinearMap.det_toMatrix]
  refine ⟨M.det, by rw [hdet, hy, map_one]; exact one_ne_zero, ?_⟩
  intro x hx
  rw [hdet] at hx
  have hi : Function.Injective (T x) := ((Module.End.isUnit_iff _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))).injective
  have hi' : Function.Injective ((H x).comp s) := fun _ _ he => hi (congrArg π he)
  have hr : finrank ℂ (LinearMap.range (H y)) ≤ finrank ℂ (LinearMap.range (H x)) :=
    (LinearMap.finrank_range_of_inj hi').ge.trans
      (Submodule.finrank_mono (LinearMap.range_comp_le_range s (H x)))
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hr _).trans
    ((H x).finrank_range_add_finrank_ker.trans (H y).finrank_range_add_finrank_ker.symm).le)

end Certificate

section Lines

variable {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A polynomial nonzero at `y` has only finitely many zeros on each real
line through `y`, including lines in complex parameter spaces. -/
theorem cofinite_polynomial_ne_zero (read : X →ₗ[ℝ] (σ → ℂ)) (p : MvPolynomial σ ℂ)
    (y : X) (hy : MvPolynomial.eval (read y) p ≠ 0) (x : X) :
    ∀ᶠ t in (cofinite : Filter ℝ), MvPolynomial.eval (read (t • x + y)) p ≠ 0 := by
  let g := fun i => Polynomial.X * Polynomial.C (read x i) + Polynomial.C (read y i)
  let φ := MvPolynomial.eval₂Hom Polynomial.C g
  have hφ (t : ℝ) : (Polynomial.evalRingHom (t : ℂ)).comp φ =
      MvPolynomial.eval (read (t • x + y)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [φ, Polynomial.coe_evalRingHom]
    · intro i
      simp [φ, g, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom, Complex.real_smul]
      exact mul_comm _ _
  have he (t : ℝ) : Polynomial.eval (t : ℂ) (φ p) =
      MvPolynomial.eval (read (t • x + y)) p := DFunLike.congr_fun (hφ t) p
  have hn : φ p ≠ 0 := by
    intro h
    have h₀ := he 0
    simp [h, hy.symm] at h₀
  have hf := (Polynomial.finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn
  filter_upwards [hf.compl_mem_cofinite] with t ht
  rw [← he]
  exact ht

/-- The nonvanishing set of a polynomial is dense and open as soon as it
contains one point. -/
theorem eventually_polynomial_ne_zero [FiniteDimensional ℝ X]
    (read : X →ₗ[ℝ] (σ → ℂ)) (p : MvPolynomial σ ℂ)
    (y : X) (hy : MvPolynomial.eval (read y) p ≠ 0) :
    ∀ᶠ x in denseOpen X, MvPolynomial.eval (read x) p ≠ 0 := by
  refine ⟨_, isOpen_ne_fun (p.continuous_eval.comp read.continuous_of_finiteDimensional)
    (continuous_const (y := 0)), ?_, Set.Subset.rfl⟩
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, hu⟩
  have ht : Tendsto (fun t : ℝ => t • (u - y) + y) (𝓝[≠] (1 : ℝ)) (𝓝 u) := by
    have h : Continuous (fun t : ℝ => t • (u - y) + y) := by fun_prop
    simpa using (h.continuousWithinAt (x := 1) (s := ({1} : Set ℝ)ᶜ)).tendsto
  have hp := (cofinite_polynomial_ne_zero read p y hy (u - y)).filter_mono
    (nhdsNE_le_cofinite (1 : ℝ))
  obtain ⟨t, ht₁, ht₂⟩ := ((ht.eventually (hU.mem_nhds hu)).and hp).exists
  exact ⟨_, ht₁, ht₂⟩

end Lines

end RandomQSAT
