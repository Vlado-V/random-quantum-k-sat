/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Function
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The leading satisfiability threshold and entropy of random quantum k-SAT

Vlado Vojdanovski

A site has q basis states. Each clause imposes r complex linear equations on its
k sites. There are two parameter spaces. A general covector has an independent
coordinate for each local word. A product covector is a tensor product of one
covector per site of that clause. Solutions in both cases may be entangled.

The limit in the number n of sites precedes the limit in the arity k. A clause
density is measured in clauses per site, rounded up after multiplication by n.
Satisfiability means the simultaneous kernel contains a nonzero vector.
The statements compare the two generic dimensions on the *same* supports.
-/

@[expose] public section
open Finset Filter Topology Module MeasureTheory
namespace QubitThreshold

/-- A clause support on n sites, with no repetition inside the clause. -/
abbrev Edge (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

/-- Fraction of outcomes satisfying the predicate on a finite uniform space.
On an empty sample space this is zero. -/
noncomputable def qprob {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact (∑ ω : Ω, if P ω then (1 : ℝ) else 0) / Fintype.card Ω

noncomputable section

/-- Inverse of the increasing branch on the unit interval. -/
def entropyU : ℝ → ℝ :=
  Function.invFunOn (fun u : ℝ => u * Real.exp (-u)) (Set.Icc 0 1)

/-- The limiting entropy deficit, in natural units. -/
def entropyPhi (x : ℝ) : ℝ := entropyU x - (entropyU x)^2 / 2

/-- Critical weighted load at arity `k`. -/
def xi (k : ℕ) : ℝ := (1 - 1 / (k : ℝ)) ^ (k - 1)

end

/-- Density cost per unit decrease of normalized log dimension.
The expression takes its continuous limiting value zero at the origin. -/
noncomputable def finiteCost (k : ℕ) (s : ℝ) : ℝ :=
  Real.log 2 / (-Real.log (1 - (1 - s / 2) ^ k))

end QubitThreshold

open QubitThreshold
namespace RandomQSAT

/-- A basis label at each site. -/
abbrev Word (q : ℕ) (V : Type) := V → Fin q

/-- The tensor product space represented by complex amplitudes indexed by basis words. -/
abbrev Vec (q : ℕ) (V : Type) := Word q V → ℂ

/-- A complex linear subspace of the tensor product. -/
abbrev Plane (q : ℕ) (V : Type) := Submodule ℂ (Vec q V)

variable {V I : Type} {q r k n m : ℕ}

/-- The two words have equal labels on the specified sites. -/
def Agrees (E : Finset V) (x y : Word q V) : Prop := ∀ v ∈ E, x v = y v

instance (E : Finset V) (x y : Word q V) : Decidable (Agrees E x y) := by
  unfold Agrees
  infer_instance

/-- A local row depends only on labels on its support. -/
def LocalOn (E : Finset V) (c : Vec q V) : Prop := ∀ x y, Agrees E x y → c x = c y

/-- The row whose value is the product of the indicated one-site factors. -/
noncomputable def prodRow (E : Finset V) (f : V → Fin q → ℂ) : Vec q V :=
  fun x => ∏ v ∈ E, f v (x v)

/-- An array of r product rows per clause, with separate factors for every row. -/
noncomputable def prodRows (e : I → Finset V) (f : I → Fin r → V → Fin q → ℂ) :
    I → Fin r → Vec q V := fun i a => prodRow (e i) (f i a)

section Linear
variable [Fintype V] [DecidableEq V]

/-- Apply one covector on E, keeping all labels outside E fixed. The output is
repeated across the labels on E so the map takes values in the same space. -/
noncomputable def contraction (E : Finset V) (c : Vec q V) : Vec q V →ₗ[ℂ] Vec q V where
  toFun ψ y := ∑ x ∈ univ.filter (fun x => Agrees Eᶜ x y), c x * ψ x
  map_add' ψ φ := by
    funext y
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Common kernel of every clause row. -/
noncomputable def solution (e : I → Finset V) (c : I → Fin r → Vec q V) : Plane q V :=
  ⨅ i, ⨅ a, LinearMap.ker (contraction (e i) (c i a))

/-- Minimum dimension of the common kernel over product rows. Factors away from
the support do not affect the row. -/
noncomputable def pDim (q r : ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun f : I → Fin r → V → Fin q → ℂ => finrank ℂ (solution e (prodRows e f)))

/-- Minimum dimension over all rows depending only on their clause supports. -/
noncomputable def gDim (q r : ℕ) (e : I → Finset V) : ℕ :=
  sInf (Set.range fun c : {c : I → Fin r → Vec q V // ∀ i a, LocalOn (e i) (c i a)} =>
    finrank ℂ (solution e c.1))

end Linear

/-- Inverse relative rank Λ = q^k / r. -/
noncomputable def scale (q r k : ℕ) : ℝ := (q : ℝ)^k / r

/-- Number of clauses at scaled load x and inverse relative rank L. -/
noncomputable def count (n k : ℕ) (L x : ℝ) : ℕ := ⌈x * L * n / (k : ℝ)^2⌉₊

/-- The labelled list of supports, forgetting the cardinality witnesses. -/
abbrev supports (w : Fin m → Edge n k) := fun i => (w i).1

/-- Half of the correction subtracted from the finite-arity lower load. -/
noncomputable def margin (k : ℕ) (L : ℝ) : ℝ := 10 * k * Real.sqrt (Real.log L / L)

/-- One eighth of the correction added to 1/e in the upper load. -/
noncomputable def width (k : ℕ) (L : ℝ) : ℝ :=
  10^6 * (Real.sqrt (Real.log k / k) + k * Real.sqrt (Real.log k / L))

/-- The scale grows faster than k² log k as the arity tends to infinity. -/
def Growth (L : ℕ → ℝ) : Prop := Tendsto (fun k => L k / ((k:ℝ)^2 * Real.log k)) atTop atTop

/-- Coordinates of arbitrary local covectors. -/
abbrev LocalArray (q r : ℕ) (e : I → Finset V) := ∀ i, Fin r → Word q ↥(e i) → ℂ

/-- One-site factors only on the sites belonging to each support. -/
abbrev FactorArray (q r : ℕ) (e : I → Finset V) := ∀ i, Fin r → ↥(e i) → Fin q → ℂ

/-- The full array of rows with the given local coordinates. -/
def localRows (e : I → Finset V) (c : LocalArray q r e) : I → Fin r → Vec q V :=
  fun i a w => c i a (fun v => w v.val)

/-- Product rows formed directly from their incidence parameters. -/
noncomputable def factorRows (e : I → Finset V) (c : FactorArray q r e) :
    I → Fin r → Vec q V := fun i a w => ∏ v : ↥(e i), c i a v (w v.val)

/-- A simultaneous draw of general covectors and one-site factors. -/
abbrev JointArray (q r : ℕ) (e : I → Finset V) := LocalArray q r e × FactorArray q r e

noncomputable section

/-- The choice of generic row parameters. -/
inductive RowModel
  | general
  | product

/-- Sampling with replacement or as a uniform set of distinct supports. -/
inductive Sampling
  | independent
  | distinct

/-- Select the general or product dimension on the same support sample. -/
def RowModel.select (d : RowModel) (g p : ℕ) : ℕ :=
  match d with
  | .general => g
  | .product => p

/-- Probability of a joint event for the general and product dimensions. -/
def jointProb (s : Sampling) (q r k n m : ℕ) (P : ℕ → ℕ → Prop) : ℝ :=
  match s with
  | .independent => qprob (fun w : Fin m → Edge n k =>
      P (gDim q r (supports w)) (pDim q r (supports w)))
  | .distinct => qprob (fun S : {S : Finset (Edge n k) // S.card = m} =>
      P (gDim q r (fun i : S.1 => i.1.1)) (pDim q r (fun i : S.1 => i.1.1)))

/-- Densities at which solutions exist with probability tending to one. -/
def satRegion (s : Sampling) (d : RowModel) (q r k : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ Tendsto (fun n : ℕ => jointProb s q r k n ⌈a * n⌉₊
    (fun g p => 0 < d.select g p)) atTop (𝓝 1)}

/-- Densities at which the satisfying space vanishes with probability tending to one. -/
def unsatRegion (s : Sampling) (d : RowModel) (q r k : ℕ) : Set ℝ :=
  {a | 0 ≤ a ∧ Tendsto (fun n : ℕ => jointProb s q r k n ⌈a * n⌉₊
    (fun g p => d.select g p = 0)) atTop (𝓝 1)}

/-- The supremum of the satisfiable region. -/
def alphaSat (s : Sampling) (d : RowModel) (q r k : ℕ) : ℝ := sSup (satRegion s d q r k)

/-- The infimum of the unsatisfiable region. -/
def alphaUnsat (s : Sampling) (d : RowModel) (q r k : ℕ) : ℝ := sInf (unsatRegion s d q r k)

end
end RandomQSAT

open QubitThreshold RandomQSAT Finset Filter Topology MeasureTheory Module
namespace QuantumKSAT

/-- For fixed q and r, both the satisfiable and unsatisfiable densities, multiplied
by k²r/q^k, converge to exactly 1/e. The two unscaled endpoints need not coincide
at any given finite arity. -/
theorem leading_threshold {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d q r k / scale q r k)
      atTop (𝓝 (1 / Real.exp 1)) :=
  by sorry

/-- At scaled load u exp(−u), both normalized logarithmic deficits are within ε
of u − u²/2 with probability tending to one for every sufficiently large arity.
The two strict positivity assertions exclude the logarithm of a zero dimension. -/
theorem entropy_profile {q r : ℕ} {u ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) (u * Real.exp (-u)))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - (u - u^2 / 2)| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - (u - u^2 / 2)| ≤ ε)) atTop (𝓝 1) :=
  by sorry

/-- At scaled load exactly 1/e both models remain satisfiable with high probability
for all sufficiently large fixed arities. The limiting deficit is 1/2. -/
theorem critical_entropy {q r : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) (1 / Real.exp 1))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - 1 / 2| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - 1 / 2| ≤ ε)) atTop (𝓝 1) :=
  by sorry

/-- The same leading constant holds for varying local dimension and rank when
Λ/(k² log k) tends to infinity and eventually Λ ≥ e q². -/
theorem varying_threshold {q r : ℕ → ℕ}
    (hq : ∀ᶠ k in atTop, 2 ≤ q k) (hr : ∀ᶠ k in atTop, 1 ≤ r k)
    (h : Growth (fun k => scale (q k) (r k) k))
    (hL : ∀ᶠ k in atTop, Real.exp 1 * (q k : ℝ)^2 ≤ scale (q k) (r k) k)
    (s : Sampling) (d : RowModel) :
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaSat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) ∧
    Tendsto (fun k : ℕ => (k : ℝ)^2 * alphaUnsat s d (q k) (r k) k / scale (q k) (r k) k)
      atTop (𝓝 (1 / Real.exp 1)) :=
  by sorry

/-- At the lower load, the sampled supports admit a nonzero solution for every
choice of local rows, even if the rows are chosen after seeing the supports.
This holds under both support laws. -/
theorem all_rows {L : ℕ → ℝ} (h : Growth L) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      (Tendsto (fun n => qprob (fun w :
          Fin (count n k (L k) (xi k - 2 * margin k (L k))) → Edge n k =>
        ∀ c : Fin (count n k (L k) (xi k - 2 * margin k (L k))) → Fin r → Vec q (Fin n),
          (∀ i a, LocalOn (supports w i) (c i a)) →
          ∃ ψ : Vec q (Fin n), ψ ≠ 0 ∧ ∀ i a, contraction (supports w i) (c i a) ψ = 0))
        atTop (𝓝 1)) ∧
      (Tendsto (fun n => qprob (fun S : {S : Finset (Edge n k) //
          S.card = count n k (L k) (xi k - 2 * margin k (L k))} =>
        ∀ c : S.1 → Fin r → Vec q (Fin n), (∀ i : S.1, ∀ a, LocalOn i.1.1 (c i a)) →
          ∃ ψ : Vec q (Fin n), ψ ≠ 0 ∧ ∀ i : S.1, ∀ a, contraction i.1.1 (c i a) ψ = 0))
        atTop (𝓝 1)) :=
  by sorry

/-- Uniform form of the entropy law for varying q, r and loads tending to x
inside the explicit lower region. Here Λ = L k. -/
theorem varying_entropy {L X : ℕ → ℝ} {x ε : ℝ} (h : Growth L)
    (hx : x ∈ Set.Icc 0 (1 / Real.exp 1)) (hX : Tendsto X atTop (𝓝 x))
    (hm : ∀ᶠ k in atTop, X k ∈ Set.Icc 0 (xi k - 2 * margin k (L k)))
    (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Real.exp 1 * (q : ℝ)^2 ≤ L k →
      Tendsto (fun n => jointProb s q r k n (count n k (L k) (X k))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - entropyPhi x| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - entropyPhi x| ≤ ε)) atTop (𝓝 1) :=
  by sorry

/-- At the explicit upper load both generic kernels vanish with high probability.
Only growth of Λ/(k² log k) is required. -/
theorem vanishing {L : ℕ → ℝ} (h : Growth L) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => jointProb s q r k n
        (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k)))
        (fun g p => g = 0 ∧ p = 0)) atTop (𝓝 1) :=
  by sorry

/-- For each finite family of supports the two minimum dimensions are realized
almost surely for any joint law whose two marginals are absolutely continuous
in their own active coordinates. Dependence between the two samples is allowed. -/
theorem generic_dimensions {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (q r : ℕ) (e : I → Finset V) (μ : Measure (JointArray q r e))
    (hg : μ.fst ≪ volume) (hp : μ.snd ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (solution e (localRows e c.1)) = gDim q r e ∧
      finrank ℂ (solution e (factorRows e c.2)) = pDim q r e :=
  by sorry

/-- For rank-one qubit clauses at any arity k ≥ 3, the integral bounds the
unsatisfiable density from above in both models and under both support laws. -/
theorem qubit_bound {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) :
    alphaUnsat s d 2 1 k ≤ ∫ t in (0 : ℝ)..1, finiteCost k t :=
  by sorry

/-- Specializing the integral estimate to triples gives the strict upper bound
1.687 on the rank-one qubit unsatisfiable density. -/
theorem qubit_three (s : Sampling) (d : RowModel) :
    alphaUnsat s d 2 1 3 < 1687 / 1000 :=
  by sorry

end QuantumKSAT
