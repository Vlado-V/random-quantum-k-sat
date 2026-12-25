/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QMain
public import QubitThreshold.QPencilIndependent
public import QubitThreshold.QFiniteQubit
public import QubitThreshold.Three

/-! # Threshold and entropy theorems for random quantum k-SAT -/
@[expose] public section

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
  sharp_threshold hq hr s d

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
  entropy_parametric hq hr hu hε s

/-- At scaled load exactly 1/e both models remain satisfiable with high probability
for all sufficiently large fixed arities. The limiting deficit is 1/2. -/
theorem critical_entropy {q r : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hε : 0 < ε) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop,
      Tendsto (fun n => jointProb s q r k n (count n k (scale q r k) (1 / Real.exp 1))
        (fun g p => 0 < g ∧ 0 < p ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / g) / n - 1 / 2| ≤ ε ∧
          |(k : ℝ)^2 * Real.log ((q : ℝ)^n / p) / n - 1 / 2| ≤ ε)) atTop (𝓝 1) :=
  entropy_critical hq hr hε s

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
  sharp_threshold_varying hq hr h hL s d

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
  sat_all_rows h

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
  entropy_both h hx hX hm hε s

/-- At the explicit upper load both generic kernels vanish with high probability.
Only growth of Λ/(k² log k) is required. -/
theorem vanishing {L : ℕ → ℝ} (h : Growth L) (s : Sampling) :
    ∀ᶠ k : ℕ in atTop, ∀ q r : ℕ, 2 ≤ q → 1 ≤ r → L k = scale q r k →
      Tendsto (fun n => jointProb s q r k n
        (count n k (L k) (1 / Real.exp 1 + 8 * width k (L k)))
        (fun g p => g = 0 ∧ p = 0)) atTop (𝓝 1) :=
  unsat_both h s

/-- For each finite family of supports the two minimum dimensions are realized
almost surely for any joint law whose two marginals are absolutely continuous
in their own active coordinates. Dependence between the two samples is allowed. -/
theorem generic_dimensions {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    (q r : ℕ) (e : I → Finset V) (μ : Measure (JointArray q r e))
    (hg : μ.fst ≪ volume) (hp : μ.snd ≪ volume) :
    ∀ᵐ c ∂μ, finrank ℂ (solution e (localRows e c.1)) = gDim q r e ∧
      finrank ℂ (solution e (factorRows e c.2)) = pDim q r e :=
  ae_jointDim q r e μ hg hp

/-- For rank-one qubit clauses at any arity k ≥ 3, the integral bounds the
unsatisfiable density from above in both models and under both support laws. -/
theorem qubit_bound {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) :
    alphaUnsat s d 2 1 k ≤ ∫ t in (0 : ℝ)..1, finiteCost k t :=
  finite_qubit_bound hk s d

/-- Specializing the integral estimate to triples gives the strict upper bound
1.687 on the rank-one qubit unsatisfiable density. -/
theorem qubit_three (s : Sampling) (d : RowModel) :
    alphaUnsat s d 2 1 3 < 1687 / 1000 :=
  (finite_qubit_bound (k := 3) le_rfl s d).trans_lt integral_finiteCost_three_lt

end QuantumKSAT
