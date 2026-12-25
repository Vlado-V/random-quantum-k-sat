/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingDim
public import QubitThreshold.QSamplingUniform

/-!
# The joint law of the two generic dimensions

The support order has no effect on either dimension. Thus for each fixed
arity at least three, the independent and distinct models give identical
high-probability statements, including statements comparing the two dimensions.
-/

@[expose] public section
open QubitThreshold Filter Topology
namespace RandomQSAT

theorem jointProb_distinct_eq (q r k n m : ℕ) (P : ℕ → ℕ → Prop) :
    jointProb .distinct q r k n m P =
      qprob (fun w : Fin m ↪ Edge n k =>
        P (gDim q r (supports w)) (pDim q r (supports w))) := by
  unfold jointProb
  apply qprob_uniform_set
  intro S u
  let e : S.1 → Finset (Fin n) := fun i => i.1.1
  change P (gDim q r e) (pDim q r e) ↔ P (gDim q r (e ∘ u)) (pDim q r (e ∘ u))
  rw [gDim_reindex, pDim_reindex]

theorem jointProb_density_iff {k : ℕ} (hk : 3 ≤ k) (s : Sampling)
    (q r : ℕ) (a : ℝ) (P : ℕ → ℕ → ℕ → Prop) :
    Tendsto (fun n : ℕ => jointProb s q r k n ⌈a * n⌉₊ (P n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => jointProb .independent q r k n ⌈a * n⌉₊ (P n)) atTop (𝓝 1) := by
  cases s with
  | independent => rfl
  | distinct =>
    simp only [jointProb_distinct_eq]
    exact qprob_tendsto_embedding_density_iff hk a
      (fun n w => P n (gDim q r (supports w)) (pDim q r (supports w)))

/-- A support process at scaled time `x` has density `x L / k²`. -/
theorem count_eq_density (n k : ℕ) (L x : ℝ) :
    count n k L x = ⌈x * L / (k : ℝ)^2 * n⌉₊ := by
  rw [count, div_mul_eq_mul_div]

/-- Transfer a simultaneous statement about the two dimensions at any
fixed scaled time to uniformly sampled distinct supports. -/
theorem jointProb_tendsto_iff {k : ℕ} (hk : 3 ≤ k) (s : Sampling)
    (q r : ℕ) (L x : ℝ) (P : ℕ → ℕ → ℕ → Prop) :
    Tendsto (fun n => jointProb s q r k n (count n k L x) (P n)) atTop (𝓝 1) ↔
    Tendsto (fun n => qprob (fun w : Fin (count n k L x) → Edge n k =>
      P n (gDim q r (supports w)) (pDim q r (supports w)))) atTop (𝓝 1) := by
  change _ ↔ Tendsto (fun n => jointProb .independent q r k n (count n k L x) (P n))
    atTop (𝓝 1)
  simp only [count_eq_density]
  exact jointProb_density_iff hk s q r _ P

/-- The satisfiable regions coincide at each arity at least three. -/
theorem satRegion_eq {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) (q r : ℕ) :
    satRegion s d q r k = satRegion .independent d q r k := by
  apply Set.ext
  intro a
  exact and_congr_right fun _ => jointProb_density_iff hk s q r a (fun _ g p => 0 < d.select g p)

/-- The unsatisfiable regions coincide at each arity at least three. -/
theorem unsatRegion_eq {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) (q r : ℕ) :
    unsatRegion s d q r k = unsatRegion .independent d q r k := by
  apply Set.ext
  intro a
  exact and_congr_right fun _ => jointProb_density_iff hk s q r a (fun _ g p => d.select g p = 0)

theorem alphaSat_eq {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) (q r : ℕ) :
    alphaSat s d q r k = alphaSat .independent d q r k :=
  congrArg sSup (satRegion_eq hk s d q r)

theorem alphaUnsat_eq {k : ℕ} (hk : 3 ≤ k) (s : Sampling) (d : RowModel) (q r : ℕ) :
    alphaUnsat s d q r k = alphaUnsat .independent d q r k :=
  congrArg sInf (unsatRegion_eq hk s d q r)

end RandomQSAT
