/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QShortfallExp
public import QubitThreshold.QQueryMoment

/-! # A single round in the independent marking process -/

@[expose] public section
open Finset
namespace RandomQSAT

/-- Estimate the probability of a first shortfall, keeping the event of
prior success inside each joint avoidance probability. -/
theorem shortfall_mass {Ω V : Type} [Fintype Ω] [DecidableEq V] (p : Ω → ℝ)
    (hp : IsLaw p) (U : Finset V) (M : Ω → Finset V) (P : Ω → Prop)
    {B δ u : ℝ} {k n m : ℕ} (_hB : 0 ≤ B) (hu : 0 ≤ u) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hm : (m : ℝ) ≤ (u + δ) * n / k)
    (havg : (if u ≤ 3 then u + 3 * δ / 2 else 2 * u) * n / k ≤ U.card * (1 - Real.exp (-B)))
    (hmom : ∀ T ⊆ U, mass p (fun w => P w ∧ Disjoint T (M w)) ≤ Real.exp (-(B * T.card))) :
    mass p (fun w => P w ∧ (M w).card < m) ≤ Real.exp (-(δ ^ 2 * n / (100 * k))) := by
  refine shortfall_chernoff hu hd.le hd' hm havg fun s hs => ?_
  apply mass_query_shortfall hp P U M m hs
  intro T hT
  rw [mul_comm _ B]
  exact hmom T hT

end RandomQSAT
