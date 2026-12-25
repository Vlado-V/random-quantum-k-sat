/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowEvents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Closing the successful words in one fresh batch -/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT.Window

variable {n k q r p : ℕ} [NeZero q] {L : ℝ} {x : Fin p → Word q (Fin n)}

/-- On a good sample, joint survival can occur only through early failure
or a shortage of hits at the selected marked sites. -/
theorem qprob_joint_le (hk : 0 < k) (hkn : k ≤ n)
    (hL : 0 < L) (hd : 0 < width k L)
    (hn : (k : ℝ)^2 ≤ width k L * L * n)
    (hcomp : ClosingComparison n k L)
    (hq : 2 ≤ q) (hr : 1 ≤ r) (hscale : L = scale q r k)
    (hp : 1 ≤ p) (hp' : p ≤ refreshCount k L) (hx : SeparatedWords k x) :
    qprob (fun w : Fin (count n k L (1 / Real.exp 1 + 6 * width k L)) → Clause n k q r =>
      WindowGood L w ∧ ∀ i, x i ∈ windowResidual w) ≤
    qprob (fun w : Fin (count n k L (1 / Real.exp 1 + 4 * width k L)) → Clause n k q r =>
      ¬ Enough L x w) + Real.exp (-(p : ℝ) * width k L * n / (50 * k)) := by
  have := edge_nonempty hkn
  obtain ⟨hmb, hlen⟩ := closing_batch_bounds hk hd hL hn
  refine qprob_two_batch_close hmb hp hk hd.le hL hlen (Enough L x) _ ?_
  rintro w ⟨A, hA, hpass⟩
  obtain ⟨s, hs⟩ := select_certSites hpass
  refine ⟨fun B => ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k)), ?_, ?_⟩
  · have hfrac : (p : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hA
    refine le_trans ?_ (hcomp x A s hq hr hscale hp' hx
      (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1⟩))
    field_simp
    linarith
  · rintro v ⟨hgood, hres⟩
    have hcount := closing_hits_le_badRoots hmb v
      (K := (k + 1) ^ (rounds k L + 1)) le_rfl (s := s) (A := A)
      (fun i hi => (hs i hi).2.2) hres
    exact (Nat.cast_le.mpr hcount).trans hgood.le

end RandomQSAT.Window
