/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QSamplingBatch
public import QubitThreshold.QSamplingHits

/-!
# The second batch of closing clauses

A first sample can select the set of one-clause hits used to close the
certificates. Conditional on that sample, the fresh trials are independent.
-/

@[expose] public section
open QubitThreshold
namespace RandomQSAT

variable {A : Type} {m b n p k : ℕ} {δ L : ℝ}

/-- Once sufficiently many test words have grown, the probability that
none acquires a closing clause is exponentially small. -/
theorem qprob_two_batch_close [Fintype A] [Nonempty A]
    (hmb : m ≤ b) (hp : 1 ≤ p) (hk : 0 < k) (hd : 0 ≤ δ) (hL : 0 < L)
    (ht : δ * L * n / (k : ℝ)^2 ≤ ((b-m : ℕ) : ℝ))
    (G : (Fin m → A) → Prop) (P : (Fin b → A) → Prop)
    (h : ∀ w, G w → ∃ H : A → Prop, (p : ℝ) * k / (4 * L) ≤ qprob H ∧
      ∀ v : Fin (b-m) → A, P (joinSample hmb w v) →
        ((hitLabels H v).card : ℝ) ≤ δ * n / (10 * k)) :
    qprob P ≤ qprob (fun w => ¬ G w) + Real.exp (-(p : ℝ) * δ * n / (50 * k)) := by
  refine qprob_joinSample_le hmb G P (Real.exp_pos _).le ?_
  intro w hw
  obtain ⟨H, hH, hhit⟩ := h w hw
  exact (qprob_mono hhit).trans (qprob_closing_tail H hp hk hd hL ht hH)

end RandomQSAT
