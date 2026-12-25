/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QCertificateTransport
public import QubitThreshold.QWindowDefs
public import QubitThreshold.QSamplingHits
public import QubitThreshold.QSamplingBatch
public import QubitThreshold.QWitnessMap
import Mathlib.Tactic.Choose

/-! # Closing many test words with the second batch -/

@[expose] public section
open QubitThreshold Finset
namespace RandomQSAT

variable {n k q r p m b h K : ℕ} [NeZero q]
    {w : Fin m → Clause n k q r} {x : Fin p → Word q (Fin n)} {L : ℝ}

/-- Select the same prescribed number of certified eligible sites for
each successful word. -/
theorem select_certSites {A : Finset (Fin p)}
    (ha : ∀ i ∈ A, ¬ certFail (earlyRules w (x i) (eligible k x i))
      (rounds k L) (goalSize n k)) :
    ∃ s : Fin p → Finset (Fin n), ∀ i ∈ A,
      s i ⊆ eligible k x i ∧ (s i).card = goalSize n k ∧
      s i ⊆ certSites (earlyRules w (x i) (eligible k x i)) (rounds k L) := by
  classical
  have he (i : Fin p) (hi : i ∈ A) := exists_certified_subset
    (U := eligible k x i) (fun _ _ h => h.1.1) (ha i hi)
  choose! s hs using he
  exact ⟨s, hs⟩

/-- If all prescribed words survive, every second-batch clause hitting a
closing pattern belongs to the exceptional set of roots. -/
theorem closing_hits_le_badRoots
    (hmb : m ≤ b) (v : Fin (b-m) → Clause n k q r) (hk : (k + 1) ^ (h + 1) ≤ K)
    {A : Finset (Fin p)} {s : Fin p → Finset (Fin n)}
    (hcert : ∀ i ∈ A, s i ⊆ certSites (earlyRules w (x i) (eligible k x i)) h)
    (hs : ∀ i, x i ∈ residualWords (fun j => (joinSample hmb w v j).1.val)
      (fun j => (joinSample hmb w v j).2)) :
    (hitLabels (fun B : Clause n k q r =>
      ∃ i ∈ A, hits B (x i) ((s i).powersetCard (cutoff k))) v).card ≤
      (badRoots (fun j => (joinSample hmb w v j).1.val) k K).card := by
  let e := fun j => (joinSample hmb w v j).1.val
  let a := fun j => (joinSample hmb w v j).2
  let f : Fin m ↪ Fin b :=
    ⟨fun i => batchIndex hmb (Sum.inl i), (batchIndex hmb).injective.comp Sum.inl_injective⟩
  let g : Fin (b-m) ↪ Fin b :=
    ⟨fun i => batchIndex hmb (Sum.inr i), (batchIndex hmb).injective.comp Sum.inr_injective⟩
  refine card_closing_le_badRoots (e := e) (a := a) (x := x)
    (R := fun i => earlyRules w (x i) (eligible k x i))
    (fun j => (joinSample hmb w v j).1.property) hk f g ?_ ?_ _ ?_
    (fun i => mem_residualWords.mp (hs i))
  · intro i j he
    exact Sum.inl_ne_inr ((batchIndex hmb).injective he)
  · intro i j W hw
    obtain ⟨_, ℓ, hwℓ, hm⟩ := hw
    simp only [realMask, e, a, f, Function.Embedding.coeFn_mk, joinSample_inl]
    exact ⟨hwℓ, ℓ, hm⟩
  · intro j hj
    obtain ⟨i, hi, ℓ, W, hw, hwℓ, hm⟩ := mem_hitLabels.mp hj
    refine ⟨i, W, ?_, (mem_powersetCard.mp hw).1.trans (hcert i hi)⟩
    simp only [realMask, e, a, g, Function.Embedding.coeFn_mk, joinSample_inr]
    exact ⟨hwℓ, ℓ, hm⟩

end RandomQSAT
