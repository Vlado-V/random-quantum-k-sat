/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QBoundaryCost
public import QubitThreshold.QBoundaryIncidence
public import QubitThreshold.QDim
public import QubitThreshold.QDeletion
public import QubitThreshold.QIncidence
public import QubitThreshold.QLimitEnough
public import QubitThreshold.QShorten

/-!
# Satisfying dimension after the exceptional-site reduction

Solve the internal clauses on assigned blocks and impose all boundary
slices simultaneously. Apply the incidence estimate to this reduced
system and pay at most one factor of the local dimension per marked site
when lifting back to the original system.
-/

@[expose] public section

open QubitThreshold Finset Module
namespace RandomQSAT

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
    {e : I → Finset V} {H : Finset V} {q r k : ℕ} {L x : ℝ}

namespace Boundary

/-- At most one site is sliced per active clause. -/
theorem slice_weight (hk : 1 ≤ k) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hL : L = scale q r k) (hu : ∀ i, (e i).card = k) (hm : Marked e k L x H)
    (i : I) (hi : i ∈ (internal e H)ᶜ) :
    (Fintype.card (SliceRows q r e H i) : ℝ) ≤
      weight e H q L i * (q : ℝ)^(e i \ H).card := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [card_sliceRows, Nat.cast_mul, Nat.cast_pow, weight, hL, scale]
  by_cases hb : i ∈ boundaryClause e H
  · obtain ⟨hc, hs⟩ := short_size hm hu hb
    have he : (q : ℝ)^(k-1) * q = q^k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [ite_eq_left hb, hc, pow_one, hs, ← he]
    field_simp
    exact le_rfl
  · have hd := ordinary_disjoint hi hb
    rw [ite_eq_right hb, disjoint_iff_inter_eq_empty.mp hd,
      sdiff_eq_self_of_disjoint hd, hu, card_empty, pow_zero, mul_one]
    field_simp
    exact le_rfl

/-- Lifting a relative solution space back to the original system. -/
theorem lift_cost {n m D d : ℕ} {B : ℝ} (hq : 2 ≤ q)
    (hpos : 0 < (d : ℝ) / (q : ℝ)^n)
    (hlog : -Real.log ((d : ℝ) / (q : ℝ)^n) ≤ B) (hlift : d ≤ q^m * D) :
    0 < D ∧ Real.log ((q : ℝ)^n / D) ≤ m * Real.log q + B := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [lt_div_iff₀ (by positivity), zero_mul] at hpos
  have hd : 0 < (d : ℝ) := hpos
  have hd' : 0 < d := by exact_mod_cast hd
  have hD : 0 < D := Nat.pos_of_mul_pos_left (hd'.trans_le hlift)
  have hu := Real.log_le_log hd
    (show (d : ℝ) ≤ (q : ℝ)^m * D by exact_mod_cast hlift)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hu
  rw [Real.log_div hd.ne' (by positivity)] at hlog
  rw [Real.log_div (by positivity) (by positivity)]
  exact ⟨hD, by linarith⟩

/-- Apply the incidence theorem to the reduced relative dimension. -/
theorem reduced_cost (hk : 4 ≤ k) (hq : 2 ≤ q)
    (hkL : (k : ℝ)^2 ≤ L) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L)
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) (hu : ∀ i, (e i).card = k)
    (hc : Fintype.card I = count (Fintype.card V) k L x) (hm : Marked e k L x H)
    (d : Finset I → ℝ) (hd0 : d ∅ = 1)
    (hd : ∀ S ⊆ (internal e H)ᶜ, ∀ i ∈ S, d (S.erase i) - weight e H q L i *
      d (S.filter (fun j => Disjoint (e j \ H) (e i \ H))) ≤ d S) :
    0 < d (internal e H)ᶜ ∧ -Real.log (d (internal e H)ᶜ) ≤
      (x * Fintype.card V / (k : ℝ)^2 + 1 / L) *
        (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k) +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * Fintype.card V := by
  let B := x * Fintype.card V / (k : ℝ)^2 + 1 / L
  let C := 4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * Fintype.card V
  let f := fun t : ℝ => shearerA k (t * (x + 2 * margin k L))
  have hk₂ : 2 ≤ k := by omega
  have hL : 0 < L := lt_of_le_of_lt (by positivity) (scale_gt hq hqL)
  have hf : ContinuousOn (fun t => B * (f t)^k) (Set.Icc 0 1) :=
    continuousOn_const.mul ((shearerA_spec hk₂ (load_mem hx)).1.pow _)
  have hg : ContinuousOn (fun t => B * (f t)^k + C) (Set.Icc 0 1) :=
    hf.add continuousOn_const
  have hint : (∫ t in (0 : ℝ)..1, B * (f t)^k + C) =
      B * (∫ t in (0 : ℝ)..1, (f t)^k) + C := by
    rw [intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, one_smul]
  change 0 < d (internal e H)ᶜ ∧ -Real.log (d (internal e H)ᶜ) ≤
    B * (∫ t in (0 : ℝ)..1, (f t)^k) + C
  rw [← hint]
  refine incidenceShearer (fun i => e i \ H) (weight e H q L) d (internal e H)ᶜ _
    (fun _ hi => retained hi) (fun i _ => weight_nonneg _ _ _ hL i) hd0 hd hg ?_
  intro t ht
  have h := budget hk hq hqL (enough_margin hk₂ hq hqL hkL) (enough_xi hk₂ hq hqL) hx ht
  exact ⟨_, _, _, incidence hm hu h, first_site hm hu h, total_cost hm hu hc h⟩

end Boundary

/-- For every instance admitting the marked decomposition, even arbitrary
local rows have positive satisfying dimension with the stated entropy cost. -/
theorem solution_lower (hk : 4 ≤ k) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hL : L = scale q r k) (hkL : (k : ℝ)^2 ≤ L) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L)
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) (hu : ∀ i, (e i).card = k)
    (hc : Fintype.card I = count (Fintype.card V) k L x) (hm : Marked e k L x H)
    (c : I → Fin r → Vec q V) (hloc : ∀ i a, LocalOn (e i) (c i a)) :
    0 < finrank ℂ (solution e c) ∧
    Real.log ((q : ℝ)^Fintype.card V / finrank ℂ (solution e c)) ≤
      H.card * Real.log q +
      (x * Fintype.card V / (k : ℝ)^2 + 1 / L) *
        (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k) +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * Fintype.card V := by
  have hk₁ : 1 ≤ k := by omega
  have hq₀ : 0 < q := by omega
  obtain ⟨c', hc', hlift⟩ := exists_reduced_system hq hk₁
    (Boundary.block_room hk₁ hq hr hL hqL) hu hm.assigned c hloc
  have htop : 0 < finrank ℂ (⊤ : Plane q V) := by
    rw [RandomQSAT.finrank_top]
    exact pow_pos hq₀ _
  obtain ⟨hpos, hlog⟩ := Boundary.reduced_cost hk hq hkL hqL hx hu hc hm
    (relDim ⊤ (fun i => e i \ H) c') (relDim_empty _ _ htop)
    (relDim_deletion hq₀ (fun _ hi => Boundary.retained hi) (fun _ _ => stableOn_top _)
      (fun i _ => hc' i) (Boundary.slice_weight hk₁ hq hr hL hu hm))
  rw [relDim, RandomQSAT.finrank_top, Nat.cast_pow] at hpos hlog
  obtain ⟨hd, hcst⟩ := Boundary.lift_cost hq hpos hlog hlift
  rw [← add_assoc] at hcst
  exact ⟨hd, hcst⟩

/-- A bound on the minimum dimension uniform over all sets of rows. -/
theorem gDim_lower (hk : 4 ≤ k) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hL : L = scale q r k) (hkL : (k : ℝ)^2 ≤ L) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L)
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L)) (hu : ∀ i, (e i).card = k)
    (hc : Fintype.card I = count (Fintype.card V) k L x) (hm : Marked e k L x H) :
    0 < gDim q r e ∧ Real.log ((q : ℝ)^Fintype.card V / gDim q r e) ≤
      rare k L * Fintype.card V * Real.log q +
      (x * Fintype.card V / (k : ℝ)^2 + 1 / L) *
        (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k) +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * Fintype.card V := by
  obtain ⟨c, hloc, hmin⟩ := exists_gDim q r e
  obtain ⟨hd, hcst⟩ := solution_lower hk hq hr hL hkL hqL hx hu hc hm c hloc
  rw [hmin] at hd hcst
  refine ⟨hd, hcst.trans ?_⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hm.size
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))) le_rfl) le_rfl

/-- The deterministic lower bound on the sample space of random supports. -/
theorem gDim_lower_sample {n : ℕ} (hk : 4 ≤ k) (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hL : L = scale q r k) (hkL : (k : ℝ)^2 ≤ L) (hqL : Real.exp 1 * (q : ℝ)^2 ≤ L)
    (hx : x ∈ Set.Icc 0 (xi k - 2 * margin k L))
    (w : Fin (count n k L x) → Edge n k)
    (hm : ∃ H, Marked (supports w) k L x H) :
    0 < gDim q r (supports w) ∧ Real.log ((q : ℝ)^n / gDim q r (supports w)) ≤
      rare k L * n * Real.log q +
      (x * n / (k : ℝ)^2 + 1 / L) *
        (∫ t in (0 : ℝ)..1, (shearerA k (t * (x + 2 * margin k L)))^k) +
      4 * (4 * (k : ℝ)) * (1 + k) * boundary k L * n := by
  obtain ⟨H, hm⟩ := hm
  simpa only [Fintype.card_fin] using gDim_lower hk hq hr hL hkL hqL hx
    (fun i => (w i).2) (by simp only [Fintype.card_fin]) hm

end RandomQSAT
