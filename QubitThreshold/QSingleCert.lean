/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import QubitThreshold.QWindowDefs
public import QubitThreshold.QCertificateBatch

/-!
# Certificates avoiding a set of test sites

In the independent abstract process, remove all masks touching a fixed set
of sites T. If no site of T has a certificate, every existing certificate
survives the removal. Conversely, a mask containing one site of T and
otherwise only certified sites in the reduced process immediately produces
a certificate for a site of T. We can therefore test a whole batch of masks
chosen using only the complementary coordinates.
-/

@[expose] public section
noncomputable section
open QubitThreshold Finset
namespace RandomQSAT.Single

variable {n k j h m : ℕ} {U T R W : Finset (Fin n)} {v : Fin n} {S : Masks n}

/-- Sites of interest having a certificate at height at most j. -/
def marks (U : Finset (Fin n)) (j : ℕ) (S : Masks n) :=
  certSites (absRules S) j ∩ U

/-- Coordinates of the independent bit law which can involve sites of T. -/
def touching (T : Finset (Fin n)) : Masks n :=
  univ.filter fun W => (W ∩ T).Nonempty

/-- Each query asks for a mask containing v ∈ T and otherwise only sites
from a previously certified set R. -/
def queries (T R : Finset (Fin n)) : Masks n :=
  T.biUnion fun v => R.powerset.image (insert v)

theorem queries_subset (T R : Finset (Fin n)) : queries T R ⊆ touching T := by
  intro W hW
  obtain ⟨v, hv, hw⟩ := mem_biUnion.mp hW
  obtain ⟨Z, _, rfl⟩ := mem_image.mp hw
  exact mem_filter.mpr ⟨mem_univ _, v, mem_inter.mpr ⟨mem_insert_self _ _, hv⟩⟩

private theorem restrict_cert (hC : Cert (absRules S) h v W)
    (hh : h ≤ j) (hd : Disjoint T (certSites (absRules S) j)) :
    Cert (absRules (S \ touching T)) h v W := by
  induction h generalizing v W with
  | zero => simp [Cert] at hC
  | succ h ih =>
    have hv : v ∈ certSites (absRules S) j := mem_certSites.mpr ⟨W, hC.height hh⟩
    rw [Cert] at hC ⊢
    obtain ⟨Y, ⟨hWS, hWY⟩, hvW, hchild⟩ := hC
    subst Y
    have hout : W ∉ touching T := by
      intro hhit
      obtain ⟨w, hw⟩ := (mem_filter.mp hhit).2
      obtain ⟨hwW, hwT⟩ := mem_inter.mp hw
      apply disjoint_left.mp hd hwT
      by_cases heq : w = v
      · exact heq.symm ▸ hv
      obtain ⟨Z, _, hwZ⟩ := hchild w hwW heq
      exact mem_certSites.mpr ⟨Z, hwZ.height (by omega)⟩
    refine ⟨W, ⟨mem_sdiff.mpr ⟨hWS, hout⟩, rfl⟩, hvW, ?_⟩
    intro w hw hne
    obtain ⟨Z, hz, hwZ⟩ := hchild w hw hne
    exact ⟨Z, hz, ih hwZ (by omega)⟩

/-- Removal preserves all marks from the previous height if no site of T
is marked by the current height. -/
theorem marks_subset (hT : T ⊆ U) (hd : Disjoint T (marks U (j+1) S)) :
    marks U j S ⊆ marks U j (S \ touching T) := by
  have hd' : Disjoint T (certSites (absRules S) (j+1)) :=
    disjoint_left.mpr fun v hv h => disjoint_left.mp hd hv (mem_inter.mpr ⟨h, hT hv⟩)
  intro v hv
  obtain ⟨hvc, hu⟩ := mem_inter.mp hv
  obtain ⟨W, hW⟩ := mem_certSites.mp hvc
  exact mem_inter.mpr ⟨mem_certSites.mpr ⟨W, restrict_cert hW (Nat.le_succ _) hd'⟩, hu⟩

/-- No test site can be certified in the reduced process. -/
theorem marks_disjoint (U T : Finset (Fin n)) (j : ℕ) (S : Masks n) :
    Disjoint T (marks U j (S \ touching T)) := by
  apply disjoint_left.mpr
  intro v hv h
  obtain ⟨W, hw⟩ := mem_certSites.mp (mem_inter.mp h).1
  obtain ⟨Z, ⟨hW, rfl⟩, hvZ⟩ := hw.used
  exact (mem_sdiff.mp hW).2
    (mem_filter.mpr ⟨mem_univ _, v, mem_inter.mpr ⟨hvZ, hv⟩⟩)

/-- A present queried mask would extend the reduced certificates by one
step. Its label is fresh because it meets T. -/
theorem queries_absent (hT : T ⊆ U) (hd : Disjoint T (marks U (j+1) S)) :
    Disjoint S (queries T (marks U j (S \ touching T))) := by
  apply disjoint_left.mpr
  intro W hW hq
  have hhit := queries_subset _ _ hq
  obtain ⟨v, hv, hw⟩ := mem_biUnion.mp hq
  obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hw
  have hsub : Z ⊆ certSites (absRules (S \ touching T)) j :=
    (mem_powerset.mp hZ).trans inter_subset_left
  have hmono : ∀ i W, absRules (S \ touching T) i W → absRules S i W :=
    fun _ _ h => ⟨(mem_sdiff.mp h.1).1, h.2⟩
  apply disjoint_left.mp hd hv
  refine mem_inter.mpr ⟨mem_certSites.mpr ⟨insert v Z, ?_⟩, hT hv⟩
  refine Cert.of_fresh hmono (fun _ h => (mem_sdiff.mp h.1).2 hhit)
    (show absRules S (insert v Z) (insert v Z) from ⟨hW, rfl⟩) (mem_insert_self _ _) ?_
  intro w hw
  obtain ⟨hne, hw'⟩ := mem_erase.mp hw
  exact hsub ((mem_insert.mp hw').resolve_left hne)

end RandomQSAT.Single
end
