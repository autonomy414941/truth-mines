module

public import TruthMines.Results.ProjectiveSplitting.Polynomial

/-!
# All roots split, with exactly one outside the p-adic unit disk
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Polynomial Core.NumberTheory.TotallyPadic Finset
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

lemma image_rootsIn {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
    (p : ℕ) (e c : K) (σ : K →+* L) :
    (rootsIn p e c).image σ = rootsIn p (σ e) (σ c) := by
  rw [rootsIn, ← Multiset.toFinset_map, ← (IsAlgClosed.splits _).roots_map]
  simp [rootsIn,poly]

private lemma outside (e c : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0) :
    ∃ z ∈ rootsIn p (includeInt p e) (includeInt p c),
      1 < ‖z‖ ∧ z ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange := by
  obtain ⟨u,hu,hu'⟩ := projective_lift e 1 c hc 0
  have hn : u ≠ 0 := by
    rintro rfl
    simp [equation,zero_pow hp.out.ne_zero, hp.out.ne_zero] at hu
  have h1 := hu.map (includeInt p)
  rw [map_one] at h1
  have hne : includeInt p u ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_includeInt, norm_ne_zero_iff]
    exact hn
  refine ⟨_,mem_rootsIn.mpr (h1.inv hne),?_,?_⟩
  · rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr hne), norm_includeInt,
      norm_lt_one_iff_residue_zero]
    exact hu'
  · exact (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange.inv_mem
      (show includeInt p u ∈ _ from ⟨(u : ℚ_[p]),rfl⟩)

theorem split (e c : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0) :
    let S := rootsIn p (includeInt p e) (includeInt p c)
    #S = p+1 ∧ (∀ x ∈ S, x ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange) ∧
    ∃ z ∈ S, 1 < ‖z‖ ∧ ∀ x ∈ S, x ≠ z → ‖x‖ ≤ 1 := by
  intro S
  choose t ht ht' using projective_lift 1 e c hc
  let f := fun r ↦ includeInt p (t r)
  have hi : Function.Injective f := by
    intro i j he
    have hij := PadicInt.coe_inj.mp ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
      (show algebraMap ℚ_[p] (PadicAlgCl p) (t i : ℚ_[p]) =
        algebraMap ℚ_[p] (PadicAlgCl p) (t j : ℚ_[p]) from he))
    exact (ht' i).symm.trans ((congrArg _ hij).trans (ht' j))
  obtain ⟨z,hz,hz1,hz'⟩ := outside e c hc
  have hf (x) (hx : x ∈ univ.image f) :
      ‖x‖ ≤ 1 ∧ x ∈ (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp hx
    exact ⟨by simpa only [f, norm_includeInt] using PadicInt.norm_le_one (t r),
      ⟨(t r : ℚ_[p]),rfl⟩⟩
  have hcard : #(insert z (univ.image f)) = p+1 := by
    rw [card_insert_of_notMem (fun hz ↦ hz1.not_ge (hf z hz).1),
      card_image_of_injective _ hi, card_univ, ZMod.card]
  have hs : insert z (univ.image f) = S := by
    apply eq_of_subset_of_card_le
    · refine insert_subset hz ?_
      intro x hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      exact mem_rootsIn.mpr (by simpa only [map_one] using (ht r).map (includeInt p))
    · rw [hcard]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (poly_degree ..))
  refine ⟨hs ▸ hcard,?_,z,hz,hz1,?_⟩
  · intro x hx
    rw [← hs,mem_insert] at hx
    exact hx.elim (fun h ↦ h.symm ▸ hz') (fun h ↦ (hf x h).2)
  · intro x hx hne
    rw [← hs,mem_insert] at hx
    exact (hf x (hx.resolve_left hne)).1

end TruthMines.Results.ProjectiveSplitting
