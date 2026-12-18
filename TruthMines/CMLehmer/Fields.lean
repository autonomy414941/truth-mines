module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit

/-!
# The maximal totally real and CM fields

Use an algebraic closure of the rationals. Adjoin the square roots
of −1 to the maximal totally real field to obtain the maximal CM field.
-/

@[expose] public noncomputable section

namespace TruthMines.CMLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Pointwise
open scoped Classical
open scoped ComplexConjugate

variable {x y : A}

/-- Every embedding into the complex numbers takes values in the reals. -/
def totallyReal : Subfield A :=
  ⨅ σ : A →+* ℂ, ((starRingEnd ℂ).comp σ).eqLocusField σ

lemma mem_totallyReal : x ∈ totallyReal ↔ ∀ σ : A →+* ℂ, conj (σ x) = σ x := by
  rw [totallyReal,Subfield.mem_iInf]
  rfl

/-- The maximal CM field, in its description as the maximal totally
real field with i adjoined. -/
def cm : Subfield A := totallyReal ⊔ Subfield.closure {z : A | z^2 = -1}

lemma arch_aut (σ : A →+* ℂ) : ∃ c : Aut, Fixes totallyReal c ∧
    ∀ a : A, σ (c a) = conj (σ a) := by
  let _ := σ.toAlgebra
  let c := (Complex.conjAe.restrictScalars ℚ).restrictNormal A
  have hc (a : A) : σ (c a) = conj (σ a) :=
    (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes A a
  exact ⟨c,fun a ha ↦ σ.injective ((hc a).trans (mem_totallyReal.mp ha _)),hc⟩

private lemma fixes_cm {i : A} (hi : i^2 = -1) {g : Aut}
    (hg : Fixes totallyReal g) (he : g i = i) : Fixes cm g := by
  suffices h : cm ≤ g.toRingHom.eqLocusField (RingHom.id _) from fun _ ha ↦ h ha
  refine sup_le (fun _ ha ↦ hg _ ha) (Subfield.closure_le.mpr ?_)
  intro z hz
  change g z = z
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((show z^2 = -1 from hz).trans hi.symm) with rfl|rfl
  · exact he
  · rw [map_neg,he]

private lemma cover (x : A) :
    ∃ c : Aut, orbit totallyReal x ⊆ orbit cm x ∪ (orbit cm x).image c := by
  let σ : A →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨c,hc,hσ⟩ := arch_aut σ
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (by decide : 0 < 2)
  have hci : c i = -i := by
    have H : (σ i)^2 = Complex.I^2 := by rw [← map_pow,hi,map_neg,map_one,Complex.I_sq]
    apply σ.injective
    rw [hσ,map_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h|h <;> simp [h]
  refine ⟨c,?_⟩
  intro z hz
  obtain ⟨g,hg,rfl⟩ := get_aut hz
  have H : (g i)^2 = i^2 := by rw [← map_pow,hi,map_neg,map_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with h|h
  · exact mem_union_left _ (orbit_of_fixes (fixes_cm hi hg h) _)
  · have hh : Fixes cm (g.trans c.symm) := by
      apply fixes_cm hi
      · intro a ha
        rw [AlgEquiv.trans_apply,hg _ ha,c.symm_apply_eq,hc _ ha]
      · rw [AlgEquiv.trans_apply,c.symm_apply_eq,hci,h]
    exact mem_union_right _ (mem_image.mpr
      ⟨_,orbit_of_fixes hh x,by rw [AlgEquiv.trans_apply,c.apply_symm_apply]⟩)

/-- The union with the inverse orbit is closed under reflection
across the unit circle at every complex embedding. -/
def packet (x : A) := orbit totallyReal x ∪ (orbit totallyReal x)⁻¹

lemma card_bound (x : A) : #(packet x) ≤ 4 * degreeOver cm x := by
  obtain ⟨c,hc⟩ := cover x
  have h := (card_le_card hc).trans (card_union_le _ _)
  rw [card_image_of_injective _ c.injective,card_orbit cm] at h
  have H := card_union_le (orbit totallyReal x) (orbit totallyReal x)⁻¹
  rw [card_inv] at H
  exact H.trans (by omega)

lemma card_pos (x : A) : 0 < #(packet x) :=
  Finset.card_pos.mpr ⟨x,mem_union_left _ (mem_orbit.mpr IsConjRoot.refl)⟩

lemma packet_mem (hy : y ∈ packet x) :
    ∃ g : Aut, y = g x ∨ y = (g x)⁻¹ := by
  rcases mem_union.mp hy with h|h
  · obtain ⟨g,_,hg⟩ := get_aut h
    exact ⟨g,Or.inl hg.symm⟩
  · obtain ⟨z,hz,rfl⟩ := mem_inv.mp h
    obtain ⟨g,_,rfl⟩ := get_aut hz
    exact ⟨g,Or.inr rfl⟩

lemma packet_reflect (σ : A →+* ℂ) (hy : y ∈ packet x) :
    ∃ z ∈ packet x, σ z = (conj (σ y))⁻¹ := by
  obtain ⟨c,hc,hσ⟩ := arch_aut σ
  have hh (a) (ha : a ∈ orbit totallyReal x) : c a ∈ orbit totallyReal x :=
    mem_orbit.mpr ((mem_orbit.mp ha).trans (mem_orbit.mp (orbit_of_fixes hc a)))
  rcases mem_union.mp hy with h|h
  · exact ⟨(c y)⁻¹,mem_union_right _ (mem_inv.mpr ⟨_,hh y h,rfl⟩),by rw [map_inv₀,hσ]⟩
  · obtain ⟨a,ha,rfl⟩ := mem_inv.mp h
    exact ⟨c a,mem_union_left _ (hh a ha),by rw [map_inv₀,map_inv₀,inv_inv,hσ]⟩

end TruthMines.CMLehmer
