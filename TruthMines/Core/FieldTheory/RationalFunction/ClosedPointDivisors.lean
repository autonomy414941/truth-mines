/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RationalFunction.DivisorGalois
public import Mathlib.FieldTheory.Minpoly.ConjRootClass
public import Mathlib.FieldTheory.Galois.Infinite

/-! Finite geometric point divisors, partitioned by the genuine closed
points of the affine line (the native conjugate-root classes). -/

@[expose] public noncomputable section

open Polynomial CategoryTheory Rep
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
attribute [local instance] Classical.propDecidable

namespace TruthMines.Core.FieldTheory.RationalFunction

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Each conjugate-root class is the genuine finite geometric fiber. -/
instance finiteClosedPoint (c : ConjRootClass K L) : Finite c.carrier := by
  rw [← c.rootSet_minpoly_eq_carrier]
  exact (c.minpoly.rootSet_finite L).to_subtype

theorem closedPoint_mk_apply (g : Gal(L/K)) (a : L) :
    ConjRootClass.mk K (g a) = ConjRootClass.mk K a :=
  ConjRootClass.minpoly_injective (minpoly.algEquiv_eq g a)

instance closedPointAction (c : ConjRootClass K L) : MulAction (Gal(L/K)) c.carrier where
  smul g a := ⟨g a.val, by rw [ConjRootClass.mem_carrier, closedPoint_mk_apply]; exact a.prop⟩
  one_smul a := Subtype.ext rfl
  mul_smul g h a := Subtype.ext rfl

/-- The permutation representation on the actual conjugate roots. -/
abbrev closedPointRep (c : ConjRootClass K L) :=
  integralPermutationRep (Gal(L/K)) c.carrier

theorem closedPointRep_apply (c : ConjRootClass K L) (g : Gal(L/K))
    (d : c.carrier →₀ ℤ) (a : c.carrier) :
    (show c.carrier →₀ ℤ from (closedPointRep c).ρ g d) (g • a) = d a :=
  integralPermutationRep_apply g d a

private theorem closedPoint_mapDomain_apply (c : ConjRootClass K L)
    (d : c.carrier →₀ ℤ) (a : L) :
    Finsupp.mapDomain Subtype.val d a =
      if ha : a ∈ c.carrier then d ⟨a,ha⟩ else 0 := by
  classical
  by_cases h : a ∈ c.carrier
  · rw [dite_eq_left h]
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective d ⟨a,h⟩
  · rw [dite_eq_right h]
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨b,_,rfl⟩
    exact h b.prop

/-- Include divisors from one closed point by extension by zero. -/
def closedPointInclusion (c : ConjRootClass K L) : closedPointRep c ⟶ divisorRep K L :=
  Rep.ofHom {
    toLinearMap := Finsupp.lmapDomain ℤ (ULift.{u} ℤ) Subtype.val
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro d
      apply Finsupp.ext
      intro a
      obtain ⟨b,rfl⟩ := g.surjective a
      change Finsupp.mapDomain Subtype.val ((closedPointRep c).ρ g d) (g b) =
        (show L →₀ ℤ from (divisorRep K L).ρ g (Finsupp.mapDomain Subtype.val d)) (g b)
      rw [divisorRep_apply, closedPoint_mapDomain_apply c d b,
        closedPoint_mapDomain_apply c (show c.carrier →₀ ℤ from (closedPointRep c).ρ g d) (g b)]
      classical
      have he : g b ∈ c.carrier ↔ b ∈ c.carrier := by
        simp [ConjRootClass.mem_carrier, closedPoint_mk_apply]
      by_cases h : b ∈ c.carrier
      · rw [dite_eq_left h, dite_eq_left (he.mpr h)]
        exact closedPointRep_apply c g d ⟨b,h⟩
      · rw [dite_eq_right h, dite_eq_right (he.not.mpr h)] }

/-- Project a finite divisor onto one actual closed-point fiber. -/
def closedPointProjection (c : ConjRootClass K L) : divisorRep K L ⟶ closedPointRep c :=
  Rep.ofHom {
    toLinearMap := Finsupp.lsubtypeDomain (R := ULift.{u} ℤ) c.carrier
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro d
      apply Finsupp.ext
      intro a
      obtain ⟨b,rfl⟩ := (MulAction.bijective g).2 a
      change (show L →₀ ℤ from (divisorRep K L).ρ g d) (g b.val) =
        (show c.carrier →₀ ℤ from (closedPointRep c).ρ g
          (Finsupp.subtypeDomain (· ∈ c.carrier) d)) (g • b)
      rw [divisorRep_apply, closedPointRep_apply]
      rfl }

@[simp] theorem closedPointInclusion_projection (c : ConjRootClass K L) :
    closedPointInclusion c ≫ closedPointProjection c = 𝟙 _ := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro d
  apply Finsupp.ext
  intro a
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective d a

theorem closedPointInclusion_projection_ne {c e : ConjRootClass K L} (h : c ≠ e) :
    closedPointInclusion c ≫ closedPointProjection e = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro d
  apply Finsupp.ext
  intro a
  change Finsupp.mapDomain Subtype.val d a.val = 0
  rw [closedPoint_mapDomain_apply c (show c.carrier →₀ ℤ from d) a.val, dite_eq_right]
  intro ha
  exact h ((ConjRootClass.mem_carrier.mp ha).symm.trans (ConjRootClass.mem_carrier.mp a.prop))

/-- An actual finite divisor lies in the sum of the components indexed
by the closed points of its support. -/
theorem closedPoint_finite_sum (d : divisorRep K L) (s : Finset (ConjRootClass K L))
    (hs : ∀ a ∈ (show L →₀ ℤ from d).support, ConjRootClass.mk K a ∈ s) :
    ∑ c ∈ s, (closedPointInclusion c).hom ((closedPointProjection c).hom d) = d := by
  classical
  apply Finsupp.ext
  intro a
  change (∑ c ∈ s, Finsupp.mapDomain Subtype.val
    (Finsupp.subtypeDomain (· ∈ c.carrier) (show L →₀ ℤ from d))) a = _
  change Finsupp.lapply (R := ℤ) a (∑ c ∈ s, Finsupp.mapDomain Subtype.val
    (Finsupp.subtypeDomain (· ∈ c.carrier) (show L →₀ ℤ from d))) = _
  rw [map_sum]
  simp only [Finsupp.lapply_apply]
  simp only [closedPoint_mapDomain_apply, ConjRootClass.mem_carrier]
  by_cases h : ConjRootClass.mk K a ∈ s
  · rw [Finset.sum_eq_single (ConjRootClass.mk K a)]
    · rw [dite_eq_left rfl]; rfl
    · intro c hc hn
      simp [Ne.symm hn]
    · exact fun ha => (ha h).elim
  · have hd : (show L →₀ ℤ from d) a = 0 := by
      by_contra hd
      exact h (hs a (Finsupp.mem_support_iff.mpr hd))
    simp [h,hd]

end TruthMines.Core.FieldTheory.RationalFunction
