/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveBundleGeneration
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Integral projective bundle formula

Stacks Project, Lemmas 42.36.1 and 42.36.2.  For any polarized projective
space bundle over a separated finite-type scheme over a field, in every
integer dimension the standard powers of the actual quotient line give
a direct-sum decomposition. The geometric chart hypothesis includes no
properness, flatness, fibre-dimension formula, or Chow decomposition.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
universe u
variable (n : ℕ) (k : Type u) [Field k] {T X : Scheme.{u}} (π : T ⟶ X) (s : X ⟶ Spec (.of k)) (M : T.Modules)

/-- The positive line admits local Cartesian identifications with true
projective space and its true degree-one sheaf. -/
def IsPolarizedBundle : Prop := ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ HasPolarizedChart n k π s M U.ι

set_option backward.isDefEq.respectTransparency false in
theorem IsPolarizedBundle.proper_flat (h : IsPolarizedBundle n k π s M) : IsProper π ∧ Flat π := by
  have H (U : X.Opens) (H : HasPolarizedChart n k π s M U.ι) : IsProper (π ∣_ U) ∧ Flat (π ∣_ U) := by
    obtain ⟨e,he,_⟩ := H.restriction n k π s M U.ι
    have ef : π ∣_ U = (pullbackRestrictIsoRestrict π U).inv ≫ e.hom ≫ overProjection (StandardFlag.Index n) k (U.ι ≫ s) := by
      rw [he]; rfl
    rw [ef]; exact ⟨inferInstance,inferInstance⟩
  constructor
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper)
    intro x; obtain ⟨U,hx,e⟩ := h x; exact ⟨U,hx,(H U e).1⟩
  · apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}))
    intro x; obtain ⟨U,hx,e⟩ := h x; exact ⟨U,hx,(H U e).2⟩

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian T]
  [LocallyOfFiniteType s] [IsSeparated s] (hM : IsRankOneSchemeModule M)

section
variable [IsProper π] [Flat π] (hr : FibersOfPureDimension π n)

/-- The qth intrinsic Chow class on the base contributes to precisely one
output degree in each column of the decomposition. -/
theorem expansion_depends (p : ℤ) (a b : Fin (n+1) → Graded.Family s)
    (h : ∀ j : Fin (n+1), a j (p-(j.val : ℤ)) = b j (p-(j.val : ℤ))) :
    Graded.expansion π s (π ≫ s) rfl hr hM a p = Graded.expansion π s (π ≫ s) rfl hr hM b p := by
  change (∑ j : Fin (n+1), (Graded.cap (π ≫ s) hM)^[n-j.val] (Graded.pull π s (π ≫ s) rfl hr (a j))) p =
    (∑ j : Fin (n+1), (Graded.cap (π ≫ s) hM)^[n-j.val] (Graded.pull π s (π ≫ s) rfl hr (b j))) p
  rw [Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  apply Graded.cap_iterate_depends
  have e : p+((n-j.val : ℕ) : ℤ) = (p-(j.val : ℤ))+n := by omega
  rw [Graded.pull_apply _ _ _ _ _ _ _ e,Graded.pull_apply _ _ _ _ _ _ _ e,h]

/-- Degree-p coefficients are the finite direct sum of CH_(p-j)(X). -/
abbrev BundleCoefficients (p : ℤ) := (j : Fin (n+1)) → ChowGroup (.ofField s) (p-(j.val : ℤ))

/-- Insert each coefficient in its own homogeneous degree. -/
def coefficientFamily (p : ℤ) : BundleCoefficients n k s p →+ (Fin (n+1) → Graded.Family s) where
  toFun a j := Graded.single s (p-(j.val : ℤ)) (a j)
  map_zero' := by funext j; exact map_zero _
  map_add' a b := by funext j; exact map_add _ _ _

/-- Matrix of Chern powers on actual geometrically graded Chow classes. -/
def bundleHom (p : ℤ) : BundleCoefficients n k s p →+ ChowGroup (.ofField (π ≫ s)) p :=
  let F := (Graded.expansion π s (π ≫ s) rfl hr hM).comp (coefficientFamily n k s p)
  { toFun := fun a ↦ F a p
    map_zero' := congrFun (map_zero F) p
    map_add' := fun a b ↦ congrFun (map_add F a b) p }

theorem bundleHom_bijective (h : IsPolarizedBundle n k π s M) (p : ℤ) :
    Function.Bijective (bundleHom n k π s M hM hr p) := by
  classical
  let F := Graded.expansion π s (π ≫ s) rfl hr hM
  let E (a : BundleCoefficients n k s p) (j : Fin (n+1)) := Graded.single s (p-(j.val : ℤ)) (a j)
  have H := familyProjectiveBundle_bijective n k π s hM hr h
  constructor
  · intro a b he
    have ee : F (E a) = F (E b) := by
      funext t
      by_cases ht : t=p
      · subst t; exact he
      · apply expansion_depends n k π s M hM hr t
        intro j
        have hn : t-(j.val : ℤ) ≠ p-(j.val : ℤ) := by omega
        exact (Pi.single_eq_of_ne hn _).trans (Pi.single_eq_of_ne hn _).symm
    have hh := H.1 ee
    funext j
    exact (Pi.single_eq_same _ _).symm.trans ((congrFun (congrFun hh j) _).trans (Pi.single_eq_same _ _))
  · intro z
    obtain ⟨a,ha⟩ := H.2 (Pi.single p z)
    let b : BundleCoefficients n k s p := fun j ↦ a j (p-(j.val : ℤ))
    refine ⟨b,?_⟩
    change F (E b) p = z
    have hb : F (E b) p = F a p := expansion_depends n k π s M hM hr p _ _ (fun j ↦ Pi.single_eq_same _ _)
    exact hb.trans ((congrFun ha p).trans (Pi.single_eq_same _ _))

end

/-- The integral projective bundle formula for a geometric polarized
projective-space bundle. Charts can vary arbitrarily across the base:
the exhibited map has columns c₁(M)^(n-j) π* on CH_(p-j)(X). -/
def projectiveBundleChowEquiv (h : IsPolarizedBundle n k π s M) (p : ℤ) :
    letI : IsProper π := (h.proper_flat n k π s M).1
    BundleCoefficients n k s p ≃+ ChowGroup (.ofField (π ≫ s)) p := by
  letI : IsProper π := (h.proper_flat n k π s M).1
  letI : Flat π := (h.proper_flat n k π s M).2
  let hr := polarized_pureDimension n k π s M h
  exact AddEquiv.ofBijective _ (bundleHom_bijective n k π s M hM hr h p)

end TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
