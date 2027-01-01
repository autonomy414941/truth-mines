/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionInitialForms

/-! # Coefficients and linear generators of the conormal algebra

Both restriction and evaluation maps used to identify the projective
completion are determined on scalars and the true conormal classes. -/
@[expose] public noncomputable section
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {R : Type u} [CommRing R]

theorem normalMap_base {B T : Type u} [CommRing B] [CommRing T]
    (g : B →+* T) (L : Ideal B) (M : Ideal T) (h : L.map g ≤ M) (b : B) :
    normalMap g L M h (algebraMap B (normalRing L) b) = algebraMap T (normalRing M) (g b) := by
  rw [←specialize_constant,normalMap_specialize,map_constant,specialize_constant]

theorem normalMap_initial {B T : Type u} [CommRing B] [CommRing T]
    (g : B →+* T) (L : Ideal B) (M : Ideal T) (h : L.map g ≤ M) (a : L) :
    normalMap g L M h (normalLinearInitial L a) =
      normalLinearInitial M ⟨g a.val,h (Ideal.mem_map_of_mem g a.property)⟩ := by
  rw [normalLinearInitial_eq,normalMap_monomial,normalLinearInitial_eq]
  rfl

theorem normal_hom_ext {B : Type u} [CommRing B] (I : Ideal R) (g h : normalRing I →+* B)
    (h₀ : ∀ r : R, g (algebraMap R (normalRing I) r) = h (algebraMap R (normalRing I) r))
    (h₁ : ∀ a : I, g (normalLinearInitial I a) = h (normalLinearInitial I a)) : g = h := by
  apply RingHom.ext
  intro v
  obtain ⟨w,rfl⟩ := normalSymmetricPresentation_surjective I v
  let t := (normalSymmetricPresentation I).toRingHom
  change (g.comp t) w = (h.comp t) w
  induction w using SymmetricAlgebra.induction with
  | algebraMap r =>
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ((congrArg g ((normalSymmetricPresentation I).commutes _)).trans (h₀ r)).trans
      (congrArg h ((normalSymmetricPresentation I).commutes _)).symm
  | ι x =>
    obtain ⟨a,rfl⟩ := I.toCotangent_surjective x
    exact ((congrArg g (normalSymmetricPresentation_generator I a)).trans (h₁ a)).trans
      (congrArg h (normalSymmetricPresentation_generator I a)).symm
  | add a b ha hb =>
    exact ((g.comp t).map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans ((h.comp t).map_add a b).symm)
  | mul a b ha hb =>
    exact ((g.comp t).map_mul a b).trans ((congrArg₂ (· * ·) ha hb).trans ((h.comp t).map_mul a b).symm)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
