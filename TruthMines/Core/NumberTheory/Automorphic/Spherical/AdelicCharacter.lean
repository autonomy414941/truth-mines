/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.HilbertCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Satake
public import TruthMines.Core.NumberTheory.Automorphic.Global.RationalLattice

/-! # The intrinsic character at an unramified place of an adelic representation

Restriction of an irreducible adelic representation to a single place need
not remain irreducible. We instead split each actual adelic matrix into its
single-place part and its commuting away part and apply the factor theorem. -/

@[expose] public noncomputable section

set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E] {n : ℕ}

theorem exists_single_place_commuting_factor (v : Place K) (g : AdelicGL n K) :
    ∃ (l : PlaceGL n v) (p : AdelicGL n K), (∀ b, Commute p (placeGLEmbed n v b)) ∧
      g = placeGLEmbed n v l * p := by
  classical
  let l := adelicGLEval n v g
  let p := (placeGLEmbed n v l)⁻¹ * g
  have hp : adelicGLEval n v p = 1 := by simp [p,l]
  refine ⟨l, p, ?_, by simp [p]⟩
  intro b
  change p * placeGLEmbed n v b = placeGLEmbed n v b * p
  apply (adelicGLRestrictedProductEquiv n K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval n w (p * placeGLEmbed n v b) =
    adelicGLEval n w (placeGLEmbed n v b * p)
  by_cases hw : w = v
  · subst w; simp only [map_mul, hp, one_mul, mul_one]
  · simp only [map_mul, adelicGLEval_placeGLEmbed_ne n hw, one_mul, mul_one]

/-- The entire hyperspecial-fixed space of an irreducible unitary adelic
representation carries a single character of the native finite-place algebra.
Local irreducibility, admissibility, a chosen spherical vector, a Satake
parameter, and a restricted tensor decomposition are not hypotheses. -/
theorem existsUnique_adelicHeckeCharacter (ρ : AdelicGL n K →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL n K => ρ g x)).topologicalClosure = ⊤)
    (v : FinPlace K) [Nontrivial (hilbertFixed (ρ.comp (placeGLEmbed n (.fin v))) (Hyperspecial n v))] :
    ∃! χ : LocalHecke n v →ₐ[ℂ] ℂ, ∀ t,
      fixedAction (Hyperspecial n v) (underlyingRepresentation (ρ.comp (placeGLEmbed n (.fin v)))) t =
        algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp (placeGLEmbed n (.fin v))) (Hyperspecial n v)))
          (χ t) :=
  existsUnique_factorHeckeCharacter ρ (placeGLEmbed n (.fin v)) (Hyperspecial n v) hu hρ
    (exists_single_place_commuting_factor (.fin v)) (sphericalCosetSupport_finite v)
    (localHecke_mul_comm v (finitePlace_hasUniformizerCartan n v))

end TruthMines.Core.NumberTheory.Automorphic.Spherical
