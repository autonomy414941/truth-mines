/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicCharacter
public import TruthMines.Core.NumberTheory.Automorphic.Spherical.Character

/-! # Satake parameters intrinsically attached to adelic Hilbert representations

The output is the native unordered multiset, and the test uses every
operator of the native convolution algebra. No principal-series realization,
distinctness of roots, restricted tensor product, or finite multiplicity is
assumed. -/

@[expose] public noncomputable section

set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke TruthMines.Core.NumberTheory.Arith

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {n : ℕ}

/-- The native unordered parameter produces the true action of every local
spherical convolution operator on the entire single-place fixed space. -/
def IsAdelicSatakeParameter (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (v : FinPlace K) (a : SatakeParameter (n+1)) : Prop :=
    ∀ t, fixedAction (Hyperspecial (n+1) v)
      (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v)))) t =
      algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v)))
        (Hyperspecial (n+1) v))) (parameterCharacter a (finitePlaceNormalizedSatake n v t))

/-- The minuscule double-coset operators recover the signed coefficients of
the local Euler polynomial on the entire adelic hyperspecial-fixed space. -/
theorem IsAdelicSatakeParameter.minuscule_eulerCoefficient
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} {v : FinPlace K} {a : SatakeParameter (n+1)}
    (ha : IsAdelicSatakeParameter ρ v a) (i : Fin n) :
    fixedAction (Hyperspecial (n+1) v)
      (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v))))
      (cartanOperator v (jumpCartanWeight i)) =
      algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v)))
        (Hyperspecial (n+1) v))) ((satakeNormalizationUnit v i : ℂ) *
          ((-1 : ℂ) ^ (n - i.val) * a.eulerPolynomial.coeff (n - i.val))) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  rw [ha, finitePlaceNormalizedSatake_minuscule, parameterCharacter_ofInducingValues,
    map_smul, evaluateSymmetricLaurent_elementary]
  rfl

/-- The determinant double coset recovers the highest signed Euler coefficient;
together with the elementary operators this gives every degree. -/
theorem IsAdelicSatakeParameter.central_eulerCoefficient
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} {v : FinPlace K} {a : SatakeParameter (n+1)}
    (ha : IsAdelicSatakeParameter ρ v a) :
    fixedAction (Hyperspecial (n+1) v)
      (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v))))
      (cartanOperator v (constantCartanWeight (n+1) 1)) =
      algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v)))
        (Hyperspecial (n+1) v))) ((-1 : ℂ) ^ (n+1) * a.eulerPolynomial.coeff (n+1)) := by
  obtain ⟨α,rfl⟩ := exists_inducing_values (n+1) a
  rw [ha, finitePlaceNormalizedSatake_central, ← elementaryLaurent_top,
    parameterCharacter_ofInducingValues, evaluateSymmetricLaurent_elementary]
  rfl

variable [CompleteSpace E]

/-- At each hyperspecial-unramified finite place of an irreducible unitary
adelic GL representation there exists exactly one unordered Satake parameter;
every spherical Hecke operator acts by its normalized transform at those
eigenvalues. -/
theorem existsUnique_adelicSatakeParameter (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹)
    (hρ : ∀ x : E, x ≠ 0 →
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤)
    (v : FinPlace K) [Nontrivial (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v))] :
    ∃! a : SatakeParameter (n+1), IsAdelicSatakeParameter ρ v a := by
  obtain ⟨χ,hχ,hUnique⟩ := existsUnique_adelicHeckeCharacter ρ hu hρ v
  let e := finitePlaceNormalizedSatake n v
  let ψ := χ.comp e.symm.toAlgHom
  let a := (parameterCharacterEquiv n).symm ψ
  have ha : parameterCharacter a = ψ := (parameterCharacterEquiv n).apply_symm_apply ψ
  refine ⟨a, fun t => ?_, ?_⟩
  · rw [ha]
    simpa only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, AlgEquiv.symm_apply_apply] using hχ t
  · intro b hb
    have he : (parameterCharacter b).comp e.toAlgHom = χ := hUnique _ hb
    apply (parameterCharacterEquiv n).injective
    change parameterCharacter b = parameterCharacter a
    rw [ha]
    apply AlgHom.ext
    intro f
    simpa only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
      DFunLike.congr_fun he (e.symm f)

end TruthMines.Core.NumberTheory.Automorphic.Spherical
