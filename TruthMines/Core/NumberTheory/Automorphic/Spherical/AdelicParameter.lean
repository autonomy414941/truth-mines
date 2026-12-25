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
spherical convolution operator on the entire **nonzero** single-place fixed space. -/
def IsAdelicSatakeParameter (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E))
    (v : FinPlace K) (a : SatakeParameter (n+1)) : Prop :=
    Nontrivial (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v)) ∧
    ∀ t, fixedAction (Hyperspecial (n+1) v)
      (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v)))) t =
      algebraMap ℂ (Module.End ℂ (hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v)))
        (Hyperspecial (n+1) v))) (parameterCharacter a (finitePlaceNormalizedSatake n v t))

/-- Reading a native spherical character on the operator itself is the same
as reading the finite right-coset sum, on every actual fixed test vector. -/
theorem IsAdelicSatakeParameter.cosetSum
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    {v : FinPlace K} {a : SatakeParameter (n+1)} (ha : IsAdelicSatakeParameter ρ v a)
    (g : FinitePlaceGL (n+1) v)
    (x : hilbertFixed (ρ.comp (placeGLEmbed (n+1) (.fin v))) (Hyperspecial (n+1) v)) :
    (∑ c ∈ (sphericalCosetSupport_finite v g).toFinset,
      ρ (placeGLEmbed (n+1) (.fin v) (Quotient.out c)) x.val) =
      parameterCharacter a (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g))) • x.val := by
  classical
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let F := sphericalCosetSupport_finite v g
  let t := trueDoubleCoset ℂ H g F
  have h := DFunLike.congr_fun (ha.2 t) x
  change fixedAction H (underlyingRepresentation (ρ.comp j)) t x =
    (parameterCharacter a (finitePlaceNormalizedSatake n v t)) • x at h
  rw [show fixedAction H (underlyingRepresentation (ρ.comp j)) t x =
    doubleCosetOperator H g F (underlyingRepresentation (ρ.comp j)) x from
      trueDoubleCoset_acts H g F _ x] at h
  exact congrArg Subtype.val h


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
  rw [ha.2, finitePlaceNormalizedSatake_minuscule, parameterCharacter_ofInducingValues,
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
  rw [ha.2, finitePlaceNormalizedSatake_central, ← elementaryLaurent_top,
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
  refine ⟨a, ⟨inferInstance, fun t => ?_⟩, ?_⟩
  · rw [ha]
    simpa only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, AlgEquiv.symm_apply_apply] using hχ t
  · intro b hb
    have he : (parameterCharacter b).comp e.toAlgHom = χ := hUnique _ hb.2
    apply (parameterCharacterEquiv n).injective
    change parameterCharacter b = parameterCharacter a
    rw [ha]
    apply AlgHom.ext
    intro f
    simpa only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
      DFunLike.congr_fun he (e.symm f)

/-- Calibration without any irreducibility or continuity assumptions to supply:
the trivial complex Hilbert representation at every finite place has a unique
parameter, and its value on each true double coset is the number of right cosets. -/
theorem existsUnique_trivialAdelicSatakeParameter (n : ℕ) (v : FinPlace K) :
    ∃! a : SatakeParameter (n+1), IsAdelicSatakeParameter
      (1 : AdelicGL (n+1) K →* (ℂ →L[ℂ] ℂ)) v a ∧
      ∀ g : FinitePlaceGL (n+1) v,
        parameterCharacter a (finitePlaceNormalizedSatake n v
          (trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g))) =
          ((sphericalCosetSupport_finite v g).toFinset.card : ℂ) := by
  classical
  let ρ : AdelicGL (n+1) K →* (ℂ →L[ℂ] ℂ) := 1
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let W := hilbertFixed (ρ.comp j) H
  let w : W := ⟨1, fun _ => rfl⟩
  let : Nontrivial W := ⟨⟨w, 0, fun hw => one_ne_zero (congrArg Subtype.val hw)⟩⟩
  have hu (g : AdelicGL (n+1) K) : (ρ g).adjoint = ρ g⁻¹ := by
    exact ContinuousLinearMap.adjoint_one
  have hirr (x : ℂ) (hx : x ≠ 0) :
      (Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x)).topologicalClosure = ⊤ := by
    apply top_unique
    intro y _
    apply Submodule.le_topologicalClosure
    have h : x ∈ Submodule.span ℂ (Set.range fun g : AdelicGL (n+1) K => ρ g x) :=
      Submodule.subset_span ⟨1,rfl⟩
    simpa [smul_eq_mul, div_mul_cancel₀ _ hx] using Submodule.smul_mem _ (y / x) h
  obtain ⟨a, ha, unique⟩ := existsUnique_adelicSatakeParameter ρ hu hirr v
  refine ⟨a, ⟨ha, fun g => ?_⟩, fun b hb => unique b hb.1⟩
  let F := sphericalCosetSupport_finite v g
  let t := trueDoubleCoset ℂ H g F
  have h := DFunLike.congr_fun (ha.2 t) w
  change fixedAction H (underlyingRepresentation (ρ.comp j)) t w =
    (parameterCharacter a (finitePlaceNormalizedSatake n v t)) • w at h
  rw [show fixedAction H (underlyingRepresentation (ρ.comp j)) t w =
    doubleCosetOperator H g F (underlyingRepresentation (ρ.comp j)) w from
      trueDoubleCoset_acts H g F _ w] at h
  have hv := congrArg Subtype.val h
  change (∑ c ∈ F.toFinset, (1 : ℂ)) =
    parameterCharacter a (finitePlaceNormalizedSatake n v t) * 1 at hv
  simpa using hv.symm


end TruthMines.Core.NumberTheory.Automorphic.Spherical
