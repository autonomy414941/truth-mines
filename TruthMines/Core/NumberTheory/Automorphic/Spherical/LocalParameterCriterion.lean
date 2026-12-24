/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.AdelicParameter

/-! The native Satake predicate for an arbitrary local representation.
It applies to algebraic smooth modules as well as restrictions of bounded
adelic actions, without finite-dimensionality or irreducibility hypotheses. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open CompactOpenHecke TruthMines.Core.NumberTheory.Arith

variable {K V : Type*} [Field K] [NumberField K] {n : ℕ} [AddCommGroup V] [Module ℂ V]

def IsLocalSatakeParameter (v : FinPlace K) (τ : Representation ℂ (FinitePlaceGL (n+1) v) V)
    (a : SatakeParameter (n+1)) : Prop :=
  Nontrivial (sphericalInvariants v τ) ∧ localHeckeAction v τ =
    (Algebra.ofId ℂ _).comp ((parameterCharacter a).comp (finitePlaceNormalizedSatake n v).toAlgHom)

theorem IsLocalSatakeParameter.unique {v : FinPlace K} {τ : Representation ℂ (FinitePlaceGL (n+1) v) V}
    {a b : SatakeParameter (n+1)} (ha : IsLocalSatakeParameter v τ a)
    (hb : IsLocalSatakeParameter v τ b) : a = b := by
  let W := sphericalInvariants v τ
  let : Nontrivial W := ha.1
  apply (parameterCharacterEquiv n).injective
  apply AlgHom.ext
  intro y
  change parameterCharacter a y = parameterCharacter b y
  let t := (finitePlaceNormalizedSatake n v).symm y
  have he := DFunLike.congr_fun (ha.2.symm.trans hb.2) t
  change algebraMap ℂ (Module.End ℂ W) (parameterCharacter a ((finitePlaceNormalizedSatake n v) t)) =
    algebraMap ℂ (Module.End ℂ W) (parameterCharacter b ((finitePlaceNormalizedSatake n v) t)) at he
  exact (algebraMap ℂ (Module.End ℂ W)).injective (by simpa only [t, AlgEquiv.apply_symm_apply] using he)

theorem IsLocalSatakeParameter.cosetAction {v : FinPlace K} {τ : Representation ℂ (FinitePlaceGL (n+1) v) V}
    {a : SatakeParameter (n+1)} (ha : IsLocalSatakeParameter v τ a) (g : FinitePlaceGL (n+1) v)
    (x : sphericalInvariants v τ) :
    doubleCosetOperator (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g) τ x =
      parameterCharacter a (finitePlaceNormalizedSatake n v
        (trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g))) • x := by
  let t := trueDoubleCoset ℂ (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g)
  have h := LinearMap.congr_fun (DFunLike.congr_fun ha.2 t) x
  exact (trueDoubleCoset_acts _ g (sphericalCosetSupport_finite v g) τ x).symm.trans h

theorem adelicSatake_iff_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)) (v : FinPlace K) (a : SatakeParameter (n+1)) :
    IsAdelicSatakeParameter ρ v a ↔
      IsLocalSatakeParameter v (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v)))) a := by
  constructor
  · intro h
    exact ⟨h.1, AlgHom.ext h.2⟩
  · intro h
    exact ⟨h.1, fun t => DFunLike.congr_fun h.2 t⟩

end TruthMines.Core.NumberTheory.Automorphic.Spherical
