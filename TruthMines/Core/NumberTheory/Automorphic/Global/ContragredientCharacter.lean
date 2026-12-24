/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.ContragredientHecke
public import TruthMines.Core.NumberTheory.Automorphic.Global.IntrinsicSatakeTwist

/-! # Actual spherical character on the smooth contragredient -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open Representation CompactOpenHecke Global TruthMines.Core.NumberTheory.Arith Filter
open scoped BigOperators InnerProductSpace

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

/-- Taking smooth vectors loses none of the fixed vectors for an open
subgroup, even when the original (e.g. Hilbert) action is not smooth. -/
def smoothVectorFixedEquiv (ρ : Representation ℂ G V) (H : Subgroup G) (ho : IsOpen (H:Set G)) :
    invariants ((smoothVectorAction ρ).comp H.subtype) ≃ₗ[ℂ] invariants (ρ.comp H.subtype) where
  toFun x := ⟨x.val.val,fun h => congrArg Subtype.val (x.property h)⟩
  invFun x := ⟨⟨x.val,smooth_of_fixed ρ H ho x.property⟩,fun h => Subtype.ext (x.property h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The smooth restriction leaves the actual finite coset sum unchanged. -/
theorem smoothVectorFixedEquiv_doubleCoset (ρ : Representation ℂ G V)
    (H : Subgroup G) (ho : IsOpen (H:Set G)) (a : G)
    (ha : (doubleCosetSupport H a).Finite) (x : invariants ((smoothVectorAction ρ).comp H.subtype)) :
    smoothVectorFixedEquiv ρ H ho (doubleCosetOperator H a ha (smoothVectorAction ρ) x) =
      doubleCosetOperator H a ha ρ (smoothVectorFixedEquiv ρ H ho x) := by
  apply Subtype.ext
  change ((smoothVectorSpace ρ).subtype (∑ c ∈ ha.toFinset,
      smoothVectorAction ρ (Quotient.out c) x.val)) = _
  rw [map_sum]
  rfl

/-- A scalar character for the inverse double coset on a smooth module gives
the scalar on the **whole** fixed space of its true smooth contragredient. -/
theorem smoothContragredient_doubleCoset_character (ρ : Representation ℂ G V)
    (hρ : IsSmooth ρ) (H : Subgroup G) (ho : IsOpen (H:Set G)) (hc : IsCompact (H:Set G)) (a : G)
    (ha : (doubleCosetSupport H a).Finite) (hi : (doubleCosetSupport H a⁻¹).Finite)
    (hcard : ha.toFinset.card = hi.toFinset.card) (z : ℂ)
    (hz : ∀ x, doubleCosetOperator H a⁻¹ hi ρ x = z • x)
    (ell : invariants ((smoothContragredient ρ).comp H.subtype)) :
    doubleCosetOperator H a ha (smoothContragredient ρ) ell = z • ell := by
  apply (smoothContragredientFixedEquiv ρ hρ H ho hc).injective
  apply LinearMap.ext
  intro x
  change (doubleCosetOperator H a ha (smoothContragredient ρ) ell).val.val x.val =
    z • ell.val.val x.val
  rw [smoothContragredient_doubleCoset_pairing ρ H a ha hi hcard ell x, hz x]
  exact map_smul ell.val.val z x.val

variable {K E : Type*} [Field K] [NumberField K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n : ℕ}

/-- The smooth local module of the given genuine adelic action. -/
abbrev localSmoothModule (ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)) (v : FinPlace K) :=
  smoothVectorAction (underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v))))

/-- The spherical action of the genuine smooth dual of the actual adelic
restriction is given by the Satake character on the inverse double coset,
without choosing a spherical line or a smooth admissibility hypothesis. -/
theorem IsAdelicSatakeParameter.smoothDual_cosetScalar
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)} {v : FinPlace K} {b : SatakeParameter (n+1)}
    (hb : IsAdelicSatakeParameter ρ v b) (g : FinitePlaceGL (n+1) v)
    (ell : invariants ((smoothContragredient (localSmoothModule ρ v)).comp (Hyperspecial (n+1) v).subtype)) :
    doubleCosetOperator (Hyperspecial (n+1) v) g (sphericalCosetSupport_finite v g)
      (smoothContragredient (localSmoothModule ρ v)) ell =
    parameterCharacter b (finitePlaceNormalizedSatake n v (trueDoubleCoset ℂ (Hyperspecial (n+1) v)
      g⁻¹ (sphericalCosetSupport_finite v g⁻¹))) • ell := by
  let H := Hyperspecial (n+1) v
  let τ := underlyingRepresentation (ρ.comp (placeGLEmbed (n+1) (.fin v)))
  have ho : IsOpen (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isOpen (n+1) v
  have hc : IsCompact (H : Set (FinitePlaceGL (n+1) v)) := finitePlaceIntegralSubgroup_isCompact (n+1) v
  apply smoothContragredient_doubleCoset_character (smoothVectorAction τ) (isSmooth_smoothVectorAction τ)
    H ho hc g _ _ (finitePlace_card_inverse_doubleCoset v g) _ _ ell
  intro x
  apply (smoothVectorFixedEquiv τ H ho).injective
  rw [smoothVectorFixedEquiv_doubleCoset τ H ho g⁻¹ (sphericalCosetSupport_finite v g⁻¹) x, map_smul]
  apply Subtype.ext
  exact hb.cosetSum g⁻¹ (smoothVectorFixedEquiv τ H ho x)

/-- Scalar characters on inverse double cosets of a unitary action are
complex conjugate when the two coset counts agree. -/
theorem inverse_scalar_of_unitary {U F : Type*} [Group U] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (τ : U →* (F →L[ℂ] F))
    (hu : ∀ u, (τ u).adjoint = τ u⁻¹) (H : Subgroup U) [Nontrivial (hilbertFixed τ H)]
    (g : U) (hf : ∀ u, (doubleCosetSupport H u).Finite)
    (hc : (hf g).toFinset.card = (hf g⁻¹).toFinset.card) (Z : U → ℂ)
    (hz : ∀ u x, doubleCosetOperator H u (hf u) (underlyingRepresentation τ) x = Z u • x) :
    Z g⁻¹ = star (Z g) := by
  let C (u : U) : hilbertFixed τ H →L[ℂ] hilbertFixed τ H :=
    (hf u).toFinset.card • orbitCompression τ (hilbertFixed τ H) u
  have hC (u : U) : C u = algebraMap ℂ (hilbertFixed τ H →L[ℂ] hilbertFixed τ H) (Z u) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (doubleCosetOperator_eq_card_smul_compression τ hu H u (hf u) x).symm.trans (hz u x)
  have hadj : star (C g) = C g⁻¹ := by
    calc
      _ = (hf g).toFinset.card • star (orbitCompression τ (hilbertFixed τ H) g) :=
        star_nsmul (hf g).toFinset.card (orbitCompression τ (hilbertFixed τ H) g)
      _ = (hf g).toFinset.card • orbitCompression τ (hilbertFixed τ H) g⁻¹ :=
        congrArg ((hf g).toFinset.card • ·) (star_orbitCompression τ hu (hilbertFixed τ H) g)
      _ = C g⁻¹ := congrArg (fun k : ℕ => k • orbitCompression τ (hilbertFixed τ H) g⁻¹) hc
  apply (algebraMap ℂ (hilbertFixed τ H →L[ℂ] hilbertFixed τ H)).injective
  rw [algebraMap_star_comm, ← hC, ← hC, hadj]

/-- For a unitary adelic action the actual inverse double coset has the
complex-conjugate character, because its Hilbert adjoint is the inverse
compressed translate with the same coset count. -/
theorem IsAdelicSatakeParameter.inverse_coset_eq_conj [CompleteSpace E]
    {ρ : AdelicGL (n+1) K →* (E →L[ℂ] E)}
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) {v : FinPlace K} {b : SatakeParameter (n+1)}
    (hb : IsAdelicSatakeParameter ρ v b) (g : FinitePlaceGL (n+1) v) :
    let Z := fun u => parameterCharacter b (finitePlaceNormalizedSatake n v
      (trueDoubleCoset ℂ (Hyperspecial (n+1) v) u (sphericalCosetSupport_finite v u)))
    Z g⁻¹ = star (Z g) := by
  intro Z
  let j := placeGLEmbed (n+1) (.fin v)
  let H := Hyperspecial (n+1) v
  let : Nontrivial (hilbertFixed (ρ.comp j) H) := hb.1
  have hu' (u : FinitePlaceGL (n+1) v) : ((ρ.comp j) u).adjoint = (ρ.comp j) u⁻¹ := by
    simpa only [MonoidHom.comp_apply, map_inv] using hu (j u)
  apply inverse_scalar_of_unitary (ρ.comp j) hu' H g (sphericalCosetSupport_finite v)
    (finitePlace_card_inverse_doubleCoset v g) Z
  intro u x
  apply Subtype.ext
  exact hb.cosetSum u x

end TruthMines.Core.NumberTheory.Automorphic.Spherical
