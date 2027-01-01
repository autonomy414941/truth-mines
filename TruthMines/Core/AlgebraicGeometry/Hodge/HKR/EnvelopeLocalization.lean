module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EtaleBaseChange
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localizing the two factors of the actual envelope

For a principal localization of the coefficient algebra, its new
envelope is the principal localization of the old envelope at the
product of the two copies of the denominator.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

private theorem tmul_eq_copies_mul (x y : A) :
    (x ⊗ₜ[R] y : Envelope R A) =
      (includeLeft : A →ₐ[R] Envelope R A) x * (includeRight : A →ₐ[R] Envelope R A) y := by
  rw [includeLeft_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul]

/-- The map on enveloping algebras sends the tensor of the two
denominators to a unit if the coefficient denominator is a unit. -/
theorem envelopeMap_tmul_isUnit (s : A) (h : IsUnit (algebraMap A B s)) :
    IsUnit (envelopeMap R A B (s ⊗ₜ[R] s)) := by
  rw [envelopeMap_tmul, tmul_eq_copies_mul]
  exact (h.map (includeLeft : B →ₐ[R] Envelope R B)).mul
    (h.map (includeRight : B →ₐ[R] Envelope R B))

/-- The multiplicative diagonal sending a denominator to the product
of its two copies in the tensor envelope. It is not a ring homomorphism. -/
def envelopeDenominator : A →* Envelope R A where
  toFun a := a ⊗ₜ[R] a
  map_one' := rfl
  map_mul' _ _ := (tmul_mul_tmul ..).symm

set_option backward.isDefEq.respectTransparency false in
/-- Localizing both coefficient factors in the tensor envelope is a
single localization, for any multiplicative system. -/
theorem envelope_isLocalization_submonoid (T : Submonoid A) [IsLocalization T B] :
    letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
    IsLocalization (T.map (envelopeDenominator R A)) (Envelope R B) := by
  let D := Envelope R A
  let E := Envelope R B
  let W := T.map (envelopeDenominator R A)
  let U := Localization W
  let : Algebra D E := envelopeExtension R A B
  let ρ : D →+* U := algebraMap D U
  let f : D →+* E := (envelopeMap R A B).toRingHom
  have hf (w : W) : IsUnit (f w) := by
    obtain ⟨s, hs, he⟩ := w.2
    rw [← he]
    exact envelopeMap_tmul_isUnit R A B s (IsLocalization.map_units B ⟨s, hs⟩)
  let into : U →+* E := IsLocalization.lift hf
  have hInto : into.comp ρ = f := IsLocalization.lift_comp hf
  let left : A →ₐ[R] U := (IsScalarTower.toAlgHom R D U).comp includeLeft
  let right : A →ₐ[R] U := (IsScalarTower.toAlgHom R D U).comp includeRight
  have hprod (a b : A) : ρ (a ⊗ₜ[R] b) = left a * right b := by
    change ρ (a ⊗ₜ[R] b) = ρ ((includeLeft : A →ₐ[R] D) a) *
      ρ ((includeRight : A →ₐ[R] D) b)
    rw [← map_mul, ← tmul_eq_copies_mul]
  have hUnits (s : T) : IsUnit (left s * right s) := hprod s s ▸
    IsLocalization.map_units U (⟨(envelopeDenominator R A) s, ⟨s, s.2, rfl⟩⟩ : W)
  have hL (s : T) : IsUnit (left s) := isUnit_of_dvd_unit ⟨right s, rfl⟩ (hUnits s)
  have hR (s : T) : IsUnit (right s) := isUnit_of_dvd_unit ⟨left s, mul_comm _ _⟩ (hUnits s)
  let l : B →ₐ[R] U := IsLocalization.liftAlgHom hL
  let r : B →ₐ[R] U := IsLocalization.liftAlgHom hR
  let out : E →ₐ[R] U := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  have hOut : out.toRingHom.comp f = ρ := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul a b =>
      change out ((algebraMap A B a) ⊗ₜ[R] (algebraMap A B b)) = ρ (a ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.lift_tmul]
      change IsLocalization.lift hL (algebraMap A B a) *
        IsLocalization.lift hR (algebraMap A B b) = _
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq, hprod]
      rfl
  have hiL : into.comp l.toRingHom =
      (includeLeft : B →ₐ[R] E).toRingHom := by
    apply IsLocalization.ringHom_ext T
    apply RingHom.ext
    intro x
    change into (IsLocalization.lift hL (algebraMap A B x)) =
      (algebraMap A B x ⊗ₜ[R] (1 : B))
    rw [IsLocalization.lift_eq]
    exact (RingHom.congr_fun hInto ((x : A) ⊗ₜ[R] (1 : A))).trans
      (by change envelopeMap R A B (_ ⊗ₜ[R] _) = _; rw [envelopeMap_tmul, map_one])
  have hiR : into.comp r.toRingHom =
      (includeRight : B →ₐ[R] E).toRingHom := by
    apply IsLocalization.ringHom_ext T
    apply RingHom.ext
    intro x
    change into (IsLocalization.lift hR (algebraMap A B x)) =
      ((1 : B) ⊗ₜ[R] algebraMap A B x)
    rw [IsLocalization.lift_eq]
    exact (RingHom.congr_fun hInto ((1 : A) ⊗ₜ[R] x)).trans
      (by change envelopeMap R A B (_ ⊗ₜ[R] _) = _; rw [envelopeMap_tmul, map_one])
  have hInv : into.comp out.toRingHom = RingHom.id E := by
    apply RingHom.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | tmul a b =>
      change into (out (a ⊗ₜ[R] b)) = a ⊗ₜ[R] b
      rw [Algebra.TensorProduct.lift_tmul, map_mul]
      rw [show into (l a) = (includeLeft : B →ₐ[R] E) a from RingHom.congr_fun hiL a,
        show into (r b) = (includeRight : B →ₐ[R] E) b from RingHom.congr_fun hiR b,
        ← tmul_eq_copies_mul]
  have hInv' : out.toRingHom.comp into = RingHom.id U := by
    apply IsLocalization.ringHom_ext W
    rw [RingHom.comp_assoc, hInto, hOut, RingHom.id_comp]
  let e : U ≃ₐ[D] E :=
    { RingEquiv.ofRingHom into out.toRingHom hInv hInv' with
      commutes' := RingHom.congr_fun hInto }
  exact IsLocalization.isLocalization_of_algEquiv W e

/-- Inverting one coefficient localizes the envelope at the product
of its two copies. -/
theorem envelope_isLocalization (s : A) [IsLocalization.Away s B] :
    letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
    IsLocalization.Away (s ⊗ₜ[R] s : Envelope R A) (Envelope R B) := by
  let : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  change IsLocalization (Submonoid.powers ((envelopeDenominator R A) s)) (Envelope R B)
  rw [← Submonoid.map_powers]
  exact envelope_isLocalization_submonoid R A B (Submonoid.powers s)

/-- When the coefficient ring is localized, the new multiplication
ideal is the extension of the old multiplication ideal. -/
theorem envelopeIdeal_map_away (s : A) [IsLocalization.Away s B] :
    Ideal.map (envelopeMap R A B).toRingHom (KaehlerDifferential.ideal R A) =
      KaehlerDifferential.ideal R B := by
  let J := Ideal.map (envelopeMap R A B).toRingHom (KaehlerDifferential.ideal R A)
  apply le_antisymm
  · change J ≤ _
    rw [Ideal.map_le_iff_le_comap]
    intro z hz
    have hh : multiplication R A z = 0 := hz
    change multiplication R B (envelopeMap R A B z) = 0
    rw [show multiplication R B (envelopeMap R A B z) =
      algebraMap A B (multiplication R A z) from
        RingHom.congr_fun (multiplication_comp_envelopeMap R A B) z, hh, map_zero]
  · change _ ≤ J
    rw [← KaehlerDifferential.span_range_eq_ideal]
    apply Ideal.span_le.mpr
    let Q := Envelope R B ⧸ J
    let l : B →+* Q := (Ideal.Quotient.mk J).comp (includeLeft : B →ₐ[R] Envelope R B).toRingHom
    let r : B →+* Q := (Ideal.Quotient.mk J).comp (includeRight : B →ₐ[R] Envelope R B).toRingHom
    have hrl : r = l := by
      apply IsLocalization.ringHom_ext (Submonoid.powers s)
      apply RingHom.ext
      intro a
      change Ideal.Quotient.mk J (1 ⊗ₜ[R] algebraMap A B a) =
        Ideal.Quotient.mk J (algebraMap A B a ⊗ₜ[R] 1)
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have ha := Ideal.mem_map_of_mem (envelopeMap R A B).toRingHom
        (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a)
      change envelopeMap R A B (1 ⊗ₜ[R] a - a ⊗ₜ[R] 1) ∈ J at ha
      simpa only [map_sub, envelopeMap_tmul, map_one] using ha
    rintro _ ⟨b, rfl⟩
    change (1 ⊗ₜ[R] b - b ⊗ₜ[R] 1 : Envelope R B) ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact RingHom.congr_fun hrl b

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
