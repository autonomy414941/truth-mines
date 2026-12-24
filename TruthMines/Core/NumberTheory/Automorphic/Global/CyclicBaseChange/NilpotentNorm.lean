/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Order.Topology
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Cyclic norms across nilpotent ideals

Actual norm membership lifts across a nilpotent ideal when the extension
degree is invertible in the base. The tensor quotient is the native one,
and the correction is a Henselian principal-unit root.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix Module Algebra Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Order
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
variable (F E T : Type*) [Field F] [Field E] [CommRing T]
  [Algebra F E] [Algebra F T] [FiniteDimensional F E] [IsGalois F E]

private theorem adicComplete_nilpotent {R : Type*} [CommRing R] (I : Ideal R)
    (hI : IsNilpotent I) : IsAdicComplete I R := by
  obtain ⟨n,hn⟩ := hI
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ⟨f n,fun m => ?_⟩ }
  · simpa only [hn,zero_smul,Ideal.zero_eq_bot,Submodule.bot_smul,SModEq.bot] using hx n
  · by_cases h : m ≤ n
    · exact hf h
    specialize hf (Nat.le_of_lt (Nat.lt_of_not_ge h))
    simp only [hn,Ideal.zero_eq_bot,Submodule.bot_smul,SModEq.bot] at hf
    rw [hf]

/-- Lift an invertible-degree power root of a principal unit through any
nilpotent ideal by Mathlib's Henselian simple-root theorem. -/
theorem principalUnit_exists_pow {R : Type*} [CommRing R] (I : Ideal R)
    (hI : IsNilpotent I) (d : ℕ) (hd : d ≠ 0) (hdR : IsUnit (d : R))
    (u : Rˣ) (hu : Ideal.Quotient.mk I u.val = 1) :
    ∃ v : Rˣ, v ^ d = u ∧ Ideal.Quotient.mk I v.val = 1 := by
  let : IsAdicComplete I R := adicComplete_nilpotent I hI
  let f : R[X] := X^d - C u.val
  have hf : f.Monic := monic_X_pow_sub_C _ hd
  have h₀ : f.eval 1 ∈ I := by
    change (X^d-C u.val).eval 1 ∈ I
    rw [eval_sub,eval_pow,eval_X,eval_C,one_pow]
    apply Ideal.Quotient.eq.mp
    simpa only [map_one] using hu.symm
  have hf' : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    change IsUnit (Ideal.Quotient.mk I ((X^d-C u.val).derivative.eval 1))
    rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one]
    exact hdR.map (Ideal.Quotient.mk I)
  obtain ⟨a,ha,hmod⟩ := HenselianRing.is_henselian f hf 1 h₀ hf'
  have ha' : a^d = u.val := by
    simpa [f,Polynomial.IsRoot,sub_eq_zero] using ha
  have hau : IsUnit a := (isUnit_pow_iff hd).mp (ha'.symm ▸ u.isUnit)
  refine ⟨hau.unit,Units.ext ?_,?_⟩
  · simp only [Units.val_pow_eq_pow_val,IsUnit.unit_spec,ha']
  · rw [IsUnit.unit_spec,Ideal.Quotient.eq.mpr hmod,map_one]


variable (I : Ideal T)

omit [FiniteDimensional F E] [IsGalois F E] in
/-- Identify the existing relative-order tensor reduction with the native
commutative quotient tensor equivalence. The latter supplies the
nilpotent unit lifting without creating a second reduction operation. -/
private theorem orderTensorReduction_via_quotient (x : T ⊗[F] E) :
    orderTensorReduction (R:=F) (S:=E) I x =
      (Algebra.TensorProduct.quotientTensorEquiv (R:=F) F E T I).symm
        (Ideal.Quotient.mk (I.map (algebraMap T (T ⊗[F] E))) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t e => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

omit [FiniteDimensional F E] [IsGalois F E] in
theorem rightOrderUnitReduction_nilpotent_surj (hI : IsNilpotent I)
    (b : ((T ⧸ I) ⊗[F] E)ˣ) :
    ∃ a : (T ⊗[F] E)ˣ, rightOrderUnitReduction (R:=F) (S:=E) I a = b := by
  let J := I.map (algebraMap T (T ⊗[F] E))
  let e := Algebra.TensorProduct.quotientTensorEquiv (R:=F) F E T I
  have hJ : IsNilpotent J := by
    obtain ⟨n,hn⟩ := hI
    use n
    simp only [J,← Ideal.map_pow,hn,Ideal.zero_eq_bot,Ideal.map_bot]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (e b.val)
  have hu : IsUnit x := hJ.isUnit_quotient_mk_iff.mp (hx ▸ b.isUnit.map e.toRingHom)
  refine ⟨hu.unit,Units.ext ?_⟩
  change orderTensorReduction (R:=F) (S:=E) I hu.unit.val = b.val
  rw [orderTensorReduction_via_quotient,IsUnit.unit_spec,hx,AlgEquiv.symm_apply_apply]

/-- Norm formation commutes with the existing relative-order unit reduction,
using its established Galois compatibility. -/
theorem norm_rightOrderUnitReduction [DecidableEq Gal(E/F)] (x : (T ⊗[F] E)ˣ) :
    Algebra.norm (T ⧸ I) (rightOrderUnitReduction (R:=F) (S:=E) I x).val =
      Ideal.Quotient.mk I (Algebra.norm T x.val) := by
  apply Algebra.TensorProduct.includeLeft_injective
    (R:=F) (S:=F) (A:=(T ⧸ I)) (algebraMap F E).injective
  change algebraMap (T ⧸ I) ((T ⧸ I) ⊗[F] E)
    (Algebra.norm (T ⧸ I) (rightOrderUnitReduction (R:=F) (S:=E) I x).val) = _
  rw [norm_tensor_eq_prod_galois]
  have h := congrArg (orderTensorReduction (R:=F) (S:=E) I) (norm_tensor_eq_prod_galois F E T x.val)
  have hcomm (σ : Gal(E/F)) :
      orderTensorReduction (R:=F) (S:=E) I (tensorRightAut (A:=T) σ x.val) =
        tensorRightAut (A:=(T ⧸ I)) σ (rightOrderUnitReduction (R:=F) (S:=E) I x).val :=
    congrArg Units.val (rightOrderUnitReduction_frob I σ x)
  simp only [map_prod,hcomm] at h
  change orderTensorReduction (R:=F) (S:=E) I (Algebra.norm T x.val ⊗ₜ[F] (1:E)) = _ at h
  exact h.symm

/-- Actual norm membership lifts across a nilpotent base ideal when the
extension degree is a unit. No choice of a section is required. -/
theorem norm_lift_nilpotent [DecidableEq Gal(E/F)]
    (hI : IsNilpotent I) (hd : IsUnit (Fintype.card Gal(E/F) : T))
    (u : Tˣ)
    (hu : ∃ b : ((T ⧸ I) ⊗[F] E)ˣ,
      Algebra.norm (T ⧸ I) b.val = Ideal.Quotient.mk I u.val) :
    ∃ a : (T ⊗[F] E)ˣ, Algebra.norm T a.val = u.val := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨a,ha⟩ := rightOrderUnitReduction_nilpotent_surj F E T I hI b
  let N := Units.map (Algebra.norm T (S:=T ⊗[F] E)) a
  let z := u * N⁻¹
  have hn : Ideal.Quotient.mk I N.val = Ideal.Quotient.mk I u.val := by
    rw [show N.val = Algebra.norm T a.val from rfl,← norm_rightOrderUnitReduction F E T I]
    exact (congrArg (fun v : ((T ⧸ I) ⊗[F] E)ˣ => Algebra.norm (T ⧸ I) v.val) ha).trans hb
  have hz : Ideal.Quotient.mk I z.val = 1 := by
    let q := Units.map (Ideal.Quotient.mk I).toMonoidHom
    have he : q N = q u := Units.ext hn
    have hh : q z = 1 := by dsimp only [z]; rw [map_mul,map_inv,he,mul_inv_cancel]
    exact congrArg Units.val hh
  obtain ⟨v,hv,_⟩ := principalUnit_exists_pow I hI (Fintype.card Gal(E/F))
    (Fintype.card_ne_zero) hd z hz
  let c := Units.map (algebraMap T (T ⊗[F] E)).toMonoidHom v
  refine ⟨a*c,?_⟩
  change Algebra.norm T (a.val * algebraMap T (T ⊗[F] E) v.val) = u.val
  rw [map_mul,Algebra.norm_algebraMap_of_basis
    (Algebra.TensorProduct.basis T (IsGalois.normalBasis F E)),← Units.val_pow_eq_pow_val,hv]
  change N.val * z.val = u.val
  exact congrArg Units.val (by simp [z] : N * z = u)
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm
