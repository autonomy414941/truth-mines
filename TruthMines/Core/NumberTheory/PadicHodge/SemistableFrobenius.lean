module

public import TruthMines.Core.NumberTheory.PadicHodge.SemistableRepresentation

/-!
# Frobenius on invariant crystalline and semistable periods

The Frobenius maps constructed on the actual period rings descend to genuine
invariant periods by tensoring with the representation. They are semilinear
over the induced Frobenius of the actual crystalline fixed field, and the
relation with monodromy holds on the invariant tensor module.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Ideal WittVector Module
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable (p : ℕ) [Fact p.Prime]

local notation "O" => integers ℂ_[p]
local notation "W♭" => WittVector p (PreTilt O p)
local notation "B⁺" => BDeRhamPlus O p
local notation "B" => BDeRham O p
local notation "A" => BCris p ℂ_[p]
local notation "S" => BSt p

/-- The actual crystalline Frobenius fixes the p-adic scalar field. -/
theorem frobeniusBCris_algebraMap_padic (a : ℚ_[p]) :
    frobeniusBCris p ℂ_[p] (algebraMap ℚ_[p] A a) = algebraMap ℚ_[p] A a := by
  have h : (frobeniusBCris p ℂ_[p]).comp (algebraMap ℚ_[p] A) = algebraMap ℚ_[p] A := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z ↦ ?_)
    have hW : IsHausdorff (span {(p : W♭)}) W♭ :=
      (WittVector.isAdicCompleteIdealSpanP (p := p) (k := PreTilt O p)).toIsHausdorff
    have hf : (WittVector.frobenius (p := p) (R := PreTilt O p)).comp
        (padicIntToWitt p (PreTilt O p)) = padicIntToWitt p (PreTilt O p) :=
      padicInt_ringHom_ext _ _
    change frobeniusBCris p ℂ_[p] (algebraMap ℚ_[p] A (z : ℚ_[p])) =
      algebraMap ℚ_[p] A (z : ℚ_[p])
    have hz : algebraMap ℚ_[p] A (z : ℚ_[p]) = algebraMap (ACris p ℂ_[p]) A
        (wittToACris p ℂ_[p] (padicIntToWitt p (PreTilt O p) z)) := by
      apply Subtype.ext
      change algebraMap B⁺ B (algebraMap ℚ_[p] B⁺ (z : ℚ_[p])) =
        algebraMap B⁺ B (wittToBDeRhamPlus O p (padicIntToWitt p (PreTilt O p) z))
      rw [algebraMap_padicInt_bDeRhamPlus]
    have hfz : WittVector.frobenius (padicIntToWitt p (PreTilt O p) z) =
        padicIntToWitt p (PreTilt O p) z := RingHom.congr_fun hf z
    rw [hz, frobeniusBCris_algebraMap, frobeniusACris_wittToACris, hfz]
  exact RingHom.congr_fun h a

noncomputable def crystallineFrobeniusAlgHom : A →ₐ[ℚ_[p]] A :=
  ⟨frobeniusBCris p ℂ_[p], frobeniusBCris_algebraMap_padic p⟩

noncomputable def semistableFrobeniusAlgHom : S →ₐ[ℚ_[p]] S :=
  ⟨frobeniusBSt p, fun a ↦ by
    change frobeniusBSt p (algebraMap ℚ_[p] S a) = algebraMap ℚ_[p] S a
    rw [IsScalarTower.algebraMap_apply ℚ_[p] A S, frobeniusBSt_algebraMap,
      frobeniusBCris_algebraMap_padic]⟩

variable {p} (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K]

local notation "F₀" => crystallineBase K

theorem exists_frobeniusCrystallineBase (a : F₀) :
    ∃ b : F₀, algebraMap F₀ A b = frobeniusBCris p ℂ_[p] (algebraMap F₀ A a) := by
  apply (isInvariant_bCris K).isInvariant
  intro g
  change (g : GQp p) • frobeniusBCris p ℂ_[p] (algebraMap F₀ A a) =
    frobeniusBCris p ℂ_[p] (algebraMap F₀ A a)
  rw [← frobeniusBCris_smul]
  congr 1
  change g • (algebraMap F₀ A a) = _
  have hs : a • (1 : A) = algebraMap F₀ A a := by rw [Algebra.smul_def, mul_one]
  rw [← hs, smul_comm, smul_one]

/-- Frobenius on the actual crystalline fixed field `K ∩ B_cris`. -/
noncomputable def frobeniusCrystallineBase : F₀ →+* F₀ where
  toFun a := (exists_frobeniusCrystallineBase K a).choose
  map_one' := by
    apply (algebraMap F₀ A).injective
    rw [(exists_frobeniusCrystallineBase K 1).choose_spec, map_one, map_one]
  map_zero' := by
    apply (algebraMap F₀ A).injective
    rw [(exists_frobeniusCrystallineBase K 0).choose_spec, map_zero, map_zero]
  map_add' a b := by
    apply (algebraMap F₀ A).injective
    rw [(exists_frobeniusCrystallineBase K (a+b)).choose_spec, map_add, map_add, map_add,
      (exists_frobeniusCrystallineBase K a).choose_spec, (exists_frobeniusCrystallineBase K b).choose_spec]
  map_mul' a b := by
    apply (algebraMap F₀ A).injective
    rw [(exists_frobeniusCrystallineBase K (a*b)).choose_spec, map_mul, map_mul, map_mul,
      (exists_frobeniusCrystallineBase K a).choose_spec, (exists_frobeniusCrystallineBase K b).choose_spec]

theorem algebraMap_frobeniusCrystallineBase (a : F₀) :
    algebraMap F₀ A (frobeniusCrystallineBase K a) =
      frobeniusBCris p ℂ_[p] (algebraMap F₀ A a) := (exists_frobeniusCrystallineBase K a).choose_spec

/-- Frobenius is a p-adic algebra endomorphism of the crystalline fixed field. -/
noncomputable def frobeniusCrystallineBaseAlgHom : F₀ →ₐ[ℚ_[p]] F₀ :=
  ⟨frobeniusCrystallineBase K, fun a ↦ by
    change frobeniusCrystallineBase K (algebraMap ℚ_[p] F₀ a) = algebraMap ℚ_[p] F₀ a
    apply (algebraMap F₀ A).injective
    rw [algebraMap_frobeniusCrystallineBase K]
    simpa only [← IsScalarTower.algebraMap_apply ℚ_[p] F₀ A] using
      frobeniusBCris_algebraMap_padic p a⟩

/-- Since the base field is a finite extension of the p-adic scalars,
its induced Frobenius is an automorphism. -/
noncomputable def frobeniusCrystallineBaseEquiv : F₀ ≃ₐ[ℚ_[p]] F₀ := by
  let i : F₀ →ₐ[ℚ_[p]] K := IntermediateField.inclusion inf_le_left
  letI : FiniteDimensional ℚ_[p] F₀ := FiniteDimensional.of_injective i.toLinearMap i.injective
  exact AlgEquiv.ofBijective (frobeniusCrystallineBaseAlgHom K) (AlgHom.bijective _)

theorem algebraMap_frobeniusCrystallineBase_bSt (a : F₀) :
    algebraMap F₀ S (frobeniusCrystallineBase K a) = frobeniusBSt p (algebraMap F₀ S a) := by
  rw [IsScalarTower.algebraMap_apply F₀ A S, IsScalarTower.algebraMap_apply F₀ A S,
    algebraMap_frobeniusCrystallineBase K, frobeniusBSt_algebraMap]

section CoefficientMap

variable {E F C G V : Type*} [Field E] [Field F] [CommRing C] [Algebra E F]
  [Algebra E C] [Algebra F C] [IsScalarTower E F C] [Group G] [MulSemiringAction G C]
  [SMulCommClass G E C] [SMulCommClass G F C] [AddCommGroup V] [Module E V]
  (ρ : Representation E G V)
  (f : C →ₐ[E] C) (hf : ∀ (g : G) (a : C), f (g • a) = g • f a)

include hf in
private theorem coefficientMap_equivariant (g : G) (x : C ⊗[E] V) :
    (f.toLinearMap.rTensor V) (periodAction C ρ g x) =
      periodAction C ρ g (f.toLinearMap.rTensor V x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    simp only [periodAction_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hf]
  · intro x y hx hy
    simp only [map_add, hx, hy]

/-- An equivariant coefficient algebra map induces a linear endomorphism of the
invariant periods over the base field. -/
noncomputable def periodCoefficientMap :
    ↥(periodModule F C ρ) →ₗ[E] ↥(periodModule F C ρ) :=
  LinearMap.codRestrict ((periodModule F C ρ).restrictScalars E)
    ((f.toLinearMap.rTensor V).comp ((periodModule F C ρ).restrictScalars E).subtype)
    fun x g ↦ by
      change periodAction C ρ g (f.toLinearMap.rTensor V x.val) = _
      rw [← coefficientMap_equivariant ρ f hf, x.2 g]
      rfl

private theorem coefficientMap_smul (a : C) (x : C ⊗[E] V) :
    f.toLinearMap.rTensor V (a • x) = f a • f.toLinearMap.rTensor V x := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro b v
    simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_mul]
  · intro x y hx hy
    simp only [smul_add, map_add, hx, hy]

theorem periodCoefficientMap_semilinear (σ : F →+* F)
    (hσ : ∀ a, f (algebraMap F C a) = algebraMap F C (σ a))
    (a : F) (x : periodModule F C ρ) :
    periodCoefficientMap (F := F) ρ f hf (a • x) = σ a • periodCoefficientMap (F := F) ρ f hf x := by
  apply Subtype.ext
  change f.toLinearMap.rTensor V (a • (x : C ⊗[E] V)) =
    σ a • f.toLinearMap.rTensor V (x : C ⊗[E] V)
  rw [← algebraMap_smul C a, ← algebraMap_smul C (σ a), coefficientMap_smul, hσ]

end CoefficientMap

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] K.fixingSubgroup V)

noncomputable def crystallineFrobenius :
    ↥(crystallineModule K ρ) →ₗ[ℚ_[p]] ↥(crystallineModule K ρ) :=
  periodCoefficientMap (F := F₀) ρ (crystallineFrobeniusAlgHom p) fun g a ↦ frobeniusBCris_smul (g : GQp p) a

noncomputable def semistableFrobenius :
    ↥(semistableModule K ρ) →ₗ[ℚ_[p]] ↥(semistableModule K ρ) :=
  periodCoefficientMap (F := F₀) ρ (semistableFrobeniusAlgHom p) fun g a ↦ frobeniusBSt_smul p (g : GQp p) a

theorem crystallineFrobenius_semilinear (a : F₀) (x : crystallineModule K ρ) :
    crystallineFrobenius K ρ (a • x) =
      frobeniusCrystallineBase K a • crystallineFrobenius K ρ x :=
  periodCoefficientMap_semilinear ρ _ _ (frobeniusCrystallineBase K)
    (fun a ↦ (algebraMap_frobeniusCrystallineBase K a).symm) a x

theorem semistableFrobenius_semilinear (a : F₀) (x : semistableModule K ρ) :
    semistableFrobenius K ρ (a • x) =
      frobeniusCrystallineBase K a • semistableFrobenius K ρ x :=
  periodCoefficientMap_semilinear ρ _ _ (frobeniusCrystallineBase K)
    (fun a ↦ (algebraMap_frobeniusCrystallineBase_bSt K a).symm) a x

omit [FiniteDimensional ℚ_[p] K] in
private theorem crystallineSemistableTensor_frobenius (x : A ⊗[ℚ_[p]] V) :
    crystallineSemistableTensor K V ((crystallineFrobeniusAlgHom p).toLinearMap.rTensor V x) =
      (semistableFrobeniusAlgHom p).toLinearMap.rTensor V (crystallineSemistableTensor K V x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, crystallineSemistableTensor_tmul]
    change algebraMap A S (frobeniusBCris p ℂ_[p] a) ⊗ₜ v =
      frobeniusBSt p (algebraMap A S a) ⊗ₜ v
    rw [frobeniusBSt_algebraMap]
  · intro x y hx hy
    simp only [map_add, hx, hy]

omit [FiniteDimensional ℚ_[p] K] in
/-- The genuine inclusion of crystalline periods into semistable periods is
Frobenius compatible. -/
theorem crystallineToSemistable_frobenius (x : crystallineModule K ρ) :
    crystallineToSemistable K ρ (crystallineFrobenius K ρ x) =
      semistableFrobenius K ρ (crystallineToSemistable K ρ x) :=
  Subtype.ext (crystallineSemistableTensor_frobenius K x.val)

omit [FiniteDimensional ℚ_[p] K] in
private theorem monodromyTensor_frobenius (x : S ⊗[ℚ_[p]] V) :
    monodromyTensor K V ((semistableFrobeniusAlgHom p).toLinearMap.rTensor V x) =
      (p : ℚ_[p]) • (semistableFrobeniusAlgHom p).toLinearMap.rTensor V (monodromyTensor K V x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      monodromyTensor_tmul, TensorProduct.smul_tmul']
    change monodromyBSt p (frobeniusBSt p a) ⊗ₜ v =
      ((p : ℚ_[p]) • frobeniusBSt p (monodromyBSt p a)) ⊗ₜ v
    rw [monodromyBSt_frobenius, Algebra.smul_def, map_natCast]
  · intro x y hx hy
    simp only [map_add, smul_add, hx, hy]

omit [FiniteDimensional ℚ_[p] K] in
/-- On actual semistable invariant periods, the monodromy and Frobenius satisfy
the defining relation of a crystalline/semistable `(φ,N)`-module. -/
theorem semistableMonodromy_frobenius (x : semistableModule K ρ) :
    semistableMonodromy K ρ (semistableFrobenius K ρ x) =
      (p : ℚ_[p]) • semistableFrobenius K ρ (semistableMonodromy K ρ x) := by
  apply Subtype.ext
  exact monodromyTensor_frobenius K x.val

end TruthMines.Core.NumberTheory.PadicHodge
