module

public import TruthMines.Core.NumberTheory.PadicHodge.SemistableRing
public import Mathlib.RingTheory.Flat.Basic

/-!
# The semistable period functor

The genuine semistable ring has the same fixed elements as the crystalline
ring for each finite base field. This follows from the actual transcendence
theorem and the de Rham fixed-field theorem, without assuming the further
identification of that crystalline fixed field with the maximal unramified
subfield. The monodromy exact sequence passes through tensor product and its
kernel on invariant periods is the crystalline period module.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.PadicHodge

open Polynomial Module
open TruthMines.Core.NumberTheory.Arith.Local
open scoped TensorProduct TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "O" => integers ℂ_[p]
local notation "B⁺" => BDeRhamPlus O p
local notation "B" => BDeRham O p
local notation "L" => algebraMap B⁺ B (semistableLog p ℂ_[p])
local notation "A" => BCris p ℂ_[p]
local notation "F" => crystallineFractionField p
local notation "S" => BSt p
local notation "e" => semistablePolynomialEquiv p

/-- The semistable period ring contains the actual p-adic scalars. -/
noncomputable instance algebraPadicBSt : Algebra ℚ_[p] S := (BSt p).algebra'

instance isScalarTower_padic_bCris_bSt : IsScalarTower ℚ_[p] A S :=
  .of_algebraMap_eq fun _ ↦ rfl

instance isScalarTower_padic_bSt_bDeRham : IsScalarTower ℚ_[p] S B :=
  .of_algebraMap_eq fun _ ↦ rfl

instance smulCommClass_gqp_padic_bSt : SMulCommClass (GQp p) ℚ_[p] S where
  smul_comm g a x := Subtype.ext <| by
    change g • ((algebraMap ℚ_[p] B a) * (x : B)) = (algebraMap ℚ_[p] B a) * g • (x : B)
    simpa only [Algebra.smul_def] using smul_comm g a (x : B)

variable (K : IntermediateField ℚ_[p] (Qpbar p))

local notation "F₀" => crystallineBase K

instance isScalarTower_crystallineBase_bCris_bDeRham : IsScalarTower F₀ A B :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The crystalline fixed-field candidate acts on the actual semistable ring,
using the standard Mathlib subalgebra instance. -/
noncomputable instance algebraCrystallineBaseBSt : Algebra F₀ S := (BSt p).algebra'

instance isScalarTower_crystallineBase_bCris_bSt : IsScalarTower F₀ A S :=
  .of_algebraMap_eq fun _ ↦ rfl

instance isScalarTower_padic_crystallineBase_bSt : IsScalarTower ℚ_[p] F₀ S :=
  .of_algebraMap_eq fun a ↦ by
    change algebraMap A S (algebraMap ℚ_[p] A a) =
      algebraMap A S (algebraMap F₀ A (algebraMap ℚ_[p] F₀ a))
    exact congrArg (algebraMap A S) (IsScalarTower.algebraMap_apply ℚ_[p] F₀ A a)

instance smulCommClass_crystallineBase_bSt :
    SMulCommClass K.fixingSubgroup F₀ S where
  smul_comm g a x := Subtype.ext <| by
    let aK : K := ⟨a, a.2.1⟩
    change g • (algebraMap K B aK * (x : B)) = algebraMap K B aK * g • (x : B)
    simpa only [Algebra.smul_def] using smul_comm g aK (x : B)

private theorem isAlgebraic_crystallineFraction_of_padic {x : B}
    (hx : IsIntegral ℚ_[p] x) : IsAlgebraic F x := by
  obtain ⟨Q,hQ,hr⟩ := hx
  let f : ℚ_[p] →+* F := (algebraMap ℚ_[p] B).codRestrict F
    (algebraMap_padic_mem_crystallineFractionField p)
  refine ⟨Q.map f, (hQ.map f).ne_zero, ?_⟩
  have hcomp : (algebraMap F B).comp f = algebraMap ℚ_[p] B := rfl
  rwa [← aeval_eq_aeval_map hcomp]

variable [FiniteDimensional ℚ_[p] K]

/-- A fixed element of the actual semistable ring is crystalline. The key input is
transcendence of every nonconstant polynomial in the actual semistable logarithm. -/
theorem bSt_fixed_mem_bCris (x : S) (hx : ∀ g : K.fixingSubgroup, g • x = x) : (x : B) ∈ A := by
  obtain ⟨a,ha⟩ := (forall_smul_eq_iff_mem_image_algebraicSection K).mp
    (fun g hg ↦ congrArg Subtype.val (hx ⟨g,hg⟩))
  have ha' : algebraMap K B a = (x : B) := ha
  have hInt : IsIntegral ℚ_[p] (x : B) := by
    rw [← ha']
    exact (IsIntegral.of_finite ℚ_[p] a).map (IsScalarTower.toAlgHom ℚ_[p] K B)
  have hAlg := isAlgebraic_crystallineFraction_of_padic hInt
  obtain ⟨P,rfl⟩ := (e).surjective x
  by_cases hdeg : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, semistablePolynomialEquiv_C]
    exact (P.coeff 0).2
  let f := crystallineFractionInclusion p
  have hf : Function.Injective f := fun a b h ↦ Subtype.ext (congrArg (fun a : F ↦ (a : B)) h)
  have htrans : Transcendental F (aeval L (P.map f)) :=
    (transcendental_semistableLog p).aeval _ (by rwa [natDegree_map_eq_of_injective hf])
      (mem_nonZeroDivisors_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
        (fun h ↦ hdeg (by have he : P = 0 := Polynomial.map_injective f hf (by simpa using h); rw [he, natDegree_zero]))))
  have hcomp : (algebraMap F B).comp f = algebraMap A B := rfl
  rw [← aeval_eq_aeval_map hcomp] at htrans
  exact (htrans hAlg).elim

/-- The fixed ring of the actual semistable ring over each finite p-adic base field
is exactly the existing crystalline fixed field. -/
instance isInvariant_bSt : Algebra.IsInvariant F₀ S K.fixingSubgroup where
  isInvariant x hx := by
    let b : A := ⟨(x : B), bSt_fixed_mem_bCris K x hx⟩
    have hb : ∀ g : K.fixingSubgroup, g • b = b := fun g ↦
      Subtype.ext (congrArg (fun z : S ↦ (z : B)) (hx g))
    obtain ⟨a,ha⟩ := (isInvariant_bCris K).isInvariant b hb
    exact ⟨a, Subtype.ext (congrArg (fun z : A ↦ (z : B)) ha)⟩

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] K.fixingSubgroup V)

/-- The actual semistable invariant period module `(B_st ⊗ V)^{G_K}`. -/
noncomputable abbrev semistableModule :
    Submodule F₀ (S ⊗[ℚ_[p]] V) := periodModule F₀ S ρ

/-- Semistability means that the actual semistable comparison map is bijective. -/
abbrev IsSemistable : Prop := IsAdmissible F₀ S ρ

variable [FiniteDimensional ℚ_[p] V]

/-- Every crystalline representation is semistable. -/
theorem IsCrystalline.isSemistable (h : IsCrystalline K ρ) : IsSemistable K ρ :=
  IsAdmissible.of_algebraMap ρ (fun _ _ ↦ rfl) h

/-- Every semistable representation is de Rham. -/
theorem IsSemistable.isDeRham (h : IsSemistable K ρ) : IsDeRham K ρ :=
  IsAdmissible.of_algebraMap ρ (fun _ _ ↦ rfl) h


section TensorMonodromy

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
variable (V) in
/-- The actual inclusion after tensoring with the representation space. -/
noncomputable def crystallineSemistableTensor : (A ⊗[ℚ_[p]] V) →ₗ[F₀] (S ⊗[ℚ_[p]] V) :=
  TensorProduct.AlgebraTensorModule.rTensor ℚ_[p] V
    ((Algebra.linearMap A S).restrictScalars F₀)

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
variable (V) in
/-- The monodromy on the actual semistable tensor product. -/
noncomputable def monodromyTensor : (S ⊗[ℚ_[p]] V) →ₗ[F₀] (S ⊗[ℚ_[p]] V) :=
  TensorProduct.AlgebraTensorModule.rTensor ℚ_[p] V
    ((monodromyBSt p).restrictScalars F₀)

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
@[simp]
theorem crystallineSemistableTensor_tmul (a : A) (v : V) :
    crystallineSemistableTensor K V (a ⊗ₜ v) = algebraMap A S a ⊗ₜ v := rfl

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
@[simp]
theorem monodromyTensor_tmul (a : S) (v : V) :
    monodromyTensor K V (a ⊗ₜ v) = monodromyBSt p a ⊗ₜ v := rfl

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
theorem crystallineSemistableTensor_injective :
    Function.Injective (crystallineSemistableTensor K V) := by
  have hi : Function.Injective (algebraMap A S) := fun a b h ↦
    Subtype.ext (congrArg (fun z : S ↦ (z : B)) h)
  exact Module.Flat.rTensor_preserves_injective_linearMap
    ((Algebra.linearMap A S).restrictScalars ℚ_[p]) hi

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
/-- Flatness over the actual base field transports the original monodromy exact
sequence to every representation space. -/
theorem monodromyTensor_exact :
    Function.Exact (crystallineSemistableTensor K V) (monodromyTensor K V) := by
  have h : Function.Exact ((Algebra.linearMap A S).restrictScalars ℚ_[p])
      ((monodromyBSt p).restrictScalars ℚ_[p]) := monodromyBSt_exact p
  have hex := Module.Flat.rTensor_exact V h
  simpa only [crystallineSemistableTensor, monodromyTensor,
    TensorProduct.AlgebraTensorModule.coe_rTensor, LinearMap.restrictScalars_trans] using hex

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
theorem crystallineSemistableTensor_equivariant (g : K.fixingSubgroup) (x : A ⊗[ℚ_[p]] V) :
    crystallineSemistableTensor K V (periodAction A ρ g x) =
      periodAction S ρ g (crystallineSemistableTensor K V x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    simp only [periodAction_tmul, crystallineSemistableTensor_tmul]
    rfl
  · intro x y hx hy
    simp only [map_add, hx, hy]

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
theorem monodromyTensor_equivariant (g : K.fixingSubgroup) (x : S ⊗[ℚ_[p]] V) :
    monodromyTensor K V (periodAction S ρ g x) =
      periodAction S ρ g (monodromyTensor K V x) := by
  refine TensorProduct.inductionOn x ?_ ?_
  · intro a v
    simp only [periodAction_tmul, monodromyTensor_tmul]
    change monodromyBSt p ((g : GQp p) • a) ⊗ₜ ρ g v =
      ((g : GQp p) • monodromyBSt p a) ⊗ₜ ρ g v
    rw [monodromyBSt_smul]
  · intro x y hx hy
    simp only [map_add, hx, hy]

omit [FiniteDimensional ℚ_[p] V] in
/-- The natural inclusion of actual crystalline invariant periods into semistable periods. -/
noncomputable def crystallineToSemistable : ↥(crystallineModule K ρ) →ₗ[F₀] ↥(semistableModule K ρ) :=
  LinearMap.codRestrict (semistableModule K ρ)
    ((crystallineSemistableTensor K V).comp (crystallineModule K ρ).subtype) fun x g ↦ by
      change periodAction S ρ g (crystallineSemistableTensor K V x) = _
      rw [← crystallineSemistableTensor_equivariant K ρ, x.2 g]
      rfl

omit [FiniteDimensional ℚ_[p] V] in
/-- The monodromy endomorphism of the actual semistable invariant period module. -/
noncomputable def semistableMonodromy : ↥(semistableModule K ρ) →ₗ[F₀] ↥(semistableModule K ρ) :=
  LinearMap.codRestrict (semistableModule K ρ)
    ((monodromyTensor K V).comp (semistableModule K ρ).subtype) fun x g ↦ by
      change periodAction S ρ g (monodromyTensor K V x) = _
      rw [← monodromyTensor_equivariant K ρ, x.2 g]
      rfl

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
theorem crystallineToSemistable_injective : Function.Injective (crystallineToSemistable K ρ) :=
  fun _ _ h ↦ Subtype.ext (crystallineSemistableTensor_injective K
    (congrArg (fun x : semistableModule K ρ ↦ (x : S ⊗[ℚ_[p]] V)) h))

omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V] in
/-- The exact sequence on invariant periods identifies crystalline periods with
the monodromy-zero part of semistable periods. No regularity or comparison
assumptions on the representation are needed. -/
theorem semistableMonodromy_exact :
    Function.Exact (crystallineToSemistable K ρ) (semistableMonodromy K ρ) := by
  intro x
  constructor
  · intro hx
    have hx' : monodromyTensor K V (x : S ⊗[ℚ_[p]] V) = 0 :=
      congrArg (fun x : semistableModule K ρ ↦ (x : S ⊗[ℚ_[p]] V)) hx
    obtain ⟨y,hy⟩ := (monodromyTensor_exact K (V := V) _).mp hx'
    have hyG : y ∈ crystallineModule K ρ := by
      intro g
      apply crystallineSemistableTensor_injective K
      rw [crystallineSemistableTensor_equivariant K ρ, hy, x.2 g]
    exact ⟨⟨y,hyG⟩, Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    exact (monodromyTensor_exact K (V := V)).apply_apply_eq_zero (y : A ⊗[ℚ_[p]] V)

end TensorMonodromy

end TruthMines.Core.NumberTheory.PadicHodge
