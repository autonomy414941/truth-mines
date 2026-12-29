/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalAction
public import TruthMines.Core.NumberTheory.Automorphic.Global.HeckeDeterminantTwist
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RankOneCharacters
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite

/-! The genuine finite-order determinant twist preserves the Petersson cusp space. -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "H" => MonoidHom.range (rationalNormOneGL n K)
local notation "Q" => normOneAutomorphicQuotient n K

private theorem heckeDetCharacter_norm (η : CFT.Hecke K) (g : AdelicGL n K) :
    ‖(heckeDetCharacter n η g : ℂ)‖=1 :=
  CFT.Hecke.norm_coe_apply η (Idele.unitsEquiv.symm (GeneralLinearGroup.det g))

private theorem heckeDetCharacter_inv_mul (η : CFT.Hecke K) (g : AdelicGL n K) :
    (heckeDetCharacter n η⁻¹ g : ℂ)*(heckeDetCharacter n η g : ℂ)=1 := by
  change (η⁻¹ (Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) : ℂ) *
    (η (Idele.unitsEquiv.symm (GeneralLinearGroup.det g)) : ℂ)=1
  norm_cast
  simp [CFT.Hecke.ne_zero]

/-- The actual determinant character is invariant under rational left translation. -/
theorem heckeDetCharacter_normOne_left (η : CFT.Hecke K)
    (u : H) (g : normOneGL n K) :
    (heckeDetCharacter n η ((u.val*g).val) : ℂ)=(heckeDetCharacter n η g.val : ℂ) := by
  obtain ⟨γ,hγ⟩ := u.property
  change (heckeDetCharacter n η (u.val.val*g.val) : ℂ)=_
  rw [←hγ, map_mul]
  change (↑(heckeDetCharacter n η (rationalGL n K γ)*heckeDetCharacter n η g.val):ℂ)=_
  rw [heckeDetCharacter_rational,one_mul]

/-- The actual rational left quotient carries the determinant character. -/
def quotientHeckeDetCharacter (η : CFT.Hecke K) : Q→ℂ :=
  descend H (fun g : normOneGL n K=> (heckeDetCharacter n η g.val : ℂ))
    (heckeDetCharacter_normOne_left η)

@[simp] theorem quotientHeckeDetCharacter_inverseCoset (η : CFT.Hecke K) (g : normOneGL n K) :
    quotientHeckeDetCharacter (n:=n) η (inverseCoset H g)=(heckeDetCharacter n η g.val : ℂ) :=
  descend_inverseCoset _ _ _ _

theorem continuous_quotientHeckeDetCharacter (η : CFT.Hecke K) :
    Continuous (quotientHeckeDetCharacter (n:=n) η) := by
  apply (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
  have he (g : normOneGL n K) :
      quotientHeckeDetCharacter η (QuotientGroup.mk g)=(heckeDetCharacter n η (g⁻¹ : normOneGL n K).val : ℂ) := by
    simpa only [inverseCoset,inv_inv] using quotientHeckeDetCharacter_inverseCoset η g⁻¹
  exact (((continuous_detChar_val η).comp continuous_subtype_val).comp continuous_inv).congr
    (fun g=>(he g).symm)

@[simp] theorem norm_quotientHeckeDetCharacter (η : CFT.Hecke K) (q : Q) :
    ‖quotientHeckeDetCharacter η q‖=1 := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  rw [quotientHeckeDetCharacter_inverseCoset,heckeDetCharacter_norm]

theorem quotientHeckeDetCharacter_inv_mul (η : CFT.Hecke K) (q : Q) :
    quotientHeckeDetCharacter η⁻¹ q*quotientHeckeDetCharacter η q=1 := by
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  rw [quotientHeckeDetCharacter_inverseCoset,quotientHeckeDetCharacter_inverseCoset,
    heckeDetCharacter_inv_mul]

theorem quotientHeckeDetCharacter_right (η : CFT.Hecke K) (g : normOneGL n K) (q : Q) :
    quotientHeckeDetCharacter η (g⁻¹•q)=(heckeDetCharacter n η g.val : ℂ)*quotientHeckeDetCharacter η q := by
  obtain ⟨x,rfl⟩ := inverseCoset_surj H q
  rw [←inverseCoset_mul,quotientHeckeDetCharacter_inverseCoset,
    quotientHeckeDetCharacter_inverseCoset]
  change (heckeDetCharacter n η (x.val*g.val) : ℂ)=_
  rw [map_mul,Units.val_mul,mul_comm]

theorem descentCusp_heckeDetTwist (η : CFT.Hecke K) (f : cuspidalFunctionSubmodule n K) :
    descentCusp (heckeDetTwist η f)=fun q=>quotientHeckeDetCharacter η q*descentCusp f q := by
  funext q
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  rw [descentCusp_inverseCoset,descentCusp_inverseCoset,quotientHeckeDetCharacter_inverseCoset]
  rfl

variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
local notation "ν" => normOneAutomorphicMeasure n μ
local notation "L" => normOneL2 n μ
local notation "u" => quotientHeckeDetCharacter (n:=n)

/-- The norm-one quotient multiplier preserves L² integrability. -/
theorem memLp_heckeDetMul (η : CFT.Hecke K) {f : Q→ℂ} (hf : MemLp f 2 ν) :
    MemLp (fun q=>u η q*f q) 2 ν :=
  hf.congr_norm ((continuous_quotientHeckeDetCharacter η).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun q=>by rw [norm_mul,norm_quotientHeckeDetCharacter,one_mul])

/-- Actual quotient multiplication on the L² class, whose norm is unchanged. -/
def mulDetLp (η : CFT.Hecke K) (f : L) : L :=
  (memLp_heckeDetMul μ η (Lp.memLp f)).toLp (fun q=>u η q*f q)

private theorem mulDetLp_ae (η : CFT.Hecke K) (f : L) :
    mulDetLp μ η f =ᵐ[ν] fun q=>u η q*f q :=
  (memLp_heckeDetMul μ η (Lp.memLp f)).coeFn_toLp

/-- Multiplication by the actual determinant character is a unitary equivalence
of the norm-one quotient Petersson space. -/
def heckeDetTwistLp (η : CFT.Hecke K) : L ≃ₗᵢ[ℂ] L where
  toFun := mulDetLp μ η
  invFun := mulDetLp μ η⁻¹
  left_inv f := by
    apply Lp.ext
    filter_upwards [mulDetLp_ae μ η⁻¹ (mulDetLp μ η f),mulDetLp_ae μ η f] with q h₁ h₂
    rw [h₁,h₂,←mul_assoc,quotientHeckeDetCharacter_inv_mul,one_mul]
  right_inv f := by
    apply Lp.ext
    filter_upwards [mulDetLp_ae μ η (mulDetLp μ η⁻¹ f),mulDetLp_ae μ η⁻¹ f] with q h₁ h₂
    rw [h₁,h₂,←mul_assoc,mul_comm (u η q),quotientHeckeDetCharacter_inv_mul,one_mul]
  map_add' f h := by
    apply Lp.ext
    filter_upwards [mulDetLp_ae μ η (f+h),mulDetLp_ae μ η f,mulDetLp_ae μ η h,
      Lp.coeFn_add f h,Lp.coeFn_add (mulDetLp μ η f) (mulDetLp μ η h)] with q h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,h₄]
    change u η q * (f q+h q)=mulDetLp μ η f q+mulDetLp μ η h q
    rw [h₂,h₃]
    exact mul_add _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mulDetLp_ae μ η (c•f),mulDetLp_ae μ η f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (mulDetLp μ η f)] with q h₁ h₂ h₃ h₄
    change mulDetLp μ η (c•f) q = (c • mulDetLp μ η f) q
    rw [h₁,h₄,h₃]
    change u η q*(c*f q)=c*(mulDetLp μ η f q)
    rw [h₂]
    exact mul_left_comm _ _ _
  norm_map' f := by
    change ‖mulDetLp μ η f‖=‖f‖
    rw [mulDetLp,Lp.norm_toLp,Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae
      ((continuous_quotientHeckeDetCharacter η).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) (Lp.memLp f).aestronglyMeasurable
      (.of_forall fun q=>by rw [norm_mul,norm_quotientHeckeDetCharacter,one_mul])

theorem heckeDetTwistLp_ae (η : CFT.Hecke K) (f : L) :
    heckeDetTwistLp μ η f =ᵐ[ν] fun q=>u η q*f q :=
  mulDetLp_ae μ η f

/-- The quotient multiplier intertwines actual right translation. -/
theorem normOneRightRegular_heckeDetTwistLp (η : CFT.Hecke K)
    (g : normOneGL n K) (f : L) :
    normOneRightRegular μ g (heckeDetTwistLp μ η f)=
      (heckeDetCharacter n η g.val : ℂ) • heckeDetTwistLp μ η (normOneRightRegular μ g f) := by
  apply Lp.ext
  have hp := (measurePreserving_smul g⁻¹ ν).quasiMeasurePreserving.ae_eq_comp
    (heckeDetTwistLp_ae μ η f)
  filter_upwards [normOneRightRegular_ae μ g (heckeDetTwistLp μ η f),hp,
    heckeDetTwistLp_ae μ η (normOneRightRegular μ g f),normOneRightRegular_ae μ g f,
    Lp.coeFn_smul (heckeDetCharacter n η g.val : ℂ)
      (heckeDetTwistLp μ η (normOneRightRegular μ g f))] with q h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅]
  change (heckeDetTwistLp μ η f) (g⁻¹•q) = (heckeDetCharacter n η g.val : ℂ) *
    (heckeDetTwistLp μ η (normOneRightRegular μ g f)) q
  rw [h₃,h₄]
  change (heckeDetTwistLp μ η f) (g⁻¹•q)=_
  exact h₂.trans (by
    change u η (g⁻¹•q)*f (g⁻¹•q)=_
    rw [quotientHeckeDetCharacter_right,mul_assoc])

theorem heckeDetTwistLp_cuspToL2 (η : CFT.Hecke K) (f : squareIntegrableCusp μ) :
    heckeDetTwistLp μ η (cuspToL2 μ f)=cuspToL2 μ (squareCuspDetTwist η f) := by
  apply Lp.ext
  filter_upwards [heckeDetTwistLp_ae μ η (cuspToL2 μ f),cuspToL2_ae μ f,
    cuspToL2_ae μ (squareCuspDetTwist η f)] with q h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact (congrFun (descentCusp_heckeDetTwist η f.val) q).symm

theorem heckeDetTwistLp_preserves_cusp (η : CFT.Hecke K) {f : L} (hf : f∈cuspHilbert μ) :
    heckeDetTwistLp μ η f∈cuspHilbert μ := by
  have hc : IsClosed ((heckeDetTwistLp μ η) ⁻¹' (cuspHilbert μ : Set L)) :=
    (cuspHilbert μ).isClosed'.preimage (heckeDetTwistLp μ η).continuous
  apply closure_minimal _ hc hf
  rintro x ⟨v,rfl⟩
  rw [Set.mem_preimage,heckeDetTwistLp_cuspToL2]
  exact (Submodule.le_topologicalClosure _) ⟨squareCuspDetTwist η v,rfl⟩

/-- The realization of the determinant twist in the closed genuine cusp space. -/
def heckeDetTwistCusp (η : CFT.Hecke K) : cuspHilbert μ ≃ₗᵢ[ℂ] cuspHilbert μ where
  toFun x := ⟨heckeDetTwistLp μ η x.val,heckeDetTwistLp_preserves_cusp μ η x.property⟩
  invFun x := ⟨heckeDetTwistLp μ η⁻¹ x.val,heckeDetTwistLp_preserves_cusp μ η⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change heckeDetTwistLp μ η⁻¹ (heckeDetTwistLp μ η x.val)=x.val
    exact (heckeDetTwistLp μ η).left_inv x.val
  right_inv x := by
    apply Subtype.ext
    change heckeDetTwistLp μ η (heckeDetTwistLp μ η⁻¹ x.val)=x.val
    exact (heckeDetTwistLp μ η).right_inv x.val
  map_add' x y := Subtype.ext (map_add (heckeDetTwistLp μ η) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (heckeDetTwistLp μ η) c x.val)
  norm_map' x := (heckeDetTwistLp μ η).norm_map x.val

@[simp] theorem heckeDetTwistLp_one (x : L) :
    heckeDetTwistLp μ (1:CFT.Hecke K) x=x := by
  apply Lp.ext
  filter_upwards [heckeDetTwistLp_ae μ (1:CFT.Hecke K) x] with q hq
  obtain ⟨g,rfl⟩ := inverseCoset_surj H q
  rw [hq,quotientHeckeDetCharacter_inverseCoset]
  change ((1:CFT.Hecke K) (Idele.unitsEquiv.symm (GeneralLinearGroup.det g.val)):ℂ)*_=_
  simp

@[simp] theorem heckeDetTwistCusp_one (x : cuspHilbert μ) :
    heckeDetTwistCusp μ (1:CFT.Hecke K) x=x :=
  Subtype.ext (heckeDetTwistLp_one μ x.val)

theorem heckeDetCharacter_splitCenter (η : CFT.Hecke K) (t : ℝ) :
    heckeDetCharacter n η (splitCenter (K:=K) n t)=1 := by
  apply Units.ext
  have hl : IsLocallyConstant (fun s : ℝ=>η (Idele.unitsEquiv.symm
      (GeneralLinearGroup.det (splitCenter (K:=K) n s)))) :=
    η.locallyConstant.comp_continuous (Idele.continuous_unitsEquiv_symm.comp
      (GeneralLinearGroup.continuous_det.comp (continuous_splitCenter n)))
  change (η (Idele.unitsEquiv.symm
    (GeneralLinearGroup.det (splitCenter (K:=K) n t))) : ℂ)=1
  rw [hl.apply_eq_of_preconnectedSpace t 0]
  simp

theorem cuspHilbertAction_heckeDetTwistCusp (η : CFT.Hecke K) (hn : 0<n)
    (χ : Multiplicative ℝ→*Circle) (g : AdelicGL n K) (x : cuspHilbert μ) :
    cuspHilbertAction μ hn χ g (heckeDetTwistCusp μ η x)=
      (heckeDetCharacter n η g : ℂ) • heckeDetTwistCusp μ η (cuspHilbertAction μ hn χ g x) := by
  apply Subtype.ext
  simp only [cuspHilbertAction_apply]
  let c : ℂ := (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g))) : ℂ)
  change c • normOneRightRegular μ (normOneProjection hn g) (heckeDetTwistLp μ η x.val)=
    (heckeDetCharacter n η g : ℂ) •
      heckeDetTwistLp μ η (c • normOneRightRegular μ (normOneProjection hn g) x.val)
  have he : heckeDetCharacter n η (normOneProjection hn g).val=heckeDetCharacter n η g := by
    change heckeDetCharacter n η
      (g * (splitCenter (K:=K) n (Real.log (determinantModulus n K g)))⁻¹)=_
    rw [map_mul,map_inv,heckeDetCharacter_splitCenter,inv_one,mul_one]
  rw [normOneRightRegular_heckeDetTwistLp,he,map_smul,smul_comm]
end TruthMines.Core.NumberTheory.Automorphic.Global

