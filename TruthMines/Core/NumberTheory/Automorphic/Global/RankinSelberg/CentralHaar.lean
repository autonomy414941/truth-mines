/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.NormOne
public import TruthMines.Core.NumberTheory.Automorphic.Global.AdelicUnimodular
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.IdelicCover
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullGroupCutoff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Group

/-! # Haar transport in the true split-central real log coordinates -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.Automorphic.Global

section ProductLine

variable {A G : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A] [T2Space A] [LocallyCompactSpace A]
  [SecondCountableTopology A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]

/-- Transport of Haar in actual direct-product coordinates with an
additive real coordinate. -/
theorem map_prod_realLine_isHaar (e : A×ℝ ≃ₜ G)
    (hmul : ∀ a b : A,∀ s t : ℝ, e (a,s)*e (b,t)=e (a*b,s+t))
    (μ : Measure A) [μ.IsHaarMeasure] :
    ((μ.prod volume).map e).IsHaarMeasure := by
  let V := μ.prod (volume : Measure ℝ)
  let ν := V.map e
  have hf : IsFiniteMeasureOnCompacts ν := IsFiniteMeasureOnCompacts.map V e
  have hn : IsOpenPosMeasure ν := by
    constructor
    intro U hU hnU
    rw [show ν U=V (e ⁻¹' U) from Measure.map_apply e.continuous.measurable hU.measurableSet]
    exact (hU.preimage e.continuous).measure_ne_zero V (hnU.preimage e.surjective)
  have hL : IsMulLeftInvariant ν := by
    constructor
    intro g
    let p := e.symm g
    let F (q : A×ℝ) : A×ℝ := (p.1*q.1,p.2+q.2)
    have hF : MeasurePreserving F V V :=
      (measurePreserving_mul_left μ p.1).prod (measurePreserving_add_left volume p.2)
    have hcomp : (g * ·) ∘ e = e ∘ F := by
      funext q
      change g*e (q.1,q.2)=e (p.1*q.1,p.2+q.2)
      rw [show g=e (p.1,p.2) from (e.apply_symm_apply g).symm,hmul]
    change (V.map e).map (g * ·)=_
    rw [Measure.map_map (measurable_const_mul g) e.continuous.measurable,hcomp,
      ←Measure.map_map e.continuous.measurable hF.measurable,hF.map_eq]
  exact { toIsFiniteMeasureOnCompacts := hf
          toIsOpenPosMeasure := hn
          toIsMulLeftInvariant := hL }

end ProductLine

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem normOneCenterHomeomorph_symm_mul (hn : 0<n)
    (a b : normOneGL n K) (s t : ℝ) :
    (normOneCenterHomeomorph hn).symm (a,s) *
      (normOneCenterHomeomorph hn).symm (b,t)=
      (normOneCenterHomeomorph hn).symm (a*b,s+t) := by
  change (a.val*splitCenter n s)*(b.val*splitCenter n t)=
    (a*b).val*splitCenter n (s+t)
  rw [Subgroup.coe_mul,splitCenter_add]
  calc _ = a.val*(splitCenter n s*b.val)*splitCenter n t := by group
       _ = _ := by rw [splitCenter_central]; group

/-- The full adelic Haar whose norm-one Haar is the specified measure and
whose split central logarithmic coordinate is Lebesgue measure. -/
def normOneCenterHaar (hn : 0<n) (μ : Measure (normOneGL n K)) :
    Measure (AdelicGL n K) :=
  (μ.prod (volume : Measure ℝ)).map (normOneCenterHomeomorph hn).symm

theorem normOneCenterHaar_isHaar (hn : 0<n) (μ : Measure (normOneGL n K))
    [μ.IsHaarMeasure] : (normOneCenterHaar hn μ).IsHaarMeasure :=
  map_prod_realLine_isHaar (normOneCenterHomeomorph hn).symm
    (normOneCenterHomeomorph_symm_mul hn) μ

theorem measurePreserving_normOneCenterHomeomorph_symm (hn : 0<n)
    (μ : Measure (normOneGL n K)) :
    MeasurePreserving (normOneCenterHomeomorph hn).symm
      (μ.prod (volume : Measure ℝ)) (normOneCenterHaar hn μ) :=
  ⟨(normOneCenterHomeomorph hn).symm.continuous.measurable,rfl⟩

theorem normOneCenterHaar_scale (hn : 0<n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (ν : Measure (AdelicGL n K)) [ν.IsHaarMeasure] :
    ∃ c : NNReal, 0<c ∧ ν=c • normOneCenterHaar hn μ := by
  letI : (normOneCenterHaar hn μ).IsHaarMeasure :=
    normOneCenterHaar_isHaar hn μ
  exact ⟨haarScalarFactor ν (normOneCenterHaar hn μ),
    haarScalarFactor_pos_of_isHaarMeasure _ _,isMulLeftInvariant_eq_smul _ _⟩

/-- The norm-one part of an actual idele, with respect to the
same diagonal archimedean logarithmic splitting. -/
def ideleNormOnePart (t : Idele K) : IdeleNormOne K :=
  ⟨t*(moduleCenter K (Real.log (Idele.moduleCharacter t)))⁻¹,by
    change Idele.moduleCharacter _=1
    rw [map_mul,map_inv,moduleCenter_module,Real.exp_log (Idele.moduleCharacter_pos t),
      mul_inv_cancel₀ (Idele.moduleCharacter_pos t).ne']⟩

/-- The actual center decomposition of ideles, not of a quotient or a
replacement product. Its second coordinate is the logarithm of the module. -/
def ideleCenterHomeomorph (K : Type*) [Field K] [NumberField K] :
    Idele K ≃ₜ (IdeleNormOne K×ℝ) where
  toFun t := (ideleNormOnePart t,Real.log (Idele.moduleCharacter t))
  invFun p := p.1.val*moduleCenter K p.2
  left_inv t := by simp [ideleNormOnePart]
  right_inv p := by
    rcases p with ⟨t,s⟩
    have h : Idele.moduleCharacter (t.val*moduleCenter K s)=Real.exp s := by
      rw [map_mul,show Idele.moduleCharacter t.val=1 from t.property,
        moduleCenter_module,one_mul]
    apply Prod.ext
    · apply Subtype.ext
      change t.val*moduleCenter K s*(moduleCenter K
        (Real.log (Idele.moduleCharacter _)))⁻¹=_
      rw [h,Real.log_exp,mul_inv_cancel_right]
    · change Real.log (Idele.moduleCharacter _)=s
      rw [h,Real.log_exp]
  continuous_toFun := by
    have hlog : Continuous (fun t : Idele K => Real.log (Idele.moduleCharacter t)) :=
      (Idele.continuous_moduleCharacter (K:=K)).log (fun t=>(Idele.moduleCharacter_pos t).ne')
    have hpart : Continuous (ideleNormOnePart (K:=K)) :=
      (continuous_id.mul ((continuous_moduleCenter.comp hlog).inv)).subtype_mk _
    exact hpart.prodMk hlog
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_moduleCenter.comp continuous_snd)

theorem ideleCenterHomeomorph_symm_mul (a b : IdeleNormOne K) (s t : ℝ) :
    (ideleCenterHomeomorph K).symm (a,s)*(ideleCenterHomeomorph K).symm (b,t)=
      (ideleCenterHomeomorph K).symm (a*b,s+t) := by
  change (a.val*moduleCenter K s)*(b.val*moduleCenter K t)=
    (a*b).val*moduleCenter K (s+t)
  rw [Subgroup.coe_mul,moduleCenter_add]
  ac_rfl

def ideleCenterHaar (μ : Measure (IdeleNormOne K)) : Measure (Idele K) :=
  (μ.prod (volume : Measure ℝ)).map (ideleCenterHomeomorph K).symm

theorem ideleCenterHaar_isHaar (μ : Measure (IdeleNormOne K)) [μ.IsHaarMeasure] :
    (ideleCenterHaar μ).IsHaarMeasure := by
  letI : LocallyCompactSpace (IdeleNormOne K) :=
    (isClosed_ideleNormOne K).isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : SecondCountableTopology (IdeleNormOne K) :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing
      (Subtype.val : IdeleNormOne K → Idele K)).secondCountableTopology
  exact map_prod_realLine_isHaar (ideleCenterHomeomorph K).symm
    ideleCenterHomeomorph_symm_mul μ

theorem ideleCenterHaar_scale (μ : Measure (IdeleNormOne K)) [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0<c ∧ Idele.dmul K=c • ideleCenterHaar μ := by
  letI : (ideleCenterHaar μ).IsHaarMeasure := ideleCenterHaar_isHaar μ
  exact ⟨haarScalarFactor (Idele.dmul K) (ideleCenterHaar μ),
    haarScalarFactor_pos_of_isHaarMeasure _ _,isMulLeftInvariant_eq_smul _ _⟩

local instance : LocallyCompactSpace (IdeleNormOne K) :=
  (isClosed_ideleNormOne K).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance : SecondCountableTopology (IdeleNormOne K) :=
  (Topology.IsInducing.subtypeVal : Topology.IsInducing
    (Subtype.val : IdeleNormOne K → Idele K)).secondCountableTopology

/-- A positive, finite-mass exact domain for the actual norm-one ideles
modulo principal ideles. -/
theorem exists_finite_ideleNormOneDomain (μ : Measure (IdeleNormOne K))
    [μ.IsHaarMeasure] :
    ∃ D : Set (IdeleNormOne K), MeasurableSet D ∧ μ D<∞ ∧ μ D≠0 ∧
      ∀ x : IdeleNormOne K,∃! u : principalNormOne K,u.val*x∈D := by
  obtain ⟨C,hC,hcover⟩ := exists_compact_cov_ideleNormOne K
  have hcov (x : IdeleNormOne K) : ∃ u : principalNormOne K,u.val*x∈C := by
    obtain ⟨a,ha,hx⟩ := hcover x
    let u : principalNormOne K := ⟨(a⁻¹*x)⁻¹,(principalNormOne K).inv_mem hx⟩
    have he : u.val*x=a := by
      dsimp only [u]
      rw [_root_.mul_inv_rev,inv_inv]
      rw [mul_comm x⁻¹ a, mul_assoc,inv_mul_cancel,mul_one]
    exact ⟨u,he ▸ ha⟩
  obtain ⟨D,hDC,hD,hDu⟩ := Thesis.tile (principalNormOne K) C hC.measurableSet hcov
  have hFD : IsFundamentalDomain (principalNormOne K) D μ :=
    IsFundamentalDomain.mk' hD.nullMeasurableSet hDu
  have hμ0 : μ≠0 := by
    intro he
    have hne := isOpen_univ.measure_ne_zero μ (Set.univ_nonempty : (univ : Set (IdeleNormOne K)).Nonempty)
    simp [he] at hne
  letI : Countable (principalNormOne K) := countable_of_Lindelof_of_discrete
  exact ⟨D,hD,lt_of_le_of_lt (measure_mono hDC) hC.measure_lt_top,
    hFD.measure_ne_zero hμ0,hDu⟩

/-- The product of a genuine norm-one exact domain and the whole real
module direction is an exact principal idele domain. -/
theorem ideleCenter_exactDomain {D : Set (IdeleNormOne K)} (hD : MeasurableSet D)
    (hDu : ∀ x : IdeleNormOne K,∃! u : principalNormOne K,u.val*x∈D) :
    let T := (ideleCenterHomeomorph K) ⁻¹' (D×ˢ (univ : Set ℝ))
    MeasurableSet T ∧ ∀ t : Idele K,∃! a : (Idele.diag (K:=K)).range,a.val*t∈T := by
  let T := (ideleCenterHomeomorph K) ⁻¹' (D×ˢ (univ : Set ℝ))
  refine ⟨(hD.prod MeasurableSet.univ).preimage
    (ideleCenterHomeomorph K).continuous.measurable,?_⟩
  intro t
  have hp (r : Kˣ) : ideleNormOnePart (Idele.diag r*t)=diagNormOne K r*ideleNormOnePart t := by
    apply Subtype.ext
    change Idele.diag r*t*(moduleCenter K (Real.log (Idele.moduleCharacter (Idele.diag r*t))))⁻¹=
      Idele.diag r*(t*(moduleCenter K (Real.log (Idele.moduleCharacter t)))⁻¹)
    rw [map_mul,Idele.moduleCharacter_diag,one_mul,mul_assoc]
  have hm (r : Kˣ) : Idele.diag r*t∈T ↔ diagNormOne K r*ideleNormOnePart t∈D := by
    change ((ideleCenterHomeomorph K) (Idele.diag r*t))∈D×ˢ univ ↔ _
    simp only [Set.mem_prod,Set.mem_univ,and_true]
    change ideleNormOnePart (Idele.diag r*t)∈D ↔ _
    rw [hp]
  obtain ⟨u,hu,hunique⟩ := hDu (ideleNormOnePart t)
  obtain ⟨r,hr⟩ := u.property
  let a : (Idele.diag (K:=K)).range := ⟨Idele.diag r,⟨r,rfl⟩⟩
  have ha : a.val*t∈T := (hm r).mpr (hr.symm ▸ hu)
  refine ⟨a,ha,?_⟩
  intro b hb
  obtain ⟨q,hq⟩ := b.property
  let z : principalNormOne K := ⟨diagNormOne K q,⟨q,rfl⟩⟩
  have hz : z.val*ideleNormOnePart t∈D := (hm q).mp (hq.symm ▸ hb)
  have he : z=u := hunique z hz
  apply Subtype.ext
  exact hq.symm.trans ((congrArg (fun a : principalNormOne K=>a.val.val) he).trans
    (congrArg Subtype.val hr).symm)

/-- The logarithm of the idelic module carries the actual idele class
measure to a positive finite constant times Lebesgue measure. This uses
the compact norm-one class group and the exact fundamental domain,
rather than an assumed measure on the central direction. -/
theorem exists_ideleClassSlice_logMap (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ≥0∞, C≠0 ∧ C<∞ ∧
      (Idele.classSlice K).map (fun t=>Real.log (Idele.moduleCharacter t)) =
        C • (volume : Measure ℝ) := by
  let μ : Measure (IdeleNormOne K) := Measure.haar
  letI : μ.IsHaarMeasure := by unfold μ; infer_instance
  obtain ⟨c,hc,hscale⟩ := ideleCenterHaar_scale μ
  obtain ⟨D,hD,hDf,hD0,hDu⟩ := exists_finite_ideleNormOneDomain μ
  let e := ideleCenterHomeomorph K
  let T := e ⁻¹' (D×ˢ (univ : Set ℝ))
  obtain ⟨hT,hTu⟩ := ideleCenter_exactDomain hD hDu
  have hFD : IsFundamentalDomain (Idele.diag (K:=K)).range T (Idele.dmul K) :=
    IsFundamentalDomain.mk' hT.nullMeasurableSet hTu
  let C : ℝ≥0∞ := (c:ℝ≥0∞)*μ D
  refine ⟨C, mul_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne') hD0,
    ENNReal.mul_lt_top ENNReal.coe_lt_top hDf,?_⟩
  let L (t : Idele K) := Real.log (Idele.moduleCharacter t)
  have hL : Measurable L := ((Idele.continuous_moduleCharacter (K:=K)).log
    (fun t=>(Idele.moduleCharacter_pos t).ne')).measurable
  apply Measure.ext
  intro B hB
  have hpre := hL hB
  have hinv (a : (Idele.diag (K:=K)).range) :
      (fun x : Idele K => a • x) ⁻¹' (L ⁻¹' B)=L ⁻¹' B := by
    have hLmul (x : Idele K) : L (a.val*x)=L x := by
      obtain ⟨r,hr⟩ := a.property
      dsimp only [L]
      rw [←hr,map_mul,Idele.moduleCharacter_diag,one_mul]
    ext x
    change L (a.val*x)∈B ↔ L x∈B
    rw [hLmul]
  have hpreT : e.symm ⁻¹' (L ⁻¹' B ∩ T)=D×ˢ B := by
    ext p
    have he : Real.log (Idele.moduleCharacter (e.symm p))=p.2 := by
      change Real.log (Idele.moduleCharacter (p.1.val*moduleCenter K p.2))=_
      rw [map_mul,show Idele.moduleCharacter p.1.val=1 from p.1.property,
        moduleCenter_module,one_mul,Real.log_exp]
    change L (e.symm p)∈B ∧ e (e.symm p)∈D×ˢ univ ↔ p∈D×ˢ B
    rw [e.apply_symm_apply,show L (e.symm p)=p.2 from he]
    simp [Set.mem_prod,and_comm]
  calc
    _ = Idele.dmul K (L ⁻¹' B ∩ Idele.fund K) := by
      rw [Measure.map_apply hL hB,Idele.classSlice,Measure.restrict_apply hpre]
    _ = Idele.dmul K (L ⁻¹' B ∩ T) :=
      (Idele.domain K).measure_set_eq hFD hpre hinv
    _ = C * volume B := by
      rw [hscale,Measure.smul_apply,ideleCenterHaar,
        Measure.map_apply e.symm.continuous.measurable (hpre.inter hT),hpreT,Measure.prod_prod]
      simp [C,mul_assoc,ENNReal.smul_def]
    _ = _ := by rw [Measure.smul_apply,smul_eq_mul]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
