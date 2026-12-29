/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnParseval
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient
import Mathlib.Tactic.Group
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.CuspidalModel

/-! # Actual partial Whittaker period covariance, continuity and radical Haar transport. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set NumberField _root_.MeasureTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

/-- The same right-Haar transport as for the full Whittaker coefficient,
but on the actual retained radical. -/
theorem radicalPeriod_left_radical (p : Pattern n)
    (χ : p.grp (Adele K)→*ℂˣ)
    (hχ : ∀ u∈PatternUnipotent.rationalSubgroup p K,χ u=1)
    {φ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (u₀ : p.grp (Adele K)) (g : AdelicGL n K) :
    radicalPeriod p χ φ (u₀.val*g)=(χ u₀).val*radicalPeriod p χ φ g := by
  let F := fun u : p.grp (Adele K)=>φ (u.val*g)*((χ u)⁻¹ : ℂˣ).val
  have hF : ∀ (γ : PatternUnipotent.rationalSubgroup p K) (u : p.grp (Adele K)),
      F (γ • u)=F u := by
    rintro ⟨_,⟨γ,rfl⟩⟩ u
    change φ (((PatternUnipotent.embedRational p K γ).val*u.val)*g)*
      ((χ (PatternUnipotent.embedRational p K γ*u))⁻¹ : ℂˣ).val=_
    rw [map_mul,_root_.mul_inv_rev,hχ _ ⟨γ,rfl⟩,inv_one,mul_one]
    change φ ((rationalGL n K γ.val*u.val)*g)*_=_
    rw [mul_assoc,hφ]
  have he (u : p.grp (Adele K)) :
      φ (u.val*(u₀.val*g))*((χ u)⁻¹ : ℂˣ).val=(χ u₀).val*F (u*u₀) := by
    dsimp only [F]
    have hk : (χ u₀)*(χ (u*u₀))⁻¹=(χ u)⁻¹ := by
      rw [map_mul,_root_.mul_inv_rev,mul_inv_cancel_left]
    rw [←mul_assoc,show u.val*u₀.val=(u*u₀).val from rfl,←congrArg Units.val hk]
    change _ * ((χ u₀).val*((χ (u*u₀))⁻¹ : ℂˣ).val)=_
    ring
  unfold radicalPeriod
  simp_rw [he]
  rw [integral_const_mul,
    PatternUnipotent.setIntegral_mul_right_fundamentalDomain p F hF u₀]

theorem columnWhittakerPeriod_left_radical (r : ℕ)
    {φ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (u : (afterColumns n r).grp (Adele K)) (g : AdelicGL n K) :
    columnWhittakerPeriod r φ (u.val*g)=(afterColumnsPhase n r K u).val*
      columnWhittakerPeriod r φ g :=
  radicalPeriod_left_radical (afterColumns n r) (afterColumnsPhase n r K)
    (radicalGenericCharacter_rational _ _) hφ u g

theorem norm_afterColumnsPhase (r : ℕ) (u : (afterColumns n r).grp (Adele K)) :
    ‖(afterColumnsPhase n r K u).val‖=1 :=
  norm_globalGenericChar _

/-- Absolute phase cancellation in the genuine mixed pairing. -/
theorem columnWhittakerPair_left_radical (r : ℕ)
    {φ ψ : AdelicGL n K→ℂ} (hφ : IsLeftRationalGLInvariant φ)
    (hψ : IsLeftRationalGLInvariant ψ)
    (u : (afterColumns n r).grp (Adele K)) (g : AdelicGL n K) :
    columnWhittakerPeriod r φ (u.val*g)*
        starRingEnd ℂ (columnWhittakerPeriod r ψ (u.val*g))=
      columnWhittakerPeriod r φ g*starRingEnd ℂ (columnWhittakerPeriod r ψ g) := by
  let z := (afterColumnsPhase n r K u).val
  have hz : z*starRingEnd ℂ z=1 := by
    rw [mul_comm,Complex.conj_mul',norm_afterColumnsPhase]
    norm_num
  rw [columnWhittakerPeriod_left_radical r hφ, columnWhittakerPeriod_left_radical r hψ,map_mul]
  change (z*_) * (starRingEnd ℂ z * _)=_
  rw [show ∀ a b : ℂ,(z*a)*(starRingEnd ℂ z*b)=(z*starRingEnd ℂ z)*(a*b) by
    intros; ring,hz,one_mul]

/-- The actual radical lives in the determinant-module-one group. -/
def radicalNormOne (p : Pattern n) : p.grp (Adele K)→*normOneGL n K where
  toFun u := ⟨u.val,by
    have hd : GeneralLinearGroup.det u.val=1 := Units.ext (Pattern.Fits.det u.property)
    change Idele.moduleCharacter (Idele.unitsEquiv.symm (GeneralLinearGroup.det u.val))=1
    rw [hd]
    simp⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem radicalNormOne_rational (p : Pattern n) (u : p.grp K) :
    radicalNormOne p (PatternUnipotent.embedRational p K u)=rationalNormOneGL n K u.val :=
  Subtype.ext rfl

theorem continuous_radicalNormOne (p : Pattern n) :
    Continuous (radicalNormOne (K:=K) p) := continuous_subtype_val.subtype_mk _


/-- The image of the genuine matrix radical in norm-one GL is closed. -/
theorem mem_radicalNormOne_range (p : Pattern n) (g : normOneGL n K) :
    g∈(radicalNormOne (K:=K) p).range ↔ g.val∈p.grp (Adele K) := by
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property
  · intro hg
    exact ⟨⟨g.val,hg⟩,Subtype.ext rfl⟩

theorem isClosed_radicalNormOne_range (p : Pattern n) :
    IsClosed ((radicalNormOne (K:=K) p).range : Set (normOneGL n K)) := by
  have hval : Continuous (fun g : normOneGL n K =>
      (g.val.val : Matrix (Fin n) (Fin n) (Adele K))) :=
    (Units.continuous_val).comp continuous_subtype_val
  have he : ((radicalNormOne (K:=K) p).range : Set (normOneGL n K)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : ¬p.lt i j),
        {g | g.val.val i j=(1 : Matrix (Fin n) (Fin n) (Adele K)) i j} := by
    ext g
    simp only [SetLike.mem_coe,mem_radicalNormOne_range,Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun _=>
    isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp hval)) continuous_const

/-- Actual topological group equivalence, not an abstract replacement of
the adelic radical. -/
def radicalNormOneEquiv (p : Pattern n) :
    p.grp (Adele K) ≃ₜ* (radicalNormOne (K:=K) p).range where
  toFun u := ⟨radicalNormOne (K:=K) p u,⟨u,rfl⟩⟩
  invFun g := ⟨g.val.val,(mem_radicalNormOne_range p g.val).mp g.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' a b := Subtype.ext (map_mul (radicalNormOne (K:=K) p) a b)
  continuous_toFun := (continuous_radicalNormOne p).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def radicalNormOneHaar (p : Pattern n) :
    Measure ((radicalNormOne (K:=K) p).range) :=
  (PatternUnipotent.adelicHaar p K).map (radicalNormOneEquiv (K:=K) p)

instance (p : Pattern n) : (radicalNormOneHaar (K:=K) p).IsHaarMeasure :=
  (radicalNormOneEquiv (K:=K) p).isHaarMeasure_map _

instance (p : Pattern n) :
    (radicalNormOneHaar (K:=K) p).IsMulRightInvariant := by
  let e:=radicalNormOneEquiv (K:=K) p
  let μ:=PatternUnipotent.adelicHaar p K
  have : μ.IsMulRightInvariant := inferInstance
  constructor
  intro x
  obtain ⟨a,rfl⟩ := e.surjective x
  apply Measure.ext
  intro s hs
  change (Measure.map (fun y=>y*e a) (μ.map e)) s=(μ.map e) s
  have hm : Measurable (e : p.grp (Adele K)→(radicalNormOne (K:=K) p).range) :=
    e.continuous.measurable
  rw [Measure.map_apply (measurable_mul_const _) hs,
    Measure.map_apply hm ((measurable_mul_const _) hs),Measure.map_apply hm hs]
  have he : e ⁻¹' ((fun y=>y*e a) ⁻¹' s)=
      (fun y=>y*a) ⁻¹' (e ⁻¹' s) := by
    ext y
    simp [←map_mul]
  rw [he,measure_preimage_mul_right μ a _]



/-- The actual rational lattice inside the norm-one radical image. -/
def radicalNormOneLattice (p : Pattern n) :
    Subgroup ((radicalNormOne (K:=K) p).range) :=
  (PatternUnipotent.rationalSubgroup p K).map (radicalNormOneEquiv (K:=K) p).toMulEquiv.toMonoidHom

instance radicalNormOneLattice_countable (p : Pattern n) :
    Countable (radicalNormOneLattice (K:=K) p) := by
  let e := radicalNormOneEquiv (K:=K) p
  let E := (PatternUnipotent.rationalSubgroup p K).equivMapOfInjective
    e.toMulEquiv.toMonoidHom e.injective
  exact E.symm.injective.countable

/-- The product-coordinate exact rational domain transported to the
genuine radical subgroup of determinant-module-one matrices. -/
def radicalNormOneDomain (p : Pattern n) :
    Set ((radicalNormOne (K:=K) p).range) :=
  (radicalNormOneEquiv (K:=K) p) '' PatternUnipotent.fundamentalDomain p K

theorem measurableSet_radicalNormOneDomain (p : Pattern n) :
    MeasurableSet (radicalNormOneDomain (K:=K) p) :=
  (radicalNormOneEquiv (K:=K) p).toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (PatternUnipotent.measurableSet_fundamentalDomain p K)

theorem radicalNormOneLattice_domain (p : Pattern n) :
    IsFundamentalDomain (radicalNormOneLattice (K:=K) p)
      (radicalNormOneDomain (K:=K) p) (radicalNormOneHaar (K:=K) p) := by
  let e := radicalNormOneEquiv (K:=K) p
  let D := PatternUnipotent.fundamentalDomain p K
  let Λ := PatternUnipotent.rationalSubgroup p K
  let E := Λ.equivMapOfInjective e.toMulEquiv.toMonoidHom e.injective
  apply IsFundamentalDomain.mk' (measurableSet_radicalNormOneDomain (K:=K) p).nullMeasurableSet
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨z,hz,hzu⟩ := PatternUnipotent.existsUnique_rationalTranslate_domainOfSet p
    (exists_compact_exact_adele_domain K).choose_spec.2.2 x
  refine ⟨E z,?_,?_⟩
  · exact ⟨z.val*x,hz,e.map_mul _ _⟩
  · intro w hw
    obtain ⟨z',rfl⟩ := E.surjective w
    apply congrArg E
    apply hzu
    obtain ⟨a,ha,ha'⟩ := hw
    change e a=e z'.val*e x at ha'
    rw [←map_mul] at ha'
    exact e.injective ha' ▸ ha

theorem radicalNormOneLattice_fundamentalDomain (p : Pattern n)
    {C : Set ((radicalNormOne (K:=K) p).range)}
    (hC : IsFundamentalDomain (radicalNormOneLattice (K:=K) p) C (radicalNormOneHaar (K:=K) p)) :
    radicalNormOneHaar (K:=K) p C=1 := by
  rw [hC.measure_eq (radicalNormOneLattice_domain (K:=K) p)]
  let e := radicalNormOneEquiv (K:=K) p
  let D := PatternUnipotent.fundamentalDomain p K
  change (Measure.map e (PatternUnipotent.adelicHaar p K)) (e '' D)=1
  have hm : Measurable (e : p.grp (Adele K)→(radicalNormOne (K:=K) p).range) :=
    e.continuous.measurable
  have hD : MeasurableSet (e '' D) := measurableSet_radicalNormOneDomain (K:=K) p
  rw [Measure.map_apply hm hD,e.injective.preimage_image]
  exact PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)

instance (p : Pattern n) :
    IsFiniteMeasure ((radicalNormOneHaar (K:=K) p).restrict
      (radicalNormOneDomain (K:=K) p)) := by
  apply isFiniteMeasure_restrict.mpr
  rw [radicalNormOneLattice_fundamentalDomain (K:=K) p
    (radicalNormOneLattice_domain (K:=K) p)]
  exact ENNReal.one_ne_top

/-- Joint continuity of the genuine normalized radical period with its input varying continuously in an arbitrary parameter. -/
theorem continuous_columnWhittakerPeriod_family {X : Type*} [TopologicalSpace X]
    (r : ℕ) {φ : X→AdelicGL n K→ℂ}
    (hφ : Continuous (Function.uncurry φ)) :
    Continuous (fun p : X×AdelicGL n K=>columnWhittakerPeriod r (φ p.1) p.2) := by
  let p:=afterColumns n r
  obtain ⟨C,hC,hDC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  have hD:=PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hDreal : (PatternUnipotent.adelicHaar p K).real (PatternUnipotent.fundamentalDomain p K)=1 := by
    rw [measureReal_def,hD,ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset
    (PatternUnipotent.measurableSet_fundamentalDomain p K)
    (hD.trans_lt ENNReal.one_lt_top) hDreal hC hDC
    ((hφ.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))).mul
      ((Units.continuous_val.comp (continuous_radicalGenericCharacter p _).inv).comp continuous_fst))

/-- General parametric continuity of the genuine normalized radical period.
This also gives the existing full period and column-slice continuity
as special cases after their defining equalities. -/
theorem continuous_columnWhittakerPeriod (r : ℕ)
    {φ : AdelicGL n K→ℂ} (hφ : Continuous φ) :
    Continuous (columnWhittakerPeriod r φ) := by
  have hconst : Continuous (Function.uncurry (fun _ : Unit=>φ)) :=
    hφ.comp continuous_snd
  let j : AdelicGL n K→Unit×AdelicGL n K := fun g=>((),g)
  have hj : Continuous j := continuous_const.prodMk continuous_id
  have h := (continuous_columnWhittakerPeriod_family (n:=n) (K:=K) r hconst).comp hj
  simpa only [Function.comp_def,j] using h


end TruthMines.Core.NumberTheory.Automorphic.Global
end
