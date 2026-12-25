/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnParseval
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalQuotient
public import TruthMines.Core.MeasureTheory.DiscreteQuotient.Nested
import Mathlib.Tactic.Group
import TruthMines.Core.MeasureTheory.FactorizationHaar
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StageGeometry
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.PartialPeriodSymmetry
public import TruthMines.Core.MeasureTheory.DiscreteQuotient.NormalizedLatticeAverage
public import TruthMines.Core.MeasureTheory.DiscreteQuotient.NestedExactIntegration

/-! # Exact rational-stage measures and compact radical averaging. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Function
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal Topology
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL n K
local notation "B" => Gn n K

theorem rationalNormOne_injective : Function.Injective (rationalNormOneGL n K) :=
  fun _ _ he=>rationalGL_injective n K (congrArg Subtype.val he)

/-- The rational Whittaker stage, as an actual subgroup of norm-one GL. -/
def rationalWhittakerNormOne (h : r≤n) : Subgroup G :=
  (rationalWhittakerStage n r h K).map (rationalNormOneGL n K)

/-- The actual full preceding-rank leading GL extension of the radical. -/
def tailLeviNormOneTop (h : r≤n) : Subgroup G :=
  (tailLeviSubgroup h (⊤ : Subgroup (Gn r K))).map (rationalNormOneGL n K)

theorem rationalWhittakerNormOne_le_rational (h : r≤n) :
    rationalWhittakerNormOne (K:=K) h≤(rationalNormOneGL n K).range := by
  exact Subgroup.map_le_range (rationalNormOneGL n K) (rationalWhittakerStage n r h K)

theorem tailLeviNormOneTop_le_rational (h : r≤n) :
    tailLeviNormOneTop (K:=K) h≤(rationalNormOneGL n K).range := by
  exact Subgroup.map_le_range (rationalNormOneGL n K) (tailLeviSubgroup h (⊤ : Subgroup (Gn r K)))

instance (h : r≤n) : DiscreteTopology (rationalWhittakerNormOne (K:=K) h) :=
  SetLike.isDiscrete_iff_discreteTopology.mp
    ((SetLike.isDiscrete_iff_discreteTopology.mpr
      (inferInstance : DiscreteTopology (rationalNormOneGL n K).range)).mono
      (rationalWhittakerNormOne_le_rational h))

instance (h : r≤n) : DiscreteTopology (tailLeviNormOneTop (K:=K) h) :=
  SetLike.isDiscrete_iff_discreteTopology.mp
    ((SetLike.isDiscrete_iff_discreteTopology.mpr
      (inferInstance : DiscreteTopology (rationalNormOneGL n K).range)).mono
      (tailLeviNormOneTop_le_rational h))

instance (h : r≤n) : Countable (rationalWhittakerNormOne (K:=K) h) :=
  (show Function.Injective (fun x : rationalWhittakerNormOne (K:=K) h =>
    (⟨x.val,rationalWhittakerNormOne_le_rational h x.property⟩ :
      (rationalNormOneGL n K).range)) from
      fun _ _ he=>Subtype.ext (congrArg (fun a : (rationalNormOneGL n K).range=>a.val) he)).countable

instance (h : r≤n) : Countable (tailLeviNormOneTop (K:=K) h) :=
  (show Function.Injective (fun x : tailLeviNormOneTop (K:=K) h =>
    (⟨x.val,tailLeviNormOneTop_le_rational h x.property⟩ :
      (rationalNormOneGL n K).range)) from
      fun _ _ he=>Subtype.ext (congrArg (fun a : (rationalNormOneGL n K).range=>a.val) he)).countable

theorem rationalWhittakerNormOne_step (h : r<n) :
    rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)=
      tailLeviNormOneTop (Nat.le_of_lt h) := by
  unfold rationalWhittakerNormOne rationalWhittakerStage tailLeviNormOneTop
  rw [tailLevi_mirabolic_step h]

/-- A choice-free actual rational leading matrix in norm-one GL. -/
def rationalLeadingNormOne (h : r≤n) (a : Gn r K) : G :=
  rationalNormOneGL n K (leadingBlockGL h a)

theorem rationalLeadingNormOne_mem_top (h : r≤n) (a : Gn r K) :
    rationalLeadingNormOne h a ∈ tailLeviNormOneTop (K:=K) h := by
  refine ⟨leadingBlockGL h a,?_,rfl⟩
  exact leadingBlock_mem_tailLeviSubgroup h ⊤ ⟨a,Subgroup.mem_top _⟩

def stageLeviRepresentative (h : r≤n) (a : Gn r K) : tailLeviNormOneTop (K:=K) h :=
  ⟨rationalLeadingNormOne h a,rationalLeadingNormOne_mem_top h a⟩

/-- The rational kernel coordinates are the true rational lattice of the
adelic radical, not a separate copy with a stipulated measure. -/
def radicalRationalLatticeEquiv (p : Pattern n) :
    p.grp K ≃ radicalNormOneLattice (K:=K) p :=
  (Equiv.ofInjective (PatternUnipotent.embedRational p K)
    (show Function.Injective (PatternUnipotent.embedRational p K) from
      fun _ _ he=>Subtype.ext (rationalGL_injective n K (congrArg Subtype.val he)))).trans
  ((PatternUnipotent.rationalSubgroup p K).equivMapOfInjective
    (radicalNormOneEquiv (K:=K) p).toMulEquiv.toMonoidHom (radicalNormOneEquiv (K:=K) p).injective).toEquiv

theorem radicalRationalLatticeEquiv_val (p : Pattern n) (u : p.grp K) :
    ((radicalRationalLatticeEquiv p u).val.val : G)=rationalNormOneGL n K u.val :=
  radicalNormOne_rational p u

/-- Coordinates for each compact averaging stage using the actual
rational radical lattice and full rational leading block. -/
def stageLatticeLeviEquiv (h : r≤n) :
    radicalNormOneLattice (K:=K) (afterColumns n r) × Gn r K ≃ tailLeviNormOneTop (K:=K) h :=
  ((radicalRationalLatticeEquiv (K:=K) (afterColumns n r)).symm.prodCongr
    (Equiv.ofBijective (fun a : Gn r K=>⟨a,Subgroup.mem_top a⟩ :
      Gn r K→(⊤ : Subgroup (Gn r K))) ⟨fun _ _ he=>congrArg Subtype.val he,
        fun a=>⟨a.val,Subtype.ext rfl⟩⟩)).trans
    ((tailLeviCoordinates h ⊤).trans
      ((tailLeviSubgroup h (⊤ : Subgroup (Gn r K))).equivMapOfInjective
        (rationalNormOneGL n K) (rationalNormOne_injective (n:=n) (K:=K))).toEquiv)

theorem stageLatticeLeviEquiv_val (h : r≤n)
    (u : radicalNormOneLattice (K:=K) (afterColumns n r)) (a : Gn r K) :
    (stageLatticeLeviEquiv h (u,a)).val=u.val.val*(stageLeviRepresentative h a).val := by
  obtain ⟨z,rfl⟩ := (radicalRationalLatticeEquiv (K:=K) (afterColumns n r)).surjective u
  simp only [stageLatticeLeviEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,
    Prod.map_apply',Equiv.symm_apply_apply]
  change (rationalNormOneGL n K (z.val*leadingBlockGL h a))=
    (radicalRationalLatticeEquiv (K:=K) (afterColumns n r) z).val.val*rationalLeadingNormOne h a
  rw [radicalRationalLatticeEquiv_val,map_mul]
  rfl


/-- Conjugation on the genuine retained radical by an actual rational
leading-block matrix. -/
def stageRadicalConjugation (h : r≤n) (a : Gn r K) :
    (afterColumns n r).grp (Adele K) ≃ₜ* (afterColumns n r).grp (Adele K) := by
  let b:=Gn.map (algebraMap K (Adele K)) a
  let d:=leadingBlockGL h b
  refine radicalConjugation (afterColumns n r) d
    (fun u=>leadingBlock_conj_radical_mem h b u) ?_
  intro u
  have hu:=leadingBlock_conj_radical_mem h b⁻¹ u
  simpa only [map_inv,inv_inv] using hu

theorem stageRadicalConjugation_rational (h : r≤n) (a : Gn r K)
    (u : (afterColumns n r).grp (Adele K)) :
    stageRadicalConjugation h a u∈PatternUnipotent.rationalSubgroup (afterColumns n r) K ↔
    u∈PatternUnipotent.rationalSubgroup (afterColumns n r) K := by
  unfold stageRadicalConjugation
  apply radicalConjugation_rational
  refine ⟨leadingBlockGL h a,?_⟩
  change Gn.map (algebraMap K (Adele K)) (leadingBlockGL h a)=_
  exact (leadingBlockGL_map h (algebraMap K (Adele K)) a).symm

theorem measurePreserving_stageRadicalConjugation (h : r≤n) (a : Gn r K) :
    MeasurePreserving (stageRadicalConjugation h a)
      (PatternUnipotent.adelicHaar (afterColumns n r) K)
      (PatternUnipotent.adelicHaar (afterColumns n r) K) :=
  measurePreserving_radicalAutomorphism _ _ (stageRadicalConjugation_rational h a)

def stageRadicalNormOneConj (h : r≤n) (a : Gn r K) :
    (radicalNormOne (K:=K) (afterColumns n r)).range ≃ₜ*
      (radicalNormOne (K:=K) (afterColumns n r)).range :=
  (radicalNormOneEquiv (K:=K) (afterColumns n r)).symm.trans
    ((stageRadicalConjugation h a).trans (radicalNormOneEquiv (K:=K) (afterColumns n r)))

theorem stageRadicalNormOneConj_val (h : r≤n) (a : Gn r K)
    (u : (radicalNormOne (K:=K) (afterColumns n r)).range) :
    (stageRadicalNormOneConj h a u).val=
      (rationalLeadingNormOne h a)*u.val*(rationalLeadingNormOne h a)⁻¹ := by
  apply Subtype.ext
  change leadingBlockGL h (Gn.map (algebraMap K (Adele K)) a)*u.val.val*
      (leadingBlockGL h (Gn.map (algebraMap K (Adele K)) a))⁻¹ =
    rationalGL n K (leadingBlockGL h a)*u.val.val*
      (rationalGL n K (leadingBlockGL h a))⁻¹
  rw [rationalGL,←leadingBlockGL_map]

theorem measurePreserving_stageRadicalNormOneConj (h : r≤n) (a : Gn r K) :
    MeasurePreserving (stageRadicalNormOneConj h a)
      (radicalNormOneHaar (afterColumns n r)) (radicalNormOneHaar (afterColumns n r)) := by
  let p:=afterColumns n r
  let e:=radicalNormOneEquiv (K:=K) p
  let d:=stageRadicalConjugation h a
  let μ:=PatternUnipotent.adelicHaar p K
  have hμ := (measurePreserving_stageRadicalConjugation h a).map_eq
  refine ⟨(stageRadicalNormOneConj h a).continuous.measurable,?_⟩
  change Measure.map (stageRadicalNormOneConj h a) (μ.map e)=μ.map e
  have heM : Measurable (e : p.grp (Adele K)→(radicalNormOne (K:=K) p).range) :=
    e.continuous.measurable
  have hdM : Measurable (d : p.grp (Adele K)→p.grp (Adele K)) := d.continuous.measurable
  have hM : Measurable (stageRadicalNormOneConj h a :
      (radicalNormOne (K:=K) p).range→(radicalNormOne (K:=K) p).range) :=
    (stageRadicalNormOneConj h a).continuous.measurable
  rw [Measure.map_map hM heM]
  have he : (stageRadicalNormOneConj h a) ∘ e = e ∘ d := by
    funext u
    simp [stageRadicalNormOneConj,d,e,p]
  rw [he,←Measure.map_map heM hdM]
  exact congrArg (Measure.map e) hμ

theorem mem_radicalNormOneLattice_equiv (p : Pattern n)
    (u : p.grp (Adele K)) :
    radicalNormOneEquiv (K:=K) p u∈radicalNormOneLattice p ↔
      u∈PatternUnipotent.rationalSubgroup p K := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (radicalNormOneEquiv (K:=K) p).injective he ▸ hv
  · intro hu
    exact ⟨u,hu,rfl⟩

theorem stageRadicalNormOneConj_lattice (h : r≤n) (a : Gn r K)
    (u : (radicalNormOne (K:=K) (afterColumns n r)).range) :
    stageRadicalNormOneConj h a u∈radicalNormOneLattice (afterColumns n r) ↔
      u∈radicalNormOneLattice (afterColumns n r) := by
  obtain ⟨x,rfl⟩ := (radicalNormOneEquiv (K:=K) (afterColumns n r)).surjective u
  have he : stageRadicalNormOneConj h a (radicalNormOneEquiv (K:=K) (afterColumns n r) x)=
      radicalNormOneEquiv (K:=K) (afterColumns n r) (stageRadicalConjugation h a x) := by
    simp [stageRadicalNormOneConj]
  rw [he,mem_radicalNormOneLattice_equiv,mem_radicalNormOneLattice_equiv,
    stageRadicalConjugation_rational]

/-- Restrict actual conjugation to the true rational lattice. -/
def stageLatticeConj (h : r≤n) (a : Gn r K) :
    radicalNormOneLattice (K:=K) (afterColumns n r) ≃
      radicalNormOneLattice (K:=K) (afterColumns n r) where
  toFun u:=⟨stageRadicalNormOneConj h a u.val,
    (stageRadicalNormOneConj_lattice h a u.val).mpr u.property⟩
  invFun u:=⟨(stageRadicalNormOneConj h a).symm u.val,
    (stageRadicalNormOneConj_lattice h a _).mp
      (by simp)⟩
  left_inv u:=Subtype.ext ((stageRadicalNormOneConj h a).symm_apply_apply u.val)
  right_inv u:=Subtype.ext ((stageRadicalNormOneConj h a).apply_symm_apply u.val)

theorem stageLatticeConj_val (h : r≤n) (a : Gn r K)
    (u : radicalNormOneLattice (K:=K) (afterColumns n r)) :
    (stageLatticeConj h a u).val.val =
      (rationalLeadingNormOne h a)*u.val.val*(rationalLeadingNormOne h a)⁻¹ :=
  stageRadicalNormOneConj_val h a u.val



local notation "P" => afterColumns n r
local notation "U" => MonoidHom.range (radicalNormOne (K:=K) P)
local notation "Lambda" => radicalNormOneLattice (K:=K) P
local notation "nu" => radicalNormOneHaar (K:=K) P
local notation "C" => radicalNormOneDomain (K:=K) P
local notation "J" h => tailLeviNormOneTop (K:=K) h
local notation "D" h => exactDomain (J h)

/-- Normalized compact radical averaging preserves the exact rational
stage quotient measure. This is a statement about the genuine
norm-one adelic group and actual rational leading-block extension. -/
theorem stageNormalizedAverage_map (h : r≤n) (μ : Measure G) [μ.IsHaarMeasure] :
    ((μ.restrict (D h)).prod ((nu).restrict C)).map
        (fun p : G×U=>inverseCoset (J h) (p.2.val*p.1)) =
      (μ.restrict (D h)).map (inverseCoset (J h)) := by
  let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance
  let : Countable (Matrix (Fin r) (Fin r) K) := inferInstanceAs (Countable (Fin r→Fin r→K))
  let : Countable (Gn r K) := Units.val_injective.countable
  have hClosed : IsClosed (U : Set G) := isClosed_radicalNormOne_range (K:=K) P
  let : LocallyCompactSpace U := hClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology U :=
    (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : U→G)).secondCountableTopology
  let X : TopologicalSpace.PositiveCompacts U := Classical.arbitrary _
  let : IsInvInvariant nu := TruthMines.Core.HaarFactorization.invInvariant_of_left_right nu X
  let σ (a : Gn r K) : U ≃ᵐ U :=
    (stageRadicalNormOneConj h a).toHomeomorph.toMeasurableEquiv
  let τ (a : Gn r K) : Lambda ≃ Lambda := stageLatticeConj h a
  have hσ (a : Gn r K) (u : U) :
      (σ a u).val=(stageLeviRepresentative h a).val*u.val*(stageLeviRepresentative h a).val⁻¹ :=
    stageRadicalNormOneConj_val h a u
  have hτ (a : Gn r K) (u : Lambda) :
      (τ a u).val.val=(stageLeviRepresentative h a).val*u.val.val*(stageLeviRepresentative h a).val⁻¹ :=
    stageLatticeConj_val h a u
  exact TruthMines.Core.MeasureTheory.map_normalized_lattice_average U (J h) Lambda
    (stageLeviRepresentative h) (stageLatticeLeviEquiv h) (stageLatticeLeviEquiv_val h)
    σ τ hσ hτ nu (measurePreserving_stageRadicalNormOneConj h)
    (radicalNormOneLattice_domain P)
    (radicalNormOneLattice_fundamentalDomain P (radicalNormOneLattice_domain P))
    (measurableSet_exactDomain (J h)) (exactDomain_unique (J h)) μ
    (isFundamentalDomain_exactDomain (J h) μ)

theorem stageNormalizedAverage_lintegral (h : r≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (F : G→ℝ≥0∞) (hF : Measurable F) (hInv : ∀ (j : J h) g,F (j.val*g)=F g) :
    (∫⁻ g in D h,∫⁻ u in C,F (u.val*g) ∂nu ∂μ)=∫⁻ g in D h,F g ∂μ := by
  let f:=descend (J h) F hInv
  let a:=fun p : G×U=>inverseCoset (J h) (p.2.val*p.1)
  have hf : Measurable f:=measurable_descend _ hF hInv
  have ha : Measurable a:=(measurable_inverseCoset _).comp
    ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hq (g : G) : f (inverseCoset (J h) g)=F g:=descend_inverseCoset _ _ _ _
  have hE (p : G×U) : f (a p)=F (p.2.val*p.1):=hq _
  calc
    _ = ∫⁻ p : G×U,F (p.2.val*p.1) ∂((μ.restrict (D h)).prod ((nu).restrict C)) := by
      exact (lintegral_prod (fun p : G×U=>F (p.2.val*p.1))
        ((hF.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)).aemeasurable)).symm
    _ = ∫⁻ q,f q ∂((μ.restrict (D h)).prod ((nu).restrict C)).map a := by
      simpa only [hE] using (lintegral_map hf ha).symm
    _ = ∫⁻ q,f q ∂(μ.restrict (D h)).map (inverseCoset (J h)) := by
      rw [show a=fun p : G×U=>inverseCoset (J h) (p.2.val*p.1) from rfl,
        stageNormalizedAverage_map h μ]
    _ = _ := by simpa only [hq] using lintegral_map hf (measurable_inverseCoset (J h))



local notation "T" h => tailLeviSubgroup h (⊤ : Subgroup (Gn r K))
local notation "M" => mirabolicSubgroup r K
local notation "S" h => Subgroup.comap (fullTailLeviHead h) M
local notation "ι" h => MonoidHom.comp (rationalNormOneGL n K) (Subgroup.subtype (T h))

theorem stageRationalInclusion_range (h : r≤n) :
    (ι h).range=J h := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩

theorem stageRationalInclusion_inner (h : r≤n) :
    (S h).map (ι h)=rationalWhittakerNormOne (K:=K) h := by
  rw [←tailLevi_subgroup_comap_head h M]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.val,hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,tailLeviSubgroup_mono h le_top hy⟩,hy,rfl⟩

theorem rationalLeadingNormOne_mul (h : r≤n) (a b : Gn r K) :
    rationalLeadingNormOne h (a*b)=rationalLeadingNormOne h a*rationalLeadingNormOne h b :=
  by simp [rationalLeadingNormOne,map_mul]

theorem stageRepresentative_left_head {E : Type*} (h : r≤n) (F : G→E)
    (hInv : ∀ (j : rationalWhittakerNormOne (K:=K) h) g,F (j.val*g)=F g)
    (q : T h) (g : G) :
    F ((ι h) q*g)=F (rationalLeadingNormOne h (fullTailLeviHead h q)*g) := by
  obtain ⟨⟨u,a⟩,rfl⟩ := (tailLeviCoordinates h ⊤).surjective q
  let z : rationalWhittakerNormOne (K:=K) h :=
    ⟨rationalNormOneGL n K u.val,⟨u.val,afterColumns_le_tailLeviSubgroup h M u.property,rfl⟩⟩
  change F (rationalNormOneGL n K (u.val*leadingBlockGL h a.val)*g)=
    F (rationalLeadingNormOne h
      (tailLeviProjection h ⊤ (tailLeviCoordinates h ⊤ (u,a))).val*g)
  rw [tailLeviProjection_apply,map_mul,mul_assoc]
  exact hInv z _

theorem stageRepresentative_independent {E : Type*} (h : r≤n) (F : G→E)
    (hInv : ∀ (j : rationalWhittakerNormOne (K:=K) h) g,F (j.val*g)=F g)
    (a b : Gn r K) (hab : inverseCoset M a=inverseCoset M b) (g : G) :
    F (rationalLeadingNormOne h a*g)=F (rationalLeadingNormOne h b*g) := by
  obtain ⟨p,rfl⟩ := (inverseCoset_eq_iff M a b).mp hab
  let z : rationalWhittakerNormOne (K:=K) h :=
    ⟨rationalLeadingNormOne h p.val,
      ⟨leadingBlockGL h p.val,leadingBlock_mem_tailLeviSubgroup h M p,rfl⟩⟩
  rw [rationalLeadingNormOne_mul,mul_assoc]
  exact (hInv z _).symm

theorem stageRelativeRepresentative {E : Type*} (h : r≤n) (F : G→E)
    (hInv : ∀ (j : rationalWhittakerNormOne (K:=K) h) g,F (j.val*g)=F g)
    (q : (T h) ⧸ (S h)) (g : G) :
    F ((ι h) q.out⁻¹*g)=F
      (rationalLeadingNormOne h ((tailLeviRelativeCosetEquiv h M) q).out⁻¹*g) := by
  rw [stageRepresentative_left_head h F hInv]
  apply stageRepresentative_independent h F hInv
  rw [inverseCoset_out_inv,←tailLeviRelativeCosetEquiv_apply,
    inverseCoset_out_inv]

/-- Exact relative-coset unfolding between two actual adjacent stages;
the representative is the true smaller-rank mirabolic coset. -/
theorem stageRelative_lintegral (h : r≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (F : G→ℝ≥0∞) (hF : Measurable F)
    (hInv : ∀ (j : rationalWhittakerNormOne (K:=K) h) g,F (j.val*g)=F g) :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),F g ∂μ)=
      ∫⁻ g in D h,∑' q : Gn r K ⧸ M,F (rationalLeadingNormOne h q.out⁻¹*g) ∂μ := by
  let i:=ι h
  have hi : Function.Injective i := (rationalNormOne_injective (n:=n) (K:=K)).comp Subtype.val_injective
  let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance
  let : Countable (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Countable (Fin n→Fin n→K))
  let : Countable B := Units.val_injective.countable
  let : Countable (T h) := Subtype.val_injective.countable
  let : DiscreteTopology i.range := by rw [show i.range=J h from stageRationalInclusion_range (K:=K) h]; infer_instance
  let : Countable i.range := by rw [show i.range=J h from stageRationalInclusion_range (K:=K) h]; infer_instance
  let : DiscreteTopology ((S h).map i) := by rw [show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h]; infer_instance
  let : Countable ((S h).map i) := by rw [show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h]; infer_instance
  have hI (j : (S h).map i) g : F (j.val*g)=F g :=
    hInv ⟨j.val,stageRationalInclusion_inner (K:=K) h ▸ j.property⟩ g
  calc
    _ = ∫⁻ g in exactDomain ((S h).map i),F g ∂μ := by
      rw [exactDomain_congr (show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h)]
    _ = ∫⁻ g in exactDomain i.range,∑' q : (T h) ⧸ (S h),F (i q.out⁻¹*g) ∂μ :=
      lintegral_nested_exactDomain i hi (S h) μ F hF hI
    _ = _ := by
      rw [exactDomain_congr (show i.range=J h from stageRationalInclusion_range (K:=K) h)]
      apply lintegral_congr
      intro g
      change (∑' q : (T h) ⧸ (S h),F ((ι h) q.out⁻¹*g)) = _
      simp_rw [stageRelativeRepresentative h F hInv]
      exact (tailLeviRelativeCosetEquiv h M).tsum_eq
        (fun q : Gn r K ⧸ M=>F (rationalLeadingNormOne h q.out⁻¹*g))



theorem stageRelative_integral (h : r≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (F : G→ℂ) (hF : Measurable F)
    (hInv : ∀ (j : rationalWhittakerNormOne (K:=K) h) g,F (j.val*g)=F g)
    (hInt : IntegrableOn F (exactDomain (rationalWhittakerNormOne (K:=K) h)) μ) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) h),F g ∂μ)=
      ∫ g in D h,∑' q : Gn r K ⧸ M,F (rationalLeadingNormOne h q.out⁻¹*g) ∂μ := by
  let i:=ι h
  have hi : Function.Injective i := (rationalNormOne_injective (n:=n) (K:=K)).comp Subtype.val_injective
  let : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.mpr inferInstance
  let : Countable (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Countable (Fin n→Fin n→K))
  let : Countable B := Units.val_injective.countable
  let : Countable (T h) := Subtype.val_injective.countable
  let : DiscreteTopology i.range := by rw [show i.range=J h from stageRationalInclusion_range (K:=K) h]; infer_instance
  let : Countable i.range := by rw [show i.range=J h from stageRationalInclusion_range (K:=K) h]; infer_instance
  let : DiscreteTopology ((S h).map i) := by rw [show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h]; infer_instance
  let : Countable ((S h).map i) := by rw [show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h]; infer_instance
  have hI (j : (S h).map i) g : F (j.val*g)=F g :=
    hInv ⟨j.val,stageRationalInclusion_inner (K:=K) h ▸ j.property⟩ g
  have hInt' : Integrable F (μ.restrict (exactDomain ((S h).map i))) := by
    rw [exactDomain_congr (show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h)]
    exact hInt
  calc
    _ = ∫ g in exactDomain ((S h).map i),F g ∂μ := by
      rw [exactDomain_congr (show (S h).map i=rationalWhittakerNormOne (K:=K) h from stageRationalInclusion_inner (K:=K) h)]
    _ = ∫ g in exactDomain i.range,∑' q : (T h) ⧸ (S h),F (i q.out⁻¹*g) ∂μ :=
      integral_nested_exactDomain i hi (S h) μ F hF hI hInt'
    _ = _ := by
      rw [exactDomain_congr (show i.range=J h from stageRationalInclusion_range (K:=K) h)]
      apply integral_congr_ae
      filter_upwards [] with g
      change (∑' q : (T h) ⧸ (S h),F ((ι h) q.out⁻¹*g)) = _
      simp_rw [stageRelativeRepresentative h F hInv]
      exact (tailLeviRelativeCosetEquiv h M).tsum_eq
        (fun q : Gn r K ⧸ M=>F (rationalLeadingNormOne h q.out⁻¹*g))

theorem stageNormalizedAverage_integral (h : r≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (F : G→ℂ) (hF : Measurable F) (hInv : ∀ (j : J h) g,F (j.val*g)=F g)
    (hInt : IntegrableOn F (D h) μ) :
    (∫ g in D h,∫ u in C,F (u.val*g) ∂nu ∂μ)=∫ g in D h,F g ∂μ := by
  let f:=descend (J h) F hInv
  let a:=fun p : G×U=>inverseCoset (J h) (p.2.val*p.1)
  have hf : Measurable f:=measurable_descend _ hF hInv
  have ha : Measurable a:=(measurable_inverseCoset _).comp
    ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hq (g : G) : f (inverseCoset (J h) g)=F g:=descend_inverseCoset _ _ _ _
  have hE (p : G×U) : f (a p)=F (p.2.val*p.1):=hq _
  have hMap := stageNormalizedAverage_map h μ
  have hfInt : Integrable f ((μ.restrict (D h)).map (inverseCoset (J h))) :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_inverseCoset _).aemeasurable).mpr
      (by simpa only [IntegrableOn,Function.comp_def,hq] using hInt)
  have hProd : Integrable (fun p : G×U=>F (p.2.val*p.1))
      ((μ.restrict (D h)).prod ((nu).restrict C)) := by
    rw [←hMap] at hfInt
    simpa only [Function.comp_def,hE] using
      (integrable_map_measure hf.aestronglyMeasurable ha.aemeasurable).mp hfInt
  calc
    _ = ∫ p : G×U,F (p.2.val*p.1) ∂((μ.restrict (D h)).prod ((nu).restrict C)) :=
      (integral_prod _ hProd).symm
    _ = ∫ q,f q ∂((μ.restrict (D h)).prod ((nu).restrict C)).map a := by
      simpa only [hE] using (integral_map ha.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ q,f q ∂(μ.restrict (D h)).map (inverseCoset (J h)) := by rw [hMap]
    _ = _ := by simpa only [hq] using (integral_map
      (measurable_inverseCoset (J h)).aemeasurable hf.aestronglyMeasurable)


end TruthMines.Core.NumberTheory.Automorphic.Global
end
