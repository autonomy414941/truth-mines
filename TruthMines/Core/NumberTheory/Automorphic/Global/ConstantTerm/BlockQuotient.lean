/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockHaar

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField
open scoped Classical BigOperators ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (b : Fin n→ℕ) (hb : Monotone b)

local instance (r : Pattern n) : SecondCountableTopology (r.grp (Adele K)) :=
  (homeomorphCoords r K).secondCountableTopology

theorem embedRational_internalInclusion (w : (internalPattern b).grp K) :
    embedRational (Pattern.full n) K (internalInclusion b w) =
      internalInclusion b (embedRational (internalPattern b) K w) := rfl

theorem embedRational_radicalInclusion (v : (Pattern.ofLT b).grp K) :
    embedRational (Pattern.full n) K (radicalInclusion b hb v) =
      radicalInclusion b hb (embedRational (Pattern.ofLT b) K v) := rfl

theorem embedRational_internalProjection (u : (Pattern.full n).grp K) :
    internalProjection b hb (embedRational (Pattern.full n) K u) =
      embedRational (internalPattern b) K (internalProjection b hb u) := by
  apply Subtype.ext
  apply Units.ext
  apply (internalProjection b hb (embedRational (Pattern.full n) K u)).property.ext_mat
    (embedRational (internalPattern b) K (internalProjection b hb u)).property
  intro i j hij
  change (internalPart b (embedRational (Pattern.full n) K u)).val i j =
    algebraMap K (Adele K) ((internalPart b u).val i j)
  rw [internalPart_apply_same b _ hij.2, internalPart_apply_same b _ hij.2]
  rfl

def rationalInternalInclusion : rationalSubgroup (internalPattern b) K →*
    rationalSubgroup (Pattern.full n) K where
  toFun w := ⟨internalInclusion b w.val,by
    obtain ⟨q,hq⟩ := w.property
    exact ⟨internalInclusion b q,by rw [embedRational_internalInclusion,hq]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def rationalRadicalInclusion : rationalSubgroup (Pattern.ofLT b) K →*
    rationalSubgroup (Pattern.full n) K where
  toFun v := ⟨radicalInclusion b hb v.val,by
    obtain ⟨q,hq⟩ := v.property
    exact ⟨radicalInclusion b hb q,by rw [embedRational_radicalInclusion,hq]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

def rationalInternalProjection : rationalSubgroup (Pattern.full n) K →*
    rationalSubgroup (internalPattern b) K where
  toFun u := ⟨internalProjection b hb u.val,by
    obtain ⟨q,hq⟩ := u.property
    exact ⟨internalProjection b hb q,by rw [←hq,embedRational_internalProjection]⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem rationalInternalProjection_inclusion
    (w : rationalSubgroup (internalPattern b) K) :
    rationalInternalProjection b hb (rationalInternalInclusion b w) = w :=
  Subtype.ext (internalProjection_inclusion b hb w.val)

theorem rationalInternalProjection_radical
    (v : rationalSubgroup (Pattern.ofLT b) K) :
    rationalInternalProjection b hb (rationalRadicalInclusion b hb v) = 1 :=
  Subtype.ext (internalProjection_radical b hb v.val)

theorem rationalInternalProjection_eq_one_iff
    (u : rationalSubgroup (Pattern.full n) K) :
    rationalInternalProjection b hb u = 1 ↔
      ∃ v : rationalSubgroup (Pattern.ofLT b) K, rationalRadicalInclusion b hb v = u := by
  constructor
  · intro hu
    obtain ⟨q,hq⟩ := u.property
    have hproj : internalProjection b hb u.val = 1 := congrArg Subtype.val hu
    have hqproj : internalProjection b hb q = 1 := by
      rw [←hq,embedRational_internalProjection] at hproj
      apply Subtype.ext
      apply Units.ext
      ext i j
      apply (algebraMap K (Adele K)).injective
      have hentry := congrArg (fun z : (internalPattern b).grp (Adele K) => z.val i j) hproj
      change algebraMap K (Adele K) ((internalProjection b hb q).val i j) =
        (1 : Matrix (Fin n) (Fin n) (Adele K)) i j at hentry
      simpa [Matrix.one_apply, apply_ite] using hentry
    let vK : (Pattern.ofLT b).grp K := ⟨q.val,(internalProjection_eq_one_iff b hb q).1 hqproj⟩
    let v : rationalSubgroup (Pattern.ofLT b) K :=
      ⟨embedRational (Pattern.ofLT b) K vK,⟨vK,rfl⟩⟩
    refine ⟨v,Subtype.ext ?_⟩
    exact hq
  · rintro ⟨v,rfl⟩
    exact rationalInternalProjection_radical b hb v

def blockRationalDomain : Set ((Pattern.full n).grp (Adele K)) :=
  blockRadicalHomeomorph b hb ''
    (fundamentalDomain (Pattern.ofLT b) K ×ˢ fundamentalDomain (internalPattern b) K)

theorem measurableSet_blockRationalDomain :
    MeasurableSet (blockRationalDomain (K:=K) b hb) := by
  let e := blockRadicalHomeomorph (R:=Adele K) b hb
  have hf : Measurable (fun u => (e.symm u).1) :=
    (continuous_fst.comp e.symm.continuous).measurable
  have hs : Measurable (fun u => (e.symm u).2) :=
    (continuous_snd.comp e.symm.continuous).measurable
  have hm : Measurable e.symm := hf.prodMk hs
  change MeasurableSet (e '' _)
  have he (S : Set ((Pattern.ofLT b).grp (Adele K) × (internalPattern b).grp (Adele K))) :
      e '' S = e.symm ⁻¹' S := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
    · intro hu
      exact ⟨e.symm u,hu,e.apply_symm_apply u⟩
  rw [he]
  exact hm ((measurableSet_fundamentalDomain (Pattern.ofLT b) K).prod
    (measurableSet_fundamentalDomain (internalPattern b) K))

private theorem projection_blockRationalDomain
    {u : (Pattern.full n).grp (Adele K)} (hu : u ∈ blockRationalDomain b hb) :
    internalProjection b hb u ∈ fundamentalDomain (internalPattern b) K := by
  obtain ⟨⟨v,w⟩,⟨hv,hw⟩,rfl⟩ := hu
  change internalProjection b hb (radicalInclusion b hb v * internalInclusion b w) ∈ _
  rw [map_mul,internalProjection_radical,internalProjection_inclusion,one_mul]
  exact hw

theorem existsUnique_blockRationalDomain (u : (Pattern.full n).grp (Adele K)) :
    ∃! γ : rationalSubgroup (Pattern.full n) K, γ.val*u ∈ blockRationalDomain b hb := by
  let vD := fundamentalDomain (Pattern.ofLT b) K
  let wD := fundamentalDomain (internalPattern b) K
  let e := blockRadicalHomeomorph (R:=Adele K) b hb
  let w := internalProjection b hb u
  let hu := (exists_compact_exact_adele_domain K).choose_spec.2.2
  obtain ⟨η,hη,hηunique⟩ := existsUnique_rationalTranslate_domainOfSet (internalPattern b) hu w
  let ηN := rationalInternalInclusion b η
  let u' := ηN.val*u
  let vw := e.symm u'
  have huw : internalProjection b hb u' = η.val*w := by
    change internalProjection b hb (internalInclusion b η.val*u) = _
    rw [map_mul,internalProjection_inclusion]
  have hw' : vw.2 = η.val*w := huw
  obtain ⟨ζ,hζ,hζunique⟩ := existsUnique_rationalTranslate_domainOfSet (Pattern.ofLT b) hu vw.1
  let ζN := rationalRadicalInclusion b hb ζ
  let γ := ζN*ηN
  have hγ : γ.val*u = e (ζ.val*vw.1,vw.2) := by
    have hvw : u' = e vw := (e.apply_symm_apply u').symm
    change ζN.val*ηN.val*u = _
    rw [mul_assoc,show ηN.val*u=u' from rfl,hvw]
    change radicalInclusion b hb ζ.val*(radicalInclusion b hb vw.1*internalInclusion b vw.2) =
      radicalInclusion b hb (ζ.val*vw.1)*internalInclusion b vw.2
    rw [map_mul,mul_assoc]
  refine ⟨γ,⟨(ζ.val*vw.1,vw.2),⟨hζ,hw' ▸ hη⟩,hγ.symm⟩,?_⟩
  intro κ hκ
  have hproj := projection_blockRationalDomain b hb hκ
  have hκw : rationalInternalProjection b hb κ=η := hηunique _ (by rw [map_mul] at hproj;exact hproj)
  have hγw : rationalInternalProjection b hb γ=η := by
    rw [show γ=ζN*ηN from rfl,map_mul,show ζN=rationalRadicalInclusion b hb ζ from rfl,
      rationalInternalProjection_radical,show ηN=rationalInternalInclusion b η from rfl,
      rationalInternalProjection_inclusion,one_mul]
  have hker : rationalInternalProjection b hb (κ*γ⁻¹)=1 := by rw [map_mul,map_inv,hκw,hγw,mul_inv_cancel]
  obtain ⟨τ,hτ⟩ := (rationalInternalProjection_eq_one_iff b hb _).1 hker
  have hκγ : κ=(rationalRadicalInclusion b hb τ)*γ := by rw [hτ,mul_assoc,inv_mul_cancel,mul_one]
  have hκ' : κ.val*u = e (τ.val*(ζ.val*vw.1),vw.2) := by
    rw [hκγ]
    change (rationalRadicalInclusion b hb τ).val*γ.val*u = _
    rw [mul_assoc,hγ]
    change radicalInclusion b hb τ.val*(radicalInclusion b hb (ζ.val*vw.1)*internalInclusion b vw.2) = _
    change _ = radicalInclusion b hb (τ.val*(ζ.val*vw.1))*internalInclusion b vw.2
    simp only [map_mul,mul_assoc]
  rw [hκ'] at hκ
  have hτζ : τ.val*(ζ.val*vw.1) ∈ vD := by
    obtain ⟨p,hp,he⟩ := hκ
    have hh := e.injective he
    have h1 : p.1 = τ.val*(ζ.val*vw.1) := congrArg Prod.fst hh
    exact h1 ▸ hp.1
  have hτone : τ=1 := by
    have huniq := hζunique (τ*ζ) (by change τ.val*ζ.val*vw.1∈vD; rw [mul_assoc];exact hτζ)
    exact mul_right_cancel (show τ*ζ=1*ζ by simpa using huniq)
  rw [hκγ,hτone,map_one,one_mul]

theorem blockRationalDomain_fundamental :
    IsFundamentalDomain (rationalSubgroup (Pattern.full n) K)
      (blockRationalDomain b hb) (adelicHaar (Pattern.full n) K) :=
  .mk' (measurableSet_blockRationalDomain b hb).nullMeasurableSet
    (existsUnique_blockRationalDomain b hb)

/-- Measurable equivalence for the true product chart (without requiring a
separate product Borel-space instance). -/
def blockRadicalMeasurableEquiv : ((Pattern.ofLT b).grp (Adele K)) ×
    ((internalPattern b).grp (Adele K)) ≃ᵐ (Pattern.full n).grp (Adele K) where
  toEquiv := blockRadicalEquiv b hb
  measurable_toFun := (blockRadicalHomeomorph (R:=Adele K) b hb).continuous.measurable
  measurable_invFun :=
    (continuous_fst.comp (blockRadicalHomeomorph (R:=Adele K) b hb).symm.continuous).measurable.prodMk
      (continuous_snd.comp (blockRadicalHomeomorph (R:=Adele K) b hb).symm.continuous).measurable

/-- Exact normalized Haar disintegration on the full rational unipotent
fundamental domain into the standard parabolic radical and Levi domains. -/
theorem blockRationalDomain_preserving :
    MeasurePreserving (blockRadicalMeasurableEquiv (K:=K) b hb)
      (((adelicHaar (Pattern.ofLT b) K).restrict (fundamentalDomain (Pattern.ofLT b) K)).prod
        ((adelicHaar (internalPattern b) K).restrict (fundamentalDomain (internalPattern b) K)))
      ((adelicHaar (Pattern.full n) K).restrict (blockRationalDomain b hb)) := by
  let e := blockRadicalMeasurableEquiv (K:=K) b hb
  have hmp : MeasurePreserving e ((adelicHaar (Pattern.ofLT b) K).prod (adelicHaar (internalPattern b) K))
      (adelicHaar (Pattern.full n) K) := blockRadicalHomeomorph_preserving b hb
  rw [Measure.prod_restrict]
  exact hmp.restrict_image_emb e.measurableEmbedding _

/-- Tonelli's formula on the actual standard parabolic unipotent quotient
coordinates with the native additive Haar normalizations. -/
theorem blockRationalDomain_lintegral
    (F : (Pattern.full n).grp (Adele K)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ u in blockRationalDomain b hb,F u ∂adelicHaar (Pattern.full n) K) =
      ∫⁻ w in fundamentalDomain (internalPattern b) K,
        (∫⁻ v in fundamentalDomain (Pattern.ofLT b) K,F (blockRadicalHomeomorph b hb (v,w))
          ∂adelicHaar (Pattern.ofLT b) K) ∂adelicHaar (internalPattern b) K := by
  let e := blockRadicalMeasurableEquiv (K:=K) b hb
  have hmp := blockRationalDomain_preserving (K:=K) b hb
  rw [←hmp.map_eq,lintegral_map hF hmp.measurable]
  exact lintegral_prod_symm _ (hF.comp e.measurable).aemeasurable

/-- Fubini's formula for every integrable complex function on this exact
fundamental domain, with no compact support assumption on the function. -/
theorem blockRationalDomain_integral
    (F : (Pattern.full n).grp (Adele K)→ℂ)
    (hF : IntegrableOn F (blockRationalDomain b hb) (adelicHaar (Pattern.full n) K)) :
    (∫ u in blockRationalDomain b hb,F u ∂adelicHaar (Pattern.full n) K) =
      ∫ w in fundamentalDomain (internalPattern b) K,
        (∫ v in fundamentalDomain (Pattern.ofLT b) K,F (blockRadicalHomeomorph b hb (v,w))
          ∂adelicHaar (Pattern.ofLT b) K) ∂adelicHaar (internalPattern b) K := by
  let e := blockRadicalMeasurableEquiv (K:=K) b hb
  have hmp := blockRationalDomain_preserving (K:=K) b hb
  rw [←hmp.integral_comp e.measurableEmbedding F]
  exact integral_prod_symm _ (hmp.integrable_comp_of_integrable hF)


/-- A compact bound for the exact rational fundamental domain. -/
theorem fundamentalDomain_subset_compact (r : Pattern n) :
    ∃ S : Set (r.grp (Adele K)), IsCompact S ∧ fundamentalDomain r K ⊆ S := by
  obtain ⟨S,hS,hs⟩ := (exists_compact_exact_adele_domain K).choose_spec.2.1
  let e := homeomorphCoords r K
  have hc : IsCompact (Set.pi Set.univ fun _ : Index r => S) := isCompact_univ_pi fun _ => hS
  refine ⟨e ⁻¹' (Set.pi Set.univ fun _ : Index r => S), e.isCompact_preimage.mpr hc,?_⟩
  exact fun u hu i hi => hs (hu i hi)

/-- Transfer the disintegration to the existing exact rational domain of
the full upper unipotent group for a rational-left-invariant function. -/
theorem fundamentalDomain_block_integral
    (F : (Pattern.full n).grp (Adele K)→ℂ)
    (hinv : ∀ γ : rationalSubgroup (Pattern.full n) K,∀ u,F (γ • u)=F u)
    (hF : IntegrableOn F (fundamentalDomain (Pattern.full n) K) (adelicHaar (Pattern.full n) K)) :
    (∫ u in fundamentalDomain (Pattern.full n) K,F u ∂adelicHaar (Pattern.full n) K) =
      ∫ w in fundamentalDomain (internalPattern b) K,
        (∫ v in fundamentalDomain (Pattern.ofLT b) K,F (blockRadicalHomeomorph b hb (v,w))
          ∂adelicHaar (Pattern.ofLT b) K) ∂adelicHaar (internalPattern b) K := by
  let hD := isFundamentalDomain_fundamentalDomain (Pattern.full n) K
  let hB := blockRationalDomain_fundamental (K:=K) b hb
  rw [hD.setIntegral_eq hB hinv]
  exact blockRationalDomain_integral b hb F ((hD.integrableOn_iff hB hinv).mp hF)

include hb in
/-- The normalized full unipotent constant term has the actual iterated
standard parabolic radical/Levi quotient integral (Goldfeld--Jacquet §8,
pp. 33--34). The full-rational-left invariance and continuity are explicit. -/
theorem constantTerm_full_eq_iterated
    {φ : AdelicGL n K→ℂ} (hc : Continuous φ)
    (hφ : ∀ γ : (Pattern.full n).grp K,∀ h,φ (rationalGL n K γ.val*h)=φ h)
    (g : AdelicGL n K) :
    constantTerm (Pattern.full n) φ g =
      ∫ w in fundamentalDomain (internalPattern b) K,
        constantTerm (Pattern.ofLT b) φ (w.val*g) ∂adelicHaar (internalPattern b) K := by
  let F (u : (Pattern.full n).grp (Adele K)) := φ (u.val*g)
  have hinv : ∀ γ : rationalSubgroup (Pattern.full n) K,∀ u,F (γ • u)=F u := by
    rintro ⟨_,⟨γ,rfl⟩⟩ u
    change φ ((rationalGL n K γ.val*u.val)*g)=φ (u.val*g)
    rw [mul_assoc,hφ]
  obtain ⟨S,hS,hsub⟩ := fundamentalDomain_subset_compact (K:=K) (Pattern.full n)
  have hF : IntegrableOn F (fundamentalDomain (Pattern.full n) K) (adelicHaar (Pattern.full n) K) :=
    ((hc.comp (continuous_subtype_val.mul continuous_const)).continuousOn.integrableOn_compact hS).mono_set hsub
  change (∫ u in fundamentalDomain (Pattern.full n) K,F u ∂adelicHaar (Pattern.full n) K)=_
  rw [fundamentalDomain_block_integral b hb F hinv hF]
  apply integral_congr_ae
  filter_upwards [] with w
  apply integral_congr_ae
  filter_upwards [] with v
  change φ ((v.val*w.val)*g)=φ (v.val*(w.val*g))
  rw [mul_assoc]


end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end
