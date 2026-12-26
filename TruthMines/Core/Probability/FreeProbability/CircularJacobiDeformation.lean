/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVTilt

/-! # Deformed Verblunsky coordinates for the circular Jacobi ensemble

The triangular phase transport of Bourgade–Nikeghbali–Rouault (2009),
equation (2.9), is a genuine measurable bijection of the admissible
finite coefficient space. It preserves the independent circular beta
coefficient law by rotational Haar invariance and the skew-product
measure theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryWeylIntegration
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open TruthMines.Core.Probability.DirichletSimplex
attribute [local fun_prop] continuous_un1Entry

/-- The phase update after reading the next deformed coefficient. -/
def jacobiPhaseStep (q z : ℂ) : ℂ := q*star (1-z)/(1-z)

private theorem phaseStep_normSq (q z : ℂ) (hq : Complex.normSq q=1) (hz : z≠1) :
    Complex.normSq (jacobiPhaseStep q z)=1 := by
  unfold jacobiPhaseStep
  rw [Complex.normSq_div,map_mul,hq,one_mul,Complex.star_def,Complex.normSq_conj]
  exact div_self (by simpa [Complex.normSq_eq_zero,sub_eq_zero,Ne.comm] using hz)

private theorem rotateConj_normSq (q z : ℂ) (hq : Complex.normSq q=1) :
    Complex.normSq (q*star z)=Complex.normSq z := by
  rw [map_mul,hq,one_mul,Complex.star_def,Complex.normSq_conj]

private theorem rotateConj_involutive (q z : ℂ) (hq : Complex.normSq q=1) :
    q*star (q*star z)=z := by
  calc
    _=(q*star q)*z := by simp only [star_mul,star_star];ring
    _=_ := by rw [Complex.star_def,Complex.mul_conj,hq,Complex.ofReal_one,one_mul]

private theorem inner_ne_one (z : ℂ) (h : Complex.normSq z<1) : z≠1 := by
  intro he
  subst z
  simp at h

/-- Direct triangular deformation, starting at an arbitrary unit phase.
At rank one the terminal phase is read and no update is needed. -/
def jacobiDeformAux : (n : ℕ)→ℂ→(Fin (n+1)→ℂ)→(Fin (n+1)→ℂ)
  | 0,q,a=>fun _=>q*star (a 0)
  | n+1,q,a=>
    let g := q*star (a 0)
    Fin.cons g (jacobiDeformAux n (jacobiPhaseStep q g) (fun i=>a i.succ))

/-- Exact inverse triangular map. The phase update uses the input
deformed coefficient, not the recovered ordinary coefficient. -/
def jacobiUndeformAux : (n : ℕ)→ℂ→(Fin (n+1)→ℂ)→(Fin (n+1)→ℂ)
  | 0,q,g=>fun _=>q*star (g 0)
  | n+1,q,g=>
    Fin.cons (q*star (g 0)) (jacobiUndeformAux n (jacobiPhaseStep q (g 0)) (fun i=>g i.succ))

def deformedVerblunskyParameters {n : ℕ} (a : Fin (n+1)→ℂ) : Fin (n+1)→ℂ :=
  jacobiDeformAux n 1 a

def ordinaryVerblunskyParameters {n : ℕ} (g : Fin (n+1)→ℂ) : Fin (n+1)→ℂ :=
  jacobiUndeformAux n 1 g

private theorem admissible_tail {n : ℕ} (a : Fin (n+2)→ℂ) (ha : AdmissibleCMV a) :
    AdmissibleCMV (fun i : Fin (n+1)=>a i.succ) := by
  constructor
  · intro i hi
    exact ha.interior i.succ (by simp only [Fin.val_succ];omega)
  · intro i hi
    exact ha.terminal i.succ (by simp only [Fin.val_succ];omega)

private theorem admissible_head {n : ℕ} (a : Fin (n+2)→ℂ) (ha : AdmissibleCMV a) :
    Complex.normSq (a 0)<1 := ha.interior 0 (by simp)

theorem jacobiDeformAux_admissible (n : ℕ) (q : ℂ) (hq : Complex.normSq q=1)
    (a : Fin (n+1)→ℂ) (ha : AdmissibleCMV a) :
    AdmissibleCMV (jacobiDeformAux n q a) := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro i hi
      omega
    · intro i hi
      change Complex.normSq (q*star (a 0))=1
      rw [rotateConj_normSq _ _ hq]
      exact ha.terminal 0 (by simp)
  | succ n ih =>
    let g := q*star (a 0)
    have hg : Complex.normSq g<1 := by unfold g;rw [rotateConj_normSq _ _ hq];exact admissible_head a ha
    exact admissibleCMV_cons _ hg _
      (ih (jacobiPhaseStep q g) (phaseStep_normSq _ _ hq (inner_ne_one _ hg)) _ (admissible_tail a ha))

theorem jacobiUndeformAux_admissible (n : ℕ) (q : ℂ) (hq : Complex.normSq q=1)
    (g : Fin (n+1)→ℂ) (hg : AdmissibleCMV g) :
    AdmissibleCMV (jacobiUndeformAux n q g) := by
  induction n generalizing q with
  | zero =>
    constructor
    · intro i hi
      omega
    · intro i hi
      change Complex.normSq (q*star (g 0))=1
      rw [rotateConj_normSq _ _ hq]
      exact hg.terminal 0 (by simp)
  | succ n ih =>
    have h0 := admissible_head g hg
    have ha : Complex.normSq (q*star (g 0))<1 := by rwa [rotateConj_normSq _ _ hq]
    exact admissibleCMV_cons _ ha _
      (ih (jacobiPhaseStep q (g 0)) (phaseStep_normSq _ _ hq (inner_ne_one _ h0)) _ (admissible_tail g hg))

theorem jacobi_deform_inverse (n : ℕ) (q : ℂ) (hq : Complex.normSq q=1)
    (a : Fin (n+1)→ℂ) (ha : AdmissibleCMV a) :
    jacobiUndeformAux n q (jacobiDeformAux n q a)=a := by
  induction n generalizing q with
  | zero =>
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i
    exact rotateConj_involutive _ _ hq
  | succ n ih =>
    let g := q*star (a 0)
    have hg : Complex.normSq g<1 := by unfold g;rw [rotateConj_normSq _ _ hq];exact admissible_head a ha
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · exact rotateConj_involutive _ _ hq
    · simp only [jacobiDeformAux,jacobiUndeformAux,Fin.cons_zero,Fin.cons_succ]
      exact congrFun (ih (jacobiPhaseStep q g) (phaseStep_normSq _ _ hq (inner_ne_one _ hg)) _ (admissible_tail a ha)) i

theorem jacobi_undeform_inverse (n : ℕ) (q : ℂ) (hq : Complex.normSq q=1)
    (g : Fin (n+1)→ℂ) (hg : AdmissibleCMV g) :
    jacobiDeformAux n q (jacobiUndeformAux n q g)=g := by
  induction n generalizing q with
  | zero =>
    funext i
    have hi : i=0 := Fin.eq_zero i
    subst i
    exact rotateConj_involutive _ _ hq
  | succ n ih =>
    have h0 := admissible_head g hg
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · exact rotateConj_involutive _ _ hq
    · simp only [jacobiDeformAux,jacobiUndeformAux,Fin.cons_zero,Fin.cons_succ,rotateConj_involutive _ _ hq]
      exact congrFun (ih (jacobiPhaseStep q (g 0)) (phaseStep_normSq _ _ hq (inner_ne_one _ h0)) _ (admissible_tail g hg)) i

@[fun_prop] private theorem measurable_jacobiPhaseStep :
    Measurable (fun p : ℂ × ℂ =>jacobiPhaseStep p.1 p.2) := by unfold jacobiPhaseStep;fun_prop

@[fun_prop] theorem measurable_jacobiDeformAux (n : ℕ) :
    Measurable (fun p : ℂ×(Fin (n+1)→ℂ)=>jacobiDeformAux n p.1 p.2) := by
  induction n with
  | zero =>
    apply Measurable.of_eval
    intro i
    simp only [jacobiDeformAux]
    fun_prop
  | succ n ih =>
    let G : ℂ×(Fin (n+2)→ℂ)→ℂ := fun p=>p.1*star (p.2 0)
    have hG : Measurable G := by unfold G;fun_prop
    have htail : Measurable (fun p : ℂ×(Fin (n+2)→ℂ)=>fun i : Fin (n+1)=>p.2 i.succ) := by
      apply Measurable.of_eval
      intro i
      fun_prop
    have hp : Measurable (fun p=>jacobiPhaseStep p.1 (G p)) :=
      measurable_jacobiPhaseStep.comp (measurable_fst.prodMk hG)
    exact (measurable_consCoefficients n).comp (hG.prodMk (ih.comp (hp.prodMk htail)))

@[fun_prop] theorem measurable_jacobiUndeformAux (n : ℕ) :
    Measurable (fun p : ℂ×(Fin (n+1)→ℂ)=>jacobiUndeformAux n p.1 p.2) := by
  induction n with
  | zero =>
    apply Measurable.of_eval
    intro i
    simp only [jacobiUndeformAux]
    fun_prop
  | succ n ih =>
    let G : ℂ×(Fin (n+2)→ℂ)→ℂ := fun p=>p.1*star (p.2 0)
    have hG : Measurable G := by unfold G;fun_prop
    have htail : Measurable (fun p : ℂ×(Fin (n+2)→ℂ)=>fun i : Fin (n+1)=>p.2 i.succ) := by
      apply Measurable.of_eval
      intro i
      fun_prop
    have hp : Measurable (fun p : ℂ×(Fin (n+2)→ℂ)=>jacobiPhaseStep p.1 (p.2 0)) :=
      measurable_jacobiPhaseStep.comp (measurable_fst.prodMk (by fun_prop))
    exact (measurable_consCoefficients n).comp (hG.prodMk (ih.comp (hp.prodMk htail)))

@[fun_prop] theorem measurable_deformedVerblunskyParameters (n : ℕ) :
    Measurable (deformedVerblunskyParameters (n:=n)) :=
  (measurable_jacobiDeformAux n).comp (measurable_const.prodMk measurable_id)

@[fun_prop] theorem measurable_ordinaryVerblunskyParameters (n : ℕ) :
    Measurable (ordinaryVerblunskyParameters (n:=n)) :=
  (measurable_jacobiUndeformAux n).comp (measurable_const.prodMk measurable_id)

private theorem unitPhase_map (q : ℂ) (hq : Complex.normSq q=1) :
    ∃ Q : UN 1,∀ z : UN 1,un1Entry (Q*z⁻¹)=q*star (un1Entry z) := by
  have hn : ‖q‖=1 := by
    rw [Complex.normSq_eq_norm_sq] at hq
    nlinarith [norm_nonneg q]
  refine ⟨un1Scalar hn,fun z=>?_⟩
  rw [un1Entry_mul,un1Entry_scalar]
  rfl

/-- Conjugation followed by rotation preserves the actual radial
probability law, as a direct consequence of circle Haar invariance. -/
theorem complexDiskLaw_rotateConj (k : ℝ) (hk : 0<k) (q : ℂ) (hq : Complex.normSq q=1) :
    MeasurePreserving (fun z : ℂ=>q*star z) (complexDiskLaw k) (complexDiskLaw k) := by
  haveI := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one hk
  obtain ⟨Q,hQ⟩ := unitPhase_map q hq
  let F : ℝ×UN 1→ℂ := fun p=>(Real.sqrt p.1:ℂ)*un1Entry p.2
  let H : UN 1→UN 1 := fun z=>Q*z⁻¹
  have hH : MeasurePreserving H (unHaar 1) (unHaar 1) :=
    (measurePreserving_mul_left (unHaar 1) Q).comp (Measure.measurePreserving_inv (unHaar 1))
  let μ := (betaMeasure 1 k).prod (unHaar 1)
  have hF : Measurable F := by unfold F;fun_prop
  have hT : MeasurePreserving (Prod.map id H) μ μ :=
    (MeasurePreserving.id (betaMeasure 1 k)).prod hH
  have hrot : Measurable (fun z : ℂ=>q*star z) := by fun_prop
  refine ⟨hrot,?_⟩
  change Measure.map (fun z : ℂ=>q*star z) (Measure.map F μ)=Measure.map F μ
  rw [Measure.map_map hrot hF]
  have he : (fun z : ℂ=>q*star z)∘F=F∘Prod.map id H := by
    funext p
    change q*star ((Real.sqrt p.1:ℂ)*un1Entry p.2)=(Real.sqrt p.1:ℂ)*un1Entry (Q*p.2⁻¹)
    rw [hQ]
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [he,← Measure.map_map hF hT.measurable,hT.map_eq]

/-- The triangular deformation preserves the exact independent circular
beta probability law, including its terminal circle phase. -/
theorem jacobiDeformAux_preserving (s : ℝ) (hs : 0<s) (n : ℕ) (q : ℂ) (hq : Complex.normSq q=1) :
    MeasurePreserving (jacobiDeformAux n q) (circularCMVParameterLaw s n) (circularCMVParameterLaw s n) := by
  induction n generalizing q with
  | zero =>
    have hm : Measurable (jacobiDeformAux 0 q) :=
      (measurable_jacobiDeformAux 0).comp (measurable_const.prodMk measurable_id)
    refine ⟨hm,?_⟩
    obtain ⟨Q,hQ⟩ := unitPhase_map q hq
    let F : UN 1→Fin 1→ℂ := fun z _=>un1Entry z
    let H : UN 1→UN 1 := fun z=>Q*z⁻¹
    have hH : MeasurePreserving H (unHaar 1) (unHaar 1) :=
      (measurePreserving_mul_left (unHaar 1) Q).comp (Measure.measurePreserving_inv (unHaar 1))
    have hF : Measurable F := by
      apply Measurable.of_eval
      intro i
      exact continuous_un1Entry.measurable
    change Measure.map (jacobiDeformAux 0 q) (Measure.map F (unHaar 1))=Measure.map F (unHaar 1)
    rw [Measure.map_map hm hF]
    have he : jacobiDeformAux 0 q∘F=F∘H := by
      funext z i
      exact (hQ z).symm
    rw [he,← Measure.map_map hF hH.measurable,hH.map_eq]
  | succ n ih =>
    have hm : Measurable (jacobiDeformAux (n+1) q) :=
      (measurable_jacobiDeformAux (n+1)).comp (measurable_const.prodMk measurable_id)
    refine ⟨hm,?_⟩
    haveI := complexDiskLaw_probability (s*(n+1)) (by positivity)
    haveI := circularCMVParameterLaw_probability s hs n
    let μ := (complexDiskLaw (s*(n+1))).prod (circularCMVParameterLaw s n)
    let F : ℂ×(Fin (n+1)→ℂ)→Fin (n+2)→ℂ := fun p=>Fin.cons p.1 p.2
    let T : ℂ×(Fin (n+1)→ℂ)→ℂ×(Fin (n+1)→ℂ) :=
      fun p=>(q*star p.1,jacobiDeformAux n (jacobiPhaseStep q (q*star p.1)) p.2)
    have hgm : Measurable (fun p : ℂ×(Fin (n+1)→ℂ)=>jacobiDeformAux n (jacobiPhaseStep q (q*star p.1)) p.2) :=
      (measurable_jacobiDeformAux n).comp
        ((measurable_jacobiPhaseStep.comp (measurable_const.prodMk (by fun_prop))).prodMk measurable_snd)
    have hrot := complexDiskLaw_rotateConj (s*(n+1)) (by positivity) q hq
    have hT : MeasurePreserving T μ μ := hrot.skew_product hgm (by
      filter_upwards [complexDiskLaw_ae_inner (s*(n+1))] with z hz
      have hn : Complex.normSq (q*star z)<1 := by rwa [rotateConj_normSq _ _ hq]
      exact (ih (jacobiPhaseStep q (q*star z)) (phaseStep_normSq _ _ hq (inner_ne_one _ hn))).map_eq)
    change Measure.map (jacobiDeformAux (n+1) q) (Measure.map F μ)=Measure.map F μ
    rw [Measure.map_map hm (measurable_consCoefficients n)]
    have he : jacobiDeformAux (n+1) q∘F=F∘T := by
      funext p
      simp [Function.comp_def,F,T,jacobiDeformAux]
    rw [he,← Measure.map_map (measurable_consCoefficients n) hT.measurable,hT.map_eq]

theorem deformedVerblunsky_preserving (s : ℝ) (hs : 0<s) (n : ℕ) :
    MeasurePreserving (deformedVerblunskyParameters (n:=n))
      (circularCMVParameterLaw s n) (circularCMVParameterLaw s n) :=
  jacobiDeformAux_preserving s hs n 1 (by simp)

theorem circularCMVParameterLaw_ae_admissible (s : ℝ) (hs : 0<s) (n : ℕ) :
    ∀ᵐ a ∂circularCMVParameterLaw s n,AdmissibleCMV a := by
  rw [killipNenciuCircular_parameter_law s hs n,
    ae_map_iff (measurable_circleSpectralRawParameters n).aemeasurable (measurableSet_admissibleCMV n)]
  exact Filter.Eventually.of_forall fun p=>(circleSpectralParameters p).prop

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC
