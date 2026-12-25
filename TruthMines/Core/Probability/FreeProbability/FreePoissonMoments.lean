/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.MarchenkoPastur
public import TruthMines.Core.Probability.FreeProbability.RTransform
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Catalan

/-! # Free Poisson moment and cumulant identities

The actual real probability measures give normalized polynomial
expectations. The semicircular and shifted semicircular series and
the Marchenko–Pastur cumulants are related by the native formal
moment–cumulant equation, not by a putative formal distribution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries MeasureTheory Filter
open scoped BigOperators Topology ENNReal
namespace TruthMines.Core.Probability.FreeProbability
open STransform RTransform RootBlock MarchenkoPastur
open TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

theorem polynomial_eval_integrable (μ : Measure ℝ)
    (h : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ) (p : Polynomial ℂ) :
    Integrable (fun x : ℝ=>p.eval (x:ℂ)) μ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).congr
    exact ae_of_all _ (fun x=>by simp [Polynomial.eval_add])
  | monomial n c =>
    have hn : Integrable (fun x : ℝ=>((x^n:ℝ):ℂ)) μ := (h n).ofReal
    simpa only [Polynomial.eval_monomial,Complex.ofReal_pow] using hn.const_mul c

/-- The actual polynomial state of a real measure with integrable moments. -/
def polynomialLawState (μ : Measure ℝ) (h : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ) :
    Polynomial ℂ→ₗ[ℂ] ℂ where
  toFun p := ∫ x : ℝ,p.eval (x:ℂ) ∂μ
  map_add' p q := by
    simp only [Polynomial.eval_add]
    exact integral_add (polynomial_eval_integrable μ h p) (polynomial_eval_integrable μ h q)
  map_smul' c p := by
    simp only [Polynomial.eval_smul,smul_eq_mul,RingHom.id_apply]
    exact integral_const_mul c _

theorem polynomialLawState_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ) : polynomialLawState μ h 1=1 := by
  change (∫ x : ℝ,(1:Polynomial ℂ).eval (x:ℂ) ∂μ)=1
  simp

theorem polynomialLawState_X_pow (μ : Measure ℝ) (h : ∀ n : ℕ, Integrable (fun x : ℝ=>x^n) μ)
    (n : ℕ) : polynomialLawState μ h (Polynomial.X^n)=(((∫ x : ℝ,x^n ∂μ):ℝ):ℂ) := by
  change (∫ x : ℝ,(Polynomial.X^n : Polynomial ℂ).eval (x:ℂ) ∂μ)=_
  simp_rw [Polynomial.eval_pow,Polynomial.eval_X,← Complex.ofReal_pow]
  exact integral_complex_ofReal

theorem semicircleLaw_integrable_pow (r : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ=>x^n) (semicircleLaw r) := by
  have hc : Continuous (fun v : UN 1=>r*(2*(un1Entry v).re)) :=
    continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))
  rw [semicircleLaw,integrable_map_measure
    (show AEStronglyMeasurable (fun x : ℝ=>x^n) _ from (continuous_id.pow n).aestronglyMeasurable)
    hc.aemeasurable]
  exact (hc.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def semicircleState (r : ℝ) : Polynomial ℂ→ₗ[ℂ] ℂ :=
  polynomialLawState (semicircleLaw r) (semicircleLaw_integrable_pow r)

theorem semicircleState_one (r : ℝ) : semicircleState r 1=1 :=
  polynomialLawState_one _ _

def mpState (r : ℝ) (hr : 0≤r) : Polynomial ℂ→ₗ[ℂ] ℂ :=
  polynomialLawState (mpLaw r) (mpLaw_integrable_pow hr)

theorem mpState_one (r : ℝ) (hr : 0≤r) : mpState r hr 1=1 := by
  have := mpLaw_probability hr
  exact polynomialLawState_one _ _

private abbrev complexCatalanSeries : ℂ⟦X⟧ :=
  PowerSeries.map (Nat.castRingHom ℂ) PowerSeries.catalanSeries

private theorem complexCatalanSeries_quadratic :
    complexCatalanSeries=1+X*complexCatalanSeries^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℂ)) PowerSeries.catalanSeries_sq_mul_X_add_one
  rw [map_add,map_mul,map_pow,map_one,PowerSeries.map_X] at h
  change complexCatalanSeries^2*X+1=complexCatalanSeries at h
  calc
    _ = complexCatalanSeries^2*X+1 := h.symm
    _ = _ := by ring

private theorem semicircle_powerMoments (r : ℝ) :
    powerMoments (semicircleState r) Polynomial.X=
      PowerSeries.rescale (r:ℂ) (PowerSeries.subst (X^2 : ℂ⟦X⟧) complexCatalanSeries) := by
  ext n
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_subst_X_pow (by decide : (2:ℕ)≠0),
    powerMoments_coeff,semicircleState,polynomialLawState_X_pow]
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · have he : n=2*k := by omega
    rw [he,ite_eq_left (dvd_mul_right 2 k),Nat.mul_div_cancel_left _ (by decide : 0<2),
      semicircleLaw_even_moment]
    simp [complexCatalanSeries]
    ring
  · have he : n=2*k+1 := by omega
    rw [he,ite_eq_right (show ¬2∣2*k+1 by omega),semicircleLaw_odd_moment]
    simp

theorem semicircle_moment_quadratic (r : ℝ) :
    let G := powerMoments (semicircleState r) Polynomial.X
    G=1+PowerSeries.C ((r:ℂ)^2)*X^2*G^2 := by
  dsimp
  let hX := PowerSeries.HasSubst.X_pow (R:=ℂ) (by decide : (2:ℕ)≠0)
  have h := congrArg (PowerSeries.substAlgHom hX) complexCatalanSeries_quadratic
  simp only [map_add,map_one,map_mul,map_pow,PowerSeries.coe_substAlgHom,PowerSeries.subst_X hX] at h
  have h' := congrArg (PowerSeries.rescale (r:ℂ)) h
  rw [map_add,map_one,map_mul,map_pow,map_pow,PowerSeries.rescale_X,← semicircle_powerMoments] at h'
  convert h' using 1
  rw [mul_pow,← map_pow]

theorem semicircle_cumulantSeries (r : ℝ) :
    cumulantSeries (semicircleState r) Polynomial.X=PowerSeries.C ((r:ℂ)^2)*X^2 := by
  let φ := semicircleState r
  let F := reciprocalCauchy φ Polynomial.X
  let t := cauchyInverse φ (semicircleState_one r) Polynomial.X
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ Polynomial.X)
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero' (cauchyInverse_const φ (semicircleState_one r) Polynomial.X)
  apply subst_cancel_right F t _ _ hF ht (cauchyInverse_right φ (semicircleState_one r) Polynomial.X)
  rw [show (cumulantSeries φ Polynomial.X).subst F=momentSeries φ Polynomial.X from
    cumulantSeries_moment_equation φ (semicircleState_one r) Polynomial.X]
  rw [PowerSeries.subst_mul hF,PowerSeries.subst_C,PowerSeries.subst_pow hF,PowerSeries.subst_X hF]
  have h := semicircle_moment_quadratic r
  change powerMoments φ Polynomial.X=1+PowerSeries.C ((r:ℂ)^2)*X^2*(powerMoments φ Polynomial.X)^2 at h
  change powerMoments φ Polynomial.X-1=PowerSeries.C ((r:ℂ)^2)*(X*powerMoments φ Polynomial.X)^2
  rw [mul_pow]
  linear_combination h


section Translate
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem scalarCumulant_first (φ : A→ₗ[ℂ] ℂ) (a : A) :
    scalarCumulant φ a 1=φ a := by
  rw [scalarCumulant,show (univ : Finset (Fin 1))={0} by ext i; simp]
  exact freeCum_singleton φ _ _

theorem scalarCumulant_translate (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (c : ℂ)
    (n : ℕ) (hn : 1<n) :
    scalarCumulant φ (a+algebraMap ℂ A c) n=scalarCumulant φ a n := by
  classical
  let u : Fin n→A := fun _=>a
  let v : Fin n→A := fun _=>c • (1:A)
  let f := freeCumulantML φ n
  let W (t : Finset (Fin n)) := f (t.piecewise u v)
  have hzero (t : Finset (Fin n)) (ht : t≠univ) : W t=0 := by
    have hne : ∃ j : Fin n,j∉t := by
      by_contra! h
      exact ht (eq_univ_of_forall h)
    obtain ⟨j,hj⟩ := hne
    let z := t.piecewise u v
    have hz : z j=c • (1:A) := by simp [z,hj,v]
    have he : Function.update z j (c • (1:A))=z := by
      funext i
      by_cases hi : i=j
      · subst i; simp [hz]
      · simp [hi]
    change freeCum φ z univ=0
    rw [← he,freeCum_update_smul φ z j (mem_univ j),
      freeCum_unit φ hφ (Function.update z j 1) j (mem_univ _) (Function.update_self ..)
        (by simpa using hn),mul_zero]
  have hsum : (∑ t : Finset (Fin n),W t)=f u := by
    rw [sum_eq_single univ]
    · simp [W]
    · intro t _ hne; exact hzero t hne
    · simp
  have h := f.map_add_univ u v
  have hc : c • (1:A)=algebraMap ℂ A c := by rw [Algebra.smul_def,mul_one]
  change freeCum φ (fun _ : Fin n=>a+c • (1:A)) univ=∑ t,W t at h
  rw [hsum,hc] at h
  exact h

/-- Translation affects only the first scalar free cumulant. -/
theorem cumulantSeries_translate (φ : A→ₗ[ℂ] ℂ) (hφ : φ 1=1) (a : A) (c : ℂ) :
    cumulantSeries φ (a+algebraMap ℂ A c)=cumulantSeries φ a+PowerSeries.C c*X := by
  ext n
  rw [map_add,cumulantSeries_coeff,cumulantSeries_coeff,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
  rcases n with _|(_|n)
  · simp
  · have hc : c • (1:A)=algebraMap ℂ A c := by rw [Algebra.smul_def,mul_one]
    simp [scalarCumulant_first,← hc,hφ,smul_eq_mul]
  · simp only [Nat.succ_ne_zero,ite_false,show n+1+1≠1 by omega,mul_zero,add_zero]
    exact scalarCumulant_translate φ hφ a c (n+2) (by omega)

end Translate

def shiftedVariable (r : ℝ) : Polynomial ℂ :=
  Polynomial.X+Polynomial.C ((1+r^2:ℝ):ℂ)

theorem shiftedVariable_moment (r : ℝ) (n : ℕ) :
    semicircleState r (shiftedVariable r^n)=(((∫ v : UN 1,(shiftedCircle r v)^n ∂semicircleHaar):ℝ):ℂ) := by
  change (∫ x : ℝ,(shiftedVariable r^n).eval (x:ℂ) ∂semicircleLaw r)=_
  simp only [shiftedVariable,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    ← Complex.ofReal_add,← Complex.ofReal_pow]
  rw [integral_complex_ofReal,semicircleLaw,integral_map
    (show AEMeasurable (fun v : UN 1=>r*(2*(un1Entry v).re)) _ from
      (continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp continuous_un1Entry))).aemeasurable)
    (show AEStronglyMeasurable (fun x : ℝ=>(x+(1+r^2))^n) _ from
      ((continuous_id.add continuous_const).pow n).aestronglyMeasurable)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  congr 1
  unfold shiftedCircle
  ring

theorem shiftedVariable_cumulantSeries (r : ℝ) :
    cumulantSeries (semicircleState r) (shiftedVariable r)=
      PowerSeries.C ((1+r^2:ℝ):ℂ)*X+PowerSeries.C ((r:ℂ)^2)*X^2 := by
  unfold shiftedVariable
  rw [← Polynomial.algebraMap_eq, cumulantSeries_translate _ (semicircleState_one r),
    semicircle_cumulantSeries]
  exact add_comm _ _

theorem shiftedVariable_moment_quadratic (r : ℝ) :
    let H := powerMoments (semicircleState r) (shiftedVariable r)
    H=1+PowerSeries.C ((1+r^2:ℝ):ℂ)*X*H+PowerSeries.C ((r:ℂ)^2)*X^2*H^2 := by
  let φ := semicircleState r
  let a := shiftedVariable r
  let H := powerMoments φ a
  let F : ℂ⟦X⟧ := X*H
  have hF : PowerSeries.HasSubst F := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [F])
  have h := cumulantSeries_moment_equation φ (semicircleState_one r) a
  change (cumulantSeries (semicircleState r) (shiftedVariable r)).subst F=H-1 at h
  rw [shiftedVariable_cumulantSeries,PowerSeries.subst_add hF,PowerSeries.subst_mul hF,PowerSeries.subst_mul hF,
    PowerSeries.subst_C,PowerSeries.subst_C,PowerSeries.subst_pow hF,PowerSeries.subst_X hF] at h
  change H=1+PowerSeries.C ((1+r^2:ℝ):ℂ)*X*H+PowerSeries.C ((r:ℂ)^2)*X^2*H^2
  change PowerSeries.C ((1+r^2:ℝ):ℂ)*(X*H)+PowerSeries.C ((r:ℂ)^2)*(X*H)^2=H-1 at h
  rw [mul_pow] at h
  linear_combination -h


theorem mp_powerMoments (r : ℝ) (hr : 0≤r) :
    powerMoments (mpState r hr) Polynomial.X=
      1+PowerSeries.C ((r:ℂ)^2)*(X*powerMoments (semicircleState r) (shiftedVariable r)) := by
  ext n
  cases n with
  | zero =>
    rw [powerMoments_coeff,pow_zero,mpState_one,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  | succ n =>
    rw [powerMoments_coeff,mpState,polynomialLawState_X_pow,mpLaw_moment_succ hr,
      map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,powerMoments_coeff,
      PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero n),zero_add,shiftedVariable_moment]
    push_cast
    ring

/-- The exact formal quadratic equation of the Marchenko–Pastur law. -/
theorem mp_moment_equation (r : ℝ) (hr : 0≤r) :
    let M := powerMoments (mpState r hr) Polynomial.X
    (M-1)*(1-X*M)=PowerSeries.C ((r:ℂ)^2)*(X*M) := by
  let M := powerMoments (mpState r hr) Polynomial.X
  let H := powerMoments (semicircleState r) (shiftedVariable r)
  let c := PowerSeries.C ((r:ℂ)^2)
  have hM : M=1+c*(X*H) := mp_powerMoments r hr
  have hc : PowerSeries.C ((1+r^2:ℝ):ℂ)=1+c := by
    push_cast
    rw [map_add,map_one]
  have hH : H=1+(1+c)*X*H+c*X^2*H^2 := by
    have h := shiftedVariable_moment_quadratic r
    change H=1+PowerSeries.C ((1+r^2:ℝ):ℂ)*X*H+c*X^2*H^2 at h
    rw [hc] at h
    exact h
  have hdiff : M-1=c*(X*H) := by rw [hM]; abel
  have hrel : H*(1-X*M)=M := by
    rw [hM]
    linear_combination hH
  change (M-1)*(1-X*M)=c*(X*M)
  rw [hdiff]
  calc
    _ = c*X*(H*(1-X*M)) := by ring
    _ = _ := by rw [hrel]; ring

/-- The moment–cumulant equation singles out the full positive-order
geometric cumulant series for the actual probability measure. -/
theorem mp_cumulant_equation (r : ℝ) (hr : 0≤r) :
    (1-X)*cumulantSeries (mpState r hr) Polynomial.X=PowerSeries.C ((r:ℂ)^2)*X := by
  let φ := mpState r hr
  let M := powerMoments φ Polynomial.X
  let F := reciprocalCauchy φ Polynomial.X
  let t := cauchyInverse φ (mpState_one r hr) Polynomial.X
  let K := cumulantSeries φ Polynomial.X
  let c := PowerSeries.C ((r:ℂ)^2)
  have hF := PowerSeries.HasSubst.of_constantCoeff_zero' (reciprocalCauchy_const φ Polynomial.X)
  have ht := PowerSeries.HasSubst.of_constantCoeff_zero' (cauchyInverse_const φ (mpState_one r hr) Polynomial.X)
  change (1-X)*K=c*X
  apply subst_cancel_right F t _ _ hF ht (cauchyInverse_right φ (mpState_one r hr) Polynomial.X)
  have hK : K.subst F=M-1 := cumulantSeries_moment_equation φ (mpState_one r hr) Polynomial.X
  have hOne : (1:ℂ⟦X⟧).subst F=1 := by rw [← PowerSeries.coe_substAlgHom hF,map_one]
  rw [PowerSeries.subst_mul hF,PowerSeries.subst_sub hF,hOne,PowerSeries.subst_X hF,hK,
    PowerSeries.subst_mul hF,PowerSeries.subst_X hF]
  change (1-F)*(M-1)=(PowerSeries.C ((r:ℂ)^2)).subst F*F
  rw [PowerSeries.subst_C]
  change (1-X*M)*(M-1)=c*(X*M)
  rw [mul_comm (1-X*M)]
  exact mp_moment_equation r hr

/-- Every positive-order free cumulant of this actual
Marchenko–Pastur measure is the rate r². -/
theorem mpState_cumulant_succ (r : ℝ) (hr : 0≤r) (n : ℕ) :
    scalarCumulant (mpState r hr) Polynomial.X (n+1)=(r:ℂ)^2 := by
  let φ := mpState r hr
  have hrec (n : ℕ) : scalarCumulant φ Polynomial.X (n+1)-
      (if n=0 then 0 else scalarCumulant φ Polynomial.X n)=
      (r:ℂ)^2*(if n+1=1 then 1 else 0) := by
    have h := congrArg (PowerSeries.coeff (n+1)) (mp_cumulant_equation r hr)
    rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul,cumulantSeries_coeff,
      cumulantSeries_coeff,ite_eq_right (Nat.succ_ne_zero n),PowerSeries.coeff_C_mul,PowerSeries.coeff_X] at h
    exact h
  induction n with
  | zero => simpa using hrec 0
  | succ n ih =>
    have h := hrec (n+1)
    simp only [Nat.succ_ne_zero,ite_false,show n+1+1≠1 by omega,mul_zero] at h
    exact (sub_eq_zero.mp h).trans ih

theorem mpState_cumulant (r : ℝ) (hr : 0≤r) (n : ℕ) (hn : 0<n) :
    scalarCumulant (mpState r hr) Polynomial.X n=(r:ℂ)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact mpState_cumulant_succ r hr k

/-- Exact noncrossing-partition moment formula of the actual measure,
valid also for the empty word and rate zero. -/
theorem mpLaw_moments (r : ℝ) (hr : 0≤r) (n : ℕ) :
    (((∫ x : ℝ,x^n ∂mpLaw r):ℝ):ℂ)=
      ∑ P : NCPartition (univ : Finset (Fin n)),((r:ℂ)^2)^P.val.parts.card := by
  have h := moments_as_cumulants (univ : Finset (Fin n)) (mpState r hr) (mpState_one r hr) Polynomial.X
  rw [card_univ,Fintype.card_fin,mpState,polynomialLawState_X_pow] at h
  rw [← h]
  apply sum_congr rfl
  intro P _
  have hb (B : Finset (Fin n)) (hB : B∈P.val.parts) :
      freeCum (mpState r hr) (fun _=>Polynomial.X) B=(r:ℂ)^2 := by
    rw [freeCum_const_card]
    exact mpState_cumulant r hr _ (card_pos.mpr (P.val.nonempty_of_mem_parts hB))
  change (∏ B∈P.val.parts,freeCum (mpState r hr) (fun _=>Polynomial.X) B)=_
  rw [show (∏ B∈P.val.parts,freeCum (mpState r hr) (fun _=>Polynomial.X) B)=
      ∏ _∈P.val.parts,((r:ℂ)^2) from prod_congr rfl hb,prod_const]

end TruthMines.Core.Probability.FreeProbability
