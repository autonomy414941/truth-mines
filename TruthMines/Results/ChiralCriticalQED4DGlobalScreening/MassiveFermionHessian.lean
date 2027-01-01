/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveInverseDecay
import TruthMines.Core.Analysis.MatrixSmoothness.Basic
import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionBound
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Real derivatives of the actual massive fermion determinants

The finite-dimensional real Jacobi formula is applied to the original
Dirac matrices. Forward and reverse derivatives retain their oriented
boundary signs; distinct links have zero mixed matrix derivative.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset
open scoped BigOperators Matrix ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

section RealMatrixCalculus
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem matrixEntry_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {t : ℝ} (h : HasDerivAt A A' t) (i j : n) :
    HasDerivAt (fun s => A s i j) (A' i j) t := by
  let e : Matrix n n ℂ →L[ℝ] ℂ :=
    ⟨Matrix.entryLinearMap ℝ ℂ i j, (continuous_apply j).comp (continuous_apply i)⟩
  exact e.hasFDerivAt.comp_hasDerivAt t h

private theorem determinant_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {t : ℝ} (h : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).det) ((A t).adjugate*A').trace t := by
  classical
  have hd (σ : Equiv.Perm n) :=
    HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => matrixEntry_hasDerivAt h (σ i) i)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun σ : Equiv.Perm n => fun _ =>
      (hd σ).const_mul ((↑↑(Equiv.Perm.sign σ) : ℤ) : ℂ))
  have he : (∑ σ : Equiv.Perm n, (↑↑(Equiv.Perm.sign σ) : ℂ) *
      ∑ j : n, (∏ i ∈ (Finset.univ : Finset n).erase j, A t (σ i) i) • A' (σ j) j)
      = ((A t).adjugate*A').trace := by
    symm
    change (∑ j : n, (A t).adjugate.mulVec (fun i => A' i j) j) = _
    simp_rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, Matrix.det_apply',
      Matrix.updateCol_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    rw [← Finset.prod_erase_mul _ _ hj]
    simp only [smul_eq_mul]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  simpa only [Matrix.det_apply', he] using hsum

private theorem logNorm_hasDerivAt {z : ℝ → ℂ} {z' : ℂ} {t : ℝ}
    (h : HasDerivAt z z' t) (hz : z t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖z s‖) (z'/z t).re t := by
  have hp : ‖z t‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hlog := (h.norm_sq.log (pow_ne_zero 2 hp)).const_mul (1/2 : ℝ)
  have he : (fun s => (1/2 : ℝ)*Real.log (‖z s‖^2)) = fun s => Real.log ‖z s‖ := by
    funext s
    rw [Real.log_pow]
    ring
  rw [he] at hlog
  convert hlog using 1
  rw [Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem logDet_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {t : ℝ} (h : HasDerivAt A A' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun s => Real.log ‖(A s).det‖) ((A t)⁻¹*A').trace.re t := by
  have hn := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have ha : (A t).adjugate = (A t).det • (A t)⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hn.ne_zero, one_smul]
  have hd := logNorm_hasDerivAt (determinant_hasDerivAt h) hn.ne_zero
  rw [ha, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_div_cancel_left₀ _ hn.ne_zero] at hd
  exact hd

private theorem inverse_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {t : ℝ} (h : HasDerivAt A A' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹*A'*(A t)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hu
  have hi : HasFDerivAt (𝕜 := ℝ) Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) (A t) :=
    hu ▸ hasFDerivAt_ringInverse u
  have hh := hi.comp_hasDerivAt t h
  change HasDerivAt (fun s => Ring.inverse (A s))
    (-((↑u⁻¹ : Matrix n n ℂ)*A'*(↑u⁻¹ : Matrix n n ℂ))) t at hh
  have hunit : (A t)⁻¹ = (↑u⁻¹ : Matrix n n ℂ) := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  rw [hunit]
  simpa only [← Matrix.nonsing_inv_eq_ringInverse] using hh

private theorem traceRe_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {t : ℝ} (h : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).trace.re) A'.trace.re t := by
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i : n => fun _ =>
    matrixEntry_hasDerivAt h i i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs

end RealMatrixCalculus

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_affine (x v : E) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x

private theorem fderiv_eq_curve {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E→F} {x v : E} {y : F} (hd : DifferentiableAt ℝ f x)
    (hh : HasDerivAt (fun t : ℝ => f (x+t • v)) y 0) :
    fderiv ℝ f x v = y := by
  have hf : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) := by
    simpa using hd.hasFDerivAt
  exact (hf.comp_hasDerivAt 0 (hasDerivAt_affine x v)).unique hh

end Directional

section PhaseCalculus
open scoped Matrix.Norms.L2Operator

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The row site of a forward (false) or reverse (true) oriented
link insertion. -/
def derivativeLinkRow (p : Link4D L) (e : Bool) : Site4D L :=
  if e then shiftSite p.1 p.2 else p.1

/-- The corresponding column site. -/
def derivativeLinkCol (p : Link4D L) (e : Bool) : Site4D L :=
  if e then p.1 else shiftSite p.1 p.2

def phaseDirection (e : Bool) : ℂ := if e then -Complex.I else Complex.I

def orientedPhase (θ : NoncompactGaugeConfig L) (p : Link4D L) (e : Bool) : ℂ :=
  antiperiodicSign p.1 p.2 * Complex.exp ((θ p : ℂ)*phaseDirection e)

omit [∀ μ, NeZero (L μ)] in
private theorem orientedPhase_false (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    orientedPhase θ p false = antiperiodicLinks 1 θ p := by
  simp [orientedPhase,phaseDirection,antiperiodicLinks,linkU1]

omit [∀ μ, NeZero (L μ)] in
private theorem orientedPhase_true (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    orientedPhase θ p true = star (antiperiodicLinks 1 θ p) := by
  rcases p with ⟨x,μ⟩
  rw [antiperiodicLinks,star_mul,antiperiodicSign_star]
  change antiperiodicSign x μ * Complex.exp ((θ (x,μ):ℂ)*(-Complex.I)) =
    (starRingEnd ℂ) (linkU1 1 θ x μ) * antiperiodicSign x μ
  rw [mul_comm ((starRingEnd ℂ) (linkU1 1 θ x μ))]
  congr 1
  simp [linkU1,← Complex.exp_conj]

private theorem orientedPhase_contDiff (p : Link4D L) (e : Bool) :
    ContDiff ℝ 2 (fun θ : NoncompactGaugeConfig L => orientedPhase θ p e) := by
  have he : ContDiff ℝ 2 (fun θ : NoncompactGaugeConfig L => (θ p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Link4D L => ℝ) p)
  exact contDiff_const.mul ((he.mul contDiff_const).cexp)

omit [∀ μ, NeZero (L μ)] in
private theorem orientedPhase_curve (θ v : NoncompactGaugeConfig L) (p : Link4D L) (e : Bool) :
    HasDerivAt (fun t : ℝ => orientedPhase (θ+t • v) p e)
      (((v p : ℝ) : ℂ)*phaseDirection e*orientedPhase θ p e) 0 := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).mul_const (v p) |>.const_add (θ p))
  have hh := ((h.mul_const (phaseDirection e)).cexp).const_mul
    (antiperiodicSign p.1 p.2)
  convert hh using 1
  · funext t
    simp [orientedPhase,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  · simp [orientedPhase]
    ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private def phaseMatrix (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (θ : NoncompactGaugeConfig L) : Matrix n n ℂ :=
  M + ∑ p : Link4D L, ∑ e : Bool, orientedPhase θ p e • C p e

def phaseMatrixFirst (C : Link4D L → Bool → Matrix n n ℂ)
    (θ v : NoncompactGaugeConfig L) : Matrix n n ℂ :=
  ∑ p : Link4D L, ∑ e : Bool, ((v p : ℂ)*phaseDirection e*orientedPhase θ p e) • C p e

def phaseMatrixSecond (C : Link4D L → Bool → Matrix n n ℂ)
    (θ w v : NoncompactGaugeConfig L) : Matrix n n ℂ :=
  ∑ p : Link4D L, ∑ e : Bool,
    ((v p : ℂ)*phaseDirection e*((w p : ℂ)*phaseDirection e*orientedPhase θ p e)) • C p e

private theorem phaseMatrix_contDiff (M : Matrix n n ℂ)
    (C : Link4D L → Bool → Matrix n n ℂ) : ContDiff ℝ 2 (phaseMatrix M C) := by
  refine contDiff_const.add (ContDiff.sum fun p _ => ContDiff.sum fun e _ => ?_)
  exact (orientedPhase_contDiff p e).smul contDiff_const

private theorem phaseMatrix_curve (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (θ v : NoncompactGaugeConfig L) :
    HasDerivAt (fun t : ℝ => phaseMatrix M C (θ+t • v)) (phaseMatrixFirst C θ v) 0 := by
  exact (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun e _ =>
    (orientedPhase_curve θ v p e).smul_const (C p e)).const_add M

private theorem phaseMatrixFirst_curve (C : Link4D L → Bool → Matrix n n ℂ)
    (θ w v : NoncompactGaugeConfig L) :
    HasDerivAt (fun t : ℝ => phaseMatrixFirst C (θ+t • w) v) (phaseMatrixSecond C θ w v) 0 := by
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun e _ =>
    ((orientedPhase_curve θ w p e).const_mul ((v p : ℂ)*phaseDirection e)).smul_const (C p e)

private def phaseAction (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (flavor : ℝ) (θ : NoncompactGaugeConfig L) : ℝ :=
  -flavor*Real.log ‖(phaseMatrix M C θ).det‖

private theorem phaseAction_contDiff (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (flavor : ℝ) (hu : ∀ θ, IsUnit (phaseMatrix M C θ)) :
    ContDiff ℝ 2 (phaseAction M C flavor) := by
  have h : ContDiff ℝ 2 (phaseMatrix M C) := phaseMatrix_contDiff M C
  have hd : ContDiff ℝ 2 (fun θ => (phaseMatrix M C θ).det) :=
    TruthMines.Core.Analysis.MatrixSmoothness.contDiff_det fun i j => by
      let e : Matrix n n ℂ →L[ℝ] ℂ :=
        ⟨Matrix.entryLinearMap ℝ ℂ i j, (continuous_apply j).comp (continuous_apply i)⟩
      exact e.contDiff.comp h
  refine contDiff_iff_contDiffAt.mpr fun θ => ?_
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp (hu θ)).ne_zero
  have hnorm := hd.contDiffAt.norm ℂ hn
  exact contDiffAt_const.mul (hnorm.log (norm_ne_zero_iff.mpr hn))

private theorem phaseAction_first (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (flavor : ℝ) (hu : ∀ θ, IsUnit (phaseMatrix M C θ)) (θ v : NoncompactGaugeConfig L) :
    fderiv ℝ (phaseAction M C flavor) θ v =
      -flavor*((phaseMatrix M C θ)⁻¹*phaseMatrixFirst C θ v).trace.re := by
  apply fderiv_eq_curve
    ((phaseAction_contDiff M C flavor hu).contDiffAt.differentiableAt (by norm_num))
  have h := (logDet_hasDerivAt (phaseMatrix_curve M C θ v) (by simpa using hu θ)).const_mul (-flavor)
  simpa only [phaseAction,zero_smul,add_zero] using h

private theorem phaseAction_second (M : Matrix n n ℂ) (C : Link4D L → Bool → Matrix n n ℂ)
    (flavor : ℝ) (hu : ∀ θ, IsUnit (phaseMatrix M C θ)) (θ w v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ (phaseAction M C flavor) t v) θ w =
      flavor*(((phaseMatrix M C θ)⁻¹*phaseMatrixFirst C θ w*
        (phaseMatrix M C θ)⁻¹*phaseMatrixFirst C θ v) -
        (phaseMatrix M C θ)⁻¹*phaseMatrixSecond C θ w v).trace.re := by
  have hc := phaseAction_contDiff M C flavor hu
  have hD : ContDiff ℝ 1 (fderiv ℝ (phaseAction M C flavor)) :=
    hc.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fun t => fderiv ℝ (phaseAction M C flavor) t v) θ :=
    (hD.clm_apply (contDiff_const (c := v))).contDiffAt.differentiableAt (by norm_num)
  have hi := inverse_hasDerivAt (phaseMatrix_curve M C θ w) (by simpa using hu θ)
  have hprod := hi.mul (phaseMatrixFirst_curve C θ w v)
  have htr := (traceRe_hasDerivAt hprod).const_mul (-flavor)
  apply fderiv_eq_curve hdiff
  convert htr using 1
  · funext t
    rw [phaseAction_first M C flavor hu]
    rfl
  · simp only [zero_smul,add_zero,neg_mul,Matrix.trace_add,Matrix.trace_neg,
      Matrix.trace_sub,Complex.neg_re,Complex.add_re,Complex.sub_re]
    ring

/-- Unit direction in the real link-coordinate space. -/
def singleLinkDirection (p : Link4D L) : NoncompactGaugeConfig L :=
  Pi.single p 1

omit [Fintype n] [DecidableEq n] in
private theorem phaseMatrixFirst_single (C : Link4D L → Bool → Matrix n n ℂ)
    (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    phaseMatrixFirst C θ (singleLinkDirection p) =
      ∑ e : Bool, (phaseDirection e*orientedPhase θ p e) • C p e := by
  classical
  unfold phaseMatrixFirst
  rw [Finset.sum_eq_single p]
  · simp [singleLinkDirection]
  · intro q _ hq
    simp [singleLinkDirection,Pi.single_eq_of_ne hq]
  · simp

omit [Fintype n] [DecidableEq n] in
private theorem phaseMatrixSecond_distinct (C : Link4D L → Bool → Matrix n n ℂ)
    (θ : NoncompactGaugeConfig L) (p q : Link4D L) (hpq : p ≠ q) :
    phaseMatrixSecond C θ (singleLinkDirection p) (singleLinkDirection q) = 0 := by
  classical
  unfold phaseMatrixSecond
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : j = p
  · subst j
    simp [singleLinkDirection,Pi.single_eq_of_ne hpq]
  · simp [singleLinkDirection,Pi.single_eq_of_ne h]
end PhaseCalculus

section NativeDirac
open scoped Matrix.Norms.L2Operator

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def embedSpinBlock (x y : Site4D L) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  fun a b => if a.1=x ∧ b.1=y then B a.2 b.2 else 0

def wilsonPhaseBlock (κ : ℝ) (p : Link4D L) (e : Bool) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (-(κ : ℂ)) • (if e then (1 : Matrix (Fin 4) (Fin 4) ℂ)-euclideanGamma p.2
    else 1+euclideanGamma p.2)

def wilsonPhaseCoefficient (κ : ℝ) (p : Link4D L) (e : Bool) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  embedSpinBlock (derivativeLinkRow p e) (derivativeLinkCol p e) (wilsonPhaseBlock κ p e)

def staggeredPhaseCoefficient (p : Link4D L) (e : Bool) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  Matrix.single (derivativeLinkRow p e) (derivativeLinkCol p e)
    ((if e then (-1/2 : ℂ) else 1/2) * (staggeredEta (derivativeLinkRow p e) p.2 : ℂ))

private theorem wilsonDirac_phaseMatrix (κ : ℝ) (θ : NoncompactGaugeConfig L) :
    wilsonDiracMatrix L κ 1 θ = phaseMatrix 1 (wilsonPhaseCoefficient κ) θ := by
  classical
  rw [wilsonDiracMatrix_eq_linkMatrix]
  ext a b
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  simp only [wilsonLinkMatrix,phaseMatrix,Matrix.add_apply,Matrix.one_apply,
    Matrix.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    Matrix.smul_apply,smul_eq_mul,orientedPhase_false,orientedPhase_true,
    wilsonPhaseCoefficient,embedSpinBlock,derivativeLinkRow,derivativeLinkCol,
    wilsonPhaseBlock,ite_true,Bool.false_eq_true,ite_false]
  rw [Finset.sum_comm,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single y,Finset.sum_eq_single x]
  · simp only [eq_self,true_and,and_true]
    by_cases h₁ : y=shiftSite x μ <;> by_cases h₂ : x=shiftSite y μ
    · simp only [ite_eq_left h₁,ite_eq_left h₂]
      ring
    · simp only [ite_eq_left h₁,ite_eq_right h₂,mul_zero,zero_add,add_zero]
      ring
    · simp only [ite_eq_right h₁,ite_eq_left h₂,mul_zero,zero_add,add_zero]
      ring
    · simp [ite_eq_right h₁,ite_eq_right h₂]
  · intro z _ hz
    simp only [Ne.symm hz,false_and,ite_false,mul_zero]
  · simp
  · intro z _ hz
    simp only [Ne.symm hz,and_false,ite_false,mul_zero]
  · simp

private theorem staggeredDirac_phaseMatrix (m : ℝ) (θ : NoncompactGaugeConfig L) :
    staggeredDiracMatrix L m 1 θ =
      phaseMatrix ((m : ℂ) • (1 : Matrix (Site4D L) (Site4D L) ℂ)) staggeredPhaseCoefficient θ := by
  classical
  rw [staggeredDiracMatrix_eq_linkMatrix]
  ext x y
  simp only [staggeredLinkMatrix,phaseMatrix,Matrix.add_apply,Matrix.one_apply,
    Matrix.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    Matrix.smul_apply,smul_eq_mul,orientedPhase_false,orientedPhase_true,
    staggeredPhaseCoefficient,derivativeLinkRow,derivativeLinkCol,
    Matrix.single_apply,ite_true,Bool.false_eq_true,ite_false]
  rw [Finset.sum_comm,Finset.mul_sum]
  have hm : (if x=y then (m:ℂ) else 0) = (m:ℂ)*(if x=y then 1 else 0) := by
    split <;> simp
  rw [hm]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_eq_single y,Finset.sum_eq_single x]
  · simp only [eq_self,true_and,and_true]
    by_cases h₁ : y=shiftSite x μ <;> by_cases h₂ : x=shiftSite y μ
    · simp only [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₁.symm,ite_eq_left h₂.symm]
      rw [← h₂]
      push_cast
      ring
    · simp only [ite_eq_left h₁,ite_eq_right h₂,ite_eq_left h₁.symm,ite_eq_right (Ne.symm h₂),mul_zero,zero_add,sub_zero]
      push_cast
      ring
    · simp only [ite_eq_right h₁,ite_eq_left h₂,ite_eq_right (Ne.symm h₁),ite_eq_left h₂.symm,mul_zero,add_zero,zero_sub]
      rw [← h₂]
      push_cast
      ring
    · simp [ite_eq_right h₁,ite_eq_right h₂,ite_eq_right (Ne.symm h₁),ite_eq_right (Ne.symm h₂)]
  · intro z _ hz
    simp only [hz,false_and,ite_false,mul_zero]
  · simp
  · intro z _ hz
    simp only [hz,and_false,ite_false,mul_zero]
  · simp

private theorem wilsonDirac_phaseMatrix_fun (κ : ℝ) :
    wilsonDiracMatrix L κ 1 = phaseMatrix 1 (wilsonPhaseCoefficient κ) :=
  funext (wilsonDirac_phaseMatrix κ)

private theorem staggeredDirac_phaseMatrix_fun (m : ℝ) :
    staggeredDiracMatrix L m 1 =
      phaseMatrix ((m : ℂ) • (1 : Matrix (Site4D L) (Site4D L) ℂ)) staggeredPhaseCoefficient :=
  funext (staggeredDirac_phaseMatrix m)

/-- Real massive Wilson action with the reviewed even-flavor convention. -/
def wilsonEffectiveAction (κ : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L) : ℝ :=
  -(2*(Nf:ℝ))*Real.log ‖(wilsonDiracMatrix L κ 1 θ).det‖

/-- Real massive staggered action. -/
def staggeredEffectiveAction (m : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L) : ℝ :=
  -(Nf:ℝ)*Real.log ‖(staggeredDiracMatrix L m 1 θ).det‖

private theorem wilsonEffectiveAction_phaseAction (κ : ℝ) (Nf : ℕ) :
    wilsonEffectiveAction (L := L) κ Nf = phaseAction 1 (wilsonPhaseCoefficient κ) (2*(Nf:ℝ)) := by
  funext θ
  rw [wilsonEffectiveAction,wilsonDirac_phaseMatrix]
  rfl

private theorem staggeredEffectiveAction_phaseAction (m : ℝ) (Nf : ℕ) :
    staggeredEffectiveAction (L := L) m Nf =
      phaseAction ((m:ℂ) • (1 : Matrix (Site4D L) (Site4D L) ℂ)) staggeredPhaseCoefficient (Nf:ℝ) := by
  funext θ
  rw [staggeredEffectiveAction,staggeredDirac_phaseMatrix]
  rfl

/-- Actual directional first matrix variation. -/
def wilsonDiracFirst (κ : ℝ) (θ v : NoncompactGaugeConfig L) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  phaseMatrixFirst (wilsonPhaseCoefficient κ) θ v

def staggeredDiracFirst (θ v : NoncompactGaugeConfig L) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  phaseMatrixFirst staggeredPhaseCoefficient θ v

/-- Actual mixed second matrix variation, with the local term retained. -/
def wilsonDiracSecond (κ : ℝ) (θ w v : NoncompactGaugeConfig L) :
    Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ :=
  phaseMatrixSecond (wilsonPhaseCoefficient κ) θ w v

def staggeredDiracSecond (θ w v : NoncompactGaugeConfig L) :
    Matrix (Site4D L) (Site4D L) ℂ :=
  phaseMatrixSecond staggeredPhaseCoefficient θ w v

private theorem wilsonDirac_smooth (κ : ℝ) :
    ContDiff ℝ 2 (wilsonDiracMatrix L κ 1) := by
  rw [wilsonDirac_phaseMatrix_fun]
  exact phaseMatrix_contDiff 1 (wilsonPhaseCoefficient κ)

private theorem staggeredDirac_smooth (m : ℝ) :
    ContDiff ℝ 2 (staggeredDiracMatrix L m 1) := by
  rw [staggeredDirac_phaseMatrix_fun]
  exact phaseMatrix_contDiff _ staggeredPhaseCoefficient

theorem wilsonDiracFirst_eq_fderiv (κ : ℝ) (θ v : NoncompactGaugeConfig L) :
    fderiv ℝ (wilsonDiracMatrix L κ 1) θ v = wilsonDiracFirst κ θ v := by
  apply fderiv_eq_curve ((wilsonDirac_smooth (L := L) κ).contDiffAt.differentiableAt (by norm_num))
  simp_rw [wilsonDirac_phaseMatrix]
  exact phaseMatrix_curve _ _ θ v

theorem staggeredDiracFirst_eq_fderiv (m : ℝ) (θ v : NoncompactGaugeConfig L) :
    fderiv ℝ (staggeredDiracMatrix L m 1) θ v = staggeredDiracFirst θ v := by
  apply fderiv_eq_curve ((staggeredDirac_smooth (L := L) m).contDiffAt.differentiableAt (by norm_num))
  simp_rw [staggeredDirac_phaseMatrix]
  exact phaseMatrix_curve _ _ θ v

theorem wilsonDiracSecond_eq_fderiv (κ : ℝ) (θ w v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ (wilsonDiracMatrix L κ 1) t v) θ w =
      wilsonDiracSecond κ θ w v := by
  have hh : ContDiff ℝ 1 (fderiv ℝ (wilsonDiracMatrix L κ 1)) :=
    (wilsonDirac_smooth κ).fderiv_right (by norm_num)
  apply fderiv_eq_curve ((hh.clm_apply (contDiff_const (c := v))).contDiffAt.differentiableAt (by norm_num))
  simp_rw [wilsonDiracFirst_eq_fderiv]
  exact phaseMatrixFirst_curve _ θ w v

theorem staggeredDiracSecond_eq_fderiv (m : ℝ) (θ w v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ (staggeredDiracMatrix L m 1) t v) θ w =
      staggeredDiracSecond θ w v := by
  have hh : ContDiff ℝ 1 (fderiv ℝ (staggeredDiracMatrix L m 1)) :=
    (staggeredDirac_smooth m).fderiv_right (by norm_num)
  apply fderiv_eq_curve ((hh.clm_apply (contDiff_const (c := v))).contDiffAt.differentiableAt (by norm_num))
  simp_rw [staggeredDiracFirst_eq_fderiv]
  exact phaseMatrixFirst_curve _ θ w v

theorem wilsonEffectiveAction_contDiff (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ) :
    ContDiff ℝ 2 (wilsonEffectiveAction (L := L) κ Nf) := by
  rw [wilsonEffectiveAction_phaseAction]
  exact phaseAction_contDiff _ _ _ fun θ => by
    rw [← wilsonDirac_phaseMatrix]
    exact wilsonDirac_isUnit κ hκ θ

theorem staggeredEffectiveAction_contDiff (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ) :
    ContDiff ℝ 2 (staggeredEffectiveAction (L := L) m Nf) := by
  rw [staggeredEffectiveAction_phaseAction]
  exact phaseAction_contDiff _ _ _ fun θ => by
    rw [← staggeredDirac_phaseMatrix]
    exact staggeredDirac_isUnit hEven m hm θ

theorem wilsonEffectiveAction_first (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ v : NoncompactGaugeConfig L) :
    fderiv ℝ (wilsonEffectiveAction κ Nf) θ v =
      -(2*(Nf:ℝ))*((wilsonDiracMatrix L κ 1 θ)⁻¹*wilsonDiracFirst κ θ v).trace.re := by
  rw [wilsonEffectiveAction_phaseAction,wilsonDirac_phaseMatrix]
  unfold wilsonDiracFirst
  exact phaseAction_first _ _ _ (fun θ => by
    rw [← wilsonDirac_phaseMatrix]; exact wilsonDirac_isUnit κ hκ θ) θ v

theorem staggeredEffectiveAction_first (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (θ v : NoncompactGaugeConfig L) :
    fderiv ℝ (staggeredEffectiveAction m Nf) θ v =
      -(Nf:ℝ)*((staggeredDiracMatrix L m 1 θ)⁻¹*staggeredDiracFirst θ v).trace.re := by
  rw [staggeredEffectiveAction_phaseAction,staggeredDirac_phaseMatrix]
  unfold staggeredDiracFirst
  exact phaseAction_first _ _ _ (fun θ => by
    rw [← staggeredDirac_phaseMatrix]; exact staggeredDirac_isUnit hEven m hm θ) θ v

theorem wilsonEffectiveAction_second (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ w v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ (wilsonEffectiveAction κ Nf) t v) θ w =
      (2*(Nf:ℝ))*(((wilsonDiracMatrix L κ 1 θ)⁻¹*wilsonDiracFirst κ θ w*
        (wilsonDiracMatrix L κ 1 θ)⁻¹*wilsonDiracFirst κ θ v) -
        (wilsonDiracMatrix L κ 1 θ)⁻¹*wilsonDiracSecond κ θ w v).trace.re := by
  rw [wilsonEffectiveAction_phaseAction,wilsonDirac_phaseMatrix]
  unfold wilsonDiracFirst wilsonDiracSecond
  exact phaseAction_second _ _ _ (fun θ => by
    rw [← wilsonDirac_phaseMatrix]; exact wilsonDirac_isUnit κ hκ θ) θ w v

theorem staggeredEffectiveAction_second (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (θ w v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun t => fderiv ℝ (staggeredEffectiveAction m Nf) t v) θ w =
      (Nf:ℝ)*(((staggeredDiracMatrix L m 1 θ)⁻¹*staggeredDiracFirst θ w*
        (staggeredDiracMatrix L m 1 θ)⁻¹*staggeredDiracFirst θ v) -
        (staggeredDiracMatrix L m 1 θ)⁻¹*staggeredDiracSecond θ w v).trace.re := by
  rw [staggeredEffectiveAction_phaseAction,staggeredDirac_phaseMatrix]
  unfold staggeredDiracFirst staggeredDiracSecond
  exact phaseAction_second _ _ _ (fun θ => by
    rw [← staggeredDirac_phaseMatrix]; exact staggeredDirac_isUnit hEven m hm θ) θ w v

theorem wilsonDiracSecond_distinct (κ : ℝ) (θ : NoncompactGaugeConfig L)
    (p q : Link4D L) (hpq : p≠q) :
    wilsonDiracSecond κ θ (singleLinkDirection p) (singleLinkDirection q) = 0 :=
  phaseMatrixSecond_distinct _ θ p q hpq

theorem staggeredDiracSecond_distinct (θ : NoncompactGaugeConfig L)
    (p q : Link4D L) (hpq : p≠q) :
    staggeredDiracSecond θ (singleLinkDirection p) (singleLinkDirection q) = 0 :=
  phaseMatrixSecond_distinct _ θ p q hpq

/-- Genuine mixed link derivative of the real effective action. -/
def wilsonLinkHessian (κ : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L) (p q : Link4D L) : ℝ :=
  fderiv ℝ (fun t => fderiv ℝ (wilsonEffectiveAction κ Nf) t (singleLinkDirection q))
    θ (singleLinkDirection p)

def staggeredLinkHessian (m : ℝ) (Nf : ℕ) (θ : NoncompactGaugeConfig L) (p q : Link4D L) : ℝ :=
  fderiv ℝ (fun t => fderiv ℝ (staggeredEffectiveAction m Nf) t (singleLinkDirection q))
    θ (singleLinkDirection p)

end NativeDirac

section EndpointDerivatives

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Real derivative's oriented spin block, including the original
antiperiodic sign on the phase. -/
def wilsonLinkDerivativeBlock (κ : ℝ) (θ : NoncompactGaugeConfig L)
    (p : Link4D L) (e : Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  (phaseDirection e*orientedPhase θ p e) • wilsonPhaseBlock κ p e

omit [∀ μ, NeZero (L μ)] in
theorem wilsonLinkDerivativeBlock_forward (κ : ℝ) (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    wilsonLinkDerivativeBlock κ θ p false =
      (-(κ:ℂ)*Complex.I*antiperiodicLinks 1 θ p) • ((1 : Matrix (Fin 4) (Fin 4) ℂ)+euclideanGamma p.2) := by
  simp only [wilsonLinkDerivativeBlock,phaseDirection,Bool.false_eq_true,ite_false,orientedPhase_false,
    wilsonPhaseBlock,smul_smul]
  congr 1
  ring

omit [∀ μ, NeZero (L μ)] in
theorem wilsonLinkDerivativeBlock_reverse (κ : ℝ) (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    wilsonLinkDerivativeBlock κ θ p true =
      ((κ:ℂ)*Complex.I*star (antiperiodicLinks 1 θ p)) • ((1 : Matrix (Fin 4) (Fin 4) ℂ)-euclideanGamma p.2) := by
  simp only [wilsonLinkDerivativeBlock,phaseDirection,ite_true,orientedPhase_true,
    wilsonPhaseBlock,smul_smul]
  congr 1
  ring

/-- The scalar staggered derivative at a true oriented endpoint. -/
def staggeredLinkDerivativeEntry (θ : NoncompactGaugeConfig L) (p : Link4D L) (e : Bool) : ℂ :=
  phaseDirection e*orientedPhase θ p e*
    ((if e then (-1/2 : ℂ) else 1/2)*(staggeredEta (derivativeLinkRow p e) p.2 : ℂ))

omit [∀ μ, NeZero (L μ)] in
theorem staggeredLinkDerivativeEntry_forward (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    staggeredLinkDerivativeEntry θ p false =
      (Complex.I/2)*(staggeredEta p.1 p.2:ℂ)*antiperiodicLinks 1 θ p := by
  simp [staggeredLinkDerivativeEntry,phaseDirection,orientedPhase_false,derivativeLinkRow]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem staggeredLinkDerivativeEntry_reverse (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    staggeredLinkDerivativeEntry θ p true =
      (Complex.I/2)*(staggeredEta (shiftSite p.1 p.2) p.2:ℂ)*star (antiperiodicLinks 1 θ p) := by
  simp [staggeredLinkDerivativeEntry,phaseDirection,orientedPhase_true,derivativeLinkRow]
  ring

omit [∀ μ, NeZero (L μ)] in
private theorem smul_embedSpinBlock (c : ℂ) (x y : Site4D L) (B : Matrix (Fin 4) (Fin 4) ℂ) :
    c • embedSpinBlock x y B = embedSpinBlock x y (c • B) := by
  ext a b
  simp [embedSpinBlock,Matrix.smul_apply,smul_eq_mul,mul_ite]

private theorem wilsonDiracFirst_single (κ : ℝ) (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    wilsonDiracFirst κ θ (singleLinkDirection p) =
      ∑ e : Bool, embedSpinBlock (derivativeLinkRow p e) (derivativeLinkCol p e)
        (wilsonLinkDerivativeBlock κ θ p e) := by
  rw [wilsonDiracFirst,phaseMatrixFirst_single]
  simp only [wilsonPhaseCoefficient,wilsonLinkDerivativeBlock,smul_embedSpinBlock]

private theorem staggeredDiracFirst_single (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    staggeredDiracFirst θ (singleLinkDirection p) =
      ∑ e : Bool, Matrix.single (derivativeLinkRow p e) (derivativeLinkCol p e)
        (staggeredLinkDerivativeEntry θ p e) := by
  rw [staggeredDiracFirst,phaseMatrixFirst_single]
  simp only [staggeredPhaseCoefficient,staggeredLinkDerivativeEntry,Matrix.smul_single,smul_eq_mul]

/-- Actual spin block of a full Wilson matrix, with the site row and column
in the order appearing in its entries. -/
def wilsonSiteBlock (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)
    (x y : Site4D L) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => S (x,i) (y,j)

private theorem mul_embedSpinBlock_apply
    (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)
    (r c : Site4D L) (B : Matrix (Fin 4) (Fin 4) ℂ)
    (x y : Site4D L) (i j : Fin 4) :
    (S*embedSpinBlock r c B) (x,i) (y,j) =
      if y=c then (wilsonSiteBlock S x r*B) i j else 0 := by
  classical
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,embedSpinBlock,wilsonSiteBlock]
  by_cases hy : y=c
  · simp only [hy,and_true,ite_true,mul_ite,mul_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · simp [hy]

private theorem spinEndpointTrace
    (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ)
    (r c r' c' : Site4D L) (B B' : Matrix (Fin 4) (Fin 4) ℂ) :
    (S*embedSpinBlock r c B*S*embedSpinBlock r' c' B').trace =
      ((wilsonSiteBlock S c' r*B)*(wilsonSiteBlock S c r'*B')).trace := by
  classical
  rw [Matrix.mul_assoc (S*embedSpinBlock r c B) S]
  change (∑ a : Site4D L × Fin 4, ∑ b : Site4D L × Fin 4,
    (S*embedSpinBlock r c B) a b * (S*embedSpinBlock r' c' B') b a) =
    ∑ i : Fin 4, ∑ j : Fin 4, (wilsonSiteBlock S c' r*B) i j*(wilsonSiteBlock S c r'*B') j i
  simp only [Fintype.sum_prod_type,mul_embedSpinBlock_apply]
  simp_rw [mul_ite,ite_mul,mul_zero,zero_mul]
  rw [Finset.sum_eq_single c']
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

private theorem scalarEndpointTrace (S : Matrix (Site4D L) (Site4D L) ℂ)
    (r c r' c' : Site4D L) (a b : ℂ) :
    (S*Matrix.single r c a*S*Matrix.single r' c' b).trace =
      S c' r*a*S c r'*b := by
  rw [Matrix.trace_mul_single,Matrix.mul_apply,Finset.sum_eq_single c]
  · rw [Matrix.mul_single_apply_same]
    rfl
  · intro j _ hj
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj _,zero_mul]
  · simp

/-- Exact four oriented endpoint-pair trace expansion at distinct links. -/
theorem wilsonLinkHessian_distinct_eq (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ : NoncompactGaugeConfig L) (p q : Link4D L) (hpq : p≠q) :
    wilsonLinkHessian κ Nf θ p q =
      (2*(Nf:ℝ))*(∑ e : Bool, ∑ f : Bool,
        (wilsonSiteBlock (wilsonDiracMatrix L κ 1 θ)⁻¹
          (derivativeLinkCol q f) (derivativeLinkRow p e) * wilsonLinkDerivativeBlock κ θ p e *
         (wilsonSiteBlock (wilsonDiracMatrix L κ 1 θ)⁻¹
          (derivativeLinkCol p e) (derivativeLinkRow q f) * wilsonLinkDerivativeBlock κ θ q f)).trace).re := by
  rw [wilsonLinkHessian,wilsonEffectiveAction_second κ hκ Nf,
    wilsonDiracSecond_distinct κ θ p q hpq,mul_zero,sub_zero,
    wilsonDiracFirst_single,wilsonDiracFirst_single]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,spinEndpointTrace]
  rw [Finset.sum_comm]

theorem staggeredLinkHessian_distinct_eq (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (p q : Link4D L) (hpq : p≠q) :
    staggeredLinkHessian m Nf θ p q =
      (Nf:ℝ)*(∑ e : Bool, ∑ f : Bool,
        (staggeredDiracMatrix L m 1 θ)⁻¹ (derivativeLinkCol q f) (derivativeLinkRow p e) *
          staggeredLinkDerivativeEntry θ p e *
        (staggeredDiracMatrix L m 1 θ)⁻¹ (derivativeLinkCol p e) (derivativeLinkRow q f) *
          staggeredLinkDerivativeEntry θ q f).re := by
  rw [staggeredLinkHessian,staggeredEffectiveAction_second hEven m hm Nf,
    staggeredDiracSecond_distinct θ p q hpq,mul_zero,sub_zero,
    staggeredDiracFirst_single,staggeredDiracFirst_single]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,scalarEndpointTrace]
  rw [Finset.sum_comm]

end EndpointDerivatives

section EndpointBounds

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The square root of the literal sixteen-entry squared norm sum of a
Wilson site block. -/
def wilsonSiteBlockFrobenius
    (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) (x y : Site4D L) : ℝ :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ‖S (x,i) (y,j)‖^2)

omit [∀ μ, NeZero (L μ)] in
theorem wilsonSiteBlockFrobenius_sq
    (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) (x y : Site4D L) :
    wilsonSiteBlockFrobenius S x y ^ 2 = ∑ i : Fin 4, ∑ j : Fin 4, ‖S (x,i) (y,j)‖^2 := by
  exact Real.sq_sqrt (by positivity)

omit [∀ μ, NeZero (L μ)] in
private theorem antiperiodicLinks_norm_one (θ : NoncompactGaugeConfig L) (p : Link4D L) :
    ‖antiperiodicLinks 1 θ p‖=1 := by
  have h := congrArg norm (compactHaar_antiperiodic_unit 1 θ p)
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg (antiperiodicLinks 1 θ p)]

omit [∀ μ, NeZero (L μ)] in
private theorem staggeredLinkDerivativeEntry_norm (θ : NoncompactGaugeConfig L)
    (p : Link4D L) (e : Bool) : ‖staggeredLinkDerivativeEntry θ p e‖=1/2 := by
  cases e
  · rw [staggeredLinkDerivativeEntry_forward]
    simp [staggeredEta,antiperiodicLinks_norm_one]
  · rw [staggeredLinkDerivativeEntry_reverse]
    simp [staggeredEta,antiperiodicLinks_norm_one]

theorem staggeredLinkHessian_distinct_bound (hEven : ∀ μ,2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (θ : NoncompactGaugeConfig L) (p q : Link4D L) (hpq : p≠q) :
    |staggeredLinkHessian m Nf θ p q| ≤
      (Nf:ℝ)/4 * ∑ e : Bool, ∑ f : Bool,
        ‖(staggeredDiracMatrix L m 1 θ)⁻¹ (derivativeLinkCol q f) (derivativeLinkRow p e)‖ *
        ‖(staggeredDiracMatrix L m 1 θ)⁻¹ (derivativeLinkCol p e) (derivativeLinkRow q f)‖ := by
  rw [staggeredLinkHessian_distinct_eq hEven m hm Nf θ p q hpq,abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => norm_sum_le _ _) (by positivity)).trans ?_
  simp only [norm_mul,staggeredLinkDerivativeEntry_norm]
  apply le_of_eq
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

section Frobenius
open scoped Matrix.Norms.Frobenius

omit [∀ μ, NeZero (L μ)] in
private theorem siteBlock_frobenius_eq
    (S : Matrix (Site4D L × Fin 4) (Site4D L × Fin 4) ℂ) (x y : Site4D L) :
    ‖wilsonSiteBlock S x y‖ = wilsonSiteBlockFrobenius S x y := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp [wilsonSiteBlockFrobenius,wilsonSiteBlock]

private theorem frobenius_mul_gamma
    (A : Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) :
    ‖A*euclideanGamma μ‖=‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  fin_cases μ <;>
    simp [Matrix.mul_apply,euclideanGamma,Fin.sum_univ_four,Matrix.of_apply,
      Matrix.cons_val_zero,norm_neg] <;> ring

omit [∀ μ, NeZero (L μ)] in
private theorem frobenius_mul_wilsonDerivative (A : Matrix (Fin 4) (Fin 4) ℂ)
    (κ : ℝ) (θ : NoncompactGaugeConfig L) (p : Link4D L) (e : Bool) :
    ‖A*wilsonLinkDerivativeBlock κ θ p e‖ ≤ 2*|κ| *‖A‖ := by
  have hplus : ‖A*((1 : Matrix (Fin 4) (Fin 4) ℂ)+euclideanGamma p.2)‖≤2*‖A‖ := by
    rw [Matrix.mul_add,mul_one,two_mul]
    exact (norm_add_le _ _).trans_eq (by rw [frobenius_mul_gamma])
  have hminus : ‖A*((1 : Matrix (Fin 4) (Fin 4) ℂ)-euclideanGamma p.2)‖≤2*‖A‖ := by
    rw [Matrix.mul_sub,mul_one,two_mul]
    exact (norm_sub_le _ _).trans_eq (by rw [frobenius_mul_gamma])
  cases e
  · rw [wilsonLinkDerivativeBlock_forward,Matrix.mul_smul,norm_smul]
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      antiperiodicLinks_norm_one,mul_one]
    exact (mul_le_mul_of_nonneg_left hplus (abs_nonneg _)).trans_eq (by ring)
  · rw [wilsonLinkDerivativeBlock_reverse,Matrix.mul_smul,norm_smul]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
      antiperiodicLinks_norm_one,mul_one,norm_star]
    exact (mul_le_mul_of_nonneg_left hminus (abs_nonneg _)).trans_eq (by ring)

omit [∀ μ, NeZero (L μ)] in
private theorem norm_endpointSpinTrace
    (A B : Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (θ : NoncompactGaugeConfig L)
    (p q : Link4D L) (e f : Bool) :
    ‖((A*wilsonLinkDerivativeBlock κ θ p e)*(B*wilsonLinkDerivativeBlock κ θ q f)).trace‖ ≤
      (2*|κ|)^2 * (‖A‖*‖B‖) := by
  calc
    _ ≤ ‖A*wilsonLinkDerivativeBlock κ θ p e‖*‖B*wilsonLinkDerivativeBlock κ θ q f‖ :=
      TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction.norm_trace_mul_frobenius _ _
    _ ≤ (2*|κ| *‖A‖)*(2*|κ| *‖B‖) :=
      mul_le_mul (frobenius_mul_wilsonDerivative A κ θ p e)
        (frobenius_mul_wilsonDerivative B κ θ q f) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem wilsonLinkHessian_distinct_bound (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (θ : NoncompactGaugeConfig L) (p q : Link4D L) (hpq : p≠q) :
    |wilsonLinkHessian κ Nf θ p q| ≤
      (2*(Nf:ℝ))*(2*|κ|)^2 * ∑ e : Bool, ∑ f : Bool,
        wilsonSiteBlockFrobenius (wilsonDiracMatrix L κ 1 θ)⁻¹
          (derivativeLinkCol q f) (derivativeLinkRow p e) *
        wilsonSiteBlockFrobenius (wilsonDiracMatrix L κ 1 θ)⁻¹
          (derivativeLinkCol p e) (derivativeLinkRow q f) := by
  rw [wilsonLinkHessian_distinct_eq κ hκ Nf θ p q hpq,abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
    Finset.sum_le_sum fun f _ => norm_endpointSpinTrace _ _ κ θ p q e f) (by positivity)).trans_eq ?_
  simp only [siteBlock_frobenius_eq,mul_assoc,Finset.mul_sum]

end Frobenius
end EndpointBounds

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
