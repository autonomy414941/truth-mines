/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MassiveWardSawtooth
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.FiniteExternalDomination
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CompactHaarBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Finite massive lattice integration by parts

Directional identities use translation invariance of the original harmonic
fundamental-domain measure along mean-zero fields, with the genuine finite
fermion determinant in the density.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset Set Filter
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem meanZeroMeasure_integral_directional_zero (e₀ : ℝ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v = 0)
    (F G : NoncompactGaugeConfig L → ℝ) (hG : Continuous G)
    (hF : ∀ A, HasFDerivAt F (fderiv ℝ F A) A)
    (hFG : ∀ A, fderiv ℝ F A v = G A)
    (hiF : IntegrableOn F (zeroModeDomain L e₀))
    (hiG : IntegrableOn G (zeroModeDomain L e₀)) :
    (∫ A in zeroModeDomain L e₀, G A) = 0 := by
  let μ := volume.restrict (zeroModeDomain L e₀)
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have hp (t : ℝ) : MeasurePreserving (MeasurableEquiv.addRight (t • v)) μ μ :=
    zeroModeDomain_measurePreserving_meanZeroShift e₀ _ (by rw [map_smul,hv,smul_zero])
  let H : ℝ × NoncompactGaugeConfig L → ℝ := fun p => G (p.2 + p.1 • v)
  have hH : Continuous H := by unfold H; fun_prop
  have hinner (t : ℝ) : Integrable (fun A => G (A+t • v)) μ :=
    (hp t).integrable_comp_of_integrable hiG
  have hnorm (t : ℝ) : (∫ A, ‖G (A+t • v)‖ ∂μ) = ∫ A, ‖G A‖ ∂μ :=
    (hp t).integral_comp' (fun A => ‖G A‖)
  have hiH : Integrable H (ν.prod μ) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hinner, ?_⟩
    change Integrable (fun t => ∫ A, ‖G (A+t • v)‖ ∂μ) ν
    simp_rw [hnorm]
    exact integrable_const _
  have hFTC (A : NoncompactGaugeConfig L) :
      (∫ t, H (t,A) ∂ν) = F (A+v) - F A := by
    change (∫ t in Ioc (0:ℝ) 1, G (A+t • v)) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => F (A+s • v)) (G (A+t • v)) t := by
      have hpath : HasDerivAt (fun s : ℝ => A+s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add A
      rw [← hFG]
      exact (hF _).comp_hasDerivAt t hpath
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t : ℝ => G (A+t • v)) by fun_prop).intervalIntegrable 0 1)]
    simp
  have hswap := integral_integral_swap (μ := ν) (ν := μ) (f := fun t A => H (t,A)) hiH
  have hleft (t : ℝ) : (∫ A, H (t,A) ∂μ) = ∫ A, G A ∂μ :=
    (hp t).integral_comp' G
  simp_rw [hleft,hFTC] at hswap
  have hc : (∫ _ : ℝ, (∫ A, G A ∂μ) ∂ν) = ∫ A, G A ∂μ := by
    change (∫ _ : ℝ in Ioc (0:ℝ) 1, (∫ A, G A ∂μ)) = _
    simp
  have hsF : Integrable (fun A => F (A+v)) μ := by
    simpa [Function.comp_def] using (hp 1).integrable_comp_of_integrable hiF
  rw [hc,integral_sub hsF hiF] at hswap
  have ht : (∫ A, F (A+v) ∂μ) = ∫ A, F A ∂μ := by
    simpa using (hp 1).integral_comp' F
  rw [ht,sub_self] at hswap
  exact hswap

/-- Functions dominated by a finite exponential sum in harmonic-free linear
directions. This class is closed under products and covers the tests used
in finite-volume screening. -/
def GibbsTestGrowth (f : NoncompactGaugeConfig L → ℝ) : Prop :=
  ∃ (ι : Type) (_fin : Fintype ι) (C : ℝ) (ℓ : ι → NoncompactGaugeConfig L →ₗ[ℝ] ℝ),
    0 ≤ C ∧ (∀ i c, ℓ i (harmonicEmbedding L c) = 0) ∧
      ∀ A, |f A| ≤ C * ∑ i, Real.exp (ℓ i A)

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_bounded {f : NoncompactGaugeConfig L → ℝ}
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ A, |f A| ≤ C) : GibbsTestGrowth f := by
  refine ⟨Unit, inferInstance, C, fun _ => 0, hC, by simp, ?_⟩
  simpa using h

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_exp (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ)
    (hℓ : ∀ c, ℓ (harmonicEmbedding L c) = 0) :
    GibbsTestGrowth (fun A => Real.exp (ℓ A)) := by
  refine ⟨Unit,inferInstance,1,fun _ => ℓ,zero_le_one,fun _ => hℓ,?_⟩
  simp [abs_of_nonneg (Real.exp_nonneg _)]

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_linear (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ)
    (hℓ : ∀ c, ℓ (harmonicEmbedding L c) = 0) : GibbsTestGrowth ℓ := by
  refine ⟨Bool,inferInstance,1,(fun b => if b then ℓ else -ℓ),zero_le_one,?_,?_⟩
  · intro b c; cases b <;> simp [hℓ]
  · intro A
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
      LinearMap.neg_apply,one_mul]
    have h : |ℓ A| ≤ Real.exp |ℓ A| := by linarith [Real.add_one_le_exp |ℓ A|]
    by_cases hp : 0 ≤ ℓ A
    · rw [abs_of_nonneg hp] at h
      rw [abs_of_nonneg hp]
      linarith [Real.exp_nonneg (-ℓ A)]
    · rw [abs_of_neg (lt_of_not_ge hp)] at h ⊢
      linarith [Real.exp_nonneg (ℓ A)]

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_add {f g : NoncompactGaugeConfig L → ℝ}
    (hf : GibbsTestGrowth f) (hg : GibbsTestGrowth g) : GibbsTestGrowth (fun A => f A+g A) := by
  obtain ⟨ι,fι,C,ℓ,hC,hℓ,hf⟩ := hf
  obtain ⟨κ,fκ,D,k,hD,hk,hg⟩ := hg
  let _ := fι
  let _ := fκ
  refine ⟨ι ⊕ κ,inferInstance,C+D,Sum.elim ℓ k,add_nonneg hC hD,?_,?_⟩
  · rintro (i|i) c
    · exact hℓ i c
    · exact hk i c
  · intro A
    rw [Fintype.sum_sum_type]
    have hs : 0 ≤ ∑ i, Real.exp (ℓ i A) := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    have ht : 0 ≤ ∑ i, Real.exp (k i A) := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
    simp only [Sum.elim_inl, Sum.elim_inr]
    calc
      |f A+g A| ≤ |f A|+|g A| := abs_add_le _ _
      _ ≤ C*(∑ i, Real.exp (ℓ i A)) + D*(∑ i, Real.exp (k i A)) := add_le_add (hf A) (hg A)
      _ ≤ _ := by nlinarith [mul_nonneg hC ht,mul_nonneg hD hs]

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_mul {f g : NoncompactGaugeConfig L → ℝ}
    (hf : GibbsTestGrowth f) (hg : GibbsTestGrowth g) : GibbsTestGrowth (fun A => f A*g A) := by
  obtain ⟨ι,fι,C,ℓ,hC,hℓ,hf⟩ := hf
  obtain ⟨κ,fκ,D,k,hD,hk,hg⟩ := hg
  let _ := fι
  let _ := fκ
  refine ⟨ι × κ,inferInstance,C*D,(fun p => ℓ p.1+k p.2),mul_nonneg hC hD,?_,?_⟩
  · intro p c; simp [hℓ,hk]
  · intro A
    rw [abs_mul]
    calc
      _ ≤ (C*∑ i, Real.exp (ℓ i A))*(D*∑ i, Real.exp (k i A)) :=
        mul_le_mul (hf A) (hg A) (abs_nonneg _) (le_trans (abs_nonneg _) (hf A))
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [LinearMap.add_apply, Real.exp_add, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring

private theorem gibbsGrowth_integrableOn (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (f : NoncompactGaugeConfig L → ℝ) (hf : Continuous f) (hg : GibbsTestGrowth f) :
    IntegrableOn (fun A => freeMaxwellBoltzmannWeight L ξ A * f A)
      (zeroModeDomain L e₀) := by
  obtain ⟨ι,fι,C,ℓ,hC,hℓ,hg⟩ := hg
  let _ := fι
  have hi (i : ι) : IntegrableOn (fun A => freeMaxwellBoltzmannWeight L ξ A * Real.exp (ℓ i A))
      (zeroModeDomain L e₀) := by
    simpa using freeWeight_mul_exp_integrableOn e₀ ξ he hξ (ℓ i) (hℓ i)
      (fun _ => 1) continuous_const 1 (by simp)
  have hsum : IntegrableOn (fun A => C*(∑ i,freeMaxwellBoltzmannWeight L ξ A * Real.exp (ℓ i A)))
      (zeroModeDomain L e₀) := (integrable_finsetSum _ (fun i _ => hi i)).const_mul C
  apply hsum.mono'
  · exact ((continuous_freeMaxwellBoltzmannWeight ξ).mul hf).aestronglyMeasurable
  · filter_upwards with A
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ freeMaxwellBoltzmannWeight L ξ A from Real.exp_nonneg _),← Finset.mul_sum]
    calc
      _ ≤ freeMaxwellBoltzmannWeight L ξ A * (C * ∑ i, Real.exp (ℓ i A)) :=
        mul_le_mul_of_nonneg_left (hg A) (Real.exp_nonneg _)
      _ = _ := by ring


/-- The literal Maxwell-plus-gauge-fixing directional derivative as a
linear functional of the original link field. -/
def maxwellDirectionLinear (ξ : ℝ) (v : NoncompactGaugeConfig L) :
    NoncompactGaugeConfig L →ₗ[ℝ] ℝ where
  toFun A := (1/2:ℝ) * (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      fieldStrength A μ ν x * fieldStrength v μ ν x) +
    ξ * ∑ x : Site4D L, gaugeDivergence A x * gaugeDivergence v x
  map_add' A B := by
    simp only [fieldStrength_add,gaugeDivergence_add,add_mul,Finset.sum_add_distrib,mul_add]
    ring
  map_smul' t A := by
    have hD (x : Site4D L) : gaugeDivergence (t • A) x = t*gaugeDivergence A x := by
      change gaugeDivergenceLinear L (t • A) x = t*gaugeDivergenceLinear L A x
      rw [map_smul]; rfl
    simp only [fieldStrength_smul,hD,RingHom.id_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring

theorem maxwellDirectionLinear_harmonic (ξ : ℝ) (v : NoncompactGaugeConfig L)
    (c : Fin 4 → ℝ) : maxwellDirectionLinear ξ v (harmonicEmbedding L c) = 0 := by
  change (1/2:ℝ) * (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      fieldStrength (fun p => c p.2) μ ν x * fieldStrength v μ ν x) +
    ξ * ∑ x : Site4D L, gaugeDivergence (fun p => c p.2) x * gaugeDivergence v x = 0
  simp [fieldStrength_harmonic,gaugeDivergence_harmonic]

private theorem maxwellTotalAction_contDiff (ξ : ℝ) :
    ContDiff ℝ 2 (fun A : NoncompactGaugeConfig L => maxwellAction A+gaugeFixingAction ξ A) := by
  unfold maxwellAction gaugeFixingAction fieldStrength gaugeDivergence fwdDiff bwdDiff
  fun_prop

private theorem line_hasDerivAt {F : NoncompactGaugeConfig L → ℝ}
    (hF : Differentiable ℝ F) (A v : NoncompactGaugeConfig L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (A+s • v)) (fderiv ℝ F (A+t • v) v) t := by
  have hpath : HasDerivAt (fun s : ℝ => A+s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add A
  exact (hF _).hasFDerivAt.comp_hasDerivAt t hpath

theorem maxwellDirectionLinear_eq_fderiv (ξ : ℝ) (A v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun B : NoncompactGaugeConfig L => maxwellAction B+gaugeFixingAction ξ B) A v =
      maxwellDirectionLinear ξ v A := by
  have hf := line_hasDerivAt ((maxwellTotalAction_contDiff (L := L) ξ).differentiable (by norm_num)) A v 0
  simp only [zero_smul,add_zero] at hf
  have hS (x : Site4D L) (μ ν : Fin 4) :
      HasDerivAt (fun t : ℝ => (fieldStrength (A+t • v) μ ν x)^2)
        (2*fieldStrength A μ ν x*fieldStrength v μ ν x) 0 := by
    simp_rw [fieldStrength_add,fieldStrength_smul]
    convert (((hasDerivAt_id (0:ℝ)).mul_const (fieldStrength v μ ν x)).const_add
      (fieldStrength A μ ν x)).pow 2 using 1
    · funext t; simp only [Pi.pow_apply,id_eq]
    · simp
  have hD (x : Site4D L) :
      HasDerivAt (fun t : ℝ => (gaugeDivergence (A+t • v) x)^2)
        (2*gaugeDivergence A x*gaugeDivergence v x) 0 := by
    have hpt : (fun t : ℝ => gaugeDivergence (A+t • v) x) =
        (fun t => gaugeDivergence A x+t*gaugeDivergence v x) := by
      funext t
      change gaugeDivergenceLinear L (A+t • v) x = _
      rw [map_add,map_smul]; rfl
    have hp (t : ℝ) := congrFun hpt t
    simp_rw [hp]
    convert (((hasDerivAt_id (0:ℝ)).mul_const (gaugeDivergence v x)).const_add
      (gaugeDivergence A x)).pow 2 using 1
    · funext t; simp only [Pi.pow_apply,id_eq]
    · simp
  have hS' := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site4D L))) (fun x _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun μ _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) (fun ν _ => hS x μ ν)))
  have hD' := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site4D L))) (fun x _ => hD x)
  have h := (hS'.const_mul (1/4:ℝ)).add (hD'.const_mul (ξ/2))
  have heq : ((fun y : ℝ => (1/4:ℝ)*∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (fieldStrength (A+y • v) μ ν x)^2) +
      (fun y : ℝ => (ξ/2)*∑ x : Site4D L, (gaugeDivergence (A+y • v) x)^2)) =
      (fun y : ℝ => maxwellAction (A+y • v)+gaugeFixingAction ξ (A+y • v)) := by
    funext y; simp only [Pi.add_apply,maxwellAction,gaugeFixingAction]
  rw [heq] at h
  have he := hf.unique h
  rw [he]
  change _ = (1/2:ℝ)*(∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
    fieldStrength A μ ν x * fieldStrength v μ ν x) +
    ξ*∑ x : Site4D L, gaugeDivergence A x * gaugeDivergence v x
  simp only [mul_assoc,← Finset.mul_sum]
  ring

private theorem periodic_directional {f : NoncompactGaugeConfig L → ℝ}
    (hP : ∀ A (k : Link4D L → ℤ), f (fun p => A p+2*Real.pi*(k p:ℝ))=f A)
    (v : NoncompactGaugeConfig L) :
    ∀ A (k : Link4D L → ℤ),
      fderiv ℝ f (fun p => A p+2*Real.pi*(k p:ℝ)) v=fderiv ℝ f A v := by
  intro A k
  let s : NoncompactGaugeConfig L := fun p => 2*Real.pi*(k p:ℝ)
  have h : (fun x => f (x+s)) = f := funext (fun x => hP x k)
  change fderiv ℝ f (A+s) v = _
  rw [← fderiv_comp_add_right s,h]

omit [∀ μ, NeZero (L μ)] in
private theorem periodic_growth {f : NoncompactGaugeConfig L → ℝ} (hf : Continuous f)
    (hP : ∀ A (k : Link4D L → ℤ), f (fun p => A p+2*Real.pi*(k p:ℝ))=f A) :
    GibbsTestGrowth f := by
  obtain ⟨A,hA⟩ := exists_globalMax_of_linkPeriod (L:=L) 1 zero_lt_one
      (fun x => |f x|) hf.abs (fun x k => by simp [hP])
  exact gibbsGrowth_bounded _ (abs_nonneg _) hA

/-- Current in the given direction, differentiated in the dimensionless
link field and then evaluated at the true field. -/
def massiveFermionCurrent (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (v A : NoncompactGaugeConfig L) : ℝ := fderiv ℝ Γ (e₀ • A) v

/-- Second fermion action derivative in the same dimensionless direction. -/
def massiveFermionSecond (Γ : NoncompactGaugeConfig L → ℝ) (e₀ : ℝ)
    (v A : NoncompactGaugeConfig L) : ℝ :=
  fderiv ℝ (fun θ => fderiv ℝ Γ θ v) (e₀ • A) v

/-- Literal score of the original finite Gibbs action. -/
def massiveGibbsScore (ξ e₀ : ℝ) (Γ : NoncompactGaugeConfig L → ℝ)
    (v A : NoncompactGaugeConfig L) : ℝ :=
  maxwellDirectionLinear ξ v A + e₀ * massiveFermionCurrent Γ e₀ v A

private theorem directional_smul_comp (e₀ : ℝ) (F : NoncompactGaugeConfig L → ℝ)
    (hF : Differentiable ℝ F) (A v : NoncompactGaugeConfig L) :
    fderiv ℝ (fun A => F (e₀ • A)) A v = e₀*fderiv ℝ F (e₀ • A) v := by
  let T : NoncompactGaugeConfig L →L[ℝ] NoncompactGaugeConfig L := e₀ • ContinuousLinearMap.id ℝ _
  have h := (hF (T A)).hasFDerivAt.comp A T.hasFDerivAt
  have heq : F ∘ T = (fun B => F (e₀ • B)) := by
    funext B; simp [T]
  rw [heq] at h
  rw [h.fderiv]
  simp [T]

private theorem current_contDiff {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (v : NoncompactGaugeConfig L) :
    ContDiff ℝ 1 (massiveFermionCurrent Γ e₀ v) := by
  unfold massiveFermionCurrent
  exact (hΓ.contDiff_fderiv_apply (m:=1) (by norm_num)).comp
      (show ContDiff ℝ 1 (fun A => (e₀ • A,v)) by fun_prop)

theorem massiveFermionCurrent_directional {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (v A : NoncompactGaugeConfig L) :
    fderiv ℝ (massiveFermionCurrent Γ e₀ v) A v = e₀*massiveFermionSecond Γ e₀ v A := by
  have h := (hΓ.contDiff_fderiv_apply (m:=1) (by norm_num)).comp
    (show ContDiff ℝ 1 (fun θ : NoncompactGaugeConfig L => (θ,v)) by fun_prop)
  exact directional_smul_comp e₀ _ (h.differentiable (by norm_num)) A v

private theorem score_contDiff {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (ξ e₀ : ℝ) (v : NoncompactGaugeConfig L) :
    ContDiff ℝ 1 (massiveGibbsScore ξ e₀ Γ v) := by
  unfold massiveGibbsScore
  have ha : ContDiff ℝ 1 (fun A => maxwellDirectionLinear ξ v A) :=
    (maxwellDirectionLinear ξ v).toContinuousLinearMap.contDiff
  have hb := current_contDiff hΓ e₀ v
  fun_prop

theorem massiveGibbsScore_directional {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (ξ e₀ : ℝ) (v A : NoncompactGaugeConfig L) :
    fderiv ℝ (massiveGibbsScore ξ e₀ Γ v) A v =
      maxwellDirectionLinear ξ v v + e₀^2*massiveFermionSecond Γ e₀ v A := by
  have h₁ := (maxwellDirectionLinear ξ v).toContinuousLinearMap.hasFDerivAt (x:=A)
  have h₂ := ((current_contDiff hΓ e₀ v).differentiable (by norm_num) A).hasFDerivAt
  change fderiv ℝ (fun A => maxwellDirectionLinear ξ v A +
      e₀*massiveFermionCurrent Γ e₀ v A) A v = _
  have hh := h₁.add (h₂.const_mul e₀)
  have heq : ((maxwellDirectionLinear ξ v).toContinuousLinearMap : NoncompactGaugeConfig L → ℝ) +
      (fun y => e₀*massiveFermionCurrent Γ e₀ v y) =
      (fun A => maxwellDirectionLinear ξ v A+e₀*massiveFermionCurrent Γ e₀ v A) := by
    funext A; simp [Pi.add_apply]
  rw [heq] at hh
  rw [hh.fderiv]
  simp only [add_apply,smul_apply,LinearMap.coe_toContinuousLinearMap',
    smul_eq_mul,massiveFermionCurrent_directional hΓ]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem gibbsGrowth_scale {f : NoncompactGaugeConfig L → ℝ}
    (hf : GibbsTestGrowth f) (a : ℝ) : GibbsTestGrowth (fun x => a*f x) :=
  gibbsGrowth_mul (gibbsGrowth_bounded |a| (abs_nonneg _) (fun _ => le_rfl)) hf

omit [∀ μ, NeZero (L μ)] in
private theorem gibbsGrowth_comp_smul {f : NoncompactGaugeConfig L → ℝ}
    (hf : GibbsTestGrowth f) (a : ℝ) : GibbsTestGrowth (fun x => f (a • x)) := by
  obtain ⟨ι,fι,C,ℓ,hC,hℓ,hg⟩ := hf
  let _ := fι
  refine ⟨ι,fι,C,fun i => a • ℓ i,hC,fun i c => by simp [hℓ],?_⟩
  intro x
  simpa [map_smul,LinearMap.smul_apply,smul_eq_mul] using hg (a • x)

/-- Gibbs fermion factor, before multiplying by the free Maxwell density. -/
def massiveGibbsFermionWeight (Γ : NoncompactGaugeConfig L → ℝ)
    (e₀ : ℝ) (A : NoncompactGaugeConfig L) : ℝ := Real.exp (-Γ (e₀ • A))

private theorem massiveWeight_growth {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ : ℝ) : GibbsTestGrowth (massiveGibbsFermionWeight Γ e₀) :=
  gibbsGrowth_comp_smul (periodic_growth (f:=fun θ => Real.exp (-Γ θ))
    (Real.continuous_exp.comp (by fun_prop)) (fun A k => by rw [hP])) e₀

private theorem current_growth {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ : ℝ) (v : NoncompactGaugeConfig L) : GibbsTestGrowth (massiveFermionCurrent Γ e₀ v) := by
  have hc : Continuous (fun θ => fderiv ℝ Γ θ v) := by
    exact ((hΓ.contDiff_fderiv_apply (m:=1) (by norm_num)).comp
      (show ContDiff ℝ 1 (fun θ : NoncompactGaugeConfig L => (θ,v)) by fun_prop)).continuous
  exact gibbsGrowth_comp_smul (periodic_growth hc (periodic_directional hP v)) e₀

private theorem second_continuous {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (e₀ : ℝ) (v : NoncompactGaugeConfig L) :
    Continuous (massiveFermionSecond Γ e₀ v) := by
  have h := (hΓ.contDiff_fderiv_apply (m:=1) (by norm_num)).comp
    (show ContDiff ℝ 1 (fun θ : NoncompactGaugeConfig L => (θ,v)) by fun_prop)
  unfold massiveFermionSecond
  exact ((h.contDiff_fderiv_apply (m:=0) (by norm_num)).comp
    (show ContDiff ℝ 0 (fun A : NoncompactGaugeConfig L => (e₀ • A,v)) by fun_prop)).continuous

private theorem second_growth {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ : ℝ) (v : NoncompactGaugeConfig L) : GibbsTestGrowth (massiveFermionSecond Γ e₀ v) := by
  have hc : Continuous (fun θ => fderiv ℝ (fun x => fderiv ℝ Γ x v) θ v) := by
    have h := (hΓ.contDiff_fderiv_apply (m:=1) (by norm_num)).comp
      (show ContDiff ℝ 1 (fun θ : NoncompactGaugeConfig L => (θ,v)) by fun_prop)
    exact ((h.contDiff_fderiv_apply (m:=0) (by norm_num)).comp
      (show ContDiff ℝ 0 (fun θ : NoncompactGaugeConfig L => (θ,v)) by fun_prop)).continuous
  exact gibbsGrowth_comp_smul (periodic_growth hc (periodic_directional (periodic_directional hP v) v)) e₀

private theorem score_growth {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (ξ e₀ : ℝ) (v : NoncompactGaugeConfig L) : GibbsTestGrowth (massiveGibbsScore ξ e₀ Γ v) :=
  gibbsGrowth_add (gibbsGrowth_linear _ (maxwellDirectionLinear_harmonic ξ v))
    (gibbsGrowth_scale (current_growth hΓ hP e₀ v) e₀)

private theorem density_contDiff {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (ξ e₀ : ℝ) :
    ContDiff ℝ 1 (fun A => freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A) := by
  unfold freeMaxwellBoltzmannWeight massiveGibbsFermionWeight
  have hU : ContDiff ℝ 1 (fun A : NoncompactGaugeConfig L => maxwellAction A+gaugeFixingAction ξ A) :=
    (maxwellTotalAction_contDiff ξ).of_le (by norm_num)
  have hV : ContDiff ℝ 1 Γ := hΓ.of_le (by norm_num)
  fun_prop

private theorem density_directional {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (ξ e₀ : ℝ) (v A : NoncompactGaugeConfig L) :
    fderiv ℝ (fun A => freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A) A v =
      -(freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A)*massiveGibbsScore ξ e₀ Γ v A := by
  let U := fun A : NoncompactGaugeConfig L => maxwellAction A+gaugeFixingAction ξ A
  let V := fun A : NoncompactGaugeConfig L => Γ (e₀ • A)
  have hU : Differentiable ℝ U := (maxwellTotalAction_contDiff ξ).differentiable (by norm_num)
  have hV : Differentiable ℝ V := (hΓ.differentiable (by norm_num)).comp (by fun_prop)
  have h₁ := ((hU A).hasFDerivAt.neg).exp
  have h₂ := ((hV A).hasFDerivAt.neg).exp
  change fderiv ℝ (fun B => Real.exp (-U B)*Real.exp (-V B)) A v = _
  have hh := h₁.mul h₂
  have heq : (fun x => Real.exp ((-U) x)) * (fun x => Real.exp ((-V) x)) =
      (fun B => Real.exp (-U B)*Real.exp (-V B)) := by
    funext B; simp [Pi.mul_apply,Pi.neg_apply]
  rw [heq] at hh
  rw [hh.fderiv]
  simp only [add_apply,neg_apply,smul_apply,Pi.neg_apply,
    smul_eq_mul,directional_smul_comp e₀ Γ (hΓ.differentiable (by norm_num)),
    U,V,maxwellDirectionLinear_eq_fderiv]
  unfold freeMaxwellBoltzmannWeight massiveGibbsFermionWeight massiveGibbsScore massiveFermionCurrent
  ring

private theorem expectation_integrable {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (O : NoncompactGaugeConfig L → ℝ) (hO : Continuous O) (hgO : GibbsTestGrowth O) :
    IntegrableOn (fun A => freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A*O A)
      (zeroModeDomain L e₀) := by
  have hW : Continuous (massiveGibbsFermionWeight Γ e₀) := by
    unfold massiveGibbsFermionWeight
    exact Real.continuous_exp.comp ((hΓ.continuous.comp (show Continuous (fun A : NoncompactGaugeConfig L => e₀ • A) by fun_prop)).neg)
  have hc : Continuous (fun A => massiveGibbsFermionWeight Γ e₀ A*O A) := hW.mul hO
  have hi := gibbsGrowth_integrableOn e₀ ξ he hξ _ hc
      (gibbsGrowth_mul (massiveWeight_growth hΓ hP e₀) hgO)
  simpa only [mul_assoc] using hi

/-- Directional integration by parts for the original harmonic-domain
Gibbs density, for any admissible continuously differentiable test.
The exponential-growth conditions are fulfilled by all tests below. -/
theorem massiveGibbs_directional_ibp {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0 < e₀) (hξ : 0 < ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v = 0)
    (O : NoncompactGaugeConfig L → ℝ) (hO : ContDiff ℝ 1 O)
    (hgO : GibbsTestGrowth O) (hgD : GibbsTestGrowth (fun A => fderiv ℝ O A v)) :
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) (fun A => fderiv ℝ O A v) =
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
      (fun A => O A * massiveGibbsScore ξ e₀ Γ v A) := by
  let ρ A := freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A
  let F A := ρ A*O A
  let G A := ρ A*(fderiv ℝ O A v)-ρ A*(O A*massiveGibbsScore ξ e₀ Γ v A)
  have hD : Continuous (fun A => fderiv ℝ O A v) :=
    ((hO.contDiff_fderiv_apply (m:=0) (by norm_num)).comp
      (show ContDiff ℝ 0 (fun A : NoncompactGaugeConfig L => (A,v)) by fun_prop)).continuous
  have hρ := density_contDiff hΓ ξ e₀
  have hscore := (score_contDiff hΓ ξ e₀ v).continuous
  have ha := expectation_integrable hΓ hP e₀ ξ he hξ _ hD hgD
  have hbc : Continuous (fun A => O A*massiveGibbsScore ξ e₀ Γ v A) := hO.continuous.mul hscore
  have hb := expectation_integrable hΓ hP e₀ ξ he hξ _ hbc
    (gibbsGrowth_mul hgO (score_growth hΓ hP ξ e₀ v))
  have hf := expectation_integrable hΓ hP e₀ ξ he hξ O hO.continuous hgO
  have hgF : ContDiff ℝ 1 F := hρ.mul hO
  have hG : Continuous G := (hρ.continuous.mul hD).sub (hρ.continuous.mul (hO.continuous.mul hscore))
  have hFG (A : NoncompactGaugeConfig L) : fderiv ℝ F A v=G A := by
    have h₁ := (hρ.differentiable (by norm_num) A).hasFDerivAt
    have h₂ := (hO.differentiable (by norm_num) A).hasFDerivAt
    have hh := h₁.mul h₂
    have heq : (fun A => freeMaxwellBoltzmannWeight L ξ A * massiveGibbsFermionWeight Γ e₀ A) * O = F := by
      funext B; simp [F,ρ,Pi.mul_apply]
    rw [heq] at hh
    rw [hh.fderiv]
    simp only [G,ρ,add_apply,smul_apply,smul_eq_mul,density_directional hΓ]
    ring
  have hzero := meanZeroMeasure_integral_directional_zero e₀ v hv F G hG
    (fun A => (hgF.differentiable (by norm_num) A).hasFDerivAt) hFG hf (ha.sub hb)
  change (∫ A in zeroModeDomain L e₀, ρ A * fderiv ℝ O A v - ρ A*(O A*massiveGibbsScore ξ e₀ Γ v A))=0 at hzero
  rw [integral_sub ha hb,sub_eq_zero] at hzero
  unfold fermionWeightedExpectation
  exact congrArg (fun a : ℝ => a / shiftedFermionIntegral e₀ ξ (massiveGibbsFermionWeight Γ e₀) 0) hzero

private theorem expectation_denominator_pos {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) :
    0 < shiftedFermionIntegral e₀ ξ (massiveGibbsFermionWeight Γ e₀) 0 := by
  obtain ⟨A,hA⟩ := exists_globalMax_of_linkPeriod (L:=L) 1 zero_lt_one Γ hΓ.continuous
    (fun x k => by simpa using hP x k)
  have hi := expectation_integrable hΓ hP e₀ ξ he hξ (fun _ => 1) continuous_const
    (gibbsGrowth_bounded 1 (by norm_num) (fun _ => by norm_num))
  let μ := volume.restrict (zeroModeDomain L e₀)
  have hf : Integrable (fun B => Real.exp (-Γ A)*freeMaxwellBoltzmannWeight L ξ B) μ := by
    simpa only [mul_one] using (freeWeight_mul_integrableOn (L:=L) e₀ ξ he hξ
      (fun _ => 1) continuous_const 1 (by simp)).const_mul (Real.exp (-Γ A))
  have hg : Integrable (fun B => freeMaxwellBoltzmannWeight L ξ B*massiveGibbsFermionWeight Γ e₀ B) μ := by
    simpa only [mul_one,IntegrableOn,μ] using hi
  have hm := integral_mono hf hg (fun B => by
    rw [mul_comm (Real.exp (-Γ A))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact Real.exp_le_exp.mpr (neg_le_neg (hA (e₀ • B))))
  rw [integral_const_mul] at hm
  change Real.exp (-Γ A)*freeMaxwellPartitionFunction L e₀ ξ ≤ _ at hm
  have hpos := mul_pos (Real.exp_pos (-Γ A)) (freeMaxwellPartitionFunction_pos (L:=L) e₀ ξ he hξ)
  apply lt_of_lt_of_le hpos
  simpa [shiftedFermionIntegral] using hm

private theorem expectation_add {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (f g : NoncompactGaugeConfig L → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hgf : GibbsTestGrowth f) (hgg : GibbsTestGrowth g) :
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) (fun A => f A+g A)=
      fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) f +
      fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) g := by
  unfold fermionWeightedExpectation
  simp_rw [mul_add]
  rw [integral_add (expectation_integrable hΓ hP e₀ ξ he hξ f hf hgf)
    (expectation_integrable hΓ hP e₀ ξ he hξ g hg hgg),add_div]

private theorem expectation_scale (Γ : NoncompactGaugeConfig L → ℝ)
    (e₀ ξ a : ℝ) (f : NoncompactGaugeConfig L → ℝ) :
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) (fun A => a*f A)=
      a*fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) f := by
  unfold fermionWeightedExpectation
  have he (A : NoncompactGaugeConfig L) :
      freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A*(a*f A)=
      a*(freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A*f A) := by ring
  simp_rw [he,integral_const_mul]
  ring

private theorem expectation_const {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ) (a : ℝ) :
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) (fun _ => a)=a := by
  unfold fermionWeightedExpectation
  simp_rw [mul_comm _ a,integral_const_mul]
  have h := expectation_denominator_pos hΓ hP e₀ ξ he hξ
  rw [show (∫ A in zeroModeDomain L e₀,
    freeMaxwellBoltzmannWeight L ξ A*massiveGibbsFermionWeight Γ e₀ A)=
      shiftedFermionIntegral e₀ ξ (massiveGibbsFermionWeight Γ e₀) 0 by simp [shiftedFermionIntegral]]
  field_simp [h.ne']

/-- The three score identities for the linear Maxwell score, total
score, and fermion current respectively. -/
theorem massiveGibbs_score_identities {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    let E := fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
    let S := massiveGibbsScore ξ e₀ Γ v
    let J := massiveFermionCurrent Γ e₀ v
    let H := massiveFermionSecond Γ e₀ v
    let l := maxwellDirectionLinear ξ v
    E (fun A => S A^2)=l v+e₀^2*E H ∧
    E (fun A => J A*S A)=e₀*E H ∧
    E (fun A => l A*S A)=l v := by
  dsimp only
  let E := fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
  let S := massiveGibbsScore ξ e₀ Γ v
  let J := massiveFermionCurrent Γ e₀ v
  let H := massiveFermionSecond Γ e₀ v
  let l := maxwellDirectionLinear ξ v
  have hH := second_continuous hΓ e₀ v
  have hgH := second_growth hΓ hP e₀ v
  have hgS := score_growth hΓ hP ξ e₀ v
  have hgJ := current_growth hΓ hP e₀ v
  have hl : ∀ A, fderiv ℝ l A v=l v := fun A => by
    change fderiv ℝ l.toContinuousLinearMap A v=_
    rw [l.toContinuousLinearMap.fderiv]; rfl
  have hgl := gibbsGrowth_linear l (maxwellDirectionLinear_harmonic ξ v)
  have hDS : GibbsTestGrowth (fun A => fderiv ℝ S A v) := by
    simp_rw [S,massiveGibbsScore_directional hΓ]
    exact gibbsGrowth_add (gibbsGrowth_bounded _ (abs_nonneg (l v)) (fun _ => le_rfl))
      (gibbsGrowth_scale hgH _)
  have hDJ : GibbsTestGrowth (fun A => fderiv ℝ J A v) := by
    simp_rw [J,massiveFermionCurrent_directional hΓ]
    exact gibbsGrowth_scale hgH _
  have hDl : GibbsTestGrowth (fun A => fderiv ℝ l A v) := by
    simp_rw [hl]; exact gibbsGrowth_bounded _ (abs_nonneg (l v)) (fun _ => le_rfl)
  have hs := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv S (score_contDiff hΓ ξ e₀ v) hgS hDS
  have hj := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv J (current_contDiff hΓ e₀ v) hgJ hDJ
  have hlin := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv l l.toContinuousLinearMap.contDiff hgl hDl
  change E (fun A => fderiv ℝ S A v)=E (fun A => S A*S A) at hs
  change E (fun A => fderiv ℝ J A v)=E (fun A => J A*S A) at hj
  change E (fun A => fderiv ℝ l A v)=E (fun A => l A*S A) at hlin
  simp_rw [S,massiveGibbsScore_directional hΓ,← pow_two] at hs
  simp_rw [J,massiveFermionCurrent_directional hΓ] at hj
  simp_rw [hl] at hlin
  dsimp only [E] at hs hj hlin
  rw [expectation_add hΓ hP e₀ ξ he hξ (fun _ => l v) (fun A => e₀^2*H A)
    continuous_const (hH.const_mul _) (gibbsGrowth_bounded _ (abs_nonneg (l v)) (fun _ => le_rfl))
    (gibbsGrowth_scale hgH _), expectation_const hΓ hP e₀ ξ he hξ,
    expectation_scale] at hs
  rw [expectation_scale] at hj
  rw [expectation_const hΓ hP e₀ ξ he hξ] at hlin
  exact ⟨hs.symm,hj.symm,hlin.symm⟩

/-- The quadratic current bound follows from the actual linear-score
variance comparison; no bound on the interacting Hessian is presumed. -/
theorem massiveGibbs_currentSq_le_second {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (hvar : fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
      (fun A => (maxwellDirectionLinear ξ v A)^2) ≤ maxwellDirectionLinear ξ v v) :
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
      (fun A => (massiveFermionCurrent Γ e₀ v A)^2) ≤
    fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀) (massiveFermionSecond Γ e₀ v) := by
  obtain ⟨_,hJS,hLS⟩ := massiveGibbs_score_identities hΓ hP e₀ ξ he hξ v hv
  let E := fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
  let l := maxwellDirectionLinear ξ v
  let J := massiveFermionCurrent Γ e₀ v
  let H := massiveFermionSecond Γ e₀ v
  have hl := l.continuous_of_finiteDimensional
  have hj := (current_contDiff hΓ e₀ v).continuous
  have hgl := gibbsGrowth_linear l (maxwellDirectionLinear_harmonic ξ v)
  have hgj := current_growth hΓ hP e₀ v
  have h1 :
      E (fun A => l A * massiveGibbsScore ξ e₀ Γ v A)=
        E (fun A => l A^2)+e₀*E (fun A => l A*J A) := by
    have hpt : (fun A => l A * massiveGibbsScore ξ e₀ Γ v A)=
        (fun A => l A^2+e₀*(l A*J A)) := by funext A; unfold massiveGibbsScore J l; ring
    dsimp only [E]
    rw [hpt,expectation_add hΓ hP e₀ ξ he hξ (fun A => l A^2) (fun A => e₀*(l A*J A))
      (hl.pow 2) ((hl.mul hj).const_mul _) (by simpa [pow_two] using gibbsGrowth_mul hgl hgl)
      (gibbsGrowth_scale (gibbsGrowth_mul hgl hgj) _),expectation_scale]
  have h2 :
      E (fun A => J A * massiveGibbsScore ξ e₀ Γ v A)=
        E (fun A => l A*J A)+e₀*E (fun A => J A^2) := by
    have hpt : (fun A => J A * massiveGibbsScore ξ e₀ Γ v A)=
        (fun A => l A*J A+e₀*J A^2) := by funext A; unfold massiveGibbsScore J l; ring
    dsimp only [E]
    rw [hpt,expectation_add hΓ hP e₀ ξ he hξ (fun A => l A*J A) (fun A => e₀*J A^2)
      (hl.mul hj) ((hj.pow 2).const_mul _) (gibbsGrowth_mul hgl hgj)
      (gibbsGrowth_scale (by simpa [pow_two] using gibbsGrowth_mul hgj hgj) _),expectation_scale]
  change E (fun A => l A*massiveGibbsScore ξ e₀ Γ v A)=l v at hLS
  change E (fun A => J A*massiveGibbsScore ξ e₀ Γ v A)=e₀*E H at hJS
  change E (fun A => l A^2) ≤ l v at hvar
  rw [h1] at hLS
  rw [h2] at hJS
  have hnon : 0 ≤ E (fun A => l A*J A) := by
    by_contra! hneg
    have hmul := mul_neg_of_pos_of_neg he hneg
    linarith
  apply le_of_mul_le_mul_left _ he
  linarith

private theorem wilsonEffectiveAction_period (κ : ℝ) (Nf : ℕ) (A : NoncompactGaugeConfig L)
    (k : Link4D L → ℤ) :
    wilsonEffectiveAction κ Nf (fun p => A p+2*Real.pi*(k p:ℝ))=wilsonEffectiveAction κ Nf A := by
  have hU : antiperiodicLinks 1 (fun p => A p+2*Real.pi*(k p:ℝ))=antiperiodicLinks 1 A := by
    funext p
    rcases p with ⟨x,μ⟩
    unfold antiperiodicLinks
    simpa only [div_one] using congrArg (fun z => antiperiodicSign x μ*z)
      (linkU1_integerPeriod 1 one_pos A k x μ)
  unfold wilsonEffectiveAction
  rw [wilsonDiracMatrix_eq_linkMatrix,wilsonDiracMatrix_eq_linkMatrix,hU]

private theorem staggeredEffectiveAction_period (m : ℝ) (Nf : ℕ) (A : NoncompactGaugeConfig L)
    (k : Link4D L → ℤ) :
    staggeredEffectiveAction m Nf (fun p => A p+2*Real.pi*(k p:ℝ))=staggeredEffectiveAction m Nf A := by
  have hU : antiperiodicLinks 1 (fun p => A p+2*Real.pi*(k p:ℝ))=antiperiodicLinks 1 A := by
    funext p
    rcases p with ⟨x,μ⟩
    unfold antiperiodicLinks
    simpa only [div_one] using congrArg (fun z => antiperiodicSign x μ*z)
      (linkU1_integerPeriod 1 one_pos A k x μ)
  unfold staggeredEffectiveAction
  rw [staggeredDiracMatrix_eq_linkMatrix,staggeredDiracMatrix_eq_linkMatrix,hU]

theorem wilsonGibbsFermionWeight_eq (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ) (e₀ : ℝ) :
    massiveGibbsFermionWeight (wilsonEffectiveAction (L:=L) κ Nf) e₀ =
      wilsonFermionWeight (2*Nf) κ e₀ := by
  funext A
  have hD : wilsonDiracMatrix L κ 1 (e₀ • A)=wilsonDiracMatrix L κ e₀ A := by
    ext p q
    simp [wilsonDiracMatrix,linkU1,Pi.smul_apply,smul_eq_mul]
  have hn : 0 < ‖(wilsonDiracMatrix L κ 1 (e₀ • A)).det‖ :=
    norm_pos_iff.mpr (((Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit κ hκ _)).ne_zero)
  unfold massiveGibbsFermionWeight wilsonEffectiveAction wilsonFermionWeight
  rw [wilson_even_weight_norm]
  rw [show -(-(2*(Nf:ℝ))*Real.log ‖(wilsonDiracMatrix L κ 1 (e₀ • A)).det‖)=
    ((2*Nf:ℕ):ℝ)*Real.log ‖(wilsonDiracMatrix L κ 1 (e₀ • A)).det‖ by push_cast; ring]
  rw [Real.exp_nat_mul,Real.exp_log hn,hD]

theorem staggeredGibbsFermionWeight_eq (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (e₀ : ℝ) :
    massiveGibbsFermionWeight (staggeredEffectiveAction (L:=L) m Nf) e₀ =
      staggeredFermionWeight Nf m e₀ := by
  funext A
  have hD : staggeredDiracMatrix L m 1 (e₀ • A)=staggeredDiracMatrix L m e₀ A := by
    ext p q
    simp [staggeredDiracMatrix,linkU1,Pi.smul_apply,smul_eq_mul]
  have hn : 0 < ‖(staggeredDiracMatrix L m 1 (e₀ • A)).det‖ :=
    norm_pos_iff.mpr (((Matrix.isUnit_iff_isUnit_det _).mp (staggeredDirac_isUnit hEven m hm _)).ne_zero)
  unfold massiveGibbsFermionWeight staggeredEffectiveAction staggeredFermionWeight
  rw [show -(-(Nf:ℝ)*Real.log ‖(staggeredDiracMatrix L m 1 (e₀ • A)).det‖)=
    (Nf:ℝ)*Real.log ‖(staggeredDiracMatrix L m 1 (e₀ • A)).det‖ by ring]
  rw [Real.exp_nat_mul,Real.exp_log hn,hD,← staggeredDet_real hEven m e₀ A,
    ← Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (staggeredDet_pos hEven m e₀ hm A)]

/-- Exact Wilson Gibbs IBP, with the frozen expectation and actual
massive determinant action. -/
theorem wilsonGibbs_directional_ibp (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (O : NoncompactGaugeConfig L → ℝ) (hO : ContDiff ℝ 1 O)
    (hgO : GibbsTestGrowth O) (hgD : GibbsTestGrowth (fun A => fderiv ℝ O A v)) :
    wilsonExpectation L (2*Nf) κ e₀ ξ (fun A => fderiv ℝ O A v)=
    wilsonExpectation L (2*Nf) κ e₀ ξ
      (fun A => O A*massiveGibbsScore ξ e₀ (wilsonEffectiveAction κ Nf) v A) := by
  have h := massiveGibbs_directional_ibp (wilsonEffectiveAction_contDiff κ hκ Nf)
    (wilsonEffectiveAction_period κ Nf) e₀ ξ he hξ v hv O hO hgO hgD
  simpa only [wilsonGibbsFermionWeight_eq κ hκ Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    wilsonExpectation,wilsonPartitionFunction,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

/-- Exact staggered Gibbs IBP, with the frozen expectation and actual
massive determinant action. -/
theorem staggeredGibbs_directional_ibp (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (O : NoncompactGaugeConfig L → ℝ) (hO : ContDiff ℝ 1 O)
    (hgO : GibbsTestGrowth O) (hgD : GibbsTestGrowth (fun A => fderiv ℝ O A v)) :
    staggeredExpectation L Nf m e₀ ξ (fun A => fderiv ℝ O A v)=
    staggeredExpectation L Nf m e₀ ξ
      (fun A => O A*massiveGibbsScore ξ e₀ (staggeredEffectiveAction m Nf) v A) := by
  have h := massiveGibbs_directional_ibp (staggeredEffectiveAction_contDiff hEven m hm Nf)
    (staggeredEffectiveAction_period m Nf) e₀ ξ he hξ v hv O hO hgO hgD
  simpa only [staggeredGibbsFermionWeight_eq hEven m hm Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    staggeredExpectation,staggeredPartitionFunction,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem wilsonGibbs_score_identities (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    let E := wilsonExpectation L (2*Nf) κ e₀ ξ
    let S := massiveGibbsScore ξ e₀ (wilsonEffectiveAction κ Nf) v
    let J := massiveFermionCurrent (wilsonEffectiveAction κ Nf) e₀ v
    let H := massiveFermionSecond (wilsonEffectiveAction κ Nf) e₀ v
    let l := maxwellDirectionLinear ξ v
    E (fun A => S A^2)=l v+e₀^2*E H ∧ E (fun A => J A*S A)=e₀*E H ∧
    E (fun A => l A*S A)=l v := by
  have h := massiveGibbs_score_identities (wilsonEffectiveAction_contDiff κ hκ Nf)
    (wilsonEffectiveAction_period κ Nf) e₀ ξ he hξ v hv
  simpa only [wilsonGibbsFermionWeight_eq κ hκ Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    wilsonExpectation,wilsonPartitionFunction,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem staggeredGibbs_score_identities (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    let E := staggeredExpectation L Nf m e₀ ξ
    let S := massiveGibbsScore ξ e₀ (staggeredEffectiveAction m Nf) v
    let J := massiveFermionCurrent (staggeredEffectiveAction m Nf) e₀ v
    let H := massiveFermionSecond (staggeredEffectiveAction m Nf) e₀ v
    let l := maxwellDirectionLinear ξ v
    E (fun A => S A^2)=l v+e₀^2*E H ∧ E (fun A => J A*S A)=e₀*E H ∧
    E (fun A => l A*S A)=l v := by
  have h := massiveGibbs_score_identities (staggeredEffectiveAction_contDiff hEven m hm Nf)
    (staggeredEffectiveAction_period m Nf) e₀ ξ he hξ v hv
  simpa only [staggeredGibbsFermionWeight_eq hEven m hm Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    staggeredExpectation,staggeredPartitionFunction,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

/-- The free Gaussian variance of the literal Maxwell directional score.
This identity fixes the normalization in the interacting current bound. -/
theorem maxwellDirectionLinear_freeVariance (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    freeMaxwellExpectation L e₀ ξ (fun A => (maxwellDirectionLinear ξ v A)^2)=
      maxwellDirectionLinear ξ v v := by
  have h := (massiveGibbs_score_identities (Γ:=fun _ => 0)
    (contDiff_const) (fun _ _ => rfl) e₀ ξ he hξ v hv).1
  simpa [massiveGibbsScore,massiveFermionCurrent,massiveFermionSecond,massiveGibbsFermionWeight,
    fermionWeightedExpectation,shiftedFermionIntegral,freeMaxwellExpectation,freeMaxwellPartitionFunction]
    using h

/-- Current square is controlled by the actual averaged second derivative
on the same finite reflection-compatible boxes as the established
Gaussian domination theorem. -/
theorem wilsonGibbs_currentSq_le_second (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    wilsonExpectation L (2*Nf) κ e₀ ξ
      (fun A => (massiveFermionCurrent (wilsonEffectiveAction κ Nf) e₀ v A)^2) ≤
    wilsonExpectation L (2*Nf) κ e₀ ξ (massiveFermionSecond (wilsonEffectiveAction κ Nf) e₀ v) := by
  let Γ := wilsonEffectiveAction (L:=L) κ Nf
  let W := wilsonFermionWeight (L:=L) (2*Nf) κ e₀
  have hΓ := wilsonEffectiveAction_contDiff (L:=L) κ hκ Nf
  have hP := wilsonEffectiveAction_period (L:=L) κ Nf
  have hw : massiveGibbsFermionWeight Γ e₀=W := wilsonGibbsFermionWeight_eq κ hκ Nf e₀
  have hZ := expectation_denominator_pos hΓ hP e₀ ξ he hξ
  rw [show wilsonEffectiveAction κ Nf=Γ by rfl,hw] at hZ
  obtain ⟨C,hC⟩ := wilsonFermionWeight_bounded (L:=L) (2*Nf) κ e₀
  have hdom (h : NoncompactGaugeConfig L) : shiftedFermionIntegral e₀ ξ W h≤shiftedFermionIntegral e₀ ξ W 0 := by
    have hplus (A : NoncompactGaugeConfig L) : A+h=(fun e => A e+h e) := by funext e; simp [Pi.add_apply]
    unfold shiftedFermionIntegral
    simp_rw [hplus, add_zero]
    simpa [W,wilsonFermionWeight,wilsonShiftedPartitionFunction,
      wilsonPartitionFunction,wilsonBoltzmannWeight,freeMaxwellBoltzmannWeight,Pi.add_apply] using
      wilsonShiftedPartitionFunction_domination K hK hL Nf κ e₀ ξ he hξ h
  have hc := (finiteFermionLaplaceAndCovariance e₀ ξ he hξ W
    (continuous_wilsonFermionWeight (2*Nf) κ e₀) C hC
    (wilson_det_even_nonneg Nf κ e₀) hZ hdom (maxwellDirectionLinear ξ v)
    (maxwellDirectionLinear_harmonic ξ v)).2.1
  rw [maxwellDirectionLinear_freeVariance e₀ ξ he hξ v hv] at hc
  have hvar : fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
      (fun A => (maxwellDirectionLinear ξ v A)^2) ≤ maxwellDirectionLinear ξ v v := by
    rw [hw]; exact hc
  have h := massiveGibbs_currentSq_le_second hΓ hP e₀ ξ he hξ v hv hvar
  simpa only [wilsonGibbsFermionWeight_eq κ hκ Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    wilsonExpectation,wilsonPartitionFunction,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem staggeredGibbs_currentSq_le_second (K : Fin 4→ℕ) (hK : ∀ i,1≤K i)
    (hL : ∀ i,L i=4*K i) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0) :
    staggeredExpectation L Nf m e₀ ξ
      (fun A => (massiveFermionCurrent (staggeredEffectiveAction m Nf) e₀ v A)^2) ≤
    staggeredExpectation L Nf m e₀ ξ (massiveFermionSecond (staggeredEffectiveAction m Nf) e₀ v) := by
  have hEven (i : Fin 4) : 2∣L i := ⟨2*K i,by rw [hL]; omega⟩
  let Γ := staggeredEffectiveAction (L:=L) m Nf
  let W := staggeredFermionWeight (L:=L) Nf m e₀
  have hΓ := staggeredEffectiveAction_contDiff hEven m hm Nf
  have hP := staggeredEffectiveAction_period (L:=L) m Nf
  have hw : massiveGibbsFermionWeight Γ e₀=W := staggeredGibbsFermionWeight_eq hEven m hm Nf e₀
  have hZ := expectation_denominator_pos hΓ hP e₀ ξ he hξ
  rw [show staggeredEffectiveAction m Nf=Γ by rfl,hw] at hZ
  obtain ⟨C,hC⟩ := staggeredFermionWeight_bounded (L:=L) Nf m e₀
  have hdom (h : NoncompactGaugeConfig L) : shiftedFermionIntegral e₀ ξ W h≤shiftedFermionIntegral e₀ ξ W 0 := by
    have hplus (A : NoncompactGaugeConfig L) : A+h=(fun e => A e+h e) := by funext e; simp [Pi.add_apply]
    unfold shiftedFermionIntegral
    simp_rw [hplus, add_zero]
    simpa [W,staggeredFermionWeight,staggeredShiftedPartitionFunction,
      staggeredPartitionFunction,staggeredBoltzmannWeight,freeMaxwellBoltzmannWeight,Pi.add_apply] using
      staggeredShiftedPartitionFunction_domination K hK hL Nf m e₀ ξ hm.le he hξ h
  have hc := (finiteFermionLaplaceAndCovariance e₀ ξ he hξ W
    (continuous_staggeredFermionWeight Nf m e₀) C hC
    (staggered_det_pow_nonneg hEven Nf m e₀ hm.le) hZ hdom (maxwellDirectionLinear ξ v)
    (maxwellDirectionLinear_harmonic ξ v)).2.1
  rw [maxwellDirectionLinear_freeVariance e₀ ξ he hξ v hv] at hc
  have hvar : fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
      (fun A => (maxwellDirectionLinear ξ v A)^2) ≤ maxwellDirectionLinear ξ v v := by
    rw [hw]; exact hc
  have h := massiveGibbs_currentSq_le_second hΓ hP e₀ ξ he hξ v hv hvar
  simpa only [staggeredGibbsFermionWeight_eq hEven m hm Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    staggeredExpectation,staggeredPartitionFunction,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

/-- Four actual finite-volume test functions, including the unbounded
linear and exponential tests. The linear functional annihilates the
harmonic constants, as do the physical field strengths. -/
theorem massiveGibbs_linear_trigonometric_exponential_ibp {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ)
    (hP : ∀ A (k : Link4D L → ℤ), Γ (fun p => A p+2*Real.pi*(k p:ℝ))=Γ A)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) (hℓ : ∀ c,ℓ (harmonicEmbedding L c)=0) :
    let E := fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
    let S := massiveGibbsScore ξ e₀ Γ v
    E (fun A => ℓ A*S A)=ℓ v ∧
    E (fun A => Real.sin (ℓ A)*S A)=ℓ v*E (fun A => Real.cos (ℓ A)) ∧
    E (fun A => Real.cos (ℓ A)*S A)=-(ℓ v)*E (fun A => Real.sin (ℓ A)) ∧
    E (fun A => Real.exp (ℓ A)*S A)=ℓ v*E (fun A => Real.exp (ℓ A)) := by
  dsimp only
  let E := fermionWeightedExpectation e₀ ξ (massiveGibbsFermionWeight Γ e₀)
  let S := massiveGibbsScore ξ e₀ Γ v
  have hl := ℓ.toContinuousLinearMap.contDiff (n:=1)
  have hd (A : NoncompactGaugeConfig L) : fderiv ℝ ℓ A v=ℓ v := by
    change fderiv ℝ ℓ.toContinuousLinearMap A v=_
    rw [ℓ.toContinuousLinearMap.fderiv]; rfl
  have hs (A : NoncompactGaugeConfig L) :
      fderiv ℝ (fun A => Real.sin (ℓ A)) A v = ℓ v*Real.cos (ℓ A) := by
    have h := (ℓ.toContinuousLinearMap.hasFDerivAt (x:=A)).sin
    have hh := h.fderiv
    simp only [LinearMap.coe_toContinuousLinearMap'] at hh
    rw [hh]; simp [mul_comm]
  have hc (A : NoncompactGaugeConfig L) :
      fderiv ℝ (fun A => Real.cos (ℓ A)) A v = -(ℓ v)*Real.sin (ℓ A) := by
    have h := (ℓ.toContinuousLinearMap.hasFDerivAt (x:=A)).cos
    have hh := h.fderiv
    simp only [LinearMap.coe_toContinuousLinearMap'] at hh
    rw [hh]; simp [mul_comm]
  have hExp (A : NoncompactGaugeConfig L) :
      fderiv ℝ (fun A => Real.exp (ℓ A)) A v = ℓ v*Real.exp (ℓ A) := by
    have h := (ℓ.toContinuousLinearMap.hasFDerivAt (x:=A)).exp
    have hh := h.fderiv
    simp only [LinearMap.coe_toContinuousLinearMap'] at hh
    rw [hh]; simp [mul_comm]
  have hbSin : GibbsTestGrowth (fun A => Real.sin (ℓ A)) :=
    gibbsGrowth_bounded 1 zero_le_one (fun _ => Real.abs_sin_le_one _)
  have hbCos : GibbsTestGrowth (fun A => Real.cos (ℓ A)) :=
    gibbsGrowth_bounded 1 zero_le_one (fun _ => Real.abs_cos_le_one _)
  have hgExp := gibbsGrowth_exp ℓ hℓ
  have h1 := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv ℓ hl
    (gibbsGrowth_linear ℓ hℓ) (by simp_rw [hd]; exact gibbsGrowth_bounded _ (abs_nonneg (ℓ v)) (fun _ => le_rfl))
  have h2 := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv (fun A => Real.sin (ℓ A)) hl.sin
    hbSin (by simp_rw [hs]; exact gibbsGrowth_scale hbCos _)
  have h3 := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv (fun A => Real.cos (ℓ A)) hl.cos
    hbCos (by simp_rw [hc]; exact gibbsGrowth_scale hbSin _)
  have h4 := massiveGibbs_directional_ibp hΓ hP e₀ ξ he hξ v hv (fun A => Real.exp (ℓ A)) hl.exp
    hgExp (by simp_rw [hExp]; exact gibbsGrowth_scale hgExp _)
  simp_rw [hd] at h1
  rw [expectation_const hΓ hP e₀ ξ he hξ] at h1
  simp_rw [hs,expectation_scale] at h2
  simp_rw [hc,expectation_scale] at h3
  simp_rw [hExp,expectation_scale] at h4
  exact ⟨h1.symm,h2.symm,h3.symm,h4.symm⟩

theorem wilsonGibbs_linear_trigonometric_exponential_ibp (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) (hℓ : ∀ c,ℓ (harmonicEmbedding L c)=0) :
    let E := wilsonExpectation L (2*Nf) κ e₀ ξ
    let S := massiveGibbsScore ξ e₀ (wilsonEffectiveAction κ Nf) v
    E (fun A => ℓ A*S A)=ℓ v ∧
    E (fun A => Real.sin (ℓ A)*S A)=ℓ v*E (fun A => Real.cos (ℓ A)) ∧
    E (fun A => Real.cos (ℓ A)*S A)=-(ℓ v)*E (fun A => Real.sin (ℓ A)) ∧
    E (fun A => Real.exp (ℓ A)*S A)=ℓ v*E (fun A => Real.exp (ℓ A)) := by
  have h := massiveGibbs_linear_trigonometric_exponential_ibp (wilsonEffectiveAction_contDiff κ hκ Nf)
    (wilsonEffectiveAction_period κ Nf) e₀ ξ he hξ v hv ℓ hℓ
  simpa only [wilsonGibbsFermionWeight_eq κ hκ Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    wilsonExpectation,wilsonPartitionFunction,wilsonBoltzmannWeight,wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem staggeredGibbs_linear_trigonometric_exponential_ibp (hEven : ∀ μ, 2∣L μ)
    (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (v : NoncompactGaugeConfig L) (hv : harmonicMean L v=0)
    (ℓ : NoncompactGaugeConfig L →ₗ[ℝ] ℝ) (hℓ : ∀ c,ℓ (harmonicEmbedding L c)=0) :
    let E := staggeredExpectation L Nf m e₀ ξ
    let S := massiveGibbsScore ξ e₀ (staggeredEffectiveAction m Nf) v
    E (fun A => ℓ A*S A)=ℓ v ∧
    E (fun A => Real.sin (ℓ A)*S A)=ℓ v*E (fun A => Real.cos (ℓ A)) ∧
    E (fun A => Real.cos (ℓ A)*S A)=-(ℓ v)*E (fun A => Real.sin (ℓ A)) ∧
    E (fun A => Real.exp (ℓ A)*S A)=ℓ v*E (fun A => Real.exp (ℓ A)) := by
  have h := massiveGibbs_linear_trigonometric_exponential_ibp
    (staggeredEffectiveAction_contDiff hEven m hm Nf)
    (staggeredEffectiveAction_period m Nf) e₀ ξ he hξ v hv ℓ hℓ
  simpa only [staggeredGibbsFermionWeight_eq hEven m hm Nf e₀,fermionWeightedExpectation,shiftedFermionIntegral,add_zero,
    staggeredExpectation,staggeredPartitionFunction,staggeredBoltzmannWeight,staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem massiveGibbsScore_eq_fderiv {Γ : NoncompactGaugeConfig L → ℝ}
    (hΓ : ContDiff ℝ 2 Γ) (ξ e₀ : ℝ) (v A : NoncompactGaugeConfig L) :
    fderiv ℝ (fun B => maxwellAction B+gaugeFixingAction ξ B+Γ (e₀ • B)) A v =
      massiveGibbsScore ξ e₀ Γ v A := by
  have hf := ((maxwellTotalAction_contDiff (L:=L) ξ).differentiable (by norm_num) A).hasFDerivAt
  have hg : Differentiable ℝ (fun B : NoncompactGaugeConfig L => Γ (e₀ • B)) :=
    (hΓ.differentiable (by norm_num)).comp (by fun_prop)
  have hh := hf.add (hg A).hasFDerivAt
  have hfun : (fun A : NoncompactGaugeConfig L => maxwellAction A+gaugeFixingAction ξ A) +
      (fun B => Γ (e₀ • B)) = (fun B => maxwellAction B+gaugeFixingAction ξ B+Γ (e₀ • B)) := by
    funext B; simp only [Pi.add_apply]
  rw [hfun] at hh
  rw [hh.fderiv]
  simp only [add_apply,maxwellDirectionLinear_eq_fderiv,directional_smul_comp e₀ Γ
    (hΓ.differentiable (by norm_num)),massiveGibbsScore,massiveFermionCurrent]


/-- Admissible genuine Wilson tests are integrable against the original
unnormalized finite-volume Gibbs density, not just formally assigned a
Bochner integral. -/
theorem wilsonGibbs_integrable_test (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (O : NoncompactGaugeConfig L → ℝ) (hO : Continuous O) (hg : GibbsTestGrowth O) :
    IntegrableOn (fun A => wilsonBoltzmannWeight L (2*Nf) κ e₀ ξ A*O A)
      (zeroModeDomain L e₀) := by
  have h := expectation_integrable (wilsonEffectiveAction_contDiff κ hκ Nf)
    (wilsonEffectiveAction_period κ Nf) e₀ ξ he hξ O hO hg
  simpa only [wilsonGibbsFermionWeight_eq κ hκ Nf e₀,wilsonBoltzmannWeight,
    wilsonFermionWeight,freeMaxwellBoltzmannWeight] using h

theorem staggeredGibbs_integrable_test (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m) (Nf : ℕ)
    (e₀ ξ : ℝ) (he : 0<e₀) (hξ : 0<ξ)
    (O : NoncompactGaugeConfig L → ℝ) (hO : Continuous O) (hg : GibbsTestGrowth O) :
    IntegrableOn (fun A => staggeredBoltzmannWeight L Nf m e₀ ξ A*O A)
      (zeroModeDomain L e₀) := by
  have h := expectation_integrable (staggeredEffectiveAction_contDiff hEven m hm Nf)
    (staggeredEffectiveAction_period m Nf) e₀ ξ he hξ O hO hg
  simpa only [staggeredGibbsFermionWeight_eq hEven m hm Nf e₀,staggeredBoltzmannWeight,
    staggeredFermionWeight,freeMaxwellBoltzmannWeight] using h

/-- Actual score, current, and second derivative are continuous
admissible tests. Together with the multiplicative growth theorem this
provides all square, mixed-product, and exponentially tilted integrability
for Cramér–Rao and Stein. -/
theorem wilsonGibbs_score_test_growth (κ : ℝ) (hκ : |κ|<1/8) (Nf : ℕ) (e₀ ξ : ℝ)
    (v : NoncompactGaugeConfig L) :
    let Γ := wilsonEffectiveAction κ Nf
    let S := massiveGibbsScore ξ e₀ Γ v
    let J := massiveFermionCurrent Γ e₀ v
    let H := massiveFermionSecond Γ e₀ v
    (Continuous S ∧ GibbsTestGrowth S) ∧
    (Continuous J ∧ GibbsTestGrowth J) ∧
    (Continuous H ∧ GibbsTestGrowth H) := by
  have hΓ := wilsonEffectiveAction_contDiff (L:=L) κ hκ Nf
  have hP := wilsonEffectiveAction_period (L:=L) κ Nf
  exact ⟨⟨(score_contDiff hΓ ξ e₀ v).continuous,score_growth hΓ hP ξ e₀ v⟩,
    ⟨(current_contDiff hΓ e₀ v).continuous,current_growth hΓ hP e₀ v⟩,
    ⟨second_continuous hΓ e₀ v,second_growth hΓ hP e₀ v⟩⟩

theorem staggeredGibbs_score_test_growth (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m)
    (Nf : ℕ) (e₀ ξ : ℝ) (v : NoncompactGaugeConfig L) :
    let Γ := staggeredEffectiveAction m Nf
    let S := massiveGibbsScore ξ e₀ Γ v
    let J := massiveFermionCurrent Γ e₀ v
    let H := massiveFermionSecond Γ e₀ v
    (Continuous S ∧ GibbsTestGrowth S) ∧
    (Continuous J ∧ GibbsTestGrowth J) ∧
    (Continuous H ∧ GibbsTestGrowth H) := by
  have hΓ := staggeredEffectiveAction_contDiff hEven m hm Nf
  have hP := staggeredEffectiveAction_period (L:=L) m Nf
  exact ⟨⟨(score_contDiff hΓ ξ e₀ v).continuous,score_growth hΓ hP ξ e₀ v⟩,
    ⟨(current_contDiff hΓ e₀ v).continuous,current_growth hΓ hP e₀ v⟩,
    ⟨second_continuous hΓ e₀ v,second_growth hΓ hP e₀ v⟩⟩

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
