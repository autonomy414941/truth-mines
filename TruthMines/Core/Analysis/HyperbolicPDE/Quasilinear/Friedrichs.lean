module

public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanSobolevGraph
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Self-adjoint resolvent smoothing on the native Bessel scale
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory TemperedDistribution FourierTransform Set
open scoped BesselPotentialSpace SchwartzMap ENNReal Topology InnerProductSpace
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private abbrev Ltwo (E : Type*) [MeasureSpace E] : Type _ := Lp ℂ 2 (volume:Measure E)

private def mulOnLtwo (q:Lp ℂ ⊤ (volume:Measure E)) : Ltwo E→L[ℂ]Ltwo E :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 q

private theorem mulOnLtwo_eq (q:Lp ℂ ⊤ (volume:Measure E)) (u:Ltwo E) :
    mulOnLtwo q u=(q • u:Ltwo E) := rfl

private theorem mulOnLtwo_bound {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (C:ℝ) (bound:∀ x,‖m x‖≤C) (u:Ltwo E) :
    ‖mulOnLtwo (hm.toLp m) u‖ ≤ C*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (hm.toLp m) u, hm.coeFn_toLp] with x hx he
  change ‖((hm.toLp m) • u : Ltwo E) x‖≤C*‖u x‖
  rw [hx]
  change ‖(hm.toLp m) x*u x‖≤C*‖u x‖
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (bound x) (norm_nonneg _)

/-- The same frequency coordinate on every native Bessel scale. -/
private def specCoord (s:ℝ) : H^{s}(E) ≃ₗᵢ[ℂ] Ltwo E :=
  (BesselPotentialSpace.toLpₗᵢ E ℂ s 2).trans (Lp.fourierTransformₗᵢ E ℂ)

/-- Genuine L² multiplier in Bessel-Plancherel coordinates; no postulated smoothing operator. -/
private def liftMul (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E)) :
    H^{s}(E) →L[ℂ] H^{t}(E) :=
  ((specCoord t).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((mulOnLtwo (hm.toLp m)).comp (specCoord s).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem liftMul_coord (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E)) (u:H^{s}(E)) :
    specCoord t (liftMul s t hm u)=mulOnLtwo (hm.toLp m) (specCoord s u) :=
  (specCoord t).apply_symm_apply _

private theorem liftMul_bound (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (C:ℝ) (bound:∀ x,‖m x‖≤C) (u:H^{s}(E)) : ‖liftMul s t hm u‖≤C*‖u‖ := by
  rw [←(specCoord t).norm_map (liftMul s t hm u),liftMul_coord,←(specCoord s).norm_map u]
  exact mulOnLtwo_bound hm C bound _

private theorem specCoord_distr (s:ℝ) (u:H^{s}(E)) :
    ((specCoord s u:Ltwo E):𝓢'(E,ℂ))=𝓕 (besselPotential E ℂ s u.toDistr) := by
  rw [show specCoord s u=(Lp.fourierTransformₗᵢ E ℂ) ((BesselPotentialSpace.toLpₗᵢ E ℂ s 2) u) from rfl,
    BesselPotentialSpace.toLpₗᵢ_apply,u.bessel_toDistr_eq_toLp,Lp.fourier_toTemperedDistribution_eq]
  rfl

private theorem mul_comm_bessel (s:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth) (u:𝓢'(E,ℂ)) :
    besselPotential E ℂ s (fourierMultiplierCLM ℂ m u)=fourierMultiplierCLM ℂ m (besselPotential E ℂ s u) := by
  rw [besselPotential,fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) h,
    fourierMultiplierCLM_fourierMultiplierCLM_apply h (by fun_prop),mul_comm]

private theorem liftMul_physical (s t:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth)
    (hm:MemLp m ⊤ (volume:Measure E)) (u:H^{s}(E)) :
    besselPotential E ℂ t (liftMul s t hm u).toDistr=fourierMultiplierCLM ℂ m (besselPotential E ℂ s u.toDistr) := by
  have e := congrArg (fun a:Ltwo E => (a:𝓢'(E,ℂ))) (liftMul_coord s t hm u)
  change ((specCoord t (liftMul s t hm u):Ltwo E):𝓢'(E,ℂ))=((mulOnLtwo (hm.toLp m) (specCoord s u)):𝓢'(E,ℂ)) at e
  rw [specCoord_distr,mulOnLtwo_eq,Lp.toTemperedDistribution_smul_eq h,specCoord_distr] at e
  have ef := congrArg (fun v:𝓢'(E,ℂ)=>𝓕⁻ v) e
  change 𝓕⁻ (𝓕 _) = fourierMultiplierCLM ℂ m (besselPotential E ℂ s u.toDistr) at ef
  rwa [fourierInv_fourier_eq] at ef

private abbrev wt (d:ℝ) (x:E) : ℂ := ((1+‖x‖^2)^(d/2):ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem wt_growth (d:ℝ) : (wt (E:=E) d).HasTemperateGrowth := by
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (d/2))

/-- Exact distributional symbol and sharp norm across the full native real-order Bessel scale. -/
private theorem weighted_realization (s d:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth) (C:ℝ)
    (b:∀ x,‖m x*wt d x‖≤C) : ∃ M:H^{s}(E)→L[ℂ]H^{s+d}(E), ∀ u,
      (M u).toDistr=fourierMultiplierCLM ℂ m u.toDistr ∧ ‖M u‖≤C*‖u‖ := by
  have hw := wt_growth (E:=E) d
  let mw := m*wt d
  have hmw : mw.HasTemperateGrowth := h.mul hw
  let hm : MemLp mw ⊤ (volume:Measure E) :=
    memLp_top_of_bound hmw.1.continuous.aestronglyMeasurable C (.of_forall b)
  refine ⟨liftMul s (s+d) hm,fun u=>⟨?_,liftMul_bound s (s+d) hm C b u⟩⟩
  have e := liftMul_physical s (s+d) hmw hm u
  change besselPotential E ℂ (s+d) _=fourierMultiplierCLM ℂ (m*wt d) _ at e
  rw [←fourierMultiplierCLM_fourierMultiplierCLM_apply h hw,←mul_comm_bessel s h] at e
  change besselPotential E ℂ (s+d) _=besselPotential E ℂ d (besselPotential E ℂ s _) at e
  rw [besselPotential_besselPotential_apply] at e
  have ed := congrArg (besselPotential E ℂ (-(s+d))) e
  simpa using ed

private theorem mulOnLtwo_symmetric {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (real:∀ x,star (m x)=m x) (u v:Ltwo E) :
    ⟪mulOnLtwo (hm.toLp m) u,v⟫_ℂ=⟪u,mulOnLtwo (hm.toLp m) v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (hm.toLp m) u,Lp.coeFn_lpSMul (r:=2) (hm.toLp m) v,hm.coeFn_toLp] with x hu hv he
  change ⟪((hm.toLp m) • u:Ltwo E) x,v x⟫_ℂ=⟪u x,((hm.toLp m) • v:Ltwo E) x⟫_ℂ
  rw [hu,hv]
  change ⟪(hm.toLp m) x • u x,v x⟫_ℂ=⟪u x,(hm.toLp m) x • v x⟫_ℂ
  rw [he,inner_smul_left,inner_smul_right]
  exact congrArg (fun z:ℂ=>z*⟪u x,v x⟫_ℂ) (real x)

private theorem liftMul_symmetric (s:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (real:∀ x,star (m x)=m x) (u v:H^{s}(E)) :
    ⟪liftMul s s hm u,v⟫_ℂ=⟪u,liftMul s s hm v⟫_ℂ := by
  rw [←(specCoord s).inner_map_map (liftMul s s hm u) v,
    ←(specCoord s).inner_map_map u (liftMul s s hm v),liftMul_coord,liftMul_coord]
  exact mulOnLtwo_symmetric hm real _ _

/-- Frequency response of (I-h²Δ/(4π²))⁻¹. -/
def resolventSymbol (h:ℝ) (x:E) : ℂ := (((1+‖h • x‖^2)^(-(1:ℝ))):ℝ)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem symbol_growth (h:ℝ) : (resolventSymbol (E:=E) h).HasTemperateGrowth := by
  have hg := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (-(1:ℝ))).comp
    ((h • ContinuousLinearMap.id ℝ E).hasTemperateGrowth)
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hg

private theorem scalar_estimates {r h:ℝ} (rr:0≤r) (hh:0<h) :
    let m:ℝ := (1+(h*r)^2)⁻¹
    0≤m ∧ m≤1 ∧ Real.sqrt (1+r^2)*m ≤ 1+(2*h)⁻¹ ∧
      (1-m)/Real.sqrt (1+r^2) ≤ h/2 := by
  dsimp only
  let a:=h*r
  have ha:0≤a := mul_nonneg hh.le rr
  have hp:0<1+a^2 := by positivity
  have hs:0<Real.sqrt (1+r^2) := Real.sqrt_pos.2 (by positivity)
  have upper : Real.sqrt (1+r^2)≤1+r := by nlinarith [Real.sq_sqrt (by positivity : 0≤1+r^2)]
  have lower : r≤Real.sqrt (1+r^2) := by nlinarith [Real.sq_sqrt (by positivity : 0≤1+r^2)]
  have one : (1+a^2)⁻¹≤1 := (inv_le_one₀ hp).2 (by nlinarith [sq_nonneg a])
  have mpos : 0≤(1+a^2)⁻¹ := (inv_pos.2 hp).le
  have amo : a*(1+a^2)⁻¹ ≤ 1/2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ hp]
    nlinarith [sq_nonneg (a-1)]
  have rm : r*(1+a^2)⁻¹≤(2*h)⁻¹ := by
    apply (mul_le_mul_iff_right₀ hh).1
    have cancel : h*(2*h)⁻¹=1/2 := by field_simp
    rw [cancel,←mul_assoc]
    exact amo
  have de : 1-(1+a^2)⁻¹=a*(a*(1+a^2)⁻¹) := by field_simp; ring
  refine ⟨mpos,one,?_,?_⟩
  · calc
      _ ≤ (1+r)*(1+a^2)⁻¹ := mul_le_mul_of_nonneg_right upper mpos
      _ ≤ 1+(2*h)⁻¹ := by rw [add_mul,one_mul]; exact add_le_add one rm
  · apply (div_le_iff₀ hs).2
    rw [show (h*r)=a by rfl,de]
    calc
      _ ≤ a*(1/2) := mul_le_mul_of_nonneg_left amo ha
      _ ≤ h/2*Real.sqrt (1+r^2) := by dsimp [a]; nlinarith [mul_le_mul_of_nonneg_left lower hh.le]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem symbol_value (h:ℝ) (hh:0<h) (x:E) :
    resolventSymbol h x = (((1+(h*‖x‖)^2)⁻¹:ℝ):ℂ) := by
  simp [resolventSymbol,Real.rpow_neg_one,norm_smul,Real.norm_eq_abs,abs_of_pos hh]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_one_value (x:E) : wt 1 x=(Real.sqrt (1+‖x‖^2):ℂ) := by
  rw [Real.sqrt_eq_rpow]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_neg_one_value (x:E) :
    wt (-1) x=(((Real.sqrt (1+‖x‖^2))⁻¹:ℝ):ℂ) := by
  change (((1+‖x‖^2)^((-1:ℝ)/2):ℝ):ℂ)=_
  rw [show (-1:ℝ)/2=-(1/2:ℝ) by ring,Real.rpow_neg (by positivity),Real.sqrt_eq_rpow]

private theorem error_physical (h:ℝ) (u:𝓢'(E,ℂ)) :
    fourierMultiplierCLM ℂ ((fun _:E => (1:ℂ))-resolventSymbol h) u=u-fourierMultiplierCLM ℂ (resolventSymbol h) u := by
  simp only [fourierMultiplierCLM_apply,smulLeftCLM_sub (Function.HasTemperateGrowth.const 1) (symbol_growth h),
    sub_apply,smulLeftCLM_const,one_smul]
  change (fourierInvCLM ℂ 𝓢'(E,ℂ)) (𝓕 u-_) = _
  rw [map_sub]
  change 𝓕⁻ (𝓕 u)-_=_
  rw [fourierInv_fourier_eq]
  rfl

/-- A self-adjoint contraction on H^s, gaining one derivative with an explicit h-dependent
norm, with O(h) error after losing one derivative. The distributions and Bessel spaces
are the genuine Mathlib objects; all h>0, without a low-frequency or data restriction. -/
theorem resolvent_regularization (s h:ℝ) (hh:0<h) :
    ∃ (J:H^{s}(E)→L[ℂ]H^{s}(E)) (G:H^{s}(E)→L[ℂ]H^{s+1}(E))
      (R:H^{s}(E)→L[ℂ]H^{s-1}(E)), ∀ u,
      (J u).toDistr=fourierMultiplierCLM ℂ (resolventSymbol h) u.toDistr ∧
      ‖J u‖≤‖u‖ ∧ (∀ v,⟪J u,v⟫_ℂ=⟪u,J v⟫_ℂ) ∧
      (G u).toDistr=(J u).toDistr ∧ ‖G u‖≤(1+(2*h)⁻¹)*‖u‖ ∧
      (R u).toDistr=u.toDistr-(J u).toDistr ∧ ‖R u‖≤h/2*‖u‖ := by
  have growth:=symbol_growth (E:=E) h
  have sym (x:E) : star (resolventSymbol h x)=resolventSymbol h x := by rw [symbol_value h hh]; simp
  have b (x:E) : ‖resolventSymbol h x‖≤1 := by
    have est := scalar_estimates (norm_nonneg x) hh
    rw [symbol_value h hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg est.1]
    exact est.2.1
  let hm : MemLp (resolventSymbol h) ⊤ (volume:Measure E) :=
    memLp_top_of_bound growth.1.continuous.aestronglyMeasurable 1 (.of_forall b)
  let J := liftMul s s hm
  have jd (u:H^{s}(E)) : (J u).toDistr=fourierMultiplierCLM ℂ (resolventSymbol h) u.toDistr := by
    have e:=liftMul_physical s s growth hm u
    rw [←mul_comm_bessel s growth] at e
    have ed:=congrArg (besselPotential E ℂ (-s)) e
    simpa [J] using ed
  have bg (x:E) : ‖resolventSymbol h x*wt 1 x‖≤1+(2*h)⁻¹ := by
    have est:=scalar_estimates (norm_nonneg x) hh
    rw [norm_mul,symbol_value h hh,weight_one_value,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg est.1,abs_of_nonneg (Real.sqrt_nonneg _),mul_comm]
    exact est.2.2.1
  have br (x:E) : ‖((1:ℂ)-resolventSymbol h x)*wt (-1) x‖≤h/2 := by
    have est:=scalar_estimates (norm_nonneg x) hh
    simp only [symbol_value h hh,weight_neg_one_value,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.2 est.2.1) (inv_nonneg.2 (Real.sqrt_nonneg _)))]
    simpa only [div_eq_mul_inv] using est.2.2.2
  obtain ⟨G,hG⟩ := weighted_realization s 1 growth _ bg
  obtain ⟨R,hR⟩ := weighted_realization s (-1) ((Function.HasTemperateGrowth.const (1:ℂ)).sub growth) _ br
  refine ⟨J,G,R,fun u=>⟨jd u,?_,fun v=>liftMul_symmetric s hm sym u v,
    (hG u).1.trans (jd u).symm,(hG u).2,?_,(hR u).2⟩⟩
  · simpa [J] using liftMul_bound s s hm 1 b u
  · rw [(hR u).1,error_physical,jd]

open scoped LineDeriv in
/-- The exact distributional operator commutes with spatial directional derivatives,
including for distributions with no classical pointwise derivatives. -/
theorem resolvent_commutes_derivative (h:ℝ) (v:E) (u:𝓢'(E,ℂ)) :
    ∂_{v} (fourierMultiplierCLM ℂ (resolventSymbol h) u)=
      fourierMultiplierCLM ℂ (resolventSymbol h) (∂_{v} u) := by
  rw [lineDeriv_eq_fourierMultiplierCLM,lineDeriv_eq_fourierMultiplierCLM,
    ContinuousLinearMap.map_smul_of_tower,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (symbol_growth h) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (symbol_growth h),
    mul_comm (resolventSymbol h) (fun x : E => (⟪x,v⟫_ℝ : ℂ))]

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
