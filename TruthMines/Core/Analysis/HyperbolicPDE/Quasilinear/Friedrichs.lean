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
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
private abbrev Ltwo (E : Type*) [MeasureSpace E] (V : Type*) [NormedAddCommGroup V] : Type _ := Lp V 2 (volume:Measure E)

private def mulOnLtwo (q:Lp ℂ ⊤ (volume:Measure E)) : Ltwo E V→L[ℂ]Ltwo E V :=
  (ContinuousLinearMap.lsmul (E:=V) ℂ ℂ).holderL volume ⊤ 2 2 q

omit [CompleteSpace V] in
private theorem mulOnLtwo_eq (q:Lp ℂ ⊤ (volume:Measure E)) (u:Ltwo E V) :
    mulOnLtwo q u=(q • u:Ltwo E V) := rfl

omit [CompleteSpace V] in
private theorem mulOnLtwo_bound {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (C:ℝ) (bound:∀ x,‖m x‖≤C) (u:Ltwo E V) :
    ‖mulOnLtwo (hm.toLp m) u‖ ≤ C*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (hm.toLp m) u, hm.coeFn_toLp] with x hx he
  change ‖((hm.toLp m) • u : Ltwo E V) x‖≤C*‖u x‖
  rw [hx]
  change ‖(hm.toLp m) x • u x‖≤C*‖u x‖
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right (bound x) (norm_nonneg _)

/-- The same frequency coordinate on every native Bessel scale. -/
private def specCoord (s:ℝ) : H^{s}(E, V) ≃ₗᵢ[ℂ] Ltwo E V :=
  (BesselPotentialSpace.toLpₗᵢ E V s 2).trans (Lp.fourierTransformₗᵢ E V)

/-- Genuine L² multiplier in Bessel-Plancherel coordinates; no postulated smoothing operator. -/
private def liftMul (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E)) :
    H^{s}(E, V) →L[ℂ] H^{t}(E, V) :=
  ((specCoord t).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((mulOnLtwo (hm.toLp m)).comp (specCoord s).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem liftMul_coord (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E)) (u:H^{s}(E, V)) :
    specCoord t (liftMul s t hm u)=mulOnLtwo (hm.toLp m) (specCoord s u) :=
  (specCoord t).apply_symm_apply _

private theorem liftMul_bound (s t:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (C:ℝ) (bound:∀ x,‖m x‖≤C) (u:H^{s}(E, V)) : ‖liftMul s t hm u‖≤C*‖u‖ := by
  rw [←(specCoord t).norm_map (liftMul s t hm u),liftMul_coord,←(specCoord s).norm_map u]
  exact mulOnLtwo_bound hm C bound _

private theorem specCoord_distr (s:ℝ) (u:H^{s}(E, V)) :
    ((specCoord s u:Ltwo E V):𝓢'(E,V))=𝓕 (besselPotential E V s u.toDistr) := by
  rw [show specCoord s u=(Lp.fourierTransformₗᵢ E V) ((BesselPotentialSpace.toLpₗᵢ E V s 2) u) from rfl,
    BesselPotentialSpace.toLpₗᵢ_apply,u.bessel_toDistr_eq_toLp,Lp.fourier_toTemperedDistribution_eq]
  rfl

omit [CompleteSpace V] in
private theorem mul_comm_bessel (s:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth) (u:𝓢'(E,V)) :
    besselPotential E V s (fourierMultiplierCLM V m u)=fourierMultiplierCLM V m (besselPotential E V s u) := by
  rw [besselPotential,fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) h,
    fourierMultiplierCLM_fourierMultiplierCLM_apply h (by fun_prop),mul_comm]

private theorem liftMul_physical (s t:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth)
    (hm:MemLp m ⊤ (volume:Measure E)) (u:H^{s}(E, V)) :
    besselPotential E V t (liftMul s t hm u).toDistr=fourierMultiplierCLM V m (besselPotential E V s u.toDistr) := by
  have e := congrArg (fun a:Ltwo E V => (a:𝓢'(E,V))) (liftMul_coord s t hm u)
  change ((specCoord t (liftMul s t hm u):Ltwo E V):𝓢'(E,V))=((mulOnLtwo (hm.toLp m) (specCoord s u)):𝓢'(E,V)) at e
  rw [specCoord_distr,mulOnLtwo_eq,Lp.toTemperedDistribution_smul_eq h,specCoord_distr] at e
  have ef := congrArg (fun v:𝓢'(E,V)=>𝓕⁻ v) e
  change 𝓕⁻ (𝓕 _) = fourierMultiplierCLM V m (besselPotential E V s u.toDistr) at ef
  rwa [fourierInv_fourier_eq] at ef

private abbrev wt (d:ℝ) (x:E) : ℂ := ((1+‖x‖^2)^(d/2):ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem wt_growth (d:ℝ) : (wt (E:=E) d).HasTemperateGrowth := by
  exact Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow E (d/2))

/-- Exact distributional symbol and sharp norm across the full native real-order Bessel scale. -/
private theorem weighted_realization (s d:ℝ) {m:E→ℂ} (h:m.HasTemperateGrowth) (C:ℝ)
    (b:∀ x,‖m x*wt d x‖≤C) : ∃ M:H^{s}(E, V)→L[ℂ]H^{s+d}(E, V), ∀ u,
      (M u).toDistr=fourierMultiplierCLM V m u.toDistr ∧ ‖M u‖≤C*‖u‖ := by
  have hw := wt_growth (E:=E) d
  let mw := m*wt d
  have hmw : mw.HasTemperateGrowth := h.mul hw
  let hm : MemLp mw ⊤ (volume:Measure E) :=
    memLp_top_of_bound hmw.1.continuous.aestronglyMeasurable C (.of_forall b)
  refine ⟨liftMul s (s+d) hm,fun u=>⟨?_,liftMul_bound s (s+d) hm C b u⟩⟩
  have e := liftMul_physical s (s+d) hmw hm u
  change besselPotential E V (s+d) _=fourierMultiplierCLM V (m*wt d) _ at e
  rw [←fourierMultiplierCLM_fourierMultiplierCLM_apply h hw,←mul_comm_bessel s h] at e
  change besselPotential E V (s+d) _=besselPotential E V d (besselPotential E V s _) at e
  rw [besselPotential_besselPotential_apply] at e
  have ed := congrArg (besselPotential E V (-(s+d))) e
  simpa using ed

omit [CompleteSpace V] in
private theorem mulOnLtwo_symmetric {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (real:∀ x,star (m x)=m x) (u v:Ltwo E V) :
    ⟪mulOnLtwo (hm.toLp m) u,v⟫_ℂ=⟪u,mulOnLtwo (hm.toLp m) v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (hm.toLp m) u,Lp.coeFn_lpSMul (r:=2) (hm.toLp m) v,hm.coeFn_toLp] with x hu hv he
  change ⟪((hm.toLp m) • u:Ltwo E V) x,v x⟫_ℂ=⟪u x,((hm.toLp m) • v:Ltwo E V) x⟫_ℂ
  rw [hu,hv]
  change ⟪(hm.toLp m) x • u x,v x⟫_ℂ=⟪u x,(hm.toLp m) x • v x⟫_ℂ
  rw [he,inner_smul_left,inner_smul_right]
  exact congrArg (fun z:ℂ=>z*⟪u x,v x⟫_ℂ) (real x)

private theorem liftMul_symmetric (s:ℝ) {m:E→ℂ} (hm:MemLp m ⊤ (volume:Measure E))
    (real:∀ x,star (m x)=m x) (u v:H^{s}(E, V)) :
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

omit [CompleteSpace V] in
private theorem error_physical (h:ℝ) (u:𝓢'(E,V)) :
    fourierMultiplierCLM V ((fun _:E => (1:ℂ))-resolventSymbol h) u=u-fourierMultiplierCLM V (resolventSymbol h) u := by
  simp only [fourierMultiplierCLM_apply,smulLeftCLM_sub (Function.HasTemperateGrowth.const 1) (symbol_growth h),
    sub_apply,smulLeftCLM_const,one_smul]
  change (fourierInvCLM ℂ 𝓢'(E,V)) (𝓕 u-_) = _
  rw [map_sub]
  change 𝓕⁻ (𝓕 u)-_=_
  rw [fourierInv_fourier_eq]
  rfl

/-- A self-adjoint contraction on H^s, gaining one derivative with an explicit h-dependent
norm, with O(h) error after losing one derivative. The distributions and Bessel spaces
are the genuine Mathlib objects; all h>0, without a low-frequency or data restriction. -/
theorem resolvent_regularization (s h:ℝ) (hh:0<h) :
    ∃ (J:H^{s}(E, V)→L[ℂ]H^{s}(E, V)) (G:H^{s}(E, V)→L[ℂ]H^{s+1}(E, V))
      (R:H^{s}(E, V)→L[ℂ]H^{s-1}(E, V)), ∀ u,
      (J u).toDistr=fourierMultiplierCLM V (resolventSymbol h) u.toDistr ∧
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
  let J := liftMul (V := V) s s hm
  have jd (u:H^{s}(E, V)) : (J u).toDistr=fourierMultiplierCLM V (resolventSymbol h) u.toDistr := by
    have e:=liftMul_physical (V:=V) s s growth hm u
    rw [←mul_comm_bessel s growth] at e
    have ed:=congrArg (besselPotential E V (-s)) e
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
  obtain ⟨G,hG⟩ := weighted_realization (V := V) s 1 growth _ bg
  obtain ⟨R,hR⟩ := weighted_realization (V := V) s (-1) ((Function.HasTemperateGrowth.const (1:ℂ)).sub growth) _ br
  refine ⟨J,G,R,fun u=>⟨jd u,?_,fun v=>liftMul_symmetric s hm sym u v,
    (hG u).1.trans (jd u).symm,(hG u).2,?_,(hR u).2⟩⟩
  · simpa [J] using liftMul_bound s s hm 1 b u
  · rw [(hR u).1,error_physical,jd]

omit [CompleteSpace V] in
open scoped LineDeriv in
/-- The exact distributional operator commutes with spatial directional derivatives,
including for distributions with no classical pointwise derivatives. -/
theorem resolvent_commutes_derivative (h:ℝ) (v:E) (u:𝓢'(E,V)) :
    ∂_{v} (fourierMultiplierCLM V (resolventSymbol h) u)=
      fourierMultiplierCLM V (resolventSymbol h) (∂_{v} u) := by
  rw [lineDeriv_eq_fourierMultiplierCLM,lineDeriv_eq_fourierMultiplierCLM,
    ContinuousLinearMap.map_smul_of_tower,
    fourierMultiplierCLM_fourierMultiplierCLM_apply (symbol_growth h) (by fun_prop),
    fourierMultiplierCLM_fourierMultiplierCLM_apply (by fun_prop) (symbol_growth h),
    mul_comm (resolventSymbol h) (fun x : E => (⟪x,v⟫_ℝ : ℂ))]


/-- The same resolvent acts on physical-space L².  Conjugation by the native H⁰
isometry does not change the distribution: this lets the Sobolev approximants
be tested using an unweighted spatial integral. -/
theorem physical_resolvent (h : ℝ) (hh : 0 < h) :
    ∃ J : Lp V 2 (volume:Measure E) →L[ℂ] Lp V 2 (volume:Measure E), ∀ u,
      ((J u : Lp V 2 (volume:Measure E)) : 𝓢'(E,V)) =
        fourierMultiplierCLM V (resolventSymbol h) (u : 𝓢'(E,V)) ∧
      ‖J u‖≤‖u‖ ∧ ∀ v,⟪J u,v⟫_ℂ=⟪u,J v⟫_ℂ := by
  let S := BesselPotentialSpace.toLpₗᵢ E V 0 2
  have physical (w : H^{0}(E,V)) : ((S w : Lp V 2 (volume:Measure E)) : 𝓢'(E,V))=w.toDistr := by
    change (((BesselPotentialSpace.toLpₗᵢ E V 0 2) w : Lp V 2 (volume:Measure E)) : 𝓢'(E,V))=w.toDistr
    rw [BesselPotentialSpace.toLpₗᵢ_apply,←w.bessel_toDistr_eq_toLp,besselPotential_zero]
    rfl
  obtain ⟨T,_,_,ht⟩ := resolvent_regularization (E:=E) (V:=V) 0 h hh
  let J := S.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp S.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have action (u : Lp V 2 (volume:Measure E)) : J u=S (T (S.symm u)) := rfl
  have inv (u : Lp V 2 (volume:Measure E)) : (S.symm u).toDistr=(u : 𝓢'(E,V)) := by
    rw [←physical (S.symm u), S.apply_symm_apply]
  refine ⟨J,fun u=>⟨?_,?_,fun v=>?_⟩⟩
  · rw [action,physical,(ht _).1,inv]
  · rw [action,S.norm_map]
    exact (ht _).2.1.trans_eq (S.symm.norm_map u)
  · rw [action,action,←S.apply_symm_apply v]
    rw [S.inner_map_map,S.symm_apply_apply,←S.apply_symm_apply u,S.inner_map_map,S.symm_apply_apply]
    exact (ht _).2.2.1 _

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.Friedrichs
