module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.SmoothTransport
public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalCoefficients
import TruthMines.Core.Analysis.CompactTests
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TruthMines.Core.Analysis.HyperbolicPDE.WaveEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Smooth local Cauchy germs for nonlinear symmetric hyperbolic systems

We integrate the actual first-order energy and its symmetric current against a moving
spatial cutoff. This gives two-sided uniqueness against arbitrary local competitors.
Combining it with the common-time Friedrichs construction and localizing the initial
state and coefficients yields the unregularized Cauchy germ. Neither ellipticity outside
the original chart nor global energy of a competitor is required.

Classical context: T. Kato, *The Cauchy problem for quasi-linear symmetric hyperbolic
systems*, Arch. Rational Mech. Anal. 58 (1975), 181–205. This is the smooth local
existence and uniqueness part for three space dimensions and identity time coefficient,
not the sharp Sobolev continuous-dependence theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Function Set MeasureTheory Finset
open scoped ContDiff Topology NNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace LocalCone
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
local notation "ST" => ℝ × X

private def τ (H : ST → ℝ) (p : ST) := fderiv ℝ H p (1, 0)
private def ξ (H : ST → ℝ) (v : X) (p : ST) := fderiv ℝ H p (0, v)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem timeD {H : ST → ℝ} (h : ContDiff ℝ 1 H) (t : ℝ) (x : X) :
    HasDerivAt (fun r => H (r,x)) (τ H (t,x)) t := by
  have d : HasDerivAt (fun r : ℝ => (r,x)) ((1:ℝ),(0:X)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (h.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t d

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem spaceD {H : ST → ℝ} (h : ContDiff ℝ 1 H) (t : ℝ) (x v : X) :
    fderiv ℝ (fun y => H (t,y)) x v = ξ H v (t,x) := by
  have d := ((h.differentiable one_ne_zero (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  change fderiv ℝ (H ∘ Prod.mk t) x v = _
  simp [d,ξ]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem compact_slices {H : ST → ℝ} (h : HasCompactSupport H) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ t, H (t,x) = 0 := by
  refine ⟨Prod.snd '' tsupport H,h.image continuous_snd,fun x nx t => ?_⟩
  exact image_eq_zero_of_notMem_tsupport (fun h => nx ⟨(t,x),h,rfl⟩)

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem compact_slice {H : ST → ℝ} (h : HasCompactSupport H) (t : ℝ) :
    HasCompactSupport (fun x => H (t,x)) := by
  obtain ⟨K,ck,off⟩ := compact_slices h
  exact ck.of_isClosed_subset isClosed_closure <| closure_minimal
    (fun x hx => by_contra fun nx => hx (off x nx t)) ck.isClosed

omit [FiniteDimensional ℝ X] in
private theorem compact_integral_time (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {H : ST → ℝ} (hf : ContDiff ℝ 1 H) (cs : HasCompactSupport H) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, H (s,x) ∂μ) (∫ x, τ H (t,x) ∂μ) t := by
  obtain ⟨K,ck,off⟩ := compact_slices cs
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck
  let m := Measure.comap ((↑) : K → X) μ
  let : IsFiniteMeasure m := ⟨by
    change Measure.comap ((↑) : K → X) μ univ < ⊤
    simpa [comap_subtype_coe_apply ck.measurableSet] using (ck.measure_lt_top (μ := μ))⟩
  have cont : Continuous (fun z : ℝ × K => (z.1,(z.2:X))) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have a : Continuous (τ H) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have dc := hasDerivAt_compact_spatial_integral m isOpen_univ (mem_univ t)
    (F := fun s (x:K) => H (s,(x:X))) (D := fun s (x:K) => τ H (s,(x:X)))
    (hf.continuous.comp cont).continuousOn (a.comp cont).continuousOn
    (fun s _ x => timeD hf s x)
  have core (F : X → ℝ) (outside : ∀ x ∉ K, F x = 0) :
      (∫ x:K, F x ∂m) = ∫ x, F x ∂μ :=
    (integral_subtype_comap ck.measurableSet F).trans (setIntegral_eq_integral_of_forall_compl_eq_zero outside)
  have od (s : ℝ) (x : X) (nx : x ∉ K) : τ H (s,x) = 0 := by
    have eqn : (fun r => H (r,x)) = (fun _ : ℝ => (0 : ℝ)) := funext (off x nx)
    exact (timeD hf s x).unique (eqn ▸ hasDerivAt_const s 0)
  have eqfun : (fun s => ∫ x:K, H (s,(x:X)) ∂m) = (fun s => ∫ x, H (s,x) ∂μ) :=
    funext (fun s => core _ (fun x nx => off x nx s))
  rw [eqfun,core _ (od t)] at dc
  exact dc

private theorem divergence_integral (μ : Measure X) [μ.IsAddHaarMeasure]
    {H : ST → ℝ} (hf : ContDiff ℝ 1 H) (cs : HasCompactSupport H) (v : X) (t : ℝ) :
    ∫ x, ξ H v (t,x) ∂μ = 0 := by
  have s : TruthMines.Core.Analysis.IsC1TestOn univ (fun x => H (t,x)) :=
    ⟨hf.comp (contDiff_const.prodMk contDiff_id),compact_slice cs t,subset_univ _⟩
  simpa only [spaceD hf t] using s.integral_fderiv_eq_zero (μ := μ) v

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem compact_slice_integrable (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {H : ST → ℝ} (hc : Continuous H) (cs : HasCompactSupport H) (t : ℝ) :
    Integrable (fun x => H (t,x)) μ :=
  (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport (compact_slice cs t)

/-- A smooth compactly localized first-order energy with only a divergence and
linear growth on its right-hand side cannot appear from identically zero data.
No boundary condition on a spatial cone or energy bound on an original solution
is an assumption: the density and flux are the actual cut-off spatial tests. -/
private theorem divergence_growth_zero (μ : Measure X) [μ.IsAddHaarMeasure]
    (b : Fin 3 → X) (H : ST → ℝ) (J : Fin 3 → ST → ℝ)
    (sh : ContDiff ℝ 1 H) (sj : ∀ i, ContDiff ℝ 1 (J i))
    (ch : HasCompactSupport H) (cj : ∀ i, HasCompactSupport (J i))
    {s t K : ℝ} (st : s ≤ t)
    (ineq : ∀ r ∈ Icc s t, ∀ x, τ H (r,x) ≤ K*H (r,x) + ∑ i, ξ (J i) (b i) (r,x))
    (h0 : ∀ x, H (s,x) = 0) (hn : ∀ x, 0 ≤ H (t,x)) :
    ∀ x, H (t,x) = 0 := by
  classical
  let W := fun r => ∫ x, H (r,x) ∂μ
  let D := fun r => ∫ x, τ H (r,x) ∂μ
  have iH (r : ℝ) := compact_slice_integrable μ sh.continuous ch r
  have iD (r : ℝ) : Integrable (fun x => τ H (r,x)) μ :=
    compact_slice_integrable μ ((sh.continuous_fderiv one_ne_zero).clm_apply continuous_const) (ch.fderiv_apply ℝ (1,0)) r
  have iJ (r : ℝ) (i : Fin 3) : Integrable (fun x => ξ (J i) (b i) (r,x)) μ :=
    compact_slice_integrable μ (((sj i).continuous_fderiv one_ne_zero).clm_apply continuous_const) ((cj i).fderiv_apply ℝ (0,b i)) r
  have rate (r : ℝ) (ri : r ∈ Icc s t) : D r ≤ K*W r := by
    calc
      D r ≤ ∫ x, K*H (r,x) + ∑ i, ξ (J i) (b i) (r,x) ∂μ :=
        integral_mono (iD r) (((iH r).const_mul K).add (integrable_finsetSum Finset.univ (fun i _ => iJ r i))) (ineq r ri)
      _ = K*W r := by
        rw [integral_add ((iH r).const_mul K) (integrable_finsetSum Finset.univ (fun i _ => iJ r i)),
          integral_const_mul,integral_finsetSum _ (fun i _ => iJ r i)]
        simp only [divergence_integral μ (sj _) (cj _) _ r, Finset.sum_const_zero, add_zero, W]
  have bound := energy_le_of_derivative_bound (T := univ) W D K s t
    (fun r _ => compact_integral_time μ sh ch r) rate st (subset_univ _)
  have ws : W s = 0 := by simp [W,h0]
  rw [ws,mul_zero] at bound
  have iz : W t = 0 := le_antisymm bound (integral_nonneg hn)
  have ae := (integral_eq_zero_iff_of_nonneg hn (iH t)).mp iz
  have eqn := Measure.eq_of_ae_eq ae (sh.continuous.comp (continuous_const.prodMk continuous_id)) continuous_const
  exact congrFun eqn

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem prod_direction {f g : ST → ℝ} (sf : ContDiff ℝ 1 f) (sg : ContDiff ℝ 1 g)
    (p v : ST) : fderiv ℝ (fun z => f z*g z) p v = fderiv ℝ f p v*g p+f p*fderiv ℝ g p v := by
  have d := (((sf.differentiable one_ne_zero p).hasFDerivAt).mul ((sg.differentiable one_ne_zero p).hasFDerivAt)).fderiv
  change fderiv ℝ (f*g) p v = _
  rw [d]
  simp [mul_comm,add_comm]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem front_direction {φ : ST → ℝ} (sf : ContDiff ℝ 1 φ) (p v : ST) :
    fderiv ℝ (fun z => Real.smoothTransition (φ z)) p v = deriv Real.smoothTransition (φ p)*fderiv ℝ φ p v := by
  have d := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (φ p)).hasFDerivAt.comp p
    ((sf.differentiable one_ne_zero p).hasFDerivAt)
  change fderiv ℝ (Real.smoothTransition ∘ φ) p v = _
  rw [d.fderiv,ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv]
  simp [mul_comm]

/-- Finite propagation for a compactly extended classical energy pair.
The evolution inequality is needed only inside the moving front. The geometric
flux bound controls the moving front itself; exterior PDE behaviour is irrelevant. -/
private theorem local_energy_cone (μ : Measure X) [μ.IsAddHaarMeasure]
    (b : Fin 3 → X) (E : ST → ℝ) (P : Fin 3 → ST → ℝ) (φ : ST → ℝ)
    (se : ContDiff ℝ 1 E) (sp : ∀ i, ContDiff ℝ 1 (P i)) (sφ : ContDiff ℝ 1 φ)
    (ce : HasCompactSupport E) (cp : ∀ i, HasCompactSupport (P i))
    {s t K : ℝ} (st : s ≤ t)
    (growth : ∀ r ∈ Icc s t, ∀ x, 0 < φ (r,x) →
      τ E (r,x) ≤ K*E (r,x) + ∑ i, ξ (P i) (b i) (r,x))
    (front : ∀ r ∈ Icc s t, ∀ x, τ φ (r,x)*E (r,x) ≤ ∑ i, ξ φ (b i) (r,x)*P i (r,x))
    (init : ∀ x, 0 < φ (s,x) → E (s,x) = 0) (hn : ∀ x, 0 ≤ E (t,x)) :
    ∀ x, 0 < φ (t,x) → E (t,x) = 0 := by
  classical
  let χ := fun p => Real.smoothTransition (φ p)
  have sc : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp sφ
  let weighted := fun (z : ST → ℝ) p => χ p * z p
  have formula (z : ST → ℝ) (sz : ContDiff ℝ 1 z) (p v : ST) :
      fderiv ℝ (weighted z) p v = deriv Real.smoothTransition (φ p)*(fderiv ℝ φ p v*z p)+χ p*fderiv ℝ z p v := by
    change fderiv ℝ (fun p => χ p*z p) p v = _
    rw [prod_direction sc sz]
    change fderiv ℝ (fun q => Real.smoothTransition (φ q)) p v * z p + _ = _
    rw [front_direction sφ]
    ring
  have rate (r : ℝ) (ri : r ∈ Icc s t) (x : X) :
      τ (weighted E) (r,x) ≤ K*weighted E (r,x) + ∑ i, ξ (weighted (P i)) (b i) (r,x) := by
    let p := (r,x)
    let d := deriv Real.smoothTransition (φ p)
    have dd : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
    have g : χ p*τ E p ≤ χ p*(K*E p + ∑ i, ξ (P i) (b i) p) := by
      by_cases h : 0 < φ p
      · exact mul_le_mul_of_nonneg_left (growth r ri x h) (Real.smoothTransition.nonneg _)
      · have z : χ p=0 := Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)
        simp [z]
    have f := mul_le_mul_of_nonneg_left (front r ri x) dd
    have id (i : Fin 3) : ξ (weighted (P i)) (b i) p =
        d*(ξ φ (b i) p*P i p) + χ p*ξ (P i) (b i) p := formula (P i) (sp i) p (0,b i)
    change τ (weighted E) p ≤ K*(χ p*E p) + ∑ i, ξ (weighted (P i)) (b i) p
    have he : τ (weighted E) p = d*(τ φ p*E p)+χ p*τ E p := formula E se p (1,0)
    simp_rw [he,id]
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change d*(τ φ p*E p) ≤ d*∑ i, ξ φ (b i) p*P i p at f
    nlinarith only [g,f]
  have z := divergence_growth_zero μ b (weighted E) (fun i => weighted (P i))
    (sc.mul se) (fun i => sc.mul (sp i)) ce.mul_left (fun i => (cp i).mul_left) st rate
    (fun x => by
      by_cases h : 0 < φ (s,x)
      · simp [weighted,init x h]
      · simp [weighted,χ,Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)])
    (fun x => mul_nonneg (Real.smoothTransition.nonneg _) (hn x))
  exact fun x hx => (mul_eq_zero.mp (z x)).resolve_left (Real.smoothTransition.pos_of_pos hx).ne'

section TrueFlux
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open scoped InnerProductSpace
private def density (w : ST → V) (p : ST) := ⟪w p,w p⟫_ℝ
private def current (A : ST → V →L[ℝ] V) (w : ST → V) (p : ST) := ⟪w p,A p (w p)⟫_ℝ

private theorem current_size (A : V →L[ℝ] V) (u : V) :
    |⟪u,A u⟫_ℝ| ≤ ‖A‖*‖u‖^2 := calc
  _ ≤ ‖u‖*‖A u‖ := abs_real_inner_le_norm _ _
  _ ≤ ‖u‖*(‖A‖*‖u‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
  _ = _ := by ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem density_D (w : ST → V) (sw : Differentiable ℝ w) (p v : ST) :
    fderiv ℝ (density w) p v = 2*⟪w p,fderiv ℝ w p v⟫_ℝ := by
  unfold density
  rw [fderiv_inner_apply ℝ (sw p) (sw p), real_inner_comm (fderiv ℝ w p v) (w p)]
  ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem current_D (A : ST → V →L[ℝ] V) (w : ST → V) (sa : Differentiable ℝ A)
    (sw : Differentiable ℝ w) (p v : ST) (sym : (A p).toLinearMap.IsSymmetric) :
    fderiv ℝ (current A w) p v = 2*⟪w p,A p (fderiv ℝ w p v)⟫_ℝ + ⟪w p,(fderiv ℝ A p v) (w p)⟫_ℝ := by
  unfold current
  rw [fderiv_inner_apply ℝ (sw p) ((sa p).clm_apply (sw p)), fderiv_clm_apply (sa p) (sw p)]
  change ⟪w p,A p (fderiv ℝ w p v)+(fderiv ℝ A p v) (w p)⟫_ℝ + ⟪fderiv ℝ w p v,A p (w p)⟫_ℝ = _
  have eqn : ⟪fderiv ℝ w p v,A p (w p)⟫_ℝ = ⟪w p,A p (fderiv ℝ w p v)⟫_ℝ :=
    (real_inner_comm _ _).trans (sym.apply_clm _ _)
  rw [inner_add_right,eqn]
  ring

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem actual_local_growth (b : Fin 3 → X) (A : Fin 3 → ST → V →L[ℝ] V) (w : ST → V)
    (sa : ∀ i, Differentiable ℝ (A i)) (sw : Differentiable ℝ w) (p : ST) (L : ℝ)
    (sym : ∀ i, (A i p).toLinearMap.IsSymmetric)
    (residual : ‖fderiv ℝ w p (1,0) - ∑ i, A i p (fderiv ℝ w p (0,b i))‖ ≤ L*‖w p‖) :
    τ (density w) p ≤ (2*L + ∑ i, ‖fderiv ℝ (A i) p (0,b i)‖)*density w p +
      ∑ i, ξ (current (A i) w) (b i) p := by
  classical
  let q := fderiv ℝ w p (1,0) - ∑ i, A i p (fderiv ℝ w p (0,b i))
  have r : ⟪w p,q⟫_ℝ ≤ L*‖w p‖^2 := calc
    _ ≤ ‖w p‖*‖q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖w p‖*(L*‖w p‖) := mul_le_mul_of_nonneg_left residual (norm_nonneg _)
    _ = _ := by ring
  have dl : ∑ i, -(‖fderiv ℝ (A i) p (0,b i)‖*‖w p‖^2) ≤ ∑ i, ⟪w p,(fderiv ℝ (A i) p (0,b i)) (w p)⟫_ℝ :=
    sum_le_sum (fun i _ => (abs_le.mp (current_size _ _)).1)
  rw [sum_neg_distrib,← sum_mul] at dl
  have ex : ⟪w p,q⟫_ℝ = ⟪w p,fderiv ℝ w p (1,0)⟫_ℝ - ∑ i, ⟪w p,A i p (fderiv ℝ w p (0,b i))⟫_ℝ := by
    simp [q,inner_sub_right,inner_sum]
  rw [ex] at r
  simp only [τ,ξ,density_D w sw,current_D _ w (sa _) sw _ _ (sym _),sum_add_distrib,← mul_sum,
    density,real_inner_self_eq_norm_sq]
  linarith

/-- Forward germ uniqueness for a true first-order symmetric system up to a
zeroth-order perturbation on an open spacetime neighborhood. Its spatial
multiplier is supported inside the initial-data patch, so no boundary values
are needed on the rest of the time slab. -/
private theorem compact_forward_germ (μ : Measure X) [μ.IsAddHaarMeasure]
    (b : Fin 3 → X) (A : Fin 3 → ST → V →L[ℝ] V) (w : ST → V) (x₀ : X)
    (sw : ContDiff ℝ 1 w) (cs : HasCompactSupport w) (sa : ∀ i, ContDiff ℝ 1 (A i))
    (sym : ∀ i p, (A i p).toLinearMap.IsSymmetric)
    (U : Set ST) (nb : U ∈ 𝓝 ((0:ℝ),x₀)) (L : ℝ)
    (rate : ∀ p ∈ U, ‖fderiv ℝ w p (1,0) - ∑ i, A i p (fderiv ℝ w p (0,b i))‖ ≤ L*‖w p‖)
    (data : ∀ x, ((0:ℝ),x) ∈ U → w (0,x) = 0) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x₀), 0 ≤ p.1 → w p = 0 := by
  classical
  obtain ⟨I,hi,S,hs,inside⟩ := mem_nhds_prod_iff.mp nb
  obtain ⟨a,apos,act⟩ := Metric.mem_nhds_iff.mp hi
  obtain ⟨ψ,subψ,_,sψ,_,at0⟩ := exists_contDiff_tsupport_subset (n:=1) hs
  let Z := fun p : ST => ∑ i, ‖fderiv ℝ (A i) p (0,b i)‖
  let B := fun p : ST => ∑ i, |fderiv ℝ ψ p.2 (b i)| * ‖A i p‖
  have cz : Continuous Z := continuous_finsetSum _ (fun i _ => (((sa i).continuous_fderiv one_ne_zero).clm_apply continuous_const).norm)
  have cb : Continuous B := continuous_finsetSum _ (fun i _ => ((((sψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd).abs.mul (sa i).continuous.norm))
  obtain ⟨K,kbd⟩ := cs.isCompact.exists_bound_of_continuousOn cz.continuousOn
  obtain ⟨C,cbd⟩ := cs.isCompact.exists_bound_of_continuousOn cb.continuousOn
  let c := max 0 C
  have c0 : 0 ≤ c := le_max_left _ _
  let φ := fun p : ST => ψ p.2 - c*p.1
  have sφ : ContDiff ℝ 1 φ := (sψ.comp contDiff_snd).sub (contDiff_const.mul contDiff_fst)
  have der (p v : ST) : fderiv ℝ φ p v = fderiv ℝ ψ p.2 v.2 - c*v.1 := by
    have d := (((sψ.differentiable one_ne_zero p.2).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt).sub
      ((ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.const_smul c)).fderiv
    exact congrArg (fun F : ST →L[ℝ] ℝ => F v) d
  have ft (p : ST) : τ φ p = -c := by simp [τ,der]
  have fx (i : Fin 3) (p : ST) : ξ φ (b i) p = fderiv ℝ ψ p.2 (b i) := by simp [ξ,der]
  have ce : HasCompactSupport (density w) := cs.mono (fun p ne z => ne (by simp [density,z]))
  have cj (i : Fin 3) : HasCompactSupport (current (A i) w) := cs.mono (fun p ne z => ne (by simp [current,z]))
  have boundF (p : ST) : τ φ p*density w p ≤ ∑ i, ξ φ (b i) p*current (A i) w p := by
    by_cases hp : p ∈ tsupport w
    · have bc : B p ≤ c := (le_abs_self _).trans ((cbd p hp).trans (le_max_right _ _))
      have lo : ∑ i, -(|fderiv ℝ ψ p.2 (b i)| * ‖A i p‖*‖w p‖^2) ≤ ∑ i, ξ φ (b i) p*current (A i) w p := by
        apply sum_le_sum
        intro i _
        apply (abs_le.mp ?_).1
        rw [fx,abs_mul]
        simpa [current,mul_assoc] using mul_le_mul_of_nonneg_left (current_size (A i p) (w p)) (abs_nonneg (fderiv ℝ ψ p.2 (b i)))
      rw [sum_neg_distrib,← sum_mul] at lo
      change -(B p*‖w p‖^2) ≤ _ at lo
      rw [ft]
      simp only [density,real_inner_self_eq_norm_sq,neg_mul]
      exact (neg_le_neg (mul_le_mul_of_nonneg_right bc (sq_nonneg _))).trans lo
    · have z := image_eq_zero_of_notMem_tsupport hp
      simp [density,current,z]
  have pos : 0 < φ (0,x₀) := by simp [φ,at0]
  have near : {p : ST | |p.1| < a} ∈ 𝓝 ((0:ℝ),x₀) := (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by simpa using apos)
  filter_upwards [near,(isOpen_lt continuous_const sφ.continuous).mem_nhds pos] with p pt pf
  intro tp
  have slab (r : ℝ) (ri : r ∈ Icc 0 p.1) : r ∈ I := by
    apply act
    change dist r 0 < a
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ri.1]
    exact ri.2.trans_lt ((le_abs_self _).trans_lt pt)
  have swept (r : ℝ) (ri : r ∈ Icc 0 p.1) (x : X) (hφ : 0 < φ (r,x)) : (r,x) ∈ U := by
    have posψ : 0 < ψ x := by
      change 0 < ψ x - c*r at hφ
      linarith [mul_nonneg c0 ri.1]
    exact inside ⟨slab r ri,subψ (subset_tsupport _ posψ.ne')⟩
  have grow (r : ℝ) (ri : r ∈ Icc 0 p.1) (x : X) (hφ : 0 < φ (r,x)) :
      τ (density w) (r,x) ≤ (2*L+K)*density w (r,x) + ∑ i, ξ (current (A i) w) (b i) (r,x) := by
    have e := actual_local_growth b A w (fun i => (sa i).differentiable one_ne_zero)
      (sw.differentiable one_ne_zero) (r,x) L (fun i=>sym i _) (rate _ (swept r ri x hφ))
    suffices h : (2*L+Z (r,x))*density w (r,x) ≤ (2*L+K)*density w (r,x) from
      e.trans (add_le_add h le_rfl)
    by_cases hp : (r,x) ∈ tsupport w
    · exact mul_le_mul_of_nonneg_right (add_le_add_right ((le_abs_self _).trans (kbd _ hp)) _) (real_inner_self_nonneg)
    · simp [density,image_eq_zero_of_notMem_tsupport hp]
  have eqz := local_energy_cone μ b (density w) (fun i=>current (A i) w) φ (sw.inner ℝ sw)
    (fun i=>sw.inner ℝ ((sa i).clm_apply sw)) sφ ce cj tp grow (fun r _ x=>boundF (r,x))
    (fun x pos => by simp [density,data x (swept 0 (left_mem_Icc.mpr tp) x pos)])
    (fun _=>real_inner_self_nonneg)
  have z := eqz p.2 pf
  exact (inner_self_eq_zero.mp z)

private def reflectT : ST →L[ℝ] ST :=
  (-(ContinuousLinearMap.fst ℝ ℝ X)).prod (ContinuousLinearMap.snd ℝ ℝ X)
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem reflectT_pair (t : ℝ) (x : X) : reflectT (t,x) = (-t,x) := rfl
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem reflectT_twice (p : ST) : reflectT (reflectT p) = p := by
  rcases p with ⟨t,x⟩
  simp [reflectT_pair]

/-- A symmetric first-order differential inequality with an undifferentiated
error cannot have a nonzero germ from zero data. The estimate is two-sided in
time, a statement about a spacetime germ, not just forward uniqueness. -/
private theorem compact_symmetric_germ (μ : Measure X) [μ.IsAddHaarMeasure]
    (b : Fin 3 → X) (A : Fin 3 → ST → V →L[ℝ] V) (w : ST → V) (x₀ : X)
    (sw : ContDiff ℝ 1 w) (cs : HasCompactSupport w) (sa : ∀ i, ContDiff ℝ 1 (A i))
    (sym : ∀ i p, (A i p).toLinearMap.IsSymmetric)
    (U : Set ST) (nb : U ∈ 𝓝 ((0:ℝ),x₀)) (L : ℝ)
    (rate : ∀ p ∈ U, ‖fderiv ℝ w p (1,0) - ∑ i, A i p (fderiv ℝ w p (0,b i))‖ ≤ L*‖w p‖)
    (data : ∀ x, ((0:ℝ),x) ∈ U → w (0,x) = 0) :
    w =ᶠ[𝓝 ((0:ℝ),x₀)] 0 := by
  have fw := compact_forward_germ μ b A w x₀ sw cs sa sym U nb L rate data
  let S := reflectT (X:=X)
  have trans0 : Tendsto S (𝓝 ((0:ℝ),x₀)) (𝓝 ((0:ℝ),x₀)) := by
    simpa [S,reflectT_pair] using (S.continuous.tendsto ((0:ℝ),x₀))
  have cw : HasCompactSupport (w ∘ S) :=
    HasCompactSupport.intro (cs.isCompact.image S.continuous) (fun p hp => by
      change w (S p)=0
      exact image_eq_zero_of_notMem_tsupport (fun q => hp ⟨S p,q,reflectT_twice p⟩))
  let A' := fun (i : Fin 3) p => -(A i (S p))
  have newR (p : ST) (hp : p ∈ S ⁻¹' U) :
      ‖fderiv ℝ (w ∘ S) p (1,0) - ∑ i, A' i p (fderiv ℝ (w ∘ S) p (0,b i))‖ ≤ L*‖(w ∘ S) p‖ := by
    have chain (v : ST) : fderiv ℝ (w ∘ S) p v = fderiv ℝ w (S p) (S v) := by
      rw [((sw.differentiable one_ne_zero (S p)).hasFDerivAt.comp p S.hasFDerivAt).fderiv]; rfl
    have time : S (1,0) = -(1,(0:X)) := by simp [S,reflectT_pair]
    have space (i : Fin 3) : S (0,b i) = (0,b i) := by simp [S,reflectT_pair]
    simp only [chain,time,map_neg,space,A',neg_apply,sum_neg_distrib,neg_sub_neg,norm_sub_rev,Function.comp_apply]
    exact rate _ hp
  have bw := compact_forward_germ μ b A' (w ∘ S) x₀ (sw.comp S.contDiff) cw
    (fun i => ((sa i).comp S.contDiff).neg) (fun i p x y => by
      change ⟪-(A i (S p) x),y⟫_ℝ = ⟪x,-(A i (S p) y)⟫_ℝ
      rw [inner_neg_left,inner_neg_right,(sym i (S p)).apply_clm])
    (S ⁻¹' U) (trans0 nb) L newR
    (fun x hx => by simpa [S,reflectT_pair] using data x (by simpa [S,reflectT_pair] using hx))
  filter_upwards [fw,trans0.eventually bw] with p plus minus
  by_cases h : 0 ≤ p.1
  · exact plus h
  · have e := minus (show 0 ≤ (S p).1 from neg_nonneg.mpr (le_of_not_ge h))
    simpa only [Function.comp_apply,S,reflectT_twice,Pi.zero_apply] using e

end TrueFlux

section LocalEquation
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem compact_extension {U : Set ST} (ou : IsOpen U) {p : ST} (hp : p ∈ U)
    {f : ST → V} (sf : ContDiffOn ℝ ∞ f U) :
    ∃ h : ST → V, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ h =ᶠ[𝓝 p] f := by
  obtain ⟨O,K,h,oO,ho,_,ck,_,sh,agree,off,_,_⟩ :=
    localize_constrained_coefficient ou hp sf (⊤ : Submodule ℝ V) 0 (by simp) (by simp)
  refine ⟨h,sh,HasCompactSupport.intro ck off,?_⟩
  filter_upwards [oO.mem_nhds ho] with x hx
  exact agree hx

private def spaceRate (b : Fin 3 → X) (A : Fin 3 → (ST × V) → V →L[ℝ] V) (g : ST × V → V)
    (u : ST → V) (p : ST) : V :=
  (∑ i, A i (p,u p) (fderiv ℝ u p (0,b i)))+g (p,u p)

private theorem transport_germ_kernel (μ : Measure X) [μ.IsAddHaarMeasure]
    (b : Fin 3 → X) (A : Fin 3 → (ST × V) → V →L[ℝ] V) (g : ST × V → V)
    (sa : ∀ i, ContDiff ℝ 1 (A i)) (sg : ContDiff ℝ 1 g) (sym : ∀ i q,(A i q).toLinearMap.IsSymmetric)
    (x₀ : X) (U : Set ST) (ou : IsOpen U) (hx : ((0:ℝ),x₀) ∈ U)
    (u v : ST → V) (su : ContDiffOn ℝ ∞ u U) (sv : ContDiffOn ℝ ∞ v U)
    (eu : ∀ᶠ p in 𝓝 ((0:ℝ),x₀), fderiv ℝ u p (1,0) = spaceRate b A g u p)
    (ev : ∀ᶠ p in 𝓝 ((0:ℝ),x₀), fderiv ℝ v p (1,0) = spaceRate b A g v p)
    (data : ∀ᶠ x in 𝓝 x₀, u (0,x) = v (0,x)) :
    u =ᶠ[𝓝 ((0:ℝ),x₀)] v := by
  classical
  let o : ST := (0,x₀)
  obtain ⟨f,sf,cf,fu⟩ := compact_extension ou hx su
  obtain ⟨h,sh,ch,hv⟩ := compact_extension ou hx sv
  have s1f : ContDiff ℝ 1 f := sf.of_le (by simp)
  have s1h : ContDiff ℝ 1 h := sh.of_le (by simp)
  have eq0 : f o = h o := fu.self_of_nhds.trans (data.self_of_nhds.trans hv.self_of_nhds.symm)
  let w := f-h
  let principal := fun (i:Fin 3) (p:ST) => A i (p,f p)
  let fixed := fun (q : ST × V) => (∑ i, A i q (fderiv ℝ h q.1 (0,b i)))+g q
  have sFixed : ContDiff ℝ 1 fixed := by
    refine (ContDiff.sum fun i _ => (sa i).clm_apply ?_).add sg
    exact (((sh.fderiv_right (m:=1) (by simp)).comp contDiff_fst).clm_apply contDiff_const)
  obtain ⟨L,O,fit,lip⟩ := (sFixed.contDiffAt (x:=(o,f o))).exists_lipschitzOnWith
  have fitF : ∀ᶠ p in 𝓝 o,(p,f p) ∈ O := (continuous_id.prodMk sf.continuous).continuousAt.tendsto fit
  have fitH : ∀ᶠ p in 𝓝 o,(p,h p) ∈ O := (continuous_id.prodMk sh.continuous).continuousAt.tendsto (eq0 ▸ fit)
  have branch (F u : ST → V) (agr : F =ᶠ[𝓝 o] u) (sol : ∀ᶠ p in 𝓝 o,fderiv ℝ u p (1,0)=spaceRate b A g u p) :
      ∀ᶠ p in 𝓝 o,fderiv ℝ F p (1,0)=spaceRate b A g F p := by
    filter_upwards [agr,agr.eventuallyEq_nhds,sol] with p v0 dj e
    simpa only [spaceRate,v0,dj.fderiv_eq (𝕜:=ℝ)] using e
  have residual : ∀ᶠ p in 𝓝 o,
      ‖fderiv ℝ w p (1,0) - ∑ i, principal i p (fderiv ℝ w p (0,b i))‖ ≤ (L:ℝ)*‖w p‖ := by
    filter_upwards [fitF,fitH,branch f u fu eu,branch h v hv ev] with p ip jp ef eh
    have id : fderiv ℝ w p (1,0) - ∑ i, principal i p (fderiv ℝ w p (0,b i)) =
        fixed (p,f p)-fixed (p,h p) := by
      have dw := fderiv_sub (s1f.differentiable one_ne_zero p) (s1h.differentiable one_ne_zero p)
      simp only [w,dw,sub_apply,ef,eh,spaceRate,principal,fixed,map_sub,sum_sub_distrib]
      abel
    rw [id]
    have e := lip.dist_le_mul (p,f p) ip (p,h p) jp
    simpa [w,Prod.dist_eq,dist_eq_norm] using e
  have xi : ∀ᶠ p in 𝓝 o, p.1=0 → w p=0 := by
    have tr : Tendsto Prod.snd (𝓝 o) (𝓝 x₀) := continuous_snd.continuousAt.tendsto
    filter_upwards [fu,hv,tr.eventually data] with p uf vh ef
    intro z
    have e : (0,p.2)=p := Prod.ext z.symm rfl
    rw [e] at ef
    change f p-h p=0
    rw [uf,vh,ef,sub_self]
  let D := {p : ST | (‖fderiv ℝ w p (1,0) - ∑ i, principal i p (fderiv ℝ w p (0,b i))‖ ≤ (L:ℝ)*‖w p‖) ∧ (p.1=0 → w p=0)}
  have nd : D ∈ 𝓝 o := residual.and xi
  have z := compact_symmetric_germ μ b principal w x₀ (s1f.sub s1h) (cf.sub ch)
    (fun i=>(sa i).comp (contDiff_id.prodMk s1f)) (fun i p=>sym i _) D nd L
    (fun _ hp=>hp.1) (fun _ hp=>hp.2 rfl)
  filter_upwards [z,fu,hv] with p pz a c
  change f p-h p=0 at pz
  exact a.symm.trans ((sub_eq_zero.mp pz).trans c)

end LocalEquation

section PhysicalGerm
local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "TimeSpace" => ℝ × Space
variable {ι : Type*} [Fintype ι]
local notation "Value" => EuclideanSpace ℝ ι
local notation "Phase" => TimeSpace × Value

private theorem differential_of_slice_solution (b : Fin 3 → Space)
    (A : Fin 3 → Phase → Value →L[ℝ] Value) (g : Phase → Value) (u : TimeSpace → Value)
    {N : Set TimeSpace} (onN : IsOpen N) (su : ContDiffOn ℝ ∞ u N) {p : TimeSpace} (hp : p ∈ N)
    (eqn : HasDerivAt (fun t => u (t,p.2)) (physicalTransport b A g p.1 (fun y=>u (p.1,y)) p.2) p.1) :
    fderiv ℝ u p (1,0) = spaceRate b A g u p := by
  have du : DifferentiableAt ℝ u p := (su.contDiffAt (onN.mem_nhds hp)).differentiableAt (by simp)
  have tline : HasDerivAt (fun t : ℝ => (t,p.2)) ((1:ℝ),(0:Space)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have d := (du.hasFDerivAt.comp_hasDerivAt p.1 tline).unique eqn
  have sline (i : Fin 3) : fderiv ℝ (fun y => u (p.1,y)) p.2 (b i)=fderiv ℝ u p (0,b i) := by
    have hu : HasFDerivAt u (fderiv ℝ u p) (p.1,p.2) := du.hasFDerivAt
    have h := (hu.comp p.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) p.1 p.2)).fderiv
    exact congrArg (fun F : Space →L[ℝ] Value => F (b i)) h
  simpa only [physicalTransport,coefficientPhase,sline,spaceRate] using d

/-- Genuine local uniqueness of two smooth solutions of a quasilinear symmetric
system on a spatial neighborhood of their common data. Neither solution has to
be bounded, compactly supported, or have finite global energy. The fields need
only be smooth on their own neighborhoods, and the equation is needed only
as a germ. The zeroth-order Lipschitz term and the speed are derived, not assumed. -/
theorem symmetric_transport_germ_unique (b : Fin 3 → Space)
    (A : Fin 3 → Phase → Value →L[ℝ] Value) (g : Phase → Value)
    (sa : ∀ i, ContDiff ℝ 1 (A i)) (sg : ContDiff ℝ 1 g) (sym : ∀ i q,(A i q).toLinearMap.IsSymmetric)
    (p₀ : Space) (N N' : Set TimeSpace) (oN : IsOpen N) (oN' : IsOpen N')
    (hN : ((0:ℝ),p₀) ∈ N) (hN' : ((0:ℝ),p₀) ∈ N')
    (u v : TimeSpace → Value) (su : ContDiffOn ℝ ∞ u N) (sv : ContDiffOn ℝ ∞ v N')
    (eu : ∀ᶠ p in 𝓝 ((0:ℝ),p₀), HasDerivAt (fun t=>u (t,p.2)) (physicalTransport b A g p.1 (fun y=>u (p.1,y)) p.2) p.1)
    (ev : ∀ᶠ p in 𝓝 ((0:ℝ),p₀), HasDerivAt (fun t=>v (t,p.2)) (physicalTransport b A g p.1 (fun y=>v (p.1,y)) p.2) p.1)
    (data : ∀ᶠ x in 𝓝 p₀,u (0,x)=v (0,x)) :
    u =ᶠ[𝓝 ((0:ℝ),p₀)] v := by
  apply transport_germ_kernel (volume : Measure Space) b A g sa sg sym p₀ (N∩N') (oN.inter oN') ⟨hN,hN'⟩
    u v (su.mono inter_subset_left) (sv.mono inter_subset_right) _ _ data
  · filter_upwards [oN.mem_nhds hN,eu] with p hp h
    exact differential_of_slice_solution b A g u oN su hp h
  · filter_upwards [oN'.mem_nhds hN',ev] with p hp h
    exact differential_of_slice_solution b A g v oN' sv hp h

/-- The smooth local Cauchy existence and germ-uniqueness theorem for the
quasilinear symmetric first-order system on three-dimensional Euclidean space.
Both the coefficients and the data are given only on arbitrary open sets.
The resulting neighborhood has the original coefficients, the true uncut PDE,
and the prescribed pointwise data. Every smooth competing solution agrees
on a spacetime neighborhood, without a global Sobolev or support hypothesis.
This statement is about the first-order system, not the second-order Einstein
reduction, continuous dependence in all jets, or maximal development. -/
theorem smooth_local_symmetric_cauchy (b : OrthonormalBasis (Fin 3) ℝ Space)
    (A : Fin 3 → Phase → Value →L[ℝ] Value) (g : Phase → Value)
    (W : Set Phase) (oW : IsOpen W)
    (sa : ∀ i, ContDiffOn ℝ ∞ (A i) W) (sg : ContDiffOn ℝ ∞ g W)
    (sym : ∀ q ∈ W,∀i,(A i q).toLinearMap.IsSymmetric)
    (p₀ : Space) (Ω : Set Space) (oΩ : IsOpen Ω) (hΩ : p₀ ∈ Ω)
    (u₀ : Space → Value) (s₀ : ContDiffOn ℝ ∞ u₀ Ω) (hg : (((0:ℝ),p₀),u₀ p₀) ∈ W) :
    ∃ (N : Set TimeSpace) (u : TimeSpace → Value), IsOpen N ∧ ((0:ℝ),p₀) ∈ N ∧
      ContDiffOn ℝ ∞ u N ∧
      (∀ p ∈ N,(p,u p) ∈ W ∧ HasDerivAt (fun t=>u (t,p.2)) (physicalTransport b A g p.1 (fun y=>u (p.1,y)) p.2) p.1) ∧
      (∀ x,((0:ℝ),x) ∈ N → x ∈ Ω ∧ u (0,x)=u₀ x) ∧
      ∀ (V : Set TimeSpace) (v : TimeSpace → Value),IsOpen V → ((0:ℝ),p₀) ∈ V →
        ContDiffOn ℝ ∞ v V → (∀ᶠ x in 𝓝 p₀,v (0,x)=u₀ x) →
        (∀ p ∈ V,HasDerivAt (fun t=>v (t,p.2)) (physicalTransport b A g p.1 (fun y=>v (p.1,y)) p.2) p.1) →
        u =ᶠ[𝓝 ((0:ℝ),p₀)] v := by
  classical
  let o : TimeSpace := (0,p₀)
  obtain ⟨O,K,B,G,oO,ho,OW,ck,_,sB,sG,same,off,sBsym,_⟩ :=
    localize_symmetric_transport oW hg A g sa sg sym
  obtain ⟨S,K₀,d,oS,hs,SΩ,c₀,_,sd,agree,out,_,_⟩ :=
    localize_constrained_coefficient oΩ hΩ s₀ (⊤ : Submodule ℝ Value) 0 (by simp) (by simp)
  let D := max 0 (frameEnergy b d 5)
  let datum : SmoothCauchyBall b D := ⟨d,sd,HasCompactSupport.intro c₀ out,le_max_right _ _⟩
  obtain ⟨δ,_,dp,_,_,_,f,sol,_⟩ := constructed_smooth_symmetric_system b (1:ℝ≥0) (by norm_num)
    D (le_max_left _ _) B G (fun i=>A i (o,u₀ p₀)) K ck off sB sG (fun i q=>sBsym q i)
  obtain ⟨initial,_,sfield,pde⟩ := sol datum
  let u : TimeSpace → Value := fun p => f datum p.1 p.2
  let I : Set TimeSpace := Ioo (-δ) δ ×ˢ (Set.univ : Set Space)
  have oI : IsOpen I := isOpen_Ioo.prod isOpen_univ
  have hi : o ∈ I := ⟨⟨neg_lt_zero.mpr dp,dp⟩,mem_univ _⟩
  have sU : ContDiffOn ℝ ∞ u I := sfield
  have raw (x : Space) (hx : x ∈ S) : u (0,x)=u₀ x := by
    change f datum 0 x = u₀ x
    rw [initial]
    exact agree hx
  have sameRate (F : TimeSpace → Value) (p : TimeSpace) (hp : (p,F p) ∈ O) :
      physicalTransport b B G p.1 (fun y=>F (p.1,y)) p.2 =
        physicalTransport b A g p.1 (fun y=>F (p.1,y)) p.2 := by
    obtain ⟨ab,gg⟩ := same _ hp
    simp only [physicalTransport,coefficientPhase,ab,gg]
  let graph := fun p : TimeSpace => (p,u p)
  have graphN : graph ⁻¹' O ∈ 𝓝 o := by
    have tr : ContinuousAt graph o := continuousAt_id.prodMk (sU.continuousOn.continuousAt (oI.mem_nhds hi))
    apply tr.tendsto
    exact oO.mem_nhds (by change (o,u (0,p₀)) ∈ O; rw [raw p₀ hs];exact ho)
  let N := (I ∩ interior (graph ⁻¹' O)) ∩ ((Set.univ : Set ℝ) ×ˢ S)
  have oN : IsOpen N := (oI.inter isOpen_interior).inter (isOpen_univ.prod oS)
  have hh : o ∈ N := ⟨⟨hi,mem_interior_iff_mem_nhds.2 graphN⟩,mem_univ _,hs⟩
  have actual (p : TimeSpace) (hp : p ∈ N) :
      (p,u p) ∈ W ∧ HasDerivAt (fun t=>u (t,p.2)) (physicalTransport b A g p.1 (fun y=>u (p.1,y)) p.2) p.1 := by
    have nearO : p ∈ graph ⁻¹' O := (interior_subset : interior (graph ⁻¹' O) ⊆ graph ⁻¹' O) hp.1.2
    exact ⟨OW nearO,(sameRate u p nearO) ▸ pde p.1 hp.1.1.1 p.2⟩
  refine ⟨N,u,oN,hh,sU.mono (fun _ hp=>hp.1.1),actual,(fun x hp=>⟨SΩ hp.2.2,raw x hp.2.2⟩),?_⟩
  intro V v oV hv sv ini eqn
  have vg : (fun p=> (p,v p)) ⁻¹' O ∈ 𝓝 o := by
    have tr := continuousAt_id (x:=o) |>.prodMk (sv.continuousOn.continuousAt (oV.mem_nhds hv))
    apply tr.tendsto
    exact oO.mem_nhds (by change (o,v (0,p₀)) ∈ O;rw [ini.self_of_nhds];exact ho)
  apply symmetric_transport_germ_unique b B G (fun i=>(sB i).of_le (by simp)) (sG.of_le (by simp))
    (fun i q=>sBsym q i) p₀ I V oI oV hi hv u v sU sv
  · filter_upwards [oI.mem_nhds hi] with p hp
    exact pde p.1 hp.1 p.2
  · filter_upwards [vg,oV.mem_nhds hv] with p po pv
    rw [sameRate v p po]
    exact eqn p pv
  · filter_upwards [oS.mem_nhds hs,ini] with x hx near
    exact (raw x hx).trans near.symm

end PhysicalGerm

end LocalCone
end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
