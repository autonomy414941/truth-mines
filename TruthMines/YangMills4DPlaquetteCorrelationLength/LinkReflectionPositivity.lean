module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
public import TruthMines.YangMills4DPlaquetteCorrelationLength.SliceCorrelatorHankel
import TruthMines.Core.LinearAlgebra.Unitary

/-!
# 4D `SU(N)` Link-Hyperplane (Mid-Plane) Osterwalder–Seiler Reflection Positivity, Shifted-Hankel Positivity, Unit-Step Log-Convexity, and Monotonicity

Complements site-hyperplane reflection (`siteReflectConfig` across `x_0 = 0` and `x_0 = M`) with
**link-hyperplane (mid-plane) reflection** `linkReflectConfig` across `x_0 = 1/2` and
`x_0 = M + 1/2` (`t ↦ 1 - t mod 2M`) on 4D periodic `SU(N)` tori `L 0 = 2 * M` (`2 ≤ M`), proving:

1. **Exact 4D `SU(N)` Link-Hyperplane Osterwalder–Seiler Reflection Positivity**
   (`wilsonExpectationC_linkReflect_pos`):
   Eliminating the two disjoint crossing temporal link slabs `x_0 = 0` and `x_0 = M` via
   conditional Haar gauge invariance and expanding the crossing temporal plaquette Boltzmann factor
   in real/imaginary `SU(N)` matrix-entry monomials yields
   `(⟨star (F ∘ linkReflectConfig) * F⟩_{N, L, β}).im = 0` and
   `0 ≤ (⟨star (F ∘ linkReflectConfig) * F⟩_{N, L, β}).re`
   for all `N : ℕ`, `β ≥ 0`, `L 0 = 2 * M` (`2 ≤ M`), and every gauge-invariant continuous
   observable `F : GaugeConfig N L → ℂ` supported on `IsLinkPosHalf M`.
2. **Shifted OS Hankel Positivity, All-Time Non-Negativity, Unit-Step Log-Convexity & Monotonicity**
   (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`,
   `sliceConnectedCorrelator_nonneg_all_times`,
   `sliceConnectedCorrelator_unit_logConvex`,
   `sliceConnectedCorrelator_unit_antitone`):
   For `β ≥ 0` on an even-time 4D torus `L 0 = 2 * M` (`2 ≤ M`), every gauge-invariant
   continuous zero-slice spatial observable `O` satisfies sampled all-order shifted
   (`C_O(τ_i + τ_j + 1)`) Hankel positivity under the half-torus sample bound `∀ j, τ_j + 1 ≤ M`,
   all-time non-negativity `0 ≤ C_O(τ)` (`τ : ℕ`), half-torus unit-step log-convexity
   `C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` (`1 ≤ τ ≤ M`), and half-torus unit-step monotonicity
   `C_O(τ₂) ≤ C_O(τ₁)` (`τ₁ ≤ τ₂ ≤ M`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-- Dihedral reflection identity for shifted zero-slice spatial observables under `linkReflectConfig`:
`O (timeShiftConfig k (linkReflectConfig U)) = O (timeShiftConfig (1 - k) U)`. -/
theorem IsZeroSliceSpatialObservable.timeShift_linkReflect_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (k : ZMod (L 0)) (U : GaugeConfig N L) :
    O (timeShiftConfig k (linkReflectConfig U)) =
      O (timeShiftConfig (1 - k) U) := by
  unfold linkReflectConfig
  have hcomm := siteReflectConfig_timeShiftConfig (-k) (timeShiftConfig 1 U)
  rw [neg_neg] at hcomm
  rw [← hcomm, hO.siteReflectConfig_eq heven, timeShiftConfig_add]
  ring_nf

/-- Shifting a zero-slice spatial observable forward by `j + 1` with `j + 1 ≤ M` (`L 0 = 2 * M`)
produces an observable supported strictly on `IsLinkPosHalf M`. -/
theorem IsZeroSliceSpatialObservable.shifted_succ_congr_linkPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {j : ℕ} (hj : j + 1 ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (h_eq : ∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) :
    O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₁) =
      O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₂) := by
  refine hO _ _ fun e hμ hx0 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine h_eq (timeShiftSite (((j + 1 : ℕ) : ZMod (L 0))) x, μ) ?_
  unfold IsLinkPosHalf
  simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
  have hlt : j + 1 < L 0 := by omega
  rw [ZMod.val_natCast_of_lt hlt]
  omega

theorem continuous_pairLinkCfg_one {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    Continuous (fun uP : LinkPosSub M L → SUN N =>
      pairLinkCfg heven hM2 uP (fun _ => 1)) := by
  refine continuous_pi fun e => ?_
  by_cases hC : IsCrossingLink M e
  · have hpt : (fun uP : LinkPosSub M L → SUN N =>
        pairLinkCfg heven hM2 uP (fun _ => 1) e) = fun _ => 1 := by
      funext uP; exact pairLinkCfg_crossing heven hM2 uP (fun _ => 1) hC
    rw [hpt]; exact continuous_const
  · by_cases hP : IsLinkPosHalf M e
    · have hpt : (fun uP : LinkPosSub M L → SUN N =>
          pairLinkCfg heven hM2 uP (fun _ => 1) e) =
          fun uP => uP ⟨⟨e, hC⟩, hP⟩ := by
        funext uP; exact pairLinkCfg_pos heven hM2 uP (fun _ => 1) hP
      rw [hpt]; exact continuous_apply _
    · have hpt : (fun uP : LinkPosSub M L → SUN N =>
          pairLinkCfg heven hM2 uP (fun _ => 1) e) = fun _ => 1 := by
        funext uP
        unfold pairLinkCfg
        rw [assembleLinkCfg_neg _ _ _ hC hP, posToNegLinkMeasurableEquiv_apply]
        split_ifs <;> simp
      rw [hpt]; exact continuous_const

private theorem continuous_linkBaseWt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F) :
    Continuous (linkBaseWt heven hM2 β F) := by
  unfold linkBaseWt
  refine Continuous.mul ?_ ?_
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_actionLinkPos (N := N) heven hM2 β).neg)
  · exact Continuous.comp (g := F) hF_cont (continuous_pairLinkCfg_one (N := N) heven hM2)

private theorem linkReflect_integral_eq_pairIntegral {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {G : GaugeConfig N L → ℂ} (hG_cont : Continuous G)
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), G (gaugeTransform g U) = G U) :
    (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        G (pairLinkCfg heven hM2 q.1 q.2)
        ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
          (Measure.pi fun _ : LinkPosSub M L => sunHaar N)) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μC : Measure (CrossingSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μNC : Measure (NonCrossingSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μN : Measure (LinkNegSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsCrossingLink M)
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NonCrossingSub M L => SUN N) (IsPosNonCrossing M)
  have hmp1 : MeasurePreserving e1 (configHaar N L) (μC.prod μNC) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N) (IsCrossingLink M)
  have hmp2 : MeasurePreserving e2 μNC (μP.prod μN) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : NonCrossingSub M L => sunHaar N) (IsPosNonCrossing M)
  have he1_cont : Continuous (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
      e1.symm q) := by
    refine continuous_pi fun e => ?_
    by_cases hC : IsCrossingLink M e
    · have hfn : (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
          e1.symm q e) = fun q => q.1 ⟨e, hC⟩ :=
        funext fun q => MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos (fun _ : Link4D L => SUN N) (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_fst
    · have hfn : (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
          e1.symm q e) = fun q => q.2 ⟨e, hC⟩ :=
        funext fun q => MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg (fun _ : Link4D L => SUN N) (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_snd
  have hG1_int : Integrable (fun p => G (e1.symm p)) (μC.prod μNC) :=
    (hG_cont.comp he1_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hmp1.symm.integral_comp' G, integral_prod _ hG1_int]
  have hfiber_const : ∀ uC : CrossingSub M L → SUN N,
      (∫ uNC : NonCrossingSub M L → SUN N, G (e1.symm (uC, uNC)) ∂μNC) =
        ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
          G (pairLinkCfg heven hM2 q.1 q.2) ∂(μP.prod μP) := by
    intro uC
    rw [← hmp2.symm.integral_comp' (fun uNC => G (e1.symm (uC, uNC)))]
    change (∫ r : (LinkPosSub M L → SUN N) × (LinkNegSub M L → SUN N),
      G (assembleLinkCfg uC r.1 r.2) ∂(μP.prod μN)) = _
    let gC := crossingGauge heven hM2 uC
    let eqP := leftRightMulPiEquiv
      (fun ep : LinkPosSub M L => gC ep.1.1.1)
      (fun ep : LinkPosSub M L => (gC (shiftSite ep.1.1.1 ep.1.1.2))⁻¹)
    let eqN := leftRightMulPiEquiv
      (fun en : LinkNegSub M L => gC en.1.1.1)
      (fun en : LinkNegSub M L => (gC (shiftSite en.1.1.1 en.1.1.2))⁻¹)
    have hpt_gauge : ∀ r : (LinkPosSub M L → SUN N) × (LinkNegSub M L → SUN N),
        G (assembleLinkCfg uC r.1 r.2) =
          G (assembleLinkCfg (fun _ => 1) (eqP r.1) (eqN r.2)) := by
      intro r
      rw [← hG_gauge gC (assembleLinkCfg uC r.1 r.2), gaugeTransform_crossingGauge_eq]
      rfl
    simp_rw [hpt_gauge]
    let eqProd1 := MeasurableEquiv.prodCongr eqP eqN
    have hmp_prod1 : MeasurePreserving eqProd1 (μP.prod μN) (μP.prod μN) :=
      (measurePreserving_leftRightMulPiEquiv _ _).prod
        (measurePreserving_leftRightMulPiEquiv _ _)
    change (∫ r, G (assembleLinkCfg (fun _ => 1) (eqProd1 r).1 (eqProd1 r).2) ∂(μP.prod μN)) = _
    rw [hmp_prod1.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    let eqProd2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (LinkPosSub M L → SUN N))
      (posToNegLinkMeasurableEquiv N heven hM2)
    have hmp_prod2 : MeasurePreserving eqProd2 (μP.prod μP) (μP.prod μN) :=
      (MeasurePreserving.id μP).prod (measurePreserving_posToNegLink N heven hM2)
    rw [← hmp_prod2.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    rfl
  simp_rw [hfiber_const, integral_const]
  have hμC1 : μC.real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [hμC1, one_smul]

private theorem linkReflect_partial_integral_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F) (K : ℕ) :
    (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
        (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
      ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
        (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) =
      ∑ n ∈ Finset.range K,
        ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ∑ f : (Fin n → CrossEntryIdx N M L),
            ((‖linkModeInt heven hM2 β F f‖ ^ 2 : ℝ) : ℂ) := by
  have hX_cont := continuous_linkCrossSum (N := N) heven hM2 β
  have hbaseWt_cont := continuous_linkBaseWt heven hM2 β hF_cont
  have hFpos_cont : Continuous (fun uP : LinkPosSub M L → SUN N =>
      F (pairLinkCfg heven hM2 uP (fun _ => 1))) :=
    Continuous.comp (g := F) hF_cont (continuous_pairLinkCfg_one (N := N) heven hM2)
  let term : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun n q =>
    ((((linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
      (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
  have hSK_sum :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)) =
      fun q => ∑ n ∈ Finset.range K, term n q := by
    funext q; dsimp only [term]; push_cast; rw [Finset.sum_mul]
  rw [hSK_sum, integral_finsetSum _ (fun n _ => by
    have hc : Continuous (term n) :=
      Continuous.mul
        (Complex.continuous_ofReal.comp ((hX_cont.pow n).div_const _))
        (Continuous.mul (continuous_star.comp (hbaseWt_cont.comp continuous_snd))
          (hbaseWt_cont.comp continuous_fst))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun n _ => ?_
  let ψ : (Fin n → CrossEntryIdx N M L) → (LinkPosSub M L → SUN N) → ℂ := fun f uP =>
    ((Real.exp (-actionLinkPos heven hM2 β uP) *
      ∏ m : Fin n, crossEntryFn heven hM2 (f m) uP : ℝ) : ℂ) *
      F (pairLinkCfg heven hM2 uP (fun _ => 1))
  let modeTerm : (Fin n → CrossEntryIdx N M L) →
      (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun f q =>
    ψ f q.1 * star (ψ f q.2)
  have hterm_eq : ∀ q, term n q =
      ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
        ∑ f : (Fin n → CrossEntryIdx N M L), modeTerm f q := by
    intro ⟨uP, vP⟩
    dsimp only [term, linkCrossSum, modeTerm, ψ, linkBaseWt]
    have hreal :
        (((β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
            crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) ^ n /
          (n.factorial : ℝ)) =
        ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
          ∑ f : (Fin n → CrossEntryIdx N M L),
            (∏ m : Fin n, crossEntryFn heven hM2 (f m) uP) *
              (∏ m : Fin n, crossEntryFn heven hM2 (f m) vP) := by
      rw [mul_pow, Fintype.sum_pow, mul_div_right_comm]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib)
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
    refine congrArg ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ·)
      (Finset.sum_congr rfl fun f _ => ?_)
    simp only [Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hterm_eq, integral_const_mul]
  refine congrArg (_ * ·) ?_
  rw [integral_finsetSum _ (fun f _ => by
    have hψ_cont : Continuous (ψ f) := by
      dsimp only [ψ]
      refine Continuous.mul ?_ hFpos_cont
      refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
      · exact Real.continuous_exp.comp (continuous_actionLinkPos (N := N) heven hM2 β).neg
      · exact continuous_finsetProd _ fun m _ =>
          continuous_crossEntryFn (N := N) heven hM2 (f m)
    have hc : Continuous (modeTerm f) :=
      (hψ_cont.comp continuous_fst).mul (continuous_star.comp (hψ_cont.comp continuous_snd))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [modeTerm]
  rw [integral_prod_mul
    (μ := Measure.pi fun _ : LinkPosSub M L => sunHaar N)
    (ν := Measure.pi fun _ : LinkPosSub M L => sunHaar N)
    (ψ f) (fun vP => star (ψ f vP))]
  have hstar_int :
      (∫ vP, star (ψ f vP) ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) =
        star (∫ uP, ψ f uP ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) :=
    integral_conj
  rw [hstar_int, mul_comm]
  exact TruthMines.Core.complex_star_mul_eq_norm_sq (linkModeInt heven hM2 β F f)

/-- Master series representation of the 4D `SU(N)` link-reflection inner product. -/
private theorem linkReflect_series_tendsto {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂) :
    Tendsto (fun K : ℕ => (linkSeriesPartial heven hM2 β F K : ℂ))
      atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L))) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let G : GaugeConfig N L → ℂ := fun U =>
    (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U)
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
      ((continuous_star.comp (hF_cont.comp continuous_linkReflectConfig)).mul hF_cont)
  have hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      G (gaugeTransform g U) = G U := by
    intro g U
    dsimp only [G]
    unfold boltzmannWeight
    rw [wilsonAction_gaugeTransform, hF_gauge, linkReflectConfig_gaugeTransform, hF_gauge]
  rw [linkReflect_integral_eq_pairIntegral heven hM2 hG_cont hG_gauge]
  have hF_pos : ∀ uP vP : LinkPosSub M L → SUN N,
      F (pairLinkCfg heven hM2 uP vP) = F (pairLinkCfg heven hM2 uP (fun _ => 1)) := by
    intro uP vP
    refine hF_supp _ _ fun e he => ?_
    rw [pairLinkCfg_pos heven hM2 uP vP he, pairLinkCfg_pos heven hM2 uP (fun _ => 1) he]
  have hX_cont := continuous_linkCrossSum (N := N) heven hM2 β
  have hbaseWt_cont := continuous_linkBaseWt heven hM2 β hF_cont
  let c0 : ℝ := Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ)))
  have hG_pair : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      G (pairLinkCfg heven hM2 q.1 q.2) =
        (c0 : ℂ) * ((Real.exp (linkCrossSum heven hM2 β q.1 q.2) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)) := by
    intro ⟨uP, vP⟩
    dsimp only [G, c0, linkBaseWt, linkCrossSum]
    rw [linkReflectConfig_pairLinkCfg, hF_pos uP vP, hF_pos vP uP]
    unfold boltzmannWeight
    rw [wilsonAction_pairLinkCfg_split]
    have hexp :
        Real.exp (-(actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
            β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
            (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
              crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP)) =
          Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
            Real.exp ((β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
              crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) *
            Real.exp (-actionLinkPos heven hM2 β vP) *
            Real.exp (-actionLinkPos heven hM2 β uP) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    change (Real.exp (-(actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
        β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
        (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
          crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP)) : ℂ) *
      (star (F (pairLinkCfg heven hM2 vP (fun _ => 1))) *
        F (pairLinkCfg heven hM2 uP (fun _ => 1))) = _
    rw [hexp]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hcast_partial : (fun K : ℕ => (linkSeriesPartial heven hM2 β F K : ℂ)) =
      fun K : ℕ => (c0 : ℂ) *
        ∑ n ∈ Finset.range K,
          ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
            ∑ f : (Fin n → CrossEntryIdx N M L),
              ((‖linkModeInt heven hM2 β F f‖ ^ 2 : ℝ) : ℂ) := by
    funext K; unfold linkSeriesPartial; dsimp only [c0]; push_cast; rfl
  rw [hcast_partial]
  simp_rw [hG_pair, integral_const_mul]
  refine Tendsto.const_mul (c0 : ℂ) ?_
  let S : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun K q =>
    ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
      (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
  have hS_cont : ∀ K : ℕ, Continuous (S K) := by
    intro K
    refine (Complex.continuous_ofReal.comp ?_).mul
      ((continuous_star.comp (hbaseWt_cont.comp continuous_snd)).mul
        (hbaseWt_cont.comp continuous_fst))
    refine continuous_finsetSum _ fun n _ => ?_
    exact (hX_cont.pow n).div_const _
  obtain ⟨M_F, hMF⟩ : ∃ M_F : ℝ, ∀ uP, ‖linkBaseWt heven hM2 β F uP‖ ≤ M_F :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hbaseWt_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun uP => le_trans (hC uP (Set.mem_univ _)) (le_max_left _ _)⟩
  have hMF_nn : 0 ≤ M_F := le_trans (norm_nonneg (linkBaseWt heven hM2 β F (fun _ => 1))) (hMF _)
  let M_X : ℝ := (|β| / (N : ℝ)) * (Fintype.card (CrossEntryIdx N M L) : ℝ)
  have hX_le : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      |linkCrossSum heven hM2 β q.1 q.2| ≤ M_X := by
    intro ⟨uP, vP⟩
    dsimp only [linkCrossSum, M_X]
    have habsN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_mul, abs_div, habsN]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ α : CrossEntryIdx N M L, crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP|
          ≤ ∑ α : CrossEntryIdx N M L,
              |crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : CrossEntryIdx N M L, (1 : ℝ) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul]
            have h1 := abs_crossEntryFn_le_one heven hM2 α uP
            have h2 := abs_crossEntryFn_le_one heven hM2 α vP
            nlinarith [abs_nonneg (crossEntryFn heven hM2 α uP),
              abs_nonneg (crossEntryFn heven hM2 α vP)]
      _ = (Fintype.card (CrossEntryIdx N M L) : ℝ) := by simp
  let bound : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ :=
    fun _ => Real.exp M_X * (M_F * M_F)
  have hS_bound : ∀ K : ℕ, ∀ᵐ q ∂(μP.prod μP), ‖S K q‖ ≤ bound q := by
    intro K
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [S, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    have hsum_le :
        |∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)| ≤
          Real.exp M_X := by
      calc
        |∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)|
            ≤ ∑ n ∈ Finset.range K,
                |(linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range K, M_X ^ n / (n.factorial : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have habsF : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg n.factorial)
              rw [abs_div, abs_pow, habsF]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (hX_le q) n) (Nat.cast_nonneg _)
        _ ≤ ∑' n : ℕ, M_X ^ n / (n.factorial : ℝ) :=
              (NormedSpace.expSeries_div_summable M_X).sum_le_tsum (Finset.range K)
                (fun n _ => div_nonneg (pow_nonneg (le_trans (abs_nonneg _) (hX_le q)) n)
                  (Nat.cast_nonneg _))
        _ = Real.exp M_X := by
              rw [Real.exp_eq_exp_ℝ]
              exact (NormedSpace.expSeries_div_hasSum_exp M_X).tsum_eq
    have hb_le : ‖linkBaseWt heven hM2 β F q.2‖ * ‖linkBaseWt heven hM2 β F q.1‖ ≤ M_F * M_F :=
      mul_le_mul (hMF q.2) (hMF q.1) (norm_nonneg _) hMF_nn
    exact mul_le_mul hsum_le hb_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_of_lt (Real.exp_pos M_X))
  have hS_lim : ∀ᵐ q ∂(μP.prod μP),
      Tendsto (fun K => S K q) atTop
        (nhds ((Real.exp (linkCrossSum heven hM2 β q.1 q.2) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1))) := by
    refine Filter.Eventually.of_forall fun q => ?_
    have hexp_hasSum :
        HasSum (fun n : ℕ => (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ))
          (Real.exp (linkCrossSum heven hM2 β q.1 q.2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (linkCrossSum heven hM2 β q.1 q.2)
    exact (Complex.continuous_ofReal.tendsto _).comp hexp_hasSum.tendsto_sum_nat |>.mul_const _
  have hdom := tendsto_integral_of_dominated_convergence bound
    (fun K => (hS_cont K).aestronglyMeasurable)
    (integrable_const _) hS_bound hS_lim
  simpa only [S, μP, linkReflect_partial_integral_eq heven hM2 β hF_cont] using hdom

/-- **Exact 4D Non-Abelian `SU(N)` Osterwalder–Seiler Link-Hyperplane (Mid-Plane) Reflection Positivity**:
On any 4D periodic torus `L` with even temporal extent `L 0 = 2 * M` (`2 ≤ M`) and ferromagnetic
inverse coupling `0 ≤ β`, every gauge-invariant continuous observable `F : GaugeConfig N L → ℂ`
supported on `IsLinkPosHalf M` satisfies
`(wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).im = 0` and
`0 ≤ (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).re`. -/
theorem wilsonExpectationC_linkReflect_pos {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂) :
    (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).re := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hlim := linkReflect_series_tendsto heven hM2 β hF_cont hF_gauge hF_supp
  have him_lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).im) := by
    have h := (Complex.continuous_im.tendsto _).comp hlim
    simpa only [Function.comp_def, Complex.ofReal_im] using h
  have hre_lim : Tendsto (linkSeriesPartial heven hM2 β F) atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).re) := by
    have h := (Complex.continuous_re.tendsto _).comp hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  have him_zero : (∫ U : GaugeConfig N L,
      (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).im = 0 :=
    (tendsto_nhds_unique him_lim tendsto_const_nhds)
  have hre_nn : 0 ≤ (∫ U : GaugeConfig N L,
      (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).re := by
    refine ge_of_tendsto' hre_lim fun K => ?_
    unfold linkSeriesPartial
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg fun n _ => ?_)
    refine mul_nonneg ?_ (Finset.sum_nonneg fun f _ => sq_nonneg _)
    exact div_nonneg (pow_nonneg (div_nonneg hβ (Nat.cast_nonneg N)) n) (Nat.cast_nonneg _)
  unfold wilsonExpectationC
  dsimp only
  set I := ∫ U : GaugeConfig N L,
    (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)
  have hI_eq : I = (I.re : ℂ) := Complex.ext rfl (by simp [him_zero])
  rw [hI_eq, ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg hre_nn (le_of_lt hZ_pos)⟩

/-! ## Section 3: Shifted OS Hankel Positivity, All-Time Non-Negativity, Unit-Step Log-Convexity & Monotonicity -/

private theorem wilsonExpectationC_linkReflect_shifted_eq_correlator {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (i j : ℕ) :
    wilsonExpectationC N L β (fun U =>
      (((O (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) -
          wilsonExpectation N L β O : ℝ) : ℂ)) *
      (((O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) -
          wilsonExpectation N L β O : ℝ) : ℂ))) =
    (sliceConnectedCorrelator N L β O (i + j + 1) : ℂ) := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hrefl : ∀ U : GaugeConfig N L,
      Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) =
        Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) := by
    intro U
    rw [hOtilde.timeShift_linkReflect_eq heven]
    congr 2
    push_cast
    abel_nf
  have hpt : (fun U : GaugeConfig N L =>
      ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
        ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) =
      fun U => (((Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) *
        Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ)) : ℂ) := by
    funext U; rw [hrefl U]; push_cast; rfl
  change wilsonExpectationC N L β (fun U =>
    ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
      ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) = _
  rw [hpt, wilsonExpectationC_ofReal]
  apply congrArg Complex.ofReal
  rw [← wilsonExpectation_timeShiftConfig β (i : ZMod (L 0))]
  unfold sliceConnectedCorrelator
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(i : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  have h2 : timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) =
      timeShiftConfig (((i + j + 1 : ℕ) : ZMod (L 0))) U := by
    rw [timeShiftConfig_add]
    congr 2
    push_cast
    ring
  rw [h1, h2]

/-- **All-Order Sampled Shifted OS Hankel Matrix Positivity (`C_O(τ_i + τ_j + 1)`)**:
For every gauge-invariant continuous zero-slice spatial observable `O` on an even-time 4D torus
`L 0 = 2 * M` (`2 ≤ M`), ferromagnetic coupling `0 ≤ β`, order `K : ℕ`, time samples
`τ : Fin (K + 1) → ℕ` with `∀ j, τ j + 1 ≤ M`, and weights `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re`
and the imaginary part vanishes. -/
theorem sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτM : ∀ j, τ j + 1 ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j *
      ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _)))
  have hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      F (gaugeTransform g U) = F U := by
    intro g U
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Otilde]
    rw [timeShiftConfig_gaugeTransform, hO_gauge]
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOtilde.shifted_succ_congr_linkPosHalf heven (hτM j) heq]
  have hRP := wilsonExpectationC_linkReflect_pos heven hM2 hβ hF_cont hF_gauge hF_supp
  have hexpand :
      wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ) := by
    have hpt : (fun U : GaugeConfig N L => star (F (linkReflectConfig U)) * F U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((Otilde (timeShiftConfig (((τ i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
              ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) := by
      funext U
      dsimp only [F]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [wilsonExpectationC_const_mul,
          wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          ((Complex.continuous_ofReal.comp
              (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
            (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        ((Complex.continuous_ofReal.comp
            (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
          (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
  rwa [hexpand] at hRP

/-- Periodic wrap-around invariance `C_O(τ + L 0) = C_O(τ)` of connected slice correlators. -/
theorem sliceConnectedCorrelator_add_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) :
    sliceConnectedCorrelator N L β O (τ + L 0) = sliceConnectedCorrelator N L β O τ := by
  unfold sliceConnectedCorrelator
  have hcast : (((τ + L 0 : ℕ) : ZMod (L 0))) = (τ : ZMod (L 0)) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hcast]

/-- Time-reversal symmetry `C_O(2 * M - τ) = C_O(τ)` (`τ ≤ 2 * M`) on `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_reflect_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {τ : ℕ} (hτ : τ ≤ 2 * M) :
    sliceConnectedCorrelator N L β O (2 * M - τ) = sliceConnectedCorrelator N L β O τ := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hcast : (((2 * M - τ : ℕ) : ZMod (L 0))) = -(τ : ZMod (L 0)) := by
    have hsum : (((2 * M - τ : ℕ) : ZMod (L 0))) + (τ : ZMod (L 0)) = 0 := by
      have hnat : (((2 * M - τ + τ : ℕ) : ZMod (L 0))) = ((L 0 : ℕ) : ZMod (L 0)) :=
        congrArg Nat.cast (by omega)
      simpa [Nat.cast_add, ZMod.natCast_self] using hnat
    exact eq_neg_of_add_eq_zero_left hsum
  unfold sliceConnectedCorrelator
  change wilsonExpectation N L β
    (fun U => Otilde U * Otilde (timeShiftConfig (((2 * M - τ : ℕ) : ZMod (L 0))) U)) =
    wilsonExpectation N L β
      (fun U => Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
  rw [hcast, ← wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0))]
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(τ : ZMod (L 0))) (timeShiftConfig (τ : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  rw [h1, mul_comm]

/-- **All-Time Non-Negativity of 4D `SU(N)` Gauge-Invariant Connected Slice Correlators**:
`0 ≤ C_O(τ)` for **every** Euclidean time `τ : ℕ` (both odd and even!) whenever `0 ≤ β`,
`L 0 = 2 * M` (`2 ≤ M`), and `O` is a gauge-invariant continuous zero-slice spatial observable. -/
theorem sliceConnectedCorrelator_nonneg_all_times {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) (τ : ℕ) :
    0 ≤ sliceConnectedCorrelator N L β O τ := by
  have hhalf : ∀ r : ℕ, r ≤ M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · exact (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont (t := k) (by omega)).1
    · have hkM : k + 1 ≤ M := by omega
      have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
        heven hM2 hβ hO hO_gauge hO_cont (K := 0) (fun _ => k) (fun _ => hkM) (fun _ => 1)).2
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hsh
      simp only [star_one, one_mul, Complex.ofReal_re] at hsh
      rwa [show k + k + 1 = 2 * k + 1 by omega] at hsh
  have hfull : ∀ r : ℕ, r < 2 * M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    by_cases hrM : r ≤ M
    · exact hhalf r hrM
    · rw [← sliceConnectedCorrelator_reflect_period heven β hO (τ := r) (by omega)]
      exact hhalf (2 * M - r) (by omega)
  have hmod_eq : ∀ q : ℕ,
      sliceConnectedCorrelator N L β O (τ % (2 * M) + (2 * M) * q) =
        sliceConnectedCorrelator N L β O (τ % (2 * M)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : τ % (2 * M) + (2 * M) * (q + 1) =
          (τ % (2 * M) + (2 * M) * q) + L 0 := by
        rw [heven]; ring
      rw [hstep, sliceConnectedCorrelator_add_period, ih]
  have hdiv : τ = τ % (2 * M) + (2 * M) * (τ / (2 * M)) :=
    (Nat.mod_add_div τ (2 * M)).symm
  rw [hdiv, hmod_eq]
  exact hfull (τ % (2 * M)) (Nat.mod_lt τ (by omega))

/-- Real `2 × 2` Cauchy–Schwarz determinant inequality from a positive-semidefinite real symmetric
`2 × 2` quadratic form `∀ w₀ w₁ : ℝ, 0 ≤ w₀² a + 2 w₀ w₁ b + w₁² c` with `0 ≤ a, 0 ≤ c`. -/
private theorem real_quad2_cauchy_schwarz {a b c : ℝ}
    (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hquad : ∀ w₀ w₁ : ℝ, 0 ≤ w₀ ^ 2 * a + 2 * w₀ * w₁ * b + w₁ ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 := hquad (-b) 1
    by_cases hb0 : b = 0
    · simp [hb0]
    · have h3 := hquad (-(c + 1)) (2 * b)
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b) a
    have hrew : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hrew] at h
    nlinarith

/-- **Shifted Two-Point OS Hankel Cauchy–Schwarz Inequality**:
`C_O(a + b + 1)² ≤ C_O(2a + 1) * C_O(2b + 1)` for all `a + 1 ≤ M, b + 1 ≤ M` (`0 ≤ β`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {a b : ℕ} (ha : a + 1 ≤ M) (hb : b + 1 ≤ M) :
    (sliceConnectedCorrelator N L β O (a + b + 1)) ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * a + 1) *
        sliceConnectedCorrelator N L β O (2 * b + 1) := by
  refine real_quad2_cauchy_schwarz
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * a + 1))
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * b + 1))
    fun w₀ w₁ => ?_
  let τ : Fin 2 → ℕ := ![a, b]
  let c : Fin 2 → ℂ := ![(w₀ : ℂ), (w₁ : ℂ)]
  have hτM : ∀ j : Fin 2, τ j + 1 ≤ M := by
    intro j; fin_cases j <;> simpa [τ]
  have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
    heven hM2 hβ hO hO_gauge hO_cont τ hτM c).2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsh
  simp only [τ, c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal] at hsh
  have hrew :
      (((w₀ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (a + a + 1) : ℂ) +
        (w₀ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (a + b + 1) : ℂ)) +
       ((w₁ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (b + a + 1) : ℂ) +
        (w₁ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (b + b + 1) : ℂ))).re =
      w₀ ^ 2 * sliceConnectedCorrelator N L β O (2 * a + 1) +
        2 * w₀ * w₁ * sliceConnectedCorrelator N L β O (a + b + 1) +
        w₁ ^ 2 * sliceConnectedCorrelator N L β O (2 * b + 1) := by
    rw [show a + a + 1 = 2 * a + 1 by omega,
      show b + a + 1 = a + b + 1 by omega,
      show b + b + 1 = 2 * b + 1 by omega]
    norm_cast
    ring
  linarith

/-- **Full Unit-Step Three-Point OS Log-Convexity of 4D `SU(N)` Connected Slice Correlators**:
`C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` across **every** integer time `1 ≤ τ` with `τ ≤ M`
(`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ ≤ M) :
    (sliceConnectedCorrelator N L β O τ) ^ 2 ≤
      sliceConnectedCorrelator N L β O (τ - 1) *
        sliceConnectedCorrelator N L β O (τ + 1) := by
  rcases Nat.even_or_odd' τ with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hcs := sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz
      heven hM2 hβ hO hO_gauge hO_cont (a := k - 1) (b := k) (by omega) (by omega)
    rwa [show (k - 1) + k + 1 = 2 * k by omega,
      show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hcs
  · have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz
      heven β hO hO_cont (a := k) (b := k + 1) (by omega) (by omega)
    rwa [show k + (k + 1) = 2 * k + 1 by omega,
      show 2 * k = (2 * k + 1) - 1 by omega,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at hcs

/-- **Full Unit-Step Monotonicity of 4D `SU(N)` Connected Slice Correlators Across the Half-Torus**:
`C_O(τ₂) ≤ C_O(τ₁)` for all `τ₁ ≤ τ₂ ≤ M` (`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_antitone {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    ∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M →
      sliceConnectedCorrelator N L β O τ₂ ≤ sliceConnectedCorrelator N L β O τ₁ := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hbase_M : C M ≤ C (M - 1) := by
    have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
      (τ := M) (by omega) le_rfl
    have hsym : C (M + 1) = C (M - 1) := by
      have hr := sliceConnectedCorrelator_reflect_period heven β hO (τ := M + 1) (by omega)
      rw [show 2 * M - (M + 1) = M - 1 by omega] at hr
      exact hr.symm
    change (C M) ^ 2 ≤ C (M - 1) * C (M + 1) at hlc
    rw [hsym, ← sq] at hlc
    nlinarith [hC_nn M, hC_nn (M - 1)]
  have hstep_down : ∀ d : ℕ, d < M → C (M - d) ≤ C (M - d - 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hbase_M
    | succ d ih =>
      intro hd
      have hprev : C (M - d) ≤ C (M - d - 1) := ih (by omega)
      have hidx : M - (d + 1) = M - d - 1 := by omega
      rw [hidx]
      have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
        (τ := M - d - 1) (by omega) (by omega)
      change (C (M - d - 1)) ^ 2 ≤ C (M - d - 1 - 1) * C (M - d - 1 + 1) at hlc
      rw [show M - d - 1 + 1 = M - d by omega] at hlc
      by_cases h0 : C (M - d - 1) = 0
      · rw [h0]; exact hC_nn _
      · have hpos : 0 < C (M - d - 1) := lt_of_le_of_ne (hC_nn _) (Ne.symm h0)
        have hmul : C (M - d - 1) * C (M - d - 1) ≤ C (M - d - 1 - 1) * C (M - d - 1) := by
          rw [← sq]
          exact le_trans hlc (mul_le_mul_of_nonneg_left hprev (hC_nn _))
        exact (mul_le_mul_iff_left₀ hpos).mp hmul
  have hunit : ∀ t : ℕ, t + 1 ≤ M → C (t + 1) ≤ C t := by
    intro t ht
    have h := hstep_down (M - (t + 1)) (by omega)
    rwa [show M - (M - (t + 1)) = t + 1 by omega,
      show t + 1 - 1 = t by omega] at h
  intro τ₁ τ₂ h12 h2M
  induction h12 with
  | refl => exact le_rfl
  | @step m h1m ih =>
    exact le_trans (hunit m h2M) (ih (by omega))


end TruthMines.YangMills4DPlaquetteCorrelationLength
