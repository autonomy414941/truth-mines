module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Osterwalder–Seiler link reflection positivity

The existing finite 4D Wilson positivity proof under its original support, coupling,
and gauge-invariance conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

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

end TruthMines.Core.MeasureTheory.GaugeTheory
