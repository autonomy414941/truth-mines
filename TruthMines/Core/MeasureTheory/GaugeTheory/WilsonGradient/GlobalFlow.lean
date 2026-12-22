module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.LocalFlow
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.Symmetry
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The complete gauge-covariant Wilson gradient flow

Uniqueness joins the compact time boxes into one genuine solution for each
initial field on the whole real flow-time axis. Autonomy gives the composition
law, and the ambient symmetries descend to the actual native configurations.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

open Matrix Set Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology NNReal

noncomputable section

/-- Complete special-unitary Wilson trajectories with the same initial value agree. -/
theorem fullWilsonFlow_eq_of_same_initial {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) {F G : ℝ → WilsonMatrixConfig N L}
    (hF : ∀ t, (∀ e, F t e ∈ SUN N) ∧ HasDerivAt F (wilsonFlowVectorField β (F t)) t)
    (hG : ∀ t, (∀ e, G t e ∈ SUN N) ∧ HasDerivAt G (wilsonFlowVectorField β (G t)) t)
    (h0 : F 0 = G 0) :
    F = G := by
  funext t
  let T : ℝ := |t| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have ht : t ∈ Icc (-T) T := abs_le.mp (le_add_of_nonneg_right zero_le_one)
  exact wilsonFlow_unique_on_timeBox β hT
    (fun q _ => ⟨(hF q).1, (hF q).2.hasDerivWithinAt⟩)
    (fun q _ => ⟨(hG q).1, (hG q).2.hasDerivWithinAt⟩) h0 ht

/-- The complete flow of the finite Euclidean Wilson gradient (the time here is gradient-flow time, not lattice or physical time).
It is a complete autonomous flow on the existing special-unitary link space. -/
theorem exists_globalWilsonGradientFlow {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (β : ℝ) :
    ∃ Φ : GaugeConfig N L → ℝ → GaugeConfig N L,
      (∀ U, Φ U 0 = U) ∧
      (∀ U t, HasDerivAt (fun q => rawGaugeConfig (Φ U q))
        (wilsonFlowVectorField β (rawGaugeConfig (Φ U t))) t) ∧
      (∀ t, Continuous (fun U => Φ U t)) ∧
      (∀ (U : GaugeConfig N L) s t, Φ (Φ U s) t = Φ U (t+s)) ∧
      (∀ (U : GaugeConfig N L) t, Φ (siteReflectConfig U) t = siteReflectConfig (Φ U t)) := by
  let R (k : ℕ) : ℝ≥0 := (k : ℝ≥0) + 1
  let B (k : ℕ) : Set ℝ := Icc (-(R k : ℝ)) (R k : ℝ)
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  obtain ⟨F, hBoth⟩ := Classical.skolem.mp (fun k : ℕ =>
    exists_actualWilsonFlow_on_timeBox (N := N) (L := L) hN β (R k) (hR k))
  let hF (k : ℕ) := (hBoth k).1
  let hLp (k : ℕ) := (hBoth k).2
  -- The following two facts concern only the previously constructed finite boxes.
  have hInit (k : ℕ) (U : GaugeConfig N L) : F k (rawGaugeConfig U) 0 = rawGaugeConfig U :=
    (hF k U).1
  have hBox (k : ℕ) (U : GaugeConfig N L) (t : ℝ) (ht : t ∈ B k) :
      (∀ e, F k (rawGaugeConfig U) t e ∈ SUN N) ∧
        HasDerivWithinAt (F k (rawGaugeConfig U)) (wilsonFlowVectorField β (F k (rawGaugeConfig U) t)) (B k) t :=
    (hF k U).2 t ht
  have hBmono {i j : ℕ} (hij : i ≤ j) : B i ⊆ B j := by
    have h : (R i : ℝ) ≤ (R j : ℝ) := by
      change (i : ℝ) + 1 ≤ (j : ℝ) + 1
      exact add_le_add_left (show (i : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hij) (1 : ℝ)
    exact fun t ht => ⟨(neg_le_neg h).trans ht.1, ht.2.trans h⟩
  have hOverlap (i j : ℕ) (U : GaugeConfig N L) (t : ℝ) (hi : t ∈ B i) (hj : t ∈ B j) :
      F i (rawGaugeConfig U) t = F j (rawGaugeConfig U) t := by
    let k := min i j
    have hki : B k ⊆ B i := hBmono (min_le_left _ _)
    have hkj : B k ⊆ B j := hBmono (min_le_right _ _)
    have ht : t ∈ B k := by
      dsimp [k]
      rcases le_total i j with h | h
      · simpa only [min_eq_left h] using hi
      · simpa only [min_eq_right h] using hj
    refine wilsonFlow_unique_on_timeBox β (show (0 : ℝ) < R k from hR k) ?_ ?_
      ((hInit i U).trans (hInit j U).symm) ht
    · intro q hq
      refine ⟨(hBox i U q (hki hq)).1, (hBox i U q (hki hq)).2.mono hki⟩
    · intro q hq
      refine ⟨(hBox j U q (hkj hq)).1, (hBox j U q (hkj hq)).2.mono hkj⟩
  let k (t : ℝ) := ⌈|t|⌉₊
  have hkt (t : ℝ) : t ∈ Ioo (-(R (k t) : ℝ)) (R (k t) : ℝ) := by
    apply abs_lt.mp
    change |t| < (k t : ℝ) + 1
    exact (Nat.le_ceil |t|).trans_lt (by linarith)
  have hkt' (t : ℝ) : t ∈ B (k t) := ⟨(hkt t).1.le, (hkt t).2.le⟩
  let Ψ (U : GaugeConfig N L) (t : ℝ) : WilsonMatrixConfig N L := F (k t) (rawGaugeConfig U) t
  have hMem (U : GaugeConfig N L) (t : ℝ) (e : Link4D L) : Ψ U t e ∈ SUN N :=
    (hBox (k t) U t (hkt' t)).1 e
  let Φ (U : GaugeConfig N L) (t : ℝ) (e : Link4D L) : SUN N := ⟨Ψ U t e, hMem U t e⟩
  have hAgree (U : GaugeConfig N L) (j : ℕ) : EqOn (Ψ U) (F j (rawGaugeConfig U)) (B j) :=
    fun q hq => hOverlap (k q) j U q (hkt' q) hq
  have h0 (U : GaugeConfig N L) : Φ U 0 = U := by
    funext e
    exact Subtype.ext (congrFun (hInit (k 0) U) e)
  have hDer (U : GaugeConfig N L) (t : ℝ) :
      HasDerivAt (fun q => rawGaugeConfig (Φ U q)) (wilsonFlowVectorField β (rawGaugeConfig (Φ U t))) t := by
    have hNhds : B (k t) ∈ 𝓝 t := Icc_mem_nhds (hkt t).1 (hkt t).2
    have hd := ((hBox (k t) U t (hkt' t)).2.hasDerivAt hNhds)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hNhds] with q hq
    exact hAgree U (k t) hq
  have hIn (U : GaugeConfig N L) : rawGaugeConfig U ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    exact unitaryMatrixConfig_norm_le_one _ (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1)
  have hC : Continuous (rawGaugeConfig (N := N) (L := L)) :=
    continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)
  have hCont (t : ℝ) : Continuous (fun U => Φ U t) := by
    obtain ⟨c, hc⟩ := hLp (k t)
    have hct : Continuous fun U : GaugeConfig N L => Ψ U t := by
      rw [← continuousOn_univ]
      exact (hc t (hkt' t)).continuousOn.comp hC.continuousOn (fun U _ => hIn U)
    exact continuous_pi fun e => Continuous.subtype_mk ((continuous_apply e).comp hct) _
  refine ⟨Φ, h0, hDer, hCont, ?_, ?_⟩
  · intro U s t
    let X (q : ℝ) := rawGaugeConfig (Φ (Φ U s) q)
    let Y (q : ℝ) := rawGaugeConfig (Φ U (q+s))
    have hY (q : ℝ) : HasDerivAt Y (wilsonFlowVectorField β (Y q)) q := by
      exact HasDerivAt.comp_add_const q s (hDer U (q+s))
    have hXY : X = Y := fullWilsonFlow_eq_of_same_initial β
      (fun q => ⟨fun e => (Φ (Φ U s) q e).2, hDer _ _⟩)
      (fun q => ⟨fun e => (Φ U (q+s) e).2, hY q⟩)
      (by simp [X, Y, h0])
    funext e
    exact Subtype.ext (congrFun (congrFun hXY t) e)
  · intro U t
    let X (q : ℝ) := rawGaugeConfig (Φ (siteReflectConfig U) q)
    let Y (q : ℝ) := reflectMatrixConfig (rawGaugeConfig (Φ U q))
    have hYeq (q : ℝ) : Y q = rawGaugeConfig (siteReflectConfig (Φ U q)) :=
      reflectMatrixConfig_on_SUN (Φ U q)
    have hY (q : ℝ) : HasDerivAt Y (wilsonFlowVectorField β (Y q)) q := by
      change HasDerivAt _ (wilsonFlowVectorField β (reflectMatrixConfig (rawGaugeConfig (Φ U q)))) q
      rw [wilsonFlowVectorField_reflect β _ (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (Φ U q e).2).1)]
      exact (reflectMatrixConfigCLM (N := N) (L := L)).hasFDerivAt.comp_hasDerivAt q (hDer U q)
    have hXY : X = Y := fullWilsonFlow_eq_of_same_initial β
      (fun q => ⟨fun e => (Φ (siteReflectConfig U) q e).2, hDer _ _⟩)
      (fun q => ⟨fun e => by rw [hYeq]; exact (siteReflectConfig (Φ U q) e).2, hY q⟩)
      (by rw [hYeq]; simp [X, h0])
    funext e
    exact Subtype.ext ((congrFun (congrFun hXY t) e).trans (congrFun (hYeq t) e))

theorem globalWilsonFlow_gauge_of_derivative {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (Φ : GaugeConfig N L → ℝ → GaugeConfig N L)
    (h₀ : ∀ U, Φ U 0 = U)
    (hDer : ∀ U t, HasDerivAt (fun q => rawGaugeConfig (Φ U q))
      (wilsonFlowVectorField β (rawGaugeConfig (Φ U t))) t)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) (t : ℝ) :
    Φ (gaugeTransform g U) t = gaugeTransform g (Φ U t) := by
  let X (q : ℝ) := rawGaugeConfig (Φ (gaugeTransform g U) q)
  let Y (q : ℝ) := gaugeMatrixConfig g (rawGaugeConfig (Φ U q))
  have hYeq (q : ℝ) : Y q = rawGaugeConfig (gaugeTransform g (Φ U q)) :=
    gaugeMatrixConfig_on_SUN g (Φ U q)
  have hY (q : ℝ) : HasDerivAt Y (wilsonFlowVectorField β (Y q)) q := by
    change HasDerivAt _ (wilsonFlowVectorField β (gaugeMatrixConfig g (rawGaugeConfig (Φ U q)))) q
    rw [wilsonFlowVectorField_gauge]
    exact (gaugeMatrixConfigCLM g).hasFDerivAt.comp_hasDerivAt q (hDer U q)
  have hEq : X = Y := fullWilsonFlow_eq_of_same_initial β
    (fun q => ⟨fun e => (Φ (gaugeTransform g U) q e).2, hDer _ _⟩)
    (fun q => ⟨fun e => by rw [hYeq]; exact (gaugeTransform g (Φ U q) e).2, hY q⟩)
    (by rw [hYeq]; simp only [X, h₀])
  funext e
  exact Subtype.ext ((congrFun (congrFun hEq t) e).trans (congrFun (hYeq t) e))

/-- The uniquely determined complete Wilson gradient flow of the action with
coefficient `c`. The canonical beta-independent Wilson flow uses `c = 1`. -/
@[no_expose] def wilsonGradientFlow {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (c : ℝ) : GaugeConfig N L → ℝ → GaugeConfig N L :=
  Classical.choose (exists_globalWilsonGradientFlow hN c)

theorem wilsonGradientFlow_zero {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c : ℝ) (U : GaugeConfig N L) : wilsonGradientFlow hN c U 0 = U :=
  (Classical.choose_spec (exists_globalWilsonGradientFlow hN c)).1 U

theorem wilsonGradientFlow_hasDerivAt {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c : ℝ) (U : GaugeConfig N L) (t : ℝ) :
    HasDerivAt (fun q => rawGaugeConfig (wilsonGradientFlow hN c U q))
      (wilsonFlowVectorField c (rawGaugeConfig (wilsonGradientFlow hN c U t))) t :=
  (Classical.choose_spec (exists_globalWilsonGradientFlow hN c)).2.1 U t

theorem continuous_wilsonGradientFlow {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c t : ℝ) : Continuous (fun U : GaugeConfig N L => wilsonGradientFlow hN c U t) :=
  (Classical.choose_spec (exists_globalWilsonGradientFlow hN c)).2.2.1 t

theorem wilsonGradientFlow_comp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c : ℝ) (U : GaugeConfig N L) (s t : ℝ) :
    wilsonGradientFlow hN c (wilsonGradientFlow hN c U s) t = wilsonGradientFlow hN c U (t+s) :=
  (Classical.choose_spec (exists_globalWilsonGradientFlow hN c)).2.2.2.1 U s t

theorem wilsonGradientFlow_siteReflect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c : ℝ) (U : GaugeConfig N L) (t : ℝ) :
    wilsonGradientFlow hN c (siteReflectConfig U) t =
      siteReflectConfig (wilsonGradientFlow hN c U t) :=
  (Classical.choose_spec (exists_globalWilsonGradientFlow hN c)).2.2.2.2 U t

theorem wilsonGradientFlow_gauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hN : 0 < N) (c : ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L) (t : ℝ) :
    wilsonGradientFlow hN c (gaugeTransform g U) t = gaugeTransform g (wilsonGradientFlow hN c U t) :=
  globalWilsonFlow_gauge_of_derivative c (wilsonGradientFlow hN c)
    (wilsonGradientFlow_zero hN c) (wilsonGradientFlow_hasDerivAt hN c) g U t

/-- Joint continuity in the initial link field and flow time. The same
Lipschitz constant controls the field argument throughout a finite window. -/
theorem continuous_wilsonGradientFlow_uncurry {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (c : ℝ) :
    Continuous (fun p : GaugeConfig N L × ℝ => wilsonGradientFlow hN c p.1 p.2) := by
  let F (p : GaugeConfig N L × ℝ) := rawGaugeConfig (wilsonGradientFlow hN c p.1 p.2)
  have hraw : Continuous (rawGaugeConfig (N := N) (L := L)) :=
    continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro p
    let T : ℝ≥0 := ⟨|p.2|+1, by positivity⟩
    have hTR : 0 < (T : ℝ) := by
      change 0 < |p.2| + 1
      positivity
    have hT : 0 < T := by exact_mod_cast hTR
    let B : Set ℝ := Icc (-(T : ℝ)) (T : ℝ)
    have htp : |p.2| < (T : ℝ) := by
      change |p.2| < |p.2| + 1
      linarith
    have hB : B ∈ 𝓝 p.2 := Icc_mem_nhds (abs_lt.mp htp).1 (abs_lt.mp htp).2
    have hp : p.2 ∈ B := mem_of_mem_nhds hB
    obtain ⟨W, hW, K, hK⟩ := exists_actualWilsonFlow_on_timeBox (L := L) hN c T hT
    have hBall (U : GaugeConfig N L) : rawGaugeConfig U ∈ closedBall 0 1 := by
      rw [mem_closedBall_zero_iff]
      exact unitaryMatrixConfig_norm_le_one _
        (fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1)
    have hEq (U : GaugeConfig N L) (t : ℝ) (ht : t ∈ B) :
        rawGaugeConfig (wilsonGradientFlow hN c U t) = W (rawGaugeConfig U) t :=
      wilsonFlow_unique_on_timeBox c hTR
        (fun r _ => ⟨fun e => (wilsonGradientFlow hN c U r e).2,
          (wilsonGradientFlow_hasDerivAt hN c U r).hasDerivWithinAt⟩)
        (hW U).2
        (by exact congrArg rawGaugeConfig (wilsonGradientFlow_zero hN c U) |>.trans (hW U).1.symm) ht
    apply Metric.tendsto_nhds.2
    intro ε hε
    have h₁ := Metric.tendsto_nhds.1 ((hraw.comp continuous_fst).continuousAt (x := p))
      (ε / (2 * ((K : ℝ)+1))) (by positivity)
    have h₂ := Metric.tendsto_nhds.1
      (((wilsonGradientFlow_hasDerivAt hN c p.1 p.2).continuousAt).comp
        (continuous_snd.continuousAt (x := p))) (ε / 2) (by positivity)
    have h₃ : ∀ᶠ z in 𝓝 p, z.2 ∈ B := continuous_snd.continuousAt.preimage_mem_nhds hB
    filter_upwards [h₁, h₂, h₃] with z hz₁ hz₂ hz₃
    change dist (rawGaugeConfig (wilsonGradientFlow hN c z.1 z.2))
      (rawGaugeConfig (wilsonGradientFlow hN c p.1 p.2)) < ε
    have hdist : dist (rawGaugeConfig (wilsonGradientFlow hN c z.1 z.2))
        (rawGaugeConfig (wilsonGradientFlow hN c p.1 z.2)) ≤
          (K : ℝ) * dist (rawGaugeConfig z.1) (rawGaugeConfig p.1) := by
      rw [hEq _ _ hz₃, hEq _ _ hz₃]
      exact (hK _ hz₃).dist_le_mul _ (hBall _) _ (hBall _)
    change dist (rawGaugeConfig z.1) (rawGaugeConfig p.1) < ε / (2*((K : ℝ)+1)) at hz₁
    change dist (rawGaugeConfig (wilsonGradientFlow hN c p.1 z.2))
      (rawGaugeConfig (wilsonGradientFlow hN c p.1 p.2)) < ε / 2 at hz₂
    have hsmall : (K : ℝ) * dist (rawGaugeConfig z.1) (rawGaugeConfig p.1) < ε / 2 := by
      have hi := (lt_div_iff₀ (show 0 < 2*((K : ℝ)+1) by positivity)).mp hz₁
      calc
        _ ≤ ((K : ℝ)+1) * dist (rawGaugeConfig z.1) (rawGaugeConfig p.1) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ = (dist (rawGaugeConfig z.1) (rawGaugeConfig p.1) * (2*((K : ℝ)+1))) / 2 := by ring
        _ < _ := div_lt_div_of_pos_right hi zero_lt_two
    calc
      _ ≤ dist (rawGaugeConfig (wilsonGradientFlow hN c z.1 z.2))
              (rawGaugeConfig (wilsonGradientFlow hN c p.1 z.2)) +
            dist (rawGaugeConfig (wilsonGradientFlow hN c p.1 z.2))
              (rawGaugeConfig (wilsonGradientFlow hN c p.1 p.2)) := dist_triangle _ _ _
      _ < _ := (add_lt_add (hdist.trans_lt hsmall) hz₂).trans_eq (by ring)
  exact continuous_pi fun e => Continuous.subtype_mk ((continuous_apply e).comp hF) _

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
