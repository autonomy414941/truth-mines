module

public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.ConstraintTrace
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.TraceRate
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection

/-! # Scalar mean curvature and its actual derivative

The ordinary trace of the native shape operator is differentiated using
the existing intrinsic trace-rate theorem. Metric compatibility identifies
the covariant derivative of the shape operator with the raised derivative
of the second form, so the momentum constraint involves the differential
of the scalar trace itself.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Bundle FiberBundle ContinuousLinearMap
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M}
local notation "Iₛ" => 𝓘(ℝ,X)
local notation "Bilin" => (X →L[ℝ] X →L[ℝ] ℝ)
local notation "End" => (X →L[ℝ] X)
local notation "ConnS" => CovariantDerivative Iₛ X (TangentSpace Iₛ : S → Type _)
local notation "FieldS" => PseudoRiemannianMetric.TangentField Iₛ S

namespace PseudoRiemannianMetric

/-- The existing shape operation regarded as a native continuous endomorphism. -/
def shapeCLM (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (s : S) : TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s :=
  (g.form s).inverse.comp (K s)

omit [CompleteSpace X] in
/-- Raising one index by the actual metric recovers the original pairing. -/
theorem shapeCLM_pair (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) (u v : TangentSpace Iₛ s) : g.form s (g.shapeCLM K s u) v = K s u v := by
  exact congrArg (fun L : TangentSpace Iₛ s →L[ℝ] ℝ => L v)
    ((g.form_isInvertible s).self_apply_inverse (K s u))

/-- The genuine, basis-independent scalar trace of the second form. -/
def meanCurvature (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ) (s : S) : ℝ := LinearMap.trace ℝ (TangentSpace Iₛ s) (g.shapeCLM K s).toLinearMap

omit [CompleteSpace X] in
theorem meanCurvature_eq_sum (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : S)
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, g.form s (b i) (b j) = if i = j then 1 else 0) :
    g.meanCurvature K s = ∑ i : ι, K s (b i) (b i) := by
  let gf : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
    { toFun := fun x => (g.form s x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have h := trace_signedBasis gf b (fun _ => 1) (by simp) gram (g.shapeCLM K s).toLinearMap
  change g.meanCurvature K s =
    ∑ i, (1:ℝ) * g.form s (g.shapeCLM K s (b i)) (b i) at h
  simpa only [one_mul,g.shapeCLM_pair K] using h

private theorem shapeCLM_smooth (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s))) :
    ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,End)) ∞
      (fun s => TotalSpace.mk' End
        (E := fun r : S => TangentSpace Iₛ r →L[ℝ] TangentSpace Iₛ r) s (g.shapeCLM K s)) := by
  intro s
  rw [Bundle.contMDiffAt_section]
  let c := chartAt X s
  have hc : c ∈ IsManifold.maximalAtlas Iₛ ∞ S := IsManifold.chart_mem_maximalAtlas _
  have sc : s ∈ c.source := mem_chart_source X s
  let tg := trivializationAt Bilin
    (fun q : S => TangentSpace Iₛ q →L[ℝ] TangentSpace Iₛ q →L[ℝ] ℝ) s
  let te := trivializationAt End
    (fun q : S => TangentSpace Iₛ q →L[ℝ] TangentSpace Iₛ q) s
  let t := trivializationAt X (TangentSpace Iₛ) s
  let bg (q : S) : Bilin := (tg ⟨q,g.form q⟩).2
  let bk (q : S) : Bilin := (tg ⟨q,K q⟩).2
  let bs (q : S) : End := (te ⟨q,g.shapeCLM K q⟩).2
  have hbg : ContMDiffAt Iₛ 𝓘(ℝ,Bilin) ∞ bg s :=
    (Bundle.contMDiffAt_section s).mp (g.smooth_form s)
  have hbk : ContMDiffAt Iₛ 𝓘(ℝ,Bilin) ∞ bk s :=
    (Bundle.contMDiffAt_section s).mp (smoothK s)
  have base (q : S) (hq : q ∈ c.source) : q ∈ t.baseSet :=
    TangentBundle.trivializationAt_baseSet (I := Iₛ) s ▸ hq
  have fieldEq (q : S) (hq : q ∈ c.source) (w : X) :
      t.symm q w = AtlasChart.field c w q := by
    rw [← Trivialization.symmL_apply (R := ℝ) _ (base q hq),TangentBundle.symmL_trivializationAt hq]
    change mfderivWithin Iₛ Iₛ c.symm (range Iₛ) (c q) w = _
    rw [show range Iₛ = univ by simp,mfderivWithin_univ,
      ← AtlasChart.field_eq_inverse_derivative c hc (c.map_source hq) w,c.left_inv hq]
  have coord (B : ∀ q : S, TangentSpace Iₛ q →L[ℝ] TangentSpace Iₛ q →L[ℝ] ℝ)
      (q : S) (hq : q ∈ c.source) (x y : X) :
      (tg ⟨q,B q⟩).2 x y = B q (t.symm q x) (t.symm q y) := by
    change ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) (X →L[ℝ] ℝ)
      (fun p => TangentSpace Iₛ p →L[ℝ] ℝ) s q s q (B q) x y = _
    rw [inCoordinates_apply_eq₂ (base q hq) (base q hq)
      (show q ∈ (trivializationAt ℝ (fun _ : S => ℝ) s).baseSet from trivial)]
    simp [t]
  have bgChart (q : S) (hq : q ∈ c.source) :
      bg q = AtlasChart.metricInChart g c (c q) := by
    ext x y
    change (tg ⟨q,g.form q⟩).2 x y = _
    rw [coord _ q hq x y,fieldEq q hq,fieldEq q hq,AtlasChart.metricInChart]
    change _ = g.form (c.symm (c q)) _ _
    rw [c.left_inv hq]
    rfl
  have hi (q : S) (hq : q ∈ c.source) : (bg q).IsInvertible := by
    rw [bgChart q hq]
    exact AtlasChart.metricInChart_invertible g c hc (c.map_source hq)
  have invSm : ContMDiffAt Iₛ 𝓘(ℝ,(X →L[ℝ] ℝ) →L[ℝ] X) ∞
      (fun q => (bg q).inverse) s :=
    ((hi s sc).contDiffAt_map_inverse.contMDiffAt).comp s hbg
  have sm : ContMDiffAt Iₛ 𝓘(ℝ,End) ∞
      (fun q => (bg q).inverse.comp (bk q)) s := invSm.clm_comp hbk
  apply sm.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds sc] with q hq
  symm
  change (bg q).inverse.comp (bk q) = bs q
  let J := t.continuousLinearEquivAt ℝ q (base q hq)
  have Jsymm (x : X) : J.symm x = t.symm q x := by
    change ((t.continuousLinearEquivAt ℝ q (base q hq)).symm : X → TangentSpace Iₛ q) x = _
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
    exact Trivialization.symmL_apply (R := ℝ) _ (base q hq) x
  have coordEnd (x : X) : bs q x = J (g.shapeCLM K q (J.symm x)) := by
    change ContinuousLinearMap.inCoordinates X (TangentSpace Iₛ) X (TangentSpace Iₛ)
      s q s q (g.shapeCLM K q) x = _
    rw [inCoordinates_eq (base q hq) (base q hq)]
    rfl
  apply ContinuousLinearMap.ext
  intro x
  apply (hi q hq).injective
  change bg q ((bg q).inverse (bk q x)) = bg q (bs q x)
  rw [(hi q hq).self_apply_inverse]
  ext z
  change (tg ⟨q,K q⟩).2 x z = (tg ⟨q,g.form q⟩).2 (bs q x) z
  rw [coord _ q hq,coord _ q hq]
  simp only [← Jsymm,coordEnd,J.symm_apply_apply]
  exact (g.shapeCLM_pair K q (J.symm x) (J.symm z)).symm

/-- Metric compatibility turns the trace of the covariant second-form
derivative into the actual manifold differential of the scalar trace. -/
theorem meanCurvature_rate (g : PseudoRiemannianMetric Iₛ S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (smet : g.Compatible C)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, g.form s (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace Iₛ s) :
    MDiffAt (g.meanCurvature K) s ∧
    mvfderiv Iₛ (g.meanCurvature K) s v =
      ∑ i, SpacelikeMarking.covariantSecondFormAt C K s v (b i) (b i) := by
  let A := g.shapeCLM K
  have smoothA := (g.shapeCLM_smooth K smoothK s).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hd (Y : FieldS) (hY : MDiffAt (T% Y) s) :
      MDiffAt (T% (fun q => A q (Y q))) s :=
    (smoothA.mdifferentiableAt one_ne_zero).clm_bundle_apply hY
  let F (Y : FieldS) : TangentSpace Iₛ s := C (fun q => A q (Y q)) s v - A s (C Y s v)
  have tensor : TensorialAt Iₛ X F s := by
    constructor
    · intro f Y hf hy
      have eq : (fun q => A q ((f • Y) q)) = f • fun q => A q (Y q) := by
        funext q; exact map_smul _ _ _
      change C (fun q => A q ((f • Y) q)) s v - A s (C (f • Y) s v) = _
      rw [eq,C.isCovariantDerivativeOnUniv.leibniz (hd Y hy) hf,
        C.isCovariantDerivativeOnUniv.leibniz hy hf]
      simp only [F,map_add,map_smul,add_apply,smul_apply,smulRight_apply]
      module
    · intro Y Z hy hz
      have eq : (fun q => A q ((Y+Z) q)) =
          (fun q => A q (Y q)) + (fun q => A q (Z q)) := by
        funext q; exact map_add _ _ _
      change C (fun q => A q ((Y+Z) q)) s v - A s (C (Y+Z) s v) = _
      rw [eq,C.isCovariantDerivativeOnUniv.add (hd Y hy) (hd Z hz),
        C.isCovariantDerivativeOnUniv.add hy hz]
      simp only [F,add_apply,map_add]
      abel
  let L := (TensorialAt.mkHom F s tensor).toLinearMap
  have hL (Y : FieldS) (hY : MDiffAt (T% Y) s) :
      L (Y s) = C (fun q => A q (Y q)) s v - A s (C Y s v) :=
    TensorialAt.mkHom_apply tensor hY
  have ht := NullOptics.intrinsic_trace_rate C v A smoothA L hL
  refine ⟨ht.1,?_⟩
  have tr := ht.2
  change mvfderiv Iₛ (g.meanCurvature K) s v = LinearMap.trace ℝ (TangentSpace Iₛ s) L at tr
  rw [tr]
  let gf : TangentSpace Iₛ s →ₗ[ℝ] TangentSpace Iₛ s →ₗ[ℝ] ℝ :=
    { toFun := fun x => (g.form s x).toLinearMap
      map_add' := by intro x y; ext z; simp
      map_smul' := by intro r x; ext z; simp }
  have trb := trace_signedBasis gf b (fun _ => 1) (by simp) gram L
  change LinearMap.trace ℝ (TangentSpace Iₛ s) L =
    ∑ i, (1:ℝ) * g.form s (L (b i)) (b i) at trb
  rw [trb]
  simp only [one_mul]
  apply Finset.sum_congr rfl
  intro i _
  let Y : FieldS := FiberBundle.extend X (b i)
  have hy : MDiffAt (T% Y) s := FiberBundle.mdifferentiableAt_extend Iₛ X (b i)
  have ys : Y s = b i := FiberBundle.extend_apply_self ..
  have hm := smet s (fun q => A q (Y q)) Y (hd Y hy) hy v
  have eq : g.pairField (fun q => A q (Y q)) Y =
      fun q => K q (Y q) (Y q) := funext fun q => g.shapeCLM_pair K q _ _
  rw [eq] at hm
  have pair :
      g.form s (C Y s v) (A s (Y s)) = K s (Y s) (C Y s v) := by
    rw [g.symmetric]
    exact g.shapeCLM_pair K s _ _
  rw [pair] at hm
  change mvfderiv Iₛ (fun q => K q (Y q) (Y q)) s v =
    g.form s (C (fun q => A q (Y q)) s v) (Y s) + K s (Y s) (C Y s v) at hm
  have cov : SpacelikeMarking.covariantSecondFormAt C K s v (b i) (b i) =
      mvfderiv Iₛ (fun q => K q (Y q) (Y q)) s v -
        K s (C Y s v) (Y s) - K s (Y s) (C Y s v) := by
    unfold SpacelikeMarking.covariantSecondFormAt SpacelikeMarking.covariantSecondFormAlong
    simp only [FiberBundle.extend_apply_self]
    rw [ys]
  calc
    _ = g.form s (C (fun q => A q (Y q)) s v - A s (C Y s v)) (Y s) := by
      rw [← ys,hL Y hy]
    _ = g.form s (C (fun q => A q (Y q)) s v) (Y s) - K s (C Y s v) (Y s) := by
      simp only [map_sub,sub_apply]
      change _ - g.form s (g.shapeCLM K s (C Y s v)) (Y s) = _
      rw [g.shapeCLM_pair]
    _ = SpacelikeMarking.covariantSecondFormAt C K s v (b i) (b i) := by rw [cov]; linarith

end PseudoRiemannianMetric

namespace SpacelikeMarking

/-- The native shape operation with the induced metric. -/
def shapeCLM (m : SpacelikeMarking G X S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) : TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s :=
  m.inducedMetric.shapeCLM K s

/-- The scalar trace of the second form with the induced metric. -/
def meanCurvature (m : SpacelikeMarking G X S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (s : S) : ℝ := LinearMap.trace ℝ (TangentSpace Iₛ s) (m.shapeCLM K s).toLinearMap

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem meanCurvature_eq_sum (m : SpacelikeMarking G X S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : S)
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0) :
    m.meanCurvature K s = ∑ i : ι, K s (b i) (b i) :=
  m.inducedMetric.meanCurvature_eq_sum K s b gram

omit [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem meanCurvature_rate (m : SpacelikeMarking G X S)
    (K : ∀ s : S, TangentSpace Iₛ s →L[ℝ] TangentSpace Iₛ s →L[ℝ] ℝ)
    (C : ConnS) (smet : m.inducedMetric.Compatible C)
    (smoothK : ContMDiff Iₛ (ModelWithCorners.prod Iₛ 𝓘(ℝ,Bilin)) ∞
      (fun s => TotalSpace.mk' Bilin s (K s)))
    (s : S) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace Iₛ s))
    (gram : ∀ i j, m.inducedMetric.form s (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace Iₛ s) :
    MDiffAt (m.meanCurvature K) s ∧
    mvfderiv Iₛ (m.meanCurvature K) s v =
      ∑ i, covariantSecondFormAt C K s v (b i) (b i) :=
  m.inducedMetric.meanCurvature_rate K C smet smoothK s b gram v

end SpacelikeMarking
end TruthMines.Core.Geometry.Lorentzian
