module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.CoordinateJet
public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.AnalyticJet

/-! # Local determination of a genuine Killing field by its first jet -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
open CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (c : OpenPartialHomeomorph M E) (b : Module.Basis ι ℝ E)

/-- The actual value and covariant first derivative written in the
pulled-back model basis. -/
def jetState (D : Conn) (K : Field) (p : M) : JetIndex ι → ℝ
  | Sum.inl i => coeff c b K i p
  | Sum.inr (i,j) => firstJetCoeff c b D K i j p

theorem jetState_zero_iff (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) (K : Field) {p : M} (hp : p ∈ c.source) :
    jetState c b D K p = 0 ↔ K p = 0 ∧ D K p = 0 := by
  constructor
  · intro h
    have h₀ (i : ι) : coeff c b K i p = 0 := congrFun h (.inl i)
    have h₁ (i j : ι) : firstJetCoeff c b D K i j p = 0 := congrFun h (.inr (i,j))
    have hv : K p = 0 := by
      rw [sum_coeff c b hc K hp]
      simp [h₀]
    have hd (j : ι) : D K p (frame c b j p) = 0 := by
      have e := sum_coeff c b hc (along D (frame c b j) K) hp
      change D K p (frame c b j p) = ∑ i, firstJetCoeff c b D K i j p • frame c b i p at e
      simpa [h₁] using e
    refine ⟨hv, ?_⟩
    apply ContinuousLinearMap.ext
    intro v
    have w := sum_coeff c b hc (extend E v) hp
    rw [extend_apply_self] at w
    rw [w,map_sum]
    simp [map_smul, hd]
  · rintro ⟨h₀,h₁⟩
    funext a
    rcases a with i | ⟨i,j⟩
    · simp [jetState,coeff,h₀]
    · simp [jetState,firstJetCoeff,coeff,along,h₁]

theorem jetState_component_smooth (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (K : Field) (hK : CMDiff[c.source] ∞ (T% K))
    {p : M} (hp : p ∈ c.source) (a : JetIndex ι) :
    CMDiffAt ∞ (fun q => jetState c b D K q a) p := by
  rcases a with i | ⟨i,j⟩
  · exact coeff_smooth c b hc K hp (hK.contMDiffAt (c.open_source.mem_nhds hp)) i
  · exact firstJetCoeff_smooth c b hc D hreg K hK hp i j

/-- Continuity of the full finite first-jet representation is enough for
closedness of its joint zero set. -/
theorem jetState_continuousAt (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (D : Conn) (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (K : Field) (hK : CMDiff[c.source] ∞ (T% K))
    {p : M} (hp : p ∈ c.source) : ContinuousAt (jetState c b D K) p :=
  continuousAt_pi.2 fun a => (jetState_component_smooth c b hc D hreg K hK hp a).continuousAt

/-- Vanishing of the actual Killing first jet at one point forces its
vanishing on a neighborhood in any genuine smooth chart. -/
theorem locally_zero_of_zero_jet (b : Module.Basis ι ℝ E) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (K : Field) (hK : CMDiff[c.source] ∞ (T% K)) (hk : g.IsIntrinsicKillingOn K c.source)
    {p : M} (hp : p ∈ c.source) (h₀ : K p = 0) (h₁ : D K p = 0) :
    ∀ᶠ q in 𝓝 p, K q = 0 ∧ D K q = 0 := by
  classical
  let x₀ := c p
  let J : E → JetIndex ι → ℝ := fun z => jetState c b D K (c.symm z)
  let Γ (z : E) (i j k : ι) : ℝ := AtlasChart.connectionCoefficient b c D (c.symm z) i k j
  let R (z : E) (i j m k : ι) : ℝ := curvatureCoeff c b D hreg ht i j m k (c.symm z)
  have hx₀ : x₀ ∈ c.target := c.map_source hp
  have hJ₀ : J x₀ = 0 := by
    change jetState c b D K (c.symm (c p)) = 0
    rw [c.left_inv hp]
    exact (jetState_zero_iff c b hc D K hp).mpr ⟨h₀,h₁⟩
  have hcomp (z : E) (hz : z ∈ c.target) (a : JetIndex ι) :
      ContDiffAt ℝ ∞ (fun y => J y a) z := by
    have hsm := jetState_component_smooth c b hc D hreg K hK (c.map_target hz) a
    exact contMDiffAt_iff_contDiffAt.mp
      (hsm.comp z (contMDiffAt_symm_of_mem_maximalAtlas hc hz))
  have hdiff (z : E) (hz : z ∈ c.target) : DifferentiableAt ℝ J z :=
    differentiableAt_pi.2 fun a => (hcomp z hz a).differentiableAt (by simp)
  have cΓ : ContinuousAt Γ x₀ :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => by
      have h := connectionCoefficient_smooth c b hc D hreg (c.map_target hx₀) i j k
      exact (h.comp x₀ (contMDiffAt_symm_of_mem_maximalAtlas hc hx₀)).continuousAt
  have cR : ContinuousAt R x₀ :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => continuousAt_pi.2 fun m =>
      continuousAt_pi.2 fun k => by
        have h := curvatureCoeff_smooth c b hc D hreg ht (c.map_target hx₀) i j m k
        exact (h.comp x₀ (contMDiffAt_symm_of_mem_maximalAtlas hc hx₀)).continuousAt
  let B := ‖Γ x₀‖ + ‖R x₀‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have eΓ : ∀ᶠ z in 𝓝 x₀, ‖Γ z‖ < B :=
    cΓ.norm.eventually_lt continuousAt_const (by dsimp [B]; linarith [norm_nonneg (R x₀)])
  have eR : ∀ᶠ z in 𝓝 x₀, ‖R z‖ < B :=
    cR.norm.eventually_lt continuousAt_const (by dsimp [B]; linarith [norm_nonneg (Γ x₀)])
  have laws (z : E) (hz : z ∈ c.target) (k : ι) (a : JetIndex ι) :
      fderiv ℝ J z (b k) a = jetRate (Γ z) (R z) (J z) k a := by
    have proj : HasFDerivAt (fun y => J y a)
      ((ContinuousLinearMap.proj a).comp (fderiv ℝ J z)) z :=
      (ContinuousLinearMap.proj a : (JetIndex ι → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
        (hdiff z hz).hasFDerivAt
    have eq : fderiv ℝ J z (b k) a = fderiv ℝ (fun y => J y a) z (b k) := by
      rw [proj.fderiv]
      rfl
    rw [eq]
    rcases a with i | ⟨i,j⟩
    · have e := AtlasChart.rate c hc (c.map_target hz) (coeff c b K i) (b k)
      rw [c.right_inv hz] at e
      exact e.symm.trans (value_component_rate c b hc D K (c.map_target hz)
        (hK.contMDiffAt (c.open_source.mem_nhds (c.map_target hz))) i k)
    · have e := AtlasChart.rate c hc (c.map_target hz) (firstJetCoeff c b D K i j) (b k)
      rw [c.right_inv hz] at e
      exact e.symm.trans (derivative_component_rate c b hc g D hreg hg ht K hK hk
        (c.map_target hz) i j k)
  have hzero : J =ᶠ[𝓝 x₀] 0 := by
    apply zero_germ_of_basis_component_bound b hJ₀
      (C := 1 + 3 * (Fintype.card ι : ℝ) * B) (by positivity)
    filter_upwards [c.open_target.mem_nhds hx₀, eΓ, eR] with z hz hΓ hR
    refine ⟨hdiff z hz, ?_⟩
    intro k a
    rw [laws z hz k a]
    apply norm_jetRate_le (Γ z) (R z) (J z) B hB
    · intro i j k
      exact (norm_le_pi_norm (Γ z i j) k).trans
        ((norm_le_pi_norm (Γ z i) j).trans ((norm_le_pi_norm (Γ z) i).trans hΓ.le))
    · intro i j m k
      exact (norm_le_pi_norm (R z i j m) k).trans
        ((norm_le_pi_norm (R z i j) m).trans
          ((norm_le_pi_norm (R z i) j).trans ((norm_le_pi_norm (R z) i).trans hR.le)))
  have hchart : ContinuousAt c p := (contMDiffAt_of_mem_maximalAtlas hc hp).continuousAt
  have hnear := hzero.comp_tendsto hchart
  filter_upwards [hnear,c.open_source.mem_nhds hp] with q hq qs
  apply (jetState_zero_iff c b hc D K qs).mp
  change J (c q) = 0 at hq
  change jetState c b D K (c.symm (c q)) = 0 at hq
  simpa only [c.left_inv qs] using hq

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
