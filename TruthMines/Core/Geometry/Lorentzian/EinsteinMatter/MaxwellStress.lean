module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.FormTwoTensor
public import TruthMines.Core.Geometry.Lorentzian.PolarizedMaxwellDivergence
import Mathlib.Tactic.Ring

/-! # Actual Maxwell stress and its divergence

The inverse-metric contraction of two slots of a real alternating
two-form is the actual covariant quadratic tensor. The Maxwell
first-jet identity gives its divergence after trace adjustment.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter FiberBundle IsManifold
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D)

theorem covectorPair_add_left (g : PseudoRiemannianMetric I₀ M) (p : M) (a b c : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p (a+b) c = g.covectorPair p a c + g.covectorPair p b c := by
  unfold PseudoRiemannianMetric.covectorPair
  simp

theorem covectorPair_add_right (g : PseudoRiemannianMetric I₀ M) (p : M) (a b c : TangentSpace I₀ p →L[ℝ] ℝ) :
    g.covectorPair p a (b+c) = g.covectorPair p a b + g.covectorPair p a c := by
  unfold PseudoRiemannianMetric.covectorPair
  rfl

/-- The actual quadratic tensor Q(u,v)=⟨ιᵤF,ιᵥF⟩ using the inverse metric. -/
def maxwellQuadratic (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v => g.covectorPair p (formTwo A p u) (formTwo A p v))
    (fun u u' v => by rw [map_add,covectorPair_add_left])
    (fun r u v => by simp [PseudoRiemannianMetric.covectorPair])
    (fun u v v' => by rw [map_add,covectorPair_add_right])
    (fun r u v => by simp [PseudoRiemannianMetric.covectorPair])).toContinuousBilinearMap

@[simp] theorem maxwellQuadratic_apply (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (u v : TangentSpace I₀ p) :
    maxwellQuadratic g A p u v = g.covectorPair p (formTwo A p u) (formTwo A p v) := rfl

/-- The full first jet of the quadratic tensor on differentiable field germs,
before the connection corrections in the two free slots. -/
theorem maxwellQuadratic_pair_firstJet (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 2)
    (p : M) (Y Z : Fld) (hY : MDiffAt (T% Y) p) (hZ : MDiffAt (T% Z) p)
    (t : TangentSpace I₀ p) :
    let F := formTwo A p
    let H := covariantTwoForm D A p
    MDiffAt (fun q => maxwellQuadratic g A q (Y q) (Z q)) p ∧
      mvfderiv I₀ (fun q => maxwellQuadratic g A q (Y q) (Z q)) p t =
        g.covectorPair p ((H (Y p)).flip t) (F (Z p)) +
        g.covectorPair p (F (Y p)) ((H (Z p)).flip t) +
        maxwellQuadratic g A p (D Y p t) (Z p) +
        maxwellQuadratic g A p (Y p) (D Z p t) := by
  classical
  dsimp only
  let V := TangentSpace I₀ p
  let b := Module.finBasis ℝ V
  let ι := Fin (Module.finrank ℝ V)
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  have hchart : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  choose X hx hzero hs using (fun i : ι => NormalFrame.exists_normal_extension D c hchart hp (b i))
  have hX (i : ι) : MDiffAt (T% (X i)) p :=
    ((hs i p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨hne,hjet⟩ := NormalFrame.moving_frame_metric g D hc b X hx hX hzero
  let G : M → Matrix ι ι ℝ := fun q i j => g.form q (X i q) (X j q)
  let K (i j : ι) := (ChartMetricGram.gram g p b)⁻¹ i j
  let C (i j : ι) : M → ℝ := fun _ => K i j
  let R (i j : ι) : M → ℝ := fun q => (G q)⁻¹ i j
  let U (i : ι) : M → ℝ := fun q => formTwo A q (Y q) (X i q)
  let W (i : ι) : M → ℝ := fun q => formTwo A q (Z q) (X i q)
  let F := formTwo A p
  let H := covariantTwoForm D A p
  have hGp : G p = ChartMetricGram.gram g p b := by ext i j; simp [G,ChartMetricGram.gram,hx] <;> rfl
  have hu (i : ι) : MDiffAt (U i) p := formTwo_differentiable D A p Y (X i) hY (hX i)
  have hw (i : ι) : MDiffAt (W i) p := formTwo_differentiable D A p Z (X i) hZ (hX i)
  have dU (i : ι) : mvfderiv I₀ (U i) p t = H (Y p) (b i) t + F (D Y p t) (b i) := by
    have h := bilinearCovariantDerivative_apply D (formTwo A) p (formTwo_differentiable D A p)
      Y (X i) hY (hX i) t
    change H (Y p) (X i p) t = _ at h
    rw [hx,hzero] at h
    simp only [U,ContinuousLinearMap.zero_apply,map_zero,sub_zero] at h
    change H (Y p) (b i) t = mvfderiv I₀ (U i) p t - F (D Y p t) (b i) at h
    linarith only [h]
  have dW (i : ι) : mvfderiv I₀ (W i) p t = H (Z p) (b i) t + F (D Z p t) (b i) := by
    have h := bilinearCovariantDerivative_apply D (formTwo A) p (formTwo_differentiable D A p)
      Z (X i) hZ (hX i) t
    change H (Z p) (X i p) t = _ at h
    rw [hx,hzero] at h
    simp only [W,ContinuousLinearMap.zero_apply,map_zero,sub_zero] at h
    change H (Z p) (b i) t = mvfderiv I₀ (W i) p t - F (D Z p t) (b i) at h
    linarith only [h]
  have heq : (fun q => maxwellQuadratic g A q (Y q) (Z q)) =ᶠ[𝓝 p]
      (∑ i,∑ j, R i j * (U i * W j)) := by
    filter_upwards [hne] with q hq
    obtain ⟨B,hB⟩ := hq
    have hG : ChartMetricGram.gram g q B = G q := by ext i j; simp [ChartMetricGram.gram,G,hB]
    rw [maxwellQuadratic_apply,g.covectorPair_in_basis q B,hG]
    simp only [hB,Finset.sum_apply,Pi.mul_apply,R,U,W,mul_assoc]
    rfl
  have hsame (i j : ι) : ScalarFirstJet.Same I₀ p (R i j) (C i j) := by
    have h := ScalarFirstJet.Same.const_of_zero (hjet i j)
    change ScalarFirstJet.Same I₀ p (R i j) (fun _ => (G p)⁻¹ i j) at h
    rw [hGp] at h
    exact h
  have hsum : ScalarFirstJet.Same I₀ p (∑ i,∑ j, R i j * (U i * W j))
      (∑ i,∑ j, C i j * (U i * W j)) :=
    ScalarFirstJet.Same.sum fun i => ScalarFirstJet.Same.sum fun j =>
      (hsame i j).mul (ScalarFirstJet.Same.self ((hu i).mul (hw j)))
  have htotal := (ScalarFirstJet.Same.of_eventually heq hsum.differentiable_left).trans hsum
  refine ⟨htotal.differentiable_left, ?_⟩
  rw [htotal.derivative t]
  have dterm (i j : ι) : MDiffAt (C i j * (U i * W j)) p :=
    mdifferentiableAt_const.mul ((hu i).mul (hw j))
  rw [ScalarFirstJet.rate_sum _ (fun i => MDifferentiableAt.sum fun j _ => dterm i j)]
  have dr (i j : ι) : mvfderiv I₀ (C i j * (U i * W j)) p t =
      K i j * H (Y p) (b i) t * F (Z p) (b j) +
      K i j * F (Y p) (b i) * H (Z p) (b j) t +
      K i j * F (D Y p t) (b i) * F (Z p) (b j) +
      K i j * F (Y p) (b i) * F (D Z p t) (b j) := by
    rw [mvfderiv_mul (show MDiffAt (C i j) p from mdifferentiableAt_const)
      ((hu i).mul (hw j)),mvfderiv_mul (hu i) (hw j)]
    simp only [C,mvfderiv_const,ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_zero,
      zero_add,add_zero,dU,dW,U,W,hx]
    dsimp [F]
    ring
  simp_rw [ScalarFirstJet.rate_sum _ (dterm _),dr,Finset.sum_add_distrib]
  simp only [maxwellQuadratic_apply,g.covectorPair_in_basis p b,ContinuousLinearMap.flip_apply]
  rfl

theorem maxwellQuadratic_differentiable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    BilinearDifferentiableAt (maxwellQuadratic g A) p :=
  fun Y Z hY hZ => (maxwellQuadratic_pair_firstJet g D hc A p Y Z hY hZ (0 : TangentSpace I₀ p)).1

/-- The true uncontracted first derivative of the quadratic tensor. -/
theorem maxwellQuadratic_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (t u v : TangentSpace I₀ p) :
    covariantSecondFormAt D (maxwellQuadratic g A) p t u v =
      g.covectorPair p ((covariantTwoForm D A p u).flip t) (formTwo A p v) +
      g.covectorPair p (formTwo A p u) ((covariantTwoForm D A p v).flip t) := by
  let Y := extend E u
  let Z := extend E v
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
  have h := (maxwellQuadratic_pair_firstJet g D hc A p Y Z hY hZ t).2
  have h' := bilinearCovariantDerivative_apply D (maxwellQuadratic g A) p
    (maxwellQuadratic_differentiable g D hc A p) Y Z hY hZ t
  rw [bilinearCovariantDerivative_eqAt,h] at h'
  simp only [Y,Z,extend_apply_self] at h'
  linarith only [h']

/-- The genuine metric contraction F_{ab}F^{ab}. -/
def maxwellNormSq (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 2) (p : M) : ℝ :=
  g.metricTrace p (maxwellQuadratic g A p)

/-- The actual Maxwell stress tensor in any dimension. -/
def maxwellStress (g : PseudoRiemannianMetric I₀ M) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  maxwellQuadratic g A p - (maxwellNormSq g A p / 4) • g.form p

/-- The actual Maxwell current, ∇ᵃF_{ab}. -/
def maxwellCurrent (g : PseudoRiemannianMetric I₀ M) (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    TangentSpace I₀ p →L[ℝ] ℝ :=
  bilinearDivergence g D (formTwo A) p (formTwo_differentiable D A p)


/-- Smoothness of the true stress pair on differentiable germs follows from
the proved curvature-independent contraction derivative. -/
theorem maxwellStress_differentiable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    BilinearDifferentiableAt (maxwellStress g A) p := by
  intro Y Z hY hZ
  have hN : MDiffAt (maxwellNormSq g A) p :=
    (metricTrace_rate g D hc (maxwellQuadratic g A) p
      (maxwellQuadratic_differentiable g D hc A p) (0 : TangentSpace I₀ p)).1
  have hQ := maxwellQuadratic_differentiable g D hc A p Y Z hY hZ
  have hg := g.pairField_mdifferentiableAt Y Z p hY hZ
  have eq : (fun q => maxwellStress g A q (Y q) (Z q)) =
      (fun q => maxwellQuadratic g A q (Y q) (Z q)) -
        ((fun _ : M => (1/4 : ℝ)) * maxwellNormSq g A) * g.pairField Y Z := by
    funext q
    change maxwellQuadratic g A q (Y q) (Z q) - (maxwellNormSq g A q/4)*g.form q (Y q) (Z q) =
      maxwellQuadratic g A q (Y q) (Z q) - (1/4)*maxwellNormSq g A q*g.form q (Y q) (Z q)
    ring
  rw [eq]
  exact hQ.sub ((mdifferentiableAt_const.mul hN).mul hg)

/-- The actual stress first jet, including the covariant derivative of the
trace adjustment. -/
theorem maxwellStress_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D) (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (t u v : TangentSpace I₀ p) :
    covariantSecondFormAt D (maxwellStress g A) p t u v =
      covariantSecondFormAt D (maxwellQuadratic g A) p t u v -
      (mvfderiv I₀ (maxwellNormSq g A) p t / 4) * g.form p u v := by
  let Y := extend E u
  let Z := extend E v
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
  have hN : MDiffAt (maxwellNormSq g A) p :=
    (metricTrace_rate g D hc (maxwellQuadratic g A) p
      (maxwellQuadratic_differentiable g D hc A p) t).1
  have hQ := maxwellQuadratic_differentiable g D hc A p Y Z hY hZ
  have hg := g.pairField_mdifferentiableAt Y Z p hY hZ
  have eq : (fun q => maxwellStress g A q (Y q) (Z q)) =
      (fun q => maxwellQuadratic g A q (Y q) (Z q)) -
        ((fun _ : M => (1/4 : ℝ)) * maxwellNormSq g A) * g.pairField Y Z := by
    funext q
    change maxwellQuadratic g A q (Y q) (Z q) - (maxwellNormSq g A q/4)*g.form q (Y q) (Z q) =
      maxwellQuadratic g A q (Y q) (Z q) - (1/4)*maxwellNormSq g A q*g.form q (Y q) (Z q)
    ring
  have metric := hc p Y Z hY hZ t
  change mvfderiv I₀ (g.pairField Y Z) p t =
    g.form p (D Y p t) (Z p) + g.form p (D Z p t) (Y p) at metric
  rw [g.symmetric p (D Z p t) (Y p)] at metric
  unfold covariantSecondFormAt covariantSecondFormAlong
  simp only [extend_apply_self]
  change mvfderiv I₀ (fun q => maxwellStress g A q (Y q) (Z q)) p t -
    (maxwellStress g A p) (D Y p t) v - (maxwellStress g A p) u (D Z p t) =
    (mvfderiv I₀ (fun q => maxwellQuadratic g A q (Y q) (Z q)) p t -
      maxwellQuadratic g A p (D Y p t) v - maxwellQuadratic g A p u (D Z p t)) -
      (mvfderiv I₀ (maxwellNormSq g A) p t / 4) * g.form p u v
  rw [eq,mvfderiv_sub hQ ((mdifferentiableAt_const.mul hN).mul hg),
    mvfderiv_mul (mdifferentiableAt_const.mul hN) hg,
    mvfderiv_mul (show MDiffAt (fun _ : M => (1/4 : ℝ)) p from mdifferentiableAt_const) hN]
  simp only [maxwellStress,sub_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.add_apply,
    mvfderiv_const,ContinuousLinearMap.zero_apply,mul_zero,zero_add,add_zero,metric,
    Pi.mul_apply,PseudoRiemannianMetric.pairField,Y,Z,extend_apply_self]
  ring

/-- In every signed orthonormal Lorentzian basis, the genuine metric trace
is the usual one-index signed contraction. -/
theorem metricTrace_signed (G : LorentzianMetric I₀ M) (p : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0)
    (B : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ) :
    G.toPseudoRiemannianMetric.metricTrace p B = ∑ i, ε i * B (b i) (b i) := by
  rw [G.toPseudoRiemannianMetric.metricTrace_in_basis p b]
  simp_rw [BelRobinson.metric_raise_coord_indexed G b ε hε hb]
  simp only [map_smul,smul_eq_mul]

/-- The inverse metric pairing in a signed orthonormal observer basis. -/
theorem covectorPair_signed (G : LorentzianMetric I₀ M) (p : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0)
    (α β : TangentSpace I₀ p →L[ℝ] ℝ) :
    G.toPseudoRiemannianMetric.covectorPair p α β = ∑ i, ε i * α (b i) * β (b i) := by
  rw [G.toPseudoRiemannianMetric.covectorPair_eq_metricTrace p,metricTrace_signed G p b ε hε hb]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc]

/-- The covariant divergence in an actual signed frame. -/
theorem bilinearDivergence_signed (D : Conn) (G : LorentzianMetric I₀ M) (p : M)
    (K : ∀ q : M, TangentSpace I₀ q →L[ℝ] TangentSpace I₀ q →L[ℝ] ℝ)
    (hK : BilinearDifferentiableAt K p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0)
    (w : TangentSpace I₀ p) :
    bilinearDivergence G.toPseudoRiemannianMetric D K p hK w =
      ∑ i, ε i * covariantSecondFormAt D K p (b i) (b i) w := by
  change G.toPseudoRiemannianMetric.metricTrace p ((bilinearCovariantDerivative D K p hK).flip w) = _
  rw [metricTrace_signed G p b ε hε hb]
  simp only [ContinuousLinearMap.flip_apply,bilinearCovariantDerivative_eqAt]

/-- The signed-frame component expression is exactly one half of the
previously established polarized first-jet form, with identical inputs. -/
theorem maxwellStress_polarized (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D)
    (A : CoefficientSmoothForm E M ℝ 2) (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (ε : ι → ℝ)
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0)
    (t a z : ι) :
    let F := fun i j => formTwo A p (b i) (b j)
    let H := fun t i j => covariantTwoForm D A p (b i) (b j) (b t)
    covariantSecondFormAt D (maxwellStress G.toPseudoRiemannianMetric A) p (b t) (b a) (b z) =
      PolarizedMaxwell.stressRate ε F F H H t a z / 2 := by
  let g := G.toPseudoRiemannianMetric
  let F := fun i j => formTwo A p (b i) (b j)
  let H := fun t i j => covariantTwoForm D A p (b i) (b j) (b t)
  have qrate (i j : ι) :
      covariantSecondFormAt D (maxwellQuadratic g A) p (b t) (b i) (b j) =
        ∑ k, ε k * (H t i k * F j k + F i k * H t j k) := by
    rw [maxwellQuadratic_rate g D hm A p,
      covectorPair_signed G p b ε hε hb,covectorPair_signed G p b ε hε hb,
      ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [H,F]
    ring
  have dn : mvfderiv I₀ (maxwellNormSq g A) p (b t) =
      ∑ i, ∑ j, ε i * ε j * (H t i j * F i j + F i j * H t i j) := by
    have h := (metricTrace_rate g D hm (maxwellQuadratic g A) p
      (maxwellQuadratic_differentiable g D hm A p) (b t)).2
    change mvfderiv I₀ (maxwellNormSq g A) p (b t) = _ at h
    rw [h,metricTrace_signed G p b ε hε hb]
    simp only [bilinearRateInDirection_apply,qrate,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change covariantSecondFormAt D (maxwellStress g A) p (b t) (b a) (b z) =
    PolarizedMaxwell.stressRate ε F F H H t a z / 2
  rw [maxwellStress_rate g D hm A p,qrate,dn,hb]
  unfold PolarizedMaxwell.stressRate
  have e : (∑ i, ε i * (H t a i * F z i + F a i * H t z i +
      H t a i * F z i + F a i * H t z i)) =
      2 * ∑ i, ε i * (H t a i * F z i + F a i * H t z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e]
  ring

/-- The Maxwell divergence identity in every real finite Lorentzian
dimension. Only closure of the two-form is needed; the current is retained
on the right-hand side, for the Proca application. -/
theorem maxwellStress_divergence (D : Conn) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 2) (hA : A.exteriorDerivative.field = 0)
    (p : M) (w : TangentSpace I₀ p) :
    bilinearDivergence G.toPseudoRiemannianMetric D (maxwellStress G.toPseudoRiemannianMetric A) p
      (maxwellStress_differentiable G.toPseudoRiemannianMetric D hm A p) w =
      G.toPseudoRiemannianMetric.covectorPair p (maxwellCurrent G.toPseudoRiemannianMetric D A p)
        (formTwo A p w) := by
  classical
  let g := G.toPseudoRiemannianMetric
  obtain ⟨t,htim,_⟩ := G.index_one p
  have hne : t ≠ 0 := by
    intro h
    subst t
    have hz : G.form p (0:TangentSpace I₀ p) 0=0 := by
      rw [(G.form p).map_zero]
      rfl
    rw [hz] at htim
    norm_num at htim
  have hn : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (TangentSpace I₀ p)
    letI : Nontrivial (TangentSpace I₀ p) := ⟨⟨t,0,hne⟩⟩
    exact Module.finrank_pos
  let ι := Fin (Module.finrank ℝ E)
  let i₀ : ι := ⟨0,hn⟩
  obtain ⟨b,_,hb⟩ := ObserverFrame.observer_basis_signed_indexed G i₀ (by simp [ι]) htim
  let ε : ι → ℝ := fun i => if i=i₀ then -1 else 1
  have hε (i : ι) : ε i * ε i = 1 := by by_cases h : i=i₀ <;> simp [ε,h]
  let F := fun i j => formTwo A p (b i) (b j)
  let H := fun t i j => covariantTwoForm D A p (b i) (b j) (b t)
  have f (i j : ι) : F i j = -F j i := formTwo_skew A p _ _
  have hs (r i j : ι) : H r i j = -H r j i := covariantTwoForm_skew D A p _ _ _
  have cl (i j k : ι) : H i j k + H j k i + H k i j = 0 :=
    closedTwoForm_cyclic D ht A hA p (b i) (b j) (b k)
  let L := bilinearDivergence g D (maxwellStress g A) p (maxwellStress_differentiable g D hm A p)
  let J := maxwellCurrent g D A p
  let C : TangentSpace I₀ p →L[ℝ] ℝ :=
    ({ toFun := fun v => g.covectorPair p J (formTwo A p v)
       map_add' := by intro u v; rw [map_add,covectorPair_add_right]
       map_smul' := by intro a v; simp [PseudoRiemannianMetric.covectorPair] } :
      TangentSpace I₀ p →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hJ (i : ι) : J (b i) = PolarizedMaxwell.source ε H i := by
    unfold J maxwellCurrent PolarizedMaxwell.source
    rw [bilinearDivergence_signed D G p _ _ b ε hε hb]
    apply Finset.sum_congr rfl
    intro a _
    have h := bilinearCovariantDerivative_eqAt D (formTwo A) p (formTwo_differentiable D A p) (b a) (b a) (b i)
    rw [←h]
    rfl
  have eq (j : ι) : L (b j) = C (b j) := by
    change L (b j) = g.covectorPair p J (formTwo A p (b j))
    unfold L
    rw [bilinearDivergence_signed D G p _ _ b ε hε hb]
    have heq : (∑ a, ε a * covariantSecondFormAt D (maxwellStress g A) p (b a) (b a) (b j)) =
      ∑ a, ε a * (PolarizedMaxwell.stressRate ε F F H H a a j / 2) := by
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun x : ℝ => ε a*x) (maxwellStress_polarized D G hm A p b ε hε hb a a j)
    rw [heq]
    have hx : (∑ a, ε a * (PolarizedMaxwell.stressRate ε F F H H a a j / 2)) =
        (∑ a, ε a * PolarizedMaxwell.stressRate ε F F H H a a j) / 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hx,PolarizedMaxwell.contract_stressRate ε hε F F H H,
      PolarizedMaxwell.sourceLaw ε F F H H f f hs hs cl cl,
      covectorPair_signed G p b ε hε hb]
    simp_rw [hJ]
    change _ = ∑ i, ε i * PolarizedMaxwell.source ε H i * F j i
    ring
  have hLC : L.toLinearMap = C.toLinearMap := b.ext eq
  exact DFunLike.congr_fun hLC w

end TruthMines.Core.Geometry.Lorentzian
