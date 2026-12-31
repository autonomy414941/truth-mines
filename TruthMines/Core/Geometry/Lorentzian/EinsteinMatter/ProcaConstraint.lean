module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.FormRicciCommutator
import Mathlib.Tactic.Ring

/-! # The massive Proca constraint

The double covariant divergence of the alternating field vanishes by
its curvature commutator and the symmetry of the actual Ricci tensor.
The massive equation therefore entails the Lorenz constraint.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set FiberBundle
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking CurvatureOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
variable (g : PseudoRiemannianMetric I₀ M) (D : Conn) (hc : g.Compatible D)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀) (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U)

private theorem signed_invGram (G : LorentzianMetric I₀ M) (p : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0) :
    (ChartMetricGram.gram G.toPseudoRiemannianMetric p b)⁻¹ = Matrix.diagonal ε := by
  have e : ChartMetricGram.gram G.toPseudoRiemannianMetric p b = Matrix.diagonal ε := by
    ext i j
    rw [ChartMetricGram.gram, hb,Matrix.diagonal_apply]
  rw [e]
  apply Matrix.inv_eq_left_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j; simp [hε i]
  · simp [Matrix.diagonal_apply,hij]

/-- Normal-frame first derivative of the Maxwell current tested against a
smooth local field. The varying inverse metric has its actual first jet. -/
theorem maxwellCurrent_normal_rate (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hc : g.Compatible D)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (A : CoefficientSmoothForm E M ℝ 2)
    {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I₀ p))
    (X : ι → Fld) (hX : ∀ i, CMDiff[U] ∞ (T% (X i))) (hx : ∀ i, X i p = b i)
    (hz : ∀ i, D (X i) p = 0) (Y Z : Fld) (hY : CMDiff[U] ∞ (T% Y)) :
    MDiffAt (fun q => maxwellCurrent g D A q (Y q)) p ∧
      SpinThree.dir Z (fun q => maxwellCurrent g D A q (Y q)) p =
        ∑ i, ∑ j, (ChartMetricGram.gram g p b)⁻¹ i j *
          SpinThree.dir Z (twoFormFirstOnFields D A (X j) (X i) Y) p := by
  classical
  have dx (i : ι) : MDiffAt (T% (X i)) p :=
    ((hX i p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  obtain ⟨hne,hjet⟩ := NormalFrame.moving_frame_metric g D hc b X hx dx hz
  let B : M → Matrix ι ι ℝ := fun q i j => g.form q (X i q) (X j q)
  let R (i j : ι) : M → ℝ := fun q => (B q)⁻¹ i j
  let C (i j : ι) : M → ℝ := fun _ => (ChartMetricGram.gram g p b)⁻¹ i j
  let P (i j : ι) := twoFormFirstOnFields D A (X j) (X i) Y
  have hBp : B p = ChartMetricGram.gram g p b := by ext i j; simp [B,ChartMetricGram.gram,hx]
  have hP (i j : ι) : MDiffAt (P i j) p :=
    (((twoFormFirst_smoothOn D hs A o (X j) (X i) Y (hX j) (hX i) hY) p hp).contMDiffAt
      (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have eq : (fun q => maxwellCurrent g D A q (Y q)) =ᶠ[𝓝 p] (∑ i,∑ j, R i j * P i j) := by
    filter_upwards [hne] with q hq
    obtain ⟨bq,hq⟩ := hq
    have e : ChartMetricGram.gram g q bq = B q := by ext i j; simp [ChartMetricGram.gram,B,hq]
    rw [maxwellCurrent,bilinearDivergence_in_basis g D _ _ _ bq,e]
    simp only [Finset.sum_apply,Pi.mul_apply,R,P,twoFormFirstOnFields,hq,covariantTwoForm,
      bilinearCovariantDerivative_eqAt]
  have same (i j : ι) : ScalarFirstJet.Same I₀ p (R i j) (C i j) := by
    have h := ScalarFirstJet.Same.const_of_zero (hjet i j)
    change ScalarFirstJet.Same I₀ p (R i j) (fun _ => (B p)⁻¹ i j) at h
    rw [hBp] at h
    exact h
  have hsum : ScalarFirstJet.Same I₀ p (∑ i,∑ j, R i j * P i j) (∑ i,∑ j, C i j * P i j) :=
    ScalarFirstJet.Same.sum fun i => ScalarFirstJet.Same.sum fun j =>
      (same i j).mul (ScalarFirstJet.Same.self (hP i j))
  have htotal := (ScalarFirstJet.Same.of_eventually eq hsum.differentiable_left).trans hsum
  refine ⟨htotal.differentiable_left, ?_⟩
  unfold SpinThree.dir
  rw [htotal.derivative (Z p)]
  have dterm (i j : ι) : MDiffAt (C i j * P i j) p := mdifferentiableAt_const.mul (hP i j)
  rw [ScalarFirstJet.rate_sum _ (fun i => MDifferentiableAt.sum fun j _ => dterm i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ScalarFirstJet.rate_sum _ (dterm i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [mvfderiv_mul (show MDiffAt (C i j) p from mdifferentiableAt_const) (hP i j)]
  simp only [C,P,mvfderiv_const,ContinuousLinearMap.zero_apply,smul_zero,add_zero,zero_add,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]


/-- In a signed orthonormal frame the double curvature action on an
alternating two-form contracts to zero, by actual Ricci symmetry. -/
private theorem signed_curvature_pair_zero (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 2) (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I₀ p)) (ε : ι → ℝ)
    (hε : ∀ i, ε i * ε i = 1)
    (hb : ∀ i j, G.form p (b i) (b j) = if i=j then ε i else 0) :
    let R := curvatureTensor D hs ht p
    let F := formTwo A p
    (∑ j, ∑ i, ε j * ε i * (F (R (b j) (b i) (b i)) (b j) +
      F (b i) (R (b j) (b i) (b j)))) = 0 := by
  classical
  dsimp only
  let g := G.toPseudoRiemannianMetric
  let R := curvatureTensor D hs ht p
  let F := formTwo A p
  let Ric := ricciTensor D hs ht p
  have skew (u v w : TangentSpace I₀ p) : R u v w = -R v u w :=
    curvature_skew D (extend E u) (extend E v) (extend E w) p
  let W (j : ι) := ∑ i, ε i • R (b j) (b i) (b i)
  have wsp (j k : ι) : g.form p (W j) (b k) = Ric (b k) (b j) := by
    unfold W
    rw [map_sum]
    simp only [ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [ricciTensor_eq_signed_sum D hs ht p G hm b ε hε hb]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [skew (b j) (b i) (b i),map_neg,neg_apply,loweredRiemann_eval]
    ring
  have coord (v : TangentSpace I₀ p) (k : ι) : b.coord k v = ε k * g.form p v (b k) := by
    have e := congrArg (fun l : Module.Dual ℝ (TangentSpace I₀ p) => l v)
      ((g.musical p).apply_symm_apply (b.coord k))
    change g.form p ((g.musical p).symm (b.coord k)) v = _ at e
    rw [BelRobinson.metric_raise_coord_indexed G b ε hε hb,map_smul,ContinuousLinearMap.smul_apply,
      smul_eq_mul,g.symmetric p (b k) v] at e
    exact e.symm
  have wexp (j : ι) : W j = ∑ k, (ε k * Ric (b k) (b j)) • b k := by
    refine (b.sum_repr (W j)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro k _
    have e := coord (W j) k
    rw [wsp] at e
    exact congrArg (· • b k) e
  let S := ∑ j,∑ i, ε j * ε i * F (R (b j) (b i) (b i)) (b j)
  let P := ∑ j,∑ k, ε j * ε k * Ric (b k) (b j) * F (b k) (b j)
  have hS : S = P := by
    unfold S P
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = ε j * F (W j) (b j) := by
        unfold W
        rw [map_sum]
        simp only [ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [wexp,map_sum]
        simp only [ContinuousLinearMap.sum_apply,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,
          Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
  have hpneg : P = -P := by
    unfold P
    conv_lhs => rw [Finset.sum_comm]
    -- The inner two indices are exchanged. Ricci is symmetric and F is skew.
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [ricciTensor_symmetric D hs ht p g hm (b j) (b k),formTwo_skew A p (b j) (b k)]
    ring
  have hS0 : S = 0 := by rw [hS]; linarith only [hpneg]
  have hsecond : (∑ j,∑ i, ε j * ε i * F (b i) (R (b j) (b i) (b j))) = S := by
    rw [Finset.sum_comm]
    unfold S
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [skew (b i) (b j) (b i),map_neg,formTwo_skew A p (b j) (R (b j) (b i) (b i))]
    ring
  change (∑ j,∑ i, ε j * ε i * (F (R (b j) (b i) (b i)) (b j) +
    F (b i) (R (b j) (b i) (b j)))) = _
  simp_rw [mul_add,Finset.sum_add_distrib]
  change S + _ = 0
  rw [hsecond,hS0,zero_add]


/-- The double divergence of the actual two-form current is zero. If this
current is a scalar multiple of another smooth one-form, the conclusion
is the trace of its genuine covariant derivative, without any assumed
co-closure equation. This is the precise form needed by Proca. -/
theorem maxwellCurrent_multiple_trace_zero (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 2) (B : CoefficientSmoothForm E M ℝ 1) (μ : ℝ)
    (hEq : ∀ q, maxwellCurrent G.toPseudoRiemannianMetric D A q = μ • formOne B q)
    (p : M) :
    μ * G.toPseudoRiemannianMetric.metricTrace p (covariantOneForm D B p) = 0 := by
  classical
  let g := G.toPseudoRiemannianMetric
  obtain ⟨w,hw,_⟩ := G.index_one p
  have hne : w ≠ 0 := by intro h; rw [h,map_zero] at hw; norm_num at hw
  have hn : 0 < Module.finrank ℝ E := by
    change 0 < Module.finrank ℝ (TangentSpace I₀ p)
    letI : Nontrivial (TangentSpace I₀ p) := ⟨⟨w,0,hne⟩⟩
    exact Module.finrank_pos
  let ι := Fin (Module.finrank ℝ E)
  let i₀ : ι := ⟨0,hn⟩
  obtain ⟨b,_,hb⟩ := ObserverFrame.observer_basis_signed_indexed G i₀ (by simp [ι]) hw
  let ε : ι → ℝ := fun i => if i=i₀ then -1 else 1
  have hε (i : ι) : ε i * ε i = 1 := by by_cases h : i=i₀ <;> simp [ε,h]
  let c := chartAt E p
  have hp : p ∈ c.source := mem_chart_source E p
  have hchart : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  choose X hx hz hX using (fun i : ι => NormalFrame.exists_normal_extension D c hchart hp (b i))
  have dx (i : ι) : MDiffAt (T% (X i)) p :=
    ((hX i p hp).contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  let T (j i : ι) := SpinThree.dir (X j) (twoFormFirstOnFields D A (X i) (X i) (X j)) p
  have hrate (j : ι) :
      SpinThree.dir (X j) (fun q => maxwellCurrent g D A q (X j q)) p =
        ∑ i, ε i * T j i := by
    have h := (maxwellCurrent_normal_rate g D hm hs A c.open_source hp b X hX hx hz
      (X j) (X j) (hX j)).2
    rw [signed_invGram G p b ε hε hb] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [T]
    · intro k _ hk
      simp [Matrix.diagonal_apply,Ne.symm hk]
    · simp
  have hmrate (j : ι) :
      SpinThree.dir (X j) (fun q => maxwellCurrent g D A q (X j q)) p =
        μ * covariantOneForm D B p (b j) (b j) := by
    have eq : (fun q => maxwellCurrent g D A q (X j q)) =
        (fun _ : M => μ) * (fun q => formOne B q (X j q)) := by
      funext q; rw [hEq]; rfl
    unfold SpinThree.dir
    rw [eq,mvfderiv_mul (show MDiffAt (fun _ : M => μ) p from mdifferentiableAt_const)
      (oneForm_pair_mdifferentiable D B p (X j) (dx j))]
    have h := covariantOneForm_apply D B p (X j) (dx j) (X j p)
    rw [hz] at h
    simp only [ContinuousLinearMap.zero_apply,map_zero,sub_zero] at h
    rw [hx] at h
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      mvfderiv_const,ContinuousLinearMap.zero_apply,smul_eq_mul,mul_zero,zero_add,add_zero,hx,←h]
  let S := ∑ j, ∑ i, ε j * ε i * T j i
  have htrace : μ * g.metricTrace p (covariantOneForm D B p) = S := by
    rw [metricTrace_signed G p b ε hε hb,Finset.mul_sum]
    unfold S
    apply Finset.sum_congr rfl
    intro j _
    have h := (hmrate j).symm.trans (hrate j)
    calc
      _ = ε j * (μ * covariantOneForm D B p (b j) (b j)) := by ring
      _ = ε j * (∑ i, ε i * T j i) := congrArg (ε j * ·) h
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  let R := curvatureTensor D hs ht p
  let F := formTwo A p
  have comm (j i : ι) :
      T j i + T i j = -F (R (b j) (b i) (b i)) (b j) -
        F (b i) (R (b j) (b i) (b j)) := by
    have h := twoForm_normal_commutation D hs ht A c.open_source hp (X j) (X i) (X i) (X j)
      (hX j) (hX i) (hX i) (hX j) (hz j) (hz i) (hz i) (hz j)
    have e : twoFormFirstOnFields D A (X j) (X i) (X j) =
        -(twoFormFirstOnFields D A (X j) (X j) (X i)) := by
      funext q
      exact covariantTwoForm_skew D A q _ _ _
    rw [e] at h
    have ed : SpinThree.dir (X i) (-twoFormFirstOnFields D A (X j) (X j) (X i)) p = -T i j := by
      unfold SpinThree.dir T
      rw [mvfderiv_neg,neg_apply]
      rfl
    rw [ed] at h
    simp only [hx] at h
    change T j i - -T i j = -F (R (b j) (b i) (b i)) (b j) -
      F (b i) (R (b j) (b i) (b j)) at h
    linarith only [h]
  have z := signed_curvature_pair_zero D hs G hm ht A p b ε hε hb
  have hmain : (∑ j,∑ i, ε j * ε i * (T j i + T i j)) = 0 := by
    simp_rw [comm]
    have e : (∑ j,∑ i, ε j * ε i * (-F (R (b j) (b i) (b i)) (b j) -
      F (b i) (R (b j) (b i) (b j)))) =
      -(∑ j,∑ i, ε j * ε i * (F (R (b j) (b i) (b i)) (b j) +
        F (b i) (R (b j) (b i) (b j)))) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e]
    exact neg_eq_zero.mpr z
  have swap : (∑ j,∑ i, ε j * ε i * T i j) = S := by
    rw [Finset.sum_comm]
    unfold S
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [mul_add,Finset.sum_add_distrib] at hmain
  change S + _ = 0 at hmain
  rw [swap] at hmain
  rw [htrace]
  linarith only [hmain]

/-- The source-free massive Proca equation for a real one-form, with its
actual field strength defined by exterior differentiation; the physical
massive case has μ > 0. -/
def ProcaEquation (g : PseudoRiemannianMetric I₀ M) (D : Conn) (A : CoefficientSmoothForm E M ℝ 1) (μ : ℝ) : Prop :=
  ∀ q, maxwellCurrent g D A.exteriorDerivative q = μ • formOne A q

/-- The Lorenz transversality constraint follows from the massive field
equation; it is not an extra field hypothesis. -/
theorem proca_lorenz_constraint (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := I₀)
      (V := (TangentSpace I₀ : M → Type _)) E ∞ D.toFun U) (G : LorentzianMetric I₀ M)
    (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 1) (μ : ℝ) (hμ : μ ≠ 0)
    (hA : ProcaEquation G.toPseudoRiemannianMetric D A μ) (p : M) :
    G.toPseudoRiemannianMetric.metricTrace p (covariantOneForm D A p) = 0 :=
  (mul_eq_zero.mp (maxwellCurrent_multiple_trace_zero D hs G hm ht A.exteriorDerivative A μ hA p)).resolve_left hμ

end TruthMines.Core.Geometry.Lorentzian
