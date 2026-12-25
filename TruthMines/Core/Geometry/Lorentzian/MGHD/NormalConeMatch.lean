module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.BoundaryExtension

/-! # Normal Coordinates and Past-Cone Agreement at a Minimal Frontier Pair

Given a minimal frontier pair `(r₁, r₂)` from `exists_minimal_frontier_pair`, we
parallel-transport a future-directed Minkowski orthonormal frame along the matching
timelike geodesics `γ₁, γ₂`, compose the intrinsic Gauss-lemma exponential charts
at `r₁, r₂` with these frames, and prove that `C.map ∘ exp₁ = exp₂` identically on
the punctured closed past coordinate cone inside a small ball `ball 0 ρ₀`.
-/

@[expose] public section
set_option autoImplicit false

open Set Filter Bundle
open scoped Matrix Manifold ContDiff Topology BigOperators

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution (splitChart split_space)

noncomputable section

private lemma clm_sum_left {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →L[ℝ] W) {ι : Type*} (s : Finset ι) (g : ι → V) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s

private lemma clm_sum_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V →L[ℝ] V →L[ℝ] ℝ) {ι : Type*} (s : Finset ι) (g : ι → V) (u : V) :
    f (∑ i ∈ s, g i) u = ∑ i ∈ s, f (g i) u := by
  rw [clm_sum_left, _root_.sum_apply]


open GeodesicExponential GeodesicFlow

universe uM uX uS

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
  {a : VacuumInitialData X S}

/-- Standard basis frame equivalence mapping `single i 1 ↦ b i`. -/
private def basisFrameEquiv (b : Module.Basis (Fin 4) ℝ Vec4) : Vec4 ≃L[ℝ] Vec4 :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl (Fin 4))).toContinuousLinearEquiv

private lemma basisFrameEquiv_single (b : Module.Basis (Fin 4) ℝ Vec4) (i : Fin 4) :
    basisFrameEquiv b (EuclideanSpace.single i 1) = b i := by
  have h : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.basisFun_apply]
  change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv b (Equiv.refl (Fin 4)))
    (EuclideanSpace.single i 1) = b i
  rw [← h, Module.Basis.equiv_apply]
  simp

private lemma basisFrameEquiv_apply_sum (b : Module.Basis (Fin 4) ℝ Vec4) (y : Vec4) :
    basisFrameEquiv b y = ∑ i : Fin 4, y i • b i := by
  have hy : y = ∑ i : Fin 4, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, basisFrameEquiv_single]

/-- Compose an exponential chart `exp'` with a linear frame equivalence `L : Vec4 ≃L[ℝ] Vec4`. -/
private def framedExp {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (L : Vec4 ≃L[ℝ] Vec4) (exp' : OpenPartialHomeomorph Vec4 M) : OpenPartialHomeomorph Vec4 M :=
  L.toHomeomorph.toOpenPartialHomeomorph.trans exp'

private lemma framedExp_source {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (L : Vec4 ≃L[ℝ] Vec4) (exp' : OpenPartialHomeomorph Vec4 M) :
    (framedExp L exp').source = L ⁻¹' exp'.source := by
  ext y; simp [framedExp]

private lemma isGeodesicOn_mono {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)}
    {γ : ℝ → M} {J K : Set ℝ} (h : IsGeodesicOn D γ J) (hKJ : K ⊆ J) :
    IsGeodesicOn D γ K :=
  ⟨h.1.mono hKJ, fun c hc t ht hsrc => h.2 c hc t (hKJ ht) hsrc⟩

private lemma mfderiv_symm_inverse_eq {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (exp : OpenPartialHomeomorph Vec4 M)
    (hmax : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source)
    {y : Vec4} (hy : y ∈ exp.source) :
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y := by
  have h_l : (exp.symm : M → Vec4) ∘ (exp : Vec4 → M) =ᶠ[𝓝 y] _root_.id :=
    Filter.mem_of_superset (exp.open_source.mem_nhds hy) fun z hz => exp.left_inv hz
  have h_r : (exp : Vec4 → M) ∘ (exp.symm : M → Vec4) =ᶠ[𝓝 (exp y)] _root_.id :=
    Filter.mem_of_superset (exp.open_target.mem_nhds (exp.map_source hy)) fun z hz => exp.right_inv hz
  have hd_e := (hsm.contMDiffAt (exp.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd_s := (contMDiffAt_of_mem_maximalAtlas hmax (exp.map_source hy)).mdifferentiableAt (by simp)
  have h1 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).comp
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y) = ContinuousLinearMap.id ℝ Vec4 := by
    have := mfderiv_comp y hd_s hd_e
    rw [h_l.mfderiv_eq, mfderiv_id] at this; exact this.symm
  have h2 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y).comp
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)) = ContinuousLinearMap.id ℝ Vec4 := by
    have hd_e' : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) (exp.symm (exp y)) := by
      simpa [exp.left_inv hy] using hd_e
    have := mfderiv_comp (exp y) hd_e' hd_s
    rw [exp.left_inv hy, h_r.mfderiv_eq, mfderiv_id] at this; exact this.symm
  let eCL : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y))
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y)
    (fun v => congrArg (fun f => f v) h2)
    (fun v => congrArg (fun f => f v) h1)
  exact ContinuousLinearMap.inverse_equiv eCL

/-- Two compatible torsion-free connections share the exact same geodesic predicate. -/
private theorem isGeodesicOn_congr_conn {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : PseudoRiemannianMetric 𝓘(ℝ, Vec4) M)
    {D₁ D₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)}
    (h₁ : g.Compatible D₁) (t₁ : D₁.torsion = 0)
    (h₂ : g.Compatible D₂) (t₂ : D₂.torsion = 0)
    {γ : ℝ → M} {J : Set ℝ} (hgeo : IsGeodesicOn D₁ γ J) :
    IsGeodesicOn D₂ γ J := by
  refine ⟨hgeo.1, fun c hc t ht hsrc => ?_⟩
  have heq := g.compatible_torsionFree_unique D₁ D₂ h₁ h₂ t₁ t₂ (γ t)
    (AtlasChart.field c (chartVelocity c γ t))
    (AtlasChart.field_mdifferentiable c hc _ hsrc)
    (AtlasChart.field c (chartVelocity c γ t) (γ t))
  rw [← heq]
  exact hgeo.2 c hc t ht hsrc

/-- Construct a framed Gauss-lemma normal chart at `p` from a Minkowski orthonormal frame `b`. -/
private theorem exists_framed_gauss_chart {M : Type uM}
    [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M] [T2Space M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M)
    (DM : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (hreg : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ DM.toFun W)
    (hcomp : G.toPseudoRiemannianMetric.Compatible DM) (htor : DM.torsion = 0)
    (p : M) (b : Module.Basis (Fin 4) ℝ Vec4)
    (hb_gram : ∀ i j, G.form p (b i) (b j) = minkowskiMat i j) :
    ∃ (exp : OpenPartialHomeomorph Vec4 M) (r : ℝ),
      0 < r ∧ Metric.ball (0 : Vec4) r ⊆ exp.source ∧ exp 0 = p ∧
      exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M ∧
      ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source ∧
      ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp.symm : M → Vec4) exp.target ∧
      (∀ y ∈ exp.source,
        (∃ γ : ℝ → M, IsGeodesicOn DM γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = p ∧
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ 0 : Vec4) = basisFrameEquiv b y ∧
          γ 1 = exp y ∧ ∀ τ ∈ Icc (-1 : ℝ) 1, γ τ = exp (τ • y)) ∧
        (∀ τ ∈ Icc (-1 : ℝ) 1,
          maximalGeodesic DM hreg ⟨p, basisFrameEquiv b y⟩ τ = exp (τ • y)) ∧
        Icc (-1 : ℝ) 1 ⊆ geodesicTimeDomain DM hreg ⟨p, basisFrameEquiv b y⟩) ∧
      (∀ y ∈ exp.source, ∀ w : Fin 4 → ℝ,
        Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => y i) w =
          Matrix.toBilin' minkowskiMat (fun i => y i) w) ∧
      metricMatInChart G.toPseudoRiemannianMetric exp.symm 0 = minkowskiMat ∧
      (∀ y : Vec4,
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 y = basisFrameEquiv b y) := by
  let L := basisFrameEquiv b
  obtain ⟨D', exp', r', hcomp', htor', _, hr'_pos, hsrc', hexp0', hsm', hsmi', hder', hrad', hgauss', _, _⟩ :=
    intrinsic_gauss_lemma G.toPseudoRiemannianMetric p
  let exp := framedExp L exp'
  have hL_gram (u v : Vec4) : G.form p (L u) (L v) =
      Matrix.toBilin' minkowskiMat (fun i => u i) (fun i => v i) := by
    have hsum (w : Vec4) : L w = ∑ i : Fin 4, w i • b i := basisFrameEquiv_apply_sum b w
    let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form p
    change B (L u) (L v) = Matrix.toBilin' minkowskiMat (fun i => u i) (fun i => v i)
    rw [hsum u, hsum v, clm_sum_right, Matrix.toBilin'_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, show B (b i) (b j) = minkowskiMat i j from hb_gram i j]; ring
  have hsrc_open : IsOpen exp.source := exp.open_source
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hsrc_open 0 (by
    rw [framedExp_source]; change L 0 ∈ exp'.source; rw [map_zero, hsrc']; exact Metric.mem_ball_self hr'_pos)
  have hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source := fun y hy =>
    ((hsm'.contMDiffAt (exp'.open_source.mem_nhds hy.2)).comp y
      (L.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt
  have hsmi : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp.symm : M → Vec4) exp.target := fun q hq =>
    ((L.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).comp q
      (hsmi'.contMDiffAt (exp'.open_target.mem_nhds hq.1))).contMDiffWithinAt
  have hmax_atlas : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn exp.symm hsmi hsm
  have hmf_eq (y : Vec4) (hy : y ∈ exp.source) :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp' : Vec4 → M) (L y)).comp L.toContinuousLinearMap := by
    have hd1 := (hsm'.contMDiffAt (exp'.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (L : Vec4 → Vec4) y :=
      (L.toContinuousLinearMap.contDiff.contMDiff (n := ∞)).mdifferentiableAt (by simp)
    have hL_d : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (L : Vec4 → Vec4) y = L.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]; exact L.toContinuousLinearMap.hasFDerivAt.fderiv
    have hcomp : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ((exp' : Vec4 → M) ∘ (L : Vec4 → Vec4)) y =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp' : Vec4 → M) (L y)).comp
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (L : Vec4 → Vec4) y) :=
      mfderiv_comp (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) (I'' := 𝓘(ℝ, Vec4)) y hd1 hd2
    exact hcomp.trans (by rw [hL_d]; rfl)
  have hmf_0 (y : Vec4) : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 y = L y := by
    have h0 : (0 : Vec4) ∈ exp.source := hr_sub (Metric.mem_ball_self hr_pos)
    rw [hmf_eq 0 h0]; change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp' : Vec4 → M) (L 0) (L y) = L y
    rw [map_zero, hder']; rfl
  have hinv_eq (y : Vec4) (hy : y ∈ exp.source) :
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y :=
    mfderiv_symm_inverse_eq exp hmax_atlas hsm hy
  refine ⟨exp, r, hr_pos, hr_sub, ?_, hmax_atlas, hsm, hsmi, ?_, ?_, ?_, hmf_0⟩
  · change exp' (L 0) = p; rw [map_zero, hexp0']
  · intro y hy
    obtain ⟨γ, hgeo', hγ0, hγv, _, hγeq⟩ := hrad' (L y) hy.2
    have hgeo := isGeodesicOn_congr_conn G.toPseudoRiemannianMetric hcomp' htor' hcomp htor hgeo'
    have hmax := maximalGeodesic_maximal DM hreg ⟨p, L y⟩ isOpen_Ioo ordConnected_Ioo
      (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hgeo
      (by
        apply TotalSpace.ext hγ0
        exact heq_of_eq (by
          change (curveVelocity (I := 𝓘(ℝ, Vec4)) γ 0 : Vec4) = L y
          exact hγv))
    refine ⟨⟨γ, hgeo, hγ0, hγv, by change γ 1 = exp' (L y); exact (hγeq 1 ⟨by norm_num, le_rfl⟩).trans (by rw [one_smul]),
      fun τ hτ => by change γ τ = exp' (L (τ • y)); rw [map_smul]; exact hγeq τ hτ⟩,
      fun τ hτ => by rw [hmax.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hγeq τ hτ]; change exp' (τ • L y) = exp' (L (τ • y)); rw [map_smul],
      fun τ hτ => hmax.1 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
  · intro y hy w
    have hmat_entry (i j : Fin 4) :
        metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j =
          G.form (exp y) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single i 1))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single j 1)) := by
      change AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
      unfold AtlasChart.metricInChart; dsimp only
      change G.form (exp y) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single i 1))
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single j 1)) = _
      have h1 := hinv_eq y hy
      exact congrArg (fun F => G.form (exp y) (F (EuclideanSpace.single i 1)) (F (EuclideanSpace.single j 1))) h1
    have hvec_sum (u : Fin 4 → ℝ) :
        ∑ i : Fin 4, u i • mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single i 1) =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (WithLp.toLp 2 u) := by
      have hu : WithLp.toLp 2 u = ∑ i : Fin 4, u i • (EuclideanSpace.single i (1 : ℝ) : Vec4) := by
        ext j; simp [EuclideanSpace.single, Pi.single_apply]
      let f : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y
      change (∑ i : Fin 4, u i • f (EuclideanSpace.single i 1)) = f (WithLp.toLp 2 u)
      rw [hu, map_sum]; exact Finset.sum_congr rfl fun i _ => (f.map_smul _ _).symm
    have hquad_eq : Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => y i) w =
        G.form (exp y) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (WithLp.toLp 2 w)) := by
      let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (exp y)
      let f : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y
      have h1 : f y = ∑ i : Fin 4, y i • f (EuclideanSpace.single i 1) :=
        (hvec_sum (fun i => y i)).symm
      have h2 : f (WithLp.toLp 2 w) = ∑ j : Fin 4, w j • f (EuclideanSpace.single j 1) :=
        (hvec_sum w).symm
      change Matrix.toBilin' _ _ _ = B (f y) (f (WithLp.toLp 2 w))
      rw [h1, h2, clm_sum_right]
      simp only [Matrix.toBilin'_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, show B (f (EuclideanSpace.single i 1)) (f (EuclideanSpace.single j 1)) = metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j from (hmat_entry i j).symm]; ring
    rw [hquad_eq, hmf_eq y hy]
    have hg := hgauss' (L y) hy.2 1 (L (WithLp.toLp 2 w))
    rw [one_smul] at hg
    change G.form (exp' (L y)) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp' : Vec4 → M) (L y) (L y))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp' : Vec4 → M) (L y) (L (WithLp.toLp 2 w))) = _
    rw [hg, hL_gram y (WithLp.toLp 2 w)]
  · ext i j
    have h0 : (0 : Vec4) ∈ exp.source := hr_sub (Metric.mem_ball_self hr_pos)
    change AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm 0
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = minkowskiMat i j
    unfold AtlasChart.metricInChart; dsimp only
    change G.form (exp 0) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp 0)).inverse (EuclideanSpace.single i 1))
      ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp 0)).inverse (EuclideanSpace.single j 1)) = _
    rw [hinv_eq 0 h0]
    have h0_eq (u : Vec4) : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0) u = L u := hmf_0 u
    change G.form (exp 0) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0) (EuclideanSpace.single i 1)) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0) (EuclideanSpace.single j 1)) = minkowskiMat i j
    rw [h0_eq, h0_eq]
    have hexp0 : exp 0 = p := by change exp' (L 0) = p; rw [map_zero, hexp0']
    rw [hexp0, basisFrameEquiv_single, basisFrameEquiv_single, hb_gram]

/-- Continuity of matrix entries and inverse near `minkowskiMat`, plus future-timelike
vertical coordinate direction near `0`. -/
private theorem shrink_normal_ball {M : Type uM}
    [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G)
    (exp : OpenPartialHomeomorph Vec4 M) {r : ℝ} (hr : 0 < r)
    (hsrc : Metric.ball (0 : Vec4) r ⊆ exp.source)
    (hmax : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source)
    (hg0 : metricMatInChart G.toPseudoRiemannianMetric exp.symm 0 = minkowskiMat)
    (he0_fut : T.FutureTimelikeAt (exp 0)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 (EuclideanSpace.single 0 1))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ y ∈ Metric.ball (0 : Vec4) ρ,
        (metricMatInChart G.toPseudoRiemannianMetric exp.symm y).det ≠ 0 ∧
        (∀ i j, |metricMatInChart G.toPseudoRiemannianMetric exp.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
        (∀ i j, |(metricMatInChart G.toPseudoRiemannianMetric exp.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
        T.FutureTimelikeAt (exp y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) := by
  let gMat := metricMatInChart G.toPseudoRiemannianMetric exp.symm
  have hcont_g : ContinuousAt gMat 0 := by
    have htgt : (0 : Vec4) ∈ exp.symm.target := by
      change (0 : Vec4) ∈ exp.source; exact hsrc (Metric.mem_ball_self hr)
    have hsm_m : ContinuousAt (AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm) 0 :=
      (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric exp.symm hmax).continuousOn.continuousAt
        (exp.symm.open_target.mem_nhds htgt)
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    exact (hsm_m.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hdet0 : minkowskiMat.det = -1 := by
    rw [minkowskiMat, Matrix.det_diagonal, Fin.prod_univ_four]
    change (-1 : ℝ) * 1 * 1 * 1 = -1; norm_num
  have hmink_inv : minkowskiMat⁻¹ = minkowskiMat := by
    have hmul : minkowskiMat * minkowskiMat = 1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp only [minkowskiMat_entry, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    exact Matrix.inv_eq_right_inv hmul
  have hg0' : gMat 0 = minkowskiMat := hg0
  have hev_det : ∀ᶠ y in 𝓝 (0 : Vec4), (gMat y).det ≠ 0 := by
    have hcd := (continuous_id.matrix_det).continuousAt.comp hcont_g
    exact hcd.eventually (isOpen_ne.mem_nhds (by change (gMat 0).det ≠ 0; rw [hg0', hdet0]; norm_num))
  have hev_g : ∀ᶠ y in 𝓝 (0 : Vec4), ∀ i j : Fin 4, |gMat y i j - minkowskiMat i j| ≤ 1 / 64 := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hc := ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hcont_g
    exact (hc.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 64))).mono fun y hy => by
      have h : |gMat y i j - gMat 0 i j| < 1 / 64 :=
        Metric.mem_ball.1 hy |> fun h => by rwa [Real.dist_eq] at h
      rw [hg0'] at h; exact h.le
  have hev_inv : ∀ᶠ y in 𝓝 (0 : Vec4), ∀ i j : Fin 4, |(gMat y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64 := by
    have hci : ContinuousAt (fun y => (gMat y)⁻¹) 0 := by
      have hdet_nz : (gMat 0).det ≠ 0 := by rw [hg0', hdet0]; norm_num
      have hadj : ContinuousAt (fun y => (gMat y).adjugate) 0 :=
        continuous_id.matrix_adjugate.continuousAt.comp hcont_g
      have hdet_inv : ContinuousAt (fun y => ((gMat y).det)⁻¹) 0 :=
        (continuous_id.matrix_det.continuousAt.comp hcont_g).inv₀ hdet_nz
      have heq_fn : (fun y => (gMat y)⁻¹) = fun y => ((gMat y).det)⁻¹ • (gMat y).adjugate :=
        funext fun y => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq_fn]; exact hdet_inv.smul hadj
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    have hc := ((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hci
    exact (hc.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 64))).mono fun y hy => by
      have h : |(gMat y)⁻¹ i j - (gMat 0)⁻¹ i j| < 1 / 64 :=
        Metric.mem_ball.1 hy |> fun h => by rwa [Real.dist_eq] at h
      rw [hg0', hmink_inv] at h; exact h.le
  have hev_fut : ∀ᶠ y in 𝓝 (0 : Vec4),
      T.FutureTimelikeAt (exp y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) := by
    have h0_src : (0 : Vec4) ∈ exp.source := hsrc (Metric.mem_ball_self hr)
    have hpair_cont : ContinuousAt (fun y => G.form (exp y)
        (T.field (exp y))
        (AtlasChart.field exp.symm (EuclideanSpace.single 0 1) (exp y))) 0 := by
      have hcb : Continuous (fun y : Metric.ball (0 : Vec4) r => (exp y.1 : M)) :=
        continuousOn_iff_continuous_domRestrict.1 (hsm.continuousOn.mono hsrc)
      have hT : Continuous (fun y : Metric.ball (0 : Vec4) r =>
          TotalSpace.mk' Vec4 (exp y.1) (T.field (exp y.1))) :=
        T.continuous.comp hcb
      have hF : Continuous (fun y : Metric.ball (0 : Vec4) r =>
          TotalSpace.mk' Vec4 (exp y.1) (AtlasChart.field exp.symm (EuclideanSpace.single 0 1) (exp y.1))) :=
        continuous_iff_continuousAt.2 fun y =>
          ((AtlasChart.field_smooth exp.symm hmax (EuclideanSpace.single 0 1)
            (exp.map_source (hsrc y.2))).continuousAt.comp
            (hsm.contMDiffAt (exp.open_source.mem_nhds (hsrc y.2))).continuousAt).comp
            continuous_subtype_val.continuousAt
      have hc := G.toPseudoRiemannianMetric.continuous_pair hcb hT hF
      have hcw : ContinuousWithinAt (fun y => G.form (exp y) (T.field (exp y))
          (AtlasChart.field exp.symm (EuclideanSpace.single 0 1) (exp y))) (Metric.ball (0 : Vec4) r) 0 :=
        (continuousWithinAt_iff_continuousAt_domRestrict _ (Metric.mem_ball_self hr)).2
          (hc.continuousAt (x := (⟨0, Metric.mem_ball_self hr⟩ : Metric.ball (0 : Vec4) r)))
      exact hcw.continuousAt (Metric.ball_mem_nhds _ hr)
    have heq_on : (fun y => G.form (exp y) (T.field (exp y))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1))) =ᶠ[𝓝 (0 : Vec4)]
        fun y => G.form (exp y) (T.field (exp y))
          (AtlasChart.field exp.symm (EuclideanSpace.single 0 1) (exp y)) :=
      Filter.mem_of_superset (exp.open_source.mem_nhds h0_src) fun y hy => by
        have hinv_e := mfderiv_symm_inverse_eq exp hmax hsm hy
        have hveq : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y) (EuclideanSpace.single 0 1) =
            AtlasChart.field exp.symm (EuclideanSpace.single 0 1) (exp y) := by
          change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y) (EuclideanSpace.single 0 1) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single 0 1)
          rw [hinv_e]; rfl
        exact congrArg (G.form (exp y) (T.field (exp y))) hveq
    have hpair_lt : ∀ᶠ y in 𝓝 (0 : Vec4), G.form (exp y) (T.field (exp y))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) < 0 :=
      (hpair_cont.congr heq_on.symm).eventually (Iio_mem_nhds he0_fut.2)
    have hnorm_lt : ∀ᶠ y in 𝓝 (0 : Vec4), gMat y 0 0 < 0 :=
      hev_g.mono fun y hy => by
        have h := (abs_le.1 (hy 0 0)).2; simp [minkowskiMat] at h; linarith
    refine Filter.Eventually.mono (Filter.inter_mem (exp.open_source.mem_nhds h0_src)
      (Filter.inter_mem hnorm_lt hpair_lt)) fun y ⟨hy, hgn, hgp⟩ => ⟨?_, hgp⟩
    have hinv_e := mfderiv_symm_inverse_eq exp hmax hsm hy
    change gMat y 0 0 < 0 at hgn
    have heq : gMat y 0 0 = G.form (exp y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)) := by
      change AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm y
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = _
      unfold AtlasChart.metricInChart; dsimp only
      have hveq : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single 0 1) =
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y) (EuclideanSpace.single 0 1) := by
        rw [hinv_e]; rfl
      change G.form (exp y) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single 0 1))
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp y)).inverse (EuclideanSpace.single 0 1)) = _
      rw [hveq]
    exact heq ▸ hgn
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hev_det (Filter.inter_mem hev_g (Filter.inter_mem hev_inv hev_fut)))
  refine ⟨min ρ₀ r, lt_min hρ₀_pos hr, min_le_right _ _, fun y hy => ?_⟩
  have h := hρ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hy)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Radial past-causal vectors inside a framed Gauss-lemma ball lie in `J⁻(exp 0) \ {exp 0}`. -/
private theorem exp_mem_causalPast_of_pastCone {M : Type uM}
    [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M] [T2Space M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G)
    (exp : OpenPartialHomeomorph Vec4 M) {ρ : ℝ} (hρ : 0 < ρ)
    (hsrc : Metric.ball (0 : Vec4) ρ ⊆ exp.source)
    (hsm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp : Vec4 → M) exp.source)
    (hgauss : ∀ y ∈ exp.source, ∀ w : Fin 4 → ℝ,
      Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm y) (fun i => y i) w =
        Matrix.toBilin' minkowskiMat (fun i => y i) w)
    (hmax : exp.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hfut0 : ∀ y ∈ Metric.ball (0 : Vec4) ρ,
      T.FutureTimelikeAt (exp y)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) y (EuclideanSpace.single 0 1)))
    (hg0 : metricMatInChart G.toPseudoRiemannianMetric exp.symm 0 = minkowskiMat)
    {y : Vec4} (hy : y ∈ Metric.ball (0 : Vec4) ρ)
    (hpast : y 0 ≤ -‖(splitChart y).2‖) (hne : y ≠ 0) :
    T.Causal (exp y) (exp 0) ∧ exp y ≠ exp 0 := by
  refine ⟨?_, fun heq => hne (exp.injOn (hsrc hy) (hsrc (Metric.mem_ball_self hρ)) heq)⟩
  let γ : ℝ → M := fun τ => exp ((1 - τ) • y)
  have hmem (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : (1 - τ) • y ∈ Metric.ball (0 : Vec4) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2])]
    have hy' : ‖y‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    calc (1 - τ) * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith [hτ.1]) (norm_nonneg y)
      _ = ‖y‖ := one_mul _
      _ < ρ := hy'
  have hγ_sm : ∀ τ ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ τ := fun τ hτ =>
    (hsm.contMDiffAt (exp.open_source.mem_nhds (hsrc (hmem τ hτ)))).comp τ
      (((contDiff_const.sub contDiff_id).smul contDiff_const).contMDiff.contMDiffAt)
  have hvel (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      curveVelocity (I := 𝓘(ℝ, Vec4)) γ τ =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) ((1 - τ) • y) (-y) := by
    have hd_e := (hsm.contMDiffAt (exp.open_source.mem_nhds (hsrc (hmem τ hτ)))).mdifferentiableAt (by simp)
    have hd_l : HasDerivAt (fun s : ℝ => (1 - s) • y) (-y) τ := by
      simpa using ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id τ)).smul_const y
    have hcomp := mfderiv_comp_apply τ hd_e hd_l.differentiableAt.mdifferentiableAt (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((exp : Vec4 → M) ∘ (fun s : ℝ => (1 - s) • y)) τ (1 : ℝ) = _
    rw [hcomp]
    have hd_lv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun s : ℝ => (1 - s) • y) τ (1 : ℝ) = -y := by
      rw [mfderiv_eq_fderiv, hd_l.hasFDerivAt.fderiv]
      exact one_smul ℝ (-y)
    exact congrArg (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) ((1 - τ) • y)) hd_lv
  have hinv_e (z : Vec4) (hz : z ∈ exp.source) :
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z)).inverse =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z := by
    have h_l : (exp.symm : M → Vec4) ∘ (exp : Vec4 → M) =ᶠ[𝓝 z] _root_.id :=
      Filter.mem_of_superset (exp.open_source.mem_nhds hz) fun u hu => exp.left_inv hu
    have h_r : (exp : Vec4 → M) ∘ (exp.symm : M → Vec4) =ᶠ[𝓝 (exp z)] _root_.id :=
      Filter.mem_of_superset (exp.open_target.mem_nhds (exp.map_source hz)) fun u hu => exp.right_inv hu
    have hd_e := (hsm.contMDiffAt (exp.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hd_s := (contMDiffAt_of_mem_maximalAtlas hmax (exp.map_source hz)).mdifferentiableAt (by simp)
    have h1 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z)).comp
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z) = ContinuousLinearMap.id ℝ Vec4 := by
      have := mfderiv_comp z hd_s hd_e; rw [h_l.mfderiv_eq, mfderiv_id] at this; exact this.symm
    have h2 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z).comp
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z)) = ContinuousLinearMap.id ℝ Vec4 := by
      have hd_e' : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) (exp.symm (exp z)) := by
        simpa [exp.left_inv hz] using hd_e
      have := mfderiv_comp (exp z) hd_e' hd_s; rw [exp.left_inv hz, h_r.mfderiv_eq, mfderiv_id] at this; exact this.symm
    let eCL : Vec4 ≃L[ℝ] Vec4 := ContinuousLinearEquiv.equivOfInverse
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z)
      (fun v => congrArg (fun f => f v) h2)
      (fun v => congrArg (fun f => f v) h1)
    exact ContinuousLinearMap.inverse_equiv eCL
  have hfc (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      G.FutureCausalAt (T.field (γ τ)) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ τ) := by
    rw [hvel τ hτ]
    let z := (1 - τ) • y
    have hz : z ∈ Metric.ball (0 : Vec4) ρ := hmem τ hτ
    have hquad_y (v : Vec4) :
        G.form (exp z) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z v)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y)) =
        -Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => v i) := by
      by_cases hs : 1 - τ = 0
      · have hz0 : z = 0 := by dsimp [z]; rw [hs, zero_smul]
        rw [hz0]
        have h0_eq (u w : Vec4) :
            G.form (exp 0) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 u)
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 w) =
            Matrix.toBilin' minkowskiMat (fun i => u i) (fun i => w i) := by
          have h0 : (0 : Vec4) ∈ exp.source := hsrc (Metric.mem_ball_self hρ)
          have hsum (a : Vec4) : a = ∑ i : Fin 4, a i • EuclideanSpace.single i (1 : ℝ) := by
            ext j; simp [EuclideanSpace.single, Pi.single_apply]
          let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (exp 0)
          let f : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0
          change B (f u) (f w) = Matrix.toBilin' minkowskiMat (fun i => u i) (fun i => w i)
          conv_lhs => rw [hsum u, hsum w]
          rw [clm_sum_left f, clm_sum_left f, clm_sum_right B]
          simp only [Matrix.toBilin'_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]
          have hentry (i j : Fin 4) :
              G.form (exp 0) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 (EuclideanSpace.single i 1))
                (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 (EuclideanSpace.single j 1)) =
              minkowskiMat i j := by
            have hg0' : AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm 0
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
                G.form (exp 0) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 (EuclideanSpace.single i 1))
                  (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) 0 (EuclideanSpace.single j 1)) := by
              unfold AtlasChart.metricInChart; dsimp only
              change G.form (exp 0) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp 0)).inverse (EuclideanSpace.single i 1))
                ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp 0)).inverse (EuclideanSpace.single j 1)) = _
              rw [hinv_e 0 h0]; rfl
            rw [← hg0']
            exact congrFun (congrFun hg0 i) j
          rw [show B (f (EuclideanSpace.single i 1)) (f (EuclideanSpace.single j 1)) = minkowskiMat i j from hentry i j]; ring
        rw [h0_eq v (-y)]
        simp only [Matrix.toBilin'_apply, PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        have hs : minkowskiMat j i = minkowskiMat i j := by
          simp only [minkowskiMat_entry]; split_ifs with h1 h2 h3 <;> subst_vars <;> simp_all
        rw [hs]; ring
      · have hs_pos : 0 < 1 - τ := lt_of_le_of_ne (by linarith [hτ.2]) (Ne.symm hs)
        have hz_eq : -y = (-(1 - τ)⁻¹) • z := by
          dsimp [z]; rw [smul_smul, show -(1 - τ)⁻¹ * (1 - τ) = -1 from by field_simp [hs_pos.ne'], neg_one_smul]
        have hsum (a : Vec4) : a = ∑ i : Fin 4, a i • EuclideanSpace.single i (1 : ℝ) := by
          ext j; simp [EuclideanSpace.single, Pi.single_apply]
        have hmat_z : G.form (exp z) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z z)
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z v) =
            Matrix.toBilin' minkowskiMat (fun i => z i) (fun i => v i) := by
          have hg := hgauss z (hsrc hz) (fun i => v i)
          rw [← hg]
          let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (exp z)
          let f : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z
          have hvec (a : Vec4) : f a = ∑ i : Fin 4, a i • f (EuclideanSpace.single i 1) := by
            conv_lhs => rw [hsum a]
            rw [clm_sum_left f]; exact Finset.sum_congr rfl fun i _ => map_smul f _ _
          change B (f z) (f v) = Matrix.toBilin' (metricMatInChart G.toPseudoRiemannianMetric exp.symm z) (fun i => z i) (fun i => v i)
          rw [hvec z, hvec v, clm_sum_right B]
          simp only [Matrix.toBilin'_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul]
          have he : B (f (EuclideanSpace.single i 1)) (f (EuclideanSpace.single j 1)) =
              metricMatInChart G.toPseudoRiemannianMetric exp.symm z i j := by
            change G.form (exp z) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single i 1))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single j 1)) =
              AtlasChart.metricInChart G.toPseudoRiemannianMetric exp.symm z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
            unfold AtlasChart.metricInChart; dsimp only
            have hve (k : Fin 4) : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z)).inverse (EuclideanSpace.single k 1) =
                mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single k 1) := by
              rw [hinv_e z (hsrc hz)]; rfl
            have h1 := congrArg (fun u => G.form (exp z) u ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp z)).inverse (EuclideanSpace.single j 1))) (hve i)
            have h2 := congrArg (fun v => G.form (exp z) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single i 1)) v) (hve j)
            exact (h1.trans h2).symm
          rw [he]; ring
        let fz : Vec4 →L[ℝ] Vec4 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z
        let Bz : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form (exp z)
        have hsm_fz : fz ((-(1 - τ)⁻¹) • z) = (-(1 - τ)⁻¹) • fz z := map_smul fz _ _
        rw [hz_eq]
        change Bz (fz v) (fz ((-(1 - τ)⁻¹) • z)) = _
        rw [hsm_fz, map_smul (Bz (fz v)), smul_eq_mul, show Bz (fz v) (fz z) = Bz (fz z) (fz v) from G.symmetric (exp z) (fz v) (fz z), show Bz (fz z) (fz v) = Matrix.toBilin' minkowskiMat (fun i => z i) (fun i => v i) from hmat_z]
        simp only [Matrix.toBilin'_apply, z, PiLp.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hs_pos.ne']
    have hnorm_le : G.form (exp z) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y)) ≤ 0 := by
      rw [hquad_y (-y)]
      have hsq : Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => (-y) i) =
          (y 0) ^ 2 - ‖(splitChart y).2‖ ^ 2 := by
        simp only [Matrix.toBilin'_apply, Fin.sum_univ_four, minkowskiMat_entry, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, split_space,
          PiLp.neg_apply, Fin.isValue, ite_true, ite_false, Fin.reduceEq]
        change _ = y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
        ring
      rw [hsq]
      have hy0_neg : y 0 < 0 := by
        by_contra h; push Not at h
        have hs0 : ‖(splitChart y).2‖ = 0 := le_antisymm (by linarith [norm_nonneg ((splitChart y).2)]) (norm_nonneg _)
        have hy00 : y 0 = 0 := le_antisymm (by linarith) h
        apply hne; ext i; cases i using Fin.cases with
        | zero => exact hy00
        | succ j =>
          have hsp : (splitChart y).2 = 0 := norm_eq_zero.1 hs0
          exact congrFun (congrArg WithLp.ofLp hsp) j
      nlinarith [norm_nonneg ((splitChart y).2)]
    have hpair_e0 : G.form (exp z)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single 0 1))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y)) < 0 := by
      rw [hquad_y (EuclideanSpace.single 0 1)]
      have : Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i) =
          -(y 0) := by
        simp [Matrix.toBilin'_apply, Fin.sum_univ_four, minkowskiMat, EuclideanSpace.single]
      rw [this]
      have hy0_neg : y 0 < 0 := by
        by_contra h; push Not at h
        have hs0 : ‖(splitChart y).2‖ = 0 := le_antisymm (by linarith [norm_nonneg ((splitChart y).2)]) (norm_nonneg _)
        have hy00 : y 0 = 0 := le_antisymm (by linarith) h
        apply hne; ext i; cases i using Fin.cases with
        | zero => exact hy00
        | succ j => exact congrFun (congrArg WithLp.ofLp (norm_eq_zero.1 hs0)) j
      linarith
    have hne_v : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y) ≠ 0 := fun hv => by
      rw [hv, map_zero] at hpair_e0; exact lt_irrefl 0 hpair_e0
    have hft_e0 := hfut0 z hz
    -- Opposite-cone check via inner product with the future timelike vector `mfderiv exp z e₀`
    have hpair_T : G.form (exp z) (T.field (exp z))
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y)) < 0 := by
      let w := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (-y)
      let e0 := mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) z (EuclideanSpace.single 0 1)
      by_contra hge; push Not at hge
      have hneg_pos : G.form (exp z) (T.field (exp z)) (-w) ≤ 0 := by
        rw [map_neg]; linarith
      have hneg_lt : G.form (exp z) (T.field (exp z)) (-w) < 0 := by
        refine lt_of_le_of_ne hneg_pos fun heq0 => ?_
        have hpos_perp := ObserverFrame.positive_perpendicular G (T.timelike (exp z))
          (fun h0 => hne_v (neg_eq_zero.1 h0)) heq0
        have hneg_quad : G.form (exp z) (-w) (-w) = G.form (exp z) w w := by simp [map_neg]
        rw [hneg_quad] at hpos_perp
        linarith
      have hfc_neg : G.FutureCausalAt (T.field (exp z)) (-w) :=
        ⟨by
          have : G.form (exp z) (-w) (-w) = G.form (exp z) w w := by simp [map_neg]
          rw [this]; exact hnorm_le, hneg_lt.le⟩
      have hlt_e0 := G.pair_neg_of_future (T.timelike (exp z)) hft_e0.1 hft_e0.2 hfc_neg (fun h0 => hne_v (neg_eq_zero.1 h0))
      have hneg_p : G.form (exp z) e0 (-w) = -G.form (exp z) e0 w := map_neg _ _
      rw [hneg_p] at hlt_e0; linarith
    exact ⟨hnorm_le, hpair_T.le⟩
  have hnz : ∀ τ ∈ Icc (0 : ℝ) 1, curveVelocity (I := 𝓘(ℝ, Vec4)) γ τ ≠ 0 := fun τ hτ h0 => by
    rw [hvel τ hτ] at h0
    have hinv_e := mfderiv_symm_inverse_eq exp hmax hsm (hsrc (hmem τ hτ))
    have h1 := congrArg (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y))) h0
    rw [map_zero, ← hinv_e] at h1
    have h2 : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y)) =
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y))) := rfl
    have h3 : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y)))
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y))).inverse (-y)) = -y := by
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) (I'' := 𝓘(ℝ, Vec4)) ((1 - τ) • y)
        ((contMDiffAt_of_mem_maximalAtlas hmax (exp.map_source (hsrc (hmem τ hτ)))).mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (exp.open_source.mem_nhds (hsrc (hmem τ hτ)))).mdifferentiableAt (by simp))
      have hev : (exp.symm ∘ (exp : Vec4 → M)) =ᶠ[𝓝 ((1 - τ) • y)] id :=
        Filter.mem_of_superset (exp.open_source.mem_nhds (hsrc (hmem τ hτ))) fun z hz => exp.left_inv hz
      have hid : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) exp.symm (exp ((1 - τ) • y))).comp
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp : Vec4 → M) ((1 - τ) • y)) = ContinuousLinearMap.id ℝ Vec4 := by
        rw [← hcomp, hev.mfderiv_eq]; exact mfderiv_id
      rw [hinv_e]; exact congrArg (fun L => L (-y)) hid
    exact hne (neg_eq_zero.1 (h3.symm.trans h1))
  exact Relation.ReflTransGen.single ⟨⟨0, 1, zero_lt_one, γ, by simp [γ], by simp [γ], fun τ hτ => (hγ_sm τ hτ).contMDiffWithinAt⟩, fun τ hτ => ⟨hfc τ hτ, hnz τ hτ⟩⟩

section NormalChartsMatch

/-- In a Whitehead convex normal neighborhood around `r₁`, the initial chart velocity of the
Whitehead segment from `cw r₁` to `cw (exp₁ y)` equals `mfderiv cw r₁ (L₁ y)`. -/
private lemma whitehead_vel_eq_radial
    {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M] [T2Space M]
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (hreg₁ : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ DM₁.toFun W)
    {r₁ : M} {b₁ : Module.Basis (Fin 4) ℝ Vec4}
    {exp₁ : OpenPartialHomeomorph Vec4 M} {ρ₀ rw_ : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hball₁_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₁.source)
    (hexp₁_0 : exp₁ 0 = r₁)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → M) exp₁.source)
    (hmf₁_0 : ∀ y : Vec4, mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → M) 0 y = basisFrameEquiv b₁ y)
    (hrad₁ : ∀ y ∈ exp₁.source,
      (∃ γ : ℝ → M, IsGeodesicOn DM₁ γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = r₁ ∧
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ 0 : Vec4) = basisFrameEquiv b₁ y ∧
        γ 1 = exp₁ y ∧ ∀ τ ∈ Icc (-1 : ℝ) 1, γ τ = exp₁ (τ • y)) ∧
      (∀ τ ∈ Icc (-1 : ℝ) 1, maximalGeodesic DM₁ hreg₁ ⟨r₁, basisFrameEquiv b₁ y⟩ τ = exp₁ (τ • y)) ∧
      Icc (-1 : ℝ) 1 ⊆ geodesicTimeDomain DM₁ hreg₁ ⟨r₁, basisFrameEquiv b₁ y⟩)
    {cw : OpenPartialHomeomorph M Vec4}
    (hcw_atlas : cw ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    (hr₁_cw : r₁ ∈ cw.source) (hrw_pos : 0 < rw_)
    (hBw_sub : Metric.ball (cw r₁) rw_ ⊆ cw.target)
    (Fw : ConvexNormalFamily DM₁ cw (Metric.ball (cw r₁) rw_))
    (hball₁_W : exp₁ '' Metric.ball (0 : Vec4) ρ₀ ⊆ cw.symm '' Metric.ball (cw r₁) rw_)
    (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀) :
    (Fw.endpoints.symm (cw r₁, cw (exp₁ y))).2 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y) := by
  let Bw : Set Vec4 := Metric.ball (cw r₁) rw_
  let q : M := exp₁ y
  let xq : Vec4 := cw q
  have hxq_B : xq ∈ Bw := by
    obtain ⟨z, hz, hzq⟩ := hball₁_W (mem_image_of_mem _ hy)
    have hzq' : cw.symm z = q := hzq
    change cw q ∈ Bw; rw [← hzq', cw.right_inv (hBw_sub hz)]; exact hz
  have hxr₁_B : cw r₁ ∈ Bw := Metric.mem_ball_self hrw_pos
  have hq_cw : q ∈ cw.source := by
    obtain ⟨z, hz, hzq⟩ := hball₁_W (mem_image_of_mem _ hy)
    have hzq' : cw.symm z = q := hzq
    rw [← hzq']; exact cw.map_target (hBw_sub hz)
  have hseg := Fw.segment (cw r₁) hxr₁_B xq hxq_B
  obtain ⟨⟨γy, hgy_geo, hgy_0, _, hgy_1, hgy_eq⟩, _, _⟩ := hrad₁ y (hball₁_src hy)
  have huni := hseg.2.2.2.2.2 (-2) 2 (by norm_num) (by norm_num) γy
    hgy_geo (by rw [hgy_0, cw.left_inv hr₁_cw]) (by rw [hgy_1]; exact (cw.left_inv hq_cw).symm)
    (fun τ hτ => by
      rw [hgy_eq τ ⟨by linarith [hτ.1], hτ.2⟩]
      have hmem : τ • y ∈ Metric.ball (0 : Vec4) ρ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hτ.1]
        have : ‖y‖ < ρ₀ := by simpa [Metric.mem_ball, dist_zero_right] using hy
        exact (mul_le_of_le_one_left (norm_nonneg y) hτ.2).trans_lt this
      obtain ⟨z, hz, hzq⟩ := hball₁_W (mem_image_of_mem _ hmem)
      have hzq' : cw.symm z = exp₁ (τ • y) := hzq
      exact ⟨by rw [← hzq']; exact cw.map_target (hBw_sub hz),
             by rw [← hzq', cw.right_inv (hBw_sub hz)]; exact hz⟩)
  have hcv_is_deriv (α : ℝ → M) (hα : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) α 0)
      (hα0 : α 0 ∈ cw.source) : HasDerivAt (cw ∘ α) (chartVelocity cw α 0) 0 := by
    have hd_c := (contMDiffAt_of_mem_maximalAtlas hcw_atlas hα0).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply (0 : ℝ) hd_c hα (1 : ℝ)
    have hd_comp : DifferentiableAt ℝ (cw ∘ α) 0 := (hd_c.comp (0 : ℝ) hα).differentiableAt
    have heq : deriv (cw ∘ α) 0 = chartVelocity cw α 0 := by
      change fderiv ℝ (cw ∘ α) 0 (1 : ℝ) = mvfderiv 𝓘(ℝ, Vec4) cw (α 0) (curveVelocity α 0)
      have hm : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (cw ∘ α) 0 (1 : ℝ) = fderiv ℝ (cw ∘ α) 0 (1 : ℝ) := by
        rw [mfderiv_eq_fderiv]; rfl
      rw [← hm]; exact hcomp
    exact heq ▸ hd_comp.hasDerivAt
  have hcv_eq : chartVelocity cw (fun τ => exp₁ (τ • y)) 0 =
      chartVelocity cw (fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq)))) 0 := by
    have hev_γ : (fun τ => exp₁ (τ • y)) =ᶠ[𝓝 (0 : ℝ)] γy :=
      Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos) fun τ hτ =>
        (hgy_eq τ ⟨hτ.1.le, hτ.2.le⟩).symm
    have hdγy := (hgy_geo.1.contMDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2))).mdifferentiableAt (by simp)
    have hd₁ : HasDerivAt (cw ∘ γy) (chartVelocity cw γy 0) 0 :=
      hcv_is_deriv γy hdγy (hgy_0.symm ▸ hr₁_cw)
    have hseg0 : cw.symm (Fw.interpolation (0, (cw r₁, xq))) ∈ cw.source := by
      change (fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq)))) 0 ∈ cw.source
      rw [hseg.2.1]; exact cw.map_target (hBw_sub hxr₁_B)
    have hd₂ : HasDerivAt (cw ∘ fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq))))
        (chartVelocity cw (fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq)))) 0) 0 :=
      hcv_is_deriv (fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq))))
        ((hseg.1.1.contMDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2))).mdifferentiableAt (by simp))
        hseg0
    have h0eq : γy 0 = exp₁ ((0 : ℝ) • y) := hgy_eq 0 ⟨by norm_num, zero_le_one⟩
    have hveq : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun τ => exp₁ (τ • y)) 0 = curveVelocity γy 0 :=
      congrArg (fun L => L (1 : ℝ)) (hev_γ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec4)))
    have hcveq : chartVelocity cw (fun τ => exp₁ (τ • y)) 0 = chartVelocity cw γy 0 := by
      change mvfderiv 𝓘(ℝ, Vec4) cw (exp₁ ((0 : ℝ) • y)) (curveVelocity (fun τ => exp₁ (τ • y)) 0) =
        mvfderiv 𝓘(ℝ, Vec4) cw (γy 0) (curveVelocity γy 0)
      rw [← h0eq, hveq]
    rw [hcveq]
    have hd₂' : HasDerivWithinAt (cw ∘ γy)
        (chartVelocity cw (fun τ => cw.symm (Fw.interpolation (τ, (cw r₁, xq)))) 0) (Icc 0 1) 0 :=
      (hd₂.hasDerivWithinAt (s := Icc 0 1)).congr
        (fun τ hτ => congrArg cw (huni hτ))
        (congrArg cw (huni ⟨le_rfl, zero_le_one⟩))
    exact ((hd₁.hasDerivWithinAt (s := Icc 0 1)).derivWithin (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩)).symm.trans (hd₂'.derivWithin (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩))
  rw [← hseg.2.2.2.1, ← hcv_eq]
  have hd_cw := (contMDiffAt_of_mem_maximalAtlas hcw_atlas hr₁_cw).mdifferentiableAt (by simp)
  have hd_e1 := (hsm₁.contMDiffAt (exp₁.open_source.mem_nhds (hball₁_src (Metric.mem_ball_self hρ₀_pos)))).mdifferentiableAt (by simp)
  have hd_l : HasDerivAt (fun τ : ℝ => τ • y) y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have hd_cw' : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (exp₁ ((0 : ℝ) • y)) := by rwa [zero_smul, hexp₁_0]
  have hd_e1' : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → M) ((0 : ℝ) • y) := by rwa [zero_smul]
  have hd_lin : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun τ : ℝ => τ • y) 0 :=
    hd_l.differentiableAt.mdifferentiableAt
  have hd_rad : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((exp₁ : Vec4 → M) ∘ fun τ : ℝ => τ • y) 0 :=
    hd_e1'.comp (0 : ℝ) hd_lin
  have hcomp := mfderiv_comp_apply (0 : ℝ) hd_cw' hd_rad (1 : ℝ)
  have hcv_def : chartVelocity cw (fun τ => exp₁ (τ • y)) 0 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw : M → Vec4) (exp₁ ((0 : ℝ) • y))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((exp₁ : Vec4 → M) ∘ fun τ : ℝ => τ • y) 0 (1 : ℝ)) := rfl
  rw [hcv_def]
  have h2 := mfderiv_comp_apply (0 : ℝ) hd_e1' hd_lin (1 : ℝ)
  rw [h2]
  have hly : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun τ : ℝ => τ • y) 0 (1 : ℝ) = y := by
    rw [mfderiv_eq_fderiv, hd_l.hasFDerivAt.fderiv]
    change (1 : ℝ) • y = y
    exact one_smul ℝ y
  rw [hly, zero_smul, hmf₁_0 y]
  exact (by rintro _ _ rfl; rfl : ∀ {p₁ p₂ : M}, p₁ = p₂ → mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₁ (basisFrameEquiv b₁ y) = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₂ (basisFrameEquiv b₁ y)) hexp₁_0

/-- Four tangent vectors with Minkowski Gram matrix are linearly independent. -/
private lemma linearIndependent_of_minkowski_gram {M : Type uM}
    [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (p : M) (e : Fin 4 → Vec4)
    (hg : ∀ i j : Fin 4, G.form p (e i) (e j) = minkowskiMat i j) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form p
  have hp : B (∑ i : Fin 4, c i • e i) (e j) = 0 := by rw [hc, map_zero]; rfl
  rw [clm_sum_right B] at hp
  simp_rw [map_smul, _root_.smul_apply, smul_eq_mul, show ∀ i, B (e i) (e j) = minkowskiMat i j from fun i => hg i j] at hp
  have hdiag : ∑ i : Fin 4, c i * minkowskiMat i j = c j * minkowskiMat j j := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij; simp [minkowskiMat_entry, hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hdiag] at hp
  have hnz : minkowskiMat j j ≠ 0 := by fin_cases j <;> norm_num [minkowskiMat_entry]
  exact (mul_eq_zero.1 hp).resolve_right hnz

/-- Continuity of a smooth Lorentzian metric pairing along convergent tangent-bundle sequences. -/
private lemma metric_form_tendsto {M : Type uM}
    [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M)
    {ps : ℕ → M} {p : M} {us vs : (n : ℕ) → TangentSpace 𝓘(ℝ, Vec4) (ps n)}
    {u v : TangentSpace 𝓘(ℝ, Vec4) p}
    (hps : Tendsto ps atTop (𝓝 p))
    (hus : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (ps n) (us n)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) p u)))
    (hvs : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (ps n) (vs n)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) p v))) :
    Tendsto (fun n => G.form (ps n) (us n) (vs n)) atTop (𝓝 (G.form p u v)) := by
  let ch := chartAt Vec4 p
  have hch_m : ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas Vec4 p)
  have hp_ch : p ∈ ch.source := mem_chart_source Vec4 p
  have hps_ch : ∀ᶠ n in atTop, ps n ∈ ch.source := hps.eventually (ch.open_source.mem_nhds hp_ch)
  have hch_inv_sm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (ch.symm : Vec4 → M) ch.target :=
    fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas hch_m hz).contMDiffWithinAt
  have hcw_eq_ch (q : M) (hq : q ∈ ch.source) (a b : TangentSpace 𝓘(ℝ, Vec4) q) :
      G.form q a b =
        AtlasChart.metricInChart G.toPseudoRiemannianMetric ch (ch q)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q a)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q b) := by
    unfold AtlasChart.metricInChart; dsimp only
    have hinv : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ch.symm (ch q))).inverse =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (ch.symm : Vec4 → M) (ch q) :=
      mfderiv_symm_inverse_eq ch.symm (by simpa using hch_m) hch_inv_sm (ch.map_source hq)
    have hcl_gen : ∀ (x₀ : M) (hx₀ : x₀ ∈ ch.source) (y₀ : Vec4) (_ : ch x₀ = y₀) (w : TangentSpace 𝓘(ℝ, Vec4) x₀),
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (ch.symm : Vec4 → M) y₀
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch x₀ w) =
        tangentSpaceCast 𝓘(ℝ, Vec4) x₀ (ch.symm y₀) w := by
      rintro x₀ hx₀ _ rfl w
      have h1 := mfderiv_comp_apply x₀
        ((contMDiffAt_symm_of_mem_maximalAtlas hch_m (ch.map_source hx₀)).mdifferentiableAt (by simp))
        ((contMDiffAt_of_mem_maximalAtlas hch_m hx₀).mdifferentiableAt (by simp)) w
      have hev : ((ch.symm : Vec4 → M) ∘ (ch : M → Vec4)) =ᶠ[𝓝 x₀] _root_.id :=
        Filter.mem_of_superset (ch.open_source.mem_nhds hx₀) fun _ h => ch.left_inv h
      have hmf := congrArg (fun L => L w)
        (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) hev)
      have h2 := h1.symm.trans hmf
      change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (ch.symm : Vec4 → M) (ch x₀)
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch x₀ w) = tangentSpaceCast 𝓘(ℝ, Vec4) x₀ (ch.symm (ch x₀)) w
      exact h2.trans (by simp [mfderiv_id])
    have hcast_g : ∀ (a₁ a₂ : M) (hab : a₁ = a₂) (x₁ y₁ : TangentSpace 𝓘(ℝ, Vec4) a₁),
        G.form a₁ x₁ y₁ =
          G.form a₂ (tangentSpaceCast 𝓘(ℝ, Vec4) a₁ a₂ x₁) (tangentSpaceCast 𝓘(ℝ, Vec4) a₁ a₂ y₁) := by
      rintro _ _ rfl _ _; rfl
    change G.form q a b =
      G.form (ch.symm (ch q))
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ch.symm (ch q))).inverse (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q a))
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ch.symm (ch q))).inverse (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q b))
    rw [hinv]
    have ha' := hcl_gen q hq (ch q) rfl a
    have hb' := hcl_gen q hq (ch q) rfl b
    exact (hcast_g q (ch.symm (ch q)) (ch.left_inv hq).symm a b).trans (by
      have harg : ∀ (x₁ y₁ x₂ y₂ : TangentSpace 𝓘(ℝ, Vec4) (ch.symm (ch q))), x₁ = x₂ → y₁ = y₂ →
          G.form (ch.symm (ch q)) x₁ y₁ = G.form (ch.symm (ch q)) x₂ y₂ := by
        rintro _ _ _ _ rfl rfl; rfl
      exact harg _ _ _ _ ha'.symm hb'.symm)
  have hsum_v (a : Vec4) : a = ∑ i : Fin 4, a i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  have hexpand (x a b : Vec4) :
      AtlasChart.metricInChart G.toPseudoRiemannianMetric ch x a b =
        ∑ i : Fin 4, ∑ j : Fin 4, a i * b j *
          AtlasChart.metricInChart G.toPseudoRiemannianMetric ch x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    let Bx : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := AtlasChart.metricInChart G.toPseudoRiemannianMetric ch x
    change Bx a b = _
    conv_lhs => rw [hsum_v a, hsum_v b]
    rw [clm_sum_right Bx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  have htm_u : Tendsto (fun n => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (us n) : Vec4)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p u : Vec4)) := by
    have hsm := (contMDiffAt_of_mem_maximalAtlas hch_m hp_ch).contMDiffAt_tangentMap
      (X := TotalSpace.mk' Vec4 p u) (m := ∞) (by simp)
    exact (continuous_snd.continuousAt.tendsto).comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec4)).continuous.continuousAt.comp hsm.continuousAt).tendsto.comp hus)
  have htm_v : Tendsto (fun n => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (vs n) : Vec4)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p v : Vec4)) := by
    have hsm := (contMDiffAt_of_mem_maximalAtlas hch_m hp_ch).contMDiffAt_tangentMap
      (X := TotalSpace.mk' Vec4 p v) (m := ∞) (by simp)
    exact (continuous_snd.continuousAt.tendsto).comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec4)).continuous.continuousAt.comp hsm.continuousAt).tendsto.comp hvs)
  have hpair_eq (q : M) (hq : q ∈ ch.source) (i j : Fin 4) :
      G.pairField (AtlasChart.field ch (EuclideanSpace.single i 1))
        (AtlasChart.field ch (EuclideanSpace.single j 1)) q =
      AtlasChart.metricInChart G.toPseudoRiemannianMetric ch (ch q)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    change G.form q (AtlasChart.field ch (EuclideanSpace.single i 1) q)
        (AtlasChart.field ch (EuclideanSpace.single j 1) q) = _
    rw [hcw_eq_ch q hq]
    have hfv (w : Vec4) : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q (AtlasChart.field ch w q) = w := by
      have hq' : ch.symm (ch q) ∈ ch.source := ch.map_target (ch.map_source hq)
      have h1 := mfderiv_comp_apply (ch q)
        ((contMDiffAt_of_mem_maximalAtlas hch_m hq').mdifferentiableAt (by simp))
        ((contMDiffAt_symm_of_mem_maximalAtlas hch_m (ch.map_source hq)).mdifferentiableAt (by simp)) w
      have hev : (ch : M → Vec4) ∘ ch.symm =ᶠ[𝓝 (ch q)] _root_.id :=
        Filter.mem_of_superset (ch.open_target.mem_nhds (ch.map_source hq)) fun _ h => ch.right_inv h
      have hmf := congrArg (fun L => L w)
        (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) hev)
      have hcast : ∀ {a b : M}, a = b →
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch a (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch.symm (ch q) w) =
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch b (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch.symm (ch q) w) := by
        rintro _ _ rfl; rfl
      have hinv : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ch.symm (ch q))).inverse =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (ch.symm : Vec4 → M) (ch q) :=
        mfderiv_symm_inverse_eq ch.symm (by simpa using hch_m) hch_inv_sm (ch.map_source hq)
      have hfl : AtlasChart.field ch w q = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch.symm (ch q) w := by
        change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q).inverse w = _
        have hc : ∀ {a b : M}, a = b → (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch a).inverse w =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch b).inverse w := by rintro _ _ rfl; rfl
        rw [hc (ch.left_inv hq).symm, hinv]; rfl
      rw [hfl]
      have htr : ∀ (y₁ y₂ : Vec4), y₁ = y₂ → (tangentSpaceCast 𝓘(ℝ, Vec4) y₁ y₂ w : Vec4) = w := by
        rintro _ _ rfl; rfl
      have hres : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch q (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch.symm (ch q) w) =
          tangentSpaceCast 𝓘(ℝ, Vec4) (ch q) (ch (ch.symm (ch q))) w :=
        (hcast (ch.left_inv hq).symm).trans (h1.symm.trans (hmf.trans (by simp [mfderiv_id])))
      exact hres.trans (htr (ch q) (ch (ch.symm (ch q))) (ch.right_inv (ch.map_source hq)).symm)
    rw [hfv, hfv]
  have hlim_rhs : Tendsto (fun n =>
      ∑ i : Fin 4, ∑ j : Fin 4,
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (us n) : Vec4).ofLp i *
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (vs n) : Vec4).ofLp j *
        AtlasChart.metricInChart G.toPseudoRiemannianMetric ch (ch (ps n))
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      atTop (𝓝 (∑ i : Fin 4, ∑ j : Fin 4,
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p u : Vec4).ofLp i *
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p v : Vec4).ofLp j *
        AtlasChart.metricInChart G.toPseudoRiemannianMetric ch (ch p)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => by
      have ha : Tendsto (fun n => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (us n) : Vec4).ofLp i) atTop
          (𝓝 ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p u : Vec4).ofLp i)) :=
        (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp htm_u
      have hb : Tendsto (fun n => (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (vs n) : Vec4).ofLp j) atTop
          (𝓝 ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p v : Vec4).ofLp j)) :=
        (EuclideanSpace.proj j).continuous.continuousAt.tendsto.comp htm_v
      have hmc := AtlasChart.metricField_smooth G.toPseudoRiemannianMetric ch hch_m hp_ch
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have hc0 := hmc.continuousAt.tendsto.comp hps
      rw [hpair_eq p hp_ch i j] at hc0
      have hc := hc0.congr' (hps_ch.mono fun n hn => hpair_eq (ps n) hn i j)
      exact (ha.mul hb).mul hc
  have hlim_p := hexpand (ch p) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p u : Vec4) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch p v : Vec4)
  rw [← hlim_p, ← hcw_eq_ch p hp_ch] at hlim_rhs
  refine hlim_rhs.congr' (hps_ch.mono fun n hn => ?_)
  have hn_e := hexpand (ch (ps n)) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (us n) : Vec4)
    (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ch (ps n) (vs n) : Vec4)
  exact hn_e.symm.trans (hcw_eq_ch (ps n) hn (us n) (vs n)).symm

omit [Nonempty S] in
/-- A past-directed timelike geodesic segment starting in the chronological past of `r₁`
and staying inside `I⁺(Σ₁)` lies completely inside `C.map.source`. -/
private lemma reversed_geodesic_mem_source
    {a : VacuumInitialData X S} {D₁ D₂ : GHDevelopment a Vec4} (C : CommonSubdev D₁ D₂)
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₁.M → Type _))
    (hreg₁ : ∀ W : Set D₁.M, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ DM₁.toFun W)
    (hcomp₁ : D₁.metric.Compatible DM₁)
    {r₁ p : D₁.M} {w E0 : Vec4} {σ : ℝ → D₁.M}
    (hgeo : IsGeodesicOn DM₁ σ (Ioo (-2 : ℝ) 2))
    (hσ_0 : σ 0 = p)
    (hσ_vel0 : (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0 : Vec4) = w)
    (hws_neg : D₁.metric.form p w w < 0)
    (hws_past : 0 < D₁.metric.form p w E0)
    (hE0_fut : D₁.orient.FutureTimelikeAt p E0)
    (hchr_pr : D₁.orient.Chronological p r₁)
    (hσ_in_fut : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ D₁.orient.causalFuture (range D₁.marking.map))
    (hpast_sub : ∀ q ∈ D₁.orient.causalFuture (range D₁.marking.map),
      D₁.orient.Causal q r₁ → q ≠ r₁ → q ∈ C.map.source) :
    ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ C.map.source := by
  let : T2Space D₁.M := D₁.t2
  let Bp : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form p
  have hrev_ft0 : D₁.orient.FutureTimelikeAt p (-w) := by
    have hBp_neg_l (v₁ v₂ : Vec4) : Bp (-v₁) v₂ = -(Bp v₁ v₂) := by
      rw [map_neg, _root_.neg_apply]
    have hBp_neg_r (v₁ v₂ : Vec4) : Bp v₁ (-v₂) = -(Bp v₁ v₂) := map_neg (Bp v₁) v₂
    refine ⟨by change Bp (-w) (-w) < 0; rw [hBp_neg_l, hBp_neg_r, neg_neg]; exact hws_neg, ?_⟩
    change Bp (D₁.orient.field p) (-w) < 0
    have hsym : Bp E0 w = Bp w E0 := D₁.metric.symmetric p _ _
    have hws_past' : 0 < Bp w E0 := hws_past
    have hneg_lt : Bp E0 (-w) < 0 := by rw [hBp_neg_r, hsym]; linarith
    by_contra hge; push Not at hge
    have hfc_p : D₁.metric.FutureCausalAt (D₁.orient.field p) w :=
      ⟨hws_neg.le, by
        change Bp (D₁.orient.field p) w ≤ 0
        change 0 ≤ Bp (D₁.orient.field p) (-w) at hge
        have hneg_f : Bp (D₁.orient.field p) (-w) = -(Bp (D₁.orient.field p) w) :=
          map_neg (Bp (D₁.orient.field p)) w
        rw [hneg_f] at hge; linarith⟩
    have hpair : Bp E0 w ≤ 0 :=
      D₁.metric.future_pair_nonpos (D₁.orient.timelike p) ⟨hE0_fut.1.le, hE0_fut.2.le⟩ hfc_p
    linarith [hws_past', hsym, hpair]
  let σneg : ℝ → D₁.M := σ ∘ fun s => (-1 : ℝ) * s + 0
  have hgeo_sneg : IsGeodesicOn DM₁ σneg (Ioo (-2 : ℝ) 2) := by
    have hmaps : MapsTo (fun s : ℝ => (-1 : ℝ) * s + 0) (Ioo (-2 : ℝ) 2) (Ioo (-2 : ℝ) 2) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    convert hgeo.affine_comp isOpen_Ioo isOpen_Ioo (-1) 0 hmaps
  have hinit_sneg : tangentLift (E := Vec4) σneg 0 = ⟨p, -w⟩ := by
    have h0 : σneg 0 = p := by dsimp [σneg]; rw [show (-1 : ℝ) * 0 + 0 = 0 from by ring]; exact hσ_0
    have hv : curveVelocity (I := 𝓘(ℝ, Vec4)) σneg 0 = -w := by
      have hd := (hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (-1 : ℝ) * 0 + 0 ∈ Ioo (-2 : ℝ) 2))).mdifferentiableAt (by simp)
      have h := curveVelocity_affine_comp (a := -1) (b := 0) (t := 0) hd
      rw [show (-1 : ℝ) * 0 + 0 = 0 from by ring] at h
      have h' : curveVelocity (I := 𝓘(ℝ, Vec4)) σneg 0 = (-1 : ℝ) • curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0 := h
      rw [h', neg_one_smul, hσ_vel0]; rfl
    exact TotalSpace.ext h0 (heq_of_eq hv)
  have hmax_neg := maximalGeodesic_maximal DM₁ hreg₁ ⟨p, -w⟩ isOpen_Ioo ordConnected_Ioo
    (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hgeo_sneg hinit_sneg
  have hft_neg := GeodesicFlow.geodesic_future_timelike DM₁ hreg₁ D₁.orient hcomp₁ ⟨p, -w⟩ hrev_ft0
  have hσ_rev_fut : ∀ τ ∈ Icc (0 : ℝ) 1,
      D₁.orient.FutureTimelikeAt (σ (1 - τ)) (curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => σ (1 - s)) τ) := by
    intro τ hτ
    have hmem_s : τ - 1 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hft := hft_neg.2 (τ - 1) (hmax_neg.1 hmem_s)
    have heq_on (s : ℝ) (hs : s - 1 ∈ Ioo (-2 : ℝ) 2) :
        σ (1 - s) = maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (s - 1) := by
      have heq : maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (s - 1) = σneg (s - 1) := hmax_neg.2 hs
      rw [heq]; exact congrArg σ (by ring)
    have hev : (fun s => σ (1 - s)) =ᶠ[𝓝 τ] (fun s => maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (s - 1)) :=
      Filter.mem_of_superset ((continuous_sub_right (1 : ℝ)).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem_s))
        fun s hs => heq_on s hs
    have hvel_eq : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => σ (1 - s)) τ =
        curveVelocity (I := 𝓘(ℝ, Vec4)) (maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩) (τ - 1) := by
      have h1 : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => σ (1 - s)) τ =
          curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (s - 1)) τ :=
        congrArg (fun L => L (1 : ℝ)) (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Vec4)) hev)
      have harg : (1 : ℝ) * τ + (-1 : ℝ) = τ - 1 := by ring
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩) ((1 : ℝ) * τ + (-1 : ℝ)) := by
        rw [harg]
        exact ((maximalGeodesic_spec DM₁ hreg₁ ⟨p, -w⟩).1.1.contMDiffAt
          ((geodesicTimeDomain_open DM₁ hreg₁ ⟨p, -w⟩).mem_nhds (hmax_neg.1 hmem_s))).mdifferentiableAt (by simp)
      have h2 := curveVelocity_affine_comp (a := 1) (b := -1) (t := τ) hd
      rw [harg, one_smul] at h2
      have hfun : (maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ ∘ fun s : ℝ => (1 : ℝ) * s + (-1 : ℝ)) =
          (fun s => maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (s - 1)) := funext fun s => by
            dsimp only [Function.comp_apply]; congr 1; ring
      rw [h1, ← hfun]; exact h2
    have hpt : σ (1 - τ) = maximalGeodesic DM₁ hreg₁ ⟨p, -w⟩ (τ - 1) := heq_on τ hmem_s
    rw [hvel_eq]; exact hpt ▸ hft
  intro τ hτ
  have hσ_rev_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ (fun r : ℝ => σ (1 - r)) (Ioo (-1 : ℝ) 3) :=
    fun r hr => ((hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds
      (show 1 - r ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [hr.2], by linarith [hr.1]⟩))).comp r
      ((contDiff_const.sub contDiff_id).contMDiff.contMDiffAt)).contMDiffWithinAt
  have hcau_p : D₁.orient.Causal (σ τ) p := by
    by_cases hτ0 : τ = 0
    · rw [hτ0, hσ_0]; exact Relation.ReflTransGen.refl
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    refine Relation.ReflTransGen.single ⟨⟨0, τ, hτ_pos, fun s => σ (τ - s), by simp, by simp [hσ_0], ?_⟩, ?_⟩
    · intro s hs
      exact ((hgeo.1.contMDiffAt (isOpen_Ioo.mem_nhds
        (show τ - s ∈ Ioo (-2 : ℝ) 2 from ⟨by linarith [hs.2, hτ.1], by linarith [hs.1, hτ.2]⟩))).comp s
        ((contDiff_const.sub contDiff_id).contMDiff.contMDiffAt)).contMDiffWithinAt
    · intro s hs
      dsimp only at hs ⊢
      have hs' : s + (1 - τ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hτ.2], by linarith [hs.2, hτ.2]⟩
      have hf := hσ_rev_fut (s + (1 - τ)) hs'
      have harg : (1 : ℝ) * s + (1 - τ) = s + (1 - τ) := by rw [one_mul]
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun r : ℝ => σ (1 - r)) ((1 : ℝ) * s + (1 - τ)) := by
        rw [harg]
        exact (hσ_rev_sm.contMDiffAt (isOpen_Ioo.mem_nhds
          (show s + (1 - τ) ∈ Ioo (-1 : ℝ) 3 from ⟨by linarith [hs'.1], by linarith [hs'.2]⟩))).mdifferentiableAt (by simp)
      have hveq : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (τ - r)) s =
          curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (1 - r)) (s + (1 - τ)) := by
        have hfun : ((fun r : ℝ => σ (1 - r)) ∘ fun r : ℝ => (1 : ℝ) * r + (1 - τ)) =
            (fun r : ℝ => σ (τ - r)) := funext fun r => congrArg σ (by ring)
        have h := curveVelocity_affine_comp (a := 1) (b := 1 - τ) (t := s) hd
        have hL : curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (τ - r)) s =
            curveVelocity (I := 𝓘(ℝ, Vec4)) ((fun r : ℝ => σ (1 - r)) ∘ fun r : ℝ => (1 : ℝ) * r + (1 - τ)) s :=
          congrArg (fun f => curveVelocity (I := 𝓘(ℝ, Vec4)) f s) hfun.symm
        have hR : (1 : ℝ) • curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (1 - r)) ((1 : ℝ) * s + (1 - τ)) =
            curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (1 - r)) (s + (1 - τ)) := by
          rw [one_smul, harg]
        exact hL.trans (h.trans hR)
      have hpt : σ (τ - s) = σ (1 - (s + (1 - τ))) := congrArg σ (by ring)
      have hft_cast : ∀ {p₁ p₂ : D₁.M} (v₁ : TangentSpace 𝓘(ℝ, Vec4) p₁) (v₂ : TangentSpace 𝓘(ℝ, Vec4) p₂),
          p₁ = p₂ → HEq v₁ v₂ → D₁.orient.FutureTimelikeAt p₂ v₂ → D₁.orient.FutureTimelikeAt p₁ v₁ := by
        rintro _ _ _ _ rfl h h'; cases eq_of_heq h; exact h'
      have hf' := hft_cast _ _ hpt (heq_of_eq hveq) hf
      refine ⟨⟨hf'.1.le, hf'.2.le⟩, fun h0 => ?_⟩
      let B0 : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form (σ (τ - s))
      let v0 : Vec4 := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun r => σ (τ - r)) s
      have hlt : B0 v0 v0 < 0 := hf'.1
      have hv0 : v0 = 0 := h0
      rw [hv0, map_zero] at hlt
      exact lt_irrefl 0 hlt
  have hchr_r : D₁.orient.Chronological (σ τ) r₁ := hcau_p.trans_chronological hchr_pr
  have hne_r : σ τ ≠ r₁ := fun heq => by
    rw [heq] at hchr_r
    exact GeodesicExponential.stronglyCausal_chronological_ne D₁.stronglyCausal hchr_r rfl
  exact hpast_sub (σ τ) (hσ_in_fut τ hτ) hchr_r.causal hne_r

omit [Nonempty S] in
/-- Match two framed normal charts on the strict open past cone via Whitehead convex normal
geodesics approached along a common timelike geodesic reaching `(r₁, r₂)`. -/
private lemma match_strict_past_cone
    {a : VacuumInitialData X S} {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4} (C : CommonSubdev D₁ D₂)
    (DM₁ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₁.M → Type _))
    (DM₂ : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _))
    (hreg₁ : ∀ W : Set D₁.M, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ DM₁.toFun W)
    (hreg₂ : ∀ W : Set D₂.M, IsOpen W → ContMDiffCovariantDerivativeOn Vec4 ∞ DM₂.toFun W)
    (hcomp₁ : D₁.metric.Compatible DM₁) (htor₁ : DM₁.torsion = 0)
    (hcomp₂ : D₂.metric.Compatible DM₂) (htor₂ : DM₂.torsion = 0)
    {r₁ : D₁.M} {r₂ : D₂.M} {tstar ηt ηs r₀ ρ₀ rw_ : ℝ}
    {u₁ : TangentBundle 𝓘(ℝ, Vec4) D₁.M}
    {γ₁ : ℝ → D₁.M} {γ₂ : ℝ → D₂.M}
    (_hγ₁_def : γ₁ = maximalGeodesic DM₁ hreg₁ u₁)
    (hIopen₁ : Ioo (-ηt) (tstar + ηt) ⊆ geodesicTimeDomain DM₁ hreg₁ u₁)
    (htstar_pos : 0 < tstar)
    (ht_I : tstar ∈ Ioo (-ηt) (tstar + ηt))
    (hγ₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ₁ (Ioo (-ηt) (tstar + ηt)))
    (hγ₂_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ₂ (Ioo (-ηt) (tstar + ηt)))
    (hγ₁_t : γ₁ tstar = r₁) (hγ₂_t : γ₂ tstar = r₂)
    (hIsub_I : Ioo (-ηs) tstar ⊆ Ioo (-ηt) (tstar + ηt))
    (hγ_eq_sub : EqOn (↑C.map ∘ γ₁) γ₂ (Ioo (-ηs) tstar))
    (hpast_sub : ∀ q ∈ D₁.orient.causalFuture (range D₁.marking.map),
      D₁.orient.Causal q r₁ → q ≠ r₁ → q ∈ C.map.source)
    {E₁ : ℝ → Fin 4 → Vec4} {E₂ : ℝ → Fin 4 → Vec4}
    (hE₁_par : ∀ i : Fin 4, IsParallelOn DM₁ γ₁ (fun t => E₁ t i) (Ioo (-ηt) (tstar + ηt)))
    (hE₂_par : ∀ i : Fin 4, IsParallelOn DM₂ γ₂ (fun t => E₂ t i) (Ioo (-ηt) (tstar + ηt)))
    (hE₁_match : ∀ i : Fin 4, ∀ t ∈ Ioo (-ηs) tstar,
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (γ₁ t) (E₁ t i) = E₂ t i)
    (hE₁_gram : ∀ t ∈ Ioo (-ηt) (tstar + ηt), ∀ i j : Fin 4,
      D₁.metric.form (γ₁ t) (E₁ t i) (E₁ t j) = minkowskiMat i j)
    (_hE₁_vel : ∀ t ∈ Ioo (-ηt) (tstar + ηt), E₁ t 0 = curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t)
    (hu₁_fut : D₁.orient.FutureTimelikeAt u₁.1 u₁.2)
    (hE₁_fut : ∀ t ∈ Ioo (-ηt) (tstar + ηt), D₁.orient.FutureTimelikeAt (γ₁ t) (E₁ t 0))
    {b₁ : Module.Basis (Fin 4) ℝ Vec4} {b₂ : Module.Basis (Fin 4) ℝ Vec4}
    (hb₁_eq : ∀ i : Fin 4, b₁ i = E₁ tstar i)
    (hb₂_eq : ∀ i : Fin 4, b₂ i = E₂ tstar i)
    (hb₁_gram : ∀ i j : Fin 4, D₁.metric.form r₁ (b₁ i) (b₁ j) = minkowskiMat i j)
    {exp₁ : OpenPartialHomeomorph Vec4 D₁.M} {exp₂ : OpenPartialHomeomorph Vec4 D₂.M}
    (hρ₀_pos : 0 < ρ₀)
    (hball₁_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₁.source)
    (hball₂_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₂.source)
    (hexp₁_0 : exp₁ 0 = r₁)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hmf₁_0 : ∀ y : Vec4, mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) 0 y = basisFrameEquiv b₁ y)
    (hrad₁ : ∀ y ∈ exp₁.source,
      (∃ γ : ℝ → D₁.M, IsGeodesicOn DM₁ γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = r₁ ∧
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ 0 : Vec4) = basisFrameEquiv b₁ y ∧
        γ 1 = exp₁ y ∧ ∀ τ ∈ Icc (-1 : ℝ) 1, γ τ = exp₁ (τ • y)) ∧
      (∀ τ ∈ Icc (-1 : ℝ) 1, maximalGeodesic DM₁ hreg₁ ⟨r₁, basisFrameEquiv b₁ y⟩ τ = exp₁ (τ • y)) ∧
      Icc (-1 : ℝ) 1 ⊆ geodesicTimeDomain DM₁ hreg₁ ⟨r₁, basisFrameEquiv b₁ y⟩)
    (hrad₂ : ∀ y ∈ exp₂.source,
      (∃ γ : ℝ → D₂.M, IsGeodesicOn DM₂ γ (Ioo (-2 : ℝ) 2) ∧ γ 0 = r₂ ∧
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ 0 : Vec4) = basisFrameEquiv b₂ y ∧
        γ 1 = exp₂ y ∧ ∀ τ ∈ Icc (-1 : ℝ) 1, γ τ = exp₂ (τ • y)) ∧
      (∀ τ ∈ Icc (-1 : ℝ) 1, maximalGeodesic DM₂ hreg₂ ⟨r₂, basisFrameEquiv b₂ y⟩ τ = exp₂ (τ • y)) ∧
      Icc (-1 : ℝ) 1 ⊆ geodesicTimeDomain DM₂ hreg₂ ⟨r₂, basisFrameEquiv b₂ y⟩)
    {cw : OpenPartialHomeomorph D₁.M Vec4}
    (hcw_atlas : cw ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M)
    (hr₁_cw : r₁ ∈ cw.source) (hrw_pos : 0 < rw_)
    (hBw_sub : Metric.ball (cw r₁) rw_ ⊆ cw.target)
    (hW_sub : cw.symm '' Metric.ball (cw r₁) rw_ ⊆ D₁.orient.chronologicalFuture (range D₁.marking.map) ∩ exp₁.target)
    (Fw : ConvexNormalFamily DM₁ cw (Metric.ball (cw r₁) rw_))
    (hball₁_W : exp₁ '' Metric.ball (0 : Vec4) ρ₀ ⊆ cw.symm '' Metric.ball (cw r₁) rw_)
    (hr₀_pos : 0 < r₀) (hr₀_ρ : r₀ ≤ ρ₀ / 2) (hr₀_ηs : r₀ ≤ ηs / 2)
    (hγ₁_exp : ∀ s ∈ Icc (0 : ℝ) r₀, γ₁ (tstar - s) = exp₁ ((-s) • EuclideanSpace.single 0 1))
    (hcone_src : ∀ y ∈ Metric.ball (0 : Vec4) ρ₀, y 0 ≤ -‖(splitChart y).2‖ → y ≠ 0 → exp₁ y ∈ C.map.source)
    (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀)
    (hstrict : y 0 < -‖(splitChart y).2‖) : C.map (exp₁ y) = exp₂ y := by
  let Bw : Set Vec4 := Metric.ball (cw r₁) rw_
  let Ww : Set D₁.M := cw.symm '' Bw
  let : T2Space D₁.M := D₁.t2
  let : T2Space D₂.M := D₂.t2
  have hne : y ≠ 0 := by
    intro h0
    have hsp : (splitChart (0 : Vec4)).2 = 0 := by ext i; rfl
    rw [h0, hsp, norm_zero] at hstrict
    simp at hstrict
  have hy_src : exp₁ y ∈ C.map.source := hcone_src y hy hstrict.le hne
  let q : D₁.M := exp₁ y
  let xq : Vec4 := cw q
  have hxq_B : xq ∈ Bw := by
    obtain ⟨z, hz, hzq⟩ := hball₁_W (mem_image_of_mem _ hy)
    have hzq' : cw.symm z = q := hzq
    change cw q ∈ Bw; rw [← hzq', cw.right_inv (hBw_sub hz)]; exact hz
  have hxr₁_B : cw r₁ ∈ Bw := Metric.mem_ball_self hrw_pos
  have hv0_eq : (Fw.endpoints.symm (cw r₁, xq)).2 =
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y) :=
    whitehead_vel_eq_radial DM₁ hreg₁ hρ₀_pos hball₁_src hexp₁_0 hsm₁ hmf₁_0 hrad₁
      hcw_atlas hr₁_cw hrw_pos hBw_sub Fw hball₁_W y hy
  -- Sequence `s_n ↓ 0` in `(0, r₀)`.
  let sn (n : ℕ) : ℝ := r₀ / (n + 2 : ℝ)
  have hsn_pos (n : ℕ) : 0 < sn n := by positivity
  have hsn_le (n : ℕ) : sn n ≤ r₀ := div_le_self hr₀_pos.le (by linarith : (1 : ℝ) ≤ n + 2)
  have hsn_lim : Tendsto sn atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [sn, div_eq_mul_inv] using this.const_mul r₀
  let ps (n : ℕ) : D₁.M := γ₁ (tstar - sn n)
  have hps_W (n : ℕ) : ps n ∈ Ww := by
    have hmem : (-sn n) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ Metric.ball (0 : Vec4) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonpos (by linarith [hsn_pos n]),
        PiLp.norm_single, norm_one, mul_one]
      linarith [hsn_le n, hr₀_ρ]
    change γ₁ (tstar - sn n) ∈ Ww
    rw [hγ₁_exp (sn n) ⟨(hsn_pos n).le, hsn_le n⟩]
    exact hball₁_W (mem_image_of_mem _ hmem)
  have hps_B (n : ℕ) : cw (ps n) ∈ Bw := by
    obtain ⟨z, hz, hzq⟩ := hps_W n
    rw [← hzq, cw.right_inv (hBw_sub hz)]; exact hz
  have hps_lim : Tendsto ps atTop (𝓝 r₁) := by
    have ht : Tendsto (fun n => tstar - sn n) atTop (𝓝 tstar) := by
      simpa using tendsto_const_nhds.sub hsn_lim
    have hc := hγ₁_sm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht_I)
    change Tendsto (fun n => γ₁ (tstar - sn n)) atTop (𝓝 r₁); rw [← hγ₁_t]; exact hc.tendsto.comp ht
  let vs (n : ℕ) : Vec4 := (Fw.endpoints.symm (cw (ps n), xq)).2
  have hvs_lim : Tendsto vs atTop (𝓝 (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y))) := by
    rw [← hv0_eq]
    have hcw_lim : Tendsto (fun n => (cw (ps n), xq)) atTop (𝓝 (cw r₁, xq)) :=
      (((contMDiffAt_of_mem_maximalAtlas hcw_atlas hr₁_cw).continuousAt.tendsto).comp hps_lim).prodMk_nhds tendsto_const_nhds
    have htgt : (cw r₁, xq) ∈ Fw.endpoints.target := by
      rw [Fw.target_eq]; exact ⟨hxr₁_B, hxq_B⟩
    have hinv_cont : ContinuousAt Fw.endpoints.symm (cw r₁, xq) :=
      (Fw.smooth_inverse.contDiffAt (Fw.endpoints.open_target.mem_nhds htgt)).continuousAt
    exact (continuous_snd.continuousAt.comp hinv_cont).tendsto.comp hcw_lim
  let ws (n : ℕ) : Vec4 := (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n)).inverse (vs n)
  -- Minkowski dual coordinates `αs n j` of `ws n` in the parallel frame `E₁ (tstar - sn n)`.
  let αs (n : ℕ) (j : Fin 4) : ℝ := minkowskiMat j j * D₁.metric.form (ps n) (ws n) (E₁ (tstar - sn n) j)
  have hts_Isub (n : ℕ) : tstar - sn n ∈ Ioo (-ηs) tstar :=
    ⟨by have h1 : sn n ≤ r₀ := hsn_le n; have h2 : r₀ ≤ ηs / 2 := hr₀_ηs; linarith [htstar_pos, hr₀_pos], by have h2 : 0 < sn n := hsn_pos n; linarith⟩
  have hts_I (n : ℕ) : tstar - sn n ∈ Ioo (-ηt) (tstar + ηt) := hIsub_I (hts_Isub n)
  have hα_sum (n : ℕ) : ∑ j : Fin 4, αs n j • E₁ (tstar - sn n) j = ws n := by
    let b_n := basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_of_minkowski_gram D₁.metric (ps n) (fun i => E₁ (tstar - sn n) i) (hE₁_gram (tstar - sn n) (hts_I n)))
      (by simp)
    have hrepr (j : Fin 4) : b_n.repr (ws n) j = αs n j := by
      have hsum_eq := b_n.sum_repr (ws n)
      let Bn : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form (ps n)
      have hp := congrArg (fun v => Bn v (E₁ (tstar - sn n) j)) hsum_eq
      rw [clm_sum_right Bn] at hp
      have hb_eq : ∀ i, b_n i = E₁ (tstar - sn n) i := fun i => by simp [b_n]
      have hBg : ∀ i, Bn (E₁ (tstar - sn n) i) (E₁ (tstar - sn n) j) = minkowskiMat i j :=
        fun i => hE₁_gram (tstar - sn n) (hts_I n) i j
      simp_rw [map_smul, _root_.smul_apply, smul_eq_mul, hb_eq, hBg] at hp
      rw [Finset.sum_eq_single j] at hp
      · change (b_n.repr (ws n)) j = minkowskiMat j j * Bn (ws n) (E₁ (tstar - sn n) j)
        rw [← hp]; fin_cases j <;> norm_num [minkowskiMat_entry]
      · intro i _ hij; rw [minkowskiMat_entry, ite_eq_right hij, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hs := b_n.sum_repr (ws n)
    simp_rw [hrepr, show ∀ i, b_n i = E₁ (tstar - sn n) i from fun i => by simp [b_n]] at hs
    exact hs
  have ht_lim : Tendsto (fun n => tstar - sn n) atTop (𝓝 tstar) := by simpa using tendsto_const_nhds.sub hsn_lim
  have hE₁_tb (j : Fin 4) : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (ps n) (E₁ (tstar - sn n) j)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₁ (b₁ j))) := by
    have h := ((hE₁_par j).1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht_I)).tendsto.comp ht_lim
    change Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₁ (tstar - sn n)) (E₁ (tstar - sn n) j)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₁ (b₁ j)))
    rw [hb₁_eq j]; rw [← hγ₁_t]; exact h
  have hE₂_tb (j : Fin 4) : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (E₂ (tstar - sn n) j)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (b₂ j))) := by
    have h := ((hE₂_par j).1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht_I)).tendsto.comp ht_lim
    rw [hb₂_eq j]; rw [← hγ₂_t]; exact h
  have hcw_sym_sm : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (cw.symm : Vec4 → D₁.M) cw.target :=
    fun z hz => (contMDiffAt_symm_of_mem_maximalAtlas hcw_atlas hz).contMDiffWithinAt
  have hcw_sym_inv (q : D₁.M) (hq : q ∈ cw.source) :
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw q).inverse =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (cw q) := by
    have h := mfderiv_symm_inverse_eq cw.symm (by simpa using hcw_atlas) hcw_sym_sm (cw.map_source hq)
    have h' : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (cw.symm (cw q))).inverse =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (cw q) := h
    have hcast : ∀ {p₁ p₂ : D₁.M}, p₁ = p₂ →
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₁).inverse =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (cw q) →
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₂).inverse =
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (cw q) := by
      rintro _ _ rfl hx; exact hx
    exact hcast (cw.left_inv hq) h'
  have hws_tb : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (ps n) (ws n)) atTop
      (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₁ (basisFrameEquiv b₁ y))) := by
    have hws_eq (n : ℕ) : TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (ps n) (ws n) =
        tangentMap 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (cw (ps n)) (vs n)) := by
      have hp_src : ps n ∈ cw.source := by obtain ⟨z, hz, hzq⟩ := hps_W n; rw [← hzq]; exact cw.map_target (hBw_sub hz)
      exact TotalSpace.ext (cw.left_inv hp_src).symm (heq_of_eq (congrArg (fun L => L (vs n)) (hcw_sym_inv (ps n) hp_src)))
    have htm_cont : ContinuousAt (tangentMap 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M))
        (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (cw r₁) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y))) :=
      ((contMDiffAt_symm_of_mem_maximalAtlas hcw_atlas (cw.map_source hr₁_cw)).contMDiffAt_tangentMap (m := ∞) (by simp)).continuousAt
    have hpair_lim : Tendsto (fun n => TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (cw (ps n)) (vs n)) atTop
        (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (cw r₁) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y)))) :=
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec4)).symm.continuous.continuousAt.tendsto).comp
        ((((contMDiffAt_of_mem_maximalAtlas hcw_atlas hr₁_cw).continuousAt.tendsto).comp hps_lim).prodMk_nhds hvs_lim)
    have hlim_eq : tangentMap 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M)
        (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (cw r₁) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y))) =
        TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₁ (basisFrameEquiv b₁ y) := by
      have hd_c := (contMDiffAt_of_mem_maximalAtlas hcw_atlas hr₁_cw).mdifferentiableAt (by simp)
      have hd_s := (contMDiffAt_symm_of_mem_maximalAtlas hcw_atlas (cw.map_source hr₁_cw)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp_apply r₁ hd_s hd_c (basisFrameEquiv b₁ y)
      have hev_id : ((cw.symm : Vec4 → D₁.M) ∘ (cw : D₁.M → Vec4)) =ᶠ[𝓝 r₁] _root_.id :=
        Filter.mem_of_superset (cw.open_source.mem_nhds hr₁_cw) fun _ h => cw.left_inv h
      have hid := congrArg (fun L => L (basisFrameEquiv b₁ y)) (hev_id.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)))
      have heq_v : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (cw.symm : Vec4 → D₁.M) (cw r₁)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw r₁ (basisFrameEquiv b₁ y)) = basisFrameEquiv b₁ y := by
        rw [← hcomp, hid, mfderiv_id]; rfl
      exact TotalSpace.ext (cw.left_inv hr₁_cw) (heq_of_eq heq_v)
    have htend := htm_cont.tendsto.comp hpair_lim
    rw [hlim_eq] at htend
    exact htend.congr (fun n => (hws_eq n).symm)
  have hα_lim (j : Fin 4) : Tendsto (fun n => αs n j) atTop (𝓝 (y j)) := by
    have hlim_val : minkowskiMat j j * D₁.metric.form r₁ (basisFrameEquiv b₁ y) (b₁ j) = y j := by
      let Br : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form r₁
      change minkowskiMat j j * Br (basisFrameEquiv b₁ y) (b₁ j) = y j
      rw [basisFrameEquiv_apply_sum b₁ y, clm_sum_right Br]
      have hBrg : ∀ i, Br (b₁ i) (b₁ j) = minkowskiMat i j := fun i => hb₁_gram i j
      simp_rw [map_smul, _root_.smul_apply, smul_eq_mul, hBrg]
      rw [Finset.sum_eq_single j]
      · fin_cases j <;> norm_num [minkowskiMat_entry]
      · intro i _ hij; rw [minkowskiMat_entry, ite_eq_right hij, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [← hlim_val]
    have hg_lim := metric_form_tendsto D₁.metric hps_lim hws_tb (hE₁_tb j)
    exact tendsto_const_nhds.mul hg_lim
  -- For large `n`, `σ_n` is strictly past timelike, stays in `C.map.source`, and maps to `DM₂` flow!
  have hev_neg : ∀ᶠ n in atTop,
      Matrix.toBilin' minkowskiMat (αs n) (αs n) < 0 ∧ αs n 0 < 0 := by
    have hq0 : Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => y i) < 0 := by
      have hsq : Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => y i) =
          -(y 0) ^ 2 + ‖(splitChart y).2‖ ^ 2 := by
        simp only [Matrix.toBilin'_apply, Fin.sum_univ_four, minkowskiMat_entry, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, split_space, Fin.isValue, ite_true, ite_false, Fin.reduceEq]; change _ = -(y 0 ^ 2) + (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2); ring
      rw [hsq]; nlinarith [norm_nonneg ((splitChart y).2)]
    have hy0_lt : y 0 < 0 := by linarith [norm_nonneg ((splitChart y).2)]
    have hq_lim : Tendsto (fun n => Matrix.toBilin' minkowskiMat (αs n) (αs n)) atTop
        (𝓝 (Matrix.toBilin' minkowskiMat (fun i => y i) (fun i => y i))) := by
      simp only [Matrix.toBilin'_apply]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        ((hα_lim i).mul tendsto_const_nhds).mul (hα_lim j)
    exact (hq_lim.eventually (Iio_mem_nhds hq0)).and ((hα_lim 0).eventually (Iio_mem_nhds hy0_lt))
  have hconst_eq : ∀ᶠ n in atTop,
      C.map q = maximalGeodesic DM₂ hreg₂
        (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j)) 1 := by
    filter_upwards [hev_neg] with n ⟨hneg_q, hα0_neg⟩
    let σ : ℝ → D₁.M := fun τ => cw.symm (Fw.interpolation (τ, (cw (ps n), xq)))
    have hseg := Fw.segment (cw (ps n)) (hps_B n) xq hxq_B
    have hσ_0 : σ 0 = ps n := by change (fun t => cw.symm (Fw.interpolation (t, cw (ps n), xq))) 0 = ps n; rw [hseg.2.1]; exact cw.left_inv (by obtain ⟨z, hz, hzq⟩ := hps_W n; rw [← hzq]; exact cw.map_target (hBw_sub hz))
    have hσ_1 : σ 1 = q := by change (fun t => cw.symm (Fw.interpolation (t, cw (ps n), xq))) 1 = q; rw [hseg.2.2.1]; exact cw.left_inv (by obtain ⟨z, hz, hzq⟩ := hball₁_W (mem_image_of_mem _ hy); dsimp only [q]; rw [← hzq]; exact cw.map_target (hBw_sub hz))
    have hσ_vel0 : curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0 = ws n := by
      have hp_src : ps n ∈ cw.source := by obtain ⟨z, hz, hzq⟩ := hps_W n; rw [← hzq]; exact cw.map_target (hBw_sub hz)
      have hd_c := (contMDiffAt_of_mem_maximalAtlas hcw_atlas hp_src).mdifferentiableAt (by simp)
      have hd_σ := (hseg.1.1.contMDiffAt (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2))).mdifferentiableAt (by simp)
      have hd_c' : MDifferentiableAt 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (σ 0) := by rw [hσ_0]; exact hd_c
      have hcomp := mfderiv_comp_apply (0 : ℝ) hd_c' hd_σ (1 : ℝ)
      have hcv : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) = vs n := by
        have hcv0 := hseg.2.2.2.1
        change mvfderiv 𝓘(ℝ, Vec4) cw (σ 0) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) = vs n at hcv0
        have hcast_cv : ∀ {p₁ p₂ : D₁.M}, p₁ = p₂ →
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₁ (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) =
              mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw p₂ (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) := by
          rintro _ _ rfl; rfl
        have heq_l : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) =
            mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (σ 0) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) :=
          hcast_cv hσ_0.symm
        exact heq_l.trans hcv0
      have hd_s := (contMDiffAt_symm_of_mem_maximalAtlas hcw_atlas (cw.map_source hp_src)).mdifferentiableAt (by simp)
      have h1_gen (w : Vec4) :
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw.symm (cw (ps n))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n) w) : Vec4) = w := by
        have hcomp1 := mfderiv_comp_apply (ps n) hd_s hd_c w
        have hev1 : ((cw.symm : Vec4 → D₁.M) ∘ (cw : D₁.M → Vec4)) =ᶠ[𝓝 (ps n)] _root_.id :=
          Filter.mem_of_superset (cw.open_source.mem_nhds hp_src) fun _ h => cw.left_inv h
        have hmf1 := congrArg (fun L => L w)
          (Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Vec4)) (I' := 𝓘(ℝ, Vec4)) hev1)
        have heq_t : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw.symm (cw (ps n))
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n) w) =
            tangentSpaceCast 𝓘(ℝ, Vec4) (ps n) (cw.symm (cw (ps n))) w :=
          hcomp1.symm.trans (hmf1.trans (by simp [mfderiv_id]))
        have htr : ∀ (p₁ p₂ : D₁.M), p₁ = p₂ →
            (tangentSpaceCast 𝓘(ℝ, Vec4) p₁ p₂ w : Vec4) = w := by rintro _ _ rfl; rfl
        exact heq_t.trans (htr (ps n) (cw.symm (cw (ps n))) (cw.left_inv hp_src).symm)
      have hres : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) cw (ps n)).inverse (vs n) =
          curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0 := by
        rw [hcw_sym_inv (ps n) hp_src, ← hcv]
        exact h1_gen (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0)
      exact hres.symm
    -- Show `σ` is past-directed timelike on `[0, 1]`, hence stays in `C.map.source`.
    let Bp : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := D₁.metric.form (ps n)
    have hBpg : ∀ i j, Bp (E₁ (tstar - sn n) i) (E₁ (tstar - sn n) j) = minkowskiMat i j :=
      fun i j => hE₁_gram (tstar - sn n) (hts_I n) i j
    have hws_neg : Bp (ws n) (ws n) < 0 := by
      rw [← hα_sum n, clm_sum_right Bp]
      have hterm (i : Fin 4) : (Bp (αs n i • E₁ (tstar - sn n) i)) (∑ j, αs n j • E₁ (tstar - sn n) j) =
          ∑ j : Fin 4, αs n i * αs n j * minkowskiMat i j := by
        rw [map_smul, _root_.smul_apply, smul_eq_mul, clm_sum_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, hBpg i j]; ring
      simp_rw [hterm]
      simp only [Matrix.toBilin'_apply] at hneg_q
      convert hneg_q using 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hws_past : 0 < Bp (ws n) (E₁ (tstar - sn n) 0) := by
      rw [← hα_sum n, clm_sum_right Bp]
      have hterm (i : Fin 4) : (Bp (αs n i • E₁ (tstar - sn n) i)) (E₁ (tstar - sn n) 0) =
          αs n i * minkowskiMat i 0 := by
        rw [map_smul, _root_.smul_apply, smul_eq_mul, hBpg i 0]
      simp_rw [hterm]
      rw [Finset.sum_eq_single 0]
      · norm_num [minkowskiMat_entry]; linarith
      · intro i _ hi; rw [minkowskiMat_entry, ite_eq_right hi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hchr_pr : D₁.orient.Chronological (ps n) r₁ := by
      have hgeod := geodesic_chronological_between D₁.orient DM₁ hreg₁ hcomp₁ u₁
        hu₁_fut (hIopen₁ (hts_I n)) (hIopen₁ ht_I) (by linarith [hsn_pos n])
      rw [← _hγ₁_def, hγ₁_t] at hgeod; exact hgeod
    have hσ_in_fut : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ D₁.orient.causalFuture (range D₁.marking.map) :=
      fun τ hτ =>
        let hmem_W : σ τ ∈ Ww := ⟨Fw.interpolation (τ, (cw (ps n), xq)), hseg.2.2.2.2.1 τ hτ, rfl⟩
        let ⟨pS, hpS, hchrS⟩ := (hW_sub hmem_W).1
        ⟨pS, hpS, hchrS.causal⟩
    have hσ_src : ∀ τ ∈ Icc (0 : ℝ) 1, σ τ ∈ C.map.source :=
      reversed_geodesic_mem_source C DM₁ hreg₁ hcomp₁ hseg.1 hσ_0 hσ_vel0 hws_neg hws_past
        (hE₁_fut (tstar - sn n) (hts_I n)) hchr_pr hσ_in_fut hpast_sub
    -- Extend to an open interval `I_s ⊇ [0, 1]` inside `Ioo (-2) 2 ∩ σ⁻¹(C.map.source)`.
    have ho_s : IsOpen (Ioo (-2 : ℝ) 2 ∩ σ ⁻¹' C.map.source) :=
      hseg.1.1.continuousOn.isOpen_inter_preimage isOpen_Ioo C.map.open_source
    obtain ⟨δs, hδs_pos, hI_s_sub⟩ : ∃ δs : ℝ, 0 < δs ∧
        Ioo (-δs) (1 + δs) ⊆ Ioo (-2 : ℝ) 2 ∩ σ ⁻¹' C.map.source := by
      obtain ⟨d₁, hd₁, h1⟩ := Metric.mem_nhds_iff.1 (ho_s.mem_nhds ⟨by norm_num, hσ_src 0 ⟨le_rfl, zero_le_one⟩⟩)
      obtain ⟨d₂, hd₂, h2⟩ := Metric.mem_nhds_iff.1 (ho_s.mem_nhds ⟨by norm_num, hσ_src 1 ⟨zero_le_one, le_rfl⟩⟩)
      refine ⟨min (min d₁ d₂) 1, lt_min (lt_min hd₁ hd₂) one_pos, fun τ hτ => ?_⟩
      by_cases h0 : τ ≤ 0
      · exact h1 (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos h0]; linarith [hτ.1, min_le_left (min d₁ d₂) 1, min_le_left d₁ d₂])
      · by_cases h1' : 1 ≤ τ
        · exact h2 (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hτ.2, min_le_left (min d₁ d₂) 1, min_le_right d₁ d₂])
        · push Not at h0 h1'; exact ⟨⟨by linarith, by linarith⟩, hσ_src τ ⟨h0.le, h1'.le⟩⟩
    have hgeo_sub : IsGeodesicOn DM₁ σ (Ioo (-δs) (1 + δs)) :=
      isGeodesicOn_mono hseg.1 (fun t ht => (hI_s_sub ht).1)
    have hmaps_sub : MapsTo σ (Ioo (-δs) (1 + δs)) C.map.source := fun t ht => (hI_s_sub ht).2
    have hgp : IsGeodesicOn DM₂ ((C.map : D₁.M → D₂.M) ∘ σ) (Ioo (-δs) (1 + δs)) :=
      localIsometry_preserves_geodesic (e := C.map) C.isometry DM₁ DM₂ hcomp₁ htor₁ hcomp₂ htor₂
        isOpen_Ioo hmaps_sub hgeo_sub
    have hinit_p : tangentLift (E := Vec4) ((C.map : D₁.M → D₂.M) ∘ σ) 0 =
        TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j) := by
      apply TotalSpace.ext
      · change C.map (σ 0) = γ₂ (tstar - sn n)
        rw [hσ_0]; exact hγ_eq_sub (hts_Isub n)
      · refine heq_of_eq ?_
        have h0_mem : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
        have hdC := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hσ_src 0 ⟨le_rfl, zero_le_one⟩))).mdifferentiableAt (by simp)
        have hdσ := (hseg.1.1.contMDiffAt (isOpen_Ioo.mem_nhds h0_mem)).mdifferentiableAt (by simp)
        have hcomp := mfderiv_comp_apply (0 : ℝ) hdC hdσ (1 : ℝ)
        change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((C.map : D₁.M → D₂.M) ∘ σ) 0 (1 : ℝ) : Vec4) =
          ∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j
        rw [hcomp]
        change (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (σ 0) (curveVelocity (I := 𝓘(ℝ, Vec4)) σ 0) : Vec4) = _
        rw [hσ_0, hσ_vel0, ← hα_sum n]
        let LC : Vec4 →L[ℝ] Vec4 :=
          mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (ps n)
        change LC (∑ j : Fin 4, αs n j • E₁ (tstar - sn n) j) = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul]
          exact congrArg (αs n j • ·) (hE₁_match j (tstar - sn n) (hts_Isub n))
    have hmax := maximalGeodesic_maximal DM₂ hreg₂
      (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j))
      isOpen_Ioo ordConnected_Ioo ⟨by linarith, by linarith⟩ hgp hinit_p
    have h1 := hmax.2 (x := (1 : ℝ)) ⟨by linarith, by linarith⟩
    change C.map q = maximalGeodesic DM₂ hreg₂ _ 1
    rw [h1]; change C.map q = C.map (σ 1); rw [hσ_1]
  -- Pass to the limit `n → ∞` using continuity of `maximalGeodesicFlow` and `T2Space D₂.M`.
  have hvec_lim : Tendsto (fun n =>
      TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j))
      atTop (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (basisFrameEquiv b₂ y))) := by
    rw [basisFrameEquiv_apply_sum b₂ y]
    let tr := trivializationAt Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _) r₂
    have hg2 : Tendsto (fun n => γ₂ (tstar - sn n)) atTop (𝓝 r₂) := by
      rw [← hγ₂_t]; exact (hγ₂_sm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht_I)).tendsto.comp ht_lim
    have hev_base : ∀ᶠ n in atTop, γ₂ (tstar - sn n) ∈ tr.baseSet :=
      hg2.eventually (tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ r₂))
    have htr_src : TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j) ∈ tr.source :=
      (tr.mem_source).2 (show r₂ ∈ tr.baseSet from mem_baseSet_trivializationAt _ _ r₂)
    have htr_sum (q₀ : D₂.M) (hq₀ : q₀ ∈ tr.baseSet) (c : Fin 4 → ℝ) (vs₀ : Fin 4 → Vec4) :
        (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) q₀ (∑ j : Fin 4, c j • vs₀ j))).2 =
        ∑ j : Fin 4, c j • (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) q₀ (vs₀ j))).2 := by
      have hlin := tr.linear ℝ hq₀
      let L : TangentSpace 𝓘(ℝ, Vec4) q₀ →ₗ[ℝ] Vec4 :=
        { toFun := fun v => (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) q₀ v)).2
          map_add' := hlin.map_add
          map_smul' := hlin.map_smul }
      exact (map_sum L _ _).trans (Finset.sum_congr rfl fun j _ => map_smul L _ _)
    have htr_eq_sum : ∀ᶠ n in atTop,
        (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j))).2 =
        ∑ j : Fin 4, αs n j • (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (E₂ (tstar - sn n) j))).2 :=
      hev_base.mono fun n hn => htr_sum _ hn _ _
    have htr_target_sum :
        (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j))).2 =
        ∑ j : Fin 4, y j • (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (b₂ j))).2 :=
      htr_sum r₂ (mem_baseSet_trivializationAt _ _ r₂) _ _
    have htr_lim_2 : Tendsto (fun n =>
        (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j))).2)
        atTop (𝓝 (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j))).2) := by
      rw [htr_target_sum]
      refine (tendsto_finsetSum _ fun j _ => (hα_lim j).smul ?_).congr' (htr_eq_sum.mono fun _ h => h.symm)
      have hsrc_j : TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (b₂ j) ∈ tr.source :=
        tr.mem_source.2 (show r₂ ∈ tr.baseSet from mem_baseSet_trivializationAt _ _ r₂)
      have htc := (continuous_snd.continuousAt.comp
        (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hsrc_j))).tendsto
      exact htc.comp (hE₂_tb j)
    have htr_lim : Tendsto (fun n =>
        tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j)))
        atTop (𝓝 (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j)))) := by
      have h1 : Tendsto (fun n =>
          (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j))).1)
          atTop (𝓝 (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j))).1) := by
        refine hg2.congr' (hev_base.mono fun n hn => (tr.coe_fst (tr.mem_source.2 (show (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j)).1 ∈ tr.baseSet from hn))).symm) |> fun h => ?_
        simpa [tr.coe_fst htr_src] using h
      exact h1.prodMk_nhds htr_lim_2
    have hleft_t : tr.toOpenPartialHomeomorph.symm (tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j))) =
        TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j) :=
      tr.toOpenPartialHomeomorph.left_inv htr_src
    have hres' : Tendsto (tr.toOpenPartialHomeomorph.symm ∘ fun n =>
        tr (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j)))
        atTop (𝓝 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (∑ j : Fin 4, y j • b₂ j))) := by
      have hsym' := tr.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
        (tr.toOpenPartialHomeomorph.open_target.mem_nhds (tr.toOpenPartialHomeomorph.map_source htr_src))
      exact hleft_t ▸ hsym'.tendsto.comp htr_lim
    exact hres'.congr' (hev_base.mono fun n hn =>
      tr.toOpenPartialHomeomorph.left_inv (tr.mem_source.2 hn))
  let : ChartedSpace (Vec4 × Vec4) (TangentBundle 𝓘(ℝ, Vec4) D₂.M) := GeodesicFlow.tangentProductCharts
  have hdom_1 : ((1 : ℝ), TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (basisFrameEquiv b₂ y)) ∈
      (maximalGeodesicFlow DM₂ hreg₂).domain :=
    (hrad₂ y (hball₂_src hy)).2.2 ⟨by norm_num, le_rfl⟩
  have hflow_cont := ((maximalGeodesicFlow DM₂ hreg₂).smooth.contMDiffAt
    ((maximalGeodesicFlow DM₂ hreg₂).open_domain.mem_nhds hdom_1)).continuousAt
  have hrhs_lim : Tendsto (fun n => maximalGeodesic DM₂ hreg₂
      (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) (γ₂ (tstar - sn n)) (∑ j : Fin 4, αs n j • E₂ (tstar - sn n) j)) 1)
      atTop (𝓝 (exp₂ y)) := by
    have hval := ((FiberBundle.continuous_proj Vec4 (TangentSpace 𝓘(ℝ, Vec4) : D₂.M → Type _)).continuousAt.comp hflow_cont).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hvec_lim)
    have heq : ((maximalGeodesicFlow DM₂ hreg₂).flow 1 (TotalSpace.mk' Vec4 (E := TangentSpace 𝓘(ℝ, Vec4)) r₂ (basisFrameEquiv b₂ y))).1 = exp₂ y := by
      change maximalGeodesic DM₂ hreg₂ ⟨r₂, basisFrameEquiv b₂ y⟩ 1 = exp₂ y
      simpa using (hrad₂ y (hball₂_src hy)).2.1 1 ⟨by norm_num, le_rfl⟩
    dsimp only [Function.comp_apply] at hval
    rwa [heq] at hval
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_eq) hrhs_lim

omit [Nonempty S] in
/-- Extend equality of two framed normal charts from the strict open past cone to the
punctured closed past cone by continuity and Hausdorffness of `D₂.M`. -/
private lemma match_closed_of_open
    {a : VacuumInitialData X S} {D₁ D₂ : GHDevelopment a Vec4} (C : CommonSubdev D₁ D₂)
    {exp₁ : OpenPartialHomeomorph Vec4 D₁.M} {exp₂ : OpenPartialHomeomorph Vec4 D₂.M} {ρ₀ : ℝ}
    (_hρ₀_pos : 0 < ρ₀)
    (hball₁_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₁.source)
    (hball₂_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₂.source)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source)
    (hsm₂ : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₂ : Vec4 → D₂.M) exp₂.source)
    (hcone_src : ∀ y ∈ Metric.ball (0 : Vec4) ρ₀, y 0 ≤ -‖(splitChart y).2‖ → y ≠ 0 → exp₁ y ∈ C.map.source)
    (hmatch_open : ∀ y ∈ Metric.ball (0 : Vec4) ρ₀, y 0 < -‖(splitChart y).2‖ → C.map (exp₁ y) = exp₂ y)
    (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀)
    (hpast : y 0 ≤ -‖(splitChart y).2‖) (hne : y ≠ 0) :
    exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) = exp₂ y := by
  let : T2Space D₂.M := D₂.t2
  have hsrc_y := hcone_src y hy hpast hne
  refine ⟨hsrc_y, ?_⟩
  let seq (n : ℕ) : Vec4 := y - (1 / (n + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have ht : Tendsto seq atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) atTop (𝓝 (0 : Vec4)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      rwa [zero_smul] at this
    have := (tendsto_const_nhds (x := y)).sub h0
    rwa [sub_zero] at this
  have hyn_mem : ∀ᶠ n : ℕ in atTop, seq n ∈ Metric.ball (0 : Vec4) ρ₀ :=
    ht.eventually (Metric.isOpen_ball.mem_nhds hy)
  have h1 : Tendsto (fun n : ℕ => C.map (exp₁ (seq n))) atTop (𝓝 (C.map (exp₁ y))) :=
    ((C.isometry.1.continuousOn.continuousAt (C.map.open_source.mem_nhds hsrc_y)).comp
      (hsm₁.continuousOn.continuousAt (exp₁.open_source.mem_nhds (hball₁_src hy)))).tendsto.comp ht
  have h2 : Tendsto (fun n : ℕ => exp₂ (seq n)) atTop (𝓝 (exp₂ y)) :=
    (hsm₂.continuousOn.continuousAt (exp₂.open_source.mem_nhds (hball₂_src hy))).tendsto.comp ht
  have heq_ev : (fun n : ℕ => C.map (exp₁ (seq n))) =ᶠ[atTop] (fun n : ℕ => exp₂ (seq n)) :=
    hyn_mem.mono fun n hn => hmatch_open (seq n) hn (by
      have hsp : (splitChart (seq n)).2 = (splitChart y).2 := by
        ext i; simp [seq, split_space, EuclideanSpace.single]
      rw [hsp]
      change (y - (1 / (n + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 < -‖(splitChart y).2‖
      have h0e : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
      change y 0 - (1 / (n + 1 : ℝ)) * (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 < -‖(splitChart y).2‖
      rw [h0e, mul_one]
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith)
  exact tendsto_nhds_unique (h1.congr' heq_ev) h2

omit [Nonempty S] in
/-- Construct framed Gauss-lemma normal charts around a minimal frontier pair
`(r₁, r₂)` such that `C.map ∘ exp₁ = exp₂` on the punctured closed past coordinate cone. -/
theorem normal_charts_past_cone_eq
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, 0} a Vec4}
    (C : CommonSubdev D₁ D₂)
    {p₁ : D₁.M} {p₂ : D₂.M}
    (hp₁ : p₁ ∈ frontier C.map.source)
    (hp₁F : p₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map))
    (hp₂F : p₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hcl : InGraphClosure C.map p₁ p₂) :
    ∃ (r₁ : D₁.M) (r₂ : D₂.M)
      (exp₁ : OpenPartialHomeomorph Vec4 D₁.M) (exp₂ : OpenPartialHomeomorph Vec4 D₂.M) (ρ₀ : ℝ),
      r₁ ∈ frontier C.map.source ∧ r₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ∧
      r₂ ∈ frontier C.map.target ∧ r₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map) ∧
      (∀ q : D₁.M, q ∈ D₁.orient.causalFuture (range D₁.marking.map) →
        D₁.orient.Causal q r₁ → q ≠ r₁ → q ∈ C.map.source) ∧
      0 < ρ₀ ∧ Metric.ball (0 : Vec4) ρ₀ ⊆ exp₁.source ∧ Metric.ball (0 : Vec4) ρ₀ ⊆ exp₂.source ∧
      exp₁ 0 = r₁ ∧ exp₂ 0 = r₂ ∧
      exp₁.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₁.M ∧
      exp₂.symm ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ D₂.M ∧
      ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₁ : Vec4 → D₁.M) exp₁.source ∧
      ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ (exp₂ : Vec4 → D₂.M) exp₂.source ∧
      exp₁ '' Metric.ball (0 : Vec4) ρ₀ ⊆ D₁.orient.chronologicalFuture (range D₁.marking.map) ∧
      exp₂ '' Metric.ball (0 : Vec4) ρ₀ ⊆ D₂.orient.chronologicalFuture (range D₂.marking.map) ∧
      metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm 0 = minkowskiMat ∧
      metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm 0 = minkowskiMat ∧
      (∀ y ∈ exp₁.source, ∀ w : Fin 4 → ℝ,
        Matrix.toBilin' (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y) (fun i => y i) w =
          Matrix.toBilin' minkowskiMat (fun i => y i) w) ∧
      (∀ y ∈ exp₂.source, ∀ w : Fin 4 → ℝ,
        Matrix.toBilin' (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y) (fun i => y i) w =
          Matrix.toBilin' minkowskiMat (fun i => y i) w) ∧
      (∀ y ∈ Metric.ball (0 : Vec4) ρ₀,
        (metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y).det ≠ 0 ∧
        (∀ i j, |metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
        (∀ i j, |(metricMatInChart D₁.metric.toPseudoRiemannianMetric exp₁.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
        D₁.orient.FutureTimelikeAt (exp₁ y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) y (EuclideanSpace.single 0 1))) ∧
      (∀ y ∈ Metric.ball (0 : Vec4) ρ₀,
        (metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y).det ≠ 0 ∧
        (∀ i j, |metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y i j - minkowskiMat i j| ≤ 1 / 64) ∧
        (∀ i j, |(metricMatInChart D₂.metric.toPseudoRiemannianMetric exp₂.symm y)⁻¹ i j - minkowskiMat i j| ≤ 1 / 64) ∧
        D₂.orient.FutureTimelikeAt (exp₂ y)
          (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) y (EuclideanSpace.single 0 1))) ∧
      (∀ y ∈ Metric.ball (0 : Vec4) ρ₀, y 0 ≤ -‖(splitChart y).2‖ → y ≠ 0 →
        exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) = exp₂ y) := by
  classical
  let : T2Space D₁.M := D₁.t2
  let : T2Space D₂.M := D₂.t2
  let : SecondCountableTopology D₁.M := D₁.secondCountable
  let : SecondCountableTopology D₂.M := D₂.secondCountable
  let : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace Vec4 D₁.M
  let : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace Vec4 D₂.M
  obtain ⟨r₁, r₂, tstar, DM₁, DM₂, hreg₁, hreg₂, u₁, u₂,
    hcomp₁, htor₁, hcomp₂, htor₂, hr₁_fr, hr₁_F, hr₂_fr, hr₂_F, hpast_sub,
    htstar_pos, hu₁_fut, hu₁_unit, hu₂_fut, hu₂_unit, hu₁_S, hu₂_S, hC_u, hC_du,
    hdom₁, hdom₂, hγ₁_t, hγ₂_t, hγ_eq⟩ := exists_minimal_frontier_pair C hp₁ hp₁F hp₂F hcl
  let γ₁ : ℝ → D₁.M := maximalGeodesic DM₁ hreg₁ u₁
  let γ₂ : ℝ → D₂.M := maximalGeodesic DM₂ hreg₂ u₂
  have hgeo₁ := (maximalGeodesic_spec DM₁ hreg₁ u₁).1
  have hgeo₂ := (maximalGeodesic_spec DM₂ hreg₂ u₂).1
  have hinit₁ := maximalGeodesic_initial DM₁ hreg₁ u₁
  have hinit₂ := maximalGeodesic_initial DM₂ hreg₂ u₂
  -- Open interval containing `[0, tstar]` inside both geodesic time domains.
  have hoD : IsOpen (geodesicTimeDomain DM₁ hreg₁ u₁ ∩ geodesicTimeDomain DM₂ hreg₂ u₂) :=
    (geodesicTimeDomain_open DM₁ hreg₁ u₁).inter (geodesicTimeDomain_open DM₂ hreg₂ u₂)
  obtain ⟨ηt, hηt_pos, hIopen_sub⟩ : ∃ ηt : ℝ, 0 < ηt ∧
      Ioo (-ηt) (tstar + ηt) ⊆ geodesicTimeDomain DM₁ hreg₁ u₁ ∩ geodesicTimeDomain DM₂ hreg₂ u₂ := by
    have h0 := hoD.mem_nhds ⟨hdom₁ ⟨le_rfl, htstar_pos.le⟩, hdom₂ ⟨le_rfl, htstar_pos.le⟩⟩
    have ht := hoD.mem_nhds ⟨hdom₁ ⟨htstar_pos.le, le_rfl⟩, hdom₂ ⟨htstar_pos.le, le_rfl⟩⟩
    obtain ⟨δ₁, hδ₁, hs₁⟩ := Metric.mem_nhds_iff.1 h0
    obtain ⟨δ₂, hδ₂, hs₂⟩ := Metric.mem_nhds_iff.1 ht
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht' => ?_⟩
    by_cases hle : t ≤ 0
    · exact hs₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hle]; linarith [ht'.1, min_le_left δ₁ δ₂])
    · by_cases hge : tstar ≤ t
      · exact hs₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht'.2, min_le_right δ₁ δ₂])
      · push Not at hle hge
        exact ⟨hdom₁ ⟨hle.le, hge.le⟩, hdom₂ ⟨hle.le, hge.le⟩⟩
  let Iopen : Set ℝ := Ioo (-ηt) (tstar + ηt)
  have hIopen₁ : Iopen ⊆ geodesicTimeDomain DM₁ hreg₁ u₁ := fun t ht => (hIopen_sub ht).1
  have hIopen₂ : Iopen ⊆ geodesicTimeDomain DM₂ hreg₂ u₂ := fun t ht => (hIopen_sub ht).2
  have hγ₁_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ₁ Iopen := hgeo₁.1.mono hIopen₁
  have hγ₂_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ₂ Iopen := hgeo₂.1.mono hIopen₂
  have h0_I : (0 : ℝ) ∈ Iopen := ⟨by linarith, by linarith⟩
  have ht_I : tstar ∈ Iopen := ⟨by linarith, by linarith⟩
  -- Smaller open interval containing `[0, tstar)` where `γ₁` stays inside `C.map.source`.
  have hγ₁_0 : γ₁ 0 = u₁.1 := congrArg (fun w => w.1) hinit₁
  have hγ₂_0 : γ₂ 0 = u₂.1 := congrArg (fun w => w.1) hinit₂
  obtain ⟨ηs, hηs_pos, hηs_le, hIsub_src⟩ : ∃ ηs : ℝ, 0 < ηs ∧ ηs ≤ ηt ∧
      MapsTo γ₁ (Ioo (-ηs) tstar) C.map.source := by
    have hcont0 := hγ₁_sm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_I)
    have hmem0 : γ₁ 0 ∈ C.map.source := by rw [hγ₁_0]; exact C.marking_sub hu₁_S
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 (hcont0.eventually (C.map.open_source.mem_nhds hmem0))
    refine ⟨min δ ηt, lt_min hδ hηt_pos, min_le_right _ _, fun t ht => ?_⟩
    by_cases h0 : 0 ≤ t
    · exact (hγ_eq t ⟨h0, ht.2⟩).1
    · push Not at h0
      exact hδ_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]; linarith [ht.1, min_le_left δ ηt])
  let Isub : Set ℝ := Ioo (-ηs) tstar
  have hIsub_I : Isub ⊆ Iopen := Ioo_subset_Ioo (by linarith) (by linarith)
  have h0_Isub : (0 : ℝ) ∈ Isub := ⟨by linarith, htstar_pos⟩
  have hγ_eq_sub : EqOn ((C.map : D₁.M → D₂.M) ∘ γ₁) γ₂ Isub := by
    have hgp := localIsometry_preserves_geodesic C.isometry DM₁ DM₂ hcomp₁ htor₁ hcomp₂ htor₂
      isOpen_Ioo hIsub_src (isGeodesicOn_mono hgeo₁ (hIsub_I.trans hIopen₁))
    have hinit_p : tangentLift (E := Vec4) ((C.map : D₁.M → D₂.M) ∘ γ₁) 0 = u₂ := by
      apply TotalSpace.ext
      · change C.map (γ₁ 0) = u₂.1; rw [hγ₁_0, hC_u]
      · have hdC := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (C.marking_sub hu₁_S))).mdifferentiableAt (by simp)
        have hdγ := (hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds h0_I)).mdifferentiableAt (by simp)
        have hcomp_v := mfderiv_comp_apply (0 : ℝ) (hγ₁_0.symm ▸ hdC) hdγ (1 : ℝ)
        have hv1 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ 0 = u₁.2 := by
          have := congrArg (fun w => w.2) hinit₁; exact this
        refine heq_of_eq ?_
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((C.map : D₁.M → D₂.M) ∘ γ₁) 0 (1 : ℝ) = u₂.2
        rw [hcomp_v]; change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (γ₁ 0) (curveVelocity γ₁ 0) = u₂.2
        rw [hγ₁_0, hv1]; exact hC_du
    exact (maximalGeodesic_maximal DM₂ hreg₂ u₂ isOpen_Ioo ordConnected_Ioo h0_Isub hgp hinit_p).2.symm
  -- Build observer-adapted Minkowski basis at `u₁.1` with `b₀ 0 = u₁.2`.
  obtain ⟨b₀, hb₀_0, hb₀_gram⟩ := ObserverFrame.observer_basis_signed D₁.metric
    (show Module.finrank ℝ Vec4 = 4 by simp [Vec4]) hu₁_unit
  have hb₀_gram_m (i j : Fin 4) : D₁.metric.form u₁.1 (b₀ i) (b₀ j) = minkowskiMat i j := by
    rw [hb₀_gram i j, minkowskiMat_entry]
  let b₀_u (i : Fin 4) : TangentSpace 𝓘(ℝ, Vec4) (γ₁ 0) := b₀ i
  let b₀_v (i : Fin 4) : TangentSpace 𝓘(ℝ, Vec4) (γ₂ 0) :=
    mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ i)
  -- Parallel transport along `γ₁` and `γ₂` on `Iopen`.
  let E₁ (t : ℝ) (i : Fin 4) : Vec4 :=
    parallelTransport DM₁ hreg₁ γ₁ isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I (b₀_u i) (t₁ := t)
  let E₂ (t : ℝ) (i : Fin 4) : Vec4 :=
    parallelTransport DM₂ hreg₂ γ₂ isOpen_Ioo ordConnected_Ioo hγ₂_sm h0_I (b₀_v i) (t₁ := t)
  have hE₁_par (i : Fin 4) : IsParallelOn DM₁ γ₁ (fun t => E₁ t i) Iopen :=
    parallelTransport_isParallel DM₁ hreg₁ γ₁ isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I (b₀_u i)
  have hE₂_par (i : Fin 4) : IsParallelOn DM₂ γ₂ (fun t => E₂ t i) Iopen :=
    parallelTransport_isParallel DM₂ hreg₂ γ₂ isOpen_Ioo ordConnected_Ioo hγ₂_sm h0_I (b₀_v i)
  have hE₁_match (i : Fin 4) (t : ℝ) (ht : t ∈ Isub) :
      mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (γ₁ t) (E₁ t i) = E₂ t i := by
    have hpar_push := localIsometry_preserves_parallel C.isometry DM₁ DM₂ hcomp₁ htor₁ hcomp₂ htor₂
      isOpen_Ioo (hγ₁_sm.mono hIsub_I) hIsub_src ⟨(hE₁_par i).1.mono hIsub_I, fun s hs => (hE₁_par i).2 s (hIsub_I hs)⟩
    have hpar_eq : IsParallelOn DM₂ ((C.map : D₁.M → D₂.M) ∘ γ₁) (fun s => E₂ s i) Isub := by
      have hcongr_e : IsParallelOn DM₂ γ₂ (fun s => E₂ s i) Isub := ⟨(hE₂_par i).1.mono hIsub_I, fun s hs => (hE₂_par i).2 s (hIsub_I hs)⟩
      have hsm_out : Jacobi.SmoothOn ((C.map : D₁.M → D₂.M) ∘ γ₁) (fun s => E₂ s i) Isub := fun s hs =>
        ((hcongr_e.1.contMDiffAt (isOpen_Ioo.mem_nhds hs)).congr_of_eventuallyEq
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr =>
            show Jacobi.fieldLift ((C.map : D₁.M → D₂.M) ∘ γ₁) (fun s => E₂ s i) r = Jacobi.fieldLift γ₂ (fun s => E₂ s i) r
            from TotalSpace.ext (hγ_eq_sub hr) HEq.rfl)).contMDiffWithinAt
      have hchart := (isParallelOn_iff_chart DM₂ isOpen_Ioo (hγ₂_sm.mono hIsub_I) hcongr_e.1).1 hcongr_e
      refine (isParallelOn_iff_chart DM₂ isOpen_Ioo
        (C.isometry.1.comp (hγ₁_sm.mono hIsub_I) hIsub_src) hsm_out).2 fun c hc s hs hsrc => ?_
      have hsrc₂ : γ₂ s ∈ c.source := by rwa [← hγ_eq_sub hs]
      have h := hchart c hc s hs hsrc₂
      have hev_γ : ((C.map : D₁.M → D₂.M) ∘ γ₁) =ᶠ[𝓝 s] γ₂ :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) hγ_eq_sub
      have hcv : chartVelocity c ((C.map : D₁.M → D₂.M) ∘ γ₁) s = chartVelocity c γ₂ s := by
        have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (c ∘ (C.map : D₁.M → D₂.M) ∘ γ₁) s :=
          ((contMDiffAt_of_mem_maximalAtlas hc hsrc).comp s ((C.isometry.1.comp (hγ₁_sm.mono hIsub_I) hIsub_src).contMDiffAt (isOpen_Ioo.mem_nhds hs))).mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (c ∘ γ₂) s :=
          ((contMDiffAt_of_mem_maximalAtlas hc hsrc₂).comp s (hγ₂_sm.contMDiffAt (isOpen_Ioo.mem_nhds (hIsub_I hs)))).mdifferentiableAt (by simp)
        have hm1 : chartVelocity c ((C.map : D₁.M → D₂.M) ∘ γ₁) s = deriv (c ∘ (C.map : D₁.M → D₂.M) ∘ γ₁) s := by
          unfold chartVelocity curveVelocity
          have hca := (contMDiffAt_of_mem_maximalAtlas hc hsrc).mdifferentiableAt (by simp)
          have hga := ((C.isometry.1.comp (hγ₁_sm.mono hIsub_I) hIsub_src).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp)
          exact (mfderiv_comp_apply s hca hga (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
        have hm2 : chartVelocity c γ₂ s = deriv (c ∘ γ₂) s := by
          unfold chartVelocity curveVelocity
          have hca := (contMDiffAt_of_mem_maximalAtlas hc hsrc₂).mdifferentiableAt (by simp)
          have hga := (hγ₂_sm.contMDiffAt (isOpen_Ioo.mem_nhds (hIsub_I hs))).mdifferentiableAt (by simp)
          exact (mfderiv_comp_apply s hca hga (1 : ℝ)).symm.trans (by rw [mfderiv_eq_fderiv]; rfl)
        rw [hm1, hm2]; exact (hev_γ.fun_comp c).deriv_eq
      have hcf : chartField c ((C.map : D₁.M → D₂.M) ∘ γ₁) (fun r => (E₂ r i : TangentSpace 𝓘(ℝ, Vec4) ((C.map : D₁.M → D₂.M) (γ₁ r)))) =ᶠ[𝓝 s]
          chartField c γ₂ (fun r => E₂ r i) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr => by
          change mvfderiv 𝓘(ℝ, Vec4) c (C.map (γ₁ r)) (E₂ r i) = mvfderiv 𝓘(ℝ, Vec4) c (γ₂ r) (E₂ r i)
          have hr' := hγ_eq_sub hr
          revert hr'; generalize γ₂ r = q; rintro rfl; rfl
      have h2 := h.congr_of_eventuallyEq hcf
      rw [hcf.self_of_nhds, hcv]
      have hγs : C.map (γ₁ s) = γ₂ s := hγ_eq_sub hs
      simpa only [Function.comp_apply, hγs] using h2
    have h0_eq : mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (γ₁ 0) (E₁ 0 i) = E₂ 0 i := by
      have h1 : E₁ 0 i = b₀_u i := parallelTransport_self DM₁ hreg₁ γ₁ isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I (b₀_u i)
      have h2 : E₂ 0 i = b₀_v i := parallelTransport_self DM₂ hreg₂ γ₂ isOpen_Ioo ordConnected_Ioo hγ₂_sm h0_I (b₀_v i)
      rw [h1, h2]
      change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) (γ₁ 0) (b₀ i) =
        mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ i)
      rw [hγ₁_0]
    exact isParallelOn_unique DM₂ hreg₂ isOpen_Ioo ordConnected_Ioo
      (C.isometry.1.comp (hγ₁_sm.mono hIsub_I) hIsub_src) hpar_push hpar_eq h0_Isub h0_eq t ht
  -- Gram matrices of `E₁ t` and `E₂ t` are identically `minkowskiMat` for all `t ∈ Iopen`.
  have hE₁_gram (t : ℝ) (ht : t ∈ Iopen) (i j : Fin 4) :
      D₁.metric.form (γ₁ t) (E₁ t i) (E₁ t j) = minkowskiMat i j := by
    rw [parallelTransport_preserves_metric DM₁ hreg₁ hcomp₁ isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I ht]
    change D₁.metric.form (γ₁ 0) (b₀ i) (b₀ j) = minkowskiMat i j
    rw [hγ₁_0]; exact hb₀_gram_m i j
  have hE₂_gram (t : ℝ) (ht : t ∈ Iopen) (i j : Fin 4) :
      D₂.metric.form (γ₂ t) (E₂ t i) (E₂ t j) = minkowskiMat i j := by
    rw [parallelTransport_preserves_metric DM₂ hreg₂ hcomp₂ isOpen_Ioo ordConnected_Ioo hγ₂_sm h0_I ht]
    dsimp only [b₀_v]
    have h0_src : u₁.1 ∈ C.map.source := C.marking_sub hu₁_S
    have hpull := C.isometry.2.2 u₁.1 h0_src (b₀ i) (b₀ j)
    change D₂.metric.form (γ₂ 0) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ i))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ j)) = minkowskiMat i j
    rw [hγ₂_0, ← hC_u]
    exact hpull.trans (hb₀_gram_m i j)
  -- `Eᵢ t 0 = curveVelocity γᵢ t` for all `t ∈ Iopen`.
  have hE₁_vel (t : ℝ) (ht : t ∈ Iopen) : E₁ t 0 = curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ t := by
    have hv_sm : Jacobi.SmoothOn γ₁ (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁) Iopen := fun s hs => by
      let : ChartedSpace (Vec4 × Vec4) (TangentBundle 𝓘(ℝ, Vec4) D₁.M) := GeodesicFlow.tangentProductCharts
      have h' := tangentLift_smoothAt (hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs))
      rw [modelWithCornersSelf_prod] at h'
      exact h'.contMDiffWithinAt
    have hv_par : IsParallelOn DM₁ γ₁ (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁) Iopen :=
      ⟨hv_sm, fun s hs => Jacobi.alongRate_geodesic_velocity_zero DM₁ (isGeodesicOn_mono hgeo₁ hIopen₁) isOpen_Ioo hs⟩
    have hv0 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ 0 = b₀_u 0 := by
      have hv1 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ 0 = u₁.2 := congrArg (fun w => w.2) hinit₁
      rw [hv1]; exact hb₀_0.symm
    exact (parallelTransport_eq_of_isParallelOn DM₁ hreg₁ isOpen_Ioo ordConnected_Ioo hγ₁_sm hv_par h0_I ht).symm.trans
      (by rw [hv0]) |>.symm
  have hE₂_vel (t : ℝ) (ht : t ∈ Iopen) : E₂ t 0 = curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂ t := by
    have hv_sm : Jacobi.SmoothOn γ₂ (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂) Iopen := fun s hs => by
      let : ChartedSpace (Vec4 × Vec4) (TangentBundle 𝓘(ℝ, Vec4) D₂.M) := GeodesicFlow.tangentProductCharts
      have h' := tangentLift_smoothAt (hγ₂_sm.contMDiffAt (isOpen_Ioo.mem_nhds hs))
      rw [modelWithCornersSelf_prod] at h'
      exact h'.contMDiffWithinAt
    have hv_par : IsParallelOn DM₂ γ₂ (curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂) Iopen :=
      ⟨hv_sm, fun s hs => Jacobi.alongRate_geodesic_velocity_zero DM₂ (isGeodesicOn_mono hgeo₂ hIopen₂) isOpen_Ioo hs⟩
    have hv0 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂ 0 = b₀_v 0 := by
      have hv1 : curveVelocity (I := 𝓘(ℝ, Vec4)) γ₂ 0 = u₂.2 := congrArg (fun w => w.2) hinit₂
      rw [hv1]; change u₂.2 = mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ 0)
      rw [hb₀_0]; exact hC_du.symm
    exact (parallelTransport_eq_of_isParallelOn DM₂ hreg₂ isOpen_Ioo ordConnected_Ioo hγ₂_sm hv_par h0_I ht).symm.trans
      (by rw [hv0]) |>.symm
  -- Orthonormal bases `b₁` at `r₁` and `b₂` at `r₂`.
  have hli_of_gram {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
      (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (p : M) (e : Fin 4 → Vec4)
      (hg : ∀ i j, G.form p (e i) (e j) = minkowskiMat i j) : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc j
    let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := G.form p
    have hp := congrArg (fun v => B v (e j)) hc
    rw [clm_sum_right B, map_zero, _root_.zero_apply] at hp
    simp_rw [map_smul, _root_.smul_apply, smul_eq_mul, show ∀ i, B (e i) (e j) = minkowskiMat i j from fun i => hg i j] at hp
    have hdiag : ∑ i : Fin 4, c i * minkowskiMat i j = c j * minkowskiMat j j := by
      rw [Finset.sum_eq_single j]
      · intro i _ hij; rw [minkowskiMat_entry, ite_eq_right hij, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hdiag] at hp
    have hnz : minkowskiMat j j ≠ 0 := by fin_cases j <;> norm_num [minkowskiMat_entry]
    exact (mul_eq_zero.1 hp).resolve_right hnz
  let b₁ : Module.Basis (Fin 4) ℝ Vec4 := basisOfLinearIndependentOfCardEqFinrank
    (hli_of_gram D₁.metric r₁ (fun i => E₁ tstar i) (fun i j => hγ₁_t ▸ hE₁_gram tstar ht_I i j))
    (by simp)
  let b₂ : Module.Basis (Fin 4) ℝ Vec4 := basisOfLinearIndependentOfCardEqFinrank
    (hli_of_gram D₂.metric r₂ (fun i => E₂ tstar i) (fun i j => hγ₂_t ▸ hE₂_gram tstar ht_I i j))
    (by simp)
  have hb₁_eq (i : Fin 4) : b₁ i = E₁ tstar i := by simp [b₁]
  have hb₂_eq (i : Fin 4) : b₂ i = E₂ tstar i := by simp [b₂]
  have hb₁_gram (i j : Fin 4) : D₁.metric.form r₁ (b₁ i) (b₁ j) = minkowskiMat i j := by
    rw [hb₁_eq, hb₁_eq]; exact hγ₁_t ▸ hE₁_gram tstar ht_I i j
  have hb₂_gram (i j : Fin 4) : D₂.metric.form r₂ (b₂ i) (b₂ j) = minkowskiMat i j := by
    rw [hb₂_eq, hb₂_eq]; exact hγ₂_t ▸ hE₂_gram tstar ht_I i j
  -- Future timelike property of `b₁ 0` and `b₂ 0`.
  have hb₁_fut : D₁.orient.FutureTimelikeAt r₁ (b₁ 0) := by
    have h := parallelTransport_preserves_futureTimelike D₁.orient DM₁ hreg₁ hcomp₁
      isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I ht_I (v := b₀_u 0)
      (by change D₁.orient.FutureTimelikeAt (γ₁ 0) (b₀ 0); rw [hγ₁_0, hb₀_0]; exact hu₁_fut)
    rw [hb₁_eq]; exact hγ₁_t ▸ h
  have hb₂_fut : D₂.orient.FutureTimelikeAt r₂ (b₂ 0) := by
    have h := parallelTransport_preserves_futureTimelike D₂.orient DM₂ hreg₂ hcomp₂
      isOpen_Ioo ordConnected_Ioo hγ₂_sm h0_I ht_I (v := b₀_v 0)
      (by
        have h0 : b₀_v 0 = u₂.2 := by
          change mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (C.map : D₁.M → D₂.M) u₁.1 (b₀ 0) = u₂.2
          rw [hb₀_0]; exact hC_du
        change D₂.orient.FutureTimelikeAt (γ₂ 0) (b₀_v 0)
        rw [hγ₂_0, h0]; exact hu₂_fut)
    rw [hb₂_eq]; exact hγ₂_t ▸ h
  -- Framed Gauss-lemma charts at `r₁` and `r₂`.
  obtain ⟨exp₁, r₁b, hr₁b_pos, hsrc₁_b, hexp₁_0, hmax₁, hsm₁, _, hrad₁, hgauss₁, hg₁_0, hmf₁_0⟩ :=
    exists_framed_gauss_chart D₁.metric DM₁ hreg₁ hcomp₁ htor₁ r₁ b₁ hb₁_gram
  obtain ⟨exp₂, r₂b, hr₂b_pos, hsrc₂_b, hexp₂_0, hmax₂, hsm₂, _, hrad₂, hgauss₂, hg₂_0, hmf₂_0⟩ :=
    exists_framed_gauss_chart D₂.metric DM₂ hreg₂ hcomp₂ htor₂ r₂ b₂ hb₂_gram
  have he0₁_fut : D₁.orient.FutureTimelikeAt (exp₁ 0)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₁ : Vec4 → D₁.M) 0 (EuclideanSpace.single 0 1)) := by
    rw [hmf₁_0 (EuclideanSpace.single 0 1), basisFrameEquiv_single, hexp₁_0]
    exact hb₁_fut
  have he0₂_fut : D₂.orient.FutureTimelikeAt (exp₂ 0)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) (exp₂ : Vec4 → D₂.M) 0 (EuclideanSpace.single 0 1)) := by
    rw [hmf₂_0 (EuclideanSpace.single 0 1), basisFrameEquiv_single, hexp₂_0]
    exact hb₂_fut
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_ok⟩ :=
    shrink_normal_ball D₁.metric D₁.orient exp₁ hr₁b_pos hsrc₁_b hmax₁ hsm₁ hg₁_0 he0₁_fut
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, hρ₂_ok⟩ :=
    shrink_normal_ball D₂.metric D₂.orient exp₂ hr₂b_pos hsrc₂_b hmax₂ hsm₂ hg₂_0 he0₂_fut
  -- Whitehead convex normal neighborhood around `r₁` inside `I⁺(S₁) ∩ exp₁.target`.
  have hoP₁ : IsOpen (D₁.orient.chronologicalFuture (range D₁.marking.map) ∩ exp₁.target) :=
    (D₁.orient.isOpen_chronologicalFuture (range D₁.marking.map)).inter exp₁.open_target
  have hr₁_P₁ : r₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ∩ exp₁.target :=
    ⟨hr₁_F, by rw [← hexp₁_0]; exact exp₁.map_source (hsrc₁_b (Metric.mem_ball_self hr₁b_pos))⟩
  obtain ⟨cw, rw_, hcw_atlas, hr₁_cw, hrw_pos, hBw_sub, _, hr₁_W, hW_sub, ⟨Fw⟩⟩ :=
    whitehead_convex_normal_neighborhood DM₁ hreg₁ r₁ hoP₁ hr₁_P₁
  let Bw : Set Vec4 := Metric.ball (cw r₁) rw_
  let Ww : Set D₁.M := cw.symm '' Bw
  have hoWw : IsOpen Ww := by
    have : Ww = cw.source ∩ cw ⁻¹' Bw := by
      ext q; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨cw.map_target (hBw_sub hx), by change cw (cw.symm x) ∈ Bw; rwa [cw.right_inv (hBw_sub hx)]⟩
      · rintro ⟨hq, hx⟩; exact ⟨cw q, hx, cw.left_inv hq⟩
    rw [this]; exact cw.continuousOn.isOpen_inter_preimage cw.open_source Metric.isOpen_ball
  obtain ⟨ρw, hρw_pos, hρw_sub⟩ := Metric.mem_nhds_iff.1
    (((hsm₁.contMDiffAt (exp₁.open_source.mem_nhds (hsrc₁_b (Metric.mem_ball_self hr₁b_pos)))).continuousAt).eventually
      (hoWw.mem_nhds (by rwa [hexp₁_0])))
  obtain ⟨ρ₂F, hρ₂F_pos, hρ₂F_sub⟩ := Metric.mem_nhds_iff.1
    (((hsm₂.contMDiffAt (exp₂.open_source.mem_nhds (hsrc₂_b (Metric.mem_ball_self hr₂b_pos)))).continuousAt).eventually
      ((D₂.orient.isOpen_chronologicalFuture (range D₂.marking.map)).mem_nhds (by rwa [hexp₂_0])))
  let ρ₀ : ℝ := min (min ρ₁ ρ₂) (min ρw ρ₂F)
  have hρ₀_pos : 0 < ρ₀ := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρw_pos hρ₂F_pos)
  have hρ₀_1 : ρ₀ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_2 : ρ₀ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₀_w : ρ₀ ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₀_2F : ρ₀ ≤ ρ₂F := (min_le_right _ _).trans (min_le_right _ _)
  have hball₁_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₁.source :=
    (Metric.ball_subset_ball (hρ₀_1.trans hρ₁_le)).trans hsrc₁_b
  have hball₂_src : Metric.ball (0 : Vec4) ρ₀ ⊆ exp₂.source :=
    (Metric.ball_subset_ball (hρ₀_2.trans hρ₂_le)).trans hsrc₂_b
  have hball₁_W : exp₁ '' Metric.ball (0 : Vec4) ρ₀ ⊆ Ww := by
    rintro _ ⟨y, hy, rfl⟩; exact hρw_sub (Metric.ball_subset_ball hρ₀_w hy)
  have hball₁_F : exp₁ '' Metric.ball (0 : Vec4) ρ₀ ⊆ D₁.orient.chronologicalFuture (range D₁.marking.map) :=
    fun q hq => (hW_sub (hball₁_W hq)).1
  have hball₂_F : exp₂ '' Metric.ball (0 : Vec4) ρ₀ ⊆ D₂.orient.chronologicalFuture (range D₂.marking.map) := by
    rintro _ ⟨y, hy, rfl⟩; exact hρ₂F_sub (Metric.ball_subset_ball hρ₀_2F hy)
  -- Helper: `exp₁ y ∈ C.map.source` for every `y ∈ ball 0 ρ₀` in the punctured closed past cone.
  have hcone_src (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀)
      (hpast : y 0 ≤ -‖(splitChart y).2‖) (hne : y ≠ 0) : exp₁ y ∈ C.map.source := by
    obtain ⟨hcau, hne_r⟩ := exp_mem_causalPast_of_pastCone D₁.metric D₁.orient exp₁ hρ₀_pos
      hball₁_src hsm₁ hgauss₁ hmax₁ (fun z hz => (hρ₁_ok z (Metric.ball_subset_ball hρ₀_1 hz)).2.2.2)
      hg₁_0 hy hpast hne
    rw [hexp₁_0] at hcau hne_r
    exact hpast_sub (exp₁ y) (D₁.orient.chronologicalFuture_subset_causalFuture _ (hball₁_F (mem_image_of_mem _ hy))) hcau hne_r
  -- Helper: `γ₁ (tstar - s) = exp₁ (-s • e₀)` for `0 ≤ s ≤ r₀`.
  let r₀ : ℝ := min (ρ₀ / 2) (min (tstar / 4) (min (ηs / 2) (ηt / 4)))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ₀_pos) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hγ₁_exp (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r₀) :
      γ₁ (tstar - s) = exp₁ ((-s) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    have hys_mem : (-r₀) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ Metric.ball (0 : Vec4) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonpos (by linarith),
        PiLp.norm_single, norm_one, mul_one]
      linarith [min_le_left (ρ₀ / 2) (min (tstar / 4) (min (ηs / 2) (ηt / 4)))]
    let γrev : ℝ → D₁.M := fun τ => γ₁ ((-r₀) * τ + tstar)
    have hgeo_rev : IsGeodesicOn DM₁ γrev (Ioo (-2 : ℝ) 2) := by
      have hr₀_t : r₀ ≤ tstar / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hr₀_η : r₀ ≤ ηt / 4 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hmaps : MapsTo (fun τ : ℝ => (-r₀) * τ + tstar) (Ioo (-2 : ℝ) 2) Iopen := fun τ hτ => by
        have hlo : (-r₀) * τ > -2 * r₀ := by
          have := mul_lt_mul_of_neg_left hτ.2 (neg_lt_zero.mpr hr₀_pos); linarith
        have hhi : (-r₀) * τ < 2 * r₀ := by
          have := mul_lt_mul_of_neg_left hτ.1 (neg_lt_zero.mpr hr₀_pos); linarith
        exact ⟨by linarith [hlo, hr₀_t, hηt_pos], by linarith [hhi, hr₀_η, hηt_pos]⟩
      exact (isGeodesicOn_mono hgeo₁ hIopen₁).affine_comp isOpen_Ioo isOpen_Ioo (-r₀) tstar hmaps
    let urev : TangentBundle 𝓘(ℝ, Vec4) D₁.M :=
      ⟨r₁, basisFrameEquiv b₁ ((-r₀) • EuclideanSpace.single 0 1)⟩
    have hinit_rev : tangentLift (E := Vec4) γrev 0 = urev := by
      have hv_eq : curveVelocity (I := 𝓘(ℝ, Vec4)) γrev 0 =
          (-r₀) • curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ tstar := by
        have hdγ := (hγ₁_sm.contMDiffAt (isOpen_Ioo.mem_nhds (by simpa using ht_I : (-r₀) * 0 + tstar ∈ Iopen))).mdifferentiableAt (by simp)
        have h := curveVelocity_affine_comp hdγ
        change curveVelocity (I := 𝓘(ℝ, Vec4)) (γ₁ ∘ fun s => (-r₀) * s + tstar) 0 = (-r₀) • curveVelocity γ₁ tstar
        rw [show (-r₀) * 0 + tstar = tstar from by ring] at h
        simpa only [neg_smul] using h
      have hrhs : basisFrameEquiv b₁ ((-r₀) • EuclideanSpace.single 0 1) =
          (-r₀) • curveVelocity (I := 𝓘(ℝ, Vec4)) γ₁ tstar := by
        rw [map_smul, basisFrameEquiv_single, hb₁_eq]
        exact congrArg ((-r₀) • ·) (hE₁_vel tstar ht_I)
      have h0 : γrev 0 = r₁ := by dsimp [γrev]; rw [mul_zero, zero_add]; exact hγ₁_t
      refine TotalSpace.ext h0 ?_
      have heq_v : (curveVelocity (I := 𝓘(ℝ, Vec4)) γrev 0 : Vec4) =
          (basisFrameEquiv b₁ ((-r₀) • EuclideanSpace.single 0 1) : Vec4) :=
        hv_eq.trans hrhs.symm
      exact heq_of_eq heq_v
    have hmax := maximalGeodesic_maximal DM₁ hreg₁ urev isOpen_Ioo ordConnected_Ioo
      (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hgeo_rev hinit_rev
    obtain ⟨⟨γr, hgr_geo, hgr_0, hgr_v, _, hgr_eq⟩, _, _⟩ :=
      hrad₁ ((-r₀) • EuclideanSpace.single 0 1) (hball₁_src hys_mem)
    have hinit_r : tangentLift (E := Vec4) γr 0 = urev := by
      refine TotalSpace.ext hgr_0 ?_
      have heq_v : (curveVelocity (I := 𝓘(ℝ, Vec4)) γr 0 : Vec4) =
          (basisFrameEquiv b₁ ((-r₀) • EuclideanSpace.single 0 1) : Vec4) := hgr_v
      exact heq_of_eq heq_v
    have hmax_r := maximalGeodesic_maximal DM₁ hreg₁ urev isOpen_Ioo ordConnected_Ioo
      (by norm_num : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2) hgr_geo hinit_r
    let τ := s / r₀
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hr₀_pos.le, (div_le_one hr₀_pos).2 hs.2⟩
    have hτ_oo : τ ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h1 : γrev τ = γr τ := (hmax.2 hτ_oo).symm.trans (hmax_r.2 hτ_oo)
    have h2 : γr τ = exp₁ (τ • ((-r₀) • EuclideanSpace.single 0 1)) :=
      hgr_eq τ ⟨by linarith [hτ.1], hτ.2⟩
    have heq : γrev τ = exp₁ (τ • ((-r₀) • EuclideanSpace.single 0 1)) := h1.trans h2
    have ht1 : (-r₀) * τ + tstar = tstar - s := by dsimp [τ]; field_simp [hr₀_pos.ne']; ring
    have heq := h1.trans h2
    have ht2 : τ • ((-r₀) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = (-s) • EuclideanSpace.single 0 1 := by
      rw [smul_smul]; congr 1; dsimp [τ]; field_simp [hr₀_pos.ne']
    dsimp only [γrev] at heq
    rwa [ht1, ht2] at heq
  have hmatch_open (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀)
      (hstrict : y 0 < -‖(splitChart y).2‖) : C.map (exp₁ y) = exp₂ y :=
    match_strict_past_cone C DM₁ DM₂ hreg₁ hreg₂ hcomp₁ htor₁ hcomp₂ htor₂
      rfl hIopen₁ htstar_pos ht_I hγ₁_sm hγ₂_sm hγ₁_t hγ₂_t hIsub_I hγ_eq_sub hpast_sub
      hE₁_par hE₂_par hE₁_match hE₁_gram hE₁_vel hu₁_fut
      (fun t ht => parallelTransport_preserves_futureTimelike D₁.orient DM₁ hreg₁ hcomp₁
        isOpen_Ioo ordConnected_Ioo hγ₁_sm h0_I ht
        (by change D₁.orient.FutureTimelikeAt (γ₁ 0) (b₀ 0); rw [hγ₁_0, hb₀_0]; exact hu₁_fut))
      hb₁_eq hb₂_eq hb₁_gram
      hρ₀_pos hball₁_src hball₂_src hexp₁_0 hsm₁ hmf₁_0 hrad₁ hrad₂
      hcw_atlas hr₁_cw hrw_pos hBw_sub hW_sub Fw hball₁_W
      hr₀_pos (min_le_left _ _) (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
      hγ₁_exp hcone_src y hy hstrict
  have hmatch_closed (y : Vec4) (hy : y ∈ Metric.ball (0 : Vec4) ρ₀)
      (hpast : y 0 ≤ -‖(splitChart y).2‖) (hne : y ≠ 0) :
      exp₁ y ∈ C.map.source ∧ C.map (exp₁ y) = exp₂ y :=
    match_closed_of_open C hρ₀_pos hball₁_src hball₂_src hsm₁ hsm₂ hcone_src hmatch_open y hy hpast hne
  exact ⟨r₁, r₂, exp₁, exp₂, ρ₀, hr₁_fr, hr₁_F, hr₂_fr, hr₂_F, hpast_sub,
    hρ₀_pos, hball₁_src, hball₂_src, hexp₁_0, hexp₂_0, hmax₁, hmax₂, hsm₁, hsm₂,
    hball₁_F, hball₂_F, hg₁_0, hg₂_0, hgauss₁, hgauss₂,
    fun y hy => hρ₁_ok y (Metric.ball_subset_ball hρ₀_1 hy),
    fun y hy => hρ₂_ok y (Metric.ball_subset_ball hρ₀_2 hy),
    hmatch_closed⟩

end NormalChartsMatch

end

end TruthMines.Core.Geometry.Lorentzian.MGHD
