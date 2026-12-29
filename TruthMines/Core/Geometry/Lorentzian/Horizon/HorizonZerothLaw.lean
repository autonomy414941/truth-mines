module

public import TruthMines.Core.Geometry.Lorentzian.Horizon.HorizonTransport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.LocallyConstant.Basic

/-! # The intrinsic Killing horizon zeroth law

Taking the trace of the genuine curvature operator gives exactly the
Ricci contraction, without an orthonormal frame or a fixed dimension.
A normal-line decomposition of the operator proves the surface-gravity
transport identity. In an Einstein spacetime with any constant Ricci
coefficient, its differential is zero: smoothness and connectedness
imply constant surface gravity on the embedded horizon.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle IsManifold
open scoped ContDiff Manifold Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingHorizon
open CurvatureOperator
variable {X E H M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [ChartedSpace X H] [IsManifold 𝓘(ℝ,X) ∞ H]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₕ" => 𝓘(ℝ,X)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative Iₘ E (TangentSpace Iₘ : M → Type _)
variable {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H)
variable (D : Conn) (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
  (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
variable (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)

/-- The exact horizon transport identity, including its Ricci source:
`dκ(v) = - Ric(K, di(v))` in the repository's curvature convention. -/
theorem surfaceGravity_derivative_eq_neg_ricci {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₕ q) :
    mvfderiv Iₕ (A.surfaceGravity D hc ht) q v =
      -ricciTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) := by
  let p := (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  let V := TangentSpace Iₘ p
  let t := mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v
  let k : V := (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) p
  let ℓ : V →ₗ[ℝ] ℝ := (G.toPseudoRiemannianMetric.form p k).toLinearMap
  let B : V →ₗ[ℝ] V := (((curvatureTensor D hs ht p).flip t).flip k).toLinearMap
  have hk : k ≠ 0 := (KillingHorizon.generator_ne_zero (X := X) (E := E) (M := M) (H := H) (G := G) A) q
  have hℓ : ∃ l : V, ℓ l ≠ 0 := by
    by_contra! h
    apply hk
    apply G.toPseudoRiemannianMetric.eq_of_form_eq
    intro w
    change ℓ w = G.toPseudoRiemannianMetric.form p 0 w
    rw [h,map_zero,zero_apply]
  obtain ⟨l,hl⟩ := hℓ
  let L : V := (ℓ l)⁻¹ • l
  have hL : ℓ L = 1 := by unfold L; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hl]
  let ρ : V →ₗ[ℝ] ℝ := (G.toPseudoRiemannianMetric.form p L).toLinearMap
  have hρ : ρ k = 1 := (G.toPseudoRiemannianMetric.symmetric p L k).trans hL
  let P : V →ₗ[ℝ] V := LinearMap.id - ℓ.smulRight L
  have hP (w : V) : ℓ (P w) = 0 := by
    change ℓ (w - ℓ w • L) = 0
    simp [map_sub,map_smul,smul_eq_mul,hL]
  have ht' : t ∈ A.tangent q := ⟨v,rfl⟩
  let f : V →ₗ[ℝ] ℝ := ρ.comp (B.comp P)
  have hline (w : V) : B (P w) ∈ ℝ ∙ k :=
    A.curvature_tangent_generator_line D hs hc ht q (P w) t
      ((A.tangent_iff_normal q _).2 (hP w)) ht'
  have eqB : B = f.smulRight k + ℓ.smulRight (B L) := by
    ext1 w
    have h := hline w
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    have expr : B (P w) = f w • k := by
      have e := congrArg ρ ha
      change ρ (a • k) = f w at e
      rw [map_smul,smul_eq_mul,hρ,mul_one] at e
      rw [← e,ha]
    change B w = f w • k + ℓ w • B L
    rw [← expr]
    change B w = B (w - ℓ w • L) + ℓ w • B L
    rw [map_sub,map_smul]
    abel
  have hsk := curvatureTensor_metric_skew G.toPseudoRiemannianMetric D hc hs ht p L t k k
  have hsource : ℓ (B L) = 0 := by
    change G.toPseudoRiemannianMetric.form p k (curvatureTensor D hs ht p L t k) = 0
    rw [G.toPseudoRiemannianMetric.symmetric p]
    linarith only [hsk]
  have hPk : P k = k := by
    change k - ℓ k • L = k
    rw [show ℓ k = 0 from (KillingHorizon.generator_null (X := X) (E := E) (M := M) (H := H) (G := G) A) q,zero_smul,sub_zero]
  have hB : B k = -(mvfderiv Iₕ (A.surfaceGravity D hc ht) q v) • k := by
    change curvatureTensor D hs ht p k t k = _
    have sk : curvatureTensor D hs ht p k t k = -curvatureTensor D hs ht p t k k :=
      curvature_skew D (extend E k) (extend E t) (extend E k) p
    rw [sk,A.curvature_generator_surfaceGravity D hs hc ht q v,neg_smul]
  have hf : f k = -(mvfderiv Iₕ (A.surfaceGravity D hc ht) q v) := by
    change ρ (B (P k)) = _
    rw [hPk,hB,map_smul,smul_eq_mul,hρ,mul_one]
  have htrace : LinearMap.trace ℝ V B = -(mvfderiv Iₕ (A.surfaceGravity D hc ht) q v) := by
    rw [eqB,map_add,LinearMap.trace_smulRight,LinearMap.trace_smulRight,hf,hsource,add_zero]
  change _ = -LinearMap.trace ℝ V B
  rw [htrace,neg_neg]

/-- The generator flow leaves surface gravity unchanged, even before imposing
any field equation. This is the repeated-direction curvature identity. -/
theorem surfaceGravity_generator_derivative {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (q : H) (v : TangentSpace Iₕ q)
    (hv : mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v = (KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) :
    mvfderiv Iₕ (A.surfaceGravity D hc ht) q v = 0 := by
  have h := A.curvature_generator_surfaceGravity D hs hc ht q v
  rw [hv] at h
  have sk : curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) =
      -curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) :=
    curvature_skew D (extend E ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))) (extend E ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))) (extend E ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)
  have hz : curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) = 0 := by
    let R := curvatureTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q))
    have hh : (2 : ℝ) • R = 0 := by
      rw [two_smul]
      exact (congrArg (fun x => x + R) sk).trans (neg_add_cancel R)
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  rw [hz] at h
  exact (smul_eq_zero.mp h.symm).resolve_right ((KillingHorizon.generator_ne_zero (X := X) (E := E) (M := M) (H := H) (G := G) A) q)

/-- The differential of κ is zero when the spacetime is Einstein, with an
arbitrary Ricci coefficient (in particular any cosmological constant).
The metric is not assumed Ricci-flat. -/
theorem surfaceGravity_derivative_zero_of_einstein {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (lam : ℝ) (hEin : ∀ p : M, ricciTensor D hs ht p = lam • G.form p)
    (q : H) : mvfderiv Iₕ (A.surfaceGravity D hc ht) q = 0 := by
  ext1 v
  rw [A.surfaceGravity_derivative_eq_neg_ricci D hs hc ht q v,hEin]
  simp only [smul_apply,smul_eq_mul]
  have hz : G.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) = 0 :=
    (A.tangent_iff_normal q _).1 ⟨v,rfl⟩
  rw [hz,mul_zero,neg_zero,zero_apply]

/-- The geometric zeroth law on a connected regular Killing horizon whose
Ricci contraction with the generator vanishes on its actual tangent space.
This is the exact horizon condition furnished, for example, by an Einstein
metric for arbitrary cosmological constant. -/
theorem surfaceGravity_const_of_tangential_ricci_zero {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) [PreconnectedSpace H]
    (hR : ∀ q : H, ∀ v : TangentSpace Iₕ q,
      ricciTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) = 0)
    (q r : H) :
    A.surfaceGravity D hc ht q = A.surfaceGravity D hc ht r := by
  let κ := A.surfaceGravity D hc ht
  have hκ := A.surfaceGravity_smooth D hs hc ht
  have hz (s : H) : mvfderiv Iₕ κ s = 0 := by
    ext1 v
    rw [A.surfaceGravity_derivative_eq_neg_ricci D hs hc ht s v,hR s v,neg_zero,zero_apply]
  have hlocal : IsLocallyConstant κ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    let c := chartAt X s
    let y := c s
    have hc' : c ∈ IsManifold.maximalAtlas Iₕ ∞ H := chart_mem_maximalAtlas s
    have hp : s ∈ c.source := mem_chart_source X s
    have hy : y ∈ c.target := c.map_source hp
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp c.open_target y hy
    let F : X → ℝ := κ ∘ c.symm
    have hd (z : X) (h : z ∈ Metric.ball y δ) : DifferentiableAt ℝ F z :=
      (contMDiffAt_iff_contDiffAt.mp (hκ.contMDiffAt.comp z
        (contMDiffAt_symm_of_mem_maximalAtlas hc' (hsub h)))).differentiableAt (by simp)
    have hF (z : X) (h : z ∈ Metric.ball y δ) : fderiv ℝ F z = 0 := by
      have e : mvfderiv 𝓘(ℝ,X) F z = 0 := by
        ext1 w
        have ch := mvfderiv_comp_apply z (hκ.contMDiffAt.mdifferentiableAt (by simp))
          ((contMDiffAt_symm_of_mem_maximalAtlas hc' (hsub h)).mdifferentiableAt (by simp)) w
        change mvfderiv 𝓘(ℝ,X) F z w = mvfderiv Iₕ κ (c.symm z)
          (mfderiv 𝓘(ℝ,X) Iₕ (c.symm : X → H) z w) at ch
        rw [hz,zero_apply] at ch
        exact ch
      rwa [mvfderiv_eq_fderiv] at e
    have eq (z : X) (h : z ∈ Metric.ball y δ) : F z = F y :=
      Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball y δ).isPreconnected
        (fun z hz' => (hd z hz').differentiableWithinAt) (fun z hz' => hF z hz')
        h (Metric.mem_ball_self hδ)
    have nb : ∀ᶠ z in 𝓝 s, c z ∈ Metric.ball y δ :=
      (c.continuousAt hp).eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    filter_upwards [nb,c.open_source.mem_nhds hp] with z hz' hz''
    have e := eq (c z) hz'
    change κ (c.symm (c z)) = κ (c.symm (c s)) at e
    rwa [c.left_inv hz'',c.left_inv hp] at e
  exact hlocal.apply_eq_of_preconnectedSpace q r


/-- The connected regular Killing horizon has constant surface gravity if and
only if its true Ricci contraction with the generator vanishes in each
actual tangent direction. -/
theorem surfaceGravity_const_iff_tangential_ricci_zero {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) [PreconnectedSpace H] :
    (∀ q r : H, A.surfaceGravity D hc ht q = A.surfaceGravity D hc ht r) ↔
      ∀ q : H, ∀ v : TangentSpace Iₕ q,
        ricciTensor D hs ht ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q)) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) q v) = 0 := by
  constructor
  · intro h q v
    have eq : A.surfaceGravity D hc ht = fun _ => A.surfaceGravity D hc ht q := funext fun r => h r q
    have e := A.surfaceGravity_derivative_eq_neg_ricci D hs hc ht q v
    rw [eq,mvfderiv_const,zero_apply] at e
    linarith only [e]
  · exact A.surfaceGravity_const_of_tangential_ricci_zero D hs hc ht

/-- The zeroth law on every connected, regular embedded Killing horizon of
an Einstein spacetime, in arbitrary finite dimension and with any Λ. -/
theorem surfaceGravity_const_of_einstein {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) [PreconnectedSpace H]
    (lam : ℝ) (hEin : ∀ p : M, ricciTensor D hs ht p = lam • G.form p) (q r : H) :
    A.surfaceGravity D hc ht q = A.surfaceGravity D hc ht r := by
  apply A.surfaceGravity_const_of_tangential_ricci_zero D hs hc ht
  intro s v
  rw [hEin]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  have hz : G.form ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s) ((KillingHorizon.generator (X := X) (E := E) (M := M) (H := H) (G := G) A) ((KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s)) (mfderiv Iₕ Iₘ (KillingHorizon.map (X := X) (E := E) (M := M) (H := H) (G := G) A) s v) = 0 :=
    (A.tangent_iff_normal s _).1 ⟨v,rfl⟩
  rw [hz,mul_zero]

/-- Arbitrary cosmological vacuum is a direct application of the real
trace-reversed Einstein equation and the intrinsic horizon zeroth law.
Dimension two is excluded only at the trace reversal, not at the
geometric curvature transport identity. -/
theorem surfaceGravity_const_of_cosmological_vacuum {G : LorentzianMetric Iₘ M} (A : KillingHorizon (X := X) G H) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn (I := Iₘ)
      (V := (TangentSpace Iₘ : M → Type _)) E ∞ D.toFun U)
    (hc : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) [PreconnectedSpace H]
    (Λ κ : ℝ) (hn : Module.finrank ℝ E ≠ 2)
    (hEin : G.EinsteinEquation D hs ht Λ κ (fun _ => 0)) (q r : H) :
    A.surfaceGravity D hc ht q = A.surfaceGravity D hc ht r := by
  have hRic : ∀ p : M, ricciTensor D hs ht p = (2*Λ/((Module.finrank ℝ E : ℝ)-2)) • G.form p := by
    intro p
    have e := ((G.einsteinEquation_iff_traceReversed D hs ht Λ κ (fun _ => 0) hn).1 hEin) p
    rw [e]
    ext u v
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.zero_apply,
      smul_eq_mul,map_zero,mul_zero,zero_mul,sub_zero,zero_add]
  exact A.surfaceGravity_const_of_einstein D hs hc ht _ hRic q r

end TruthMines.Core.Geometry.Lorentzian.KillingHorizon
