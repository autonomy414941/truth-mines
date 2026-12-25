module

public import TruthMines.Core.Geometry.Lorentzian.MGHD.GluedManifold
public import TruthMines.Core.Geometry.Lorentzian.MGHD.LinearWaveExistence
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.GaussLemma
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.Whitehead
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.MGHD.ParallelFrame
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.CausalEscape

/-!
# Hausdorffness of the glued manifold for a maximal common subdevelopment

Given two globally hyperbolic vacuum Einstein developments `D₁ D₂ : GHDevelopment a V`
(with `finrank ℝ V = 4`) and a maximal common globally hyperbolic subdevelopment
`C : CommonSubdev D₁ D₂` (provided by `exists_maximal_common_subdev`), this module
proves that the glued quotient `GluedSpace C` is Hausdorff (`T2Space`), following
Choquet-Bruhat--Geroch (1969, *Comm. Math. Phys.* 14:329--335), Ringström
(*The Cauchy Problem in General Relativity*, Ch. 16), and Sbierski (2016,
*Ann. Henri Poincaré* 17:1671--1719).

To keep `TruthMines/Core/Geometry/Lorentzian/MGHD/` strictly acyclic (no upward
imports into `TruthMines/BlackHoleUniqueness/`), the harmonic-gauge vacuum
reduction is passed as the interface `HarmonicVacuumWaveSystem m`, using only
Core `metricInChart`, `AtlasChart.connectionSymbol`, and
`Analysis.HyperbolicPDE.Quasilinear`. It is instantiated unconditionally for
`m = 10` in `TruthMines/VacuumTrappedSurfaces/MaximalVacuumDevelopment.lean`.
-/

@[expose] public section

open Set Filter Bundle
open scoped Topology Manifold ContDiff BigOperators Matrix

namespace TruthMines.Core.Geometry.Lorentzian.MGHD

noncomputable section
set_option autoImplicit false

universe uM uX uS uV

section WaveInterface

/-- Interface asserting that in any 4D harmonic coordinate chart, the native
vacuum Einstein equation `Ric = 0` reduces to a regular quasilinear wave system
for `m` metric coordinates whose principal symbol is the inverse metric matrix.
Instantiated unconditionally for `m = 10` in
`TruthMines.VacuumTrappedSurfaces.MaximalVacuumDevelopment`. -/
structure HarmonicVacuumWaveSystem (m : ℕ) where
  dom : Set (Vec4 × EuclideanSpace ℝ (Fin m))
  open_dom : IsOpen dom
  principal : Analysis.HyperbolicPDE.Quasilinear.Principal m
  source : Analysis.HyperbolicPDE.Quasilinear.Source m
  principal_smooth : ∀ a b, ContDiffOn ℝ 1 (fun z => principal z a b) dom
  principal_symm : ∀ z ∈ dom, (principal z).IsSymm
  source_smooth : ContDiffOn ℝ 1 source {q | (q.1, q.2.1) ∈ dom}
  pack : Matrix (Fin 4) (Fin 4) ℝ → EuclideanSpace ℝ (Fin m)
  unpack : EuclideanSpace ℝ (Fin m) → Matrix (Fin 4) (Fin 4) ℝ
  pack_smooth : ContDiff ℝ ∞ (fun g : Fin 4 → Fin 4 → ℝ => pack (Matrix.of g))
  unpack_pack_symm : ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.IsSymm → unpack (pack g) = g
  mem_dom_of_nondeg : ∀ (y : Vec4) (g : Matrix (Fin 4) (Fin 4) ℝ),
    g.IsSymm → g.det ≠ 0 → (y, pack g) ∈ dom
  principal_eq_inv : ∀ (y : Vec4) (g : Matrix (Fin 4) (Fin 4) ℝ),
    g.IsSymm → g.det ≠ 0 → principal (y, pack g) = g⁻¹
  vacuum_wave :
    ∀ {M : Type uM} [TopologicalSpace M] [ChartedSpace Vec4 M]
      [IsManifold 𝓘(ℝ, Vec4) ∞ M]
      (G : LorentzianMetric 𝓘(ℝ, Vec4) M), G.IsVacuum →
      ∀ (c : OpenPartialHomeomorph M Vec4), c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M →
      ∀ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)),
        G.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
      ∀ (W : Set Vec4), IsOpen W → W ⊆ c.target →
      (∀ y ∈ W, ∀ k : Fin 4,
        ∑ a : Fin 4, ∑ b : Fin 4,
          (Matrix.of fun i j =>
            AtlasChart.metricInChart G.toPseudoRiemannianMetric c y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹ a b *
          (AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis c D (c.symm y)
            (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) k = 0) →
      ∀ y ∈ W,
        Analysis.HyperbolicPDE.Quasilinear.WaveEquation principal source
          (fun z => pack (Matrix.of fun i j =>
            AtlasChart.metricInChart G.toPseudoRiemannianMetric c z
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) y

/-- Matrix representation of `metricInChart` in the standard `EuclideanSpace` basis. -/
def metricMatInChart {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : PseudoRiemannianMetric 𝓘(ℝ, Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (y : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    AtlasChart.metricInChart G c y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem metricMatInChart_symm {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : PseudoRiemannianMetric 𝓘(ℝ, Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (y : Vec4) :
    (metricMatInChart G c y).IsSymm := by
  ext i j
  change AtlasChart.metricInChart G c y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) =
    AtlasChart.metricInChart G c y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  unfold AtlasChart.metricInChart
  simp only
  exact G.symmetric (c.symm y) _ _

theorem metricMatInChart_det_ne_zero {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : PseudoRiemannianMetric 𝓘(ℝ, Vec4) M)
    (c : OpenPartialHomeomorph M Vec4) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M)
    {y : Vec4} (hy : y ∈ c.target) :
    (metricMatInChart G c y).det ≠ 0 := by
  intro hdet
  have hsing : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ (metricMatInChart G c y).mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := hsing
  let w : Vec4 := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun h => hv_ne (funext fun i => congrFun (congrArg WithLp.ofLp h) i)
  have hw_eq : w = ∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [w, EuclideanSpace.single, Pi.single_apply]
  have hA := AtlasChart.deriv_invertible c hc (c.map_target hy)
  let p := c.symm y
  have hAp : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse w ≠ 0 := fun h0 => by
    have := congrArg (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p) h0
    have hsi : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p) ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse w) = w :=
      hA.self_apply_inverse w
    rw [hsi, map_zero] at this
    exact hw_ne this
  have hdeg : G.form p ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse w) = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have hcu : (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4) =
        ∑ i : Fin 4, (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4).ofLp i • EuclideanSpace.single i (1 : ℝ) :=
      WithLp.ofLp_injective 2 (funext fun j => by simp [EuclideanSpace.single, Pi.single_apply])
    have hu_eq : u = (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse
        (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u) := (hA.inverse_apply_self u).symm
    let Ainv : Vec4 →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) p := (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse
    let B : TangentSpace 𝓘(ℝ, Vec4) p →L[ℝ] ℝ := G.form p (Ainv w)
    have hrew : B u = ∑ i : Fin 4, (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4).ofLp i *
        B (Ainv (EuclideanSpace.single i 1)) := by
      let L : Vec4 →L[ℝ] ℝ := B.comp Ainv
      have hL : B u = L (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4) :=
        congrArg B hu_eq
      rw [hL]; conv_lhs => rw [hcu]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        have hs : L ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4).ofLp i • EuclideanSpace.single i (1 : ℝ)) =
            (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p u : Vec4).ofLp i * L (EuclideanSpace.single i (1 : ℝ)) := by
          rw [map_smul, smul_eq_mul]
        exact hs
    rw [zero_apply]
    change B u = 0
    rw [hrew]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hrow := congrFun hv_zero i
    change ∑ j : Fin 4, AtlasChart.metricInChart G c y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v j = 0 at hrow
    have hpair : G.form p ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse w)
        ((mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) c p).inverse (EuclideanSpace.single i 1)) = 0 := by
      change AtlasChart.metricInChart G c y w (EuclideanSpace.single i 1) = 0
      rw [hw_eq, map_sum, sum_apply]
      calc
        ∑ j : Fin 4, AtlasChart.metricInChart G c y (v j • EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
            = ∑ j : Fin 4, AtlasChart.metricInChart G c y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
              congr 1; unfold AtlasChart.metricInChart; exact G.symmetric (c.symm y) _ _
        _ = 0 := hrow
    change _ * B (Ainv (EuclideanSpace.single i 1)) = 0
    rw [show B (Ainv (EuclideanSpace.single i 1)) = 0 from hpair, mul_zero]
  exact hAp (G.nondegenerate p (by rwa [map_zero]))

end WaveInterface

section TimeReversal

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

private theorem contMDiffAt_neg_section
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : M → Type*} [∀ x, AddCommGroup (Z x)] [∀ x, TopologicalSpace (Z x)] [∀ x, Module ℝ (Z x)]
    [TopologicalSpace (TotalSpace F Z)] [FiberBundle F Z] [VectorBundle ℝ F Z]
    {s : ∀ x, Z x} {x₀ : M}
    (hs : ContMDiffAt 𝓘(ℝ, E) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (s x)) x₀) :
    ContMDiffAt 𝓘(ℝ, E) (ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (-(s x))) x₀ := by
  rw [contMDiffAt_section] at hs ⊢
  refine hs.neg.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt F Z x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F Z x₀)] with x hx
  change ((trivializationAt F Z x₀) ⟨x, -(s x)⟩).2 = -((trivializationAt F Z x₀) ⟨x, s x⟩).2
  exact ((trivializationAt F Z x₀).linear ℝ hx).map_neg (s x)

/-- Reverse the sign of the prescribed second fundamental form on vacuum initial data.
Both the Hamiltonian constraint (quadratic in `K`) and the momentum constraint
(linear in `K`) remain satisfied. -/
def negSecondData (a : VacuumInitialData X S) : VacuumInitialData X S where
  metric := a.metric
  positive := a.positive
  second := fun s => -(a.second s)
  second_smooth := by
    have hneg := a.second_smooth
    intro s
    exact (contMDiffAt_neg_section (hneg s))
  second_symmetric := fun s u v => by
    simp [a.second_symmetric s u v]
  constraints := by
    obtain ⟨C, ht, hs, hcomp, hcon⟩ := a.constraints
    refine ⟨C, ht, hs, hcomp, fun s b ob => ?_⟩
    obtain ⟨hham, hmom⟩ := hcon s b ob
    have hmean_fun : a.metric.meanCurvature (fun q => -(a.second q)) =
        fun q => -a.metric.meanCurvature a.second q := funext fun q => by
      unfold PseudoRiemannianMetric.meanCurvature
      have hshape : (a.metric.shapeCLM (fun r => -(a.second r)) q).toLinearMap =
          -(a.metric.shapeCLM a.second q).toLinearMap := by
        ext u
        change (a.metric.form q).inverse (-(a.second q u)) = -((a.metric.form q).inverse (a.second q u))
        exact map_neg _ _
      rw [hshape, map_neg]
    have hmean_neg : a.metric.meanCurvature (fun q => -(a.second q)) s =
        -a.metric.meanCurvature a.second s := congrFun hmean_fun s
    refine ⟨?_, fun v => ?_⟩
    · rw [hmean_neg, neg_sq]
      convert hham using 1
      simp
    · have hcov_neg (u w : TangentSpace 𝓘(ℝ, X) s) (z : TangentSpace 𝓘(ℝ, X) s) :
          SpacelikeMarking.covariantSecondFormAt C (fun q => -(a.second q)) s u w z =
            -SpacelikeMarking.covariantSecondFormAt C a.second s u w z := by
        unfold SpacelikeMarking.covariantSecondFormAt SpacelikeMarking.covariantSecondFormAlong
        simp only [neg_apply]
        have hmv : mvfderiv 𝓘(ℝ, X) (-(fun q => a.second q (FiberBundle.extend X w q) (FiberBundle.extend X z q))) s (FiberBundle.extend X u s) =
            -mvfderiv 𝓘(ℝ, X) (fun q => a.second q (FiberBundle.extend X w q) (FiberBundle.extend X z q)) s (FiberBundle.extend X u s) := by
          unfold mvfderiv; rw [mfderiv_neg]; rfl
        rw [show (fun q => -(a.second q (FiberBundle.extend X w q) (FiberBundle.extend X z q))) =
          -(fun q => a.second q (FiberBundle.extend X w q) (FiberBundle.extend X z q)) from rfl, hmv]
        ring
      have hd_neg : mvfderiv 𝓘(ℝ, X) (a.metric.meanCurvature (fun q => -(a.second q))) s v =
          -mvfderiv 𝓘(ℝ, X) (a.metric.meanCurvature a.second) s v := by
        rw [hmean_fun]
        unfold mvfderiv
        change (mfderiv 𝓘(ℝ, X) 𝓘(ℝ, ℝ) (-a.metric.meanCurvature a.second) s) v = _
        rw [mfderiv_neg]; rfl
      have hsum : (∑ i, SpacelikeMarking.covariantSecondFormAt C (fun q => -(a.second q)) s (b i) (b i) v) =
          -∑ i, SpacelikeMarking.covariantSecondFormAt C a.second s (b i) (b i) v := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hcov_neg (b i) (b i) v
      rw [hsum, hd_neg]
      linarith [hmom v]

/-- Time-reversal of a `GHDevelopment`, negating the time orientation, unit normal,
and prescribed second fundamental form. -/
def GHDevelopment.timeReverse {a : VacuumInitialData X S}
    (D : GHDevelopment.{uM, uX, uS, uV} a V) :
    GHDevelopment.{uM, uX, uS, uV} (negSecondData a) V where
  M := D.M
  top := D.top
  charted := D.charted
  manifold := D.manifold
  t2 := D.t2
  secondCountable := D.secondCountable
  connected := D.connected
  metric := D.metric
  vacuum := D.vacuum
  orient := reverseTime D.orient
  marking :=
    { map := D.marking.map
      embedded := D.marking.embedded
      normal := fun s => -(D.marking.normal s)
      smoothNormal := by
        intro s
        have hs := D.marking.smoothNormal s
        rw [Bundle.contMDiffAt_totalSpace] at hs ⊢
        refine ⟨hs.1, hs.2.neg.congr_of_eventuallyEq ?_⟩
        filter_upwards [hs.1.continuousAt.preimage_mem_nhds
          ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.marking.map s)).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.marking.map s)))] with x hx
        change ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.marking.map s)) ⟨D.marking.map x, -(D.marking.normal x)⟩).2 =
          -((trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.marking.map s)) ⟨D.marking.map x, D.marking.normal x⟩).2
        exact ((trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.marking.map s)).linear ℝ hx).map_neg (D.marking.normal x)
      unit := fun s => by simp [D.marking.unit s]
      orth := fun s v => by simp [D.marking.orth s v]
      spacelike := D.marking.spacelike }
  future_normal := fun s => by
    change D.metric.form (D.marking.map s) (-(D.orient.field (D.marking.map s))) (-(D.marking.normal s)) < 0
    simp only [map_neg, neg_apply, neg_neg]
    exact D.future_normal s
  first_form := D.first_form
  second_form := fun D' hG' ht' p v W Y hW hY yEq => by
    change D.metric.form (D.marking.map p) (-(D.marking.normal p)) _ = -(a.second p v (W p))
    rw [map_neg, neg_apply, D.second_form D' hG' ht' p v W Y hW hY yEq]
  achronal := reverseTime_achronal D.orient D.achronal
  cauchy := reverseTime_isCauchyOn D.orient D.cauchy
  stronglyCausal := reverseTime_stronglyCausal D.orient D.stronglyCausal
  compactDiamonds := fun p q => by
    rw [reverseTime_causalDiamond D.orient p q]
    exact D.compactDiamonds q p

/-- Time-reversal of a `CommonSubdev`. -/
def CommonSubdev.timeReverse {a : VacuumInitialData X S}
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂) :
    CommonSubdev D₁.timeReverse D₂.timeReverse where
  map := C.map
  isometry := C.isometry
  preserves_orient := fun x hx => by
    let _ := D₁.top; let _ := D₁.charted; let _ := D₂.top; let _ := D₂.charted
    let f₁ : V := D₁.orient.field x
    let f₂ : V := D₂.orient.field (C.map x)
    let L : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map x
    let B : V →L[ℝ] V →L[ℝ] ℝ := D₂.metric.form (C.map x)
    change B (-f₂) (L (-f₁)) < 0
    rw [L.map_neg, B.map_neg, neg_apply, (B f₂).map_neg, neg_neg]
    exact C.preserves_orient x hx
  marking_sub := C.marking_sub
  fixes_marking := C.fixes_marking
  fixes_normal := fun s => by
    let n₁ : TangentSpace 𝓘(ℝ, V) (D₁.marking.map s) := D₁.marking.normal s
    let n₂ : TangentSpace 𝓘(ℝ, V) (D₂.marking.map s) := D₂.marking.normal s
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map (D₁.marking.map s) (-n₁) : V) = ((-n₂ : TangentSpace 𝓘(ℝ, V) (D₂.marking.map s)) : V)
    rw [(mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) C.map (D₁.marking.map s)).map_neg n₁]
    exact congrArg Neg.neg (C.fixes_normal s)
  cauchy_source := reverseTime_isCauchyOn D₁.orient C.cauchy_source
  cauchy_target := reverseTime_isCauchyOn D₂.orient C.cauchy_target

end TimeReversal

section ExactHyperboloid

/-- **Exact Gauss-lemma hyperboloid coercivity.**
In normal coordinates at `r₁` with `g(0) = diag(-1, 1, 1, 1)`, let
`r_τ(y) = ‖spacePart y‖² - (y 0 - τ)² + c` with `τ = (11/10) √c`.
By `intrinsic_gauss_lemma` (`g(y)(y, w) = η(y, w)` identically for all `y, w`),
both the quadratic term `g⁻¹(y)(dr, dr) = 4 (‖x‖² - t²)` and the cross term
`g⁻¹(y)(dr, dt) = 2 t` hold *with zero curvature error*, yielding
`g⁻¹(y)(dr_τ, dr_τ) ≤ -2 c < 0` uniformly for *all* `c > 0` on any fixed ball
where `|g⁻¹(y) 0 0 + 1| ≤ 1/4`. -/
theorem exact_hyperboloid_spacelike
    {gMat gInv : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {y : Vec4}
    (hinv : gMat y * gInv y = 1)
    (hg_sym : (gMat y).IsSymm)
    (hsym : (gInv y).IsSymm)
    (hgauss : ∀ w : Fin 4 → ℝ,
      matQuad (gMat y) (fun a => y a) w = matQuad minkowskiMat (fun a => y a) w)
    (hg00 : |gInv y 0 0 + 1| ≤ 1 / 4)
    {c τ : ℝ} (hc : 0 < c) (hτ_def : τ ^ 2 = (121 / 100 : ℝ) * c)
    (hy_neg : y 0 < τ)
    (hφ0 : (∑ i : Fin 3, (y i.succ) ^ 2) - (y 0 - τ) ^ 2 + c = 0) :
    let φ : Vec4 → ℝ := fun z => (∑ i : Fin 3, (z i.succ) ^ 2) - (z 0 - τ) ^ 2 + c
    0 < partialDeriv φ 0 y ∧
      matQuad (gInv y) (fun a => partialDeriv φ a y) (fun a => partialDeriv φ a y) < 0 := by
  intro φ
  have hpd0 : partialDeriv φ 0 y = -2 * (y 0 - τ) := by
    have h1 : HasFDerivAt φ
        ((∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) -
          (2 * (y 0 - τ)) • (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ)) y := by
      have hs : HasFDerivAt (fun z : Vec4 => ∑ i : Fin 3, (z i.succ) ^ 2)
          (∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) y := by
        simpa using HasFDerivAt.fun_sum fun (i : Fin 3) _ =>
          ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
      have ht : HasFDerivAt (fun z : Vec4 => (z 0 - τ) ^ 2)
          ((2 * (y 0 - τ)) • (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ)) y := by
        simpa using (((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const τ).pow 2
      simpa [φ] using (hs.sub ht).add_const c
    unfold partialDeriv
    rw [h1.fderiv]
    simp [EuclideanSpace.single, Fin.succ_ne_zero]
  have hpds (j : Fin 3) : partialDeriv φ j.succ y = 2 * y j.succ := by
    have h1 : HasFDerivAt φ
        ((∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) -
          (2 * (y 0 - τ)) • (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ)) y := by
      have hs : HasFDerivAt (fun z : Vec4 => ∑ i : Fin 3, (z i.succ) ^ 2)
          (∑ i : Fin 3, (2 * y i.succ) • (EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ)) y := by
        simpa using HasFDerivAt.fun_sum fun (i : Fin 3) _ =>
          ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
      have ht : HasFDerivAt (fun z : Vec4 => (z 0 - τ) ^ 2)
          ((2 * (y 0 - τ)) • (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ)) y := by
        simpa using (((EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).hasFDerivAt (x := y)).sub_const τ).pow 2
      simpa [φ] using (hs.sub ht).add_const c
    unfold partialDeriv
    rw [h1.fderiv]
    simp [EuclideanSpace.single, Fin.succ_inj, Fin.succ_ne_zero]
  refine ⟨by rw [hpd0]; linarith, ?_⟩
  -- Decompose dφ = dr + 2 τ e₀ where dr = 2 η y
  let dr : Fin 4 → ℝ := fun a => 2 * (minkowskiMat.mulVec (fun b => y b)) a
  let e0 : Fin 4 → ℝ := fun a => if a = 0 then 1 else 0
  have hdφ_eq : (fun a => partialDeriv φ a y) = fun a => dr a + 2 * τ * e0 a := by
    funext a
    refine Fin.cases ?_ ?_ a
    · simp only [dr, e0, ↓reduceIte, mul_one, Matrix.mulVec, dotProduct, minkowskiMat,
        Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        Fin.cons_zero, hpd0]; ring
    · intro j
      simp only [dr, e0, Fin.succ_ne_zero, ↓reduceIte, mul_zero, add_zero, Matrix.mulVec,
        dotProduct, minkowskiMat, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, Fin.cons_succ, one_mul, hpds j]
  -- Exact Gauss identity: gInv * dr = 2 y
  have hg_vec (b : Fin 4) : (gMat y).mulVec (fun a => y a) b = (minkowskiMat.mulVec (fun a => y a)) b := by
    have h := hgauss (fun a => if a = b then 1 else 0)
    simp only [matQuad, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    change ∑ a, gMat y b a * y a = ∑ a, minkowskiMat b a * y a
    have h1 : (∑ a, gMat y b a * y a) = ∑ a, gMat y a b * y a :=
      Finset.sum_congr rfl fun a _ => by rw [hg_sym.apply a b]
    have h2 : (∑ a, minkowskiMat b a * y a) = ∑ a, minkowskiMat a b * y a :=
      Finset.sum_congr rfl fun a _ => by
        by_cases hab : a = b
        · subst hab; rfl
        · simp [minkowskiMat, hab, Ne.symm hab]
    rw [h1, h2]; simpa only [ite_true] using h
  have hinv_sym_mul : gInv y * gMat y = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 4))).1 hinv
  have hinv_dr : (gInv y).mulVec dr = fun a => 2 * y a := by
    have hdr_eq : dr = (2 : ℝ) • (gMat y).mulVec (fun a => y a) := by
      funext b; simp [dr, hg_vec b]
    rw [hdr_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_sym_mul, Matrix.one_mulVec]
    rfl
  -- Expand quadratic form
  have hexp : matQuad (gInv y) (fun a => dr a + 2 * τ * e0 a) (fun a => dr a + 2 * τ * e0 a) =
      matQuad (gInv y) dr dr + 4 * τ * dotProduct dr ((gInv y).mulVec e0) +
        4 * τ ^ 2 * gInv y 0 0 := by
    have hsym_e : ∀ a b, gInv y a b = gInv y b a := fun a b => hsym.apply b a
    have h1 : matQuad (gInv y) (fun a => dr a + 2 * τ * e0 a) (fun a => dr a + 2 * τ * e0 a) =
        (∑ a, dr a * ((gInv y).mulVec dr a)) +
        4 * τ * (∑ a, dr a * ((gInv y).mulVec e0 a)) +
        4 * τ ^ 2 * (∑ a, e0 a * ((gInv y).mulVec e0 a)) := by
      have hcomm : (∑ a, ∑ b, gInv y a b * e0 a * dr b) = ∑ a, ∑ b, gInv y a b * dr a * e0 b := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [hsym_e b a]; ring
      unfold matQuad Matrix.mulVec dotProduct
      simp only [Finset.mul_sum]
      calc
        ∑ a, ∑ b, gInv y a b * (dr a + 2 * τ * e0 a) * (dr b + 2 * τ * e0 b)
            = (∑ a, ∑ b, gInv y a b * dr a * dr b) +
              2 * τ * (∑ a, ∑ b, gInv y a b * dr a * e0 b) +
              2 * τ * (∑ a, ∑ b, gInv y a b * e0 a * dr b) +
              4 * τ ^ 2 * (∑ a, ∑ b, gInv y a b * e0 a * e0 b) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ a, ∑ b, gInv y a b * dr a * dr b) +
              4 * τ * (∑ a, ∑ b, gInv y a b * dr a * e0 b) +
              4 * τ ^ 2 * (∑ a, ∑ b, gInv y a b * e0 a * e0 b) := by rw [hcomm]; ring
        _ = _ := by
              refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    have hq_dr : matQuad (gInv y) dr dr = ∑ a, dr a * ((gInv y).mulVec dr a) := by
      unfold matQuad Matrix.mulVec dotProduct
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have he0_q : (∑ a, e0 a * ((gInv y).mulVec e0 a)) = gInv y 0 0 := by
      simp [e0, Matrix.mulVec, dotProduct]
    rw [h1, hq_dr, he0_q]; rfl
  -- Evaluate the two exact Gauss terms
  have hterm1 : matQuad (gInv y) dr dr = 4 * ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0) ^ 2) := by
    have : matQuad (gInv y) dr dr = ∑ a, dr a * ((gInv y).mulVec dr a) := by
      unfold matQuad Matrix.mulVec dotProduct; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [this, hinv_dr]
    rw [Fin.sum_univ_succ]
    simp only [dr, Matrix.mulVec, dotProduct, minkowskiMat, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Fin.cons_zero, Fin.cons_succ, one_mul]
    calc
      2 * (-1 * y 0) * (2 * y 0) + ∑ i : Fin 3, 2 * y i.succ * (2 * y i.succ)
          = -4 * (y 0) ^ 2 + 4 * ∑ i : Fin 3, (y i.succ) ^ 2 := by
            rw [Finset.mul_sum]; congr 1
            · ring
            · exact Finset.sum_congr rfl fun i _ => by ring
      _ = 4 * ((∑ i : Fin 3, (y i.succ) ^ 2) - (y 0) ^ 2) := by ring
  have hterm2 : dotProduct dr ((gInv y).mulVec e0) = 2 * y 0 := by
    have : dotProduct dr ((gInv y).mulVec e0) = dotProduct e0 ((gInv y).mulVec dr) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hsym.apply a b]; ring
    rw [this, hinv_dr]
    simp [dotProduct, e0]
  rw [hdφ_eq, hexp, hterm1, hterm2]
  nlinarith [abs_le.1 hg00, hφ0, hτ_def]

end ExactHyperboloid



section FrontierHelpers

/-- Smooth local isometries preserve intrinsic geodesics. -/
theorem localIsometry_preserves_geodesic {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {M N : Type uM}
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ, V) ∞ N] [T2Space N]
    {G : LorentzianMetric 𝓘(ℝ, V) M} {H : LorentzianMetric 𝓘(ℝ, V) N}
    {e : OpenPartialHomeomorph M N} (iso : G.IsLocalIsometry H e)
    (DM : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (DN : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : N → Type _))
    (hGM : G.toPseudoRiemannianMetric.Compatible DM) (htM : DM.torsion = 0)
    (hHN : H.toPseudoRiemannianMetric.Compatible DN) (htN : DN.torsion = 0)
    {γ : ℝ → M} {J : Set ℝ} (oJ : IsOpen J)
    (hgeo : GeodesicExponential.IsGeodesicOn DM γ J)
    (hinto : MapsTo γ J e.source) :
    GeodesicExponential.IsGeodesicOn DN ((e : M → N) ∘ γ) J := by
  have heγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ ((e : M → N) ∘ γ) J :=
    iso.1.comp hgeo.1 hinto
  refine ⟨heγ_sm, fun c hc t ht hsrc => ?_⟩
  let b := Module.finBasis ℝ V
  let c' : OpenPartialHomeomorph M V := e.trans c
  have hc' : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn c'
      (fun x hx => ((contMDiffAt_of_mem_maximalAtlas hc hx.2).comp x
        (iso.1.contMDiffAt (e.open_source.mem_nhds hx.1))).contMDiffWithinAt)
      (fun y hy => ((iso.2.1.contMDiffAt (e.open_target.mem_nhds hy.2)).comp y
        (contMDiffAt_symm_of_mem_maximalAtlas hc hy.1)).contMDiffWithinAt)
  have hsrc' : γ t ∈ c'.source := ⟨hinto ht, hsrc⟩
  have hhd := hgeo.2 c' hc' t ht hsrc'
  rw [← AtlasChart.connectionSymbol_apply b c' hc' DM hsrc'] at hhd
  have hvel_ev : GeodesicExponential.chartVelocity c ((e : M → N) ∘ γ) =ᶠ[𝓝 t]
      GeodesicExponential.chartVelocity c' γ :=
    Filter.mem_of_superset (Filter.inter_mem (oJ.mem_nhds ht)
      ((hgeo.1.contMDiffAt (oJ.mem_nhds ht)).continuousAt.preimage_mem_nhds (c'.open_source.mem_nhds hsrc')))
      fun s hs => by
        have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds hs.2.1)).mdifferentiableAt (by simp)
        have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hs.2.2).mdifferentiableAt (by simp)
        have hd_γ := (hgeo.1.contMDiffAt (oJ.mem_nhds hs.1)).mdifferentiableAt (by simp)
        have hcv : curveVelocity (I := 𝓘(ℝ, V)) ((e : M → N) ∘ γ) s =
            mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : M → N) (γ s) (curveVelocity (I := 𝓘(ℝ, V)) γ s) :=
          mfderiv_comp_apply s hd_e hd_γ (1 : ℝ)
        change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (c : N → V) (e (γ s))
            (curveVelocity (I := 𝓘(ℝ, V)) ((e : M → N) ∘ γ) s) =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ((c : N → V) ∘ (e : M → N)) (γ s)
            (curveVelocity (I := 𝓘(ℝ, V)) γ s)
        have hcmp := mfderiv_comp_apply (γ s) hd_c hd_e (curveVelocity (I := 𝓘(ℝ, V)) γ s)
        exact (congrArg _ hcv).trans hcmp.symm
  have hpush_f (a : V) :
      pushField e (AtlasChart.field c' a) =ᶠ[𝓝 (e (γ t))] AtlasChart.field c a := by
    filter_upwards [(e.open_target.inter c.open_source).mem_nhds ⟨e.map_source hsrc'.1, hsrc'.2⟩]
      with q hq
    have hp : e.symm q ∈ c'.source := ⟨e.map_target hq.1, by simpa [e.right_inv hq.1] using hq.2⟩
    have hpush := AtlasChart.push_field c' hc' a hp
    have hde := (iso.1.contMDiffAt (e.open_source.mem_nhds hp.1)).mdifferentiableAt (by simp)
    have hdc := (contMDiffAt_of_mem_maximalAtlas hc hq.2).mdifferentiableAt (by simp)
    have hch := mfderiv_comp_apply (e.symm q) (by rwa [e.right_inv hq.1]) hde
      (AtlasChart.field c' a (e.symm q))
    have hres : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (c : N → V) q (pushField e (AtlasChart.field c' a) q) = a := by
      have heq_q : e (e.symm q) = q := e.right_inv hq.1
      rw [heq_q] at hch
      exact hch.symm.trans hpush
    exact (AtlasChart.deriv_invertible c hc hq.2).injective
      (hres.trans (AtlasChart.push_field c hc a hq.2).symm)
  have hconn_eq (i j : Fin (Module.finrank ℝ V)) :
      mvfderiv 𝓘(ℝ, V) c (e (γ t)) (DN (AtlasChart.field c (b j)) (e (γ t)) (AtlasChart.field c (b i) (e (γ t)))) =
      mvfderiv 𝓘(ℝ, V) c' (γ t) (DM (AtlasChart.field c' (b j)) (γ t) (AtlasChart.field c' (b i) (γ t))) := by
    have hpre := localIsometry_preserves_connection iso DM DN hGM htM hHN htN hsrc'.1
      (AtlasChart.field c' (b j)) (AtlasChart.field_mdifferentiable c' hc' (b j) hsrc')
      (AtlasChart.field c' (b i) (γ t))
    have hd_e := (iso.1.contMDiffAt (e.open_source.mem_nhds hsrc'.1)).mdifferentiableAt (by simp)
    have hd_c := (contMDiffAt_of_mem_maximalAtlas hc hsrc'.2).mdifferentiableAt (by simp)
    have hbi : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : M → N) (γ t) (AtlasChart.field c' (b i) (γ t)) =
        AtlasChart.field c (b i) (e (γ t)) := by
      have hself := (hpush_f (b i)).self_of_nhds
      change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : M → N) (e.symm (e (γ t)))
          (AtlasChart.field c' (b i) (e.symm (e (γ t)))) =
        AtlasChart.field c (b i) (e (γ t)) at hself
      have hcast : ∀ q : M, q = γ t →
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : M → N) q (AtlasChart.field c' (b i) q) =
            AtlasChart.field c (b i) (e (γ t))) →
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (e : M → N) (γ t) (AtlasChart.field c' (b i) (γ t)) =
            AtlasChart.field c (b i) (e (γ t)) := by
        rintro _ rfl h; exact h
      exact hcast _ (e.left_inv hsrc'.1) hself
    have hmd1 := pushField_mdiffAt iso hsrc'.1 (AtlasChart.field_mdifferentiable c' hc' (b j) hsrc')
    have hmd2 := AtlasChart.field_mdifferentiable c hc (b j) hsrc'.2
    have hDN_eq : DN (pushField e (AtlasChart.field c' (b j))) (e (γ t)) =
        DN (AtlasChart.field c (b j)) (e (γ t)) :=
      DN.isCovariantDerivativeOn.congr_of_eventuallyEq hmd1 hmd2 Filter.univ_mem (hpush_f (b j))
    rw [hbi, hDN_eq] at hpre
    have hch := mfderiv_comp_apply (γ t) hd_c hd_e
      (DM (AtlasChart.field c' (b j)) (γ t) (AtlasChart.field c' (b i) (γ t)))
    change mvfderiv 𝓘(ℝ, V) (c : N → V) (e (γ t)) _ =
      mvfderiv 𝓘(ℝ, V) ((c : N → V) ∘ (e : M → N)) (γ t) _
    rw [← hpre]; exact hch.symm
  have hΓ_eq (u w : V) :
      AtlasChart.connectionSymbol b c DN (e (γ t)) u w =
        AtlasChart.connectionSymbol b c' DM (γ t) u w := by
    rw [(b.sum_repr u).symm, (b.sum_repr w).symm]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun j _ => congrArg (b.repr w j • ·)
      (Finset.sum_congr rfl fun i _ => congrArg (b.repr u i • ·) ?_)
    rw [AtlasChart.connectionSymbol_basis, AtlasChart.connectionSymbol_basis]
    exact hconn_eq j i
  rw [← AtlasChart.connectionSymbol_apply b c hc DN hsrc, hvel_ev.self_of_nhds]
  change HasDerivAt _ (-(AtlasChart.connectionSymbol b c DN (e (γ t)) _ _)) t
  rw [hΓ_eq]
  exact hhd.congr_of_eventuallyEq hvel_ev

/-- Strong causality excludes chronological loops `p ≪ p`. -/
theorem stronglyCausal_not_chronological_self {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]
    {G : LorentzianMetric 𝓘(ℝ, V) M} {T : TimeOrientation G}
    (strong : T.StronglyCausal) (p : M) (h : T.Chronological p p) : False := by
  have hne_pair : ∀ {x y : M}, T.Chronological x y →
      x ≠ y ∨ ∃ z : M, z ≠ x ∧ T.Chronological x z ∧ T.Chronological z y := by
    intro x y hxy
    induction hxy with
    | single hp =>
      obtain ⟨c, hc⟩ := hp
      by_cases hxy' : c.curve c.start = c.curve c.finish
      · right
        let tm := (c.start + c.finish) / 2
        have h1 : c.start < tm := by dsimp [tm]; linarith [c.ordered]
        have h2 : tm < c.finish := by dsimp [tm]; linarith [c.ordered]
        have hne_or : c.curve tm ≠ c.curve c.start ∨
            ∃ t ∈ Ioo c.start tm, c.curve t ≠ c.curve c.start := by
          by_contra hall
          push Not at hall
          let tmid := (c.start + tm) / 2
          have hm1 : c.start < tmid := by dsimp [tmid]; linarith
          have hm2 : tmid < tm := by dsimp [tmid]; linarith
          have hev : c.curve =ᶠ[𝓝 tmid] fun _ => c.curve c.start :=
            Filter.mem_of_superset (Ioo_mem_nhds hm1 hm2) fun t ht => hall.2 t ht
          have hzero : curveVelocity (I := 𝓘(ℝ, V)) c.curve tmid = 0 := by
            change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c.curve tmid (1 : ℝ) = 0
            rw [hev.mfderiv_eq, mfderiv_const]; rfl
          have hneg := (hc.2 tmid ⟨hm1.le, (hm2.trans h2).le⟩).1
          rw [hzero] at hneg; simp at hneg
        rcases hne_or with hne | ⟨t, ht, hne⟩
        · refine ⟨c.curve tm, fun h => hne (h.trans c.start_eq.symm), ?_, ?_⟩
          · have h1p : T.Chronological (c.curve c.start) (c.curve tm) :=
              Relation.TransGen.single ⟨c.restrict le_rfl h2.le h1, hc.restrict le_rfl h2.le h1⟩
            rwa [c.start_eq] at h1p
          · have h2p : T.Chronological (c.curve tm) (c.curve c.finish) :=
              Relation.TransGen.single ⟨c.restrict h1.le le_rfl h2, hc.restrict h1.le le_rfl h2⟩
            rwa [c.finish_eq] at h2p
        · refine ⟨c.curve t, fun h => hne (h.trans c.start_eq.symm), ?_, ?_⟩
          · have h1p : T.Chronological (c.curve c.start) (c.curve t) :=
              Relation.TransGen.single ⟨c.restrict le_rfl (ht.2.trans h2).le ht.1, hc.restrict le_rfl (ht.2.trans h2).le ht.1⟩
            rwa [c.start_eq] at h1p
          · have h2p : T.Chronological (c.curve t) (c.curve c.finish) :=
              Relation.TransGen.single ⟨c.restrict ht.1.le le_rfl (ht.2.trans h2), hc.restrict ht.1.le le_rfl (ht.2.trans h2)⟩
            rwa [c.finish_eq] at h2p
      · left; exact fun h => hxy' (c.start_eq.trans (h.trans c.finish_eq.symm))
    | @tail b d hub hbd ih =>
      rcases ih with hne | ⟨z, hzx, h1, h2⟩
      · exact Or.inr ⟨b, hne.symm, hub, Relation.TransGen.single hbd⟩
      · exact Or.inr ⟨z, hzx, h1, h2.trans (Relation.TransGen.single hbd)⟩
  rcases hne_pair h with hne | ⟨z, hne, h1, h2⟩
  · exact hne rfl
  · exact hne (GeodesicExponential.stronglyCausal_antisymm strong h2.causal h1.causal)

private theorem timelikePiece_properTime_pos {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, V) M} {T : TimeOrientation G}
    {p q : M} (h : T.TimelikePiece p q) :
    ∃ P : T.CausalChainWithin univ p q, 0 < P.length := by
  obtain ⟨σ, hσ⟩ := h
  have hsp_pos (t : ℝ) (ht : t ∈ Icc σ.start σ.finish) : 0 < σ.properTimeSpeed G t := by
    unfold SmoothCurvePiece.properTimeSpeed
    exact Real.sqrt_pos.2 (neg_pos.2 (hσ.2 t ht).1)
  have hσ_int : 0 < σ.properTime G := by
    unfold SmoothCurvePiece.properTime
    exact intervalIntegral.integral_pos σ.ordered
      σ.properTimeSpeed_continuousOn
      (fun t ht => (hsp_pos t ⟨ht.1.le, ht.2⟩).le)
      ⟨(σ.start + σ.finish) / 2, ⟨by linarith [σ.ordered], by linarith [σ.ordered]⟩,
       hsp_pos _ ⟨by linarith [σ.ordered], by linarith [σ.ordered]⟩⟩
  refine ⟨σ.asChain hσ.isFutureCausal, ?_⟩
  rw [σ.length_asChain]; exact hσ_int

private theorem chronological_pos_chain {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {G : LorentzianMetric 𝓘(ℝ, V) M} {T : TimeOrientation G}
    {p q : M} (h : T.Chronological p q) :
    ∃ P : T.CausalChainWithin univ p q, 0 < P.length := by
  induction h with
  | single hw => exact timelikePiece_properTime_pos hw
  | tail _ hbd ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := timelikePiece_properTime_pos hbd
    refine ⟨P.append Q, ?_⟩
    rw [TimeOrientation.CausalChainWithin.length_append]; linarith

/-- Points strictly ordered along a future timelike maximal geodesic are chronologically related. -/
theorem geodesic_chronological_between {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]
    {G : LorentzianMetric 𝓘(ℝ, V) M} (T : TimeOrientation G)
    (D : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D)
    (u : TangentBundle 𝓘(ℝ, V) M) (hu : T.FutureTimelikeAt u.1 u.2)
    {s t : ℝ} (hs : s ∈ GeodesicFlow.geodesicTimeDomain D hreg u)
    (ht : t ∈ GeodesicFlow.geodesicTimeDomain D hreg u) (hst : s < t) :
    T.Chronological (GeodesicFlow.maximalGeodesic D hreg u s)
      (GeodesicFlow.maximalGeodesic D hreg u t) := by
  have hsub : Icc s t ⊆ GeodesicFlow.geodesicTimeDomain D hreg u :=
    (GeodesicFlow.geodesicTimeDomain_interval D hreg u).out hs ht
  have hft := GeodesicFlow.geodesic_future_timelike D hreg T met u hu
  let σ : SmoothCurvePiece 𝓘(ℝ, V) (GeodesicFlow.maximalGeodesic D hreg u s)
      (GeodesicFlow.maximalGeodesic D hreg u t) :=
    { start := s
      finish := t
      ordered := hst
      curve := GeodesicFlow.maximalGeodesic D hreg u
      start_eq := rfl
      finish_eq := rfl
      smooth := fun r hr =>
        ((GeodesicFlow.maximalGeodesic_spec D hreg u).1.1.contMDiffAt
          ((GeodesicFlow.geodesicTimeDomain_open D hreg u).mem_nhds (hsub hr))) }
  exact Relation.TransGen.single ⟨σ, hft.1.mono hsub, fun r hr => hft.2 r (hsub hr)⟩

end FrontierHelpers

section FrontierPair

variable {X : Type uX} {S : Type uS}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ, X) ∞ S] [Nonempty S]
  {a : VacuumInitialData X S}

/-- Graph closure membership for a partial homeomorphism. -/
def InGraphClosure {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : OpenPartialHomeomorph α β) (p : α) (q : β) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ W ∈ 𝓝 q, ∃ x ∈ U ∩ e.source, e x ∈ W

omit [Nonempty S] in
/-- If `GluedSpace C` is not Hausdorff, there is a pair of distinct frontier points
`(p₁, p₂)` in the closure of the graph of `C.map` lying on the same chronological
side of the initial hypersurface. -/
theorem frontier_pair_of_not_t2 {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂)
    (hnot : ¬ T2Space (GluedSpace C)) :
    ∃ (p₁ : D₁.M) (p₂ : D₂.M),
      p₁ ∈ frontier C.map.source ∧ p₂ ∈ frontier C.map.target ∧
      InGraphClosure C.map p₁ p₂ ∧
      ((p₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ∧
        p₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map)) ∨
       (p₁ ∈ D₁.orient.chronologicalPast (range D₁.marking.map) ∧
        p₂ ∈ D₂.orient.chronologicalPast (range D₂.marking.map))) := by
  let _ : T2Space D₁.M := D₁.t2
  let _ : T2Space D₂.M := D₂.t2
  let _ : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let _ : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let _ : SecondCountableTopology D₁.M := D₁.secondCountable
  let _ : SecondCountableTopology D₂.M := D₂.secondCountable
  let _ : SigmaCompactSpace D₁.M := inferInstance
  let _ : SigmaCompactSpace D₂.M := inferInstance
  have hnot' : ∃ z₁ z₂ : GluedSpace C, z₁ ≠ z₂ ∧
      ∀ O₁ O₂ : Set (GluedSpace C), IsOpen O₁ → IsOpen O₂ → z₁ ∈ O₁ → z₂ ∈ O₂ →
        (O₁ ∩ O₂).Nonempty := by
    by_contra hall
    push Not at hall
    exact hnot ⟨fun z₁ z₂ hne => by
      obtain ⟨O₁, O₂, h1, h2, hm1, hm2, hemp⟩ := hall z₁ z₂ hne
      exact ⟨O₁, O₂, h1, h2, hm1, hm2, Set.disjoint_iff_inter_eq_empty.2 hemp⟩⟩
  obtain ⟨z₁, z₂, hne, hns⟩ := hnot'
  have hpair : ∃ (p₁ : D₁.M) (p₂ : D₂.M), C.inl p₁ ≠ C.inr p₂ ∧ InGraphClosure C.map p₁ p₂ := by
    rcases C.range_inl_union_range_inr.symm ▸ mem_univ z₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
    rcases C.range_inl_union_range_inr.symm ▸ mem_univ z₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
    · exfalso
      obtain ⟨U, W, hU, hW, hx1, hx2, hdisj⟩ := t2_separation (fun h => hne (congrArg C.inl h))
      obtain ⟨q, hqU, hqW⟩ := hns (C.inl '' U) (C.inl '' W)
        (C.inl_isOpenEmbedding.isOpenMap U hU)
        (C.inl_isOpenEmbedding.isOpenMap W hW)
        ⟨x₁, hx1, rfl⟩ ⟨x₂, hx2, rfl⟩
      obtain ⟨a₁, ha₁, ha₁e⟩ := hqU; obtain ⟨a₂, ha₂, ha₂e⟩ := hqW
      exact Set.disjoint_left.1 hdisj ha₁ (C.inl_injective (ha₁e.trans ha₂e.symm) ▸ ha₂)
    · refine ⟨x₁, y₂, hne, fun U hU W hW => ?_⟩
      obtain ⟨U', hU'sub, hU'o, hx₁U'⟩ := mem_nhds_iff.1 hU
      obtain ⟨W', hW'sub, hW'o, hy₂W'⟩ := mem_nhds_iff.1 hW
      obtain ⟨q, hqU, hqW⟩ := hns (C.inl '' U') (C.inr '' W')
        (C.inl_isOpenEmbedding.isOpenMap U' hU'o)
        (C.inr_isOpenEmbedding.isOpenMap W' hW'o)
        ⟨x₁, hx₁U', rfl⟩ ⟨y₂, hy₂W', rfl⟩
      obtain ⟨x, hxU, rfl⟩ := hqU; obtain ⟨y, hyW, hxy⟩ := hqW
      obtain ⟨hxs, hfx⟩ := (C.inl_eq_inr_iff x y).1 hxy.symm
      exact ⟨x, ⟨hU'sub hxU, hxs⟩, hW'sub (hfx ▸ hyW)⟩
    · refine ⟨x₂, y₁, hne.symm, fun U hU W hW => ?_⟩
      obtain ⟨U', hU'sub, hU'o, hx₂U'⟩ := mem_nhds_iff.1 hU
      obtain ⟨W', hW'sub, hW'o, hy₁W'⟩ := mem_nhds_iff.1 hW
      obtain ⟨q, hqW, hqU⟩ := hns (C.inr '' W') (C.inl '' U')
        (C.inr_isOpenEmbedding.isOpenMap W' hW'o)
        (C.inl_isOpenEmbedding.isOpenMap U' hU'o)
        ⟨y₁, hy₁W', rfl⟩ ⟨x₂, hx₂U', rfl⟩
      obtain ⟨x, hxU, rfl⟩ := hqU; obtain ⟨y, hyW, hxy⟩ := hqW
      obtain ⟨hxs, hfx⟩ := (C.inl_eq_inr_iff x y).1 hxy.symm
      exact ⟨x, ⟨hU'sub hxU, hxs⟩, hW'sub (hfx ▸ hyW)⟩
    · exfalso
      obtain ⟨U, W, hU, hW, hy1, hy2, hdisj⟩ := t2_separation (fun h => hne (congrArg C.inr h))
      obtain ⟨q, hqU, hqW⟩ := hns (C.inr '' U) (C.inr '' W)
        (C.inr_isOpenEmbedding.isOpenMap U hU)
        (C.inr_isOpenEmbedding.isOpenMap W hW)
        ⟨y₁, hy1, rfl⟩ ⟨y₂, hy2, rfl⟩
      obtain ⟨a₁, ha₁, ha₁e⟩ := hqU; obtain ⟨a₂, ha₂, ha₂e⟩ := hqW
      exact Set.disjoint_left.1 hdisj ha₁ (C.inr_injective (ha₁e.trans ha₂e.symm) ▸ ha₂)
  obtain ⟨p₁, p₂, hne', hcl⟩ := hpair
  have hnot_src : p₁ ∉ C.map.source := fun hp₁s => by
    have hne_y : C.map p₁ ≠ p₂ := fun h => hne' ((C.inl_eq_inr_iff p₁ p₂).2 ⟨hp₁s, h⟩)
    obtain ⟨W₁, W₂, oW₁, oW₂, h1, h2, hdisj⟩ := t2_separation hne_y
    have hpre : C.map ⁻¹' W₁ ∈ 𝓝 p₁ :=
      (C.map.continuousOn.continuousAt (C.map.open_source.mem_nhds hp₁s)).preimage_mem_nhds (oW₁.mem_nhds h1)
    obtain ⟨x, ⟨hx1, _⟩, hfx2⟩ := hcl (C.map ⁻¹' W₁) hpre W₂ (oW₂.mem_nhds h2)
    exact Set.disjoint_left.1 hdisj hx1 hfx2
  have hnot_tgt : p₂ ∉ C.map.target := fun hp₂t => by
    have hne_x : p₁ ≠ C.map.symm p₂ := fun h =>
      hne' ((C.inl_eq_inr_iff p₁ p₂).2 ⟨h ▸ C.map.map_target hp₂t, by rw [h, C.map.right_inv hp₂t]⟩)
    obtain ⟨U₁, U₂, oU₁, oU₂, h1, h2, hdisj⟩ := t2_separation hne_x
    have hpre : C.map.symm ⁻¹' U₂ ∈ 𝓝 p₂ :=
      (C.map.symm.continuousOn.continuousAt (C.map.open_target.mem_nhds hp₂t)).preimage_mem_nhds (oU₂.mem_nhds h2)
    obtain ⟨x, ⟨hx1, hxs⟩, hfx2⟩ := hcl U₁ (oU₁.mem_nhds h1) (C.map.symm ⁻¹' U₂) hpre
    have hx2 : x ∈ U₂ := by
      have : C.map.symm (C.map x) ∈ U₂ := hfx2
      rwa [C.map.left_inv hxs] at this
    exact Set.disjoint_left.1 hdisj hx1 hx2
  have hfr₁ : p₁ ∈ frontier C.map.source :=
    ⟨mem_closure_iff_nhds.2 fun U hU => let ⟨x, hx, _⟩ := hcl U hU univ univ_mem; ⟨x, hx⟩,
     by rwa [C.map.open_source.interior_eq]⟩
  have hfr₂ : p₂ ∈ frontier C.map.target :=
    ⟨mem_closure_iff_nhds.2 fun W hW => let ⟨x, ⟨_, hxs⟩, hfx⟩ := hcl univ univ_mem W hW; ⟨C.map x, hfx, C.map.map_source hxs⟩,
     by rwa [C.map.open_target.interior_eq]⟩
  have hside₁ : p₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ∨
      p₁ ∈ D₁.orient.chronologicalPast (range D₁.marking.map) := by
    rcases mem_or_chronological_of_cauchy D₁.stronglyCausal D₁.cauchy p₁ with hS | hF | hP
    · exact (hnot_src (C.marking_sub hS)).elim
    · exact Or.inl hF
    · exact Or.inr hP
  have hside₂ : p₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map) ∨
      p₂ ∈ D₂.orient.chronologicalPast (range D₂.marking.map) := by
    rcases mem_or_chronological_of_cauchy D₂.stronglyCausal D₂.cauchy p₂ with hS | hF | hP
    · exfalso; obtain ⟨s, rfl⟩ := hS
      exact hnot_tgt (C.fixes_marking s ▸ C.map.map_source (C.marking_sub (mem_range_self s)))
    · exact Or.inl hF
    · exact Or.inr hP
  refine ⟨p₁, p₂, hfr₁, hfr₂, hcl, ?_⟩
  rcases hside₁ with h1F | h1P <;> rcases hside₂ with h2F | h2P
  · exact Or.inl ⟨h1F, h2F⟩
  · exfalso
    obtain ⟨x, ⟨hxF, hxs⟩, hfxP⟩ := hcl _ ((D₁.orient.isOpen_chronologicalFuture _).mem_nhds h1F)
      _ ((D₂.orient.isOpen_chronologicalPast _).mem_nhds h2P)
    exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal)
      ((C.mem_chronological_iff hxs).1.1 hxF) hfxP
  · exfalso
    obtain ⟨x, ⟨hxP, hxs⟩, hfxF⟩ := hcl _ ((D₁.orient.isOpen_chronologicalPast _).mem_nhds h1P)
      _ ((D₂.orient.isOpen_chronologicalFuture _).mem_nhds h2F)
    exact Set.disjoint_left.1 (disjoint_chronologicalFuture_past D₂.achronal)
      hfxF ((C.mem_chronological_iff hxs).2.1 hxP)
  · exact Or.inr ⟨h1P, h2P⟩

omit [Nonempty S] in
/-- Pushing a chronological relation in `D₁.M` between points of `C.map.source` forward
into `D₂.M` when the starting point lies in `J⁺(S₁)`. -/
theorem CommonSubdev.map_chronological_of_mem_future {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂)
    {x y : D₁.M} (hxF : x ∈ D₁.orient.causalFuture (range D₁.marking.map))
    (hyU : y ∈ C.map.source) (hxy : D₁.orient.Chronological x y) :
    D₂.orient.Chronological (C.map x) (C.map y) := by
  let _ : T2Space D₁.M := D₁.t2
  let _ : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let _ : SecondCountableTopology D₁.M := D₁.secondCountable
  let _ : SigmaCompactSpace D₁.M := inferInstance
  have hsub (z : D₁.M) (hxz : D₁.orient.Causal x z) (hzy : D₁.orient.Causal z y) :
      z ∈ C.map.source := by
    have hzF : z ∈ D₁.orient.causalFuture (range D₁.marking.map) := by
      obtain ⟨s, hs, hsx⟩ := hxF
      exact ⟨s, hs, hsx.trans hxz⟩
    exact causalPast_inter_cauchyFuture_subset D₁.stronglyCausal D₁.compactDiamonds
      D₁.achronal D₁.cauchy C.map.open_source C.cauchy_source hyU hzF hzy
  have hpush_piece {u w : D₁.M} (huw : D₁.orient.TimelikePiece u w)
      (hxu : D₁.orient.Causal x u) (hwy : D₁.orient.Causal w y) :
      D₂.orient.Chronological (C.map u) (C.map w) := by
    have hcw_c : D₁.orient.Causal u w := Relation.ReflTransGen.single (TimeOrientation.TimelikePiece.causalPiece huw)
    obtain ⟨c, hc⟩ := huw
    have hinto : MapsTo c.curve (Icc c.start c.finish) C.map.source := fun t ht => by
      by_cases h1 : t = c.start
      · rw [h1, c.start_eq]; exact hsub u hxu (hcw_c.trans hwy)
      · by_cases h2 : t = c.finish
        · rw [h2, c.finish_eq]; exact hsub w (hxu.trans hcw_c) hwy
        · have hs1 : c.start < t := lt_of_le_of_ne ht.1 (Ne.symm h1)
          have ht2 : t < c.finish := lt_of_le_of_ne ht.2 h2
          have h1c : D₁.orient.Causal u (c.curve t) := by
            have h := TimeOrientation.TimelikePiece.causalPiece
              (⟨c.restrict le_rfl ht.2 hs1, hc.restrict le_rfl ht.2 hs1⟩ :
                D₁.orient.TimelikePiece (c.curve c.start) (c.curve t))
            rw [c.start_eq] at h
            exact Relation.ReflTransGen.single h
          have h2c : D₁.orient.Causal (c.curve t) w := by
            have h := TimeOrientation.TimelikePiece.causalPiece
              (⟨c.restrict ht.1 le_rfl ht2, hc.restrict ht.1 le_rfl ht2⟩ :
                D₁.orient.TimelikePiece (c.curve t) (c.curve c.finish))
            rw [c.finish_eq] at h
            exact Relation.ReflTransGen.single h
          exact hsub (c.curve t) (hxu.trans h1c) (h2c.trans hwy)
    refine Relation.TransGen.single ⟨pushCurvePiece C.isometry c hinto, ?_, fun t ht => ?_⟩
    · exact C.isometry.1.comp hc.1 hinto
    · change D₂.orient.FutureTimelikeAt (C.map (c.curve t))
        (curveVelocity (I := 𝓘(ℝ, V)) ((C.map : D₁.M → D₂.M) ∘ c.curve) t)
      have hmd_c := (c.smooth t ht).mdifferentiableAt (by simp)
      have hmd_e := (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (hinto ht))).mdifferentiableAt (by simp)
      have hvel : curveVelocity (I := 𝓘(ℝ, V)) ((C.map : D₁.M → D₂.M) ∘ c.curve) t =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (c.curve t)
            (curveVelocity (I := 𝓘(ℝ, V)) c.curve t) :=
        mfderiv_comp_apply t hmd_e hmd_c (1 : ℝ)
      rw [hvel]
      exact localIsometry_maps_futureTimelike C.isometry C.preserves_orient (hinto ht) (hc.2 t ht)
  have haux {u v : D₁.M} (huv : D₁.orient.Chronological u v)
      (hxu : D₁.orient.Causal x u) (hvy : D₁.orient.Causal v y) :
      D₂.orient.Chronological (C.map u) (C.map v) := by
    induction huv with
    | single huw => exact hpush_piece huw hxu hvy
    | @tail b d hub hbd ih =>
      exact (ih ((Relation.ReflTransGen.single (TimeOrientation.TimelikePiece.causalPiece hbd)).trans hvy)).trans
        (hpush_piece hbd (hxu.trans (TimeOrientation.Chronological.causal hub)) hvy)
  exact haux hxy Relation.ReflTransGen.refl Relation.ReflTransGen.refl

omit [Nonempty S] in
/-- Given a future frontier pair `(p₁, p₂)` in the closure of the graph of `C.map`,
Zorn's lemma on compact `frontier U ∩ J⁺(S₁) ∩ J⁻(p₁)` produces a minimal frontier
point `r₁ ∈ frontier U ∩ I⁺(S₁)` whose punctured causal past in `J⁺(S₁)` lies
inside `U`, together with unit-speed future timelike maximal geodesics `γ₁, γ₂`
meeting `S₁, S₂` at `0` and reaching `r₁, r₂ ∈ frontier V ∩ I⁺(S₂)` at `t* > 0`. -/
theorem exists_minimal_frontier_pair {V : Type uV}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {D₁ D₂ : GHDevelopment.{uM, uX, uS, uV} a V}
    (C : CommonSubdev D₁ D₂)
    {p₁ : D₁.M} {p₂ : D₂.M}
    (hp₁ : p₁ ∈ frontier C.map.source)
    (hp₁F : p₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map))
    (_hp₂F : p₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map))
    (hcl : InGraphClosure C.map p₁ p₂) :
    ∃ (r₁ : D₁.M) (r₂ : D₂.M) (tstar : ℝ)
      (DM₁ : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : D₁.M → Type _))
      (DM₂ : CovariantDerivative 𝓘(ℝ, V) V (TangentSpace 𝓘(ℝ, V) : D₂.M → Type _))
      (hreg₁ : ∀ W : Set D₁.M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ DM₁.toFun W)
      (hreg₂ : ∀ W : Set D₂.M, IsOpen W → ContMDiffCovariantDerivativeOn V ∞ DM₂.toFun W)
      (u₁ : TangentBundle 𝓘(ℝ, V) D₁.M) (u₂ : TangentBundle 𝓘(ℝ, V) D₂.M),
      D₁.metric.toPseudoRiemannianMetric.Compatible DM₁ ∧ DM₁.torsion = 0 ∧
      D₂.metric.toPseudoRiemannianMetric.Compatible DM₂ ∧ DM₂.torsion = 0 ∧
      r₁ ∈ frontier C.map.source ∧ r₁ ∈ D₁.orient.chronologicalFuture (range D₁.marking.map) ∧
      r₂ ∈ frontier C.map.target ∧ r₂ ∈ D₂.orient.chronologicalFuture (range D₂.marking.map) ∧
      (∀ q : D₁.M, q ∈ D₁.orient.causalFuture (range D₁.marking.map) →
        D₁.orient.Causal q r₁ → q ≠ r₁ → q ∈ C.map.source) ∧
      0 < tstar ∧
      D₁.orient.FutureTimelikeAt u₁.1 u₁.2 ∧ D₁.metric.form u₁.1 u₁.2 u₁.2 = -1 ∧
      D₂.orient.FutureTimelikeAt u₂.1 u₂.2 ∧ D₂.metric.form u₂.1 u₂.2 u₂.2 = -1 ∧
      u₁.1 ∈ range D₁.marking.map ∧ u₂.1 ∈ range D₂.marking.map ∧
      C.map u₁.1 = u₂.1 ∧
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) u₁.1 u₁.2 : V) = (u₂.2 : V) ∧
      Icc (0 : ℝ) tstar ⊆ GeodesicFlow.geodesicTimeDomain DM₁ hreg₁ u₁ ∧
      Icc (0 : ℝ) tstar ⊆ GeodesicFlow.geodesicTimeDomain DM₂ hreg₂ u₂ ∧
      GeodesicFlow.maximalGeodesic DM₁ hreg₁ u₁ tstar = r₁ ∧
      GeodesicFlow.maximalGeodesic DM₂ hreg₂ u₂ tstar = r₂ ∧
      (∀ t ∈ Ico (0 : ℝ) tstar,
        GeodesicFlow.maximalGeodesic DM₁ hreg₁ u₁ t ∈ C.map.source ∧
        C.map (GeodesicFlow.maximalGeodesic DM₁ hreg₁ u₁ t) =
          GeodesicFlow.maximalGeodesic DM₂ hreg₂ u₂ t) := by
  classical
  let _ : T2Space D₁.M := D₁.t2
  let _ : T2Space D₂.M := D₂.t2
  let _ : LocallyCompactSpace D₁.M := ChartedSpace.locallyCompactSpace V D₁.M
  let _ : LocallyCompactSpace D₂.M := ChartedSpace.locallyCompactSpace V D₂.M
  let _ : SecondCountableTopology D₁.M := D₁.secondCountable
  let _ : SecondCountableTopology D₂.M := D₂.secondCountable
  let _ : SigmaCompactSpace D₁.M := inferInstance
  let _ : SigmaCompactSpace D₂.M := inferInstance
  let S₁ := range D₁.marking.map
  let S₂ := range D₂.marking.map
  let U := C.map.source
  let F : Set D₁.M := frontier U ∩ (D₁.orient.causalPast {p₁} ∩ D₁.orient.causalFuture S₁)
  have hK_cpt : IsCompact (D₁.orient.causalPast {p₁} ∩ D₁.orient.causalFuture S₁) :=
    isCompact_causalPast_inter_cauchyFuture (T := D₁.orient) D₁.stronglyCausal D₁.compactDiamonds
      D₁.achronal D₁.cauchy p₁
  have hcl_past (q : D₁.M) : IsClosed (D₁.orient.causalPast {q}) := by
    have heq : D₁.orient.causalPast {q} = (fun x => (x, q)) ⁻¹' {z | D₁.orient.Causal z.1 z.2} := by
      ext x; simp [TimeOrientation.causalPast]
    rw [heq]
    exact (GeodesicExponential.globallyHyperbolic_causal_simplicity
      D₁.stronglyCausal D₁.compactDiamonds).2.preimage (continuous_id.prodMk continuous_const)
  have hF_cpt : IsCompact F := hK_cpt.of_isClosed_subset
    (isClosed_frontier.inter ((hcl_past p₁).inter
      (isClosed_causalFuture_of_cauchy D₁.stronglyCausal D₁.achronal D₁.cauchy)))
    inter_subset_right
  have hp₁_mem : p₁ ∈ F := ⟨hp₁, ⟨p₁, rfl, Relation.ReflTransGen.refl⟩,
    let ⟨s, hs, hsp⟩ := hp₁F; ⟨s, hs, hsp.causal⟩⟩
  let leR (x y : D₁.M) : Prop := D₁.orient.Causal y x
  have hchain_ub : ∀ c ⊆ F, IsChain leR c → c.Nonempty → ∃ ub ∈ F, ∀ r ∈ c, leR r ub := by
    intro c hcF hch hcne
    let Z : c → Set D₁.M := fun r => F ∩ D₁.orient.causalPast {r.1}
    have hZ_cl : ∀ r : c, IsClosed (Z r) := fun r => hF_cpt.isClosed.inter (hcl_past r.1)
    have hfip : ∀ (t : Finset c), (F ∩ ⋂ r ∈ t, Z r).Nonempty := by
      intro t
      by_cases ht : t.Nonempty
      · have hmax : ∃ m ∈ t, ∀ r ∈ t, leR r.1 m.1 := by
          induction t using Finset.induction_on with
          | empty => exact (Finset.not_nonempty_empty ht).elim
          | @insert x s _ ih =>
            by_cases hs : s.Nonempty
            · obtain ⟨m, hm, hmall⟩ := ih hs
              by_cases hxm : x.1 = m.1
              · exact ⟨m, Finset.mem_insert_of_mem hm, fun r hr => by
                  rcases Finset.mem_insert.1 hr with rfl | hrs
                  · rw [hxm]; exact Relation.ReflTransGen.refl
                  · exact hmall r hrs⟩
              · rcases hch x.2 m.2 hxm with hle | hge
                · exact ⟨m, Finset.mem_insert_of_mem hm, fun r hr => by
                    rcases Finset.mem_insert.1 hr with rfl | hrs
                    · exact hle
                    · exact hmall r hrs⟩
                · exact ⟨x, Finset.mem_insert_self x s, fun r hr => by
                    rcases Finset.mem_insert.1 hr with rfl | hrs
                    · exact Relation.ReflTransGen.refl
                    · exact hge.trans (hmall r hrs)⟩
            · exact ⟨x, Finset.mem_insert_self x s, fun r hr => by
                rcases Finset.mem_insert.1 hr with rfl | hrs
                · exact Relation.ReflTransGen.refl
                · exact (hs ⟨r, hrs⟩).elim⟩
        obtain ⟨m, _, hmall⟩ := hmax
        exact ⟨m.1, hcF m.2, mem_iInter₂.2 fun r hr => ⟨hcF m.2, ⟨r.1, rfl, hmall r hr⟩⟩⟩
      · obtain ⟨r₀, hr₀⟩ := hcne
        exact ⟨r₀, hcF hr₀, mem_iInter₂.2 fun r hr => (ht ⟨r, hr⟩).elim⟩
    obtain ⟨ub, hubF, hub⟩ := hF_cpt.inter_iInter_nonempty Z hZ_cl hfip
    refine ⟨ub, hubF, fun r hr => ?_⟩
    obtain ⟨_, rfl, hle⟩ := (mem_iInter.1 hub ⟨r, hr⟩).2
    exact hle
  let : Preorder D₁.M :=
    { le := leR
      le_refl := fun _ => Relation.ReflTransGen.refl
      le_trans := fun _ _ _ h1 h2 => h2.trans h1 }
  obtain ⟨r₁, _, hmax⟩ := zorn_le_nonempty₀ F
    (fun c hcF hch y hy => hchain_ub c hcF hch ⟨y, hy⟩) p₁ hp₁_mem
  have hr₁F : r₁ ∈ F := hmax.prop
  have hr₁_fr : r₁ ∈ frontier U := hr₁F.1
  have hr₁_p₁ : D₁.orient.Causal r₁ p₁ := by obtain ⟨_, rfl, h⟩ := hr₁F.2.1; exact h
  have hr₁_notU : r₁ ∉ U := by
    have := hr₁_fr.2; rwa [C.map.open_source.interior_eq] at this
  have hr₁_I : r₁ ∈ D₁.orient.chronologicalFuture S₁ := by
    have h := hr₁F.2.2
    rw [causalFuture_eq_union_chronologicalFuture D₁.stronglyCausal D₁.achronal D₁.cauchy] at h
    exact h.resolve_left fun hS => hr₁_notU (C.marking_sub hS)
  have hpast_sub : ∀ q : D₁.M, q ∈ D₁.orient.causalFuture S₁ →
      D₁.orient.Causal q r₁ → q ≠ r₁ → q ∈ U := by
    intro q hqF hqr hne
    rw [causalFuture_eq_union_chronologicalFuture D₁.stronglyCausal D₁.achronal D₁.cauchy] at hqF
    rcases hqF with hqS | hqI
    · exact C.marking_sub hqS
    · have hq_cl : q ∈ closure U := by
        refine mem_closure_iff.2 fun W oW hqW => ?_
        have hW' := oW.inter (D₁.orient.isOpen_chronologicalFuture S₁)
        obtain ⟨q₀, ⟨hq₀W, hq₀I⟩, hq₀q⟩ :=
          mem_closure_iff.1 (D₁.orient.self_mem_closure_chronological q).2
            (W ∩ D₁.orient.chronologicalFuture S₁) hW' ⟨hqW, hqI⟩
        have hq₀r₁ : D₁.orient.Chronological q₀ r₁ := hq₀q.trans_causal hqr
        obtain ⟨x, hq₀x, hxU⟩ :=
          mem_closure_iff.1 hr₁_fr.1 (D₁.orient.chronologicalFuture {q₀})
            (D₁.orient.isOpen_chronologicalFuture {q₀}) ⟨q₀, rfl, hq₀r₁⟩
        obtain ⟨y, hy, hx_c⟩ := hq₀x
        have hy' : y = q₀ := hy
        rw [hy'] at hx_c
        exact ⟨q₀, hq₀W, causalPast_inter_cauchyFuture_subset D₁.stronglyCausal D₁.compactDiamonds
          D₁.achronal D₁.cauchy C.map.open_source C.cauchy_source hxU
          (let ⟨s, hs, hsq⟩ := hq₀I; ⟨s, hs, hsq.causal⟩) hx_c.causal⟩
      by_contra hq_notU
      have hqF_mem : q ∈ F :=
        ⟨⟨hq_cl, by rwa [C.map.open_source.interior_eq]⟩,
         ⟨p₁, rfl, hqr.trans hr₁_p₁⟩,
         let ⟨s, hs, hsq⟩ := hqI; ⟨s, hs, hsq.causal⟩⟩
      have hle_q : leR q r₁ := hmax.le_of_ge hqF_mem hqr
      exact hne (GeodesicExponential.stronglyCausal_antisymm D₁.stronglyCausal hqr hle_q)
  have hr₁_I_keep : r₁ ∈ D₁.orient.chronologicalFuture S₁ := hr₁_I
  obtain ⟨s₁, hs₁, hs₁r₁⟩ := hr₁_I
  have hne_sr : s₁ ≠ r₁ := fun h => hr₁_notU (h ▸ C.marking_sub hs₁)
  obtain ⟨DM₁, hGM₁, htM₁, c₀, hc₀_fc, hc₀_geo, hc₀_max⟩ :=
    GeodesicExponential.avez_seifert D₁.stronglyCausal hs₁r₁.causal hne_sr (D₁.compactDiamonds s₁ r₁)
  have hreg₁ := D₁.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth DM₁ hGM₁ htM₁
  obtain ⟨DM₂, hGM₂, htM₂⟩ := AtlasConnection.existsCompatibleTorsionFree D₂.metric.toPseudoRiemannianMetric
  have hreg₂ := D₂.metric.toPseudoRiemannianMetric.compatible_torsionFree_smooth DM₂ hGM₂ htM₂
  have hc₀_pos : 0 < c₀.properTime D₁.metric := by
    obtain ⟨P, hP⟩ := chronological_pos_chain hs₁r₁
    exact hP.trans_le (hc₀_max P)
  obtain ⟨a₀, b₀, ha₀, hb₀, hgeo₀⟩ := hc₀_geo
  let v₀ : TangentSpace 𝓘(ℝ, V) s₁ := c₀.start_eq ▸ curveVelocity (I := 𝓘(ℝ, V)) c₀.curve c₀.start
  have hcast_gg : ∀ {x y : D₁.M} (h : x = y) (v : TangentSpace 𝓘(ℝ, V) x),
      D₁.metric.form y (h ▸ v) (h ▸ v) = D₁.metric.form x v v := by
    rintro _ _ rfl _; rfl
  have hcast_fg : ∀ {x y : D₁.M} (h : x = y) (v : TangentSpace 𝓘(ℝ, V) x),
      D₁.metric.form y (D₁.orient.field y) (h ▸ v) = D₁.metric.form x (D₁.orient.field x) v := by
    rintro _ _ rfl _; rfl
  have hmem0 : c₀.start ∈ Ioo a₀ b₀ := ⟨ha₀, c₀.ordered.trans hb₀⟩
  have hv₀_neg : D₁.metric.form s₁ v₀ v₀ < 0 := by
    by_contra hnn; push Not at hnn
    have hzero : D₁.metric.form s₁ v₀ v₀ = 0 := le_antisymm
      (by rw [hcast_gg c₀.start_eq]; exact (hc₀_fc c₀.start ⟨le_rfl, c₀.ordered.le⟩).1.1) hnn
    have hspd0 (t : ℝ) (ht : t ∈ Icc c₀.start c₀.finish) : c₀.properTimeSpeed D₁.metric t = 0 := by
      unfold SmoothCurvePiece.properTimeSpeed
      have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hgeo₀.energy_deriv_zero (G := D₁.metric) hGM₁ isOpen_Ioo hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hgeo₀.energy_deriv_zero (G := D₁.metric) hGM₁ isOpen_Ioo hr).deriv)
        ⟨lt_of_lt_of_le ha₀ ht.1, lt_of_le_of_lt ht.2 hb₀⟩ hmem0
      have h0 : D₁.metric.form (c₀.curve t) (curveVelocity (I := 𝓘(ℝ, V)) c₀.curve t)
          (curveVelocity (I := 𝓘(ℝ, V)) c₀.curve t) = 0 :=
        heq.trans (by rw [← hcast_gg c₀.start_eq]; exact hzero)
      simp [h0]
    have hpt0 : c₀.properTime D₁.metric = 0 := by
      unfold SmoothCurvePiece.properTime
      rw [intervalIntegral.integral_congr (fun t ht => by
        have h := hspd0 t (by simpa [Set.uIcc_of_le c₀.ordered.le] using ht)
        exact h)]
      simp
    linarith
  let spd : ℝ := Real.sqrt (-D₁.metric.form s₁ v₀ v₀)
  have hspd_pos : 0 < spd := Real.sqrt_pos.2 (neg_pos.2 hv₀_neg)
  let tstar : ℝ := (c₀.finish - c₀.start) * spd
  have htstar_pos : 0 < tstar := mul_pos (sub_pos.2 c₀.ordered) hspd_pos
  let u₁ : TangentBundle 𝓘(ℝ, V) D₁.M := ⟨s₁, spd⁻¹ • v₀⟩
  have hu₁_norm : D₁.metric.form u₁.1 u₁.2 u₁.2 = -1 := by
    change D₁.metric.form s₁ (spd⁻¹ • v₀) (spd⁻¹ • v₀) = -1
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have hsq : spd ^ 2 = -D₁.metric.form s₁ v₀ v₀ := Real.sq_sqrt (neg_pos.2 hv₀_neg).le
    have hne : spd ≠ 0 := hspd_pos.ne'
    field_simp [hne]; linarith
  have hu₁_ft : D₁.orient.FutureTimelikeAt u₁.1 u₁.2 := by
    have hfc0 := (hc₀_fc c₀.start ⟨le_rfl, c₀.ordered.le⟩).1.2
    refine ⟨by linarith [hu₁_norm], ?_⟩
    change D₁.metric.form s₁ (D₁.orient.field s₁) (spd⁻¹ • v₀) < 0
    rw [map_smul, smul_eq_mul]
    have hlt0 : D₁.metric.form s₁ (D₁.orient.field s₁) v₀ < 0 := by
      have hne0 : v₀ ≠ 0 := fun h => by simp [h] at hv₀_neg
      have hle0 : D₁.metric.form s₁ (D₁.orient.field s₁) v₀ ≤ 0 := by
        rw [hcast_fg c₀.start_eq]; exact hfc0
      refine lt_of_le_of_ne hle0 fun heq => ?_
      have hpos := ObserverFrame.positive_perpendicular D₁.metric (D₁.orient.timelike s₁) hne0 heq
      linarith
    exact mul_neg_of_pos_of_neg (inv_pos.2 hspd_pos) hlt0
  let K₁ : Set ℝ := Ioo ((a₀ - c₀.start) * spd) ((b₀ - c₀.start) * spd)
  have h0K₁ : (0 : ℝ) ∈ K₁ :=
    ⟨mul_neg_of_neg_of_pos (by linarith) hspd_pos, mul_pos (by linarith [c₀.ordered]) hspd_pos⟩
  let η₁ : ℝ → D₁.M := c₀.curve ∘ fun t => spd⁻¹ * t + c₀.start
  have hmapK₁ : MapsTo (fun t => spd⁻¹ * t + c₀.start) K₁ (Ioo a₀ b₀) := fun t ht =>
    ⟨by have := (lt_div_iff₀ hspd_pos).2 (by linarith [ht.1] : (a₀ - c₀.start) * spd < t)
        have h' : spd⁻¹ * t = t / spd := by ring
        linarith,
     by have := (div_lt_iff₀ hspd_pos).2 (by linarith [ht.2] : t < (b₀ - c₀.start) * spd)
        have h' : spd⁻¹ * t = t / spd := by ring
        linarith⟩
  have hη₁_geo : GeodesicExponential.IsGeodesicOn DM₁ η₁ K₁ :=
    hgeo₀.affine_comp isOpen_Ioo isOpen_Ioo spd⁻¹ c₀.start hmapK₁
  have hη₁_init : GeodesicFlow.tangentLift (E := V) η₁ 0 = u₁ := by
    refine TotalSpace.ext (by change c₀.curve (spd⁻¹ * 0 + c₀.start) = s₁; simp [c₀.start_eq]) ?_
    have hdx : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c₀.curve (spd⁻¹ * 0 + c₀.start) := by
      simpa using (hgeo₀.1.contMDiffAt (isOpen_Ioo.mem_nhds hmem0)).mdifferentiableAt (by simp)
    have hφd : HasDerivAt (fun t : ℝ => spd⁻¹ * t + c₀.start) spd⁻¹ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul spd⁻¹).add_const c₀.start
    have hvel := mfderiv_comp_apply (0 : ℝ) hdx hφd.differentiableAt.mdifferentiableAt (1 : ℝ)
    have hφ1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => spd⁻¹ * t + c₀.start) 0 (1 : ℝ) = spd⁻¹ := by
      rw [mfderiv_eq_fderiv, hφd.hasFDerivAt.fderiv]; exact one_smul ℝ spd⁻¹
    have hlin : curveVelocity (I := 𝓘(ℝ, V)) η₁ 0 = spd⁻¹ • curveVelocity (I := 𝓘(ℝ, V)) c₀.curve (spd⁻¹ * 0 + c₀.start) := by
      have hv : curveVelocity (I := 𝓘(ℝ, V)) η₁ 0 =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c₀.curve (spd⁻¹ * 0 + c₀.start)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => spd⁻¹ * t + c₀.start) 0 (1 : ℝ)) := hvel
      rw [hv, hφ1]
      have hsm := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c₀.curve (spd⁻¹ * 0 + c₀.start)).map_smul spd⁻¹ (1 : ℝ)
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) c₀.curve (spd⁻¹ * 0 + c₀.start))
        (show (spd⁻¹ : ℝ) = spd⁻¹ • (1 : ℝ) by rw [smul_eq_mul, mul_one])).trans hsm
    change HEq (curveVelocity (I := 𝓘(ℝ, V)) η₁ 0) (spd⁻¹ • v₀)
    rw [hlin]
    have hcg : ∀ {x y : D₁.M} (h : x = y) (w : TangentSpace 𝓘(ℝ, V) x),
        HEq (spd⁻¹ • w) (spd⁻¹ • (h ▸ w)) := by rintro _ _ rfl _; exact HEq.rfl
    have hcg2 : ∀ (t₁ t₂ : ℝ), t₁ = t₂ →
        HEq (spd⁻¹ • curveVelocity (I := 𝓘(ℝ, V)) c₀.curve t₁)
            (spd⁻¹ • curveVelocity (I := 𝓘(ℝ, V)) c₀.curve t₂) := by
      rintro _ _ rfl; exact HEq.rfl
    exact (hcg2 (spd⁻¹ * 0 + c₀.start) c₀.start (by ring)).trans
      (hcg c₀.start_eq (curveVelocity (I := 𝓘(ℝ, V)) c₀.curve c₀.start))
  obtain ⟨hK₁_sub, hγ₁_eq⟩ := GeodesicFlow.maximalGeodesic_maximal DM₁ hreg₁ u₁
    isOpen_Ioo ordConnected_Ioo h0K₁ hη₁_geo hη₁_init
  let γ₁ := GeodesicFlow.maximalGeodesic DM₁ hreg₁ u₁
  have hIcc₁ : Icc (0 : ℝ) tstar ⊆ GeodesicFlow.geodesicTimeDomain DM₁ hreg₁ u₁ := fun t ht =>
    hK₁_sub ⟨by linarith [mul_neg_of_neg_of_pos (sub_neg.2 ha₀) hspd_pos, ht.1],
      by have : tstar < (b₀ - c₀.start) * spd :=
           mul_lt_mul_of_pos_right (sub_lt_sub_right hb₀ c₀.start) hspd_pos
         linarith [ht.2]⟩
  have hγ₁_tstar : γ₁ tstar = r₁ := by
    have ht_mem : tstar ∈ K₁ :=
      ⟨by linarith [mul_neg_of_neg_of_pos (sub_neg.2 ha₀) hspd_pos, htstar_pos],
       mul_lt_mul_of_pos_right (sub_lt_sub_right hb₀ c₀.start) hspd_pos⟩
    have h := hγ₁_eq ht_mem
    change γ₁ tstar = η₁ tstar at h
    rw [h]
    change c₀.curve (spd⁻¹ * ((c₀.finish - c₀.start) * spd) + c₀.start) = r₁
    have harg : spd⁻¹ * ((c₀.finish - c₀.start) * spd) + c₀.start = c₀.finish := by
      field_simp [hspd_pos.ne']; ring
    rw [harg]; exact c₀.finish_eq
  have hγ₁_inU : ∀ t ∈ Ico (0 : ℝ) tstar, γ₁ t ∈ U := fun t ht => by
    have ht_dom := hIcc₁ ⟨ht.1, ht.2.le⟩
    have hts_dom := hIcc₁ ⟨htstar_pos.le, le_rfl⟩
    have h1 : γ₁ t ∈ D₁.orient.causalFuture S₁ :=
      ⟨s₁, hs₁, by
        rw [show s₁ = γ₁ 0 from (congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial DM₁ hreg₁ u₁)).symm]
        exact GeodesicFlow.geodesic_causal_between DM₁ hreg₁ D₁.orient hGM₁ u₁
          hu₁_ft.causal hu₁_ft.ne_zero (GeodesicFlow.geodesicTimeDomain_zero _ _ _) ht_dom ht.1⟩
    have h2 : D₁.orient.Causal (γ₁ t) r₁ := by
      rw [← hγ₁_tstar]
      exact GeodesicFlow.geodesic_causal_between DM₁ hreg₁ D₁.orient hGM₁ u₁
        hu₁_ft.causal hu₁_ft.ne_zero ht_dom hts_dom ht.2.le
    have hne : γ₁ t ≠ r₁ := fun heq => by
      have hlt : D₁.orient.Chronological (γ₁ t) r₁ := by
        rw [← hγ₁_tstar]
        exact geodesic_chronological_between D₁.orient DM₁ hreg₁ hGM₁ u₁ hu₁_ft ht_dom hts_dom ht.2
      rw [heq] at hlt
      exact stronglyCausal_not_chronological_self D₁.stronglyCausal r₁ hlt
    exact hpast_sub (γ₁ t) h1 h2 hne
  have hs₁U : s₁ ∈ U := C.marking_sub hs₁
  let u₂ : TangentBundle 𝓘(ℝ, V) D₂.M :=
    ⟨C.map s₁, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) s₁ u₁.2⟩
  have hu₂_norm : D₂.metric.form u₂.1 u₂.2 u₂.2 = -1 := by
    change D₂.metric.form (C.map s₁) _ _ = -1
    rw [C.isometry.2.2 s₁ hs₁U u₁.2 u₁.2]; exact hu₁_norm
  have hu₂_ft : D₂.orient.FutureTimelikeAt u₂.1 u₂.2 :=
    localIsometry_maps_futureTimelike C.isometry C.preserves_orient hs₁U hu₁_ft
  let γ₂ := GeodesicFlow.maximalGeodesic DM₂ hreg₂ u₂
  let J₂ := GeodesicFlow.geodesicTimeDomain DM₂ hreg₂ u₂
  let Iopen : Set ℝ := connectedComponentIn (GeodesicFlow.geodesicTimeDomain DM₁ hreg₁ u₁ ∩ γ₁ ⁻¹' U) 0
  have hIopen_open : IsOpen Iopen :=
    ((GeodesicFlow.maximalGeodesic_spec DM₁ hreg₁ u₁).1.1.continuousOn.isOpen_inter_preimage
      (GeodesicFlow.geodesicTimeDomain_open DM₁ hreg₁ u₁) C.map.open_source).connectedComponentIn
  have hIopen_ord : Iopen.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hp0 : γ₁ 0 = s₁ := congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial DM₁ hreg₁ u₁)
  have h0Iopen : (0 : ℝ) ∈ Iopen := mem_connectedComponentIn
    ⟨GeodesicFlow.geodesicTimeDomain_zero _ _ _, by change γ₁ 0 ∈ U; rw [hp0]; exact hs₁U⟩
  have hIco_sub : Ico (0 : ℝ) tstar ⊆ Iopen :=
    (isPreconnected_Ico.subset_connectedComponentIn ⟨le_rfl, htstar_pos⟩
      (fun t ht => ⟨hIcc₁ ⟨ht.1, ht.2.le⟩, hγ₁_inU t ht⟩))
  have hspec₁ := (GeodesicFlow.maximalGeodesic_spec DM₁ hreg₁ u₁).1
  have hgeo_Iopen : GeodesicExponential.IsGeodesicOn DM₁ γ₁ Iopen :=
    ⟨hspec₁.1.mono fun _ ht => (connectedComponentIn_subset _ _ ht).1,
     fun c hc t ht hsrc => hspec₁.2 c hc t (connectedComponentIn_subset _ _ ht).1 hsrc⟩
  have hpush_geo : GeodesicExponential.IsGeodesicOn DM₂ ((C.map : D₁.M → D₂.M) ∘ γ₁) Iopen :=
    localIsometry_preserves_geodesic C.isometry DM₁ DM₂ hGM₁ htM₁ hGM₂ htM₂ hIopen_open
      hgeo_Iopen (fun _ ht => (connectedComponentIn_subset _ _ ht).2)
  have hpush_init : GeodesicFlow.tangentLift (E := V) ((C.map : D₁.M → D₂.M) ∘ γ₁) 0 = u₂ := by
    have h0 := GeodesicFlow.maximalGeodesic_initial DM₁ hreg₁ u₁
    refine TotalSpace.ext (by change C.map (γ₁ 0) = C.map s₁; rw [hp0]) ?_
    have hmd_e : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (γ₁ 0) :=
      (C.isometry.1.contMDiffAt (C.map.open_source.mem_nhds (by rw [hp0]; exact hs₁U))).mdifferentiableAt (by simp)
    have hmd_g := (hspec₁.1.contMDiffAt
      ((GeodesicFlow.geodesicTimeDomain_open DM₁ hreg₁ u₁).mem_nhds (GeodesicFlow.geodesicTimeDomain_zero _ _ _))).mdifferentiableAt (by simp)
    have hvel : curveVelocity (I := 𝓘(ℝ, V)) ((C.map : D₁.M → D₂.M) ∘ γ₁) 0 =
        mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) (γ₁ 0) (curveVelocity (I := 𝓘(ℝ, V)) γ₁ 0) :=
      mfderiv_comp_apply (0 : ℝ) hmd_e hmd_g (1 : ℝ)
    change HEq (curveVelocity (I := 𝓘(ℝ, V)) ((C.map : D₁.M → D₂.M) ∘ γ₁) 0) _
    rw [hvel]
    have hcg : ∀ {w₁ w₂ : TangentBundle 𝓘(ℝ, V) D₁.M}, w₁ = w₂ →
        HEq (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) w₁.1 w₁.2)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (C.map : D₁.M → D₂.M) w₂.1 w₂.2) := by
      rintro _ _ rfl; exact HEq.rfl
    exact hcg h0
  obtain ⟨hIopen_J₂, hγ₂_eq⟩ := GeodesicFlow.maximalGeodesic_maximal DM₂ hreg₂ u₂ hIopen_open hIopen_ord h0Iopen hpush_geo hpush_init
  obtain ⟨q₂, _, hp₂q₂⟩ := mem_closure_iff.1 (D₂.orient.self_mem_closure_chronological p₂).1 univ isOpen_univ trivial
  have hs₂ : C.map s₁ ∈ S₂ := by obtain ⟨s, rfl⟩ := hs₁; exact ⟨s, (C.fixes_marking s).symm⟩
  have hγ₂_in_cpt : ∀ t ∈ Ico (0 : ℝ) tstar, γ₂ t ∈ D₂.orient.causalPast {q₂} ∩ D₂.orient.causalFuture S₂ := by
    intro t ht
    have hgt : C.map (γ₁ t) = γ₂ t := (hγ₂_eq (hIco_sub ht)).symm
    have ht_dom := hIcc₁ ⟨ht.1, ht.2.le⟩
    have hts_dom := hIcc₁ ⟨htstar_pos.le, le_rfl⟩
    have hγt_r₁ : D₁.orient.Chronological (γ₁ t) r₁ := by
      rw [← hγ₁_tstar]
      exact geodesic_chronological_between D₁.orient DM₁ hreg₁ hGM₁ u₁ hu₁_ft ht_dom hts_dom ht.2
    have hγt_p₁ : D₁.orient.Chronological (γ₁ t) p₁ := hγt_r₁.trans_causal hr₁_p₁
    obtain ⟨x, ⟨hγt_x, hxs⟩, hxq₂⟩ := hcl _ ((D₁.orient.isOpen_chronologicalFuture {γ₁ t}).mem_nhds ⟨γ₁ t, rfl, hγt_p₁⟩)
      _ ((D₂.orient.isOpen_chronologicalPast {q₂}).mem_nhds ⟨q₂, rfl, hp₂q₂⟩)
    obtain ⟨z₁, hz₁, hγt_x'⟩ := hγt_x
    have hz₁' : z₁ = γ₁ t := hz₁; rw [hz₁'] at hγt_x'
    obtain ⟨z₂, hz₂, hxq₂'⟩ := hxq₂
    have hz₂' : z₂ = q₂ := hz₂; rw [hz₂'] at hxq₂'
    have hγt_F : γ₁ t ∈ D₁.orient.causalFuture S₁ :=
      ⟨s₁, hs₁, by
        rw [← hp0]
        exact GeodesicFlow.geodesic_causal_between DM₁ hreg₁ D₁.orient hGM₁ u₁
          hu₁_ft.causal hu₁_ft.ne_zero (GeodesicFlow.geodesicTimeDomain_zero _ _ _) ht_dom ht.1⟩
    have hmap_ch := C.map_chronological_of_mem_future hγt_F hxs hγt_x'
    refine ⟨⟨q₂, rfl, (hgt ▸ hmap_ch.trans hxq₂').causal⟩,
      ⟨C.map s₁, hs₂, by
        rw [show C.map s₁ = γ₂ 0 from (congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial DM₂ hreg₂ u₂)).symm]
        exact GeodesicFlow.geodesic_causal_between DM₂ hreg₂ D₂.orient hGM₂ u₂
          hu₂_ft.causal hu₂_ft.ne_zero (GeodesicFlow.geodesicTimeDomain_zero _ _ _)
          (hIopen_J₂ (hIco_sub ht)) ht.1⟩⟩
  have hts_J₂ : tstar ∈ J₂ := by
    by_contra hnotJ₂
    have hcl_J₂ : tstar ∈ closure J₂ := mem_closure_iff.2 fun W oW hW => by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 oW tstar hW
      let t := max 0 (tstar - δ / 2)
      have ht : t ∈ Ico (0 : ℝ) tstar := ⟨le_max_left _ _, max_lt htstar_pos (by linarith)⟩
      exact ⟨t, hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (tstar - δ / 2)], by linarith [ht.2]⟩),
        hIopen_J₂ (hIco_sub ht)⟩
    have hKcpt₂ := isCompact_causalPast_inter_cauchyFuture (T := D₂.orient) D₂.stronglyCausal D₂.compactDiamonds
      D₂.achronal D₂.cauchy q₂
    have hesc := GeodesicFlow.geodesic_causal_base_escape (T := D₂.orient) DM₂ hreg₂ hGM₂ D₂.stronglyCausal
      u₂ hu₂_ft.causal hu₂_ft.ne_zero hcl_J₂ hnotJ₂ hKcpt₂
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hesc
    let t := max 0 (tstar - δ / 2)
    have ht : t ∈ Ico (0 : ℝ) tstar := ⟨le_max_left _ _, max_lt htstar_pos (by linarith)⟩
    have htb : t ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (tstar - δ / 2)], by linarith [ht.2]⟩
    exact hball ⟨htb, hIopen_J₂ (hIco_sub ht)⟩ (hγ₂_in_cpt t ht)
  have hIcc₂ : Icc (0 : ℝ) tstar ⊆ J₂ := fun t ht =>
    ht.2.eq_or_lt.elim (fun h => h ▸ hts_J₂) (fun h => hIopen_J₂ (hIco_sub ⟨ht.1, h⟩))
  let r₂ : D₂.M := γ₂ tstar
  have hr₂_cl : r₂ ∈ closure C.map.target := mem_closure_iff_nhds.2 fun W hW => by
    have hcont := ((GeodesicFlow.maximalGeodesic_spec DM₂ hreg₂ u₂).1.1.continuousOn.continuousAt
      ((GeodesicFlow.geodesicTimeDomain_open DM₂ hreg₂ u₂).mem_nhds hts_J₂)).tendsto
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont hW)
    let t := max 0 (tstar - δ / 2)
    have ht : t ∈ Ico (0 : ℝ) tstar := ⟨le_max_left _ _, max_lt htstar_pos (by linarith)⟩
    have htb : t ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (tstar - δ / 2)], by linarith [ht.2]⟩
    exact ⟨γ₂ t, hball htb, by
      have h := hγ₂_eq (hIco_sub ht); change γ₂ t = C.map (γ₁ t) at h
      rw [h]; exact C.map.map_source (hγ₁_inU t ht)⟩
  have hr₂_notV : r₂ ∉ C.map.target := fun hr₂V => by
    have hcont₁ := ((GeodesicFlow.maximalGeodesic_spec DM₁ hreg₁ u₁).1.1.continuousOn.continuousAt
      ((GeodesicFlow.geodesicTimeDomain_open DM₁ hreg₁ u₁).mem_nhds (hIcc₁ ⟨htstar_pos.le, le_rfl⟩))).tendsto
    have hcont₂ := (C.map.symm.continuousOn.continuousAt (C.map.open_target.mem_nhds hr₂V)).tendsto.comp
      ((GeodesicFlow.maximalGeodesic_spec DM₂ hreg₂ u₂).1.1.continuousOn.continuousAt
        ((GeodesicFlow.geodesicTimeDomain_open DM₂ hreg₂ u₂).mem_nhds hts_J₂)).tendsto
    have hne : r₁ ≠ C.map.symm r₂ := fun h => hr₁_notU (h ▸ C.map.map_target hr₂V)
    obtain ⟨W₁, W₂, oW₁, oW₂, h1, h2, hdisj⟩ := t2_separation hne
    have h1' : GeodesicFlow.maximalGeodesic DM₁ hreg₁ u₁ tstar ∈ W₁ := by
      change γ₁ tstar ∈ W₁; rwa [hγ₁_tstar]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hcont₁ (oW₁.mem_nhds h1')) (hcont₂ (oW₂.mem_nhds h2)))
    let t := max 0 (tstar - δ / 2)
    have ht : t ∈ Ico (0 : ℝ) tstar := ⟨le_max_left _ _, max_lt htstar_pos (by linarith)⟩
    have htb : t ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (tstar - δ / 2)], by linarith [ht.2]⟩
    have hboth := hball htb
    have heq : C.map.symm (γ₂ t) = γ₁ t := by
      have h := hγ₂_eq (hIco_sub ht); change γ₂ t = C.map (γ₁ t) at h
      rw [h]; exact C.map.left_inv (hγ₁_inU t ht)
    have h2' : C.map.symm (γ₂ t) ∈ W₂ := hboth.2
    rw [heq] at h2'
    exact Set.disjoint_left.1 hdisj hboth.1 h2'
  have hr₂_fr : r₂ ∈ frontier C.map.target := ⟨hr₂_cl, by rwa [C.map.open_target.interior_eq]⟩
  have hr₂_I : r₂ ∈ D₂.orient.chronologicalFuture S₂ :=
    ⟨C.map s₁, hs₂, by
      rw [show C.map s₁ = γ₂ 0 from (congrArg TotalSpace.proj (GeodesicFlow.maximalGeodesic_initial DM₂ hreg₂ u₂)).symm]
      exact geodesic_chronological_between D₂.orient DM₂ hreg₂ hGM₂ u₂ hu₂_ft
        (GeodesicFlow.geodesicTimeDomain_zero _ _ _) hts_J₂ htstar_pos⟩
  refine ⟨r₁, r₂, tstar, DM₁, DM₂, hreg₁, hreg₂, u₁, u₂, hGM₁, htM₁, hGM₂, htM₂,
    hr₁_fr, hr₁_I_keep, hr₂_fr, hr₂_I, hpast_sub, htstar_pos, hu₁_ft, hu₁_norm, hu₂_ft, hu₂_norm,
    hs₁, hs₂, rfl, rfl, hIcc₁, hIcc₂, hγ₁_tstar, rfl, fun t ht => ⟨hγ₁_inU t ht, (hγ₂_eq (hIco_sub ht)).symm⟩⟩

end FrontierPair

end
end TruthMines.Core.Geometry.Lorentzian.MGHD
