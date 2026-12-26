module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Baire.Lemmas
public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.CauchySections
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CutPaths
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InducedMetric
public import TruthMines.Core.Geometry.Lorentzian.Hypersurface.InitialData
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeMarking
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# The Future Strong Cosmic Censorship Conjecture for 4D All-Order Weighted Smooth Vacuum Data

This module gives the standalone formal specification of the **future, all-order symbol-bounded
weighted smooth Baire-category formulation** of the four-dimensional Einstein vacuum
($\operatorname{Ric}(g) = 0$) **Strong Cosmic Censorship Conjecture** on the space of smooth,
complete, asymptotically flat vacuum initial data sets $(S, \bar{g}, K)$, built solely on
`Mathlib` and `TruthMines.Core`.

## Mathematical Formulation, Attributions, and Conventions

* **Regularity threshold ($C^0 \cap W^{1,2}_{\mathrm{loc}}$) and extension scope**:
  **Christodoulou** (*The Formation of Black Holes in General Relativity*, EMS Monographs in
  Mathematics, 2009, Prologue, pp. 7–11 / `arXiv:0805.3880`, pp. 12–13) motivated local square-
  integrability of the connection ($\Gamma \in L^2_{\mathrm{loc}}$) as the minimal regularity for
  weak distributional solutions of the Einstein vacuum equations, in response to the $C^0$-stability
  of the Kerr Cauchy horizon established conditionally on quantitative exterior Kerr decay by
  **Dafermos & Luk** (*arXiv:1710.01722*; *Ann. of Math.* **202** (2025)). Following
  **Dafermos & Luk, Conjecture 3** (`arXiv:1710.01722`, p. 21), we forbid any proper
  $C^0 \cap W^{1,2}_{\mathrm{loc}}$ Lorentzian extension (equivalently weak first partial chart
  derivatives of the continuous nondegenerate metric in $L^2_{\mathrm{loc}}$) without imposing any
  symmetry, time-orientability, or field equation on the candidate extension $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$.
* **Future vs. two-sided inextendibility and sign of $K$**:
  We formalize **future** inextendibility (`¬ IsFutureC0W12LocExtendible4 g T`), matching the
  one-sided formulation in the near-Kerr literature (`doi:10.83295/42jj-ered`, Sept 2026); two-sided
  inextendibility is related generically via time-reversal $K \mapsto -K$, intersection of two
  dense $G_\delta$ sets in a Baire space, and the boundary dichotomy of **Galloway & Ling**
  (`arXiv:1610.03008`, Proposition 2.3). Here `second_form_eq` uses `SpacelikeMarking.HasSecondForm`,
  which adopts the sign convention $K(v, W) = g(n, \nabla_v Y) = -g(\nabla_v n, Y)$ for the
  future-directed unit normal $n$.
* **All-order symbol-bounded initial data and Baire-category genericity**:
  An asymptotically flat 3-manifold $(S, E)$ (`AsymptoticallyFlatStructure3 S`) is a smooth
  connected Hausdorff second-countable 3-manifold decomposed outside a compact core into $N \ge 1$
  pairwise-disjoint exterior ends $\{x \in \mathbb{R}^3 : \|x\| > R_0\}$ with proper cocompact
  escape (already excluding punctures and inverted ends, and covering one-ended $S \cong \mathbb{R}^3$
  and two-ended $S \cong \mathbb{R} \times S^2$ topologies). `AsymptoticallyFlatVacuumData3 E`
  extends `VacuumInitialData Vec3 S` with all-order symbol decay
  $\|D^m(\bar{g} - \delta)(x)\| = O(\|x\|^{-1-m})$ and $\|D^m K(x)\| = O(\|x\|^{-2-m})$ for every
  $m \in \mathbb{N}$ (note that finite-order Bieri / Christodoulou–Klainerman classes permit
  high-order radial oscillations outside this all-order symbol class; Riemannian geodesic
  completeness `IsGeodesicallyComplete3` is included explicitly for readability, though on paper it
  also follows from the compact core and $m = 0$ Euclidean equivalence on ends). Following the
  near-Kerr literature (`doi:10.83295/42jj-ered`, Definition 1.1 & Theorem 1.2)—as Christodoulou
  and Dafermos–Luk leave "generic" informal—we formalize genericity as containing a dense $G_\delta$
  subset (`IsGδ G ∧ Dense G`, which unconditionally implies meagre complement) in
  `weightedSmoothTopology3 E`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian

/-- Spatial model space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Spacetime model space $\mathbb{R}^4$. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Standard unit basis vector $e_\mu \in \mathbb{R}^4$. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Standard Euclidean inner product bilinear form $\delta_{ij}$ on $\mathbb{R}^3$. -/
def euclidBilin3 : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  innerSL ℝ

/-- Pullback representation $(c^{-1})^* B$ of a fibrewise covariant bilinear form $B$ on a smooth
3-manifold $S$ in a smooth chart $c : S \rightharpoonup \mathbb{R}^3$. -/
def chartBilin3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (c : OpenPartialHomeomorph S Vec3)
    (B : (s : S) → TangentSpace 𝓘(ℝ, Vec3) s →L[ℝ] TangentSpace 𝓘(ℝ, Vec3) s →L[ℝ] ℝ)
    (x : Vec3) : Vec3 →L[ℝ] Vec3 →L[ℝ] ℝ :=
  let s := c.symm x
  (B s).bilinearComp (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) c.symm x)
    (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) c.symm x)

/-- Geodesic completeness of a smooth 3D Riemannian manifold $(S, \bar{g})$: for the smooth
metric-compatible torsion-free Levi-Civita connection $C$ of $\bar{g}$, every initial tangent
vector has maximal affine geodesic domain equal to $\mathbb{R}$. -/
def IsGeodesicallyComplete3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (g₃ : PseudoRiemannianMetric 𝓘(ℝ, Vec3) S) : Prop :=
  ∃ (C : CovariantDerivative 𝓘(ℝ, Vec3) Vec3 (TangentSpace 𝓘(ℝ, Vec3) : S → Type _))
    (hreg : ∀ U : Set S, IsOpen U → ContMDiffCovariantDerivativeOn Vec3 ∞ C.toFun U),
    g₃.Compatible C ∧ C.torsion = 0 ∧
    ∀ u : TangentBundle 𝓘(ℝ, Vec3) S, GeodesicFlow.geodesicTimeDomain C hreg u = Set.univ

/-- Asymptotically flat end structure on a smooth 3-manifold $S$: outside a compact core,
$S$ is covered by $N \ge 1$ pairwise-disjoint smooth exterior end charts mapping onto
$\{x \in \mathbb{R}^3 : R_0 < \|x\|\}$ with interior margin $\{R_0 + 1 < \|x\|\}$ and proper escape
to $\operatorname{cocompact}(S)$ as $\|x\| \to \infty$. -/
structure AsymptoticallyFlatStructure3 (S : Type*) [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S] where
  numEnds : ℕ
  one_le_numEnds : 1 ≤ numEnds
  R₀ : ℝ
  hR₀_pos : 0 < R₀
  core : Set S
  isCompact_core : IsCompact core
  endChart : Fin numEnds → OpenPartialHomeomorph S Vec3
  endChart_mem : ∀ a : Fin numEnds, endChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S
  endChart_target : ∀ a : Fin numEnds, (endChart a).target = {x : Vec3 | R₀ < ‖x‖}
  endChart_disjoint : Pairwise fun a b : Fin numEnds =>
    Disjoint (endChart a).source (endChart b).source
  compl_core_subset : coreᶜ ⊆ ⋃ a : Fin numEnds,
    (endChart a).symm '' {x : Vec3 | R₀ + 1 < ‖x‖}
  endChart_cocompact : ∀ a : Fin numEnds,
    Tendsto (endChart a).symm (cocompact Vec3) (cocompact S)

/-- Smooth, geodesically complete, symbol-bounded asymptotically flat 4D Einstein vacuum initial
data $(S, \bar{g}, K)$ on $(S, E)$ solving the 3D Einstein vacuum Hamiltonian and momentum
constraint equations with $\|D^m(\bar{g} - \delta)(x)\| = O(\|x\|^{-1-m})$ and
$\|D^m K(x)\| = O(\|x\|^{-2-m})$ for every finite derivative order $m \in \mathbb{N}$ on each end. -/
structure AsymptoticallyFlatVacuumData3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S) extends VacuumInitialData Vec3 S where
  complete : IsGeodesicallyComplete3 toVacuumInitialData.metric
  end_decay : ∀ (a : Fin E.numEnds) (m : ℕ),
    ∃ C_m : ℝ, 0 ≤ C_m ∧
      ∀ x : Vec3, E.R₀ + 1 ≤ ‖x‖ →
        ‖x‖ ^ (m + 1) *
          ‖iteratedFDeriv ℝ m
            (fun y => chartBilin3 (E.endChart a) toVacuumInitialData.metric.form y -
              euclidBilin3) x‖ ≤ C_m ∧
        ‖x‖ ^ (m + 2) *
          ‖iteratedFDeriv ℝ m
            (chartBilin3 (E.endChart a) toVacuumInitialData.second) x‖ ≤ C_m

/-- Open seminorm ball of radius $\varepsilon > 0$ at order $m \in \mathbb{N}$ on a compact subset
$K \subseteq c.\mathrm{target}$ of a smooth chart $c$ of $S$. -/
def coreSeminormBall3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (c : OpenPartialHomeomorph S Vec3) (K : Set Vec3) (m : ℕ)
    (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ) :
    Set (AsymptoticallyFlatVacuumData3 E) :=
  {D : AsymptoticallyFlatVacuumData3 E |
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < ε ∧
      ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m
          (fun y => chartBilin3 c D.toVacuumInitialData.metric.form y -
            chartBilin3 c D₀.toVacuumInitialData.metric.form y) x‖ ≤ θ ∧
        ‖iteratedFDeriv ℝ m
          (fun y => chartBilin3 c D.toVacuumInitialData.second y -
            chartBilin3 c D₀.toVacuumInitialData.second y) x‖ ≤ θ}

/-- Open weighted symbol-seminorm ball of radius $\varepsilon > 0$ at order $m \in \mathbb{N}$ on
the $a$-th asymptotically flat end $\{x \in \mathbb{R}^3 : R_0 + 1 \le \|x\|\}$. -/
def endSeminormBall3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S)
    (a : Fin E.numEnds) (m : ℕ)
    (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ) :
    Set (AsymptoticallyFlatVacuumData3 E) :=
  {D : AsymptoticallyFlatVacuumData3 E |
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < ε ∧
      ∀ x : Vec3, E.R₀ + 1 ≤ ‖x‖ →
        ‖x‖ ^ (m + 1) *
          ‖iteratedFDeriv ℝ m
            (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.metric.form y -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.metric.form y) x‖ ≤ θ ∧
        ‖x‖ ^ (m + 2) *
          ‖iteratedFDeriv ℝ m
            (fun y => chartBilin3 (E.endChart a) D.toVacuumInitialData.second y -
              chartBilin3 (E.endChart a) D₀.toVacuumInitialData.second y) x‖ ≤ θ}

/-- Subbasis of compact-chart $C^m$ seminorm balls and weighted end symbol-seminorm balls of all
finite orders $m \in \mathbb{N}$ on `AsymptoticallyFlatVacuumData3 E`. -/
def weightedSmoothSubbasis3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    Set (Set (AsymptoticallyFlatVacuumData3 E)) :=
  {U | ∃ (c : OpenPartialHomeomorph S Vec3) (K : Set Vec3) (m : ℕ)
        (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ),
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec3) ∞ S ∧
      IsCompact K ∧ K ⊆ c.target ∧ 0 < ε ∧
      U = coreSeminormBall3 E c K m D₀ ε} ∪
  {U | ∃ (a : Fin E.numEnds) (m : ℕ)
        (D₀ : AsymptoticallyFlatVacuumData3 E) (ε : ℝ),
      0 < ε ∧ U = endSeminormBall3 E a m D₀ ε}

/-- Canonical weighted smooth ($C^\infty_{-1} \times C^\infty_{-2}$) topology on the space of
smooth complete asymptotically flat vacuum initial data sets on $(S, E)$. -/
@[instance_reducible]
def weightedSmoothTopology3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S) :
    TopologicalSpace (AsymptoticallyFlatVacuumData3 E) :=
  TopologicalSpace.generateFrom (weightedSmoothSubbasis3 E)

/-- Globally hyperbolic 4D Einstein vacuum ($\operatorname{Ric}(g) = 0$) Cauchy development
$(M, g, T, m)$ of smooth 3D vacuum initial data $D = (S, \bar{g}, K)$. -/
structure IsGloballyHyperbolicVacuumDevelopment4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (D : VacuumInitialData Vec3 S)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (m : SpacelikeMarking g Vec3 S) : Prop where
  is_vacuum : g.IsVacuum
  strongly_causal : T.StronglyCausal
  compact_diamonds : ∀ p q : M, IsCompact (T.causalDiamond p q)
  cauchy_slice : T.IsCauchyOn (Set.range m.map) Set.univ
  achronal_slice : CauchySplitting.Achronal T (Set.range m.map)
  future_normal : ∀ s : S, g.form (m.map s) (T.field (m.map s)) (m.normal s) < 0
  induced_metric_eq : ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, Vec3) s),
    m.inducedForm s u v = D.metric.form s u v
  second_form_eq : m.HasSecondForm D.second

/-- Choquet-Bruhat–Geroch Maximal Globally Hyperbolic 4D Einstein Vacuum Development (MGHD)
$(M, g, T, m)$ of $D = (S, \bar{g}, K)$: a globally hyperbolic 4D vacuum development into
which every globally hyperbolic 4D vacuum development of $D$ admits a smooth isometric
time-orientation- and Cauchy-slice-preserving open embedding. -/
structure IsMaximalGloballyHyperbolicVacuumDevelopment4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (D : VacuumInitialData Vec3 S)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (m : SpacelikeMarking g Vec3 S) : Prop where
  toDevelopment : IsGloballyHyperbolicVacuumDevelopment4 D g T m
  maximal : ∀ (M' : Type) (ts' : TopologicalSpace M'),
    letI : TopologicalSpace M' := ts'
    ∀ (_ : T2Space M') (_ : SecondCountableTopology M') (_ : ConnectedSpace M')
      (cs' : ChartedSpace Vec4 M'),
      letI : ChartedSpace Vec4 M' := cs'
      ∀ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M')
        (g' : LorentzianMetric 𝓘(ℝ, Vec4) M') (T' : TimeOrientation g')
        (m' : SpacelikeMarking g' Vec3 S),
        IsGloballyHyperbolicVacuumDevelopment4 D g' T' m' →
        ∃ ψ : M' → M,
          ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ ψ ∧
          Function.Injective ψ ∧
          IsOpenMap ψ ∧
          (∀ (x : M') (u v : TangentSpace 𝓘(ℝ, Vec4) x),
            g.form (ψ x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ψ x u)
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ψ x v) = g'.form x u v) ∧
          (∀ x : M',
            g.form (ψ x) (T.field (ψ x))
              (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ψ x (T'.field x)) < 0) ∧
          (∀ s : S, ψ (m'.map s) = m.map s)

/-- Continuous symmetric nondegenerate covariant $(0, 2)$ metric of Lorentzian index one
$(-, +, +, +)$ on a smooth four-manifold $M_{\mathrm{ext}}$. -/
structure ContinuousLorentzianMetric4 (M_ext : Type*) [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] where
  form : (x : M_ext) → TangentSpace 𝓘(ℝ, Vec4) x →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) x →L[ℝ] ℝ
  continuous_form :
    Continuous (fun x ↦ TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x (form x))
  symmetric : ∀ (x : M_ext) (u v : TangentSpace 𝓘(ℝ, Vec4) x), form x u v = form x v u
  nondegenerate : ∀ x : M_ext, Function.Injective (form x)
  index_one : ∀ x : M_ext, ∃ t : TangentSpace 𝓘(ℝ, Vec4) x, form x t t = -1 ∧
    ∀ u : TangentSpace 𝓘(ℝ, Vec4) x, form x t u = 0 → u ≠ 0 → 0 < form x u u

/-- Coordinate matrix components $(g_{\mathrm{ext}})_{\mu\nu}(y)$ of a continuous Lorentzian metric
in a smooth chart $c : M_{\mathrm{ext}} \rightharpoonup \mathbb{R}^4$. -/
def cMetricInChart4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) (y : Vec4) (μ ν : Fin 4) : ℝ :=
  let x := c.symm y
  g_ext.form x (AtlasChart.field c (basisVec4 μ) x) (AtlasChart.field c (basisVec4 ν) x)

/-- Distributional $W^{1,2}_{\mathrm{loc}}$ regularity of a continuous nondegenerate Lorentzian
metric $g_{\mathrm{ext}}$ across the maximal smooth atlas of $M_{\mathrm{ext}}$ (equivalently,
local square-integrability $\Gamma \in L^2_{\mathrm{loc}}$ of its weak Levi-Civita connection
coefficients since $g_{\mathrm{ext}}, g_{\mathrm{ext}}^{-1} \in C^0 \subseteq L^\infty_{\mathrm{loc}}$). -/
def HasWeakChartDerivativesInL2Loc4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) : Prop :=
  ∀ c : OpenPartialHomeomorph M_ext Vec4,
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M_ext →
    ∃ D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ,
      (∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          MemLp (D σ μ ν) (2 : ENNReal) (volume.restrict K)) ∧
      (∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          (∫ y : Vec4, cMetricInChart4 g_ext c y μ ν * (fderiv ℝ φ y (basisVec4 σ))) =
            -(∫ y : Vec4, D σ μ ν y * φ y))

/-- Proper $C^0 \cap W^{1,2}_{\mathrm{loc}}$ Lorentzian extension
$\iota : (M, g) \hookrightarrow (M_{\mathrm{ext}}, g_{\mathrm{ext}})$ into a connected Hausdorff
second-countable smooth four-manifold $M_{\mathrm{ext}}$ (with no symmetry and no Einstein field
equation imposed on $(M_{\mathrm{ext}}, g_{\mathrm{ext}})$). -/
structure IsProperC0W12LocExtension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext] [SecondCountableTopology M_ext]
    [ConnectedSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  smooth_emb : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Vec4) x),
    g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x u)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x v) = g.form x u v
  weak_w12 : HasWeakChartDerivativesInL2Loc4 g_ext

/-- Future timelike boundary $\partial^+ \iota(M) \subseteq M_{\mathrm{ext}}$ of a continuous
Lorentzian extension: boundary points $p_{\mathrm{ext}} \notin \operatorname{range} \iota$ reached
at $s = 1$ by a smooth $g_{\mathrm{ext}}$-timelike curve $\gamma : \mathbb{R} \to M_{\mathrm{ext}}$
whose segment $\gamma([0, 1))$ lies in $\operatorname{range} \iota$ and is future-directed with
respect to $T$. -/
def futureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0)}

/-- Future $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extendibility of a 4D time-oriented Lorentzian
spacetime $(M, g, T)$. -/
def IsFutureC0W12LocExtendible4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) : Prop :=
  ∃ (M_ext : Type) (ts : TopologicalSpace M_ext),
    letI : TopologicalSpace M_ext := ts
    ∃ (_ : T2Space M_ext) (_ : SecondCountableTopology M_ext) (_ : ConnectedSpace M_ext)
      (cs : ChartedSpace Vec4 M_ext),
      letI : ChartedSpace Vec4 M_ext := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext)
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0W12LocExtension4 g g_ext ι ∧
          (futureBoundary4 g T g_ext ι).Nonempty

/-- A 3D vacuum initial data set $D = (S, \bar{g}, K)$ satisfies Christodoulou's
$C^0 \cap W^{1,2}_{\mathrm{loc}}$ future-inextendibility property if it admits a Maximal Globally
Hyperbolic 4D Einstein Vacuum Development and every such maximal development is future-inextendible
in $C^0 \cap W^{1,2}_{\mathrm{loc}}$. -/
def HasC0W12InextendibleMaximalVacuumDevelopment4
    {S : Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (D : VacuumInitialData Vec3 S) : Prop :=
  (∃ (M : Type) (ts : TopologicalSpace M),
    letI : TopologicalSpace M := ts
    ∃ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (cs : ChartedSpace Vec4 M),
      letI : ChartedSpace Vec4 M := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
        (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
        (m : SpacelikeMarking g Vec3 S),
        IsMaximalGloballyHyperbolicVacuumDevelopment4 D g T m) ∧
  (∀ (M : Type) (ts : TopologicalSpace M),
    letI : TopologicalSpace M := ts
    ∀ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
      (cs : ChartedSpace Vec4 M),
      letI : ChartedSpace Vec4 M := cs
      ∀ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
        (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
        (m : SpacelikeMarking g Vec3 S),
        IsMaximalGloballyHyperbolicVacuumDevelopment4 D g T m →
          ¬ IsFutureC0W12LocExtendible4 g T)

/-- **4D Asymptotically Flat Vacuum Future Strong Cosmic Censorship Conjecture (All-Order Weighted
Smooth Dense-$G_\delta$ Formulation)**:
For every smooth connected Hausdorff second-countable asymptotically flat 3-manifold $(S, E)$,
a dense $G_\delta$ (hence meagre-complement) subset of the space of smooth, geodesically complete,
all-order symbol-bounded asymptotically flat 4D Einstein vacuum initial data sets in
`weightedSmoothTopology3 E` admits a Maximal Globally Hyperbolic 4D Einstein Vacuum Development
($\operatorname{Ric}(g) = 0$) that is future-inextendible as a $C^0 \cap W^{1,2}_{\mathrm{loc}}$
Lorentzian manifold. -/
def Claim.strong_cosmic_censorship_4d_vacuum : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ConnectedSpace S] [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S),
    letI : TopologicalSpace (AsymptoticallyFlatVacuumData3 E) := weightedSmoothTopology3 E
    ∃ G : Set (AsymptoticallyFlatVacuumData3 E),
      IsGδ G ∧ Dense G ∧
      ∀ D ∈ G, HasC0W12InextendibleMaximalVacuumDevelopment4 D.toVacuumInitialData

end TruthMines.Results.StrongCosmicCensorship
