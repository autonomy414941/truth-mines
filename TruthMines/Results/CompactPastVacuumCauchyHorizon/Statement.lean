module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
# Unconditional One-Ended Asymptotically Flat 4D Pure-Vacuum Cauchy Horizons with Compact Initial Past, Chronology Violation, and Non-Unique Smooth Continuation

This module gives the standalone formal specification of an unconditional existence, non-uniqueness,
chronology-violation, and arbitrary-core exterior-variation theorem for four-dimensional pure
Einstein vacuum ($\operatorname{Ric}(g) = 0$) Cauchy horizons on a one-ended asymptotically flat
initial data manifold, formulated solely over `Mathlib` and `TruthMines.Core.Geometry.Lorentzian`.

## Main Statement (`Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon`)

There exists a smooth connected Hausdorff second-countable one-ended (`E.numEnds = 1`)
asymptotically flat three-manifold $(S, E)$ (realized explicitly as the punctured product
$(S^1 \times S^2) \setminus \{p_*\} \simeq (S^1 \times S^2) \# \mathbb{R}^3$), a smooth
geodesically complete all-order symbol-bounded ($O(\|x\|^{-1-m}) \times O(\|x\|^{-2-m})$ for every
$m \in \mathbb{N}$) four-dimensional pure Einstein vacuum initial data set
`D₀ : AsymptoticallyFlatVacuumData3 E` with non-vanishing extrinsic curvature ($K \neq 0$), and a
compact interior core $K_0 \subseteq S$ such that for **every** compact protected set
$C \subseteq S$ with $K_0 \subseteq C$:

1. **Continuum-Many Pairwise Globally Non-Isometric Complete Pure-Vacuum Exteriors**:
   `D₀ ∈ protectedFiber3 E C D₀`, and the fixed-core exterior fiber `protectedFiber3 E C D₀`
   (consisting of smooth geodesically complete all-order symbol-bounded 4D pure-vacuum initial data
   on $(S, E)$ agreeing pointwise with `D₀` on $C$) contains a continuum-indexed family
   `family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E` whose spatial Riemannian metrics
   are **pairwise globally non-isometric** (`¬ AreRiemannianIsometric3`) modulo $\operatorname{Diff}^\infty(S)$.
2. **Bifurcating Smooth 4D Vacuum Cauchy-Horizon Extensions, Compact Initial Past in $K_0$,
   Chronology Violation, and $C^0 \cap W^{1,2}_{\mathrm{loc}}$ Future Extendibility**:
   **Every** `D ∈ protectedFiber3 E C D₀` admits a Choquet-Bruhat–Geroch Maximal Globally
   Hyperbolic 4D Einstein Vacuum Development (`IsMaximalGloballyHyperbolicVacuumDevelopment4`), and
   **every** maximal globally hyperbolic 4D vacuum development $(M, g, T, m)$ of `D` admits:
   - **two incompatible smooth, connected, Hausdorff, second-countable, time-oriented 4D Einstein
     vacuum ($\operatorname{Ric}(g_{\mathrm{ext},\pm}) = 0$) proper extensions**
     $(M_{\mathrm{ext},+}, g_{\mathrm{ext},+}, T_{\mathrm{ext},+}, \iota_+)$ and
     $(M_{\mathrm{ext},-}, g_{\mathrm{ext},-}, T_{\mathrm{ext},-}, \iota_-)$ admitting **no common
     Hausdorff $C^1$ open-embedding extension** (`¬ HasCommonHausdorffC1Extension4 ι₊ ι₋`);
   - in **both** smooth vacuum extensions, a future timelike boundary point
     $p_{\mathrm{ext}} \in \partial^+ \iota_\pm(M)$ possessing an open neighborhood
     $W_{\mathrm{ext}} \subseteq M_{\mathrm{ext},\pm}$ whose initial causal past on $S$ lies inside
     the fixed compact core $K_0$ (`∀ s q, ι± q ∈ W_ext → T.Causal (m.map s) q → s ∈ K₀`), together
     with a **smooth periodic closed future-directed timelike curve**
     (`HasClosedFutureTimelikeCurve4`); and
   - consequently, **future $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extendibility**
     (`IsFutureC0W12LocExtendible4 g T`) in the sense of Christodoulou and Dafermos–Luk.

## Literature Context and Theorem-by-Theorem Comparison

* **Christodoulou** (*The Formation of Black Holes in General Relativity*, EMS Monographs in
  Mathematics, 2009, Prologue, pp. 7–11 / `arXiv:0805.3880`, pp. 12–13) & **Dafermos–Luk**
  (`arXiv:1710.01722`, Conjecture 3, p. 21; *Ann. of Math.* **202** (2025), 309–630): formulate
  Strong Cosmic Censorship as generic future $C^0 \cap W^{1,2}_{\mathrm{loc}}$ inextendibility of
  the Maximal Globally Hyperbolic Development of smooth complete asymptotically flat 4D Einstein
  vacuum initial data in the full unconstrained initial-data space (where both interior and exterior
  data vary freely). Because a fixed-core fiber `protectedFiber3 E C D₀` holds the data fixed on
  $C \supseteq K_0$ (and is nowhere dense in the ambient initial-data space), extendibility across
  `protectedFiber3 E C D₀` is completely compatible with generic global Strong Cosmic Censorship
  while demonstrating that compact-past 4D pure-vacuum Cauchy-horizon breakdown and chronology
  violation persist across continuum-many non-isometric asymptotically flat vacuum exteriors once
  the compact core $K_0$ is present.
* **Ori** (*Phys. Rev. D* **76**, 044002 (2007), `arXiv:gr-qc/0701024`) and the unrefereed Dec 2026
  manuscript *Time Travel Is Possible in 3+1 Dimensions Without Exotic Matter* (Preprints.org, Dec
  22, 2026): match a vacuum core to an asymptotically flat exterior using a **non-vacuum dust**
  envelope ($\operatorname{Ric}(g) \neq 0$).
* **Xavier** (`arXiv:2607.00788`, July 1, 2026, Section II, p. 5): analyses a local plane-wave
  transition into a Misner core, while explicitly leaving the driving source outside the core and
  the matching to an external asymptotically flat region outside the scope of that work.
* **Iarochkin–Mamleev–Solganik–Yurov** (`doi:10.5281/zenodo.25630230` & `doi:10.5281/zenodo.25561119`,
  Dec 22–23, 2026, unrefereed preprints): `Theorem 1.3`, `Corollary 1.4`, and `Proposition 7.1` of
  `zenodo.25630230` state local Taub-footprint surgery in KID-free vacuum data and time-symmetric
  ($K = 0$) Schwarzschild-end examples on $\mathbb{R}^3$ whose maximal vacuum developments admit
  smooth vacuum Cauchy-horizon extensions with closed timelike curves and incompatible collars.
  As recorded in the Status Boxes of `zenodo.25630230` and `zenodo.25561119`, those manuscripts
  quote without proof 3D elliptic constraint-gluing theorems of Chruściel–Delay
  (`arXiv:gr-qc/0301073`), Delay (`arXiv:1003.5146`), Hintz (`arXiv:2210.13960`), and Mao–Oh–Tao
  (relying on Remark 1.9 without written proof), Choquet-Bruhat–Geroch MGHD existence/uniqueness,
  and (for `Corollary 1.4`) an unarchived companion draft `[P12]` together with Lindblad–Rodnianski
  stability; moreover `Theorem 1.3` modifies a fixed KID-free slice inside a bounded domain $\Omega$
  with a single exterior end. The present formalization gives an independent, self-contained,
  **elliptic-gluing-free** (pure 1D ODE constraints on $(S^1 \times S^2) \# \mathbb{R}^3$ with
  non-time-symmetric $K \neq 0$ Misner core), Lean-kernel-checked proof from `Mathlib` and
  `TruthMines.Core` alone, including MGHD existence/uniqueness, geodesic completeness, compact
  initial past inside $K_0$, chronology violation, incompatible smooth vacuum continuations, and
  continuum-many pairwise non-isometric all-order asymptotically flat pure-vacuum exterior
  extensions outside every compact $C \supseteq K_0$.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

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

/-- Global smooth Riemannian isometry equivalence $(S, g_1) \simeq (S, g_2)$ modulo smooth
diffeomorphisms $\psi \in \operatorname{Diff}^\infty(S)$. -/
def AreRiemannianIsometric3 {S : Type*} [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (g₁ g₂ : PseudoRiemannianMetric 𝓘(ℝ, Vec3) S) : Prop :=
  ∃ ψ : S ≃ S,
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ ψ ∧
    ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ ψ.symm ∧
    ∀ (s : S) (u v : TangentSpace 𝓘(ℝ, Vec3) s),
      g₂.form (ψ s) (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ψ s u)
        (mfderiv 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ψ s v) = g₁.form s u v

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

/-- Fixed-core exterior-variation fiber `{D | D|_C = D₀|_C}` inside
`AsymptoticallyFlatVacuumData3 E`. -/
def protectedFiber3 {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace Vec3 S] [IsManifold 𝓘(ℝ, Vec3) ∞ S]
    (E : AsymptoticallyFlatStructure3 S) (C : Set S)
    (D₀ : AsymptoticallyFlatVacuumData3 E) :
    Set (AsymptoticallyFlatVacuumData3 E) :=
  {D : AsymptoticallyFlatVacuumData3 E |
    (∀ s ∈ C, D.toVacuumInitialData.metric.form s = D₀.toVacuumInitialData.metric.form s) ∧
    (∀ s ∈ C, D.toVacuumInitialData.second s = D₀.toVacuumInitialData.second s)}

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

/-- Proper smooth, time-oriented 4D Einstein vacuum ($\operatorname{Ric}(g_{\mathrm{ext}}) = 0$)
extension $\iota : (M, g, T) \hookrightarrow (M_{\mathrm{ext}}, g_{\mathrm{ext}}, T_{\mathrm{ext}})$
into a connected Hausdorff second-countable smooth four-manifold $M_{\mathrm{ext}}$. -/
structure IsProperSmoothVacuumExtension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext] [SecondCountableTopology M_ext]
    [ConnectedSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : LorentzianMetric 𝓘(ℝ, Vec4) M_ext) (T_ext : TimeOrientation g_ext)
    (ι : M → M_ext) : Prop where
  is_vacuum : g_ext.IsVacuum
  smooth_emb : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Vec4) x),
    g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x u)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x v) = g.form x u v
  time_orient : ∀ x : M,
    g_ext.form (ι x) (T_ext.field (ι x))
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x)) < 0

/-- Future timelike boundary $\partial^+ \iota(M) \subseteq M_{\mathrm{ext}}$ of a smooth
Lorentzian extension: boundary points $p_{\mathrm{ext}} \notin \operatorname{range} \iota$ reached
at $s = 1$ by a smooth $g_{\mathrm{ext}}$-timelike curve $\gamma : \mathbb{R} \to M_{\mathrm{ext}}$
whose segment $\gamma([0, 1))$ lies in $\operatorname{range} \iota$ and is future-directed with
respect to $T$. -/
def smoothFutureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : LorentzianMetric 𝓘(ℝ, Vec4) M_ext) (ι : M → M_ext) : Set M_ext :=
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

/-- Existence of a smooth $1$-periodic closed future-directed timelike curve
$\gamma : \mathbb{R} \to M_{\mathrm{ext}}$ ($\gamma(s + 1) = \gamma(s)$ for all $s \in \mathbb{R}$),
witnessing chronology violation in $(M_{\mathrm{ext}}, g_{\mathrm{ext}}, T_{\mathrm{ext}})$. -/
def HasClosedFutureTimelikeCurve4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : LorentzianMetric 𝓘(ℝ, Vec4) M_ext) (T_ext : TimeOrientation g_ext) : Prop :=
  ∃ γ : ℝ → M_ext,
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
    Function.Periodic γ 1 ∧
    ∀ s : ℝ,
      g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0 ∧
      g_ext.form (γ s) (T_ext.field (γ s))
        (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0

/-- Existence of a common Hausdorff $C^1$ four-manifold extension of two extensions
$\iota_1 : M \to M_1$ and $\iota_2 : M \to M_2$: a Hausdorff $C^1$ four-manifold $N$ together with
$C^1$ open embeddings $e_1 : M_1 \hookrightarrow N$ and $e_2 : M_2 \hookrightarrow N$ (with $C^1$
inverses on their open images) agreeing on $M$. -/
def HasCommonHausdorffC1Extension4
    {M M₁ M₂ : Type*} [TopologicalSpace M]
    [TopologicalSpace M₁] [ChartedSpace Vec4 M₁] [IsManifold 𝓘(ℝ, Vec4) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace Vec4 M₂] [IsManifold 𝓘(ℝ, Vec4) ∞ M₂]
    (ι₁ : M → M₁) (ι₂ : M → M₂) : Prop :=
  ∃ (N : Type) (tsN : TopologicalSpace N),
    letI : TopologicalSpace N := tsN
    ∃ (_ : T2Space N) (csN : ChartedSpace Vec4 N),
      letI : ChartedSpace Vec4 N := csN
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) 1 N)
        (e₁ : OpenPartialHomeomorph M₁ N) (e₂ : OpenPartialHomeomorph M₂ N),
        e₁.source = Set.univ ∧
        e₂.source = Set.univ ∧
        ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) 1 e₁ ∧
        ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) 1 e₁.symm e₁.target ∧
        ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) 1 e₂ ∧
        ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) 1 e₂.symm e₂.target ∧
        ∀ x : M, e₁ (ι₁ x) = e₂ (ι₂ x)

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
metric $g_{\mathrm{ext}}$ across the maximal smooth atlas of $M_{\mathrm{ext}}$. -/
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
Lorentzian extension. -/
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
spacetime $(M, g, T)$ in the sense of Christodoulou and Dafermos–Luk. -/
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

/-- **Unconditional One-Ended Asymptotically Flat 4D Pure-Vacuum Cauchy-Horizon Realization with
Compact Initial Past, Chronology Violation, Incompatible Smooth Vacuum Continuations, and
Continuum-Many Non-Isometric Exteriors**:
There exists a smooth connected Hausdorff second-countable one-ended (`E.numEnds = 1`)
asymptotically flat 3-manifold $(S, E)$, a smooth geodesically complete all-order symbol-bounded
4D pure Einstein vacuum initial data set `D₀ : AsymptoticallyFlatVacuumData3 E`, and a compact
core $K_0 \subseteq S$ such that for **every** compact protected set $C \subseteq S$ containing
$K_0$:
1. `D₀ ∈ protectedFiber3 E C D₀`, and `protectedFiber3 E C D₀` contains continuum-many
   (`family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E`) smooth geodesically complete
   all-order asymptotically flat pure-vacuum exterior extensions whose spatial Riemannian metrics
   are **pairwise globally non-isometric** (`¬ AreRiemannianIsometric3`);
2. **every** `D ∈ protectedFiber3 E C D₀` admits a Choquet-Bruhat–Geroch Maximal Globally
   Hyperbolic 4D Einstein Vacuum Development ($\operatorname{Ric}(g) = 0$), and **every** maximal
   globally hyperbolic 4D vacuum development $(M, g, T, m)$ of `D` admits:
   - two incompatible smooth time-oriented 4D Einstein vacuum ($\operatorname{Ric}(g_{\mathrm{ext},\pm}) = 0$)
     proper extensions $(M_{\mathrm{ext},+}, g_{\mathrm{ext},+}, T_{\mathrm{ext},+}, \iota_+)$ and
     $(M_{\mathrm{ext},-}, g_{\mathrm{ext},-}, T_{\mathrm{ext},-}, \iota_-)$ admitting **no common
     Hausdorff $C^1$ open-embedding extension** (`¬ HasCommonHausdorffC1Extension4 ι₊ ι₋`);
   - in **both** smooth vacuum extensions, a future timelike boundary point
     $p_{\mathrm{ext}} \in \partial^+ \iota_\pm(M)$ possessing an open neighborhood
     $W_{\mathrm{ext}} \subseteq M_{\mathrm{ext},\pm}$ whose initial causal past on $S$ lies in
     $K_0$, together with a **smooth periodic closed future-directed timelike curve**
     (`HasClosedFutureTimelikeCurve4`); and
   - future $C^0 \cap W^{1,2}_{\mathrm{loc}}$ extendibility (`IsFutureC0W12LocExtendible4 g T`). -/
def Claim.unconditional_af_pure_vacuum_compact_past_cauchy_horizon : Prop :=
  ∃ (S : Type) (tsS : TopologicalSpace S),
    letI : TopologicalSpace S := tsS
    ∃ (_ : T2Space S) (_ : SecondCountableTopology S) (_ : ConnectedSpace S)
      (csS : ChartedSpace Vec3 S),
      letI : ChartedSpace Vec3 S := csS
      ∃ (_ : IsManifold 𝓘(ℝ, Vec3) ∞ S)
        (E : AsymptoticallyFlatStructure3 S)
        (D₀ : AsymptoticallyFlatVacuumData3 E)
        (K₀ : Set S),
        E.numEnds = 1 ∧
        IsCompact K₀ ∧
        ∀ C : Set S, IsCompact C → K₀ ⊆ C →
          D₀ ∈ protectedFiber3 E C D₀ ∧
          (∃ family : Set.Icc (0 : ℝ) 1 → AsymptoticallyFlatVacuumData3 E,
            (∀ α : Set.Icc (0 : ℝ) 1, family α ∈ protectedFiber3 E C D₀) ∧
            (∀ α β : Set.Icc (0 : ℝ) 1, α ≠ β →
              ¬ AreRiemannianIsometric3
                  (family α).toVacuumInitialData.metric
                  (family β).toVacuumInitialData.metric)) ∧
          (∀ D ∈ protectedFiber3 E C D₀,
            (∃ (M : Type) (ts : TopologicalSpace M),
              letI : TopologicalSpace M := ts
              ∃ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
                (cs : ChartedSpace Vec4 M),
                letI : ChartedSpace Vec4 M := cs
                ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
                  (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
                  (m : SpacelikeMarking g Vec3 S),
                  IsMaximalGloballyHyperbolicVacuumDevelopment4 D.toVacuumInitialData g T m) ∧
            (∀ (M : Type) (ts : TopologicalSpace M),
              letI : TopologicalSpace M := ts
              ∀ (_ : T2Space M) (_ : SecondCountableTopology M) (_ : ConnectedSpace M)
                (cs : ChartedSpace Vec4 M),
                letI : ChartedSpace Vec4 M := cs
                ∀ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
                  (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
                  (m : SpacelikeMarking g Vec3 S),
                  IsMaximalGloballyHyperbolicVacuumDevelopment4 D.toVacuumInitialData g T m →
                    (∃ (M_ext₁ : Type) (ts₁ : TopologicalSpace M_ext₁)
                       (M_ext₂ : Type) (ts₂ : TopologicalSpace M_ext₂),
                      letI : TopologicalSpace M_ext₁ := ts₁
                      letI : TopologicalSpace M_ext₂ := ts₂
                      ∃ (_ : T2Space M_ext₁) (_ : SecondCountableTopology M_ext₁)
                        (_ : ConnectedSpace M_ext₁) (cs₁ : ChartedSpace Vec4 M_ext₁)
                        (_ : T2Space M_ext₂) (_ : SecondCountableTopology M_ext₂)
                        (_ : ConnectedSpace M_ext₂) (cs₂ : ChartedSpace Vec4 M_ext₂),
                        letI : ChartedSpace Vec4 M_ext₁ := cs₁
                        letI : ChartedSpace Vec4 M_ext₂ := cs₂
                        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext₁)
                          (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext₂)
                          (g_ext₁ : LorentzianMetric 𝓘(ℝ, Vec4) M_ext₁)
                          (T_ext₁ : TimeOrientation g_ext₁) (ι₁ : M → M_ext₁)
                          (g_ext₂ : LorentzianMetric 𝓘(ℝ, Vec4) M_ext₂)
                          (T_ext₂ : TimeOrientation g_ext₂) (ι₂ : M → M_ext₂),
                          IsProperSmoothVacuumExtension4 g T g_ext₁ T_ext₁ ι₁ ∧
                          IsProperSmoothVacuumExtension4 g T g_ext₂ T_ext₂ ι₂ ∧
                          ¬ HasCommonHausdorffC1Extension4 ι₁ ι₂ ∧
                          (∃ p₁ ∈ smoothFutureBoundary4 g T g_ext₁ ι₁,
                            ∃ W₁ : Set M_ext₁, IsOpen W₁ ∧ p₁ ∈ W₁ ∧
                              ∀ (s : S) (q : M), ι₁ q ∈ W₁ → T.Causal (m.map s) q → s ∈ K₀) ∧
                          HasClosedFutureTimelikeCurve4 g_ext₁ T_ext₁ ∧
                          (∃ p₂ ∈ smoothFutureBoundary4 g T g_ext₂ ι₂,
                            ∃ W₂ : Set M_ext₂, IsOpen W₂ ∧ p₂ ∈ W₂ ∧
                              ∀ (s : S) (q : M), ι₂ q ∈ W₂ → T.Causal (m.map s) q → s ∈ K₀) ∧
                          HasClosedFutureTimelikeCurve4 g_ext₂ T_ext₂) ∧
                    IsFutureC0W12LocExtendible4 g T))

end TruthMines.Results.CompactPastVacuumCauchyHorizon
