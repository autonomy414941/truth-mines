module

public import TruthMines.VacuumTrappedSurfaces.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Four-Dimensional Maximal Vacuum Developments and Shrinking-Cone Windows

Core coordinate-free and chart-level geometric definitions for scale-invariant local continuation
at a candidate naked-singularity shrinking end in four-dimensional pure Einstein vacuum
(`Ric^{(4)}(g) = 0`, signature `(-, +, +, +)`):

1. **4D Lorentzian Einstein vacuum calculus on `ℝ^{1+3}`** (`SpacetimePt4`, `Sym2Field4`,
   `IsLorentzianMetric4`, `christoffel4`, `riemann4`, `riemannCov4`, `ricci4`, `kretschmann4`,
   `SatisfiesEinsteinVacuum4`).
2. **Canonical `3 + 1` ADM decomposition and observer Riemannian geometry** (`admSpatialBlock4`,
   `admShiftVec4`, `admLapseSq4`, `admLapse4`, `admObserverVec4`, `admObserverCovec4`,
   `observerRiemannianMetric4`, `observerRiemannianInv4`, `covDerivVec4`,
   `observerDeformationNormSq4`, `observerDeformationNorm4`), with exact algebraic reconstruction
   and inverse-metric identities.
3. **Smooth oriented time-oriented 4D vacuum developments and geometric maximality**
   (`SmoothOrientedAtlas4`, `IsCompatibleOrientedChart4`, `VacuumDevelopment4`,
   `IsFutureCausalSegment4`, `HasFutureCausalCurve4`, `inCausalFutureOfSet4`, `IsAcausalSet4`,
   `IsInextendibleCausalCurve4`, `IsSmoothEmbeddedSpacelikeHypersurface4`,
   `IsTimeOrientedIsometricEmbedding4`, `IsMaximalVacuumDevelopment4`), formulated with genuine
   smooth oriented transition atlases and locally Lipschitz causal curves and with **zero**
   postulated PDE estimates, continuation hypotheses, or domain-of-dependence axioms.
4. **Punctured shrinking-cone windows and scale-invariant logarithmic deformation average**
   (`shrinkingCone4`, `coneBaseMargin4`, `ShrinkingVacuumEndWindow4`, `windowDeformationMax4`,
   `HasSmallLogDeformationAvg4`).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Four-dimensional Lorentzian Einstein vacuum calculus on `ℝ^{1+3}` -/

/-- Four-dimensional spacetime coordinate space `ℝ^{1+3}` (`0` = time `t`, `1..3` = `x¹..x³`). -/
abbrev SpacetimePt4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Embed `(t, x) ∈ ℝ × ℝ³` into `SpacetimePt4`. -/
def mkSpacetimePt4 (t : ℝ) (x : Vec3) : SpacetimePt4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    if _ : μ = 0 then t else x ⟨μ.val - 1, by omega⟩

/-- Extract spatial `Vec3` coordinates `(p 1, p 2, p 3)` from `p : SpacetimePt4`. -/
def spatialPart4 (p : SpacetimePt4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => p ⟨i.val + 1, by omega⟩

@[simp]
lemma mkSpacetimePt4_zero (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x 0 = t := rfl

@[simp]
lemma mkSpacetimePt4_succ (t : ℝ) (x : Vec3) (i : Fin 3) :
    mkSpacetimePt4 t x ⟨i.val + 1, by omega⟩ = x i := by
  simp [mkSpacetimePt4]

@[simp]
lemma spatialPart4_apply (p : SpacetimePt4) (i : Fin 3) :
    spatialPart4 p i = p ⟨i.val + 1, by omega⟩ := rfl

@[simp]
lemma spatialPart4_mkSpacetimePt4 (t : ℝ) (x : Vec3) :
    spatialPart4 (mkSpacetimePt4 t x) = x := by
  ext i; simp

@[simp]
lemma mkSpacetimePt4_eta (p : SpacetimePt4) :
    mkSpacetimePt4 (p 0) (spatialPart4 p) = p := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    exact mkSpacetimePt4_zero (p 0) (spatialPart4 p)
  · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
    let i : Fin 3 := ⟨μ.val - 1, by omega⟩
    have hμi : μ = ⟨i.val + 1, by omega⟩ := by
      ext
      dsimp [i]
      omega
    rw [hμi, mkSpacetimePt4_succ]
    rfl

/-- Spatial index `i : Fin 3` shifted into `Fin 4` as `i + 1 ∈ {1, 2, 3}`. -/
def spatialIdx4 (i : Fin 3) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

@[simp]
lemma spatialIdx4_ne_zero (i : Fin 3) : spatialIdx4 i ≠ 0 := by
  intro h
  have : i.val + 1 = 0 := congrArg Fin.val h
  omega

/-- Standard `μ`-th basis vector `e_μ` in `SpacetimePt4`. -/
def basisE4 (μ : Fin 4) : SpacetimePt4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Continuous linear `μ`-th coordinate projection `p ↦ p μ` on `SpacetimePt4`. -/
def coordCLM4 (μ : Fin 4) : SpacetimePt4 →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

/-- `μ`-th spacetime partial derivative `∂_μ f (p)` on `ℝ^{1+3}`. -/
def pderivE4 (μ : Fin 4) (f : SpacetimePt4 → ℝ) (p : SpacetimePt4) : ℝ :=
  fderiv ℝ f p (basisE4 μ)

/-- Covariant `(0, 2)` spacetime metric/tensor field on `ℝ^{1+3}`. -/
abbrev Sym2Field4 : Type := SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Standard 4D Minkowski metric `η = diag(-1, +1, +1, +1)` in signature `(-, +, +, +)`. -/
def minkowskiMetric4 : Sym2Field4 :=
  fun _ => Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1

/-- Lorentzian signature `(-, +, +, +)` on `U ⊆ ℝ^{1+3}`: symmetric, negative determinant,
timelike direction, and positive-definite 3D spatial subspace. -/
structure IsLorentzianMetric4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  symm : ∀ p ∈ U, (g4 p).IsSymm
  det_neg : ∀ p ∈ U, (g4 p).det < 0
  exists_timelike : ∀ p ∈ U, ∃ v : Fin 4 → ℝ, dotProduct v ((g4 p).mulVec v) < 0
  spatial_posDef : ∀ p ∈ U, ∃ E : Matrix (Fin 4) (Fin 3) ℝ, (Eᵀ * g4 p * E).PosDef

/-- 4D Levi-Civita Christoffel symbols `Γ^ρ_{αβ}(p)` of `g4`. -/
def christoffel4 (g4 : Sym2Field4) (p : SpacetimePt4) (ρ α β : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, (g4 p)⁻¹ ρ σ *
    (pderivE4 α (fun q => g4 q β σ) p +
     pderivE4 β (fun q => g4 q α σ) p -
     pderivE4 σ (fun q => g4 q α β) p)

/-- Full 4D Riemann curvature tensor `R^ρ_{σαβ}(p)` of `g4`. -/
def riemann4 (g4 : Sym2Field4) (p : SpacetimePt4) (ρ σ α β : Fin 4) : ℝ :=
  (pderivE4 α (fun q => christoffel4 g4 q ρ β σ) p -
   pderivE4 β (fun q => christoffel4 g4 q ρ α σ) p) +
  ∑ μ : Fin 4,
    (christoffel4 g4 p ρ α μ * christoffel4 g4 p μ β σ -
     christoffel4 g4 p ρ β μ * christoffel4 g4 p μ α σ)

/-- Fully covariant 4D Riemann tensor `R_{τσαβ}(p) = g_{τρ}(p) R^ρ_{σαβ}(p)`. -/
def riemannCov4 (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, g4 p τ ρ * riemann4 g4 p ρ σ α β

/-- 4D Ricci curvature tensor `Ric^{(4)}_{αβ}(p) = R^μ_{αμβ}(p)`. -/
def ricci4 (g4 : Sym2Field4) (p : SpacetimePt4) (α β : Fin 4) : ℝ :=
  ∑ μ : Fin 4, riemann4 g4 p μ α μ β

/-- 4D Kretschmann curvature scalar `K(p) = R_{τσαβ} R^{τσαβ}`. -/
def kretschmann4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    ∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
      (g4 p)⁻¹ τ τ' * (g4 p)⁻¹ σ σ' * (g4 p)⁻¹ α α' * (g4 p)⁻¹ β β' *
        riemannCov4 g4 p τ σ α β * riemannCov4 g4 p τ' σ' α' β'

/-- Exact nonlinear 4D Lorentzian Einstein vacuum field equations `Ric^{(4)}(g) = 0` on `U`. -/
structure SatisfiesEinsteinVacuum4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  lorentzian : IsLorentzianMetric4 g4 U
  ricci_eq_zero : ∀ p ∈ U, ∀ α β : Fin 4, ricci4 g4 p α β = 0

/-! ### 2. Canonical `3 + 1` ADM decomposition and observer Riemannian geometry -/

/-- Extract the `3 × 3` spatial metric block `h_{ij}(p) = g_{i+1, j+1}(p)` (`i, j ∈ Fin 3`). -/
def admSpatialBlock4 (g4 : Sym2Field4) (p : SpacetimePt4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g4 p (spatialIdx4 i) (spatialIdx4 j)

/-- Mixed time-space vector `g_{0, i+1}(p)` (`i ∈ Fin 3`). -/
def admTimeSpaceVec4 (g4 : Sym2Field4) (p : SpacetimePt4) : Fin 3 → ℝ :=
  fun i => g4 p 0 (spatialIdx4 i)

/-- Canonical ADM shift vector `β^i(p) = (h(p)⁻¹)^{ij} g_{0, j+1}(p)` (`i ∈ Fin 3`), so that
`g_{0, i+1} = h_{ij} β^j` whenever `h(p)` is nonsingular. -/
def admShiftVec4 (g4 : Sym2Field4) (p : SpacetimePt4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((admSpatialBlock4 g4 p)⁻¹.mulVec (admTimeSpaceVec4 g4 p))

/-- Squared ADM lapse `n(p)² = h_{ij}(p) β^i(p) β^j(p) - g_{00}(p)`, so that
`g_{00} = -n² + h_{ij} β^i β^j`. -/
def admLapseSq4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  dotProduct (fun i => admShiftVec4 g4 p i)
    ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i)) - g4 p 0 0

/-- Canonical positive ADM lapse `n(p) = √(h_{ij}(p) β^i(p) β^j(p) - g_{00}(p))`. -/
def admLapse4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  Real.sqrt (admLapseSq4 g4 p)

/-- Future-directed unit slice-normal observer field `T = n⁻¹ (∂_t - β^i ∂_i)` in coordinates
(`T⁰ = n⁻¹`, `T^{i+1} = -n⁻¹ β^i`). -/
def admObserverVec4 (g4 : Sym2Field4) (p : SpacetimePt4) : Fin 4 → ℝ :=
  fun μ =>
    if hμ : μ = 0 then (admLapse4 g4 p)⁻¹
    else -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p ⟨μ.val - 1, by omega⟩

/-- Lowered observer `1`-form `T^♭_α = g_{αμ} T^μ` (`= -n dt` when `h` is invertible and `n > 0`). -/
def admObserverCovec4 (g4 : Sym2Field4) (p : SpacetimePt4) : Fin 4 → ℝ :=
  (g4 p).mulVec (admObserverVec4 g4 p)

/-- Riemannian observer metric `G_{αβ} = g_{αβ} + 2 T^♭_α T^♭_β`. -/
def observerRiemannianMetric4 (g4 : Sym2Field4) (p : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => g4 p α β + 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β

/-- Contravariant observer metric `G^{αβ} = (g⁻¹)^{αβ} + 2 T^α T^β`. -/
def observerRiemannianInv4 (g4 : Sym2Field4) (p : SpacetimePt4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun α β => (g4 p)⁻¹ α β + 2 * admObserverVec4 g4 p α * admObserverVec4 g4 p β

/-- Spacetime covariant derivative `(∇_α V)^μ = ∂_α V^μ + Γ^μ_{αν} V^ν` of a vector field `V`. -/
def covDerivVec4 (g4 : Sym2Field4) (V : SpacetimePt4 → Fin 4 → ℝ)
    (p : SpacetimePt4) (α μ : Fin 4) : ℝ :=
  pderivE4 α (fun q => V q μ) p + ∑ ν : Fin 4, christoffel4 g4 p μ α ν * V p ν

/-- Squared observer-Riemannian norm `|∇T|_G²(p) = G^{αβ} G_{μν} (∇_α T)^μ (∇_β T)^ν` of the
observer deformation tensor `∇T` (measuring both the slice second fundamental form, including its
trace, and the spatial gradient of `log n`). -/
def observerDeformationNormSq4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    observerRiemannianInv4 g4 p α β *
      observerRiemannianMetric4 g4 p μ ν *
      covDerivVec4 g4 (admObserverVec4 g4) p α μ *
      covDerivVec4 g4 (admObserverVec4 g4) p β ν

/-- Pointwise observer-Riemannian norm `|∇T|_G(p) = √(|∇T|_G²(p))`. -/
def observerDeformationNorm4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  Real.sqrt (observerDeformationNormSq4 g4 p)

/-- Exact ADM reconstruction of `g4 p` from `(admLapse4 g4 p, admSpatialBlock4 g4 p, admShiftVec4 g4 p)`:
`g = -n² dt² + h_{ij} (dx^i + β^i dt)(dx^j + β^j dt)`. -/
lemma adm_metric_reconstruction4 (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn : 0 ≤ admLapseSq4 g4 p) :
    g4 p 0 0 = -(admLapse4 g4 p) ^ 2 +
        dotProduct (fun i => admShiftVec4 g4 p i)
          ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i)) ∧
    (∀ i : Fin 3,
      g4 p 0 (spatialIdx4 i) =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i ∧
      g4 p (spatialIdx4 i) 0 =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i) ∧
    (∀ i j : Fin 3, g4 p (spatialIdx4 i) (spatialIdx4 j) = admSpatialBlock4 g4 p i j) := by
  refine ⟨?_, ?_, fun _ _ => rfl⟩
  · rw [admLapse4, Real.sq_sqrt hn, admLapseSq4]
    ring
  · intro i
    have hmul :
        (admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j) = admTimeSpaceVec4 g4 p := by
      have hdet : IsUnit (admSpatialBlock4 g4 p).det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
      change (admSpatialBlock4 g4 p).mulVec
        ((admSpatialBlock4 g4 p)⁻¹.mulVec (admTimeSpaceVec4 g4 p)) = admTimeSpaceVec4 g4 p
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have h0i : g4 p 0 (spatialIdx4 i) =
        ((admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j)) i := by
      rw [hmul]; rfl
    refine ⟨h0i, ?_⟩
    have hsym_entry : g4 p (spatialIdx4 i) 0 = g4 p 0 (spatialIdx4 i) := by
      have := congrFun (congrFun hsym.eq 0) (spatialIdx4 i)
      simpa [Matrix.transpose_apply] using this
    rw [hsym_entry, h0i]

/-- Lowered observer covector identity `T^♭ = (-n, 0, 0, 0) = -n dt` and unit normalization
`g(T, T) = -1` whenever `g` is symmetric, `h` is positive definite, and `n > 0`. -/
lemma admObserverCovec4_eq_and_unit (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hh : (admSpatialBlock4 g4 p).PosDef)
    (hn : 0 < admLapse4 g4 p) :
    (∀ μ : Fin 4, admObserverCovec4 g4 p μ = if μ = 0 then -admLapse4 g4 p else 0) ∧
    dotProduct (admObserverVec4 g4 p) ((g4 p).mulVec (admObserverVec4 g4 p)) = -1 := by
  have hn_ne : admLapse4 g4 p ≠ 0 := hn.ne'
  have hsq_nonneg : 0 ≤ admLapseSq4 g4 p := by
    by_contra hlt
    have hlt' : admLapseSq4 g4 p ≤ 0 := le_of_not_ge hlt
    exact hn_ne (Real.sqrt_eq_zero_of_nonpos hlt')
  obtain ⟨hg00, hg0i, hgab⟩ := adm_metric_reconstruction4 g4 p hsym hh hsq_nonneg
  have hT0 : admObserverVec4 g4 p 0 = (admLapse4 g4 p)⁻¹ := rfl
  have hT1 : admObserverVec4 g4 p 1 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 0 := rfl
  have hT2 : admObserverVec4 g4 p 2 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 1 := rfl
  have hT3 : admObserverVec4 g4 p 3 = -(admLapse4 g4 p)⁻¹ * admShiftVec4 g4 p 2 := rfl
  have hs0 : (1 : Fin 4) = spatialIdx4 0 := rfl
  have hs1 : (2 : Fin 4) = spatialIdx4 1 := rfl
  have hs2 : (3 : Fin 4) = spatialIdx4 2 := rfl
  have hcov0 : admObserverCovec4 g4 p 0 = -admLapse4 g4 p := by
    have hmul0 : admObserverCovec4 g4 p 0 =
        g4 p 0 0 * admObserverVec4 g4 p 0 +
        g4 p 0 (spatialIdx4 0) * admObserverVec4 g4 p 1 +
        g4 p 0 (spatialIdx4 1) * admObserverVec4 g4 p 2 +
        g4 p 0 (spatialIdx4 2) * admObserverVec4 g4 p 3 := by
      unfold admObserverCovec4 Matrix.mulVec dotProduct
      rw [Fin.sum_univ_four, hs0, hs1, hs2]
    have hdot_expand :
        dotProduct (fun i => admShiftVec4 g4 p i)
          ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i)) =
        admShiftVec4 g4 p 0 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 0) +
        admShiftVec4 g4 p 1 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 1) +
        admShiftVec4 g4 p 2 * ((admSpatialBlock4 g4 p).mulVec (fun i => admShiftVec4 g4 p i) 2) := by
      unfold dotProduct
      rw [Fin.sum_univ_three]
    rw [hmul0, hT0, hT1, hT2, hT3, hg00, hdot_expand, (hg0i 0).1, (hg0i 1).1, (hg0i 2).1]
    field_simp [hn_ne]
    ring
  have hcovi : ∀ i : Fin 3, admObserverCovec4 g4 p (spatialIdx4 i) = 0 := by
    intro i
    have hmuli : admObserverCovec4 g4 p (spatialIdx4 i) =
        g4 p (spatialIdx4 i) 0 * admObserverVec4 g4 p 0 +
        g4 p (spatialIdx4 i) (spatialIdx4 0) * admObserverVec4 g4 p 1 +
        g4 p (spatialIdx4 i) (spatialIdx4 1) * admObserverVec4 g4 p 2 +
        g4 p (spatialIdx4 i) (spatialIdx4 2) * admObserverVec4 g4 p 3 := by
      unfold admObserverCovec4 Matrix.mulVec dotProduct
      rw [Fin.sum_univ_four, hs0, hs1, hs2]
    have hmv :
        (admSpatialBlock4 g4 p).mulVec (fun j => admShiftVec4 g4 p j) i =
        admSpatialBlock4 g4 p i 0 * admShiftVec4 g4 p 0 +
        admSpatialBlock4 g4 p i 1 * admShiftVec4 g4 p 1 +
        admSpatialBlock4 g4 p i 2 * admShiftVec4 g4 p 2 := by
      unfold Matrix.mulVec dotProduct
      rw [Fin.sum_univ_three]
    rw [hmuli, hT0, hT1, hT2, hT3, (hg0i i).2, hmv, hgab i 0, hgab i 1, hgab i 2]
    field_simp [hn_ne]
    ring
  have hcov : ∀ μ : Fin 4, admObserverCovec4 g4 p μ = if μ = 0 then -admLapse4 g4 p else 0 := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; simp [hcov0]
    · have hpos : 0 < μ.val := Nat.pos_of_ne_zero fun h => hμ (Fin.ext h)
      let i : Fin 3 := ⟨μ.val - 1, by omega⟩
      have hμi : μ = spatialIdx4 i := by ext; dsimp [i, spatialIdx4]; omega
      rw [ite_eq_right_iff.mpr fun h => (hμ h).elim, hμi, hcovi i]
  refine ⟨hcov, ?_⟩
  change dotProduct (admObserverVec4 g4 p) (admObserverCovec4 g4 p) = -1
  unfold dotProduct
  rw [Fin.sum_univ_four, hcov 0, hcov 1, hcov 2, hcov 3, hT0]
  have h1 : (1 : Fin 4) ≠ 0 := by decide
  have h2 : (2 : Fin 4) ≠ 0 := by decide
  have h3 : (3 : Fin 4) ≠ 0 := by decide
  simp only [↓reduceIte, h1, h2, h3, mul_zero, add_zero]
  field_simp [hn_ne]

/-- Definition-fidelity check (not required by downstream proofs): verifies that
`observerRiemannianInv4 = g⁻¹ + 2 T ⊗ T` is the exact matrix inverse of
`observerRiemannianMetric4 = g + 2 T^♭ ⊗ T^♭` whenever `g` is symmetric nonsingular and
`g(T, T) = -1`. -/
lemma observerRiemannianMetric4_mul_inv (g4 : Sym2Field4) (p : SpacetimePt4)
    (hsym : (g4 p).IsSymm) (hdet : IsUnit (g4 p).det)
    (hunit : dotProduct (admObserverVec4 g4 p) (admObserverCovec4 g4 p) = -1) :
    observerRiemannianMetric4 g4 p * observerRiemannianInv4 g4 p = 1 := by
  have hginv : g4 p * (g4 p)⁻¹ = 1 := Matrix.mul_nonsing_inv (g4 p) hdet
  have hginv' : (g4 p)⁻¹ * g4 p = 1 := Matrix.nonsing_inv_mul (g4 p) hdet
  have hinv_sym : (g4 p)⁻¹.IsSymm := hsym.inv
  ext α γ
  rw [Matrix.mul_apply]
  have h_lhs :
      (∑ x : Fin 4, observerRiemannianMetric4 g4 p α x * observerRiemannianInv4 g4 p x γ) =
      (∑ x : Fin 4, g4 p α x * (g4 p)⁻¹ x γ) +
      (∑ x : Fin 4, g4 p α x * (2 * admObserverVec4 g4 p x * admObserverVec4 g4 p γ)) +
      (∑ x : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p x * (g4 p)⁻¹ x γ) +
      (∑ x : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p x *
        (2 * admObserverVec4 g4 p x * admObserverVec4 g4 p γ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [observerRiemannianMetric4, observerRiemannianInv4, Matrix.of_apply, Matrix.of_apply]
    ring
  have h1 : ∑ β : Fin 4, g4 p α β * (g4 p)⁻¹ β γ = (1 : Matrix (Fin 4) (Fin 4) ℝ) α γ := by
    rw [← Matrix.mul_apply, hginv]
  have h2 : ∑ β : Fin 4, g4 p α β * (2 * admObserverVec4 g4 p β * admObserverVec4 g4 p γ) =
      2 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by
    calc ∑ β : Fin 4, g4 p α β * (2 * admObserverVec4 g4 p β * admObserverVec4 g4 p γ)
        = (∑ β : Fin 4, g4 p α β * admObserverVec4 g4 p β) * (2 * admObserverVec4 g4 p γ) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
      _ = 2 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by
            change admObserverCovec4 g4 p α * (2 * admObserverVec4 g4 p γ) = _; ring
  have h3 : ∑ β : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β * (g4 p)⁻¹ β γ =
      2 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by
    have h3a : ∑ β : Fin 4, admObserverCovec4 g4 p β * (g4 p)⁻¹ β γ = admObserverVec4 g4 p γ := by
      calc ∑ β : Fin 4, admObserverCovec4 g4 p β * (g4 p)⁻¹ β γ
          = ∑ β : Fin 4, (∑ μ : Fin 4, g4 p β μ * admObserverVec4 g4 p μ) * (g4 p)⁻¹ γ β := by
              refine Finset.sum_congr rfl fun β _ => ?_
              have hentry : (g4 p)⁻¹ β γ = (g4 p)⁻¹ γ β := by
                have := congrFun (congrFun hinv_sym.eq γ) β
                simpa [Matrix.transpose_apply] using this
              have hcov_def : admObserverCovec4 g4 p β =
                  ∑ μ : Fin 4, g4 p β μ * admObserverVec4 g4 p μ := by
                unfold admObserverCovec4 Matrix.mulVec dotProduct
                rfl
              rw [hentry, hcov_def]
        _ = ∑ β : Fin 4, ∑ μ : Fin 4, (g4 p β μ * admObserverVec4 g4 p μ) * (g4 p)⁻¹ γ β :=
              Finset.sum_congr rfl fun β _ => Finset.sum_mul _ _ _
        _ = ∑ μ : Fin 4, ∑ β : Fin 4, ((g4 p)⁻¹ γ β * g4 p β μ) * admObserverVec4 g4 p μ := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ μ : Fin 4, (∑ β : Fin 4, (g4 p)⁻¹ γ β * g4 p β μ) * admObserverVec4 g4 p μ :=
              Finset.sum_congr rfl fun μ _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ μ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) γ μ * admObserverVec4 g4 p μ := by
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [← Matrix.mul_apply, hginv']
        _ = admObserverVec4 g4 p γ := congrFun (Matrix.one_mulVec (admObserverVec4 g4 p)) γ
    calc ∑ β : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β * (g4 p)⁻¹ β γ
        = 2 * admObserverCovec4 g4 p α * ∑ β : Fin 4, admObserverCovec4 g4 p β * (g4 p)⁻¹ β γ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      _ = 2 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by rw [h3a]
  have h4 : ∑ β : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β *
      (2 * admObserverVec4 g4 p β * admObserverVec4 g4 p γ) =
      -4 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by
    have hdot : ∑ β : Fin 4, admObserverVec4 g4 p β * admObserverCovec4 g4 p β = -1 := hunit
    calc ∑ β : Fin 4, 2 * admObserverCovec4 g4 p α * admObserverCovec4 g4 p β *
          (2 * admObserverVec4 g4 p β * admObserverVec4 g4 p γ)
        = (4 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ) *
            ∑ β : Fin 4, admObserverVec4 g4 p β * admObserverCovec4 g4 p β := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => by ring
      _ = -4 * admObserverCovec4 g4 p α * admObserverVec4 g4 p γ := by rw [hdot]; ring
  rw [h_lhs, h1, h2, h3, h4]
  ring

/-! ### 3. Smooth oriented time-oriented 4D vacuum developments and geometric maximality -/

/-- Smooth (`C^∞`) oriented 4-dimensional manifold atlas on a topological space `M`, modeled on
`SpacetimePt4` (`ℝ^{1+3}`) via `OpenPartialHomeomorph M SpacetimePt4` charts with `C^∞`
orientation-preserving (`det > 0`) transition maps. -/
structure SmoothOrientedAtlas4 (M : Type*) [TopologicalSpace M] where
  charts : Set (OpenPartialHomeomorph M SpacetimePt4)
  covers : ∀ p : M, ∃ e ∈ charts, p ∈ e.source
  contDiff_transition :
    ∀ e₁ ∈ charts, ∀ e₂ ∈ charts,
      ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ e₁.symm) (e₁.symm ⁻¹' e₂.source ∩ e₁.target)
  orient_transition :
    ∀ e₁ ∈ charts, ∀ e₂ ∈ charts,
      ∀ x ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target,
        0 < LinearMap.det (fderiv ℝ (e₂ ∘ e₁.symm) x).toLinearMap

/-- A chart `e : OpenPartialHomeomorph M SpacetimePt4` is smoothly and orientation-preservingly
compatible with `atlas : SmoothOrientedAtlas4 M` when all transition maps between `e` and
`atlas.charts` in both directions are `C^∞` with positive Jacobian determinant. -/
structure IsCompatibleOrientedChart4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M) (e : OpenPartialHomeomorph M SpacetimePt4) : Prop where
  contDiff_to_atlas :
    ∀ e₀ ∈ atlas.charts,
      ContDiffOn ℝ (⊤ : ℕ∞) (e₀ ∘ e.symm) (e.symm ⁻¹' e₀.source ∩ e.target)
  orient_to_atlas :
    ∀ e₀ ∈ atlas.charts,
      ∀ x ∈ e.symm ⁻¹' e₀.source ∩ e.target,
        0 < LinearMap.det (fderiv ℝ (e₀ ∘ e.symm) x).toLinearMap
  contDiff_from_atlas :
    ∀ e₀ ∈ atlas.charts,
      ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ e₀.symm) (e₀.symm ⁻¹' e.source ∩ e₀.target)
  orient_from_atlas :
    ∀ e₀ ∈ atlas.charts,
      ∀ x ∈ e₀.symm ⁻¹' e.source ∩ e₀.target,
        0 < LinearMap.det (fderiv ℝ (e ∘ e₀.symm) x).toLinearMap

/-- Pullback of a chart-indexed covariant `2`-tensor `gChart` on `(M, atlas)` along any map
`Φ : SpacetimePt4 → M`, evaluated at `q` using a covering chart around `Φ(q)`. When `gChart`
obeys the covariant `(0, 2)` tensor transformation law across `atlas.charts` and `Φ` is smooth,
the result is independent of the covering chart choice. -/
def pullbackMetricAtlas4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M)
    (gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4)
    (Φ : SpacetimePt4 → M) : Sym2Field4 :=
  fun q =>
    let e₀ := Classical.choose (atlas.covers (Φ q))
    Matrix.of fun α β =>
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        gChart e₀ (e₀ (Φ q)) μ ν *
          pderivE4 α (fun y => e₀ (Φ y) μ) q *
          pderivE4 β (fun y => e₀ (Φ y) ν) q

/-- Pullback pairing `g(dΦ_q(V), T_orient(Φ(q)))` testing future-directedness (`< 0` in signature
`(-, +, +, +)`) of a coordinate tangent vector `V : Fin 4 → ℝ` at `q`. -/
def pullbackTimePairingAtlas4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M)
    (gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4)
    (timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ)
    (Φ : SpacetimePt4 → M) (q : SpacetimePt4) (V : Fin 4 → ℝ) : ℝ :=
  let e₀ := Classical.choose (atlas.covers (Φ q))
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    gChart e₀ (e₀ (Φ q)) μ ν *
      (∑ α : Fin 4, pderivE4 α (fun y => e₀ (Φ y) μ) q * V α) *
      timeVec e₀ (e₀ (Φ q)) ν

/-- Compact locally Lipschitz future-directed causal curve segment `γ : [a, b] → M` (`a ≤ b`):
continuous on `[a, b]`, locally Lipschitz in every covering chart `e ∈ atlas.charts`, and with
almost-everywhere nonzero future-directed causal velocity (`g(γ', γ') ≤ 0` and
`g(γ', T_orient) < 0`). -/
structure IsFutureCausalSegmentAtlas4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M)
    (gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4)
    (timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ)
    (a b : ℝ) (γ : ℝ → M) : Prop where
  le_ab : a ≤ b
  continuousOn : ContinuousOn γ (Icc a b)
  locally_lipschitz :
    ∀ e ∈ atlas.charts, ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      MapsTo γ (Icc s₁ s₂) e.source →
      ∃ K : ℝ≥0, LipschitzOnWith K (e ∘ γ) (Icc s₁ s₂)
  ae_future_causal :
    ∀ e ∈ atlas.charts,
      ∀ᵐ s : ℝ ∂volume, s ∈ Ioo a b → γ s ∈ e.source →
        let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ r) μ) s
        dotProduct v ((gChart e (e (γ s))).mulVec v) ≤ 0 ∧
        dotProduct v ((gChart e (e (γ s))).mulVec (timeVec e (e (γ s)))) < 0

/-- Future- and past-inextendible locally Lipschitz future-directed causal curve `γ : ℝ → M`. -/
structure IsInextendibleCausalCurveAtlas4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M)
    (gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4)
    (timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ)
    (γ : ℝ → M) : Prop where
  continuous_γ : Continuous γ
  locally_lipschitz :
    ∀ e ∈ atlas.charts, ∀ s₁ s₂ : ℝ, s₁ ≤ s₂ →
      MapsTo γ (Icc s₁ s₂) e.source →
      ∃ K : ℝ≥0, LipschitzOnWith K (e ∘ γ) (Icc s₁ s₂)
  ae_future_causal :
    ∀ e ∈ atlas.charts,
      ∀ᵐ s : ℝ ∂volume, γ s ∈ e.source →
        let v : Fin 4 → ℝ := fun μ => deriv (fun r => e (γ r) μ) s
        dotProduct v ((gChart e (e (γ s))).mulVec v) ≤ 0 ∧
        dotProduct v ((gChart e (e (γ s))).mulVec (timeVec e (e (γ s)))) < 0
  future_inextendible : ¬ ∃ q : M, Tendsto γ atTop (nhds q)
  past_inextendible : ¬ ∃ q : M, Tendsto γ atBot (nhds q)

/-- Smooth embedded spacelike hypersurface `Σ ⊆ M`: around every `p ∈ Σ` there is a compatible
smooth oriented slice chart `e` (`e(e.source ∩ Σ) = {x ∈ e.target | x⁰ = 0}`) on whose slice
`{x⁰ = 0}` the induced `3 × 3` spatial metric is strictly positive definite. -/
def IsSmoothEmbeddedSpacelikeHypersurfaceAtlas4 {M : Type*} [TopologicalSpace M]
    (atlas : SmoothOrientedAtlas4 M)
    (gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4)
    (SigmaSlice : Set M) : Prop :=
  ∀ p ∈ SigmaSlice,
    ∃ e : OpenPartialHomeomorph M SpacetimePt4,
      IsCompatibleOrientedChart4 atlas e ∧
      p ∈ e.source ∧
      e '' (e.source ∩ SigmaSlice) = {x ∈ e.target | x 0 = 0} ∧
      ∀ x ∈ e.target, x 0 = 0 →
        (admSpatialBlock4 (pullbackMetricAtlas4 atlas gChart e.symm) x).PosDef

/-- Smooth time-oriented globally hyperbolic 4-dimensional Einstein vacuum development
`(M, g, Σ)` in signature `(-, +, +, +)`:
* smooth (`C^∞`) oriented 4-manifold structure `atlas`,
* smooth (`C^∞`) Lorentzian metric `gChart` solving `Ric^{(4)}(g) = 0` in every chart and obeying
  the exact `(0, 2)` tensor transformation law on overlaps,
* smooth (`C^∞`) global future-directed timelike vector field `timeVec` defining the time
  orientation and obeying the contravariant vector transformation law on overlaps, and
* smooth embedded spacelike Cauchy hypersurface `cauchySlice` (`Σ ⊆ M`) met at a unique parameter
  by every future- and past-inextendible locally Lipschitz causal curve in `M`. -/
structure VacuumDevelopment4 (M : Type*) [TopologicalSpace M] where
  atlas : SmoothOrientedAtlas4 M
  gChart : OpenPartialHomeomorph M SpacetimePt4 → Sym2Field4
  timeVec : OpenPartialHomeomorph M SpacetimePt4 → SpacetimePt4 → Fin 4 → ℝ
  cauchySlice : Set M
  smooth_g :
    ∀ e ∈ atlas.charts, ∀ α β : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => gChart e x α β) e.target
  vacuum_g :
    ∀ e ∈ atlas.charts, SatisfiesEinsteinVacuum4 (gChart e) e.target
  transform_g :
    ∀ e₁ ∈ atlas.charts, ∀ e₂ ∈ atlas.charts,
      ∀ x ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target, ∀ α β : Fin 4,
        gChart e₁ x α β =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            gChart e₂ (e₂ (e₁.symm x)) μ ν *
              pderivE4 α (fun y => e₂ (e₁.symm y) μ) x *
              pderivE4 β (fun y => e₂ (e₁.symm y) ν) x
  smooth_timeVec :
    ∀ e ∈ atlas.charts, ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => timeVec e x μ) e.target
  timelike_timeVec :
    ∀ e ∈ atlas.charts, ∀ x ∈ e.target,
      dotProduct (timeVec e x) ((gChart e x).mulVec (timeVec e x)) < 0
  transform_timeVec :
    ∀ e₁ ∈ atlas.charts, ∀ e₂ ∈ atlas.charts,
      ∀ x ∈ e₁.symm ⁻¹' e₂.source ∩ e₁.target, ∀ μ : Fin 4,
        timeVec e₂ (e₂ (e₁.symm x)) μ =
          ∑ α : Fin 4, pderivE4 α (fun y => e₂ (e₁.symm y) μ) x * timeVec e₁ x α
  spacelike_cauchySlice :
    IsSmoothEmbeddedSpacelikeHypersurfaceAtlas4 atlas gChart cauchySlice
  cauchy_property :
    ∀ γ : ℝ → M, IsInextendibleCausalCurveAtlas4 atlas gChart timeVec γ →
      ∃! s : ℝ, γ s ∈ cauchySlice

/-- Pullback metric `Φ^* g` of `dev : VacuumDevelopment4 M` along `Φ : SpacetimePt4 → M`. -/
def VacuumDevelopment4.pullbackMetric {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (Φ : SpacetimePt4 → M) : Sym2Field4 :=
  pullbackMetricAtlas4 dev.atlas dev.gChart Φ

/-- Pullback time-orientation pairing `g(dΦ_q(V), T_orient(Φ(q)))` for `dev`. -/
def VacuumDevelopment4.pullbackTimePairing {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (Φ : SpacetimePt4 → M)
    (q : SpacetimePt4) (V : Fin 4 → ℝ) : ℝ :=
  pullbackTimePairingAtlas4 dev.atlas dev.gChart dev.timeVec Φ q V

/-- Non-trivial (`a < b`) locally Lipschitz future-directed causal curve from `p` to `q` in `M`. -/
def HasFutureCausalCurve4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (p q : M) : Prop :=
  ∃ (a b : ℝ) (γ : ℝ → M),
    a < b ∧
    IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ ∧
    γ a = p ∧ γ b = q

/-- Causal future `J⁺(S)` of a subset `S ⊆ M`: `q ∈ S` or some `p ∈ S` reaches `q` via a
non-trivial locally Lipschitz future-directed causal curve. -/
def inCausalFutureOfSet4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (S : Set M) (q : M) : Prop :=
  q ∈ S ∨ ∃ p ∈ S, HasFutureCausalCurve4 dev p q

/-- A subset `B ⊆ M` is acausal in `(M, dev)` if no non-trivial future-directed causal curve
connects any point of `B` to any point of `B`. -/
def IsAcausalSet4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (B : Set M) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ¬ HasFutureCausalCurve4 dev p q

/-- Smooth (`C^∞`) orientation-preserving and time-orientation-preserving isometric open embedding
`ι : (M, dev) → (M', dev')` between 4-dimensional vacuum developments. -/
structure IsTimeOrientedIsometricEmbedding4 {M : Type*} {M' : Type*}
    [TopologicalSpace M] [TopologicalSpace M']
    (dev : VacuumDevelopment4 M) (dev' : VacuumDevelopment4 M') (ι : M → M') : Prop where
  openEmbedding : Topology.IsOpenEmbedding ι
  contDiff_charts :
    ∀ e ∈ dev.atlas.charts, ∀ e' ∈ dev'.atlas.charts,
      ContDiffOn ℝ (⊤ : ℕ∞) (e' ∘ ι ∘ e.symm)
        (e.symm ⁻¹' (ι ⁻¹' e'.source) ∩ e.target)
  orient_charts :
    ∀ e ∈ dev.atlas.charts, ∀ e' ∈ dev'.atlas.charts,
      ∀ x ∈ e.symm ⁻¹' (ι ⁻¹' e'.source) ∩ e.target,
        0 < LinearMap.det (fderiv ℝ (e' ∘ ι ∘ e.symm) x).toLinearMap
  isometric_charts :
    ∀ e ∈ dev.atlas.charts, ∀ e' ∈ dev'.atlas.charts,
      ∀ x ∈ e.symm ⁻¹' (ι ⁻¹' e'.source) ∩ e.target, ∀ α β : Fin 4,
        dev.gChart e x α β =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            dev'.gChart e' (e' (ι (e.symm x))) μ ν *
              pderivE4 α (fun y => e' (ι (e.symm y)) μ) x *
              pderivE4 β (fun y => e' (ι (e.symm y)) ν) x
  time_oriented_charts :
    ∀ e ∈ dev.atlas.charts, ∀ e' ∈ dev'.atlas.charts,
      ∀ x ∈ e.symm ⁻¹' (ι ⁻¹' e'.source) ∩ e.target,
        dotProduct
          (fun μ => ∑ α : Fin 4, pderivE4 α (fun y => e' (ι (e.symm y)) μ) x * dev.timeVec e x α)
          ((dev'.gChart e' (e' (ι (e.symm x)))).mulVec
            (dev'.timeVec e' (e' (ι (e.symm x))))) < 0

/-- Geometric maximality of a connected Hausdorff second-countable smooth 4D globally hyperbolic
Einstein vacuum development `(M, g, Σ)`: there is no proper (`¬ Surjective ι`) smooth
time-oriented isometric embedding `ι : M → M'` into a connected Hausdorff second-countable smooth
4D vacuum development `(M', g', Σ')` keeping `Σ` Cauchy (`ι(Σ) = Σ'`). -/
def IsMaximalVacuumDevelopment4.{u} {M : Type u}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (dev : VacuumDevelopment4 M) : Prop :=
  ∀ (M' : Type u) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
    [ConnectedSpace M'] (dev' : VacuumDevelopment4 M') (ι : M → M'),
    IsTimeOrientedIsometricEmbedding4 dev dev' ι →
    ι '' dev.cauchySlice = dev'.cauchySlice →
    Function.Surjective ι

/-! ### 4. Punctured shrinking-cone windows and scale-invariant logarithmic deformation average -/

/-- Punctured closed shrinking spacetime cone
`D(R) = {(t, x) ∈ ℝ × ℝ³ | -R ≤ t < 0, ‖x‖ ≤ -t}` (`R > 0`). -/
def shrinkingCone4 (R : ℝ) : Set SpacetimePt4 :=
  {p : SpacetimePt4 | -R ≤ p 0 ∧ p 0 < 0 ∧ ‖spatialPart4 p‖ ≤ -p 0}

/-- Base slice at `t = -R` enlarged by spatial margin `δ_base > 0`:
`{(t, x) ∈ ℝ × ℝ³ | t = -R, ‖x‖ ≤ R + δ_base}`. -/
def coneBaseMargin4 (R δ_base : ℝ) : Set SpacetimePt4 :=
  {p : SpacetimePt4 | p 0 = -R ∧ ‖spatialPart4 p‖ ≤ R + δ_base}

/-- Admissible shrinking-cone window `(D(R), Φ)` at uniform geometric control scale `Λ` inside a
4D vacuum development `(M, dev)`:
* `Φ : SpacetimePt4 → M` restricts on an open neighborhood `U_chart ⊇ D(R)` (with **no** extension,
  metric value, or regularity assumed at `(0, 0)`) to the inverse of a compatible smooth oriented
  chart `chart : OpenPartialHomeomorph M SpacetimePt4`;
* the base `{t = -R, ‖x‖ ≤ R + δ_base}` (`δ_base > 0`) lies in `U_chart`, is acausal in `M`, and
  lies in `J⁺(Σ)`;
* writing `g = Φ^* g_M = -n² dt² + h_{ij} (dx^i + β^i dt)(dx^j + β^j dt)` with `t` increasing to
  the future (`g(T, T_orient) < 0`), on `D(R)` one has `Λ⁻¹ ≤ n ≤ Λ`, `Λ⁻¹ I ≤ h ≤ Λ I`, and
  Euclidean shift bound `‖β‖ ≤ Λ`;
* at the lateral boundary `‖x‖ = -t` of `D(R)`, `d(t + ‖x‖)(V) ≥ 0` for every future-directed
  causal tangent vector `V` (permitting a null side and forbidding incoming side information). -/
structure ShrinkingVacuumEndWindow4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M) where
  chart : OpenPartialHomeomorph M SpacetimePt4
  compatible_chart : IsCompatibleOrientedChart4 dev.atlas chart
  cone_subset_target : shrinkingCone4 R ⊆ chart.target
  eq_symm_on_target : ∀ q ∈ chart.target, Φ q = chart.symm q
  δ_base : ℝ
  δ_base_pos : 0 < δ_base
  base_subset_target : coneBaseMargin4 R δ_base ⊆ chart.target
  base_acausal : IsAcausalSet4 dev (Φ '' coneBaseMargin4 R δ_base)
  base_in_causal_future :
    ∀ q ∈ coneBaseMargin4 R δ_base, inCausalFutureOfSet4 dev dev.cauchySlice (Φ q)
  t_future_increasing :
    ∀ q ∈ shrinkingCone4 R,
      dev.pullbackTimePairing Φ q (admObserverVec4 (dev.pullbackMetric Φ) q) < 0
  spatial_posDef :
    ∀ q ∈ shrinkingCone4 R, (admSpatialBlock4 (dev.pullbackMetric Φ) q).PosDef
  lapse_bounds :
    ∀ q ∈ shrinkingCone4 R,
      0 ≤ admLapseSq4 (dev.pullbackMetric Φ) q ∧
      Λ⁻¹ ≤ admLapse4 (dev.pullbackMetric Φ) q ∧
      admLapse4 (dev.pullbackMetric Φ) q ≤ Λ
  spatial_metric_bounds :
    ∀ q ∈ shrinkingCone4 R, ∀ v : Vec3,
      Λ⁻¹ * ‖v‖ ^ 2 ≤
        dotProduct (fun i => v i)
          ((admSpatialBlock4 (dev.pullbackMetric Φ) q).mulVec (fun i => v i)) ∧
      dotProduct (fun i => v i)
          ((admSpatialBlock4 (dev.pullbackMetric Φ) q).mulVec (fun i => v i)) ≤
        Λ * ‖v‖ ^ 2
  shift_norm_le :
    ∀ q ∈ shrinkingCone4 R, ‖admShiftVec4 (dev.pullbackMetric Φ) q‖ ≤ Λ
  lateral_outflow :
    ∀ q ∈ shrinkingCone4 R, ‖spatialPart4 q‖ = -q 0 →
      ∀ V : Fin 4 → ℝ,
        dotProduct V (((dev.pullbackMetric Φ) q).mulVec V) ≤ 0 →
        dev.pullbackTimePairing Φ q V < 0 →
        0 ≤ V 0 + ∑ i : Fin 3, ((spatialPart4 q i) / ‖spatialPart4 q‖) * V (spatialIdx4 i)

/-- Slice maximum `H(t) = sup_{‖x‖ ≤ -t} |∇T(t, x)|_G` of the observer deformation norm on the
closed spatial ball `{‖x‖ ≤ -t}` at time `t`. -/
def windowDeformationMax4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (Φ : SpacetimePt4 → M) (t : ℝ) : ℝ :=
  sSup ((fun x : Vec3 =>
    observerDeformationNorm4 (dev.pullbackMetric Φ) (mkSpacetimePt4 t x)) ''
      Metric.closedBall (0 : Vec3) (-t))

/-- Eventual upper-bound formulation of the scale-invariant logarithmic deformation condition
`𝒜 = limsup_{r ↓ 0} (∫_r^R τ H(-τ)² dτ / log(R / r)) < ε²`: there exist `θ < ε²` and
`r₀ ∈ (0, R]` such that `∫_r^R τ H(-τ)² dτ ≤ θ log(R / r)` for all `r ∈ (0, r₀)`. -/
def HasSmallLogDeformationAvg4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R : ℝ) (Φ : SpacetimePt4 → M) (ε : ℝ) : Prop :=
  ∃ θ : ℝ, θ < ε ^ 2 ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ R ∧
    ∀ r : ℝ, 0 < r → r < r₀ →
      (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) ≤ θ * Real.log (R / r)

/-- Scale-invariant logarithmic deformation ratio
`𝒜_R(r) = (∫_r^R τ H(-τ)² dτ) / log(R / r)` for `0 < r < R`. -/
def logDeformationRatio4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R : ℝ) (Φ : SpacetimePt4 → M) (r : ℝ) : ℝ :=
  (∫ τ in r..R, τ * (windowDeformationMax4 dev Φ (-τ)) ^ 2) / Real.log (R / r)

/-- Specification-fidelity check: equivalence between `HasSmallLogDeformationAvg4` and the
extended-real `limsup_{r ↓ 0}` smallness condition
`limsup_{r → 0⁺} ((∫_r^R τ H(-τ)² dτ / log(R / r)) : EReal) < (ε² : EReal)` for any `R > 0`. -/
lemma hasSmallLogDeformationAvg4_iff_limsup_lt {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R : ℝ} (hR : 0 < R) (Φ : SpacetimePt4 → M) (ε : ℝ) :
    HasSmallLogDeformationAvg4 dev R Φ ε ↔
      Filter.limsup (fun r : ℝ => (logDeformationRatio4 dev R Φ r : EReal)) (𝓝[>] (0 : ℝ)) <
        (ε ^ 2 : ℝ) := by
  constructor
  · rintro ⟨θ, hθ, r₀, hr₀_pos, hr₀_le, hbound⟩
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (logDeformationRatio4 dev R Φ r : EReal) ≤ (θ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r hr
      have hr_lt_R : r < R := lt_of_lt_of_le hr.2 hr₀_le
      have hdiv_gt : 1 < R / r := (one_lt_div hr.1).mpr hr_lt_R
      have hlog_pos : 0 < Real.log (R / r) := Real.log_pos hdiv_gt
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hlog_pos).mpr (hbound r hr.1 hr.2))
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault) hev)
      (EReal.coe_lt_coe_iff.mpr hθ)
  · intro hlim
    obtain ⟨y, hy_gt, hy_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlim
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        (logDeformationRatio4 dev R Φ r : EReal) < (y : EReal) :=
      Filter.eventually_lt_of_limsup_lt hy_gt (by isBoundedDefault)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨y, EReal.coe_lt_coe_iff.mp hy_lt, min δ R, lt_min hδ_pos hR, min_le_right δ R, ?_⟩
    intro r hr_pos hr_lt
    have hr_lt_δ : r < δ := lt_of_lt_of_le hr_lt (min_le_left δ R)
    have hr_lt_R : r < R := lt_of_lt_of_le hr_lt (min_le_right δ R)
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr_lt_δ
    have hlt_y : logDeformationRatio4 dev R Φ r < y :=
      EReal.coe_lt_coe_iff.mp (hδ hdist hr_pos)
    have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr_pos).mpr hr_lt_R)
    exact ((div_lt_iff₀ hlog_pos).mp hlt_y).le

end TruthMines.VacuumShrinkingEndContinuation
end
