module

public import TruthMines.VacuumTrappedSurfaces.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Four-dimensional Lorentzian Einstein vacuum spacetimes and `ℐ⁺` completeness

Core 4D Lorentzian coordinate differential geometry on `ℝ^{1+3}` (`SpacetimePt4`), exact nonlinear
4D Einstein vacuum field equations `Ric^{(4)}_{μν}(g^{(4)}) = 0`, 4D Riemann and Kretschmann
curvature invariants, causal/timelike/null geodesic equations, isometric `3 + 1` Cauchy
initial-data induction, Christodoulou–Shlapentokh-Rothman future null infinity (`ℐ⁺`) completeness
(`HasCompleteFutureNullInfinityAlongGenerator4`), and kernel-verified non-vacuity on 4D Minkowski
spacetime.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

open TruthMines.VacuumTrappedSurfaces

/-- Four-dimensional spacetime `ℝ^{1+3}` (`0` = time `t`, `1..3` = spatial `x¹..x³`). -/
abbrev SpacetimePt4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Embed `(t, x) ∈ ℝ × ℝ³` into `SpacetimePt4`. -/
def mkSpacetimePt4 (t : ℝ) (x : Vec3) : SpacetimePt4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
    if _ : μ = 0 then t else x ⟨μ.val - 1, by omega⟩

/-- Extract spatial `Vec3` coordinates `(p 1, p 2, p 3)` from `p : SpacetimePt4`. -/
def spatialPart4 (p : SpacetimePt4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => p ⟨i.val + 1, by omega⟩

@[simp] lemma mkSpacetimePt4_zero (t : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x 0 = t := rfl

@[simp] lemma mkSpacetimePt4_succ (t : ℝ) (x : Vec3) (i : Fin 3) :
    mkSpacetimePt4 t x ⟨i.val + 1, by omega⟩ = x i := by
  simp [mkSpacetimePt4]

@[simp] lemma spatialPart4_apply (p : SpacetimePt4) (i : Fin 3) :
    spatialPart4 p i = p ⟨i.val + 1, by omega⟩ := rfl

@[simp] lemma spatialPart4_mkSpacetimePt4 (t : ℝ) (x : Vec3) :
    spatialPart4 (mkSpacetimePt4 t x) = x := by
  ext i; simp

/-- Standard `μ`-th basis vector `e_μ` in `SpacetimePt4`. -/
def basisE4 (μ : Fin 4) : SpacetimePt4 :=
  EuclideanSpace.single μ (1 : ℝ)

@[simp] lemma basisE4_apply (μ ν : Fin 4) :
    basisE4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  simp [basisE4]

/-- Continuous linear functional `p ↦ p μ` on `SpacetimePt4`. -/
def coordCLM4 (μ : Fin 4) : SpacetimePt4 →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

@[simp] lemma coordCLM4_apply (μ : Fin 4) (p : SpacetimePt4) :
    coordCLM4 μ p = p μ := rfl

/-- `μ`-th spacetime partial derivative `∂_μ f (p)` on `ℝ^{1+3}`. -/
def pderivE4 (μ : Fin 4) (f : SpacetimePt4 → ℝ) (p : SpacetimePt4) : ℝ :=
  fderiv ℝ f p (basisE4 μ)

/-- Covariant `(0, 2)` spacetime tensor field on `ℝ^{1+3}`. -/
abbrev Sym2Field4 : Type := SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Standard 4D Minkowski metric `η = diag(-1, +1, +1, +1)`. -/
def minkowskiMetric4 : Sym2Field4 :=
  fun _ => Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1

/-- Genuine Lorentzian signature `(-, +, +, +)` on `U ⊆ ℝ^{1+3}`: symmetric, negative determinant,
existence of a timelike vector `v` (`g(v, v) < 0`), and positive-definite 3D spatial subspace
witnessed by a `4 × 3` linear embedding on which the pullback quadratic form is `Matrix.PosDef`. -/
structure IsLorentzianMetric4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  symm : ∀ p ∈ U, (g4 p).IsSymm
  det_neg : ∀ p ∈ U, (g4 p).det < 0
  exists_timelike : ∀ p ∈ U, ∃ v : Fin 4 → ℝ, dotProduct v ((g4 p).mulVec v) < 0
  spatial_posDef : ∀ p ∈ U, ∃ E : Matrix (Fin 4) (Fin 3) ℝ,
    (Eᵀ * g4 p * E).PosDef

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

/-- Lowered `(0, 4)` Riemann curvature tensor `R_{τσαβ}(p) = g_{τρ}(p) R^ρ_{σαβ}(p)`. -/
def riemannLower4 (g4 : Sym2Field4) (p : SpacetimePt4) (τ σ α β : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, g4 p τ ρ * riemann4 g4 p ρ σ α β

/-- 4D Ricci curvature tensor `Ric^{(4)}_{αβ}(p) = R^μ_{αμβ}(p)`. -/
def ricci4 (g4 : Sym2Field4) (p : SpacetimePt4) (α β : Fin 4) : ℝ :=
  ∑ μ : Fin 4, riemann4 g4 p μ α μ β

/-- Coordinate-invariant 4D Kretschmann scalar `K^{(4)}(p) = R_{τσαβ} R^{τσαβ}`. -/
def kretschmann4 (g4 : Sym2Field4) (p : SpacetimePt4) : ℝ :=
  ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    ∑ τ' : Fin 4, ∑ σ' : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
      (g4 p)⁻¹ τ τ' * (g4 p)⁻¹ σ σ' * (g4 p)⁻¹ α α' * (g4 p)⁻¹ β β' *
        riemannLower4 g4 p τ σ α β * riemannLower4 g4 p τ' σ' α' β'

/-- Exact nonlinear 4D Lorentzian Einstein vacuum field equations `Ric^{(4)}(g^{(4)}) = 0` on `U`. -/
structure SatisfiesEinsteinVacuum4 (g4 : Sym2Field4) (U : Set SpacetimePt4) : Prop where
  lorentzian : IsLorentzianMetric4 g4 U
  ricci_eq_zero : ∀ p ∈ U, ∀ α β : Fin 4, ricci4 g4 p α β = 0

/-- Exact 4D future-directed causal geodesic `γ : ℝ → SpacetimePt4` on parameter set `I ⊆ ℝ`. -/
structure IsFutureCausalGeodesic4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (γ : ℝ → SpacetimePt4) (I : Set ℝ) : Prop where
  mapsTo : MapsTo γ I U
  contDiff : ∀ μ : Fin 4, ContDiffOn ℝ 2 (fun s => γ s μ) I
  future_directed : ∀ s ∈ I, 0 < deriv (fun τ => γ τ 0) s
  causal : ∀ s ∈ I,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (γ s) α β * deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s ≤ 0
  geodesic_eq : ∀ s ∈ I, ∀ ρ : Fin 4,
    deriv (deriv (fun τ => γ τ ρ)) s +
      ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel4 g4 (γ s) ρ α β *
          deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s = 0

/-- Exact 4D future-directed unit-proper-time timelike geodesic `γ : ℝ → SpacetimePt4` on `[0, L)`. -/
structure IsFutureTimelikeUnitGeodesicOn4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (γ : ℝ → SpacetimePt4) (L : ℝ) : Prop where
  L_pos : 0 < L
  causalGeodesic : IsFutureCausalGeodesic4 g4 U γ (Ico 0 L)
  unit_timelike : ∀ s ∈ Ico 0 L,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (γ s) α β * deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s = -1

/-- Exact 4D future-directed null geodesic `γ : ℝ → SpacetimePt4` on affine interval `[0, L)`. -/
structure IsFutureNullGeodesicOn4 (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (γ : ℝ → SpacetimePt4) (L : ℝ) : Prop where
  L_pos : 0 < L
  causalGeodesic : IsFutureCausalGeodesic4 g4 U γ (Ico 0 L)
  null_cond : ∀ s ∈ Ico 0 L,
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (γ s) α β * deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s = 0

/-- Induced `3 + 1` initial data `(g, k)` on `{t = 0} × Ω ⊆ U` in synchronous lapse-shift at `t = 0`
(`g_{00}(0, x) = -c²`, `g_{0i}(0, x) = 0`, `g_{ij}(0, x) = g(x)_{ij}`, and extrinsic curvature
`k(x)_{ij} = (2 c)⁻¹ ∂_0 g_{ij}(0, x)` with respect to the future unit timelike normal
`N = c⁻¹ ∂_0`). -/
structure InducesSynchronousData3 (g4 : Sym2Field4) (c : ℝ)
    (g k : Sym2Field3) (Ω : Set Vec3) : Prop where
  c_pos : 0 < c
  lapse_eq : ∀ x ∈ Ω, g4 (mkSpacetimePt4 0 x) 0 0 = -(c ^ 2)
  shift_eq : ∀ x ∈ Ω, ∀ i : Fin 3,
    g4 (mkSpacetimePt4 0 x) 0 ⟨i.val + 1, by omega⟩ = 0 ∧
    g4 (mkSpacetimePt4 0 x) ⟨i.val + 1, by omega⟩ 0 = 0
  metric_eq : ∀ x ∈ Ω, ∀ i j : Fin 3,
    g4 (mkSpacetimePt4 0 x) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = g x i j
  secondFund_eq : ∀ x ∈ Ω, ∀ i j : Fin 3,
    (1 / (2 * c)) *
      pderivE4 0
        (fun p => g4 p ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
        (mkSpacetimePt4 0 x) = k x i j

/-- **Christodoulou–Shlapentokh-Rothman completeness of future null infinity `ℐ⁺`**
(`Class. Quantum Grav.` **16** (1999), A23–A35; `C. R. Mécanique` **353** (2025), Definition 1.2):
along an outgoing future-complete null generator `p : [0, ∞) → U` with parallel-transported
transversal future-directed ingoing null vector field `Lbar : ℝ → SpacetimePt4` normalized by
`g(p(s))(ṗ(s), Lbar(s)) = -2`, for every target affine threshold `A₀ > 0` there exists `s₀ ≥ 0`
such that for all `s ≥ s₀`, `U` admits an ingoing future null geodesic starting at `p(s)` with
initial tangent `Lbar(s)` on the full affine interval `[0, A₀)`. -/
structure HasCompleteFutureNullInfinityAlongGenerator4
    (g4 : Sym2Field4) (U : Set SpacetimePt4)
    (p Lbar : ℝ → SpacetimePt4) : Prop where
  outgoing_complete : ∀ T : ℝ, 0 < T → IsFutureNullGeodesicOn4 g4 U p T
  transversal_null : ∀ s : ℝ, 0 ≤ s →
    0 < Lbar s 0 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, g4 (p s) α β * Lbar s α * Lbar s β = 0
  cross_norm : ∀ s : ℝ, 0 ≤ s →
    ∑ α : Fin 4, ∑ β : Fin 4,
      g4 (p s) α β * deriv (fun τ => p τ α) s * Lbar s β = -2
  parallel_transport : ∀ s : ℝ, 0 ≤ s → ∀ ρ : Fin 4,
    deriv (fun τ => Lbar τ ρ) s +
      ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel4 g4 (p s) ρ α β * deriv (fun τ => p τ α) s * Lbar s β = 0
  ingoing_arbitrarily_long : ∀ A₀ : ℝ, 0 < A₀ →
    ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s →
      ∃ γ : ℝ → SpacetimePt4,
        γ 0 = p s ∧
        (∀ μ : Fin 4, deriv (fun τ => γ τ μ) 0 = Lbar s μ) ∧
        IsFutureNullGeodesicOn4 g4 U γ A₀

/-! ### Non-vacuity witness: 4D Minkowski spacetime `η = diag(-1, +1, +1, +1)` -/

lemma pderivE4_const (μ : Fin 4) (c : ℝ) (p : SpacetimePt4) :
    pderivE4 μ (fun _ => c) p = 0 := by
  simp [pderivE4]

lemma isLorentzianMetric4_minkowskiMetric4 :
    IsLorentzianMetric4 minkowskiMetric4 Set.univ where
  symm _ _ := by
    unfold minkowskiMetric4
    exact Matrix.isSymm_diagonal _
  det_neg _ _ := by
    unfold minkowskiMetric4
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  exists_timelike _ _ := by
    refine ⟨fun μ => if μ = 0 then 1 else 0, ?_⟩
    unfold minkowskiMetric4
    simp [dotProduct, Matrix.mulVec_diagonal]
  spatial_posDef _ _ := by
    let E : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun μ i => if μ.val = i.val + 1 then 1 else 0
    refine ⟨E, ?_⟩
    have hEq : Eᵀ * minkowskiMetric4 (0 : SpacetimePt4) * E = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, minkowskiMetric4, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_four]
    change (Eᵀ * minkowskiMetric4 (0 : SpacetimePt4) * E).PosDef
    rw [hEq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
    by_contra hle
    push Not at hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    apply hv
    ext i; fin_cases i <;> assumption

lemma christoffel4_minkowskiMetric4 (p : SpacetimePt4) (ρ α β : Fin 4) :
    christoffel4 minkowskiMetric4 p ρ α β = 0 := by
  unfold christoffel4 minkowskiMetric4
  simp [pderivE4]

lemma riemann4_minkowskiMetric4 (p : SpacetimePt4) (ρ σ α β : Fin 4) :
    riemann4 minkowskiMetric4 p ρ σ α β = 0 := by
  unfold riemann4
  simp [christoffel4_minkowskiMetric4, pderivE4]

theorem satisfiesEinsteinVacuum4_minkowskiMetric4 :
    SatisfiesEinsteinVacuum4 minkowskiMetric4 Set.univ where
  lorentzian := isLorentzianMetric4_minkowskiMetric4
  ricci_eq_zero p _ α β := by
    unfold ricci4
    simp [riemann4_minkowskiMetric4]

/-- Standard outgoing radial null generator `p(s) = s e₀ + (1 + s) e₁` in 4D Minkowski spacetime. -/
def minkowskiOutgoingGenerator4 (s : ℝ) : SpacetimePt4 :=
  s • basisE4 0 + (1 + s) • basisE4 1

/-- Standard normalized transversal ingoing null vector field `Lbar(s) = e₀ - e₁` in 4D Minkowski
spacetime, satisfying `η(ṗ(s), Lbar(s)) = -2`. -/
def minkowskiIngoingTransversal4 (_ : ℝ) : SpacetimePt4 :=
  basisE4 0 - basisE4 1

private lemma isFutureNullGeodesicOn4_minkowski_line
    (q v : SpacetimePt4) (hv0 : 0 < v 0)
    (hnull : -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = 0)
    {L : ℝ} (hL : 0 < L) :
    IsFutureNullGeodesicOn4 minkowskiMetric4 Set.univ (fun τ : ℝ => q + τ • v) L := by
  have hderiv : ∀ μ : Fin 4, deriv (fun τ : ℝ => (q + τ • v) μ) = fun _ => v μ := by
    intro μ
    ext τ
    have hd : HasDerivAt (fun t : ℝ => q μ + t * v μ) (v μ) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (v μ)).const_add (q μ)
    rw [← hd.deriv]
    congr 1
  have hderiv2 : ∀ μ : Fin 4,
      deriv (deriv (fun τ : ℝ => (q + τ • v) μ)) = fun _ => 0 := by
    intro μ
    rw [hderiv μ]
    ext τ
    simp
  have hquad : ∀ s : ℝ,
      ∑ α : Fin 4, ∑ β : Fin 4,
        minkowskiMetric4 (q + s • v) α β *
          deriv (fun τ : ℝ => (q + τ • v) α) s *
          deriv (fun τ : ℝ => (q + τ • v) β) s = 0 := by
    intro s
    simp only [hderiv, minkowskiMetric4, Fin.sum_univ_four, Matrix.diagonal_apply]
    norm_num
    linarith
  refine ⟨hL, ⟨mapsTo_univ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro μ
    have hc : ContDiff ℝ 2 (fun τ : ℝ => q μ + τ * v μ) :=
      contDiff_const.add (contDiff_id.mul contDiff_const)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc.contDiffOn
  · intro s _
    rw [hderiv 0]
    exact hv0
  · intro s _
    linarith [hquad s]
  · intro s _ ρ
    rw [hderiv2 ρ]
    simp [christoffel4_minkowskiMetric4]
  · intro s _
    exact hquad s

/-- 4D Minkowski spacetime satisfies Christodoulou's future null infinity (`ℐ⁺`) completeness
criterion along the outgoing radial null generator `minkowskiOutgoingGenerator4`. -/
theorem hasCompleteFutureNullInfinityAlongGenerator4_minkowskiMetric4 :
    HasCompleteFutureNullInfinityAlongGenerator4 minkowskiMetric4 Set.univ
      minkowskiOutgoingGenerator4 minkowskiIngoingTransversal4 where
  outgoing_complete T hT := by
    have heq : minkowskiOutgoingGenerator4 =
        fun s : ℝ => basisE4 1 + s • (basisE4 0 + basisE4 1) := by
      ext s μ
      fin_cases μ <;> simp [minkowskiOutgoingGenerator4]
    rw [heq]
    refine isFutureNullGeodesicOn4_minkowski_line (basisE4 1) (basisE4 0 + basisE4 1) ?_ ?_ hT
    · simp
    · simp
  transversal_null s _ := by
    refine ⟨by simp [minkowskiIngoingTransversal4], ?_⟩
    simp [minkowskiIngoingTransversal4, minkowskiMetric4, Fin.sum_univ_four,
      Matrix.diagonal_apply]
  cross_norm s _ := by
    have hd0 : deriv (fun τ : ℝ => minkowskiOutgoingGenerator4 τ 0) s = 1 := by
      simp [minkowskiOutgoingGenerator4]
    have hd1 : deriv (fun τ : ℝ => minkowskiOutgoingGenerator4 τ 1) s = 1 := by
      have hfun : (fun τ : ℝ => minkowskiOutgoingGenerator4 τ 1) = fun τ : ℝ => 1 + τ := by
        ext τ; simp [minkowskiOutgoingGenerator4]
      rw [hfun]
      exact ((hasDerivAt_id s).const_add 1).deriv
    have hd2 : deriv (fun τ : ℝ => minkowskiOutgoingGenerator4 τ 2) s = 0 := by
      simp [minkowskiOutgoingGenerator4]
    have hd3 : deriv (fun τ : ℝ => minkowskiOutgoingGenerator4 τ 3) s = 0 := by
      simp [minkowskiOutgoingGenerator4]
    simp [minkowskiIngoingTransversal4, minkowskiMetric4, Fin.sum_univ_four,
      Matrix.diagonal_apply, hd0, hd1, hd2, hd3]
    norm_num
  parallel_transport s _ ρ := by
    have hd : deriv (fun τ : ℝ => minkowskiIngoingTransversal4 τ ρ) s = 0 := by
      unfold minkowskiIngoingTransversal4
      exact deriv_const s _
    simp [hd, christoffel4_minkowskiMetric4]
  ingoing_arbitrarily_long A₀ hA₀ := by
    refine ⟨0, le_rfl, fun s _ => ?_⟩
    refine ⟨fun τ : ℝ => minkowskiOutgoingGenerator4 s + τ • minkowskiIngoingTransversal4 s,
      by simp, ?_, ?_⟩
    · intro μ
      have hfun : (fun τ : ℝ =>
          (minkowskiOutgoingGenerator4 s + τ • minkowskiIngoingTransversal4 s) μ) =
          fun τ : ℝ => minkowskiOutgoingGenerator4 s μ +
            τ * minkowskiIngoingTransversal4 s μ := by
        ext τ; simp
      rw [hfun]
      have hd : HasDerivAt
          (fun τ : ℝ => minkowskiOutgoingGenerator4 s μ +
            τ * minkowskiIngoingTransversal4 s μ)
          (minkowskiIngoingTransversal4 s μ) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).mul_const (minkowskiIngoingTransversal4 s μ)).const_add
            (minkowskiOutgoingGenerator4 s μ)
      exact hd.deriv
    · refine isFutureNullGeodesicOn4_minkowski_line
        (minkowskiOutgoingGenerator4 s) (minkowskiIngoingTransversal4 s) ?_ ?_ hA₀
      · simp [minkowskiIngoingTransversal4]
      · simp [minkowskiIngoingTransversal4]

end TruthMines.WeakCosmicCensorship
