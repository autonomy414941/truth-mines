/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Results.StationaryProperTimeMass.CoreTimeSeparationBridge

/-!
# Covariant First and Second Variation of Proper Time, End-Sphere Envelope `H_R(s)`, and Free-Sphere Index Inequality

Develops the variational and envelope machinery on a smooth four-dimensional globally hyperbolic
stationary domain of outer communications `S : SmoothStationaryMassDOC4` (`E = ℝ × Q`):

1. **Stationary Translation Flow Equivariance**:
   `stationaryFlow4 s` preserves `S.exteriorDomain`, the metric `S.g`, the differential `dϑ`
   (`S.ϑ (stationaryFlow4 s x) = S.ϑ x + s`), `IsFutureCausalPieceOn4`, `pieceProperTime4`,
   `CausalIn4`, and `lorentzDistance4`.
2. **Asymptotic End Diffeomorphism and End-Sphere Envelope `H_R(s)` (`sphereMaxTime4 S R s`)**:
   Lifts `(Φ_end, Φ_end_inv, τ_end)` to the stationary-equivariant 4D chart
   `stationaryEndMap4 S.τ_end S.Φ_end ↔ stationaryEndMapInv4 S.τ_end S.Φ_end_inv`, defines the
   compact time-spheres `endSphere4 S R t`, proves attainment and global continuity of
   `sphereMaxTime4 S R : ℝ → ℝ`, and establishes the uniform negative-time cutoff `B_R > 0`
   with `sphereMaxTime4 S R s = 0` for all `s ≤ -B_R`.
3. **Thresholded Upper-Left Dini Integration Lemma**:
   Integrates upper-left difference bounds `H u - H (u - h) ≤ (D u + ε) * h` above a threshold
   `M_thresh` for continuous `H, D : ℝ → ℝ` without differentiability at cut points.
4. **Covariant First Variation, Geodesic Equation, Conserved Killing Energy, Orthogonality, & `(7)`**:
   Proves metric compatibility along curves, persistence of future-timelikeness for smooth
   2-parameter variations, the covariant first-variation formula for `pieceProperTime4`, the
   coordinate geodesic ODE `covDerivAlongCurve4 S.g γ (deriv γ) τ = 0`, constancy of the Killing
   energy `E = -g(T, γ̇)`, endpoint orthogonality to `endSphere4`, and the left-Dini envelope
   inequality `(7)` for `sphereMaxTime4 S R`.
5. **Covariant Second Variation, Orthonormal Ricci Trace, & Smooth Corner-Rounding Index Bound `(5)`**:
   Proves surface torsion-freeness, the surface Riemann commutator, skew-symmetry `R_{βρμν} = -R_{ρβμν}`,
   the covariant second-variation formula for `pieceProperTime4`, the orthonormal tidal trace
   `∑_{i=1}^3 tidalCurv4 g x (E_i) K = ricciQuadForm4 g x K`, and the `smin_η` corner-rounding
   limit yielding the free-initial-sphere index inequality `(5)`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology
open TruthMines.Results.RotatingDegenerateHawkingRigidity

namespace TruthMines.Results.StationaryProperTimeMass

/-! ### 1. Stationary Product Coordinates and Stationary Translation Equivariance -/

lemma basisVec4_apply (μ ν : Fin 4) :
    basisVec4 μ ν = if ν = μ then (1 : ℝ) else 0 := by
  change (Pi.single μ (1 : ℝ) : Fin 4 → ℝ) ν = if ν = μ then 1 else 0
  simp [Pi.single_apply]

lemma basisVec3_apply (i j : Fin 3) :
    basisVec3 i j = if j = i then (1 : ℝ) else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = if j = i then 1 else 0
  simp [Pi.single_apply]

@[simp]
lemma spatialProj4_apply (x : Vec4) (i : Fin 3) :
    spatialProj4 x i = x i.succ := rfl

@[simp]
lemma spacetimePoint4_zero (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q 0 = t := rfl

@[simp]
lemma spacetimePoint4_succ (t : ℝ) (q : Vec3) (i : Fin 3) :
    spacetimePoint4 t q i.succ = q i := rfl

@[simp]
lemma spatialProj4_spacetimePoint4 (t : ℝ) (q : Vec3) :
    spatialProj4 (spacetimePoint4 t q) = q := by
  ext i
  rfl

@[simp]
lemma spacetimePoint4_spatialProj4 (x : Vec4) :
    spacetimePoint4 (x 0) (spatialProj4 x) = x := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · rfl
  · intro i; rfl

@[simp]
lemma stationaryVec4_apply (x : Vec4) (μ : Fin 4) :
    stationaryVec4 x μ = if μ = 0 then (1 : ℝ) else 0 := by
  unfold stationaryVec4
  exact basisVec4_apply 0 μ

@[simp]
lemma stationaryFlow4_apply_zero (s : ℝ) (x : Vec4) :
    stationaryFlow4 s x 0 = x 0 + s := by
  change x 0 + s * basisVec4 0 0 = x 0 + s
  rw [basisVec4_apply]
  simp

@[simp]
lemma stationaryFlow4_apply_succ (s : ℝ) (x : Vec4) (i : Fin 3) :
    stationaryFlow4 s x i.succ = x i.succ := by
  change x i.succ + s * basisVec4 0 i.succ = x i.succ
  rw [basisVec4_apply]
  simp [Fin.succ_ne_zero]

@[simp]
lemma spatialProj4_stationaryFlow4 (s : ℝ) (x : Vec4) :
    spatialProj4 (stationaryFlow4 s x) = spatialProj4 x := by
  ext i
  simp

@[simp]
lemma stationaryFlow4_zero (x : Vec4) :
    stationaryFlow4 0 x = x := by
  unfold stationaryFlow4
  simp

lemma stationaryFlow4_add (s₁ s₂ : ℝ) (x : Vec4) :
    stationaryFlow4 (s₁ + s₂) x = stationaryFlow4 s₁ (stationaryFlow4 s₂ x) := by
  unfold stationaryFlow4
  rw [add_smul]
  abel

@[simp]
lemma stationaryFlow4_neg_cancel (s : ℝ) (x : Vec4) :
    stationaryFlow4 (-s) (stationaryFlow4 s x) = x := by
  rw [← stationaryFlow4_add, neg_add_cancel, stationaryFlow4_zero]

@[simp]
lemma stationaryFlow4_cancel_neg (s : ℝ) (x : Vec4) :
    stationaryFlow4 s (stationaryFlow4 (-s) x) = x := by
  rw [← stationaryFlow4_add, add_neg_cancel, stationaryFlow4_zero]

lemma stationaryFlow4_spacetimePoint4 (s t : ℝ) (q : Vec3) :
    stationaryFlow4 s (spacetimePoint4 t q) = spacetimePoint4 (t + s) q := by
  ext μ
  refine Fin.cases ?_ ?_ μ
  · simp
  · intro i; simp

@[simp]
lemma mem_stationaryCylinder4_stationaryFlow4 {W : Set Vec3} (s : ℝ) {x : Vec4} :
    stationaryFlow4 s x ∈ stationaryCylinder4 W ↔ x ∈ stationaryCylinder4 W := by
  simp [stationaryCylinder4]

@[simp]
lemma mem_stationaryCylinder4_spacetimePoint4 {W : Set Vec3} (t : ℝ) {q : Vec3} :
    spacetimePoint4 t q ∈ stationaryCylinder4 W ↔ q ∈ W := by
  simp [stationaryCylinder4]

lemma vec3_eq_sum_basisVec3 (q : Vec3) :
    q = ∑ i : Fin 3, q i • basisVec3 i := by
  ext j
  change q j = ∑ i : Fin 3, q i * basisVec3 i j
  simp_rw [basisVec3_apply]
  simp

lemma spatialProj4_eq_sum_basisVec3 (x : Vec4) :
    spatialProj4 x = ∑ i : Fin 3, x i.succ • basisVec3 i := by
  simpa using vec3_eq_sum_basisVec3 (spatialProj4 x)

lemma spacetimePoint4_eq_sum_basisVec4 (t : ℝ) (q : Vec3) :
    spacetimePoint4 t q = t • basisVec4 0 + ∑ i : Fin 3, q i • basisVec4 i.succ := by
  conv_lhs => rw [vec4_eq_sum_basisVec4 (spacetimePoint4 t q)]
  rw [Fin.sum_univ_succ]
  simp

lemma contDiff_vec4_coord (μ : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) :=
  (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff

lemma contDiff_vec3_coord (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Vec3 => q i) :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff

lemma contDiff_spatialProj4 :
    ContDiff ℝ (⊤ : ℕ∞) spatialProj4 := by
  have heq : spatialProj4 = fun x : Vec4 => ∑ i : Fin 3, x i.succ • basisVec3 i :=
    funext spatialProj4_eq_sum_basisVec3
  rw [heq]
  exact ContDiff.sum fun i _ => (contDiff_vec4_coord i.succ).smul contDiff_const

lemma contDiff_spacetimePoint4_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry spacetimePoint4) := by
  have heq : Function.uncurry spacetimePoint4 =
      fun p : ℝ × Vec3 => p.1 • basisVec4 0 + ∑ i : Fin 3, p.2 i • basisVec4 i.succ := by
    funext ⟨t, q⟩
    exact spacetimePoint4_eq_sum_basisVec4 t q
  rw [heq]
  refine (contDiff_fst.smul contDiff_const).add (ContDiff.sum fun i _ => ?_)
  exact ((contDiff_vec3_coord i).comp contDiff_snd).smul contDiff_const

lemma isOpen_stationaryCylinder4 {W : Set Vec3} (hW : IsOpen W) :
    IsOpen (stationaryCylinder4 W) :=
  hW.preimage contDiff_spatialProj4.continuous

lemma SmoothStationaryMassDOC4.exteriorDomain_isOpen (S : SmoothStationaryMassDOC4) :
    IsOpen S.exteriorDomain :=
  isOpen_stationaryCylinder4 S.Q_open

lemma contDiff_stationaryFlow4 (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (stationaryFlow4 s) :=
  contDiff_id.add contDiff_const

lemma fderiv_stationaryFlow4 (s : ℝ) (x : Vec4) :
    fderiv ℝ (stationaryFlow4 s) x = ContinuousLinearMap.id ℝ Vec4 := by
  have hd : HasFDerivAt (stationaryFlow4 s) (ContinuousLinearMap.id ℝ Vec4) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • basisVec4 0)
  exact hd.fderiv

lemma hasDerivAt_stationaryFlow4_orbit (x : Vec4) (s : ℝ) :
    HasDerivAt (fun u : ℝ => stationaryFlow4 u x) (basisVec4 0) s := by
  have h1 : HasDerivAt (fun u : ℝ => u • basisVec4 0) ((1 : ℝ) • basisVec4 0) s :=
    (hasDerivAt_id s).smul_const (basisVec4 0)
  rw [one_smul] at h1
  simpa [stationaryFlow4] using h1.const_add x

lemma deriv_comp_stationaryFlow4 (s : ℝ) {c : ℝ → Vec4} {τ : ℝ}
    (hc : DifferentiableAt ℝ c τ) :
    deriv (fun u => stationaryFlow4 s (c u)) τ = deriv c τ := by
  have hd : HasDerivAt (fun u => c u + s • basisVec4 0) (deriv c τ) τ :=
    hc.hasDerivAt.add_const (s • basisVec4 0)
  exact hd.deriv

lemma deriv_coord_vec4 {X : ℝ → Vec4} {τ : ℝ} (hX : DifferentiableAt ℝ X τ) (σ : Fin 4) :
    deriv (fun u => X u σ) τ = deriv X τ σ := by
  have hd : HasDerivAt (fun u => (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (X u))
      ((EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (deriv X τ)) τ :=
    (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hX.hasDerivAt
  exact hd.deriv

lemma pderiv4_zero_metric_of_killing_T (S : SmoothStationaryMassDOC4)
    {x : Vec4} (hx : x ∈ S.exteriorDomain) (μ ν : Fin 4) :
    pderiv4 0 (fun z => S.g z μ ν) x = 0 := by
  have hkill := S.killing_T x hx μ ν
  unfold lieDerivMetric4 at hkill
  have hconst : ∀ α σ : Fin 4, pderiv4 α (fun z => stationaryVec4 z σ) x = 0 := by
    intro α σ
    unfold pderiv4 stationaryVec4
    rw [fderiv_const_apply]
    simp
  simp_rw [hconst, mul_zero, sum_const_zero, add_zero, stationaryVec4_apply] at hkill
  simpa using hkill

lemma SmoothStationaryMassDOC4.metric_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.exteriorDomain) :
    S.g (stationaryFlow4 s x) = S.g x := by
  ext μ ν
  let φ : ℝ → ℝ := fun u => S.g (stationaryFlow4 u x) μ ν
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ 0 u := by
    intro u
    have hmem : stationaryFlow4 u x ∈ S.exteriorDomain :=
      (mem_stationaryCylinder4_stationaryFlow4 u).mpr hx
    have hg_diff : DifferentiableAt ℝ (fun z => S.g z μ ν) (stationaryFlow4 u x) :=
      (((S.timelike_convergence.smooth μ ν).contDiffAt
        (S.exteriorDomain_isOpen.mem_nhds hmem)).of_le (by simp)).differentiableAt one_ne_zero
    have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_stationaryFlow4_orbit x u)
    change HasDerivAt φ (pderiv4 0 (fun z => S.g z μ ν) (stationaryFlow4 u x)) u at hcomp
    rwa [pderiv4_zero_metric_of_killing_T S hmem μ ν] at hcomp
  have hconst := is_const_of_deriv_eq_zero (fun u => (hφ_deriv u).differentiableAt)
    (fun u => (hφ_deriv u).deriv) s 0
  simpa [φ] using hconst

lemma pderiv4_zero_ϑ (S : SmoothStationaryMassDOC4)
    {x : Vec4} (hx : x ∈ S.exteriorDomain) :
    pderiv4 0 S.ϑ x = 1 := by
  have hrate := S.ϑ_stationary_rate x hx
  unfold dirDeriv4 at hrate
  simp_rw [stationaryVec4_apply] at hrate
  simpa using hrate

lemma SmoothStationaryMassDOC4.ϑ_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.exteriorDomain) :
    S.ϑ (stationaryFlow4 s x) = S.ϑ x + s := by
  let φ : ℝ → ℝ := fun u => S.ϑ (stationaryFlow4 u x) - u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ 0 u := by
    intro u
    have hmem : stationaryFlow4 u x ∈ S.exteriorDomain :=
      (mem_stationaryCylinder4_stationaryFlow4 u).mpr hx
    have hϑ_diff : DifferentiableAt ℝ S.ϑ (stationaryFlow4 u x) :=
      ((S.ϑ_smooth.contDiffAt
        (S.exteriorDomain_isOpen.mem_nhds hmem)).of_le (by simp)).differentiableAt one_ne_zero
    have hcomp := hϑ_diff.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_stationaryFlow4_orbit x u)
    change HasDerivAt (fun w => S.ϑ (stationaryFlow4 w x))
      (pderiv4 0 S.ϑ (stationaryFlow4 u x)) u at hcomp
    rw [pderiv4_zero_ϑ S hmem] at hcomp
    have hsub : HasDerivAt φ ((1 : ℝ) - 1) u := hcomp.sub (hasDerivAt_id u)
    rw [sub_self] at hsub
    exact hsub
  have hconst := is_const_of_deriv_eq_zero (fun u => (hφ_deriv u).differentiableAt)
    (fun u => (hφ_deriv u).deriv) s 0
  dsimp [φ] at hconst
  linarith [show S.ϑ (stationaryFlow4 0 x) = S.ϑ x by simp]

lemma SmoothStationaryMassDOC4.pderiv4_ϑ_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.exteriorDomain) (μ : Fin 4) :
    pderiv4 μ S.ϑ (stationaryFlow4 s x) = pderiv4 μ S.ϑ x := by
  have hev : (fun z => S.ϑ (stationaryFlow4 s z)) =ᶠ[𝓝 x] (fun z => S.ϑ z + s) := by
    filter_upwards [S.exteriorDomain_isOpen.mem_nhds hx] with z hz
    exact S.ϑ_stationaryFlow4 s hz
  have hmem : stationaryFlow4 s x ∈ S.exteriorDomain :=
    (mem_stationaryCylinder4_stationaryFlow4 s).mpr hx
  have hϑ_d1 : DifferentiableAt ℝ S.ϑ (stationaryFlow4 s x) :=
    ((S.ϑ_smooth.contDiffAt
      (S.exteriorDomain_isOpen.mem_nhds hmem)).of_le (by simp)).differentiableAt one_ne_zero
  have hϑ_d0 : DifferentiableAt ℝ S.ϑ x :=
    ((S.ϑ_smooth.contDiffAt
      (S.exteriorDomain_isOpen.mem_nhds hx)).of_le (by simp)).differentiableAt one_ne_zero
  have hflow_f : HasFDerivAt (stationaryFlow4 s) (ContinuousLinearMap.id ℝ Vec4) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const (s • basisVec4 0)
  have hlhs0 : HasFDerivAt (fun z => S.ϑ (stationaryFlow4 s z))
      ((fderiv ℝ S.ϑ (stationaryFlow4 s x)).comp (ContinuousLinearMap.id ℝ Vec4)) x :=
    hϑ_d1.hasFDerivAt.comp x hflow_f
  rw [ContinuousLinearMap.comp_id] at hlhs0
  have hrhs : HasFDerivAt (fun z => S.ϑ z + s) (fderiv ℝ S.ϑ x) x :=
    hϑ_d0.hasFDerivAt.add_const s
  have hfeq : fderiv ℝ S.ϑ (stationaryFlow4 s x) = fderiv ℝ S.ϑ x := by
    rw [← hlhs0.fderiv, hev.fderiv_eq, hrhs.fderiv]
  unfold pderiv4
  rw [hfeq]

lemma SmoothStationaryMassDOC4.dirDeriv4_ϑ_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {x : Vec4} (hx : x ∈ S.exteriorDomain) (u : Vec4) :
    dirDeriv4 S.ϑ (stationaryFlow4 s x) u = dirDeriv4 S.ϑ x u := by
  unfold dirDeriv4
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [S.pderiv4_ϑ_stationaryFlow4 s hx μ]

lemma SmoothStationaryMassDOC4.isFutureCausalPieceOn4_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {a b : ℝ} {c : ℝ → Vec4}
    (hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b c) :
    IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain a b (fun τ => stationaryFlow4 s (c τ)) := by
  rcases hpc with ⟨hab, hmaps, hsm, hfc⟩
  refine ⟨hab, ?_, ?_, ?_⟩
  · intro τ hτ
    exact (mem_stationaryCylinder4_stationaryFlow4 s).mpr (hmaps hτ)
  · intro τ hτ
    exact (contDiff_stationaryFlow4 s).contDiffAt.comp τ (hsm τ hτ)
  · intro τ hτ
    have hdiff : DifferentiableAt ℝ c τ :=
      ((hsm τ hτ).of_le (by simp)).differentiableAt one_ne_zero
    rw [deriv_comp_stationaryFlow4 s hdiff, S.metric_stationaryFlow4 s (hmaps hτ),
      S.dirDeriv4_ϑ_stationaryFlow4 s (hmaps hτ)]
    exact hfc τ hτ

lemma SmoothStationaryMassDOC4.pieceProperTime4_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {a b : ℝ} {c : ℝ → Vec4}
    (hmaps : MapsTo c (uIcc a b) S.exteriorDomain)
    (hdiff : ∀ τ ∈ uIcc a b, DifferentiableAt ℝ c τ) :
    pieceProperTime4 S.g a b (fun τ => stationaryFlow4 s (c τ)) =
      pieceProperTime4 S.g a b c := by
  unfold pieceProperTime4
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  dsimp only
  rw [deriv_comp_stationaryFlow4 s (hdiff τ hτ), S.metric_stationaryFlow4 s (hmaps hτ)]

def FutureCausalChainIn4.mapStationaryFlow4 (S : SmoothStationaryMassDOC4) (s : ℝ)
    {p q : Vec4} :
    FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain p q →
      FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 s p) (stationaryFlow4 s q)
  | .nil hp => .nil ((mem_stationaryCylinder4_stationaryFlow4 s).mpr hp)
  | .snoc prev a b c hpc hca hcb =>
      .snoc (prev.mapStationaryFlow4 S s) a b (fun τ => stationaryFlow4 s (c τ))
        (S.isFutureCausalPieceOn4_stationaryFlow4 s hpc)
        (congrArg (stationaryFlow4 s) hca) (congrArg (stationaryFlow4 s) hcb)

lemma FutureCausalChainIn4.properTimeLength_mapStationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) {p q : Vec4} (P : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain p q) :
    (P.mapStationaryFlow4 S s).properTimeLength = P.properTimeLength := by
  induction P with
  | nil _ => rfl
  | @snoc u w prev a b c hpc hca hcb ih =>
    change (prev.mapStationaryFlow4 S s).properTimeLength +
        pieceProperTime4 S.g a b (fun τ => stationaryFlow4 s (c τ)) =
      prev.properTimeLength + pieceProperTime4 S.g a b c
    rw [ih]
    rcases hpc with ⟨hab, hmaps, hsm, _⟩
    have hu_eq : uIcc a b = Icc a b := uIcc_of_le (le_of_lt hab)
    rw [S.pieceProperTime4_stationaryFlow4 s (by rwa [hu_eq])
      (fun τ hτ => ((hsm τ (by rwa [← hu_eq])).of_le (by simp)).differentiableAt one_ne_zero)]

lemma SmoothStationaryMassDOC4.causalIn4_stationaryFlow4_iff (S : SmoothStationaryMassDOC4)
    (s : ℝ) {p q : Vec4} :
    CausalIn4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 s p) (stationaryFlow4 s q) ↔
      CausalIn4 S.g S.ϑ S.exteriorDomain p q := by
  rw [← nonempty_futureCausalChainIn4_iff_causalIn4,
    ← nonempty_futureCausalChainIn4_iff_causalIn4]
  constructor
  · rintro ⟨P⟩
    have hP' := P.mapStationaryFlow4 S (-s)
    simp only [stationaryFlow4_neg_cancel] at hP'
    exact ⟨hP'⟩
  · rintro ⟨P⟩
    exact ⟨P.mapStationaryFlow4 S s⟩

theorem SmoothStationaryMassDOC4.lorentzDistance4_stationaryFlow4 (S : SmoothStationaryMassDOC4)
    (s : ℝ) (p q : Vec4) :
    lorentzDistance4 S.g S.ϑ S.exteriorDomain (stationaryFlow4 s p) (stationaryFlow4 s q) =
      lorentzDistance4 S.g S.ϑ S.exteriorDomain p q := by
  have hsub : ∀ (t : ℝ) (x y : Vec4),
      {l : ℝ≥0∞ | ∃ P : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain x y,
        ENNReal.ofReal P.properTimeLength = l} ⊆
      {l : ℝ≥0∞ | ∃ P : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain
        (stationaryFlow4 t x) (stationaryFlow4 t y),
        ENNReal.ofReal P.properTimeLength = l} := by
    rintro t x y _ ⟨P, rfl⟩
    exact ⟨P.mapStationaryFlow4 S t, by rw [P.properTimeLength_mapStationaryFlow4 S t]⟩
  unfold lorentzDistance4
  congr 2
  apply Set.Subset.antisymm
  · have h := hsub (-s) (stationaryFlow4 s p) (stationaryFlow4 s q)
    rw [stationaryFlow4_neg_cancel, stationaryFlow4_neg_cancel] at h
    exact h
  · exact hsub s p q

/-! ### 2. Asymptotic End Chart, Time-Spheres `endSphere4`, and Envelope `sphereMaxTime4` -/

/-- Inverse lifted 4D stationary end map
`Φ̂_end⁻¹(p) = (p₀ - τ_end(Φ_end⁻¹(spatialProj4 p)), Φ_end⁻¹(spatialProj4 p))`. -/
def stationaryEndMapInv4 (τ_end : Vec3 → ℝ) (Φ_end_inv : Vec3 → Vec3) (p : Vec4) : Vec4 :=
  spacetimePoint4 (p 0 - τ_end (Φ_end_inv (spatialProj4 p))) (Φ_end_inv (spatialProj4 p))

/-- Asymptotic end metric `g_end = (Φ̂_end)^* g` on `ℝ × exteriorBall3 R_end`. -/
def SmoothStationaryMassDOC4.gEnd (S : SmoothStationaryMassDOC4) : Sym2Field4 :=
  pullbackSym2_4 (stationaryEndMap4 S.τ_end S.Φ_end) S.g

lemma isOpen_exteriorBall3 (R : ℝ) : IsOpen (exteriorBall3 R) :=
  isOpen_lt continuous_const continuous_norm

lemma stationaryEndMap4_stationaryFlow4 (τ_end : Vec3 → ℝ) (Φ_end : Vec3 → Vec3)
    (s : ℝ) (x : Vec4) :
    stationaryEndMap4 τ_end Φ_end (stationaryFlow4 s x) =
      stationaryFlow4 s (stationaryEndMap4 τ_end Φ_end x) := by
  unfold stationaryEndMap4
  rw [stationaryFlow4_apply_zero, spatialProj4_stationaryFlow4, stationaryFlow4_spacetimePoint4]
  congr 1
  ring

lemma stationaryEndMapInv4_stationaryFlow4 (τ_end : Vec3 → ℝ) (Φ_end_inv : Vec3 → Vec3)
    (s : ℝ) (p : Vec4) :
    stationaryEndMapInv4 τ_end Φ_end_inv (stationaryFlow4 s p) =
      stationaryFlow4 s (stationaryEndMapInv4 τ_end Φ_end_inv p) := by
  unfold stationaryEndMapInv4
  rw [stationaryFlow4_apply_zero, spatialProj4_stationaryFlow4, stationaryFlow4_spacetimePoint4]
  congr 1
  ring

lemma SmoothStationaryMassDOC4.stationaryEndMap4_mapsTo (S : SmoothStationaryMassDOC4) :
    MapsTo (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end))
      (stationaryCylinder4 S.Q_end) := by
  intro x hx
  unfold stationaryEndMap4
  rw [mem_stationaryCylinder4_spacetimePoint4]
  exact S.Φ_end_maps hx

lemma SmoothStationaryMassDOC4.stationaryEndMap4_mapsTo_exterior (S : SmoothStationaryMassDOC4) :
    MapsTo (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end))
      S.exteriorDomain :=
  fun _ hx => S.Q_end_sub_Q (S.stationaryEndMap4_mapsTo hx)

lemma SmoothStationaryMassDOC4.stationaryEndMapInv4_mapsTo (S : SmoothStationaryMassDOC4) :
    MapsTo (stationaryEndMapInv4 S.τ_end S.Φ_end_inv)
      (stationaryCylinder4 S.Q_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  intro p hp
  unfold stationaryEndMapInv4
  rw [mem_stationaryCylinder4_spacetimePoint4]
  exact S.Φ_end_inv_maps hp

lemma SmoothStationaryMassDOC4.stationaryEndMap4_left_inv (S : SmoothStationaryMassDOC4)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 (exteriorBall3 S.R_end)) :
    stationaryEndMapInv4 S.τ_end S.Φ_end_inv (stationaryEndMap4 S.τ_end S.Φ_end x) = x := by
  unfold stationaryEndMapInv4 stationaryEndMap4
  rw [spacetimePoint4_zero, spatialProj4_spacetimePoint4, S.Φ_end_left_inv (spatialProj4 x) hx]
  have hsub : x 0 + S.τ_end (spatialProj4 x) - S.τ_end (spatialProj4 x) = x 0 := by ring
  rw [hsub, spacetimePoint4_spatialProj4]

lemma SmoothStationaryMassDOC4.stationaryEndMap4_right_inv (S : SmoothStationaryMassDOC4)
    {p : Vec4} (hp : p ∈ stationaryCylinder4 S.Q_end) :
    stationaryEndMap4 S.τ_end S.Φ_end (stationaryEndMapInv4 S.τ_end S.Φ_end_inv p) = p := by
  unfold stationaryEndMapInv4 stationaryEndMap4
  rw [spacetimePoint4_zero, spatialProj4_spacetimePoint4, S.Φ_end_right_inv (spatialProj4 p) hp]
  have hadd : p 0 - S.τ_end (S.Φ_end_inv (spatialProj4 p)) +
      S.τ_end (S.Φ_end_inv (spatialProj4 p)) = p 0 := by ring
  rw [hadd, spacetimePoint4_spatialProj4]

lemma SmoothStationaryMassDOC4.stationaryEndMap4_contDiffOn (S : SmoothStationaryMassDOC4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stationaryEndMap4 S.τ_end S.Φ_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
  have hmaps_proj : MapsTo spatialProj4
      (stationaryCylinder4 (exteriorBall3 S.R_end)) (exteriorBall3 S.R_end) := fun _ hx => hx
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 0 + S.τ_end (spatialProj4 x))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    (contDiff_vec4_coord 0).contDiffOn.add
      (S.τ_end_smooth.comp contDiff_spatialProj4.contDiffOn hmaps_proj)
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => S.Φ_end (spatialProj4 x))
      (stationaryCylinder4 (exteriorBall3 S.R_end)) :=
    S.Φ_end_smooth.comp contDiff_spatialProj4.contDiffOn hmaps_proj
  exact contDiff_spacetimePoint4_uncurry.comp_contDiffOn (hτ.prodMk hΦ)

lemma SmoothStationaryMassDOC4.stationaryEndMapInv4_contDiffOn (S : SmoothStationaryMassDOC4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (stationaryEndMapInv4 S.τ_end S.Φ_end_inv)
      (stationaryCylinder4 S.Q_end) := by
  have hmaps_proj : MapsTo spatialProj4 (stationaryCylinder4 S.Q_end) S.Q_end := fun _ hp => hp
  have hΦ_inv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4 => S.Φ_end_inv (spatialProj4 p))
      (stationaryCylinder4 S.Q_end) :=
    S.Φ_end_inv_smooth.comp contDiff_spatialProj4.contDiffOn hmaps_proj
  have hmaps_inv : MapsTo (fun p : Vec4 => S.Φ_end_inv (spatialProj4 p))
      (stationaryCylinder4 S.Q_end) (exteriorBall3 S.R_end) := fun _ hp => S.Φ_end_inv_maps hp
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Vec4 => p 0 - S.τ_end (S.Φ_end_inv (spatialProj4 p)))
      (stationaryCylinder4 S.Q_end) :=
    (contDiff_vec4_coord 0).contDiffOn.sub (S.τ_end_smooth.comp hΦ_inv hmaps_inv)
  exact contDiff_spacetimePoint4_uncurry.comp_contDiffOn (hτ.prodMk hΦ_inv)

lemma fderiv_vec4_coord_eq_sum {Φ : Vec4 → Vec4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u : Vec4) (m : Fin 4) :
    (fderiv ℝ Φ x u) m = ∑ a : Fin 4, u a * jacobianMat4 Φ x m a := by
  have hcoord : ∀ a : Fin 4, pderiv4 a (fun z => Φ z m) x = (fderiv ℝ Φ x (basisVec4 a)) m := by
    intro a
    unfold pderiv4
    have hd : HasFDerivAt (fun z => (Φ z) m)
        ((EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).comp (fderiv ℝ Φ x)) x :=
      (EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp x hΦ.hasFDerivAt
    rw [hd.fderiv]
    rfl
  conv_lhs => rw [vec4_eq_sum_basisVec4 u]
  rw [map_sum]
  have hsum_coord : (∑ a : Fin 4, fderiv ℝ Φ x (u a • basisVec4 a)) m =
      ∑ a : Fin 4, u a * (fderiv ℝ Φ x (basisVec4 a)) m := by
    change (EuclideanSpace.proj m : Vec4 →L[ℝ] ℝ)
        (∑ a : Fin 4, fderiv ℝ Φ x (u a • basisVec4 a)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]
    rfl
  rw [hsum_coord]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold jacobianMat4
  rw [hcoord a]

lemma bilinForm4_pullbackSym2_4 {Φ : Vec4 → Vec4} {T : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (u v : Vec4) :
    bilinForm4 (pullbackSym2_4 Φ T x) u v =
      bilinForm4 (T (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
  unfold pullbackSym2_4 bilinForm4
  simp_rw [fderiv_vec4_coord_eq_sum hΦ u, fderiv_vec4_coord_eq_sum hΦ v,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Fin.sum_univ_four]
  ring

/-- Lifted sphere embedding `y ↦ Φ̂_end(t, y)` into `S.exteriorDomain`. -/
def endSphereEmbed4 (S : SmoothStationaryMassDOC4) (t : ℝ) (y : Vec3) : Vec4 :=
  stationaryEndMap4 S.τ_end S.Φ_end (spacetimePoint4 t y)

/-- Asymptotic time-sphere `S_R(t) = {Φ̂_end(t, y) | ‖y‖ = R}` in `S.exteriorDomain`. -/
def endSphere4 (S : SmoothStationaryMassDOC4) (R t : ℝ) : Set Vec4 :=
  endSphereEmbed4 S t '' Metric.sphere (0 : Vec3) R

/-- Maximum Lorentzian proper time `H_R(s) = max {τ_E(p, q) | p ∈ S_R(0), q ∈ S_R(s)}` between
the asymptotic time-spheres `S_R(0)` and `S_R(s)`. -/
def sphereMaxTime4 (S : SmoothStationaryMassDOC4) (R s : ℝ) : ℝ :=
  sSup ((fun z : Vec4 × Vec4 => lorentzDistance4 S.g S.ϑ S.exteriorDomain z.1 z.2) ''
    (endSphere4 S R 0 ×ˢ endSphere4 S R s))

lemma endSphereEmbed4_stationaryFlow4 (S : SmoothStationaryMassDOC4) (t s : ℝ) (y : Vec3) :
    stationaryFlow4 s (endSphereEmbed4 S t y) = endSphereEmbed4 S (t + s) y := by
  unfold endSphereEmbed4
  rw [← stationaryEndMap4_stationaryFlow4, stationaryFlow4_spacetimePoint4]

lemma endSphere4_stationaryFlow4 (S : SmoothStationaryMassDOC4) (R t s : ℝ) :
    stationaryFlow4 s '' endSphere4 S R t = endSphere4 S R (t + s) := by
  unfold endSphere4
  rw [← Set.image_comp]
  refine Set.image_congr fun y _ => ?_
  exact endSphereEmbed4_stationaryFlow4 S t s y

lemma sphere3_subset_exteriorBall3 {R₀ R : ℝ} (hR : R₀ < R) :
    Metric.sphere (0 : Vec3) R ⊆ exteriorBall3 R₀ := by
  intro y hy
  simp only [Metric.mem_sphere, dist_zero_right] at hy
  change R₀ < ‖y‖
  linarith

lemma sphere3_nonempty {R : ℝ} (hR : 0 ≤ R) :
    (Metric.sphere (0 : Vec3) R).Nonempty := by
  refine ⟨R • basisVec3 0, ?_⟩
  simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hR]
  have hn : ‖basisVec3 0‖ = 1 := by
    unfold basisVec3
    simp
  rw [hn, mul_one]

lemma endSphereEmbed4_contDiffOn (S : SmoothStationaryMassDOC4) (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (endSphereEmbed4 S t) (exteriorBall3 S.R_end) := by
  have hsp : ContDiff ℝ (⊤ : ℕ∞) (spacetimePoint4 t) :=
    contDiff_spacetimePoint4_uncurry.comp (contDiff_const.prodMk contDiff_id)
  have hmaps : MapsTo (spacetimePoint4 t) (exteriorBall3 S.R_end)
      (stationaryCylinder4 (exteriorBall3 S.R_end)) := by
    intro y hy
    simpa using hy
  exact S.stationaryEndMap4_contDiffOn.comp hsp.contDiffOn hmaps

lemma endSphere4_subset_exteriorDomain (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) (t : ℝ) :
    endSphere4 S R t ⊆ S.exteriorDomain := by
  rintro _ ⟨y, hy, rfl⟩
  apply S.stationaryEndMap4_mapsTo_exterior
  rw [mem_stationaryCylinder4_spacetimePoint4]
  exact sphere3_subset_exteriorBall3 hR hy

lemma endSphere4_nonempty (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) (t : ℝ) :
    (endSphere4 S R t).Nonempty :=
  (sphere3_nonempty (le_of_lt (S.R_end_pos.trans hR))).image (endSphereEmbed4 S t)

lemma endSphere4_isCompact (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) (t : ℝ) :
    IsCompact (endSphere4 S R t) := by
  refine (isCompact_sphere (0 : Vec3) R).image_of_continuousOn ?_
  exact (endSphereEmbed4_contDiffOn S t).continuousOn.mono (sphere3_subset_exteriorBall3 hR)

theorem exists_maximizer_pair_sphereMaxTime4 (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) (s : ℝ) :
    ∃ p₀ ∈ endSphere4 S R 0, ∃ q₀ ∈ endSphere4 S R s,
      lorentzDistance4 S.g S.ϑ S.exteriorDomain p₀ q₀ = sphereMaxTime4 S R s ∧
      ∀ p ∈ endSphere4 S R 0, ∀ q ∈ endSphere4 S R s,
        lorentzDistance4 S.g S.ϑ S.exteriorDomain p q ≤ sphereMaxTime4 S R s := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hmax⟩ :=
    exists_max_pair_between_compact S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact
      (endSphere4_isCompact S hR 0) (endSphere4_isCompact S hR s)
      (endSphere4_nonempty S hR 0) (endSphere4_nonempty S hR s)
      (endSphere4_subset_exteriorDomain S hR 0) (endSphere4_subset_exteriorDomain S hR s)
  let Im := (fun z : Vec4 × Vec4 => lorentzDistance4 S.g S.ϑ S.exteriorDomain z.1 z.2) ''
    (endSphere4 S R 0 ×ˢ endSphere4 S R s)
  have hIm_ne : Im.Nonempty := ⟨_, ⟨(p₀, q₀), ⟨hp₀, hq₀⟩, rfl⟩⟩
  have hIm_bdd : BddAbove Im := by
    refine ⟨lorentzDistance4 S.g S.ϑ S.exteriorDomain p₀ q₀, ?_⟩
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact hmax p hp q hq
  have hsup_eq : sphereMaxTime4 S R s = lorentzDistance4 S.g S.ϑ S.exteriorDomain p₀ q₀ := by
    change sSup Im = _
    apply le_antisymm
    · refine csSup_le hIm_ne ?_
      rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      exact hmax p hp q hq
    · exact le_csSup hIm_bdd ⟨(p₀, q₀), ⟨hp₀, hq₀⟩, rfl⟩
  refine ⟨p₀, hp₀, q₀, hq₀, hsup_eq.symm, fun p hp q hq => ?_⟩
  rw [hsup_eq]
  exact hmax p hp q hq

lemma lorentzDistance4_le_sphereMaxTime4 (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) {s : ℝ} {p q : Vec4}
    (hp : p ∈ endSphere4 S R 0) (hq : q ∈ endSphere4 S R s) :
    lorentzDistance4 S.g S.ϑ S.exteriorDomain p q ≤ sphereMaxTime4 S R s := by
  obtain ⟨_, _, _, _, _, hle⟩ := exists_maximizer_pair_sphereMaxTime4 S hR s
  exact hle p hp q hq

lemma sphereMaxTime4_nonneg (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) (s : ℝ) :
    0 ≤ sphereMaxTime4 S R s := by
  obtain ⟨p₀, _, q₀, _, heq, _⟩ := exists_maximizer_pair_sphereMaxTime4 S hR s
  rw [← heq]
  exact lorentzDistance4_nonneg S.g S.ϑ S.exteriorDomain p₀ q₀

theorem continuous_sphereMaxTime4 (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) :
    Continuous (sphereMaxTime4 S R) := by
  rw [Metric.continuous_iff]
  intro s₀ ε hε
  let K : Set (Vec4 × Vec4) := endSphere4 S R 0 ×ˢ endSphere4 S R 0
  have hK_cpt : IsCompact K := (endSphere4_isCompact S hR 0).prod (endSphere4_isCompact S hR 0)
  have hS0_sub : endSphere4 S R 0 ⊆ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0
  let F : ℝ × (Vec4 × Vec4) → ℝ :=
    fun w => lorentzDistance4 S.g S.ϑ S.exteriorDomain w.2.1 (stationaryFlow4 w.1 w.2.2)
  let Box : Set (ℝ × (Vec4 × Vec4)) := Icc (s₀ - 1) (s₀ + 1) ×ˢ K
  have hBox_cpt : IsCompact Box := isCompact_Icc.prod hK_cpt
  have hmap_cont : Continuous (fun w : ℝ × (Vec4 × Vec4) =>
      (w.2.1, stationaryFlow4 w.1 w.2.2)) := by
    refine (continuous_fst.comp continuous_snd).prodMk ?_
    unfold stationaryFlow4
    exact (continuous_snd.comp continuous_snd).add (continuous_fst.smul continuous_const)
  have hmap_E : MapsTo (fun w : ℝ × (Vec4 × Vec4) => (w.2.1, stationaryFlow4 w.1 w.2.2))
      Box (S.exteriorDomain ×ˢ S.exteriorDomain) := by
    rintro ⟨s, p, q⟩ ⟨_, hp, hq⟩
    exact ⟨hS0_sub hp, (mem_stationaryCylinder4_stationaryFlow4 s).mpr (hS0_sub hq)⟩
  have hF_cont : ContinuousOn F Box :=
    (lorentzDistance4_continuousOn S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact).comp
      hmap_cont.continuousOn hmap_E
  have huc := hBox_cpt.uniformContinuousOn_of_continuous hF_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀_pos, fun s hs => ?_⟩
  have hs_lt1 : |s - s₀| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hs) (min_le_left _ _)
  have hs_ltδ : dist s s₀ < δ₀ := lt_of_lt_of_le hs (min_le_right _ _)
  have hs_mem : s ∈ Icc (s₀ - 1) (s₀ + 1) := by
    rcases abs_lt.mp hs_lt1 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hs₀_mem : s₀ ∈ Icc (s₀ - 1) (s₀ + 1) := ⟨by linarith, by linarith⟩
  have hpoint : ∀ p ∈ endSphere4 S R 0, ∀ q ∈ endSphere4 S R 0,
      |F (s, (p, q)) - F (s₀, (p, q))| < ε / 2 := by
    intro p hp q hq
    have hd : dist (s, (p, q)) (s₀, (p, q)) < δ₀ := by
      simp [Prod.dist_eq, hs_ltδ]
    simpa [Real.dist_eq] using hδ₀ (s, (p, q)) ⟨hs_mem, hp, hq⟩ (s₀, (p, q)) ⟨hs₀_mem, hp, hq⟩ hd
  have hshift : ∀ t : ℝ, endSphere4 S R t = stationaryFlow4 t '' endSphere4 S R 0 := by
    intro t
    have h := endSphere4_stationaryFlow4 S R 0 t
    rw [zero_add] at h
    exact h.symm
  obtain ⟨p₁, hp₁, q₁', hq₁', heq₁, _⟩ := exists_maximizer_pair_sphereMaxTime4 S hR s
  rw [hshift s] at hq₁'
  rcases hq₁' with ⟨q₁, hq₁, rfl⟩
  obtain ⟨p₀, hp₀, q₀', hq₀', heq₀, _⟩ := exists_maximizer_pair_sphereMaxTime4 S hR s₀
  rw [hshift s₀] at hq₀'
  rcases hq₀' with ⟨q₀, hq₀, rfl⟩
  have hub₁ : sphereMaxTime4 S R s - sphereMaxTime4 S R s₀ < ε / 2 := by
    have h1 := (abs_lt.mp (hpoint p₁ hp₁ q₁ hq₁)).2
    have hle₀ : F (s₀, (p₁, q₁)) ≤ sphereMaxTime4 S R s₀ := by
      apply lorentzDistance4_le_sphereMaxTime4 S hR hp₁
      rw [hshift s₀]
      exact ⟨q₁, hq₁, rfl⟩
    dsimp [F] at h1 hle₀
    linarith [heq₁]
  have hub₂ : sphereMaxTime4 S R s₀ - sphereMaxTime4 S R s < ε / 2 := by
    have h2 := (abs_lt.mp (hpoint p₀ hp₀ q₀ hq₀)).1
    have hle₁ : F (s, (p₀, q₀)) ≤ sphereMaxTime4 S R s := by
      apply lorentzDistance4_le_sphereMaxTime4 S hR hp₀
      rw [hshift s]
      exact ⟨q₀, hq₀, rfl⟩
    dsimp [F] at h2 hle₁
    linarith [heq₀]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem exists_zero_cutoff_sphereMaxTime4 (S : SmoothStationaryMassDOC4)
    {R : ℝ} (hR : S.R_end < R) :
    ∃ B_R : ℝ, 0 < B_R ∧ ∀ s : ℝ, s ≤ -B_R → sphereMaxTime4 S R s = 0 := by
  have hK_cpt := endSphere4_isCompact S hR 0
  have hK_ne := endSphere4_nonempty S hR 0
  have hK_sub := endSphere4_subset_exteriorDomain S hR 0
  have hcont : ContinuousOn (fun p : Vec4 => |S.ϑ p|) (endSphere4 S R 0) :=
    continuous_abs.comp_continuousOn (S.ϑ_smooth.continuousOn.mono hK_sub)
  obtain ⟨p_max, hp_max, hmax⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
  let C_ϑ : ℝ := |S.ϑ p_max| + 1
  have hC_pos : 0 < C_ϑ := by positivity
  refine ⟨2 * C_ϑ, by positivity, fun s hs => ?_⟩
  obtain ⟨p₀, hp₀, q₀, hq₀, heq, _⟩ := exists_maximizer_pair_sphereMaxTime4 S hR s
  rw [← heq]
  apply lorentzDistance4_of_not_causalIn4
  intro hcaus
  have hshift : endSphere4 S R s = stationaryFlow4 s '' endSphere4 S R 0 := by
    have h := endSphere4_stationaryFlow4 S R 0 s
    rw [zero_add] at h
    exact h.symm
  rw [hshift] at hq₀
  rcases hq₀ with ⟨q_base, hq_base, rfl⟩
  have hle := temporal_le_of_causalIn4 S.exteriorDomain_isOpen S.ϑ_smooth hcaus
  rw [S.ϑ_stationaryFlow4 s (hK_sub hq_base)] at hle
  have hp_abs : |S.ϑ p₀| ≤ |S.ϑ p_max| := hmax hp₀
  have hq_abs : |S.ϑ q_base| ≤ |S.ϑ p_max| := hmax hq_base
  have hp_lb : -|S.ϑ p_max| ≤ S.ϑ p₀ := (abs_le.mp hp_abs).1
  have hq_ub : S.ϑ q_base ≤ |S.ϑ p_max| := (abs_le.mp hq_abs).2
  linarith [show C_ϑ = |S.ϑ p_max| + 1 from rfl]

/-! ### 3. Thresholded Upper-Left Dini Integration Lemma -/

/-- **Thresholded Upper-Left Dini Integration Lemma**:
If `H, D : ℝ → ℝ` are continuous on `[s₀, s₁]` (`s₀ ≤ s₁`) and at every `u ∈ (s₀, s₁]` with
`M_thresh < H u`, `H` satisfies the upper-left difference bound
`∀ ε > 0, ∃ δ > 0, ∀ h ∈ (0, δ), H u - H (u - h) ≤ (D u + ε) * h`, then there exists
`u₀ ∈ [s₀, s₁]` with `H u₀ ≤ max (H s₀) M_thresh` and `H s₁ - H u₀ ≤ ∫ w in u₀..s₁, D w`. -/
theorem continuousOn_sub_le_integral_of_left_dini_above_threshold
    {s₀ s₁ M_thresh : ℝ} (hs : s₀ ≤ s₁) {H D : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc s₀ s₁))
    (hD_cont : ContinuousOn D (Icc s₀ s₁))
    (hdini : ∀ u ∈ Ioc s₀ s₁, M_thresh < H u →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, H u - H (u - h) ≤ (D u + ε) * h) :
    ∃ u₀ ∈ Icc s₀ s₁,
      H u₀ ≤ max (H s₀) M_thresh ∧
      H s₁ - H u₀ ≤ ∫ w in u₀..s₁, D w := by
  let M₀ : ℝ := max (H s₀) M_thresh
  by_cases htop : H s₁ ≤ M₀
  · refine ⟨s₁, ⟨hs, le_rfl⟩, htop, ?_⟩
    simp
  push Not at htop
  let Z : Set ℝ := {u ∈ Icc s₀ s₁ | H u ≤ M₀}
  have hs₀_Z : s₀ ∈ Z := ⟨⟨le_rfl, hs⟩, le_max_left _ _⟩
  have hZ_ne : Z.Nonempty := ⟨s₀, hs₀_Z⟩
  have hZ_bdd : BddAbove Z := ⟨s₁, fun _ hu => hu.1.2⟩
  let u₀ : ℝ := sSup Z
  have hu₀_ge : s₀ ≤ u₀ := le_csSup hZ_bdd hs₀_Z
  have hu₀_le : u₀ ≤ s₁ := csSup_le hZ_ne fun _ hu => hu.1.2
  have hu₀_Icc : u₀ ∈ Icc s₀ s₁ := ⟨hu₀_ge, hu₀_le⟩
  have hHu₀_le : H u₀ ≤ M₀ := by
    by_contra hgt
    push Not at hgt
    have hgap : 0 < H u₀ - M₀ := sub_pos.mpr hgt
    have hcw := Metric.continuousWithinAt_iff.mp (hH_cont u₀ hu₀_Icc) (H u₀ - M₀) hgap
    rcases hcw with ⟨r, hr_pos, hr⟩
    have hu₀_gt_s₀ : s₀ < u₀ := by
      by_contra hle
      have heq : u₀ = s₀ := le_antisymm (not_lt.mp hle) hu₀_ge
      rw [heq] at hgt
      linarith [show H s₀ ≤ M₀ from le_max_left _ _]
    let m : ℝ := max s₀ (u₀ - r / 2)
    have hm_lt : m < u₀ := max_lt hu₀_gt_s₀ (by linarith)
    have hub : ∀ z ∈ Z, z ≤ m := by
      intro z hz
      by_contra hzm
      push Not at hzm
      have hz_le : z ≤ u₀ := le_csSup hZ_bdd hz
      have hdist : dist z u₀ < r := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz_le)]
        have h1 : u₀ - r / 2 < z := lt_of_le_of_lt (le_max_right _ _) hzm
        linarith
      have hHdist := hr hz.1 hdist
      rw [Real.dist_eq] at hHdist
      have h1 := (abs_lt.mp hHdist).1
      linarith [hz.2]
    exact not_le_of_gt hm_lt (csSup_le hZ_ne hub)
  have hu₀_lt_s₁ : u₀ < s₁ := by
    by_contra hge
    have heq : u₀ = s₁ := le_antisymm hu₀_le (not_lt.mp hge)
    rw [heq] at hHu₀_le
    linarith
  -- Clamp `D` to a globally continuous function agreeing with `D` on `[s₀, s₁]`
  let clamp : ℝ → ℝ := fun v => max s₀ (min s₁ v)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_maps : MapsTo clamp univ (Icc s₀ s₁) := by
    intro v _
    exact ⟨le_max_left _ _, max_le hs (min_le_left _ _)⟩
  have hclamp_id : ∀ v ∈ Icc s₀ s₁, clamp v = v := by
    intro v ⟨hv₁, hv₂⟩
    dsimp [clamp]
    rw [min_eq_right hv₂, max_eq_right hv₁]
  let D_ext : ℝ → ℝ := D ∘ clamp
  have hD_ext_cont : Continuous D_ext := hD_cont.comp_continuous hclamp_cont fun v => hclamp_maps (mem_univ v)
  let P : ℝ → ℝ := fun u => ∫ w in u₀..u, D_ext w
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (D_ext u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hD_ext_cont.intervalIntegrable u₀ u)
      (hD_ext_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hD_ext_cont.continuousAt
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun u => (hP_deriv u).continuousAt
  refine ⟨u₀, hu₀_Icc, hHu₀_le, ?_⟩
  have hP_s₁ : P s₁ = ∫ w in u₀..s₁, D w := by
    dsimp [P]
    refine intervalIntegral.integral_congr fun w hw => ?_
    rw [uIcc_of_le (le_of_lt hu₀_lt_s₁)] at hw
    dsimp [D_ext]
    rw [hclamp_id w ⟨hu₀_ge.trans hw.1, hw.2⟩]
  rw [← hP_s₁]
  by_contra hnot
  push Not at hnot
  let ε : ℝ := (H s₁ - H u₀ - P s₁) / (2 * (s₁ - u₀))
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hnot) (by linarith)
  let G : ℝ → ℝ := fun u => H u - H u₀ - P u - ε * (u - u₀)
  have hG_cont : ContinuousOn G (Icc u₀ s₁) := by
    have hH_sub : ContinuousOn H (Icc u₀ s₁) :=
      hH_cont.mono fun w hw => ⟨hu₀_ge.trans hw.1, hw.2⟩
    exact ((hH_sub.sub continuousOn_const).sub hP_cont.continuousOn).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  obtain ⟨u_star, hu_star_mem, hu_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨u₀, le_rfl, le_of_lt hu₀_lt_s₁⟩ hG_cont
  by_cases h_eq : u_star = u₀
  · have hGs₁_le : G s₁ ≤ G u₀ := by
      rw [← h_eq]
      exact hu_star_max ⟨le_of_lt hu₀_lt_s₁, le_rfl⟩
    have hGu₀ : G u₀ = 0 := by simp [G, P]
    rw [hGu₀] at hGs₁_le
    have hcalc : ε * (s₁ - u₀) = (H s₁ - H u₀ - P s₁) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt (sub_pos.mpr hu₀_lt_s₁)]
    dsimp [G] at hGs₁_le
    linarith
  · have hu_star_gt : u₀ < u_star := lt_of_le_of_ne hu_star_mem.1 (Ne.symm h_eq)
    have hu_star_Icc : u_star ∈ Icc s₀ s₁ := ⟨hu₀_ge.trans hu_star_mem.1, hu_star_mem.2⟩
    have hu_star_Ioc : u_star ∈ Ioc s₀ s₁ := ⟨lt_of_le_of_lt hu₀_ge hu_star_gt, hu_star_mem.2⟩
    have hu_star_not_Z : u_star ∉ Z := fun hz => not_le_of_gt hu_star_gt (le_csSup hZ_bdd hz)
    have hHu_star_gt_M₀ : M₀ < H u_star := by
      by_contra hle
      exact hu_star_not_Z ⟨hu_star_Icc, not_lt.mp hle⟩
    have hHu_star_gt_thresh : M_thresh < H u_star :=
      lt_of_le_of_lt (le_max_right _ _) hHu_star_gt_M₀
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hdini u_star hu_star_Ioc hHu_star_gt_thresh (ε / 3) (by positivity)
    have hP_hd : HasDerivAt P (D u_star) u_star := by
      have hd := hP_deriv u_star
      dsimp [D_ext] at hd
      rwa [hclamp_id u_star hu_star_Icc] at hd
    have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hP_hd
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hlim (ε / 3) (by positivity)
    let h : ℝ := min (u_star - u₀) (min δ₁ δ₂) / 2
    have h_min_pos : 0 < min (u_star - u₀) (min δ₁ δ₂) :=
      lt_min (sub_pos.mpr hu_star_gt) (lt_min hδ₁_pos hδ₂_pos)
    have hh_pos : 0 < h := half_pos h_min_pos
    have hh_lt_gap : h < u_star - u₀ :=
      lt_of_lt_of_le (half_lt_self h_min_pos) (min_le_left _ _)
    have hh_lt_δ₁ : h < δ₁ :=
      lt_of_lt_of_le (half_lt_self h_min_pos) ((min_le_right _ _).trans (min_le_left _ _))
    have hh_lt_δ₂ : h < δ₂ :=
      lt_of_lt_of_le (half_lt_self h_min_pos) ((min_le_right _ _).trans (min_le_right _ _))
    have h_dini_step : H u_star - H (u_star - h) ≤ (D u_star + ε / 3) * h :=
      hδ₁ h ⟨hh_pos, hh_lt_δ₁⟩
    have h_P_step : (D u_star - ε / 3) * h < P u_star - P (u_star - h) := by
      have hne : (-h : ℝ) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hh_pos)
      have hdist : dist (-h) 0 < δ₂ := by
        simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt_δ₂
      have h1 := hδ₂ hne hdist
      rw [Real.dist_eq] at h1
      have h2 := (abs_lt.mp h1).1
      rw [smul_eq_mul] at h2
      have hquot : (-h)⁻¹ * (P (u_star + -h) - P u_star) = (P u_star - P (u_star - h)) / h := by
        rw [← sub_eq_add_neg]
        field_simp [ne_of_gt hh_pos]
        ring
      rw [hquot] at h2
      exact (lt_div_iff₀ hh_pos).mp (by linarith : D u_star - ε / 3 < (P u_star - P (u_star - h)) / h)
    have h_prev_mem : u_star - h ∈ Icc u₀ s₁ := ⟨by linarith, by linarith [hu_star_mem.2]⟩
    have hG_le : G (u_star - h) ≤ G u_star := hu_star_max h_prev_mem
    have hG_diff : G u_star - G (u_star - h) =
        (H u_star - H (u_star - h)) - (P u_star - P (u_star - h)) - ε * h := by
      dsimp [G]
      ring
    nlinarith [mul_pos hε_pos hh_pos]

/-- Corollary of `continuousOn_sub_le_integral_of_left_dini_above_threshold` when `0 ≤ D` on
`[s₀, s₁]`: `H s₁ ≤ max (H s₀) M_thresh + ∫ w in s₀..s₁, D w`. -/
theorem continuousOn_le_max_add_integral_of_left_dini_nonneg
    {s₀ s₁ M_thresh : ℝ} (hs : s₀ ≤ s₁) {H D : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Icc s₀ s₁))
    (hD_cont : ContinuousOn D (Icc s₀ s₁))
    (hD_nonneg : ∀ w ∈ Icc s₀ s₁, 0 ≤ D w)
    (hdini : ∀ u ∈ Ioc s₀ s₁, M_thresh < H u →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Ioo (0 : ℝ) δ, H u - H (u - h) ≤ (D u + ε) * h) :
    H s₁ ≤ max (H s₀) M_thresh + ∫ w in s₀..s₁, D w := by
  obtain ⟨u₀, hu₀, hHu₀, hsub⟩ :=
    continuousOn_sub_le_integral_of_left_dini_above_threshold hs hH_cont hD_cont hdini
  have hint₁ : IntervalIntegrable D volume s₀ u₀ :=
    (hD_cont.mono fun w hw => ⟨hw.1, hw.2.trans hu₀.2⟩).intervalIntegrable_of_Icc hu₀.1
  have hint₂ : IntervalIntegrable D volume u₀ s₁ :=
    (hD_cont.mono fun w hw => ⟨hu₀.1.trans hw.1, hw.2⟩).intervalIntegrable_of_Icc hu₀.2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  have hnonneg₁ : 0 ≤ ∫ w in s₀..u₀, D w :=
    intervalIntegral.integral_nonneg hu₀.1 fun w hw => hD_nonneg w ⟨hw.1, hw.2.trans hu₀.2⟩
  linarith

/-! ### 4. Covariant First Variation, Geodesic ODE, Conserved Energy, Orthogonality, and `(7)` -/

/-- Covariant derivative `(D_τ X)^σ = (X^σ)'(τ) + Γ^σ_{μν}(γ(τ)) γ̇^μ(τ) X^ν(τ)` of a vector field
`X : ℝ → Vec4` along a curve `γ : ℝ → Vec4`. -/
def covDerivAlongCurve4 (g : Sym2Field4) (γ X : ℝ → Vec4) (τ : ℝ) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    deriv (fun u => X u σ) τ +
      ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * X τ ν

@[simp]
lemma covDerivAlongCurve4_apply (g : Sym2Field4) (γ X : ℝ → Vec4) (τ : ℝ) (σ : Fin 4) :
    covDerivAlongCurve4 g γ X τ σ =
      deriv (fun u => X u σ) τ +
        ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * X τ ν := rfl

lemma covDerivAlongCurve4_eq_sum_basisVec4 (g : Sym2Field4) (γ X : ℝ → Vec4) (τ : ℝ) :
    covDerivAlongCurve4 g γ X τ =
      ∑ σ : Fin 4,
        (deriv (fun u => X u σ) τ +
          ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * X τ ν) •
        basisVec4 σ := by
  simpa using vec4_eq_sum_basisVec4 (covDerivAlongCurve4 g γ X τ)

lemma metric_symm_entry_on {E : Set Vec4} {g : Sym2Field4}
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E) (μ ν : Fin 4) :
    g x μ ν = g x ν μ := by
  have h := congr_fun (congr_fun (hg_lor x hx).isSymm ν) μ
  simpa [Matrix.transpose_apply] using h

lemma pderiv4_metric_symm_on {E : Set Vec4} (hE : IsOpen E) {g : Sym2Field4}
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E) (ρ μ ν : Fin 4) :
    pderiv4 ρ (fun z => g z μ ν) x = pderiv4 ρ (fun z => g z ν μ) x := by
  have hev : (fun z => g z μ ν) =ᶠ[𝓝 x] (fun z => g z ν μ) := by
    filter_upwards [hE.mem_nhds hx] with z hz
    exact metric_symm_entry_on hg_lor hz μ ν
  unfold pderiv4
  rw [hev.fderiv_eq]

lemma christoffel4_symm_on {E : Set Vec4} (hE : IsOpen E) {g : Sym2Field4}
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E) (σ μ ν : Fin 4) :
    christoffel4 g x σ μ ν = christoffel4 g x σ ν μ := by
  unfold christoffel4
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_metric_symm_on hE hg_lor hx ρ μ ν]
  ring

lemma sum_metric_mul_christoffel4 {E : Set Vec4} {g : Sym2Field4}
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E) (β μ α : Fin 4) :
    ∑ σ : Fin 4, g x β σ * christoffel4 g x σ μ α =
      (1 / 2 : ℝ) *
        (pderiv4 μ (fun z => g z α β) x +
         pderiv4 α (fun z => g z μ β) x -
         pderiv4 β (fun z => g z μ α) x) := by
  unfold christoffel4
  have hu : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor x hx).det_neg)
  have hinv : g x * (g x)⁻¹ = 1 := Matrix.mul_nonsing_inv (g x) hu
  trans (1 / 2 : ℝ) * ∑ ρ : Fin 4, (∑ σ : Fin 4, g x β σ * (g x)⁻¹ σ ρ) *
      (pderiv4 μ (fun z => g z α ρ) x +
       pderiv4 α (fun z => g z μ ρ) x -
       pderiv4 ρ (fun z => g z μ α) x)
  · simp only [Fin.sum_univ_four]
    ring
  · have hrow : ∀ ρ : Fin 4, (∑ σ : Fin 4, g x β σ * (g x)⁻¹ σ ρ) = if β = ρ then 1 else 0 := by
      intro ρ
      have h := congr_fun (congr_fun hinv β) ρ
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hrow]
    simp

/-- Levi-Civita metric compatibility along a differentiable curve `γ : ℝ → Vec4` in `E`:
`(d/dτ) [g_{γ(τ)}(X(τ), Y(τ))] = g_{γ(τ)}(D_τ X, Y) + g_{γ(τ)}(X, D_τ Y)`. -/
theorem hasDerivAt_bilinForm4_along_curve {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {γ X Y : ℝ → Vec4} {τ : ℝ} (hγE : γ τ ∈ E)
    (hγ : DifferentiableAt ℝ γ τ)
    (hX : DifferentiableAt ℝ X τ)
    (hY : DifferentiableAt ℝ Y τ) :
    HasDerivAt (fun u => bilinForm4 (g (γ u)) (X u) (Y u))
      (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ X τ) (Y τ) +
       bilinForm4 (g (γ τ)) (X τ) (covDerivAlongCurve4 g γ Y τ)) τ := by
  have hX_coord : ∀ α : Fin 4, HasDerivAt (fun u => X u α) (deriv (fun u => X u α) τ) τ := by
    intro α
    rw [deriv_coord_vec4 hX α]
    exact (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hX.hasDerivAt
  have hY_coord : ∀ β : Fin 4, HasDerivAt (fun u => Y u β) (deriv (fun u => Y u β) τ) τ := by
    intro β
    rw [deriv_coord_vec4 hY β]
    exact (EuclideanSpace.proj β : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hY.hasDerivAt
  have hg_coord : ∀ α β : Fin 4, HasDerivAt (fun u => g (γ u) α β)
      (dirDeriv4 (fun z => g z α β) (γ τ) (deriv γ τ)) τ :=
    fun α β => temporal_hasDerivAt_along_curve hE (hg_sm α β) hγE hγ
  have hraw : HasDerivAt (fun u => bilinForm4 (g (γ u)) (X u) (Y u))
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((dirDeriv4 (fun z => g z α β) (γ τ) (deriv γ τ) * X τ α +
          g (γ τ) α β * deriv (fun u => X u α) τ) * Y τ β +
         (g (γ τ) α β * X τ α) * deriv (fun u => Y u β) τ)) τ := by
    unfold bilinForm4
    have h1 := HasDerivAt.sum (u := Finset.univ) fun α _ =>
      HasDerivAt.sum (u := Finset.univ) fun β _ =>
        ((hg_coord α β).mul (hX_coord α)).mul (hY_coord β)
    have hfn : (∑ α : Fin 4, ∑ β : Fin 4,
        ((fun u => g (γ u) α β) * fun u => X u α) * fun u => Y u β) =
        (fun u => ∑ α : Fin 4, ∑ β : Fin 4, g (γ u) α β * X u α * Y u β) := by
      funext u
      simp [Finset.sum_apply]
    rw [hfn] at h1
    exact h1
  convert hraw using 1
  unfold bilinForm4 dirDeriv4
  simp_rw [covDerivAlongCurve4_apply]
  -- Pull `∑ σ g_{σβ} Γ^σ_{μα}` and `∑ σ g_{ασ} Γ^σ_{μβ}` into metric partials
  have hterm1 :
      (∑ σ : Fin 4, ∑ β : Fin 4,
        g (γ τ) σ β *
          (deriv (fun u => X u σ) τ +
            ∑ μ : Fin 4, ∑ α : Fin 4, christoffel4 g (γ τ) σ μ α * deriv γ τ μ * X τ α) *
          Y τ β) =
      (∑ α : Fin 4, ∑ β : Fin 4, g (γ τ) α β * deriv (fun u => X u α) τ * Y τ β) +
      (∑ β : Fin 4, ∑ μ : Fin 4, ∑ α : Fin 4,
        (∑ σ : Fin 4, g (γ τ) β σ * christoffel4 g (γ τ) σ μ α) *
          deriv γ τ μ * X τ α * Y τ β) := by
    have hsym : ∀ σ β : Fin 4, g (γ τ) σ β = g (γ τ) β σ :=
      fun σ β => metric_symm_entry_on hg_lor hγE σ β
    simp only [Fin.sum_univ_four, hsym]
    ring
  have hterm2 :
      (∑ α : Fin 4, ∑ σ : Fin 4,
        g (γ τ) α σ * X τ α *
          (deriv (fun u => Y u σ) τ +
            ∑ μ : Fin 4, ∑ β : Fin 4, christoffel4 g (γ τ) σ μ β * deriv γ τ μ * Y τ β)) =
      (∑ α : Fin 4, ∑ β : Fin 4, g (γ τ) α β * X τ α * deriv (fun u => Y u β) τ) +
      (∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4,
        (∑ σ : Fin 4, g (γ τ) α σ * christoffel4 g (γ τ) σ μ β) *
          deriv γ τ μ * X τ α * Y τ β) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hterm1, hterm2]
  simp_rw [sum_metric_mul_christoffel4 hg_lor hγE]
  have hpsym : ∀ ρ α β : Fin 4,
      pderiv4 ρ (fun z => g z β α) (γ τ) = pderiv4 ρ (fun z => g z α β) (γ τ) :=
    fun ρ α β => pderiv4_metric_symm_on hE hg_lor hγE ρ β α
  simp only [Fin.sum_univ_four, hpsym]
  ring

/-! #### Two-parameter surface calculus and parametric interval integral differentiation -/

/-- Variation vector field `(∂_ε Φ)(ε, τ)` along a 2-parameter surface `Φ : ℝ × ℝ → Vec4`. -/
def partialEps4 (Φ : ℝ × ℝ → Vec4) (ε τ : ℝ) : Vec4 :=
  deriv (fun e => Φ (e, τ)) ε

/-- Curve velocity `(∂_τ Φ)(ε, τ)` along a 2-parameter surface `Φ : ℝ × ℝ → Vec4`. -/
def partialTau4 (Φ : ℝ × ℝ → Vec4) (ε τ : ℝ) : Vec4 :=
  deriv (fun u => Φ (ε, u)) τ

lemma hasDerivAt_prod_fst {E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    {F : ℝ × ℝ → E_sp} {ε τ : ℝ} (hF : DifferentiableAt ℝ F (ε, τ)) :
    HasDerivAt (fun e => F (e, τ)) (fderiv ℝ F (ε, τ) (1, 0)) ε :=
  hF.hasFDerivAt.comp_hasDerivAt ε ((hasDerivAt_id ε).prodMk (hasDerivAt_const ε τ))

lemma hasDerivAt_prod_snd {E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    {F : ℝ × ℝ → E_sp} {ε τ : ℝ} (hF : DifferentiableAt ℝ F (ε, τ)) :
    HasDerivAt (fun u => F (ε, u)) (fderiv ℝ F (ε, τ) (0, 1)) τ :=
  hF.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ ε).prodMk (hasDerivAt_id τ))

lemma partialEps4_eq_fderiv {Φ : ℝ × ℝ → Vec4} {ε τ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (ε, τ)) :
    partialEps4 Φ ε τ = fderiv ℝ Φ (ε, τ) (1, 0) :=
  (hasDerivAt_prod_fst hΦ).deriv

lemma partialTau4_eq_fderiv {Φ : ℝ × ℝ → Vec4} {ε τ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ (ε, τ)) :
    partialTau4 Φ ε τ = fderiv ℝ Φ (ε, τ) (0, 1) :=
  (hasDerivAt_prod_snd hΦ).deriv

lemma contDiffOn_partialEps4 {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → Vec4} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialEps4 Φ z.1 z.2) U := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => fderiv ℝ Φ z (1, 0)) U :=
    (ContinuousLinearMap.apply ℝ Vec4 ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hΦ.fderiv_of_isOpen hU (by simp))
  refine hf.congr fun z hz => ?_
  exact partialEps4_eq_fderiv (((hΦ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt
    one_ne_zero)

lemma contDiffOn_partialTau4 {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → Vec4} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2) U := by
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => fderiv ℝ Φ z (0, 1)) U :=
    (ContinuousLinearMap.apply ℝ Vec4 ((0 : ℝ), (1 : ℝ))).contDiff.comp_contDiffOn
      (hΦ.fderiv_of_isOpen hU (by simp))
  refine hf.congr fun z hz => ?_
  exact partialTau4_eq_fderiv (((hΦ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt
    one_ne_zero)

/-- Schwarz mixed-partial symmetry `∂_ε ∂_τ F = ∂_τ ∂_ε F` on open `U ⊆ ℝ × ℝ` for any normed
target space `E_sp` (`ℝ` or `Vec4`). -/
lemma mixed_partial_symm_at {E_sp : Type*} [NormedAddCommGroup E_sp] [NormedSpace ℝ E_sp]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → E_sp}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {ε τ : ℝ} (hz : (ε, τ) ∈ U) :
    deriv (fun e => deriv (fun u => F (e, u)) τ) ε =
      deriv (fun u => deriv (fun e => F (e, u)) ε) τ := by
  have hFd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by simp)
  have hFd_diff : DifferentiableAt ℝ (fderiv ℝ F) (ε, τ) :=
    ((hFd.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
  let evalY : ((ℝ × ℝ) →L[ℝ] E_sp) →L[ℝ] E_sp := ContinuousLinearMap.apply ℝ E_sp (0, 1)
  let evalX : ((ℝ × ℝ) →L[ℝ] E_sp) →L[ℝ] E_sp := ContinuousLinearMap.apply ℝ E_sp (1, 0)
  have hev1 : (fun e => deriv (fun u => F (e, u)) τ) =ᶠ[𝓝 ε]
      (fun e => evalY (fderiv ℝ F (e, τ))) := by
    have hpre : (fun e : ℝ => (e, τ)) ⁻¹' U ∈ 𝓝 ε :=
      ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with e he
    have hd : DifferentiableAt ℝ F (e, τ) :=
      ((hF.contDiffAt (hU.mem_nhds he)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hasDerivAt_prod_snd hd).deriv
  have hev2 : (fun u => deriv (fun e => F (e, u)) ε) =ᶠ[𝓝 τ]
      (fun u => evalX (fderiv ℝ F (ε, u))) := by
    have hpre : (fun u : ℝ => (ε, u)) ⁻¹' U ∈ 𝓝 τ :=
      ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with u hu
    have hd : DifferentiableAt ℝ F (ε, u) :=
      ((hF.contDiffAt (hU.mem_nhds hu)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hasDerivAt_prod_fst hd).deriv
  have hslice_e : HasDerivAt (fun e : ℝ => (e, τ)) ((1 : ℝ), (0 : ℝ)) ε :=
    (hasDerivAt_id ε).prodMk (hasDerivAt_const ε τ)
  have hslice_u : HasDerivAt (fun u : ℝ => (ε, u)) ((0 : ℝ), (1 : ℝ)) τ :=
    (hasDerivAt_const τ ε).prodMk (hasDerivAt_id τ)
  have hgY : HasFDerivAt (fun z => evalY (fderiv ℝ F z))
      (evalY.comp (fderiv ℝ (fderiv ℝ F) (ε, τ))) (ε, τ) :=
    evalY.hasFDerivAt.comp (ε, τ) hFd_diff.hasFDerivAt
  have hgX : HasFDerivAt (fun z => evalX (fderiv ℝ F z))
      (evalX.comp (fderiv ℝ (fderiv ℝ F) (ε, τ))) (ε, τ) :=
    evalX.hasFDerivAt.comp (ε, τ) hFd_diff.hasFDerivAt
  have hd1 := hgY.comp_hasDerivAt ε hslice_e
  have hd2 := hgX.comp_hasDerivAt τ hslice_u
  change HasDerivAt (fun e => evalY (fderiv ℝ F (e, τ)))
    ((fderiv ℝ (fderiv ℝ F) (ε, τ) (1, 0)) (0, 1)) ε at hd1
  change HasDerivAt (fun u => evalX (fderiv ℝ F (ε, u)))
    ((fderiv ℝ (fderiv ℝ F) (ε, τ) (0, 1)) (1, 0)) τ at hd2
  rw [hev1.deriv_eq, hd1.deriv, hev2.deriv_eq, hd2.deriv]
  exact (hF.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- Differentiation under the interval integral sign for `C^∞` integrands on an open rectangle
`(-ε₀, ε₀) × (a - δ, b + δ)` (`a ≤ b`). -/
theorem hasDerivAt_intervalIntegral_of_contDiffOn
    {a b ε₀ δ : ℝ} (hab : a ≤ b) (_hε₀ : 0 < ε₀) (hδ : 0 < δ)
    {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (a - δ) (b + δ)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo (-ε₀) ε₀) :
    HasDerivAt (fun e => ∫ τ in a..b, F (e, τ))
      (∫ τ in a..b, deriv (fun e => F (e, τ)) ε) ε := by
  let U : Set (ℝ × ℝ) := Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (a - δ) (b + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let F_e : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (1, 0)
  have hFe_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F_e U :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hF.fderiv_of_isOpen hU_open (by simp))
  have hFe_eq : ∀ z ∈ U, deriv (fun e => F (e, z.2)) z.1 = F_e z := by
    intro z hz
    have hd : DifferentiableAt ℝ F z :=
      ((hF.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hasDerivAt_prod_fst hd).deriv
  have hIcc_sub : Icc a b ⊆ Set.Ioo (a - δ) (b + δ) :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcongr_rhs : (∫ τ in a..b, deriv (fun e => F (e, τ)) ε) =
      ∫ τ in a..b, F_e (ε, τ) := by
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hab] at hτ
    exact hFe_eq (ε, τ) ⟨hε, hIcc_sub hτ⟩
  rw [hcongr_rhs, hasDerivAt_iff_tendsto]
  let r : ℝ := min (ε - -ε₀) (ε₀ - ε) / 2
  have hr_pos : 0 < r := half_pos (lt_min (sub_pos.mpr hε.1) (sub_pos.mpr hε.2))
  have hIcc_r : Icc (ε - r) (ε + r) ⊆ Set.Ioo (-ε₀) ε₀ := by
    intro e ⟨he₁, he₂⟩
    have hr1 : r < ε - -ε₀ :=
      lt_of_lt_of_le (half_lt_self (lt_min (sub_pos.mpr hε.1) (sub_pos.mpr hε.2))) (min_le_left _ _)
    have hr2 : r < ε₀ - ε :=
      lt_of_lt_of_le (half_lt_self (lt_min (sub_pos.mpr hε.1) (sub_pos.mpr hε.2))) (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  let K : Set (ℝ × ℝ) := Icc (ε - r) (ε + r) ×ˢ Icc a b
  have hK_sub : K ⊆ U := Set.prod_mono hIcc_r hIcc_sub
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have huc := hK_cpt.uniformContinuousOn_of_continuous (hFe_smooth.continuousOn.mono hK_sub)
  rw [Metric.tendsto_nhds_nhds]
  intro η hη
  let η₁ : ℝ := η / (b - a + 1)
  have hba_pos : 0 < b - a + 1 := by linarith
  have hη₁_pos : 0 < η₁ := div_pos hη hba_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc η₁ hη₁_pos
  refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun e' he' => ?_⟩
  by_cases heq : e' = ε
  · subst heq
    simpa using hη
  have hdist_r : |e' - ε| < r :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using he') (min_le_left _ _)
  have hdist_δ₁ : |e' - ε| < δ₁ :=
    lt_of_lt_of_le (by simpa [Real.dist_eq] using he') (min_le_right _ _)
  have he'_Icc : e' ∈ Icc (ε - r) (ε + r) := by
    rcases abs_lt.mp hdist_r with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hε_Icc : ε ∈ Icc (ε - r) (ε + r) := ⟨by linarith, by linarith⟩
  have hpt_bound : ∀ τ ∈ Icc a b,
      ‖F (e', τ) - F (ε, τ) - (e' - ε) * F_e (ε, τ)‖ ≤ η₁ * ‖e' - ε‖ := by
    intro τ hτ
    let φ : ℝ → ℝ := fun s => F (s, τ) - s * F_e (ε, τ)
    have hseg : uIcc ε e' ⊆ Icc (ε - r) (ε + r) :=
      uIcc_subset_Icc ⟨hε_Icc.1, hε_Icc.2⟩ ⟨he'_Icc.1, he'_Icc.2⟩
    have hφ_deriv : ∀ s ∈ uIcc ε e',
        HasDerivAt φ (F_e (s, τ) - F_e (ε, τ)) s := by
      intro s hs
      have hsU : (s, τ) ∈ U := hK_sub ⟨hseg hs, hτ⟩
      have hdF : DifferentiableAt ℝ F (s, τ) :=
        ((hF.contDiffAt (hU_open.mem_nhds hsU)).of_le (by simp)).differentiableAt one_ne_zero
      have h1 := hasDerivAt_prod_fst hdF
      have h2 : HasDerivAt (fun w : ℝ => w * F_e (ε, τ)) (1 * F_e (ε, τ)) s :=
        (hasDerivAt_id s).mul_const (F_e (ε, τ))
      rw [one_mul] at h2
      exact h1.sub h2
    have hφ_norm : ∀ s ∈ uIcc ε e', ‖F_e (s, τ) - F_e (ε, τ)‖ ≤ η₁ := by
      intro s hs
      have hsK : (s, τ) ∈ K := ⟨hseg hs, hτ⟩
      have hεK : (ε, τ) ∈ K := ⟨hε_Icc, hτ⟩
      have hds : |s - ε| ≤ |e' - ε| := by
        rcases le_total ε e' with hle | hle
        · rw [uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hs.2]
        · rw [uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hs.1]
      have hd_prod : dist (s, τ) (ε, τ) < δ₁ := by
        have : dist (s, τ) (ε, τ) = |s - ε| := by simp [Prod.dist_eq, Real.dist_eq]
        rw [this]
        exact lt_of_le_of_lt hds hdist_δ₁
      exact le_of_lt (by simpa [Real.dist_eq] using hδ₁ (s, τ) hsK (ε, τ) hεK hd_prod)
    have hφ_int : IntervalIntegrable (fun s => F_e (s, τ) - F_e (ε, τ)) volume ε e' := by
      have hcont_s : ContinuousOn (fun s => F_e (s, τ) - F_e (ε, τ)) (uIcc ε e') := by
        have hc1 : ContinuousOn (fun s => F_e (s, τ)) (uIcc ε e') :=
          (hFe_smooth.continuousOn.mono hK_sub).comp
            (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hseg hs, hτ⟩
        exact hc1.sub continuousOn_const
      exact hcont_s.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ_int
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := e') (C := η₁)
      fun s hs => hφ_norm s (uIoc_subset_uIcc hs)
    rw [hftc] at hle
    have hφ_diff : φ e' - φ ε = F (e', τ) - F (ε, τ) - (e' - ε) * F_e (ε, τ) := by
      dsimp [φ]
      ring
    rw [hφ_diff] at hle
    simpa [Real.norm_eq_abs] using hle
  -- Integrate the pointwise bound across `τ ∈ a..b`
  have hint_e' : IntervalIntegrable (fun τ => F (e', τ)) volume a b := by
    have hc : ContinuousOn (fun τ => F (e', τ)) (Icc a b) :=
      (hF.continuousOn.mono hK_sub).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨he'_Icc, hτ⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hint_ε : IntervalIntegrable (fun τ => F (ε, τ)) volume a b := by
    have hc : ContinuousOn (fun τ => F (ε, τ)) (Icc a b) :=
      (hF.continuousOn.mono hK_sub).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hε_Icc, hτ⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hint_Fe : IntervalIntegrable (fun τ => F_e (ε, τ)) volume a b := by
    have hc : ContinuousOn (fun τ => F_e (ε, τ)) (Icc a b) :=
      (hFe_smooth.continuousOn.mono hK_sub).comp
        (continuousOn_const.prodMk continuousOn_id) fun τ hτ => ⟨hε_Icc, hτ⟩
    exact hc.intervalIntegrable_of_Icc hab
  have hlin : (∫ τ in a..b, F (e', τ)) - (∫ τ in a..b, F (ε, τ)) -
      (e' - ε) • (∫ τ in a..b, F_e (ε, τ)) =
      ∫ τ in a..b, (F (e', τ) - F (ε, τ) - (e' - ε) * F_e (ε, τ)) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_e' hint_ε,
      ← intervalIntegral.integral_sub (hint_e'.sub hint_ε) (hint_Fe.const_mul (e' - ε))]
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := η₁ * ‖e' - ε‖) fun τ hτ => by
      have hτ_Icc : τ ∈ Icc a b := by
        have := uIoc_subset_uIcc hτ
        rwa [uIcc_of_le hab] at this
      exact hpt_bound τ hτ_Icc
  rw [← hlin, abs_of_nonneg (sub_nonneg.mpr hab)] at hint_bound
  have hpos_e : 0 < ‖e' - ε‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hquot_le : ‖e' - ε‖⁻¹ *
      ‖(∫ τ in a..b, F (e', τ)) - (∫ τ in a..b, F (ε, τ)) -
        (e' - ε) • (∫ τ in a..b, F_e (ε, τ))‖ ≤ η₁ * (b - a) := by
    have hmul := mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (le_of_lt hpos_e))
    have hrhs : ‖e' - ε‖⁻¹ * (η₁ * ‖e' - ε‖ * (b - a)) = η₁ * (b - a) := by
      field_simp [ne_of_gt hpos_e]
    rwa [hrhs] at hmul
  have hstrict : η₁ * (b - a) < η := by
    dsimp [η₁]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hba_pos]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  exact lt_of_le_of_lt hquot_le hstrict

/-! #### Smoothness of `(g x)⁻¹`, `christoffel4`, and variation tube persistence -/

lemma contDiffOn_matrix_det4 {E : Set Vec4}
    {M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x μ ν) E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) E := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul ?_
  have hprod : ∀ (s : Finset (Fin 4)),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∏ i ∈ s, M x (σ i) i) E := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using (contDiffOn_const (c := (1 : ℝ)))
    | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

lemma contDiffOn_metric_inv_entry {E : Set Vec4}
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E) (σ ρ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ σ ρ) E := by
  have hdet_ne : ∀ x ∈ E, (g x).det ≠ 0 := fun x hx => ne_of_lt (hg_lor x hx).det_neg
  have hadj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x).adjugate σ ρ) E := by
    have heq : (fun x => (g x).adjugate σ ρ) =
        fun x => (Matrix.updateRow (g x) ρ (Pi.single σ 1)).det := by
      funext x
      rw [Matrix.adjugate_apply]
    rw [heq]
    refine contDiffOn_matrix_det4 fun μ ν => ?_
    by_cases hμ : μ = ρ
    · subst hμ
      have hconst : (fun x : Vec4 => Matrix.updateRow (g x) μ (Pi.single σ 1) μ ν) =
          fun _ => (Pi.single σ (1 : ℝ) : Fin 4 → ℝ) ν := by
        funext x
        simp [Matrix.updateRow_self]
      rw [hconst]
      exact contDiffOn_const
    · have hentry : (fun x : Vec4 => Matrix.updateRow (g x) ρ (Pi.single σ 1) μ ν) =
          fun x => g x μ ν := by
        funext x
        simp [Matrix.updateRow_ne hμ]
      rw [hentry]
      exact hg_sm μ ν
  have hinv_eq : ∀ x ∈ E, (g x)⁻¹ σ ρ = (g x).adjugate σ ρ / (g x).det := by
    intro x hx
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
  exact (hadj.div (contDiffOn_matrix_det4 hg_sm) hdet_ne).congr hinv_eq

lemma contDiffOn_pderiv4 {E : Set Vec4} (hE : IsOpen E)
    {f : Vec4 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f E) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ f) E :=
  (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hE (by simp))

lemma contDiffOn_christoffel4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E) (σ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g x σ μ ν) E := by
  unfold christoffel4
  refine contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => ?_)
  exact (contDiffOn_metric_inv_entry hg_sm hg_lor σ ρ).mul
    (((contDiffOn_pderiv4 hE (hg_sm ν ρ) μ).add (contDiffOn_pderiv4 hE (hg_sm μ ρ) ν)).sub
      (contDiffOn_pderiv4 hE (hg_sm μ ν) ρ))

/-- Covariant derivative `D_τ Z` along the `τ`-curves of a surface `Φ : ℝ × ℝ → Vec4`. -/
def covDerivTau4 (g : Sym2Field4) (Φ Z : ℝ × ℝ → Vec4) (ε τ : ℝ) : Vec4 :=
  covDerivAlongCurve4 g (fun u => Φ (ε, u)) (fun u => Z (ε, u)) τ

/-- Covariant derivative `D_ε Z` along the `ε`-curves of a surface `Φ : ℝ × ℝ → Vec4`. -/
def covDerivEps4 (g : Sym2Field4) (Φ Z : ℝ × ℝ → Vec4) (ε τ : ℝ) : Vec4 :=
  covDerivAlongCurve4 g (fun e => Φ (e, τ)) (fun e => Z (e, τ)) ε

/-- Surface torsion-freeness `D_ε (∂_τ Φ) = D_τ (∂_ε Φ)` for the Levi-Civita connection along any
smooth 2-parameter surface `Φ : ℝ × ℝ → Vec4` in `E`. -/
theorem covDerivEps4_partialTau_eq_covDerivTau4_partialEps
    {E : Set Vec4} (hE : IsOpen E) {g : Sym2Field4} (hg_lor : IsLorentzianMetric4 g E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    {ε τ : ℝ} (hz : (ε, τ) ∈ U) (hΦE : Φ (ε, τ) ∈ E) :
    covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) ε τ =
      covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) ε τ := by
  ext σ
  simp only [covDerivEps4, covDerivTau4, covDerivAlongCurve4_apply]
  have hev_tau : (fun e => partialTau4 Φ e τ σ) =ᶠ[𝓝 ε]
      (fun e => deriv (fun u => Φ (e, u) σ) τ) := by
    have hpre : (fun e : ℝ => (e, τ)) ⁻¹' U ∈ 𝓝 ε :=
      ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with e he
    have hd_u : DifferentiableAt ℝ (fun u => Φ (e, u)) τ := by
      have hdΦ : DifferentiableAt ℝ Φ (e, τ) :=
        ((hΦ.contDiffAt (hU.mem_nhds he)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_snd hdΦ).differentiableAt
    exact (deriv_coord_vec4 hd_u σ).symm
  have hev_eps : (fun u => partialEps4 Φ ε u σ) =ᶠ[𝓝 τ]
      (fun u => deriv (fun e => Φ (e, u) σ) ε) := by
    have hpre : (fun u : ℝ => (ε, u)) ⁻¹' U ∈ 𝓝 τ :=
      ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
    filter_upwards [hpre] with u hu
    have hd_e : DifferentiableAt ℝ (fun e => Φ (e, u)) ε := by
      have hdΦ : DifferentiableAt ℝ Φ (ε, u) :=
        ((hΦ.contDiffAt (hU.mem_nhds hu)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_fst hdΦ).differentiableAt
    exact (deriv_coord_vec4 hd_e σ).symm
  rw [hev_tau.deriv_eq, hev_eps.deriv_eq]
  have hΦσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => Φ w σ) U :=
    (contDiff_vec4_coord σ).comp_contDiffOn hΦ
  rw [mixed_partial_symm_at hU hΦσ hz]
  congr 1
  change ∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 g (Φ (ε, τ)) σ μ ν * partialEps4 Φ ε τ μ * partialTau4 Φ ε τ ν =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel4 g (Φ (ε, τ)) σ μ ν * partialTau4 Φ ε τ μ * partialEps4 Φ ε τ ν
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [christoffel4_symm_on hE hg_lor hΦE σ μ ν]
  ring

/-- Persistence of open domain membership and future-timelikeness across an open variation tube
`(-ε₀, ε₀) × (a - δ₁, b + δ₁)` around `{0} × [0, L]`. -/
theorem exists_timelike_variation_tube4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    {L δ ε₁ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε₁ : 0 < ε₁)
    {Φ : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₁) ε₁ ×ˢ Set.Ioo (-δ) (L + δ)))
    (h0E : ∀ τ ∈ Icc 0 L, Φ (0, τ) ∈ E)
    (h0tl : ∀ τ ∈ Icc 0 L, quadForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ) < 0)
    (h0fut : ∀ τ ∈ Icc 0 L, 0 < dirDeriv4 ϑ (Φ (0, τ)) (partialTau4 Φ 0 τ)) :
    ∃ (ε₀ δ₀ : ℝ), 0 < ε₀ ∧ ε₀ < ε₁ ∧ 0 < δ₀ ∧ δ₀ < δ ∧
      ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ τ ∈ Set.Ioo (-δ₀) (L + δ₀),
        Φ (ε, τ) ∈ E ∧
        quadForm4 (g (Φ (ε, τ))) (partialTau4 Φ ε τ) < 0 ∧
        0 < dirDeriv4 ϑ (Φ (ε, τ)) (partialTau4 Φ ε τ) := by
  let U : Set (ℝ × ℝ) := Set.Ioo (-ε₁) ε₁ ×ˢ Set.Ioo (-δ) (L + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hpT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2) U :=
    contDiffOn_partialTau4 hU_open hΦ
  let W : Set (ℝ × ℝ) :=
    {z ∈ U | Φ z ∈ E ∧
      quadForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2) < 0 ∧
      0 < dirDeriv4 ϑ (Φ z) (partialTau4 Φ z.1 z.2)}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzE, hz_tl, hz_fut⟩
    have hΦ_ca : ContinuousAt Φ z := (hΦ.contDiffAt (hU_open.mem_nhds hzU)).continuousAt
    have hpT_ca : ContinuousAt (fun w : ℝ × ℝ => partialTau4 Φ w.1 w.2) z :=
      (hpT_sm.contDiffAt (hU_open.mem_nhds hzU)).continuousAt
    have hE_nhds : Φ ⁻¹' E ∈ 𝓝 z := hΦ_ca.preimage_mem_nhds (hE.mem_nhds hzE)
    have hq_ca : ContinuousAt (fun w : ℝ × ℝ => quadForm4 (g (Φ w)) (partialTau4 Φ w.1 w.2)) z := by
      unfold quadForm4 bilinForm4
      change Tendsto _ (𝓝 z) (𝓝 _)
      refine tendsto_finsetSum univ fun μ _ => tendsto_finsetSum univ fun ν _ => ?_
      have hg_ca : ContinuousAt (fun w : ℝ × ℝ => g (Φ w) μ ν) z :=
        ((hg_sm μ ν).contDiffAt (hE.mem_nhds hzE)).continuousAt.comp hΦ_ca
      have hu_ca : ∀ α : Fin 4, ContinuousAt (fun w : ℝ × ℝ => partialTau4 Φ w.1 w.2 α) z :=
        fun α => (EuclideanSpace.proj α : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hpT_ca
      exact (hg_ca.mul (hu_ca μ)).mul (hu_ca ν)
    have hd_ca : ContinuousAt (fun w : ℝ × ℝ => dirDeriv4 ϑ (Φ w) (partialTau4 Φ w.1 w.2)) z := by
      unfold dirDeriv4
      change Tendsto _ (𝓝 z) (𝓝 _)
      refine tendsto_finsetSum univ fun μ _ => ?_
      have hp_ca : ContinuousAt (fun w : ℝ × ℝ => pderiv4 μ ϑ (Φ w)) z :=
        ((contDiffOn_pderiv4 hE hϑ_sm μ).contDiffAt (hE.mem_nhds hzE)).continuousAt.comp hΦ_ca
      have hu_ca : ContinuousAt (fun w : ℝ × ℝ => partialTau4 Φ w.1 w.2 μ) z :=
        (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.continuousAt.comp hpT_ca
      exact hu_ca.mul hp_ca
    filter_upwards [hU_open.mem_nhds hzU, hE_nhds,
      hq_ca.preimage_mem_nhds (isOpen_lt continuous_id continuous_const |>.mem_nhds hz_tl),
      hd_ca.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hz_fut)]
      with w hwU hwE hwq hwd
    exact ⟨hwU, hwE, hwq, hwd⟩
  have h0_in_W : ∀ τ ∈ Icc 0 L, ((0 : ℝ), τ) ∈ W := by
    intro τ hτ
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩,
      h0E τ hτ, h0tl τ hτ, h0fut τ hτ⟩
  -- Finite open ball cover of `Icc 0 L`
  have hrad : ∀ τ : ℝ, ∃ r : ℝ, 0 < r ∧ (τ ∈ Icc 0 L → Metric.ball ((0 : ℝ), τ) r ⊆ W) := by
    intro τ
    by_cases hτ : τ ∈ Icc 0 L
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open (0, τ) (h0_in_W τ hτ)
      exact ⟨r, hr_pos, fun _ => hr_sub⟩
    · exact ⟨1, one_pos, fun h => False.elim (hτ h)⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨F_cov, hF_sub, hF_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun τ => Metric.ball τ (rad τ / 2))
    (fun τ _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos (hrad_pos τ))))
  -- Fold positive radii across `F_cov` to get a uniform positive tube thickness `ρ`
  have hex_pos : ∃ ρ : ℝ, 0 < ρ ∧ ρ < min (ε₁ / 2) (δ / 2) ∧
      ∀ τ ∈ F_cov, ρ ≤ rad τ / 2 := by
    let ρ₀ : ℝ := min (ε₁ / 2) (δ / 2) / 2
    have hρ₀_pos : 0 < ρ₀ := half_pos (lt_min (half_pos hε₁) (half_pos hδ))
    have hρ₀_lt : ρ₀ < min (ε₁ / 2) (δ / 2) := half_lt_self (lt_min (half_pos hε₁) (half_pos hδ))
    let ρ : ℝ := F_cov.fold min ρ₀ (fun τ => rad τ / 2)
    have hfold_pos : ∀ (S_f : Finset ℝ), 0 < S_f.fold min ρ₀ (fun τ => rad τ / 2) := by
      intro S_f
      induction S_f using Finset.cons_induction with
      | empty => simpa using hρ₀_pos
      | cons a s ha ih =>
        rw [Finset.fold_cons]
        exact lt_min (half_pos (hrad_pos a)) ih
    have hfold_le_init : ∀ (S_f : Finset ℝ), S_f.fold min ρ₀ (fun τ => rad τ / 2) ≤ ρ₀ := by
      intro S_f
      induction S_f using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.fold_cons]
        exact (min_le_right _ _).trans ih
    have hfold_le_mem : ∀ (S_f : Finset ℝ), ∀ τ ∈ S_f,
        S_f.fold min ρ₀ (fun τ => rad τ / 2) ≤ rad τ / 2 := by
      intro S_f
      induction S_f using Finset.cons_induction with
      | empty => intro τ hτ; simp at hτ
      | cons a s ha ih =>
        intro τ hτ
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hτ with rfl | hτs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih τ hτs)
    exact ⟨ρ, hfold_pos F_cov, lt_of_le_of_lt (hfold_le_init F_cov) hρ₀_lt, hfold_le_mem F_cov⟩
  obtain ⟨ρ, hρ_pos, hρ_lt_min, hρ_le_F⟩ := hex_pos
  have hρ_lt_ε₁ : ρ < ε₁ :=
    lt_of_lt_of_le (lt_of_lt_of_le hρ_lt_min (min_le_left _ _)) (le_of_lt (half_lt_self hε₁))
  have hρ_lt_δ : ρ < δ :=
    lt_of_lt_of_le (lt_of_lt_of_le hρ_lt_min (min_le_right _ _)) (le_of_lt (half_lt_self hδ))
  refine ⟨ρ, ρ, hρ_pos, hρ_lt_ε₁, hρ_pos, hρ_lt_δ, fun ε hε τ hτ => ?_⟩
  -- Clamp `τ ∈ (-ρ, L + ρ)` to `τ_c ∈ [0, L]`, at distance `< ρ`
  let τ_c : ℝ := max 0 (min L τ)
  have hτ_c_Icc : τ_c ∈ Icc 0 L := ⟨le_max_left _ _, max_le (le_of_lt hL) (min_le_left _ _)⟩
  have hτ_dist : |τ - τ_c| < ρ := by
    by_cases h1 : τ < 0
    · have htc : τ_c = 0 := by
        dsimp [τ_c]
        rw [min_eq_right (le_of_lt (h1.trans hL)), max_eq_left (le_of_lt h1)]
      rw [htc, sub_zero, abs_of_neg h1]
      linarith [hτ.1]
    · push Not at h1
      by_cases h2 : L < τ
      · have htc : τ_c = L := by
          dsimp [τ_c]
          rw [min_eq_left (le_of_lt h2), max_eq_right (le_of_lt hL)]
        rw [htc, abs_of_pos (sub_pos.mpr h2)]
        linarith [hτ.2]
      · push Not at h2
        have htc : τ_c = τ := by
          dsimp [τ_c]
          rw [min_eq_right h2, max_eq_right h1]
        rw [htc, sub_self, abs_zero]
        exact hρ_pos
  have hcov := hF_cov hτ_c_Icc
  rw [Set.mem_iUnion₂] at hcov
  rcases hcov with ⟨τ_i, hτ_i_F, hτ_c_ball⟩
  have hτ_i_Icc : τ_i ∈ Icc 0 L := hF_sub τ_i hτ_i_F
  have hρ_le : ρ ≤ rad τ_i / 2 := hρ_le_F τ_i hτ_i_F
  have hd_τ : |τ - τ_i| < rad τ_i := by
    have hc : |τ_c - τ_i| < rad τ_i / 2 := by simpa [Real.dist_eq] using hτ_c_ball
    have htri : |τ - τ_i| ≤ |τ - τ_c| + |τ_c - τ_i| := abs_sub_le τ τ_c τ_i
    linarith
  have hd_ε : |ε| < rad τ_i := by
    have he_abs : |ε| < ρ := abs_lt.mpr hε
    linarith [hrad_pos τ_i]
  have hball : (ε, τ) ∈ Metric.ball ((0 : ℝ), τ_i) (rad τ_i) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · simpa [Real.dist_eq] using hd_ε
    · simpa [Real.dist_eq] using hd_τ
  have hw := hrad_sub τ_i hτ_i_Icc hball
  exact hw.2

/-! #### Covariant First Variation of Proper Time -/

lemma contDiffOn_quadForm4_surface
    {E : Set Vec4}
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {Φ : ℝ × ℝ → Vec4} (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U)
    (hmaps : MapsTo Φ U E) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ => quadForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2)) U := by
  have hpT : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2) U :=
    contDiffOn_partialTau4 hU hΦ
  unfold quadForm4 bilinForm4
  refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
  have hg_c : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => g (Φ z) μ ν) U :=
    (hg_sm μ ν).comp hΦ hmaps
  have hu_c : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2 α) U :=
    fun α => (contDiff_vec4_coord α).comp_contDiffOn hpT
  exact (hg_c.mul (hu_c μ)).mul (hu_c ν)

/-- **Covariant First Variation of Proper Time**:
Along any smooth 2-parameter timelike variation `Φ : (-ε₀, ε₀) × (-δ, L + δ) → E` whose base
curve `γ(τ) = Φ(0, τ)` has unit timelike velocity `g(γ̇, γ̇) = -1` and variation field
`V(τ) = (∂_ε Φ)(0, τ)`,
`(d/dε)|_{ε=0} ∫_0^L √(-g(∂_τ Φ, ∂_τ Φ)) dτ = -g(V(L), γ̇(L)) + g(V(0), γ̇(0)) + ∫_0^L g(V, D_τ γ̇) dτ`. -/
theorem hasDerivAt_properTime_variation4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {L δ ε₀ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    {Φ : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)))
    (hmaps : MapsTo Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)) E)
    (htl : ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (g (Φ (ε, τ))) (partialTau4 Φ ε τ) < 0)
    (hunit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ) = -1) :
    let γ : ℝ → Vec4 := fun τ => Φ (0, τ)
    let V : ℝ → Vec4 := fun τ => partialEps4 Φ 0 τ
    HasDerivAt (fun ε => pieceProperTime4 g 0 L (fun τ => Φ (ε, τ)))
      (-bilinForm4 (g (γ L)) (V L) (deriv γ L) +
       bilinForm4 (g (γ 0)) (V 0) (deriv γ 0) +
       ∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (V τ) (covDerivAlongCurve4 g γ (deriv γ) τ)) 0 := by
  intro γ V
  let U : Set (ℝ × ℝ) := Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let Q : ℝ × ℝ → ℝ := fun z => quadForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2)
  have hQ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Q U := contDiffOn_quadForm4_surface hg_sm hU_open hΦ hmaps
  let F : ℝ × ℝ → ℝ := fun z => Real.sqrt (-Q z)
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F U := by
    intro z hz
    have hQ_neg : Q z < 0 := htl z.1 hz.1 z.2 hz.2
    exact (((hQ_sm.contDiffAt (hU_open.mem_nhds hz)).neg).sqrt
      (ne_of_gt (neg_pos.mpr hQ_neg))).contDiffWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  have hIdiff := hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := L)
    (le_of_lt hL) hε₀ hδ (by simpa [U, zero_sub] using hF_sm) h0_mem
  have hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)) := by
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => ((0 : ℝ), τ)) :=
      contDiff_const.prodMk contDiff_id
    exact hΦ.comp hslice.contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Set.Ioo (-δ) (L + δ)) := by
    have hpE := contDiffOn_partialEps4 hU_open hΦ
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => ((0 : ℝ), τ)) :=
      contDiff_const.prodMk contDiff_id
    exact hpE.comp hslice.contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩
  -- Pointwise evaluation of `(∂_ε F)(0, τ)` on `τ ∈ (-δ, L + δ)`
  have hpt_deriv : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      deriv (fun ε => F (ε, τ)) 0 =
        -bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ) := by
    intro τ hτ
    have hz : ((0 : ℝ), τ) ∈ U := ⟨h0_mem, hτ⟩
    have hΦ_e_diff : DifferentiableAt ℝ (fun e => Φ (e, τ)) 0 := by
      have hd : DifferentiableAt ℝ Φ (0, τ) :=
        ((hΦ.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_fst hd).differentiableAt
    have hpT_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2) U :=
      contDiffOn_partialTau4 hU_open hΦ
    have hpT_e_diff : DifferentiableAt ℝ (fun e => partialTau4 Φ e τ) 0 := by
      have hd : DifferentiableAt ℝ (fun z : ℝ × ℝ => partialTau4 Φ z.1 z.2) (0, τ) :=
        ((hpT_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_fst hd).differentiableAt
    have hQ_hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hmaps hz)
      hΦ_e_diff hpT_e_diff hpT_e_diff
    have htor := covDerivEps4_partialTau_eq_covDerivTau4_partialEps hE hg_lor hU_open hΦ hz (hmaps hz)
    have hsym := bilinForm4_symm_of_isSymm (hg_lor (Φ (0, τ)) (hmaps hz)).isSymm
      (partialTau4 Φ 0 τ) (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) 0 τ)
    have hQ_val :
        bilinForm4 (g (Φ (0, τ)))
          (covDerivAlongCurve4 g (fun e => Φ (e, τ)) (fun e => partialTau4 Φ e τ) 0)
          (partialTau4 Φ 0 τ) +
        bilinForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ)
          (covDerivAlongCurve4 g (fun e => Φ (e, τ)) (fun e => partialTau4 Φ e τ) 0) =
        2 * bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ) := by
      change bilinForm4 (g (Φ (0, τ))) (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) 0 τ)
          (partialTau4 Φ 0 τ) +
        bilinForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ)
          (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) 0 τ) = _
      rw [hsym, htor]
      have hpT0 : partialTau4 Φ 0 τ = deriv γ τ := rfl
      have hcov0 : covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ =
          covDerivAlongCurve4 g γ V τ := rfl
      rw [hpT0, hcov0]
      ring
    rw [hQ_val] at hQ_hd
    have hnegQ_hd : HasDerivAt (fun ε => -Q (ε, τ))
        (-(2 * bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ))) 0 := hQ_hd.neg
    have hnegQ_0 : -Q (0, τ) = 1 := by
      dsimp [Q]
      rw [hunit τ hτ]
      ring
    have hF_hd := hnegQ_hd.sqrt (by rw [hnegQ_0]; norm_num)
    rw [hnegQ_0, Real.sqrt_one] at hF_hd
    have hval : -(2 * bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) / (2 * 1) =
        -bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ) := by ring
    rw [hval] at hF_hd
    exact hF_hd.deriv
  -- Integrate by parts along `τ ∈ [0, L]`
  have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Set.Ioo (-δ) (L + δ)) := by
    have heq : Set.EqOn (deriv γ) (fun τ => partialTau4 Φ 0 τ) (Set.Ioo (-δ) (L + δ)) :=
      fun _ _ => rfl
    have hpT := contDiffOn_partialTau4 hU_open hΦ
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => ((0 : ℝ), τ)) :=
      contDiff_const.prodMk contDiff_id
    exact (hpT.comp hslice.contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩).congr heq
  have hIcc_sub : Icc 0 L ⊆ Set.Ioo (-δ) (L + δ) :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hB_deriv : ∀ τ ∈ uIcc 0 L,
      HasDerivAt (fun u => bilinForm4 (g (γ u)) (V u) (deriv γ u))
        (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ) +
         bilinForm4 (g (γ τ)) (V τ) (covDerivAlongCurve4 g γ (deriv γ) τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le (le_of_lt hL)] at hτ
    have hτ_open : τ ∈ Set.Ioo (-δ) (L + δ) := hIcc_sub hτ
    exact hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hmaps ⟨h0_mem, hτ_open⟩)
      (((hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
      (((hV_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
      (((hdγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
  have hcov_cont : ∀ (X Y : ℝ → Vec4),
      ContDiffOn ℝ (⊤ : ℕ∞) X (Set.Ioo (-δ) (L + δ)) →
      ContDiffOn ℝ (⊤ : ℕ∞) Y (Set.Ioo (-δ) (L + δ)) →
      ContinuousOn (fun τ => bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ X τ) (Y τ)) (Icc 0 L) := by
    intro X Y hX hY
    unfold bilinForm4
    refine continuousOn_finsetSum univ fun α _ => continuousOn_finsetSum univ fun β _ => ?_
    have hg_c : ContinuousOn (fun τ => g (γ τ) α β) (Icc 0 L) :=
      ((hg_sm α β).continuousOn.comp (hγ_sm.continuousOn.mono hIcc_sub)
        fun τ hτ => hmaps ⟨h0_mem, hIcc_sub hτ⟩)
    have hY_c : ContinuousOn (fun τ => Y τ β) (Icc 0 L) :=
      ((contDiff_vec4_coord β).continuous.comp_continuousOn hY.continuousOn).mono hIcc_sub
    have hcov_c : ContinuousOn (fun τ => covDerivAlongCurve4 g γ X τ α) (Icc 0 L) := by
      simp_rw [covDerivAlongCurve4_apply]
      have hdX_c : ContinuousOn (fun τ => deriv (fun u => X u α) τ) (Icc 0 L) := by
        have hXa : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => X u α) (Set.Ioo (-δ) (L + δ)) :=
          (contDiff_vec4_coord α).comp_contDiffOn hX
        exact ((hXa.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).continuousOn_deriv_of_isOpen
          isOpen_Ioo le_rfl).mono hIcc_sub
      refine hdX_c.add (continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_)
      have hchr_c : ContinuousOn (fun τ => christoffel4 g (γ τ) α μ ν) (Icc 0 L) :=
        ((contDiffOn_christoffel4 hE hg_sm hg_lor α μ ν).continuousOn.comp
          (hγ_sm.continuousOn.mono hIcc_sub) fun τ hτ => hmaps ⟨h0_mem, hIcc_sub hτ⟩)
      have hdγ_c : ContinuousOn (fun τ => deriv γ τ μ) (Icc 0 L) :=
        ((contDiff_vec4_coord μ).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hIcc_sub
      have hXn_c : ContinuousOn (fun τ => X τ ν) (Icc 0 L) :=
        ((contDiff_vec4_coord ν).continuous.comp_continuousOn hX.continuousOn).mono hIcc_sub
      exact (hchr_c.mul hdγ_c).mul hXn_c
    exact (hg_c.mul hcov_c).mul hY_c
  have hint1 : IntervalIntegrable
      (fun τ => bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) volume 0 L :=
    (hcov_cont V (deriv γ) hV_sm hdγ_sm).intervalIntegrable_of_Icc (le_of_lt hL)
  have hint2 : IntervalIntegrable
      (fun τ => bilinForm4 (g (γ τ)) (V τ) (covDerivAlongCurve4 g γ (deriv γ) τ)) volume 0 L := by
    have heq : Set.EqOn
        (fun τ => bilinForm4 (g (γ τ)) (V τ) (covDerivAlongCurve4 g γ (deriv γ) τ))
        (fun τ => bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ (deriv γ) τ) (V τ)) (Icc 0 L) :=
      fun τ hτ => bilinForm4_symm_of_isSymm (hg_lor (γ τ) (hmaps ⟨h0_mem, hIcc_sub hτ⟩)).isSymm _ _
    exact ((hcov_cont (deriv γ) V hdγ_sm hV_sm).congr heq).intervalIntegrable_of_Icc (le_of_lt hL)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hcongr_F : (∫ τ in (0 : ℝ)..L, deriv (fun ε => F (ε, τ)) 0) =
      -(∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (le_of_lt hL)] at hτ
    exact hpt_deriv τ (hIcc_sub hτ)
  have hibp : (∫ τ in (0 : ℝ)..L, deriv (fun ε => F (ε, τ)) 0) =
      -bilinForm4 (g (γ L)) (V L) (deriv γ L) +
      bilinForm4 (g (γ 0)) (V 0) (deriv γ 0) +
      ∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (V τ) (covDerivAlongCurve4 g γ (deriv γ) τ) := by
    rw [hcongr_F]
    linarith [hftc]
  rw [hibp] at hIdiff
  exact hIdiff

/-! #### Coordinate Geodesic Equation, Conserved Killing Energy, Orthogonality, and Left Dini `(7)` -/

/-- Every smooth unit-speed proper-time maximizing curve `γ : (-δ, L + δ) → E` (`L = τ_E(p₀, q₀) > 0`)
satisfies the coordinate Levi-Civita geodesic ODE `covDerivAlongCurve4 g γ (deriv γ) τ = 0` for all
`τ ∈ [0, L]`. -/
theorem geodesic_ode_of_unitSpeed_maximizer
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {ϑ : Vec4 → ℝ} (hϑ_sm : ContDiffOn ℝ (⊤ : ℕ∞) ϑ E)
    (hϑ_tl : ∀ x ∈ E, gradNormSq4 g ϑ x < 0)
    (hcpt : ∀ x ∈ E, ∀ y ∈ E, IsCompact (causalDiamond4 g ϑ E x y))
    {p₀ q₀ : Vec4} {L δ : ℝ} {γ : ℝ → Vec4}
    (hL_eq : lorentzDistance4 g ϑ E p₀ q₀ = L) (hL_pos : 0 < L) (hδ_pos : 0 < δ)
    (hγ0 : γ 0 = p₀) (hγL : γ L = q₀)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) E)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 g 0 L γ = L) :
    ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 g γ (deriv γ) τ = 0 := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I_dom :=
    hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  let A : ℝ → Vec4 := covDerivAlongCurve4 g γ (deriv γ)
  have hA_sm : ContDiffOn ℝ (⊤ : ℕ∞) A I_dom := by
    have heq : A = fun τ => ∑ σ : Fin 4,
        (deriv (fun u => deriv γ u σ) τ +
          ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * deriv γ τ ν) •
        basisVec4 σ := funext (covDerivAlongCurve4_eq_sum_basisVec4 g γ (deriv γ))
    rw [heq]
    refine ContDiffOn.sum fun σ _ => ?_
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => deriv (fun u => deriv γ u σ) τ) I_dom := by
      have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => deriv γ u σ) I_dom :=
        (contDiff_vec4_coord σ).comp_contDiffOn hdγ_sm
      exact hc.deriv_of_isOpen isOpen_Ioo (by simp)
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * deriv γ τ ν)
        I_dom := by
      refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
      have hchr : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => christoffel4 g (γ τ) σ μ ν) I_dom :=
        (contDiffOn_christoffel4 hE hg_sm hg_lor σ μ ν).comp hγ_sm hγ_maps
      exact (hchr.mul ((contDiff_vec4_coord μ).comp_contDiffOn hdγ_sm)).mul
        ((contDiff_vec4_coord ν).comp_contDiffOn hdγ_sm)
    exact (h1.add h2).smul contDiffOn_const
  -- Smooth inverse-metric test vector field `V(τ) = τ (L - τ) g(γ(τ))⁻¹ A(τ)` vanishing at `0, L`
  let W : ℝ → Vec4 := fun τ =>
    ∑ μ : Fin 4, (∑ ρ : Fin 4, (g (γ τ))⁻¹ μ ρ * A τ ρ) • basisVec4 μ
  have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W I_dom := by
    refine ContDiffOn.sum fun μ _ => ?_
    have hcoeff : ContDiffOn ℝ (⊤ : ℕ∞) (fun τ => ∑ ρ : Fin 4, (g (γ τ))⁻¹ μ ρ * A τ ρ) I_dom :=
      ContDiffOn.sum fun ρ _ =>
        ((contDiffOn_metric_inv_entry hg_sm hg_lor μ ρ).comp hγ_sm hγ_maps).mul
          ((contDiff_vec4_coord ρ).comp_contDiffOn hA_sm)
    exact hcoeff.smul contDiffOn_const
  let V : ℝ → Vec4 := fun τ => (τ * (L - τ)) • W τ
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V I_dom :=
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).smul hW_sm
  have hV0 : V 0 = 0 := by simp [V]
  have hVL : V L = 0 := by simp [V]
  let Φ : ℝ × ℝ → Vec4 := fun z => γ z.2 + z.1 • V z.2
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) :=
    (hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2).add
      (contDiff_fst.contDiffOn.smul (hV_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2))
  have hpT_0 : ∀ τ ∈ I_dom, partialTau4 Φ 0 τ = deriv γ τ := by
    intro τ _
    unfold partialTau4
    have heq : (fun u => Φ (0, u)) = γ := by funext u; simp [Φ]
    rw [heq]
  obtain ⟨ε₀, δ₀, hε₀_pos, hε₀_lt, hδ₀_pos, hδ₀_lt, htube⟩ :=
    exists_timelike_variation_tube4 hE hg_sm hϑ_sm hL_pos hδ_pos one_pos hΦ_sm
      (fun τ hτ => by dsimp [Φ]; rw [zero_smul, add_zero]; exact hγ_maps (hI_sub hτ))
      (fun τ hτ => by
        rw [hpT_0 τ (hI_sub hτ)]
        dsimp [Φ]; rw [zero_smul, add_zero, (hγ_unit τ (hI_sub hτ)).1]; norm_num)
      (fun τ hτ => by
        rw [hpT_0 τ (hI_sub hτ)]
        dsimp [Φ]; rw [zero_smul, add_zero]; exact (hγ_unit τ (hI_sub hτ)).2)
  have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
    hΦ_sm.mono (Set.prod_mono
      (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have hmaps_sub : MapsTo Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) E :=
    fun z hz => (htube z.1 hz.1 z.2 hz.2).1
  have htl_sub : ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ τ ∈ Set.Ioo (-δ₀) (L + δ₀),
      quadForm4 (g (Φ (ε, τ))) (partialTau4 Φ ε τ) < 0 :=
    fun ε hε τ hτ => (htube ε hε τ hτ).2.1
  have hunit_sub : ∀ τ ∈ Set.Ioo (-δ₀) (L + δ₀),
      quadForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ) = -1 := by
    intro τ hτ
    have hτ_dom : τ ∈ I_dom := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [hpT_0 τ hτ_dom]
    dsimp [Φ]; rw [zero_smul, add_zero]
    exact (hγ_unit τ hτ_dom).1
  have h1st := hasDerivAt_properTime_variation4 hE hg_sm hg_lor hL_pos hδ₀_pos hε₀_pos
    hΦ_sub hmaps_sub htl_sub hunit_sub
  -- Every `ε ∈ (-ε₀, ε₀)` yields a valid future causal piece from `p₀` to `q₀`
  have hmax_ε : ∀ ε ∈ Set.Ioo (-ε₀) ε₀,
      pieceProperTime4 g 0 L (fun τ => Φ (ε, τ)) ≤ pieceProperTime4 g 0 L (fun τ => Φ (0, τ)) := by
    intro ε hε
    have hc0 : (fun τ => Φ (0, τ)) = γ := by funext τ; simp [Φ]
    rw [hc0, hγ_len]
    let c_ε : ℝ → Vec4 := fun τ => Φ (ε, τ)
    have hpc : IsFutureCausalPieceOn4 g ϑ E 0 L c_ε := by
      refine ⟨hL_pos, ?_, ?_, ?_⟩
      · intro τ hτ
        exact (htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      · intro τ hτ
        have hz : (ε, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
          ⟨hε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (ε, u)) :=
          contDiff_const.prodMk contDiff_id
        exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
          hslice.contDiffAt
      · intro τ hτ
        have h_in := htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact ⟨le_of_lt h_in.2.1, h_in.2.2⟩
    have hp₀_E : p₀ ∈ E := by rw [← hγ0]; exact hγ_maps ⟨by linarith, by linarith⟩
    have hstart : c_ε 0 = p₀ := by dsimp [c_ε, Φ]; rw [hV0, smul_zero, add_zero, hγ0]
    have hfinish : c_ε L = q₀ := by dsimp [c_ε, Φ]; rw [hVL, smul_zero, add_zero, hγL]
    let P_ε : FutureCausalChainIn4 g ϑ E p₀ q₀ := .snoc (.nil hp₀_E) 0 L c_ε hpc hstart hfinish
    have hle := properTimeLength_le_lorentzDistance4 hE hg_sm hg_lor hϑ_sm hϑ_tl hcpt P_ε
    have hPlen : P_ε.properTimeLength = pieceProperTime4 g 0 L c_ε := by
      simp [P_ε, FutureCausalChainIn4.properTimeLength]
    rw [hPlen, hL_eq] at hle
    exact hle
  have hlocmax : IsLocalMax (fun ε => pieceProperTime4 g 0 L (fun τ => Φ (ε, τ))) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
      with ε hε
    exact hmax_ε ε hε
  have hderiv0 : deriv (fun ε => pieceProperTime4 g 0 L (fun τ => Φ (ε, τ))) 0 = 0 :=
    hlocmax.deriv_eq_zero
  rw [h1st.deriv] at hderiv0
  have hγ_base : (fun τ => Φ (0, τ)) = γ := by funext τ; simp [Φ]
  have hpE_0 : ∀ τ : ℝ, partialEps4 Φ 0 τ = V τ := by
    intro τ
    unfold partialEps4
    have hd : HasDerivAt (fun e : ℝ => γ τ + e • V τ) ((1 : ℝ) • V τ) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (V τ)).const_add (γ τ)
    rw [one_smul] at hd
    exact hd.deriv
  have hpE_fn : (fun τ => partialEps4 Φ 0 τ) = V := funext hpE_0
  rw [hγ_base, hpE_fn, hV0, hVL] at hderiv0
  have hb0 : bilinForm4 (g (γ 0)) 0 (deriv γ 0) = 0 := by unfold bilinForm4; simp
  have hbL : bilinForm4 (g (γ L)) 0 (deriv γ L) = 0 := by unfold bilinForm4; simp
  rw [hb0, hbL] at hderiv0
  have hint_zero : (∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (V τ) (A τ)) = 0 := by
    dsimp [A]
    linarith [hderiv0]
  -- Evaluate `bilinForm4 (g (γ τ)) (V τ) (A τ) = τ * (L - τ) * ∑ ν, (A τ ν) ^ 2`
  have hW_coord : ∀ (τ : ℝ) (μ : Fin 4), W τ μ = ∑ ρ : Fin 4, (g (γ τ))⁻¹ μ ρ * A τ ρ := by
    intro τ μ
    dsimp [W]
    change (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ)
        (∑ α : Fin 4, (∑ ρ : Fin 4, (g (γ τ))⁻¹ α ρ * A τ ρ) • basisVec4 α) = _
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have hb : ∀ α : Fin 4, (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ) (basisVec4 α) =
        if μ = α then 1 else 0 := fun α => basisVec4_apply α μ
    simp_rw [hb]
    simp
  have hpt_sq : ∀ τ ∈ Icc 0 L,
      bilinForm4 (g (γ τ)) (V τ) (A τ) = τ * (L - τ) * ∑ ν : Fin 4, (A τ ν) ^ 2 := by
    intro τ hτ
    have hγE : γ τ ∈ E := hγ_maps (hI_sub hτ)
    have hu : IsUnit (g (γ τ)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor (γ τ) hγE).det_neg)
    have hinv : g (γ τ) * (g (γ τ))⁻¹ = 1 := Matrix.mul_nonsing_inv (g (γ τ)) hu
    have hsym : ∀ μ ν : Fin 4, g (γ τ) μ ν = g (γ τ) ν μ :=
      fun μ ν => metric_symm_entry_on hg_lor hγE μ ν
    have hrow : ∀ ν ρ : Fin 4,
        (∑ μ : Fin 4, g (γ τ) ν μ * (g (γ τ))⁻¹ μ ρ) = if ν = ρ then 1 else 0 := by
      intro ν ρ
      have h := congr_fun (congr_fun hinv ν) ρ
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    unfold bilinForm4
    have hV_coord : ∀ μ : Fin 4, V τ μ = (τ * (L - τ)) * W τ μ := fun μ => rfl
    trans (τ * (L - τ)) * ∑ ν : Fin 4,
        (∑ ρ : Fin 4, (∑ μ : Fin 4, g (γ τ) ν μ * (g (γ τ))⁻¹ μ ρ) * A τ ρ) * A τ ν
    · simp only [Fin.sum_univ_four, hV_coord, hW_coord, hsym]
      ring
    · congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hinner : (∑ ρ : Fin 4, (∑ μ : Fin 4, g (γ τ) ν μ * (g (γ τ))⁻¹ μ ρ) * A τ ρ) = A τ ν := by
        have h1 : ∀ ρ ∈ (Finset.univ : Finset (Fin 4)),
            (∑ μ : Fin 4, g (γ τ) ν μ * (g (γ τ))⁻¹ μ ρ) * A τ ρ =
              (if ν = ρ then (1 : ℝ) else 0) * A τ ρ := by
          intro ρ _
          rw [hrow ν ρ]
        rw [Finset.sum_congr rfl h1]
        simp
      rw [hinner, sq]
  let f_sq : ℝ → ℝ := fun τ => τ * (L - τ) * ∑ ν : Fin 4, (A τ ν) ^ 2
  have hf_cont : ContinuousOn f_sq (Icc 0 L) := by
    refine ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_finsetSum univ fun ν _ => ?_))
    exact (((contDiff_vec4_coord ν).continuous.comp_continuousOn hA_sm.continuousOn).mono
      hI_sub).pow 2
  have hf_int_zero : (∫ τ in (0 : ℝ)..L, f_sq τ) = 0 := by
    trans (∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (V τ) (A τ))
    · refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
      exact (hpt_sq τ hτ).symm
    · exact hint_zero
  -- Nonnegative continuous function with zero integral on `[0, L]` vanishes on `(0, L)`
  have hA_open : ∀ τ₀ ∈ Set.Ioo 0 L, A τ₀ = 0 := by
    intro τ₀ hτ₀
    by_contra hne
    have hsum_pos : 0 < ∑ ν : Fin 4, (A τ₀ ν) ^ 2 := by
      have hex : ∃ ν : Fin 4, A τ₀ ν ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        ext ν
        exact hall ν
      rcases hex with ⟨ν₀, hν₀⟩
      exact Finset.sum_pos' (fun ν _ => sq_nonneg _) ⟨ν₀, Finset.mem_univ ν₀, sq_pos_of_ne_zero hν₀⟩
    have hf_pos : 0 < f_sq τ₀ :=
      mul_pos (mul_pos hτ₀.1 (sub_pos.mpr hτ₀.2)) hsum_pos
    have hcw := Metric.continuousWithinAt_iff.mp
      (hf_cont τ₀ ⟨le_of_lt hτ₀.1, le_of_lt hτ₀.2⟩) (f_sq τ₀ / 2) (half_pos hf_pos)
    rcases hcw with ⟨r, hr_pos, hr⟩
    let a₁ : ℝ := max 0 (τ₀ - r / 2)
    let b₁ : ℝ := min L (τ₀ + r / 2)
    have ha₁_lt : a₁ < τ₀ := max_lt hτ₀.1 (by linarith)
    have hb₁_gt : τ₀ < b₁ := lt_min hτ₀.2 (by linarith)
    have ha₁_ge0 : 0 ≤ a₁ := le_max_left _ _
    have hb₁_leL : b₁ ≤ L := min_le_left _ _
    have ha₁_lt_b₁ : a₁ < b₁ := ha₁_lt.trans hb₁_gt
    have hlb_sub : ∀ τ ∈ Icc a₁ b₁, f_sq τ₀ / 2 ≤ f_sq τ := by
      intro τ hτ
      have hτ_Icc : τ ∈ Icc 0 L := ⟨ha₁_ge0.trans hτ.1, hτ.2.trans hb₁_leL⟩
      have hdist : dist τ τ₀ < r := by
        rw [Real.dist_eq, abs_lt]
        have h1 : τ₀ - r / 2 ≤ a₁ := le_max_right _ _
        have h2 : b₁ ≤ τ₀ + r / 2 := min_le_right _ _
        exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hd := hr hτ_Icc hdist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.mp hd).1]
    have hf_nonneg : ∀ τ ∈ Icc 0 L, 0 ≤ f_sq τ := fun τ hτ =>
      mul_nonneg (mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hint_0a : IntervalIntegrable f_sq volume 0 a₁ :=
      (hf_cont.mono fun w hw => ⟨hw.1, hw.2.trans (le_of_lt (ha₁_lt.trans ( hb₁_gt.trans_le hb₁_leL)))⟩).intervalIntegrable_of_Icc ha₁_ge0
    have hint_ab : IntervalIntegrable f_sq volume a₁ b₁ :=
      (hf_cont.mono fun w hw => ⟨ha₁_ge0.trans hw.1, hw.2.trans hb₁_leL⟩).intervalIntegrable_of_Icc (le_of_lt ha₁_lt_b₁)
    have hint_bL : IntervalIntegrable f_sq volume b₁ L :=
      (hf_cont.mono fun w hw => ⟨(ha₁_ge0.trans (le_of_lt ha₁_lt_b₁)).trans hw.1, hw.2⟩).intervalIntegrable_of_Icc hb₁_leL
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_0a (hint_ab.trans hint_bL)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bL
    have hge1 : 0 ≤ ∫ τ in (0 : ℝ)..a₁, f_sq τ :=
      intervalIntegral.integral_nonneg ha₁_ge0 fun τ hτ =>
        hf_nonneg τ ⟨hτ.1, hτ.2.trans (le_of_lt (ha₁_lt_b₁.trans_le hb₁_leL))⟩
    have hge3 : 0 ≤ ∫ τ in b₁..L, f_sq τ :=
      intervalIntegral.integral_nonneg hb₁_leL fun τ hτ =>
        hf_nonneg τ ⟨(ha₁_ge0.trans (le_of_lt ha₁_lt_b₁)).trans hτ.1, hτ.2⟩
    have hge2 : (b₁ - a₁) * (f_sq τ₀ / 2) ≤ ∫ τ in a₁..b₁, f_sq τ := by
      have hconst : (∫ _ in a₁..b₁, (f_sq τ₀ / 2)) = (b₁ - a₁) * (f_sq τ₀ / 2) := by
        simp
        ring
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (le_of_lt ha₁_lt_b₁)
        intervalIntegrable_const hint_ab hlb_sub
    have hpos_prod : 0 < (b₁ - a₁) * (f_sq τ₀ / 2) :=
      mul_pos (sub_pos.mpr ha₁_lt_b₁) (half_pos hf_pos)
    linarith [hf_int_zero, hsplit1, hsplit2]
  -- Extend `A = 0` from `(0, L)` to `[0, L]` by continuity of `A`
  intro τ hτ
  have hA_cont : ContinuousOn A (Icc 0 L) := hA_sm.continuousOn.mono hI_sub
  have hcl : Icc 0 L = closure (Set.Ioo 0 L) := (closure_Ioo (ne_of_lt hL_pos)).symm
  have hτ_cl : τ ∈ closure (Set.Ioo 0 L) := by rwa [← hcl]
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hτ_cl
  have hval_lim : Tendsto (A ∘ u_seq) atTop (𝓝 (A τ)) :=
    (hA_cont τ hτ).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall fun n =>
        ⟨le_of_lt (hu_mem n).1, le_of_lt (hu_mem n).2⟩⟩)
  have hzero_seq : A ∘ u_seq = fun _ => (0 : Vec4) := by
    funext n
    exact hA_open (u_seq n) (hu_mem n)
  rw [hzero_seq] at hval_lim
  exact tendsto_nhds_unique hval_lim tendsto_const_nhds

/-- Conserved stationary Killing energy `E(τ) = -g_{γ(τ)}(T, γ̇(τ))` along a curve `γ`. -/
def killingEnergyAlong4 (S : SmoothStationaryMassDOC4) (γ : ℝ → Vec4) (τ : ℝ) : ℝ :=
  -bilinForm4 (S.g (γ τ)) (stationaryVec4 (γ τ)) (deriv γ τ)

lemma stationaryVec4_covDeriv_paired_self_zero (S : SmoothStationaryMassDOC4)
    {γ : ℝ → Vec4} {τ : ℝ} (hγE : γ τ ∈ S.exteriorDomain) :
    bilinForm4 (S.g (γ τ))
      (covDerivAlongCurve4 S.g γ (fun _ : ℝ => basisVec4 0) τ) (deriv γ τ) = 0 := by
  have hd0 : ∀ σ : Fin 4, deriv (fun _ : ℝ => basisVec4 0 σ) τ = 0 :=
    fun σ => deriv_const τ (basisVec4 0 σ)
  have hb0 : ∀ ν : Fin 4, basisVec4 0 ν = if ν = 0 then (1 : ℝ) else 0 := basisVec4_apply 0
  have hsym : ∀ σ β : Fin 4, S.g (γ τ) σ β = S.g (γ τ) β σ :=
    fun σ β => metric_symm_entry_on S.timelike_convergence.lorentzian hγE σ β
  unfold bilinForm4
  trans ∑ β : Fin 4, ∑ μ : Fin 4,
      (∑ σ : Fin 4, S.g (γ τ) β σ * christoffel4 S.g (γ τ) σ μ 0) * deriv γ τ μ * deriv γ τ β
  · have h1 : ∀ σ β : Fin 4,
        S.g (γ τ) σ β * covDerivAlongCurve4 S.g γ (fun _ : ℝ => basisVec4 0) τ σ * deriv γ τ β =
        S.g (γ τ) β σ *
          (∑ μ : Fin 4, christoffel4 S.g (γ τ) σ μ 0 * deriv γ τ μ) * deriv γ τ β := by
      intro σ β
      rw [hsym σ β, covDerivAlongCurve4_apply, hd0 σ, zero_add]
      congr 2
      simp_rw [hb0]
      simp only [Fin.sum_univ_four]
      norm_num
    simp_rw [h1]
    simp only [Fin.sum_univ_four]
    ring
  · have hinner : ∀ β μ : Fin 4,
        (∑ σ : Fin 4, S.g (γ τ) β σ * christoffel4 S.g (γ τ) σ μ 0) =
          (1 / 2 : ℝ) * (pderiv4 μ (fun z => S.g z 0 β) (γ τ) -
            pderiv4 β (fun z => S.g z μ 0) (γ τ)) := by
      intro β μ
      rw [sum_metric_mul_christoffel4 S.timelike_convergence.lorentzian hγE β μ 0,
        pderiv4_zero_metric_of_killing_T S hγE μ β]
      ring
    have hpsym : ∀ ρ β : Fin 4,
        pderiv4 ρ (fun z => S.g z 0 β) (γ τ) = pderiv4 ρ (fun z => S.g z β 0) (γ τ) :=
      fun ρ β => pderiv4_metric_symm_on S.exteriorDomain_isOpen
        S.timelike_convergence.lorentzian hγE ρ 0 β
    have h1 : (∑ β : Fin 4, ∑ μ : Fin 4,
        (∑ σ : Fin 4, S.g (γ τ) β σ * christoffel4 S.g (γ τ) σ μ 0) * deriv γ τ μ * deriv γ τ β) =
        ∑ β : Fin 4, ∑ μ : Fin 4,
          ((1 / 2 : ℝ) * (pderiv4 μ (fun z => S.g z β 0) (γ τ) -
            pderiv4 β (fun z => S.g z μ 0) (γ τ))) * deriv γ τ μ * deriv γ τ β := by
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hinner β μ, hpsym μ β]
    rw [h1]
    simp only [Fin.sum_univ_four]
    ring

/-- The stationary Killing energy `E(τ) = -g_{γ(τ)}(T, γ̇(τ))` is constant along any smooth geodesic
`γ : (-δ, L + δ) → S.exteriorDomain` (`0 ≤ L`, `0 < δ`) satisfying `D_τ γ̇ = 0` on `[0, L]`. -/
theorem killing_energy_const_of_geodesic (S : SmoothStationaryMassDOC4)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) {γ : ℝ → Vec4}
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0) :
    ∀ τ ∈ Icc 0 L, killingEnergyAlong4 S γ τ = killingEnergyAlong4 S γ 0 := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I_dom :=
    hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  have hderiv_zero : ∀ u ∈ Icc 0 L, HasDerivAt (killingEnergyAlong4 S γ) 0 u := by
    intro u hu
    have hu_dom : u ∈ I_dom := hI_sub hu
    have hd_bil := hasDerivAt_bilinForm4_along_curve S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      (hγ_maps hu_dom)
      (((hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hu_dom)).of_le (by simp)).differentiableAt one_ne_zero)
      (differentiableAt_const (basisVec4 0))
      (((hdγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hu_dom)).of_le (by simp)).differentiableAt one_ne_zero)
    have h1 := stationaryVec4_covDeriv_paired_self_zero S (hγ_maps hu_dom)
    have h2 : bilinForm4 (S.g (γ u)) (basisVec4 0)
        (covDerivAlongCurve4 S.g γ (deriv γ) u) = 0 := by
      rw [hgeo u hu]
      unfold bilinForm4
      simp
    rw [h1, h2, add_zero] at hd_bil
    have hneg := hd_bil.neg
    rw [neg_zero] at hneg
    exact hneg
  intro τ hτ
  have hsub : uIcc 0 τ ⊆ Icc 0 L :=
    uIcc_subset_Icc ⟨le_rfl, hL⟩ hτ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hderiv_zero u (hsub hu)) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  linarith

/-- **Endpoint Sphere Orthogonality (Initial and Final Time-Spheres)**:
Any smooth unit-speed proper-time maximizing geodesic `γ : (-δ, L + δ) → S.exteriorDomain`
(`L = sphereMaxTime4 S R s > 0`) between `p₀ = γ 0 ∈ endSphere4 S R 0` and
`q₀ = γ L ∈ endSphere4 S R s` is `S.g`-orthogonal to every smooth curve `α` in `endSphere4 S R 0`
through `p₀` and to every smooth curve `β` in `endSphere4 S R s` through `q₀`. -/
theorem endpoint_orthog_of_sphere_maximizer (S : SmoothStationaryMassDOC4)
    {R s L δ : ℝ} (hR : S.R_end < R)
    (hL_eq : sphereMaxTime4 S R s = L) (hL_pos : 0 < L) (hδ_pos : 0 < δ)
    {γ : ℝ → Vec4}
    (hγ0_mem : γ 0 ∈ endSphere4 S R 0) (hγL_mem : γ L ∈ endSphere4 S R s)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (S.g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 S.ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 S.g 0 L γ = L)
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0) :
    (∀ {ε₁ : ℝ}, 0 < ε₁ → ∀ {α : ℝ → Vec4},
      ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Ioo (-ε₁) ε₁) →
      α 0 = γ 0 →
      (∀ ε ∈ Set.Ioo (-ε₁) ε₁, α ε ∈ endSphere4 S R 0) →
      bilinForm4 (S.g (γ 0)) (deriv α 0) (deriv γ 0) = 0) ∧
    (∀ {ε₁ : ℝ}, 0 < ε₁ → ∀ {β : ℝ → Vec4},
      ContDiffOn ℝ (⊤ : ℕ∞) β (Set.Ioo (-ε₁) ε₁) →
      β 0 = γ L →
      (∀ ε ∈ Set.Ioo (-ε₁) ε₁, β ε ∈ endSphere4 S R s) →
      bilinForm4 (S.g (γ L)) (deriv β 0) (deriv γ L) = 0) := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  constructor
  · intro ε₁ hε₁ α hα_sm hα0 hα_mem
    let Φ : ℝ × ℝ → Vec4 := fun z => γ z.2 + ((L - z.2) / L) • (α z.1 - γ 0)
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => γ z.2) (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
        hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (L - z.2) / L) :=
        (contDiff_const.sub contDiff_snd).div_const L
      have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => α z.1 - γ 0) (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
        (hα_sm.comp contDiff_fst.contDiffOn fun _ hz => hz.1).sub contDiffOn_const
      exact h1.add (h2.contDiffOn.smul h3)
    have hΦ0 : (fun τ => Φ (0, τ)) = γ := by
      funext τ
      simp [Φ, hα0]
    have hpT0 : ∀ τ : ℝ, partialTau4 Φ 0 τ = deriv γ τ := by
      intro τ
      unfold partialTau4
      rw [hΦ0]
    obtain ⟨ε₀, δ₀, hε₀_pos, hε₀_lt, hδ₀_pos, hδ₀_lt, htube⟩ :=
      exists_timelike_variation_tube4 S.exteriorDomain_isOpen
        S.timelike_convergence.smooth S.ϑ_smooth hL_pos hδ_pos hε₁ hΦ_sm
        (fun τ hτ => by rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ]; exact hγ_maps (hI_sub hτ))
        (fun τ hτ => by
          rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ, (hγ_unit τ (hI_sub hτ)).1]
          norm_num)
        (fun τ hτ => by
          rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
          exact (hγ_unit τ (hI_sub hτ)).2)
    have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
      hΦ_sm.mono (Set.prod_mono
        (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
        (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    have h1st := hasDerivAt_properTime_variation4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      hL_pos hδ₀_pos hε₀_pos hΦ_sub
      (fun z hz => (htube z.1 hz.1 z.2 hz.2).1)
      (fun ε hε τ hτ => (htube ε hε τ hτ).2.1)
      (fun τ hτ => by
        rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
        exact (hγ_unit τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
    have hlocmax : IsLocalMax (fun ε => pieceProperTime4 S.g 0 L (fun τ => Φ (ε, τ))) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
        with ε hε
      rw [hΦ0, hγ_len]
      let c_ε : ℝ → Vec4 := fun τ => Φ (ε, τ)
      have hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 L c_ε := by
        refine ⟨hL_pos, ?_, ?_, ?_⟩
        · intro τ hτ
          exact (htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
        · intro τ hτ
          have hz : (ε, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
            ⟨hε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
          exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
            (contDiff_const.prodMk contDiff_id).contDiffAt
        · intro τ hτ
          have hin := htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          exact ⟨le_of_lt hin.2.1, hin.2.2⟩
      have hε_in₁ : ε ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hαE : α ε ∈ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0 (hα_mem ε hε_in₁)
      have hc0 : c_ε 0 = α ε := by
        dsimp [c_ε, Φ]
        rw [sub_zero, div_self (ne_of_gt hL_pos), one_smul, add_sub_cancel]
      have hcL : c_ε L = γ L := by
        dsimp [c_ε, Φ]
        simp
      let P_ε : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (α ε) (γ L) :=
        .snoc (.nil hαE) 0 L c_ε hpc hc0 hcL
      have hle1 := properTimeLength_le_lorentzDistance4 S.exteriorDomain_isOpen
        S.timelike_convergence.smooth S.timelike_convergence.lorentzian
        S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact P_ε
      have hle2 := lorentzDistance4_le_sphereMaxTime4 S hR (hα_mem ε hε_in₁) hγL_mem
      have hPlen : P_ε.properTimeLength = pieceProperTime4 S.g 0 L c_ε := by
        simp [P_ε, FutureCausalChainIn4.properTimeLength]
      linarith [hPlen, hle1, hle2, hL_eq]
    have hderiv0 := hlocmax.deriv_eq_zero
    rw [h1st.deriv] at hderiv0
    have hΦ0_pt : ∀ τ : ℝ, Φ (0, τ) = γ τ := congr_fun hΦ0
    simp only [hΦ0_pt] at hderiv0
    have hpE_0 : partialEps4 Φ 0 0 = deriv α 0 := by
      unfold partialEps4
      have heq : (fun e => Φ (e, 0)) = α := by
        funext e
        dsimp [Φ]
        rw [sub_zero, div_self (ne_of_gt hL_pos), one_smul, add_sub_cancel]
      rw [heq]
    have hpE_L : partialEps4 Φ 0 L = 0 := by
      unfold partialEps4
      have heq : (fun e => Φ (e, L)) = fun _ => γ L := by
        funext e
        dsimp [Φ]
        simp
      rw [heq, deriv_const]
    have hint_zero : (∫ τ in (0 : ℝ)..L,
        bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) = 0 := by
      have hcongr : (∫ τ in (0 : ℝ)..L,
          bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) =
          ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
        rw [hgeo τ hτ]
        unfold bilinForm4
        simp
      rw [hcongr]
      simp
    rw [hpE_0, hpE_L, hint_zero] at hderiv0
    have hb0 : bilinForm4 (S.g (γ L)) 0 (deriv γ L) = 0 := by unfold bilinForm4; simp
    rw [hb0] at hderiv0
    linarith
  · intro ε₁ hε₁ β hβ_sm hβ0 hβ_mem
    let Φ : ℝ × ℝ → Vec4 := fun z => γ z.2 + (z.2 / L) • (β z.1 - γ L)
    have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => γ z.2) (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
        hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => z.2 / L) :=
        contDiff_snd.div_const L
      have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => β z.1 - γ L) (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
        (hβ_sm.comp contDiff_fst.contDiffOn fun _ hz => hz.1).sub contDiffOn_const
      exact h1.add (h2.contDiffOn.smul h3)
    have hΦ0 : (fun τ => Φ (0, τ)) = γ := by
      funext τ
      simp [Φ, hβ0]
    have hpT0 : ∀ τ : ℝ, partialTau4 Φ 0 τ = deriv γ τ := by
      intro τ
      unfold partialTau4
      rw [hΦ0]
    obtain ⟨ε₀, δ₀, hε₀_pos, hε₀_lt, hδ₀_pos, hδ₀_lt, htube⟩ :=
      exists_timelike_variation_tube4 S.exteriorDomain_isOpen
        S.timelike_convergence.smooth S.ϑ_smooth hL_pos hδ_pos hε₁ hΦ_sm
        (fun τ hτ => by rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ]; exact hγ_maps (hI_sub hτ))
        (fun τ hτ => by
          rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ, (hγ_unit τ (hI_sub hτ)).1]
          norm_num)
        (fun τ hτ => by
          rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
          exact (hγ_unit τ (hI_sub hτ)).2)
    have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
      hΦ_sm.mono (Set.prod_mono
        (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
        (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    have h1st := hasDerivAt_properTime_variation4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      hL_pos hδ₀_pos hε₀_pos hΦ_sub
      (fun z hz => (htube z.1 hz.1 z.2 hz.2).1)
      (fun ε hε τ hτ => (htube ε hε τ hτ).2.1)
      (fun τ hτ => by
        rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
        exact (hγ_unit τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
    have hlocmax : IsLocalMax (fun ε => pieceProperTime4 S.g 0 L (fun τ => Φ (ε, τ))) 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
        with ε hε
      rw [hΦ0, hγ_len]
      let c_ε : ℝ → Vec4 := fun τ => Φ (ε, τ)
      have hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 L c_ε := by
        refine ⟨hL_pos, ?_, ?_, ?_⟩
        · intro τ hτ
          exact (htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
        · intro τ hτ
          have hz : (ε, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
            ⟨hε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
          exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
            (contDiff_const.prodMk contDiff_id).contDiffAt
        · intro τ hτ
          have hin := htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          exact ⟨le_of_lt hin.2.1, hin.2.2⟩
      have hε_in₁ : ε ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hγ0E : γ 0 ∈ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0 hγ0_mem
      have hc0 : c_ε 0 = γ 0 := by dsimp [c_ε, Φ]; simp
      have hcL : c_ε L = β ε := by
        dsimp [c_ε, Φ]
        rw [div_self (ne_of_gt hL_pos), one_smul, add_sub_cancel]
      let P_ε : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (γ 0) (β ε) :=
        .snoc (.nil hγ0E) 0 L c_ε hpc hc0 hcL
      have hle1 := properTimeLength_le_lorentzDistance4 S.exteriorDomain_isOpen
        S.timelike_convergence.smooth S.timelike_convergence.lorentzian
        S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact P_ε
      have hle2 := lorentzDistance4_le_sphereMaxTime4 S hR hγ0_mem (hβ_mem ε hε_in₁)
      have hPlen : P_ε.properTimeLength = pieceProperTime4 S.g 0 L c_ε := by
        simp [P_ε, FutureCausalChainIn4.properTimeLength]
      linarith [hPlen, hle1, hle2, hL_eq]
    have hderiv0 := hlocmax.deriv_eq_zero
    rw [h1st.deriv] at hderiv0
    have hΦ0_pt : ∀ τ : ℝ, Φ (0, τ) = γ τ := congr_fun hΦ0
    simp only [hΦ0_pt] at hderiv0
    have hpE_0 : partialEps4 Φ 0 0 = 0 := by
      unfold partialEps4
      have heq : (fun e => Φ (e, 0)) = fun _ => γ 0 := by funext e; dsimp [Φ]; simp
      rw [heq, deriv_const]
    have hpE_L : partialEps4 Φ 0 L = deriv β 0 := by
      unfold partialEps4
      have heq : (fun e => Φ (e, L)) = β := by
        funext e
        dsimp [Φ]
        rw [div_self (ne_of_gt hL_pos), one_smul, add_sub_cancel]
      rw [heq]
    have hint_zero : (∫ τ in (0 : ℝ)..L,
        bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) = 0 := by
      have hcongr : (∫ τ in (0 : ℝ)..L,
          bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) =
          ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
        rw [hgeo τ hτ]
        unfold bilinForm4
        simp
      rw [hcongr]
      simp
    rw [hpE_0, hpE_L, hint_zero] at hderiv0
    have hb0 : bilinForm4 (S.g (γ 0)) 0 (deriv γ 0) = 0 := by unfold bilinForm4; simp
    rw [hb0] at hderiv0
    linarith

/-- **Upper-Left Dini Envelope Bound `(7)`**:
Whenever `L = sphereMaxTime4 S R s > 0` (`R > S.R_end`) is attained by a smooth unit-speed
maximizing geodesic `γ : (-δ, L + δ) → S.exteriorDomain` from `γ 0 ∈ endSphere4 S R 0` to
`γ L ∈ endSphere4 S R s` of conserved Killing energy `E = killingEnergyAlong4 S γ 0`,
`∀ ε > 0, ∃ δ_h > 0, ∀ h ∈ (0, δ_h), sphereMaxTime4 S R s - sphereMaxTime4 S R (s - h) ≤ (E + ε) * h`. -/
theorem left_dini_sphereMaxTime4 (S : SmoothStationaryMassDOC4)
    {R s L δ : ℝ} (hR : S.R_end < R)
    (hL_eq : sphereMaxTime4 S R s = L) (hL_pos : 0 < L) (hδ_pos : 0 < δ)
    {γ : ℝ → Vec4}
    (hγ0_mem : γ 0 ∈ endSphere4 S R 0) (hγL_mem : γ L ∈ endSphere4 S R s)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (S.g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 S.ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 S.g 0 L γ = L)
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ δ_h : ℝ, 0 < δ_h ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) δ_h,
        sphereMaxTime4 S R s - sphereMaxTime4 S R (s - h) ≤
          (killingEnergyAlong4 S γ 0 + ε) * h := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let Φ : ℝ × ℝ → Vec4 := fun z => γ z.2 - (z.1 * z.2 / L) • basisVec4 0
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => γ z.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) :=
      hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1 * z.2 / L) • basisVec4 0) :=
      ((contDiff_fst.mul contDiff_snd).div_const L).smul contDiff_const
    exact h1.sub h2.contDiffOn
  have hΦ0 : (fun τ => Φ (0, τ)) = γ := by funext τ; simp [Φ]
  have hpT0 : ∀ τ : ℝ, partialTau4 Φ 0 τ = deriv γ τ := by
    intro τ; unfold partialTau4; rw [hΦ0]
  obtain ⟨ε₀, δ₀, hε₀_pos, _, hδ₀_pos, _, htube⟩ :=
    exists_timelike_variation_tube4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.ϑ_smooth hL_pos hδ_pos one_pos hΦ_sm
      (fun τ hτ => by rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ]; exact hγ_maps (hI_sub hτ))
      (fun τ hτ => by
        rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ, (hγ_unit τ (hI_sub hτ)).1]
        norm_num)
      (fun τ hτ => by
        rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
        exact (hγ_unit τ (hI_sub hτ)).2)
  have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
    hΦ_sm.mono (Set.prod_mono
      (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have h1st := hasDerivAt_properTime_variation4 S.exteriorDomain_isOpen
    S.timelike_convergence.smooth S.timelike_convergence.lorentzian
    hL_pos hδ₀_pos hε₀_pos hΦ_sub
    (fun z hz => (htube z.1 hz.1 z.2 hz.2).1)
    (fun ε hε τ hτ => (htube ε hε τ hτ).2.1)
    (fun τ hτ => by
      rw [show Φ (0, τ) = γ τ from congr_fun hΦ0 τ, hpT0 τ]
      exact (hγ_unit τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
  -- Evaluate the derivative of `𝓛(h) := pieceProperTime4 S.g 0 L (fun τ => Φ (h, τ))` at `h = 0`
  let 𝓛 : ℝ → ℝ := fun h => pieceProperTime4 S.g 0 L (fun τ => Φ (h, τ))
  have h𝓛0 : 𝓛 0 = L := by dsimp [𝓛]; rw [hΦ0, hγ_len]
  have hpE_0 : partialEps4 Φ 0 0 = 0 := by
    unfold partialEps4
    have heq : (fun e => Φ (e, 0)) = fun _ => γ 0 := by funext e; dsimp [Φ]; simp
    rw [heq, deriv_const]
  have hpE_L : partialEps4 Φ 0 L = -basisVec4 0 := by
    unfold partialEps4
    have heq : (fun e => Φ (e, L)) = fun e => γ L - e • basisVec4 0 := by
      funext e
      dsimp [Φ]
      rw [mul_div_cancel_right₀ e (ne_of_gt hL_pos)]
    rw [heq]
    have hd : HasDerivAt (fun e : ℝ => γ L - e • basisVec4 0) (-(1 : ℝ) • basisVec4 0) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 0)).neg
      simpa [sub_eq_add_neg] using h1.const_add (γ L)
    rw [neg_one_smul] at hd
    exact hd.deriv
  have hint_zero : (∫ τ in (0 : ℝ)..L,
      bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) = 0 := by
    have hcongr : (∫ τ in (0 : ℝ)..L,
        bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) =
        ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
      rw [hgeo τ hτ]
      unfold bilinForm4
      simp
    rw [hcongr]
    simp
  have hE_eq : killingEnergyAlong4 S γ L = killingEnergyAlong4 S γ 0 :=
    killing_energy_const_of_geodesic S (le_of_lt hL_pos) hδ_pos hγ_maps hγ_sm hgeo L
      ⟨le_of_lt hL_pos, le_rfl⟩
  have h𝓛_hd : HasDerivAt 𝓛 (-killingEnergyAlong4 S γ 0) 0 := by
    have hΦ0_pt : ∀ τ : ℝ, Φ (0, τ) = γ τ := congr_fun hΦ0
    have h1st' : HasDerivAt 𝓛
        (-bilinForm4 (S.g (γ L)) (partialEps4 Φ 0 L) (deriv γ L) +
         bilinForm4 (S.g (γ 0)) (partialEps4 Φ 0 0) (deriv γ 0) +
         ∫ τ in (0 : ℝ)..L,
           bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) 0 := by
      have hd_eq :
          -bilinForm4 (S.g (Φ (0, L))) (partialEps4 Φ 0 L) (deriv (fun τ => Φ (0, τ)) L) +
          bilinForm4 (S.g (Φ (0, 0))) (partialEps4 Φ 0 0) (deriv (fun τ => Φ (0, τ)) 0) +
          (∫ τ in (0 : ℝ)..L,
            bilinForm4 (S.g (Φ (0, τ))) (partialEps4 Φ 0 τ)
              (covDerivAlongCurve4 S.g (fun u => Φ (0, u)) (deriv (fun u => Φ (0, u))) τ)) =
          -bilinForm4 (S.g (γ L)) (partialEps4 Φ 0 L) (deriv γ L) +
          bilinForm4 (S.g (γ 0)) (partialEps4 Φ 0 0) (deriv γ 0) +
          (∫ τ in (0 : ℝ)..L,
            bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) := by
        rw [hΦ0, hΦ0_pt L, hΦ0_pt 0]
        congr 1
        refine intervalIntegral.integral_congr fun τ _ => ?_
        rw [hΦ0_pt τ]
      change HasDerivAt 𝓛 _ 0 at h1st
      rwa [hd_eq] at h1st
    have hval : -bilinForm4 (S.g (γ L)) (partialEps4 Φ 0 L) (deriv γ L) +
        bilinForm4 (S.g (γ 0)) (partialEps4 Φ 0 0) (deriv γ 0) +
        (∫ τ in (0 : ℝ)..L,
          bilinForm4 (S.g (γ τ)) (partialEps4 Φ 0 τ) (covDerivAlongCurve4 S.g γ (deriv γ) τ)) =
        -killingEnergyAlong4 S γ 0 := by
      rw [hpE_0, hpE_L, hint_zero, bilinForm4_neg_left]
      have hb0 : bilinForm4 (S.g (γ 0)) 0 (deriv γ 0) = 0 := by unfold bilinForm4; simp
      rw [hb0, ← hE_eq]
      unfold killingEnergyAlong4 stationaryVec4
      ring
    rwa [hval] at h1st'
  -- For `h ∈ (0, ε₀)`, `Φ(h, ·)` connects `γ 0 ∈ S_R(0)` to `stationaryFlow4 (-h) (γ L) ∈ S_R(s - h)`
  have h𝓛_le : ∀ h ∈ Set.Ioo (0 : ℝ) ε₀, 𝓛 h ≤ sphereMaxTime4 S R (s - h) := by
    intro h hh
    have hh_sym : h ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith [hh.1], hh.2⟩
    let c_h : ℝ → Vec4 := fun τ => Φ (h, τ)
    have hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 L c_h := by
      refine ⟨hL_pos, ?_, ?_, ?_⟩
      · intro τ hτ
        exact (htube h hh_sym τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      · intro τ hτ
        have hz : (h, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
          ⟨hh_sym, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
          (contDiff_const.prodMk contDiff_id).contDiffAt
      · intro τ hτ
        have hin := htube h hh_sym τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact ⟨le_of_lt hin.2.1, hin.2.2⟩
    have hγ0E : γ 0 ∈ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0 hγ0_mem
    have hc0 : c_h 0 = γ 0 := by dsimp [c_h, Φ]; simp
    have hcL : c_h L = stationaryFlow4 (-h) (γ L) := by
      dsimp [c_h, Φ]
      rw [mul_div_cancel_right₀ h (ne_of_gt hL_pos)]
      unfold stationaryFlow4
      rw [neg_smul, sub_eq_add_neg]
    have hq_mem : stationaryFlow4 (-h) (γ L) ∈ endSphere4 S R (s - h) := by
      rw [sub_eq_add_neg, ← endSphere4_stationaryFlow4 S R s (-h)]
      exact ⟨γ L, hγL_mem, rfl⟩
    let P_h : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (γ 0) (stationaryFlow4 (-h) (γ L)) :=
      .snoc (.nil hγ0E) 0 L c_h hpc hc0 hcL
    have hle1 := properTimeLength_le_lorentzDistance4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact P_h
    have hle2 := lorentzDistance4_le_sphereMaxTime4 S hR hγ0_mem hq_mem
    have hPlen : P_h.properTimeLength = 𝓛 h := by
      simp [P_h, FutureCausalChainIn4.properTimeLength, 𝓛, c_h]
    linarith [hPlen, hle1, hle2]
  intro ε hε
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp h𝓛_hd
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim ε hε
  refine ⟨min ε₀ δ₁, lt_min hε₀_pos hδ₁_pos, fun h hh => ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_lt_ε₀ : h < ε₀ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_lt_δ₁ : h < δ₁ := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hdist : dist h 0 < δ₁ := by simpa [Real.dist_eq, abs_of_pos hh_pos] using hh_lt_δ₁
  have h1 := hδ₁ (ne_of_gt hh_pos) hdist
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.mp h1).1
  rw [smul_eq_mul, zero_add, h𝓛0] at h2
  have hquot : h⁻¹ * (𝓛 h - L) = (𝓛 h - L) / h := by ring
  rw [hquot] at h2
  have h3 := (lt_div_iff₀ hh_pos).mp
    (by linarith : -(killingEnergyAlong4 S γ 0 + ε) < (𝓛 h - L) / h)
  have hle_max := h𝓛_le h ⟨hh_pos, hh_lt_ε₀⟩
  linarith [hL_eq]

/-! ### 5. Covariant Second Variation, Orthonormal Ricci Trace, and Free-Sphere Index Bound `(5)` -/

/-- Tidal curvature quadratic form
`𝓡(V, K) = -∑_{β,σ,ρ,μ,ν} g_{βσ}(x) R^σ_{ρμν}(x) K^β V^ρ V^μ K^ν`
(which equals `+∑_{α,σ,ρ,μ,ν} g_{ασ}(x) R^σ_{ρμν}(x) V^α K^ρ V^μ K^ν` by `R_{βρμν} = -R_{ρβμν}`,
so that `∑_{i=1}^3 𝓡(E_i, K) = Ric_g(K, K)` for any orthonormal frame `(K, E₁, E₂, E₃)` with
`g(K, K) = -1` and `g(E_i, E_j) = δ_{ij}`). -/
def tidalCurv4 (g : Sym2Field4) (x V K : Vec4) : ℝ :=
  -∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    g x β σ * riemann4 g x σ ρ μ ν * K β * V ρ * V μ * K ν

lemma tidalCurv4_smul_left (g : Sym2Field4) (x : Vec4) (c : ℝ) (V K : Vec4) :
    tidalCurv4 g x (c • V) K = c ^ 2 * tidalCurv4 g x V K := by
  unfold tidalCurv4
  have hcoord : ∀ α : Fin 4, (c • V) α = c * V α := fun _ => rfl
  simp_rw [hcoord]
  rw [← mul_neg]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

lemma sum_smul_basisVec4_apply (c : Fin 4 → ℝ) (σ : Fin 4) :
    (∑ α : Fin 4, c α • basisVec4 α) σ = c σ := by
  have hproj : (∑ α : Fin 4, c α • basisVec4 α) σ =
      (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (∑ α : Fin 4, c α • basisVec4 α) := rfl
  rw [hproj, map_sum]
  simp_rw [map_smul, smul_eq_mul]
  have hb : ∀ α : Fin 4, (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ) (basisVec4 α) =
      if σ = α then 1 else 0 := fun α => basisVec4_apply α σ
  simp_rw [hb]
  simp

lemma contDiffOn_riemann4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E) (σ ρ μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => riemann4 g x σ ρ μ ν) E := by
  unfold riemann4
  refine ((contDiffOn_pderiv4 hE (contDiffOn_christoffel4 hE hg_sm hg_lor σ ν ρ) μ).sub
    (contDiffOn_pderiv4 hE (contDiffOn_christoffel4 hE hg_sm hg_lor σ μ ρ) ν)).add ?_
  refine ContDiffOn.sum fun lam _ => ?_
  exact ((contDiffOn_christoffel4 hE hg_sm hg_lor σ μ lam).mul
    (contDiffOn_christoffel4 hE hg_sm hg_lor lam ν ρ)).sub
    ((contDiffOn_christoffel4 hE hg_sm hg_lor σ ν lam).mul
      (contDiffOn_christoffel4 hE hg_sm hg_lor lam μ ρ))

lemma riemann4_skew_last_two (g : Sym2Field4) (x : Vec4) (σ ρ μ ν : Fin 4) :
    riemann4 g x σ ρ ν μ = -riemann4 g x σ ρ μ ν := by
  unfold riemann4
  simp only [Fin.sum_univ_four]
  ring

lemma contDiffOn_covDerivTau4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ Z : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hmaps : MapsTo Φ U E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => covDerivTau4 g Φ Z z.1 z.2) U := by
  have hpT := contDiffOn_partialTau4 hU hΦ
  have hpZ := contDiffOn_partialTau4 hU hZ
  have heq : Set.EqOn (fun z : ℝ × ℝ => covDerivTau4 g Φ Z z.1 z.2)
      (fun z : ℝ × ℝ => ∑ σ : Fin 4,
        (partialTau4 Z z.1 z.2 σ +
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Φ z) σ μ ν * partialTau4 Φ z.1 z.2 μ * Z z ν) •
        basisVec4 σ) U := by
    intro z hz
    ext σ
    have hd_u : DifferentiableAt ℝ (fun u => Z (z.1, u)) z.2 := by
      have hdZ : DifferentiableAt ℝ Z z :=
        ((hZ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_snd hdZ).differentiableAt
    have hsum_coord :
        (∑ α : Fin 4,
          (partialTau4 Z z.1 z.2 α +
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Φ z) α μ ν * partialTau4 Φ z.1 z.2 μ * Z z ν) •
          basisVec4 α) σ =
        partialTau4 Z z.1 z.2 σ +
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Φ z) σ μ ν * partialTau4 Φ z.1 z.2 μ * Z z ν :=
      sum_smul_basisVec4_apply _ σ
    rw [hsum_coord]
    simp only [covDerivTau4, covDerivAlongCurve4_apply]
    rw [deriv_coord_vec4 hd_u σ]
    rfl
  refine (ContDiffOn.sum fun σ _ => ?_).congr heq
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialTau4 Z z.1 z.2 σ) U :=
    (contDiff_vec4_coord σ).comp_contDiffOn hpZ
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (Φ z) σ μ ν * partialTau4 Φ z.1 z.2 μ * Z z ν) U := by
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact (((contDiffOn_christoffel4 hE hg_sm hg_lor σ μ ν).comp hΦ hmaps).mul
      ((contDiff_vec4_coord μ).comp_contDiffOn hpT)).mul
      ((contDiff_vec4_coord ν).comp_contDiffOn hZ)
  exact (h1.add h2).smul contDiffOn_const

lemma contDiffOn_covDerivEps4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ Z : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hmaps : MapsTo Φ U E) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => covDerivEps4 g Φ Z z.1 z.2) U := by
  have hpE := contDiffOn_partialEps4 hU hΦ
  have hpZ := contDiffOn_partialEps4 hU hZ
  have heq : Set.EqOn (fun z : ℝ × ℝ => covDerivEps4 g Φ Z z.1 z.2)
      (fun z : ℝ × ℝ => ∑ σ : Fin 4,
        (partialEps4 Z z.1 z.2 σ +
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Φ z) σ μ ν * partialEps4 Φ z.1 z.2 μ * Z z ν) •
        basisVec4 σ) U := by
    intro z hz
    ext σ
    have hd_e : DifferentiableAt ℝ (fun e => Z (e, z.2)) z.1 := by
      have hdZ : DifferentiableAt ℝ Z z :=
        ((hZ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      exact (hasDerivAt_prod_fst hdZ).differentiableAt
    have hsum_coord :
        (∑ α : Fin 4,
          (partialEps4 Z z.1 z.2 α +
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              christoffel4 g (Φ z) α μ ν * partialEps4 Φ z.1 z.2 μ * Z z ν) •
          basisVec4 α) σ =
        partialEps4 Z z.1 z.2 σ +
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (Φ z) σ μ ν * partialEps4 Φ z.1 z.2 μ * Z z ν :=
      sum_smul_basisVec4_apply _ σ
    rw [hsum_coord]
    simp only [covDerivEps4, covDerivAlongCurve4_apply]
    rw [deriv_coord_vec4 hd_e σ]
    rfl
  refine (ContDiffOn.sum fun σ _ => ?_).congr heq
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => partialEps4 Z z.1 z.2 σ) U :=
    (contDiff_vec4_coord σ).comp_contDiffOn hpZ
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun z : ℝ × ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (Φ z) σ μ ν * partialEps4 Φ z.1 z.2 μ * Z z ν) U := by
    refine ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ?_
    exact (((contDiffOn_christoffel4 hE hg_sm hg_lor σ μ ν).comp hΦ hmaps).mul
      ((contDiff_vec4_coord μ).comp_contDiffOn hpE)).mul
      ((contDiff_vec4_coord ν).comp_contDiffOn hZ)
  exact (h1.add h2).smul contDiffOn_const

/-- **Surface Riemann Curvature Commutator**:
Along any smooth 2-parameter surface `Φ : U → E` and smooth vector field `Z : U → Vec4`,
`(D_ε (D_τ Z) - D_τ (D_ε Z))^σ = ∑_{ρ,μ,ν} R^σ_{ρμν}(Φ) Z^ρ (∂_ε Φ)^μ (∂_τ Φ)^ν`. -/
theorem covDerivEps4_covDerivTau4_sub {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {Φ Z : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ U) (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hmaps : MapsTo Φ U E) {ε τ : ℝ} (hz : (ε, τ) ∈ U) (σ : Fin 4) :
    covDerivEps4 g Φ (fun w => covDerivTau4 g Φ Z w.1 w.2) ε τ σ -
      covDerivTau4 g Φ (fun w => covDerivEps4 g Φ Z w.1 w.2) ε τ σ =
    ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      riemann4 g (Φ (ε, τ)) σ ρ μ ν * Z (ε, τ) ρ * partialEps4 Φ ε τ μ * partialTau4 Φ ε τ ν := by
  have hpE_Φ := contDiffOn_partialEps4 hU hΦ
  have hpT_Φ := contDiffOn_partialTau4 hU hΦ
  have hpE_Z := contDiffOn_partialEps4 hU hZ
  have hpT_Z := contDiffOn_partialTau4 hU hZ
  simp only [covDerivEps4, covDerivTau4, covDerivAlongCurve4_apply]
  -- Differentiate `e ↦ covDerivTau4 g Φ Z e τ σ` at `ε`
  have hd_Φ_e : DifferentiableAt ℝ (fun e => Φ (e, τ)) ε :=
    (hasDerivAt_prod_fst (((hΦ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt
      one_ne_zero)).differentiableAt
  have hd_Φ_u : DifferentiableAt ℝ (fun u => Φ (ε, u)) τ :=
    (hasDerivAt_prod_snd (((hΦ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt
      one_ne_zero)).differentiableAt
  have hd_Z_e : ∀ ρ : Fin 4, HasDerivAt (fun e => Z (e, τ) ρ) (partialEps4 Z ε τ ρ) ε := by
    intro ρ
    have hdZ : DifferentiableAt ℝ Z (ε, τ) :=
      ((hZ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have h1 := hasDerivAt_prod_fst hdZ
    rw [← partialEps4_eq_fderiv hdZ] at h1
    exact (EuclideanSpace.proj ρ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt ε h1
  have hd_Z_u : ∀ ρ : Fin 4, HasDerivAt (fun u => Z (ε, u) ρ) (partialTau4 Z ε τ ρ) τ := by
    intro ρ
    have hdZ : DifferentiableAt ℝ Z (ε, τ) :=
      ((hZ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have h1 := hasDerivAt_prod_snd hdZ
    rw [← partialTau4_eq_fderiv hdZ] at h1
    exact (EuclideanSpace.proj ρ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ h1
  have hd_pTΦ_e : ∀ ν : Fin 4,
      HasDerivAt (fun e => partialTau4 Φ e τ ν)
        (deriv (fun e => deriv (fun u => Φ (e, u) ν) τ) ε) ε := by
    intro ν
    have hpTν : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => partialTau4 Φ w.1 w.2 ν) U :=
      (contDiff_vec4_coord ν).comp_contDiffOn hpT_Φ
    have hd1 := hasDerivAt_prod_fst
      (((hpTν.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
    have hev : (fun e => partialTau4 Φ e τ ν) =ᶠ[𝓝 ε]
        (fun e => deriv (fun u => Φ (e, u) ν) τ) := by
      have hpre : (fun e : ℝ => (e, τ)) ⁻¹' U ∈ 𝓝 ε :=
        ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
      filter_upwards [hpre] with e he
      have hd_u : DifferentiableAt ℝ (fun u => Φ (e, u)) τ :=
        (hasDerivAt_prod_snd (((hΦ.contDiffAt (hU.mem_nhds he)).of_le (by simp)).differentiableAt
          one_ne_zero)).differentiableAt
      exact (deriv_coord_vec4 hd_u ν).symm
    have hdeq : fderiv ℝ (fun w : ℝ × ℝ => partialTau4 Φ w.1 w.2 ν) (ε, τ) (1, 0) =
        deriv (fun e => deriv (fun u => Φ (e, u) ν) τ) ε := by
      rw [← hd1.deriv, hev.deriv_eq]
    rwa [hdeq] at hd1
  have hd_pEΦ_u : ∀ μ : Fin 4,
      HasDerivAt (fun u => partialEps4 Φ ε u μ)
        (deriv (fun e => deriv (fun u => Φ (e, u) μ) τ) ε) τ := by
    intro μ
    have hpEμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => partialEps4 Φ w.1 w.2 μ) U :=
      (contDiff_vec4_coord μ).comp_contDiffOn hpE_Φ
    have hd1 := hasDerivAt_prod_snd
      (((hpEμ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
    have hev : (fun u => partialEps4 Φ ε u μ) =ᶠ[𝓝 τ]
        (fun u => deriv (fun e => Φ (e, u) μ) ε) := by
      have hpre : (fun u : ℝ => (ε, u)) ⁻¹' U ∈ 𝓝 τ :=
        ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
      filter_upwards [hpre] with u hu
      have hd_e : DifferentiableAt ℝ (fun e => Φ (e, u)) ε :=
        (hasDerivAt_prod_fst (((hΦ.contDiffAt (hU.mem_nhds hu)).of_le (by simp)).differentiableAt
          one_ne_zero)).differentiableAt
      exact (deriv_coord_vec4 hd_e μ).symm
    have hΦμ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => Φ w μ) U :=
      (contDiff_vec4_coord μ).comp_contDiffOn hΦ
    have hdeq : fderiv ℝ (fun w : ℝ × ℝ => partialEps4 Φ w.1 w.2 μ) (ε, τ) (0, 1) =
        deriv (fun e => deriv (fun u => Φ (e, u) μ) τ) ε := by
      rw [← hd1.deriv, hev.deriv_eq, ← mixed_partial_symm_at hU hΦμ hz]
    rwa [hdeq] at hd1
  have hd_pTZ_e : HasDerivAt (fun e => deriv (fun u => Z (e, u) σ) τ)
      (deriv (fun e => deriv (fun u => Z (e, u) σ) τ) ε) ε := by
    have hpTZσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => partialTau4 Z w.1 w.2 σ) U :=
      (contDiff_vec4_coord σ).comp_contDiffOn hpT_Z
    have hd1 := hasDerivAt_prod_fst
      (((hpTZσ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
    have hev : (fun e => partialTau4 Z e τ σ) =ᶠ[𝓝 ε]
        (fun e => deriv (fun u => Z (e, u) σ) τ) := by
      have hpre : (fun e : ℝ => (e, τ)) ⁻¹' U ∈ 𝓝 ε :=
        ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
      filter_upwards [hpre] with e he
      have hd_u : DifferentiableAt ℝ (fun u => Z (e, u)) τ :=
        (hasDerivAt_prod_snd (((hZ.contDiffAt (hU.mem_nhds he)).of_le (by simp)).differentiableAt
          one_ne_zero)).differentiableAt
      exact (deriv_coord_vec4 hd_u σ).symm
    have h1 := hd1.congr_of_eventuallyEq hev.symm
    rw [← hd1.deriv, hev.deriv_eq] at h1
    exact h1
  have hd_pEZ_u : HasDerivAt (fun u => deriv (fun e => Z (e, u) σ) ε)
      (deriv (fun e => deriv (fun u => Z (e, u) σ) τ) ε) τ := by
    have hpEZσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => partialEps4 Z w.1 w.2 σ) U :=
      (contDiff_vec4_coord σ).comp_contDiffOn hpE_Z
    have hd1 := hasDerivAt_prod_snd
      (((hpEZσ.contDiffAt (hU.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero)
    have hev : (fun u => partialEps4 Z ε u σ) =ᶠ[𝓝 τ]
        (fun u => deriv (fun e => Z (e, u) σ) ε) := by
      have hpre : (fun u : ℝ => (ε, u)) ⁻¹' U ∈ 𝓝 τ :=
        ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds (hU.mem_nhds hz)
      filter_upwards [hpre] with u hu
      have hd_e : DifferentiableAt ℝ (fun e => Z (e, u)) ε :=
        (hasDerivAt_prod_fst (((hZ.contDiffAt (hU.mem_nhds hu)).of_le (by simp)).differentiableAt
          one_ne_zero)).differentiableAt
      exact (deriv_coord_vec4 hd_e σ).symm
    have hZσ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × ℝ => Z w σ) U :=
      (contDiff_vec4_coord σ).comp_contDiffOn hZ
    have h1 := hd1.congr_of_eventuallyEq hev.symm
    rw [← hd1.deriv, hev.deriv_eq, ← mixed_partial_symm_at hU hZσ hz] at h1
    exact h1
  have hd_chr_e : ∀ ν ρ : Fin 4,
      HasDerivAt (fun e => christoffel4 g (Φ (e, τ)) σ ν ρ)
        (dirDeriv4 (fun x => christoffel4 g x σ ν ρ) (Φ (ε, τ)) (partialEps4 Φ ε τ)) ε :=
    fun ν ρ => temporal_hasDerivAt_along_curve hE
      (contDiffOn_christoffel4 hE hg_sm hg_lor σ ν ρ) (hmaps hz) hd_Φ_e
  have hd_chr_u : ∀ μ ρ : Fin 4,
      HasDerivAt (fun u => christoffel4 g (Φ (ε, u)) σ μ ρ)
        (dirDeriv4 (fun x => christoffel4 g x σ μ ρ) (Φ (ε, τ)) (partialTau4 Φ ε τ)) τ :=
    fun μ ρ => temporal_hasDerivAt_along_curve hE
      (contDiffOn_christoffel4 hE hg_sm hg_lor σ μ ρ) (hmaps hz) hd_Φ_u
  have hsum_e : HasDerivAt
      (fun e => deriv (fun u => Z (e, u) σ) τ +
        ∑ ν : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (e, τ)) σ ν ρ * partialTau4 Φ e τ ν * Z (e, τ) ρ)
      (deriv (fun e => deriv (fun u => Z (e, u) σ) τ) ε +
        ∑ ν : Fin 4, ∑ ρ : Fin 4,
          ((dirDeriv4 (fun x => christoffel4 g x σ ν ρ) (Φ (ε, τ)) (partialEps4 Φ ε τ) *
              partialTau4 Φ ε τ ν +
            christoffel4 g (Φ (ε, τ)) σ ν ρ *
              deriv (fun e => deriv (fun u => Φ (e, u) ν) τ) ε) * Z (ε, τ) ρ +
           (christoffel4 g (Φ (ε, τ)) σ ν ρ * partialTau4 Φ ε τ ν) *
             partialEps4 Z ε τ ρ)) ε := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun ν _ =>
      HasDerivAt.sum (u := Finset.univ) fun ρ _ =>
        ((hd_chr_e ν ρ).mul (hd_pTΦ_e ν)).mul (hd_Z_e ρ)
    have hfn : (∑ ν : Fin 4, ∑ ρ : Fin 4,
        ((fun e => christoffel4 g (Φ (e, τ)) σ ν ρ) * fun e => partialTau4 Φ e τ ν) *
          fun e => Z (e, τ) ρ) =
        (fun e => ∑ ν : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (e, τ)) σ ν ρ * partialTau4 Φ e τ ν * Z (e, τ) ρ) := by
      funext e
      simp [Finset.sum_apply]
    rw [hfn] at hs
    exact hd_pTZ_e.add hs
  have hsum_u : HasDerivAt
      (fun u => deriv (fun e => Z (e, u) σ) ε +
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (ε, u)) σ μ ρ * partialEps4 Φ ε u μ * Z (ε, u) ρ)
      (deriv (fun e => deriv (fun u => Z (e, u) σ) τ) ε +
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          ((dirDeriv4 (fun x => christoffel4 g x σ μ ρ) (Φ (ε, τ)) (partialTau4 Φ ε τ) *
              partialEps4 Φ ε τ μ +
            christoffel4 g (Φ (ε, τ)) σ μ ρ *
              deriv (fun e => deriv (fun u => Φ (e, u) μ) τ) ε) * Z (ε, τ) ρ +
           (christoffel4 g (Φ (ε, τ)) σ μ ρ * partialEps4 Φ ε τ μ) *
             partialTau4 Z ε τ ρ)) τ := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun μ _ =>
      HasDerivAt.sum (u := Finset.univ) fun ρ _ =>
        ((hd_chr_u μ ρ).mul (hd_pEΦ_u μ)).mul (hd_Z_u ρ)
    have hfn : (∑ μ : Fin 4, ∑ ρ : Fin 4,
        ((fun u => christoffel4 g (Φ (ε, u)) σ μ ρ) * fun u => partialEps4 Φ ε u μ) *
          fun u => Z (ε, u) ρ) =
        (fun u => ∑ μ : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (ε, u)) σ μ ρ * partialEps4 Φ ε u μ * Z (ε, u) ρ) := by
      funext u
      simp [Finset.sum_apply]
    rw [hfn] at hs
    exact hd_pEZ_u.add hs
  have hdZ_u_eq : ∀ lam : Fin 4, deriv (fun u => Z (ε, u) lam) τ = partialTau4 Z ε τ lam :=
    fun lam => (hd_Z_u lam).deriv
  have hdZ_e_eq : ∀ lam : Fin 4, deriv (fun e => Z (e, τ) lam) ε = partialEps4 Z ε τ lam :=
    fun lam => (hd_Z_e lam).deriv
  change (deriv (fun e => deriv (fun u => Z (e, u) σ) τ +
        ∑ ν : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (e, τ)) σ ν ρ * partialTau4 Φ e τ ν * Z (e, τ) ρ) ε +
      ∑ μ : Fin 4, ∑ lam : Fin 4,
        christoffel4 g (Φ (ε, τ)) σ μ lam * partialEps4 Φ ε τ μ *
          (deriv (fun u => Z (ε, u) lam) τ +
            ∑ ν : Fin 4, ∑ ρ : Fin 4,
              christoffel4 g (Φ (ε, τ)) lam ν ρ * partialTau4 Φ ε τ ν * Z (ε, τ) ρ)) -
    (deriv (fun u => deriv (fun e => Z (e, u) σ) ε +
        ∑ μ : Fin 4, ∑ ρ : Fin 4,
          christoffel4 g (Φ (ε, u)) σ μ ρ * partialEps4 Φ ε u μ * Z (ε, u) ρ) τ +
      ∑ ν : Fin 4, ∑ lam : Fin 4,
        christoffel4 g (Φ (ε, τ)) σ ν lam * partialTau4 Φ ε τ ν *
          (deriv (fun e => Z (e, τ) lam) ε +
            ∑ μ : Fin 4, ∑ ρ : Fin 4,
              christoffel4 g (Φ (ε, τ)) lam μ ρ * partialEps4 Φ ε τ μ * Z (ε, τ) ρ)) = _
  rw [hsum_e.deriv, hsum_u.deriv]
  simp_rw [hdZ_u_eq, hdZ_e_eq]
  unfold riemann4 dirDeriv4
  simp only [Fin.sum_univ_four]
  ring

/-- Skew-symmetry `R_{βρμν}(x) + R_{ρβμν}(x) = 0` of the lowered Riemann curvature tensor in its
first two indices, proved directly from Levi-Civita metric compatibility and the surface Riemann
commutator along affine 2-planes `Φ(ε, τ) = x + ε • u + τ • v`. -/
theorem riemannLower4_skew_first_two {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {x : Vec4} (hx : x ∈ E) (β ρ μ ν : Fin 4) :
    (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) +
      (∑ σ : Fin 4, g x ρ σ * riemann4 g x σ β μ ν) = 0 := by
  -- First prove `∑_{a,σ,b,c,d} g_{aσ} R^σ_{bcd} w^b u^c v^d w^a = 0` for arbitrary `u, v, w`
  have hquad_zero : ∀ (u v w : Vec4),
      (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        g x a σ * riemann4 g x σ b c d * w b * u c * v d * w a) = 0 := by
    intro u v w
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hE x hx
    let ε₁ : ℝ := r / (2 * (‖u‖ + ‖v‖ + 1))
    have hdenom_pos : 0 < 2 * (‖u‖ + ‖v‖ + 1) := by positivity
    have hε₁_pos : 0 < ε₁ := div_pos hr_pos hdenom_pos
    let U : Set (ℝ × ℝ) := Set.Ioo (-ε₁) ε₁ ×ˢ Set.Ioo (-ε₁) ε₁
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have h0U : ((0 : ℝ), (0 : ℝ)) ∈ U := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    let Φ : ℝ × ℝ → Vec4 := fun z => x + z.1 • u + z.2 • v
    let Z : ℝ × ℝ → Vec4 := fun _ => w
    have hΦ_sm : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).add
        (contDiff_snd.smul contDiff_const)
    have hZ_sm : ContDiff ℝ (⊤ : ℕ∞) Z := contDiff_const
    have hΦ_maps : MapsTo Φ U E := by
      intro z hz
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : Φ z - x = z.1 • u + z.2 • v := by dsimp [Φ]; abel
      rw [hdiff]
      have h1 : ‖z.1 • u + z.2 • v‖ ≤ |z.1| * ‖u‖ + |z.2| * ‖v‖ := by
        calc ‖z.1 • u + z.2 • v‖ ≤ ‖z.1 • u‖ + ‖z.2 • v‖ := norm_add_le _ _
          _ = |z.1| * ‖u‖ + |z.2| * ‖v‖ := by simp [norm_smul]
      have hz1 : |z.1| < ε₁ := abs_lt.mpr hz.1
      have hz2 : |z.2| < ε₁ := abs_lt.mpr hz.2
      have h2 : |z.1| * ‖u‖ + |z.2| * ‖v‖ < ε₁ * (‖u‖ + ‖v‖ + 1) := by
        nlinarith [norm_nonneg u, norm_nonneg v]
      have h3 : ε₁ * (‖u‖ + ‖v‖ + 1) = r / 2 := by
        dsimp [ε₁]
        field_simp [ne_of_gt (show 0 < ‖u‖ + ‖v‖ + 1 by positivity)]
      linarith
    let F : ℝ × ℝ → ℝ := fun z => bilinForm4 (g (Φ z)) (Z z) (Z z)
    have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F U := by
      unfold F bilinForm4
      refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
      have hg_ab : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => g (Φ z) a b) U :=
        (hg_sm a b).comp hΦ_sm.contDiffOn hΦ_maps
      exact (hg_ab.mul (contDiffOn_const (c := w a))).mul (contDiffOn_const (c := w b))
    have hΦ_diff : Differentiable ℝ Φ :=
      (hΦ_sm.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero
    have hdu : ∀ z ∈ U, deriv (fun u' => F (z.1, u')) z.2 =
        2 * bilinForm4 (g (Φ z)) (covDerivTau4 g Φ Z z.1 z.2) w := by
      intro z hz
      have hd_Φ : DifferentiableAt ℝ (fun u' => Φ (z.1, u')) z.2 :=
        (hasDerivAt_prod_snd (hΦ_diff z)).differentiableAt
      have hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hΦ_maps hz)
        hd_Φ (differentiableAt_const w) (differentiableAt_const w)
      have hsym := bilinForm4_symm_of_isSymm (hg_lor (Φ z) (hΦ_maps hz)).isSymm
        w (covDerivTau4 g Φ Z z.1 z.2)
      rw [hd.deriv]
      change bilinForm4 (g (Φ z)) (covDerivTau4 g Φ Z z.1 z.2) w +
          bilinForm4 (g (Φ z)) w (covDerivTau4 g Φ Z z.1 z.2) = _
      linarith [hsym]
    have hde : ∀ z ∈ U, deriv (fun e => F (e, z.2)) z.1 =
        2 * bilinForm4 (g (Φ z)) (covDerivEps4 g Φ Z z.1 z.2) w := by
      intro z hz
      have hd_Φ : DifferentiableAt ℝ (fun e => Φ (e, z.2)) z.1 :=
        (hasDerivAt_prod_fst (hΦ_diff z)).differentiableAt
      have hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hΦ_maps hz)
        hd_Φ (differentiableAt_const w) (differentiableAt_const w)
      have hsym := bilinForm4_symm_of_isSymm (hg_lor (Φ z) (hΦ_maps hz)).isSymm
        w (covDerivEps4 g Φ Z z.1 z.2)
      rw [hd.deriv]
      change bilinForm4 (g (Φ z)) (covDerivEps4 g Φ Z z.1 z.2) w +
          bilinForm4 (g (Φ z)) w (covDerivEps4 g Φ Z z.1 z.2) = _
      linarith [hsym]
    have hev_e : (fun e => deriv (fun u' => F (e, u')) 0) =ᶠ[𝓝 0]
        (fun e => 2 * bilinForm4 (g (Φ (e, 0))) (covDerivTau4 g Φ Z e 0) w) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₁) ε₁)]
        with e he
      exact hdu (e, 0) ⟨he, ⟨by linarith, by linarith⟩⟩
    have hev_u : (fun u' => deriv (fun e => F (e, u')) 0) =ᶠ[𝓝 0]
        (fun u' => 2 * bilinForm4 (g (Φ (0, u'))) (covDerivEps4 g Φ Z 0 u') w) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₁) ε₁)]
        with u' hu'
      exact hde (0, u') ⟨⟨by linarith, by linarith⟩, hu'⟩
    have hcovT_sm := contDiffOn_covDerivTau4 hE hg_sm hg_lor hU_open hΦ_sm.contDiffOn
      hZ_sm.contDiffOn hΦ_maps
    have hcovE_sm := contDiffOn_covDerivEps4 hE hg_sm hg_lor hU_open hΦ_sm.contDiffOn
      hZ_sm.contDiffOn hΦ_maps
    have hd_e2 := (hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hΦ_maps h0U)
      (hasDerivAt_prod_fst (hΦ_diff (0, 0))).differentiableAt
      (hasDerivAt_prod_fst (((hcovT_sm.contDiffAt (hU_open.mem_nhds h0U)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
      (differentiableAt_const w)).const_mul 2
    have hd_u2 := (hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hΦ_maps h0U)
      (hasDerivAt_prod_snd (hΦ_diff (0, 0))).differentiableAt
      (hasDerivAt_prod_snd (((hcovE_sm.contDiffAt (hU_open.mem_nhds h0U)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
      (differentiableAt_const w)).const_mul 2
    have hmix := mixed_partial_symm_at hU_open hF_sm h0U
    rw [hev_e.deriv_eq, hd_e2.deriv, hev_u.deriv_eq, hd_u2.deriv] at hmix
    have hΦ00 : Φ (0, 0) = x := by simp [Φ]
    have hsym_cross := bilinForm4_symm_of_isSymm (hg_lor (Φ (0, 0)) (hΦ_maps h0U)).isSymm
      (covDerivTau4 g Φ Z 0 0) (covDerivEps4 g Φ Z 0 0)
    change 2 * (bilinForm4 (g (Φ (0, 0)))
          (covDerivEps4 g Φ (fun q => covDerivTau4 g Φ Z q.1 q.2) 0 0) w +
        bilinForm4 (g (Φ (0, 0))) (covDerivTau4 g Φ Z 0 0) (covDerivEps4 g Φ Z 0 0)) =
      2 * (bilinForm4 (g (Φ (0, 0)))
          (covDerivTau4 g Φ (fun q => covDerivEps4 g Φ Z q.1 q.2) 0 0) w +
        bilinForm4 (g (Φ (0, 0))) (covDerivEps4 g Φ Z 0 0) (covDerivTau4 g Φ Z 0 0)) at hmix
    have hdiff_zero :
        bilinForm4 (g (Φ (0, 0)))
          (covDerivEps4 g Φ (fun q => covDerivTau4 g Φ Z q.1 q.2) 0 0) w -
        bilinForm4 (g (Φ (0, 0)))
          (covDerivTau4 g Φ (fun q => covDerivEps4 g Φ Z q.1 q.2) 0 0) w = 0 := by
      linarith [hmix, hsym_cross]
    have hpE00 : partialEps4 Φ 0 0 = u := by
      unfold partialEps4
      have hd : HasDerivAt (fun e : ℝ => x + e • u + (0 : ℝ) • v) ((1 : ℝ) • u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
      rw [one_smul] at hd
      exact hd.deriv
    have hpT00 : partialTau4 Φ 0 0 = v := by
      unfold partialTau4
      have hd : HasDerivAt (fun u' : ℝ => x + (0 : ℝ) • u + u' • v) ((1 : ℝ) • v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      rw [one_smul] at hd
      exact hd.deriv
    have hcomm := fun σ => covDerivEps4_covDerivTau4_sub hE hg_sm hg_lor hU_open
      hΦ_sm.contDiffOn hZ_sm.contDiffOn hΦ_maps h0U σ
    have hsub_bil :
        bilinForm4 (g (Φ (0, 0)))
          (covDerivEps4 g Φ (fun q => covDerivTau4 g Φ Z q.1 q.2) 0 0) w -
        bilinForm4 (g (Φ (0, 0)))
          (covDerivTau4 g Φ (fun q => covDerivEps4 g Φ Z q.1 q.2) 0 0) w =
        ∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          g x a σ * riemann4 g x σ b c d * w b * u c * v d * w a := by
      have hgsym : ∀ σ a : Fin 4, g x σ a = g x a σ :=
        fun σ a => metric_symm_entry_on hg_lor hx σ a
      unfold bilinForm4
      trans ∑ a : Fin 4, ∑ σ : Fin 4, g x a σ *
          (covDerivEps4 g Φ (fun q => covDerivTau4 g Φ Z q.1 q.2) 0 0 σ -
           covDerivTau4 g Φ (fun q => covDerivEps4 g Φ Z q.1 q.2) 0 0 σ) * w a
      · rw [hΦ00, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hgsym σ a]
        ring
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hcomm σ, hΦ00, hpE00, hpT00]
        dsimp only [Z]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by ring
    rw [← hsub_bil]
    exact hdiff_zero
  -- Collapse `u = basisVec4 μ`, `v = basisVec4 ν` in `hquad_zero` to a 3-index sum `(a, σ, b)`
  have hquad_uv : ∀ w : Vec4,
      (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
        g x a σ * riemann4 g x σ b μ ν * w b * w a) = 0 := by
    intro w
    have h0 := hquad_zero (basisVec4 μ) (basisVec4 ν) w
    have hcollapse :
        (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          g x a σ * riemann4 g x σ b c d * w b * basisVec4 μ c * basisVec4 ν d * w a) =
        ∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
          g x a σ * riemann4 g x σ b μ ν * w b * w a := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun b _ => ?_
      have hc : ∀ c : Fin 4,
          (∑ d : Fin 4, g x a σ * riemann4 g x σ b c d * w b * basisVec4 μ c * basisVec4 ν d * w a) =
          g x a σ * riemann4 g x σ b c ν * w b * basisVec4 μ c * w a := by
        intro c
        simp_rw [basisVec4_apply ν]
        simp
      simp_rw [hc, basisVec4_apply μ]
      simp
    rwa [hcollapse] at h0
  -- Polarize `w` across `basisVec4 β + basisVec4 ρ`, `basisVec4 β`, `basisVec4 ρ`
  have h_sum := hquad_uv (basisVec4 β + basisVec4 ρ)
  have h_β := hquad_uv (basisVec4 β)
  have h_ρ := hquad_uv (basisVec4 ρ)
  have hpol :
      (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
        g x a σ * riemann4 g x σ b μ ν * (basisVec4 β + basisVec4 ρ) b *
          (basisVec4 β + basisVec4 ρ) a) -
      (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
        g x a σ * riemann4 g x σ b μ ν * basisVec4 β b * basisVec4 β a) -
      (∑ a : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 4,
        g x a σ * riemann4 g x σ b μ ν * basisVec4 ρ b * basisVec4 ρ a) =
      (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) +
      (∑ σ : Fin 4, g x ρ σ * riemann4 g x σ β μ ν) := by
    have hadd : ∀ α : Fin 4, (basisVec4 β + basisVec4 ρ) α = basisVec4 β α + basisVec4 ρ α :=
      fun _ => rfl
    trans ∑ σ : Fin 4,
        ((∑ a : Fin 4, ∑ b : Fin 4, g x a σ * riemann4 g x σ b μ ν *
            (basisVec4 β b * basisVec4 ρ a)) +
         (∑ a : Fin 4, ∑ b : Fin 4, g x a σ * riemann4 g x σ b μ ν *
            (basisVec4 ρ b * basisVec4 β a)))
    · simp_rw [hadd]
      simp only [Fin.sum_univ_four]
      ring
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 : (∑ a : Fin 4, ∑ b : Fin 4, g x a σ * riemann4 g x σ b μ ν *
          (basisVec4 β b * basisVec4 ρ a)) = g x ρ σ * riemann4 g x σ β μ ν := by
        simp_rw [basisVec4_apply β, basisVec4_apply ρ]
        simp
      have h2 : (∑ a : Fin 4, ∑ b : Fin 4, g x a σ * riemann4 g x σ b μ ν *
          (basisVec4 ρ b * basisVec4 β a)) = g x β σ * riemann4 g x σ ρ μ ν := by
        simp_rw [basisVec4_apply ρ, basisVec4_apply β]
        simp
      rw [h1, h2, add_comm]
  linarith [h_sum, h_β, h_ρ, hpol]

/-- Completeness relation `(g x)⁻¹ ρ μ = -K^ρ K^μ + ∑_{i=1}^3 E_i^ρ E_i^μ` for any `g_x`-orthonormal
Lorentzian frame `(K, E_0, E_1, E_2)` at `x ∈ E`. -/
lemma orthonormal_inv_metric_eq {E : Set Vec4} {g : Sym2Field4}
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E)
    {K : Vec4} {E_fr : Fin 3 → Vec4}
    (hKK : bilinForm4 (g x) K K = -1)
    (hEK : ∀ i : Fin 3, bilinForm4 (g x) (E_fr i) K = 0)
    (hEE : ∀ i j : Fin 3, bilinForm4 (g x) (E_fr i) (E_fr j) = if i = j then 1 else 0) :
    ∀ ρ μ : Fin 4, (g x)⁻¹ ρ μ = -K ρ * K μ + ∑ i : Fin 3, E_fr i ρ * E_fr i μ := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun α a => Fin.cases (K α) (fun i => E_fr i α) a
  let colP : Fin 4 → Vec4 := fun c => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun α => P α c
  have hcolP_apply : ∀ (c α : Fin 4), colP c α = P α c := fun _ _ => rfl
  have hKE : ∀ j : Fin 3, bilinForm4 (g x) K (E_fr j) = 0 := by
    intro j
    rw [bilinForm4_symm_of_isSymm (hg_lor x hx).isSymm K (E_fr j)]
    exact hEK j
  have hPgP : Pᵀ * g x * P = minkowskiMat4 := by
    ext a b
    have hentry : (Pᵀ * g x * P) a b = bilinForm4 (g x) (colP a) (colP b) := by
      unfold bilinForm4
      simp_rw [hcolP_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hentry]
    refine Fin.cases ?_ (fun i => ?_) a
    · refine Fin.cases ?_ (fun j => ?_) b
      · have hK_eq : colP 0 = K := by ext α; rfl
        rw [hK_eq, hKK]
        simp [minkowskiMat4]
      · have hK_eq : colP 0 = K := by ext α; rfl
        have hE_eq : colP j.succ = E_fr j := by ext β; rfl
        rw [hK_eq, hE_eq, hKE j, minkowskiMat4,
          Matrix.diagonal_apply_ne _ (ne_comm.mp (Fin.succ_ne_zero j))]
    · refine Fin.cases ?_ (fun j => ?_) b
      · have hE_eq : colP i.succ = E_fr i := by ext α; rfl
        have hK_eq : colP 0 = K := by ext β; rfl
        rw [hE_eq, hK_eq, hEK i, minkowskiMat4,
          Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i)]
      · have hEi : colP i.succ = E_fr i := by ext α; rfl
        have hEj : colP j.succ = E_fr j := by ext β; rfl
        rw [hEi, hEj, hEE i j]
        fin_cases i <;> fin_cases j <;> simp [minkowskiMat4]
  have hη_sq : minkowskiMat4 * minkowskiMat4 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [minkowskiMat4, Matrix.mul_apply, Fin.sum_univ_four]
  have hη_det : minkowskiMat4.det = -1 := by
    simp [minkowskiMat4, Matrix.det_diagonal, Fin.prod_univ_four]
  have hPT_unit : IsUnit Pᵀ.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have hd := congrArg Matrix.det hPgP
    rw [Matrix.det_mul, Matrix.det_mul, hzero, zero_mul, zero_mul, hη_det] at hd
    norm_num at hd
  have hg_unit : IsUnit (g x).det :=
    isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor x hx).det_neg)
  have hleft : Pᵀ * (g x * (P * minkowskiMat4 * Pᵀ)) = Pᵀ := by
    calc Pᵀ * (g x * (P * minkowskiMat4 * Pᵀ))
        = (Pᵀ * g x * P) * minkowskiMat4 * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = minkowskiMat4 * minkowskiMat4 * Pᵀ := by rw [hPgP]
      _ = 1 * Pᵀ := by rw [hη_sq]
      _ = Pᵀ := Matrix.one_mul Pᵀ
  have hginv_right : g x * (P * minkowskiMat4 * Pᵀ) = 1 := by
    have h1 := congrArg (fun M => (Pᵀ)⁻¹ * M) hleft
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Pᵀ hPT_unit, Matrix.one_mul] at h1
  have hinv_eq : (g x)⁻¹ = P * minkowskiMat4 * Pᵀ := by
    have h1 := congrArg (fun M => (g x)⁻¹ * M) hginv_right
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (g x) hg_unit, Matrix.one_mul,
      Matrix.mul_one] at h1
    exact h1.symm
  intro ρ μ
  rw [hinv_eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ]
  have h0 : (∑ c : Fin 4, P ρ c * minkowskiMat4 c 0) * P μ 0 = -K ρ * K μ := by
    rw [Fin.sum_univ_succ]
    have hne : ∀ j : Fin 3, minkowskiMat4 j.succ 0 = 0 :=
      fun j => Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j)
    simp [P, minkowskiMat4, hne]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc_sum : (∑ c : Fin 4, P ρ c * minkowskiMat4 c i.succ) = E_fr i ρ := by
    rw [Fin.sum_univ_succ]
    have h0i : minkowskiMat4 0 i.succ = 0 :=
      Matrix.diagonal_apply_ne _ (ne_comm.mp (Fin.succ_ne_zero i))
    rw [h0i, mul_zero, zero_add]
    have hdiag_i : ∀ j : Fin 3,
        P ρ j.succ * minkowskiMat4 j.succ i.succ = if j = i then E_fr i ρ else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        have h1 : minkowskiMat4 j.succ j.succ = 1 := by
          fin_cases j <;> simp [minkowskiMat4]
        simp [P, h1]
      · have h0' : minkowskiMat4 j.succ i.succ = 0 :=
          Matrix.diagonal_apply_ne _ (Fin.succ_inj.ne.mpr hji)
        simp [hji, h0']
    simp_rw [hdiag_i]
    simp
  rw [hc_sum]
  rfl

/-- **Orthonormal Frame Trace of Tidal Curvature Equals Ricci**:
For any `g_x`-orthonormal Lorentzian frame `(K, E_0, E_1, E_2)` at `x ∈ E`
(`g(K, K) = -1`, `g(E_i, K) = 0`, `g(E_i, E_j) = δ_{ij}`),
`∑_{i=0}^2 tidalCurv4 g x (E_fr i) K = ricciQuadForm4 g x K`. -/
theorem sum_tidalCurv4_orthonormal_eq_ricciQuadForm4 {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E) {x : Vec4} (hx : x ∈ E)
    {K : Vec4} {E_fr : Fin 3 → Vec4}
    (hKK : bilinForm4 (g x) K K = -1)
    (hEK : ∀ i : Fin 3, bilinForm4 (g x) (E_fr i) K = 0)
    (hEE : ∀ i j : Fin 3, bilinForm4 (g x) (E_fr i) (E_fr j) = if i = j then 1 else 0) :
    (∑ i : Fin 3, tidalCurv4 g x (E_fr i) K) = ricciQuadForm4 g x K := by
  have hframe : ∀ ρ μ : Fin 4,
      (∑ i : Fin 3, E_fr i ρ * E_fr i μ) = (g x)⁻¹ ρ μ + K ρ * K μ := by
    intro ρ μ
    linarith [orthonormal_inv_metric_eq hg_lor hx hKK hEK hEE ρ μ]
  unfold tidalCurv4
  trans -∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) *
        ((∑ i : Fin 3, E_fr i ρ * E_fr i μ) * K β * K ν)
  · rw [← Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    trans ∑ ρ : Fin 4, ∑ i : Fin 3, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        g x β σ * riemann4 g x σ ρ μ ν * K β * E_fr i ρ * E_fr i μ * K ν
    · trans ∑ i : Fin 3, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          g x β σ * riemann4 g x σ ρ μ ν * K β * E_fr i ρ * E_fr i μ * K ν
      · refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [Fin.sum_univ_three, Fin.sum_univ_four]
      ring
  simp_rw [hframe]
  have hskew1 : ∀ β ρ μ ν : Fin 4,
      (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) =
        -(∑ σ : Fin 4, g x ρ σ * riemann4 g x σ β μ ν) := by
    intro β ρ μ ν
    linarith [riemannLower4_skew_first_two hE hg_sm hg_lor hx β ρ μ ν]
  -- Split off `K ρ * K μ * K ν`, which vanishes by `riemann4_skew_last_two`
  have hkill_K :
      (∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) * ((K ρ * K μ) * K β * K ν)) = 0 := by
    have hlast : ∀ σ ρ : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, riemann4 g x σ ρ μ ν * K μ * K ν) = 0 := by
      intro σ ρ
      have h10 := riemann4_skew_last_two g x σ ρ 1 0
      have h20 := riemann4_skew_last_two g x σ ρ 2 0
      have h30 := riemann4_skew_last_two g x σ ρ 3 0
      have h21 := riemann4_skew_last_two g x σ ρ 2 1
      have h31 := riemann4_skew_last_two g x σ ρ 3 1
      have h32 := riemann4_skew_last_two g x σ ρ 3 2
      have h00 := riemann4_skew_last_two g x σ ρ 0 0
      have h11 := riemann4_skew_last_two g x σ ρ 1 1
      have h22 := riemann4_skew_last_two g x σ ρ 2 2
      have h33 := riemann4_skew_last_two g x σ ρ 3 3
      simp only [Fin.sum_univ_four]
      linarith
    refine Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun ρ _ => ?_
    trans ∑ σ : Fin 4,
        g x β σ * K β * K ρ * (∑ μ : Fin 4, ∑ ν : Fin 4, riemann4 g x σ ρ μ ν * K μ * K ν)
    · simp only [Fin.sum_univ_four]
      ring
    · simp_rw [hlast, mul_zero, sum_const_zero]
  trans -∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) * ((g x)⁻¹ ρ μ * K β * K ν)
  · have hadd :
        (∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) *
            (((g x)⁻¹ ρ μ + K ρ * K μ) * K β * K ν)) =
        (∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) * ((g x)⁻¹ ρ μ * K β * K ν)) +
        (∑ β : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ σ : Fin 4, g x β σ * riemann4 g x σ ρ μ ν) * ((K ρ * K μ) * K β * K ν)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hadd, hkill_K, add_zero]
  · simp_rw [hskew1]
    have hu : IsUnit (g x).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hg_lor x hx).det_neg)
    have hinv : (g x)⁻¹ * g x = 1 := Matrix.nonsing_inv_mul (g x) hu
    have hsym_inv : ∀ ρ μ : Fin 4, (g x)⁻¹ ρ μ = (g x)⁻¹ μ ρ := by
      intro ρ μ
      have hsym_mat : (g x)⁻¹ᵀ = (g x)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, (hg_lor x hx).isSymm]
      have h := congr_fun (congr_fun hsym_mat μ) ρ
      simpa [Matrix.transpose_apply] using h
    have hcol : ∀ μ σ : Fin 4,
        (∑ ρ : Fin 4, (g x)⁻¹ ρ μ * g x ρ σ) = if μ = σ then 1 else 0 := by
      intro μ σ
      have h1 : (∑ ρ : Fin 4, (g x)⁻¹ ρ μ * g x ρ σ) = ((g x)⁻¹ * g x) μ σ := by
        simp only [Matrix.mul_apply, hsym_inv]
      rw [h1, hinv, Matrix.one_apply]
    trans ∑ β : Fin 4, ∑ ν : Fin 4,
        (∑ μ : Fin 4, ∑ σ : Fin 4,
          (∑ ρ : Fin 4, (g x)⁻¹ ρ μ * g x ρ σ) * riemann4 g x σ β μ ν) * K β * K ν
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Fin.sum_univ_four]
      ring
    · unfold ricciQuadForm4 ricci4
      congr 1; ext β; congr 1; ext ν
      congr 2
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h2 : ∀ σ ∈ (Finset.univ : Finset (Fin 4)),
          (∑ ρ : Fin 4, (g x)⁻¹ ρ μ * g x ρ σ) * riemann4 g x σ β μ ν =
            (if μ = σ then (1 : ℝ) else 0) * riemann4 g x σ β μ ν := by
        intro σ _
        rw [hcol μ σ]
      rw [Finset.sum_congr rfl h2]
      simp

/-! #### Second Derivative Test and Covariant Second Variation of Proper Time -/

lemma second_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {d₂ : ℝ}
    (hmax : IsLocalMax f 0)
    (hdiff : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ f u)
    (hd1 : deriv f 0 = 0)
    (hd2 : HasDerivAt (deriv f) d₂ 0) :
    d₂ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hlim := hasDerivAt_iff_tendsto_slope_zero.mp hd2
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlim (d₂ / 2) (half_pos hpos)
  rcases Metric.eventually_nhds_iff.mp hmax with ⟨δ₂, hδ₂_pos, hδ₂⟩
  rcases Metric.eventually_nhds_iff.mp hdiff with ⟨δ₃, hδ₃_pos, hδ₃⟩
  let r : ℝ := min δ₁ (min δ₂ δ₃) / 2
  have hmin_pos : 0 < min δ₁ (min δ₂ δ₃) := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  have hr_pos : 0 < r := half_pos hmin_pos
  have hr_lt₁ : r < δ₁ := lt_of_lt_of_le (half_lt_self hmin_pos) (min_le_left _ _)
  have hr_lt₂ : r < δ₂ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt₃ : r < δ₃ :=
    lt_of_lt_of_le (half_lt_self hmin_pos) ((min_le_right _ _).trans (min_le_right _ _))
  have hcont : ContinuousOn f (Icc 0 r) := by
    intro u hu
    have hd : dist u 0 < δ₃ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 hr_lt₃
    exact (hδ₃ hd).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ u ∈ Set.Ioo 0 r, 0 < deriv f u := by
    intro u hu
    have hd : dist u 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2.trans hr_lt₁
    have h1 := hδ₁ (ne_of_gt hu.1) hd
    rw [Real.dist_eq] at h1
    have h2 := (abs_lt.mp h1).1
    rw [smul_eq_mul, zero_add, hd1, sub_zero] at h2
    have h3 : d₂ / 2 < deriv f u / u := by
      have hq : u⁻¹ * deriv f u = deriv f u / u := by ring
      rw [← hq]
      linarith
    have h4 := (lt_div_iff₀ hu.1).mp h3
    nlinarith [hu.1]
  have hsmono : StrictMonoOn f (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont ?_
    intro u hu
    rw [interior_Icc] at hu
    exact hderiv_pos u hu
  have hlt : f 0 < f r := hsmono ⟨le_rfl, le_of_lt hr_pos⟩ ⟨le_of_lt hr_pos, le_rfl⟩ hr_pos
  have hle : f r ≤ f 0 := by
    apply hδ₂
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt₂
  linarith

/-- **Covariant Second Variation of Proper Time Along a Unit-Speed Geodesic**:
For any smooth 2-parameter timelike variation `Φ : (-ε₀, ε₀) × (-δ, L + δ) → E` whose base curve
`γ(τ) = Φ(0, τ)` has unit speed `g(γ̇, γ̇) = -1` on `(-δ, L + δ)` and `D_τ γ̇ = 0` on `[0, L]`,
with variation field `V(τ) = (∂_ε Φ)(0, τ)` and endpoint acceleration
`A_ε(τ) = (D_ε ∂_ε Φ)(0, τ)`:
`𝓛(ε) = pieceProperTime4 g 0 L (fun τ => Φ (ε, τ))` is differentiable on `(-ε₀, ε₀)` and satisfies
`(d²/dε²)|_{ε=0} 𝓛 = -g(A_ε(L), γ̇(L)) + g(A_ε(0), γ̇(0)) + ∫_0^L (-g(D_τ V, D_τ V) - g(D_τ V, γ̇)² + 𝓡(V, γ̇)) dτ`. -/
theorem hasDerivAt_second_properTime_geodesic_variation4
    {E : Set Vec4} (hE : IsOpen E)
    {g : Sym2Field4} (hg_sm : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) E)
    (hg_lor : IsLorentzianMetric4 g E)
    {L δ ε₀ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    {Φ : ℝ × ℝ → Vec4}
    (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)))
    (hmaps : MapsTo Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)) E)
    (htl : ∀ ε ∈ Set.Ioo (-ε₀) ε₀, ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (g (Φ (ε, τ))) (partialTau4 Φ ε τ) < 0)
    (hunit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (g (Φ (0, τ))) (partialTau4 Φ 0 τ) = -1)
    (hgeo : ∀ τ ∈ Icc 0 L,
      covDerivAlongCurve4 g (fun u => Φ (0, u)) (deriv (fun u => Φ (0, u))) τ = 0) :
    let γ : ℝ → Vec4 := fun τ => Φ (0, τ)
    let V : ℝ → Vec4 := fun τ => partialEps4 Φ 0 τ
    let A_ε : ℝ → Vec4 := fun τ => covDerivEps4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ
    let 𝓛 : ℝ → ℝ := fun ε => pieceProperTime4 g 0 L (fun τ => Φ (ε, τ))
    (∀ ε ∈ Set.Ioo (-ε₀) ε₀, DifferentiableAt ℝ 𝓛 ε) ∧
    HasDerivAt (deriv 𝓛)
      (-bilinForm4 (g (γ L)) (A_ε L) (deriv γ L) +
       bilinForm4 (g (γ 0)) (A_ε 0) (deriv γ 0) +
       ∫ τ in (0 : ℝ)..L,
         (-quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) -
          (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2 +
          tidalCurv4 g (γ τ) (V τ) (deriv γ τ))) 0 := by
  intro γ V A_ε 𝓛
  let U : Set (ℝ × ℝ) := Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ) (L + δ)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, by linarith⟩
  let Q : ℝ × ℝ → ℝ := fun z => quadForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2)
  have hQ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Q U := contDiffOn_quadForm4_surface hg_sm hU_open hΦ hmaps
  let F : ℝ × ℝ → ℝ := fun z => Real.sqrt (-Q z)
  have hF_sm : ContDiffOn ℝ (⊤ : ℕ∞) F U := by
    intro z hz
    have hQ_neg : Q z < 0 := htl z.1 hz.1 z.2 hz.2
    exact (((hQ_sm.contDiffAt (hU_open.mem_nhds hz)).neg).sqrt
      (ne_of_gt (neg_pos.mpr hQ_neg))).contDiffWithinAt
  let F₁ : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (1, 0)
  have hF₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) F₁ U :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
      (hF_sm.fderiv_of_isOpen hU_open (by simp))
  have hF₁_eq : ∀ z ∈ U, deriv (fun e => F (e, z.2)) z.1 = F₁ z := by
    intro z hz
    have hd : DifferentiableAt ℝ F z :=
      ((hF_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    exact (hasDerivAt_prod_fst hd).deriv
  have hIcc_sub : Icc 0 L ⊆ Set.Ioo (-δ) (L + δ) :=
    fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  -- First derivative of `𝓛` for ALL `ε ∈ (-ε₀, ε₀)`
  have h𝓛_hd_all : ∀ ε ∈ Set.Ioo (-ε₀) ε₀,
      HasDerivAt 𝓛 (∫ τ in (0 : ℝ)..L, F₁ (ε, τ)) ε := by
    intro ε hε
    have hd := hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := L)
      (le_of_lt hL) hε₀ hδ (by simpa [U, zero_sub] using hF_sm) hε
    have hcongr : (∫ τ in (0 : ℝ)..L, deriv (fun e => F (e, τ)) ε) =
        ∫ τ in (0 : ℝ)..L, F₁ (ε, τ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le (le_of_lt hL)] at hτ
      exact hF₁_eq (ε, τ) ⟨hε, hIcc_sub hτ⟩
    rw [hcongr] at hd
    exact hd
  refine ⟨fun ε hε => (h𝓛_hd_all ε hε).differentiableAt, ?_⟩
  -- Second derivative of `𝓛` at `ε = 0` via differentiation under the integral sign on `F₁`
  have hIdiff2 := hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := L)
    (le_of_lt hL) hε₀ hδ (by simpa [U, zero_sub] using hF₁_sm) h0_mem
  have hev_d𝓛 : deriv 𝓛 =ᶠ[𝓝 0] (fun ε => ∫ τ in (0 : ℝ)..L, F₁ (ε, τ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with ε hε
    exact (h𝓛_hd_all ε hε).deriv
  have hd2_raw : HasDerivAt (deriv 𝓛) (∫ τ in (0 : ℝ)..L, deriv (fun e => F₁ (e, τ)) 0) 0 :=
    hIdiff2.congr_of_eventuallyEq hev_d𝓛
  -- Identify `F₁(e, τ) = -N(e, τ) / F(e, τ)` on `U` where `N(e, τ) = g_Φ(D_τ ∂_ε Φ, ∂_τ Φ)`
  have hpE_sm := contDiffOn_partialEps4 hU_open hΦ
  have hpT_sm := contDiffOn_partialTau4 hU_open hΦ
  have hcovT_V_sm := contDiffOn_covDerivTau4 hE hg_sm hg_lor hU_open hΦ hpE_sm hmaps
  let N : ℝ × ℝ → ℝ := fun z =>
    bilinForm4 (g (Φ z)) (covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) z.1 z.2)
      (partialTau4 Φ z.1 z.2)
  have hF₁_quot : ∀ z ∈ U, F₁ z = -N z / F z := by
    intro z hz
    rw [← hF₁_eq z hz]
    have hΦ_e_diff : DifferentiableAt ℝ (fun e => Φ (e, z.2)) z.1 :=
      (hasDerivAt_prod_fst (((hΦ.contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
    have hpT_e_diff : DifferentiableAt ℝ (fun e => partialTau4 Φ e z.2) z.1 :=
      (hasDerivAt_prod_fst (((hpT_sm.contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
    have hQ_hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hmaps hz)
      hΦ_e_diff hpT_e_diff hpT_e_diff
    have htor := covDerivEps4_partialTau_eq_covDerivTau4_partialEps hE hg_lor hU_open hΦ hz (hmaps hz)
    have hsym := bilinForm4_symm_of_isSymm (hg_lor (Φ z) (hmaps hz)).isSymm
      (partialTau4 Φ z.1 z.2) (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) z.1 z.2)
    have hQ_val :
        bilinForm4 (g (Φ z))
          (covDerivAlongCurve4 g (fun e => Φ (e, z.2)) (fun e => partialTau4 Φ e z.2) z.1)
          (partialTau4 Φ z.1 z.2) +
        bilinForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2)
          (covDerivAlongCurve4 g (fun e => Φ (e, z.2)) (fun e => partialTau4 Φ e z.2) z.1) =
        2 * N z := by
      change bilinForm4 (g (Φ z)) (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) z.1 z.2)
          (partialTau4 Φ z.1 z.2) +
        bilinForm4 (g (Φ z)) (partialTau4 Φ z.1 z.2)
          (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) z.1 z.2) = 2 * N z
      rw [hsym, htor]
      dsimp [N]
      ring
    rw [hQ_val] at hQ_hd
    have hQ_neg : Q z < 0 := htl z.1 hz.1 z.2 hz.2
    have hnegQ_hd : HasDerivAt (fun e => -Q (e, z.2)) (-(2 * N z)) z.1 := hQ_hd.neg
    have hF_hd := hnegQ_hd.sqrt (ne_of_gt (neg_pos.mpr hQ_neg))
    change HasDerivAt (fun e => F (e, z.2)) _ z.1 at hF_hd
    rw [hF_hd.deriv]
    dsimp [F]
    have hsqrt_ne : Real.sqrt (-Q z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (neg_pos.mpr hQ_neg))
    field_simp [hsqrt_ne]
  -- Pointwise second derivative `(∂_e F₁)(0, τ)` for `τ ∈ (-δ, L + δ)`
  have hpt_d2 : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      deriv (fun e => F₁ (e, τ)) 0 =
        -bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ) -
        quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) -
        (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2 +
        tidalCurv4 g (γ τ) (V τ) (deriv γ τ) := by
    intro τ hτ
    have hz : ((0 : ℝ), τ) ∈ U := ⟨h0_mem, hτ⟩
    have hev_q : (fun e => F₁ (e, τ)) =ᶠ[𝓝 0] (fun e => -N (e, τ) / F (e, τ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with e he
      exact hF₁_quot (e, τ) ⟨he, hτ⟩
    have hΦ_e_diff : DifferentiableAt ℝ (fun e => Φ (e, τ)) 0 :=
      (hasDerivAt_prod_fst (((hΦ.contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
    have hcovT_e_diff : DifferentiableAt ℝ
        (fun e => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) e τ) 0 :=
      (hasDerivAt_prod_fst (((hcovT_V_sm.contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
    have hpT_e_diff : DifferentiableAt ℝ (fun e => partialTau4 Φ e τ) 0 :=
      (hasDerivAt_prod_fst (((hpT_sm.contDiffAt (hU_open.mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero)).differentiableAt
    have hN_hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hmaps hz)
      hΦ_e_diff hcovT_e_diff hpT_e_diff
    have hF_0 : F (0, τ) = 1 := by
      dsimp [F, Q]
      rw [hunit τ hτ]
      norm_num
    have hN_0 : N (0, τ) = bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ) := rfl
    have hF_hd : HasDerivAt (fun e => F (e, τ)) (-N (0, τ)) 0 := by
      have hd : DifferentiableAt ℝ F (0, τ) :=
        ((hF_sm.contDiffAt (hU_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
      have h1 := hasDerivAt_prod_fst hd
      have hv : fderiv ℝ F (0, τ) (1, 0) = -N (0, τ) := by
        change F₁ (0, τ) = -N (0, τ)
        rw [hF₁_quot (0, τ) hz, hF_0, div_one]
      rwa [hv] at h1
    have hnegN_hd : HasDerivAt (fun e => -N (e, τ))
        (-(bilinForm4 (g (Φ (0, τ)))
            (covDerivAlongCurve4 g (fun e => Φ (e, τ))
              (fun e => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) e τ) 0)
            (partialTau4 Φ 0 τ) +
          bilinForm4 (g (Φ (0, τ))) (covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ)
            (covDerivAlongCurve4 g (fun e => Φ (e, τ)) (fun e => partialTau4 Φ e τ) 0))) 0 :=
      hN_hd.neg
    have hquot_hd := hnegN_hd.div hF_hd (by rw [hF_0]; exact one_ne_zero)
    change HasDerivAt (fun e => -N (e, τ) / F (e, τ)) _ 0 at hquot_hd
    rw [hev_q.deriv_eq, hquot_hd.deriv, hF_0]
    -- Simplify `covDerivEps4 (covDerivTau4 V)` via the surface Riemann commutator
    have htor := covDerivEps4_partialTau_eq_covDerivTau4_partialEps hE hg_lor hU_open hΦ hz (hmaps hz)
    have hcomm := fun σ => covDerivEps4_covDerivTau4_sub hE hg_sm hg_lor hU_open hΦ hpE_sm hmaps hz σ
    have hbil_comm :
        bilinForm4 (g (Φ (0, τ)))
          (covDerivAlongCurve4 g (fun e => Φ (e, τ))
            (fun e => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) e τ) 0)
          (partialTau4 Φ 0 τ) =
        bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ) -
          tidalCurv4 g (γ τ) (V τ) (deriv γ τ) := by
      have hsub_coord : ∀ σ : Fin 4,
          covDerivAlongCurve4 g (fun e => Φ (e, τ))
            (fun e => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) e τ) 0 σ =
          covDerivAlongCurve4 g γ A_ε τ σ +
            ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν := by
        intro σ
        have hc := hcomm σ
        change covDerivAlongCurve4 g (fun e => Φ (e, τ))
            (fun e => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) e τ) 0 σ -
          covDerivAlongCurve4 g γ A_ε τ σ =
          ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν at hc
        linarith
      unfold bilinForm4 tidalCurv4
      have hγ_pt : Φ (0, τ) = γ τ := rfl
      have hpT_pt : partialTau4 Φ 0 τ = deriv γ τ := rfl
      rw [hγ_pt, hpT_pt]
      simp_rw [hsub_coord]
      have hsplit_sum :
          (∑ σ : Fin 4, ∑ β : Fin 4, g (γ τ) σ β *
            (covDerivAlongCurve4 g γ A_ε τ σ +
              ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν) * deriv γ τ β) =
          (∑ σ : Fin 4, ∑ β : Fin 4, g (γ τ) σ β * covDerivAlongCurve4 g γ A_ε τ σ * deriv γ τ β) +
          (∑ β : Fin 4, ∑ σ : Fin 4, g (γ τ) β σ *
            (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν) * deriv γ τ β) := by
        rw [← Finset.sum_add_distrib]
        trans (∑ σ : Fin 4, ∑ β : Fin 4,
            g (γ τ) σ β * covDerivAlongCurve4 g γ A_ε τ σ * deriv γ τ β) +
          (∑ σ : Fin 4, ∑ β : Fin 4,
            g (γ τ) σ β * (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν) * deriv γ τ β)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun β _ => by ring
        · rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [metric_symm_entry_on hg_lor (hmaps hz) σ β]
      rw [hsplit_sum]
      have h5 :
          (∑ β : Fin 4, ∑ σ : Fin 4, g (γ τ) β σ *
            (∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              riemann4 g (γ τ) σ ρ μ ν * V τ ρ * V τ μ * deriv γ τ ν) * deriv γ τ β) =
          ∑ β : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            g (γ τ) β σ * riemann4 g (γ τ) σ ρ μ ν * deriv γ τ β * V τ ρ * V τ μ * deriv γ τ ν := by
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => by ring
      rw [h5]
      ring
    have hbil_quad :
        bilinForm4 (g (Φ (0, τ))) (covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ)
          (covDerivAlongCurve4 g (fun e => Φ (e, τ)) (fun e => partialTau4 Φ e τ) 0) =
        quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) := by
      change bilinForm4 (g (Φ (0, τ))) (covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ)
        (covDerivEps4 g Φ (fun w => partialTau4 Φ w.1 w.2) 0 τ) = _
      rw [htor]
      rfl
    rw [hbil_comm, hbil_quad, hN_0]
    ring
  -- Integrate `(d/dτ)[g(A_ε, γ̇)] = g(D_τ A_ε, γ̇)` (using `D_τ γ̇ = 0` on `[0, L]`)
  have hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)) :=
    hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩
  have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) (Set.Ioo (-δ) (L + δ)) :=
    hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) V (Set.Ioo (-δ) (L + δ)) :=
    hpE_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩
  have hAε_sm : ContDiffOn ℝ (⊤ : ℕ∞) A_ε (Set.Ioo (-δ) (L + δ)) :=
    (contDiffOn_covDerivEps4 hE hg_sm hg_lor hU_open hΦ hpE_sm hmaps).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun τ hτ => ⟨h0_mem, hτ⟩
  have hcovV_sm : ContDiffOn ℝ (⊤ : ℕ∞) (covDerivAlongCurve4 g γ V) (Set.Ioo (-δ) (L + δ)) := by
    have heq : Set.EqOn (covDerivAlongCurve4 g γ V)
        (fun τ => covDerivTau4 g Φ (fun w => partialEps4 Φ w.1 w.2) 0 τ)
        (Set.Ioo (-δ) (L + δ)) := fun _ _ => rfl
    exact (hcovT_V_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun τ hτ => ⟨h0_mem, hτ⟩).congr heq
  have hcovA_sm : ContDiffOn ℝ (⊤ : ℕ∞) (covDerivAlongCurve4 g γ A_ε) (Set.Ioo (-δ) (L + δ)) := by
    have hcovE_sm := contDiffOn_covDerivEps4 hE hg_sm hg_lor hU_open hΦ hpE_sm hmaps
    have hcovTE_sm := contDiffOn_covDerivTau4 hE hg_sm hg_lor hU_open hΦ hcovE_sm hmaps
    have heq : Set.EqOn (covDerivAlongCurve4 g γ A_ε)
        (fun τ => covDerivTau4 g Φ
          (fun w => covDerivEps4 g Φ (fun q => partialEps4 Φ q.1 q.2) w.1 w.2) 0 τ)
        (Set.Ioo (-δ) (L + δ)) := fun _ _ => rfl
    exact (hcovTE_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun τ hτ => ⟨h0_mem, hτ⟩).congr heq
  have hA_bdy_deriv : ∀ τ ∈ uIcc 0 L,
      HasDerivAt (fun u => bilinForm4 (g (γ u)) (A_ε u) (deriv γ u))
        (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le (le_of_lt hL)] at hτ
    have hτ_open : τ ∈ Set.Ioo (-δ) (L + δ) := hIcc_sub hτ
    have hd := hasDerivAt_bilinForm4_along_curve hE hg_sm hg_lor (hmaps ⟨h0_mem, hτ_open⟩)
      (((hγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
      (((hAε_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
      (((hdγ_sm.contDiffAt (isOpen_Ioo.mem_nhds hτ_open)).of_le (by simp)).differentiableAt one_ne_zero)
    have hz_geo : bilinForm4 (g (γ τ)) (A_ε τ) (covDerivAlongCurve4 g γ (deriv γ) τ) = 0 := by
      rw [hgeo τ hτ]
      unfold bilinForm4
      simp
    rw [hz_geo, add_zero] at hd
    exact hd
  have hbil_cont : ∀ (X Y : ℝ → Vec4),
      ContDiffOn ℝ (⊤ : ℕ∞) X (Set.Ioo (-δ) (L + δ)) →
      ContDiffOn ℝ (⊤ : ℕ∞) Y (Set.Ioo (-δ) (L + δ)) →
      ContinuousOn (fun τ => bilinForm4 (g (γ τ)) (X τ) (Y τ)) (Icc 0 L) := by
    intro X Y hX hY
    unfold bilinForm4
    refine continuousOn_finsetSum univ fun α _ => continuousOn_finsetSum univ fun β _ => ?_
    have hg_c : ContinuousOn (fun τ => g (γ τ) α β) (Icc 0 L) :=
      ((hg_sm α β).continuousOn.comp (hγ_sm.continuousOn.mono hIcc_sub)
        fun τ hτ => hmaps ⟨h0_mem, hIcc_sub hτ⟩)
    have hX_c : ContinuousOn (fun τ => X τ α) (Icc 0 L) :=
      ((contDiff_vec4_coord α).continuous.comp_continuousOn hX.continuousOn).mono hIcc_sub
    have hY_c : ContinuousOn (fun τ => Y τ β) (Icc 0 L) :=
      ((contDiff_vec4_coord β).continuous.comp_continuousOn hY.continuousOn).mono hIcc_sub
    exact (hg_c.mul hX_c).mul hY_c
  have htidal_cont : ContinuousOn
      (fun τ => tidalCurv4 g (γ τ) (V τ) (deriv γ τ)) (Icc 0 L) := by
    unfold tidalCurv4
    refine ContinuousOn.neg (continuousOn_finsetSum univ fun β _ =>
      continuousOn_finsetSum univ fun σ _ => continuousOn_finsetSum univ fun ρ _ =>
      continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_)
    have hg_c : ContinuousOn (fun τ => g (γ τ) β σ) (Icc 0 L) :=
      ((hg_sm β σ).continuousOn.comp (hγ_sm.continuousOn.mono hIcc_sub)
        fun τ hτ => hmaps ⟨h0_mem, hIcc_sub hτ⟩)
    have hr_c : ContinuousOn (fun τ => riemann4 g (γ τ) σ ρ μ ν) (Icc 0 L) :=
      ((contDiffOn_riemann4 hE hg_sm hg_lor σ ρ μ ν).continuousOn.comp
        (hγ_sm.continuousOn.mono hIcc_sub) fun τ hτ => hmaps ⟨h0_mem, hIcc_sub hτ⟩)
    have hKb : ContinuousOn (fun τ => deriv γ τ β) (Icc 0 L) :=
      ((contDiff_vec4_coord β).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hIcc_sub
    have hVr : ContinuousOn (fun τ => V τ ρ) (Icc 0 L) :=
      ((contDiff_vec4_coord ρ).continuous.comp_continuousOn hV_sm.continuousOn).mono hIcc_sub
    have hVm : ContinuousOn (fun τ => V τ μ) (Icc 0 L) :=
      ((contDiff_vec4_coord μ).continuous.comp_continuousOn hV_sm.continuousOn).mono hIcc_sub
    have hKn : ContinuousOn (fun τ => deriv γ τ ν) (Icc 0 L) :=
      ((contDiff_vec4_coord ν).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hIcc_sub
    exact ((((hg_c.mul hr_c).mul hKb).mul hVr).mul hVm).mul hKn
  have hint_A : IntervalIntegrable
      (fun τ => bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ)) volume 0 L :=
    (hbil_cont (covDerivAlongCurve4 g γ A_ε) (deriv γ) hcovA_sm hdγ_sm).intervalIntegrable_of_Icc
      (le_of_lt hL)
  have hint_rest : IntervalIntegrable
      (fun τ => -quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) -
        (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2 +
        tidalCurv4 g (γ τ) (V τ) (deriv γ τ)) volume 0 L := by
    have hc1 : ContinuousOn (fun τ => quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ)) (Icc 0 L) :=
      hbil_cont (covDerivAlongCurve4 g γ V) (covDerivAlongCurve4 g γ V) hcovV_sm hcovV_sm
    have hc2 : ContinuousOn
        (fun τ => (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2) (Icc 0 L) :=
      (hbil_cont (covDerivAlongCurve4 g γ V) (deriv γ) hcovV_sm hdγ_sm).pow 2
    exact ((hc1.neg.sub hc2).add htidal_cont).intervalIntegrable_of_Icc (le_of_lt hL)
  have hftc_A := intervalIntegral.integral_eq_sub_of_hasDerivAt hA_bdy_deriv hint_A
  have hcongr_d2 : (∫ τ in (0 : ℝ)..L, deriv (fun e => F₁ (e, τ)) 0) =
      -(∫ τ in (0 : ℝ)..L, bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ)) +
      (∫ τ in (0 : ℝ)..L,
        (-quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) -
         (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2 +
         tidalCurv4 g (γ τ) (V τ) (deriv γ τ))) := by
    have hint_A_neg : IntervalIntegrable
        (fun τ => -bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ A_ε τ) (deriv γ τ)) volume 0 L :=
      hint_A.neg
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint_A_neg hint_rest]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (le_of_lt hL)] at hτ
    rw [hpt_d2 τ (hIcc_sub hτ)]
    ring
  have hfinal_eq : (∫ τ in (0 : ℝ)..L, deriv (fun e => F₁ (e, τ)) 0) =
      -bilinForm4 (g (γ L)) (A_ε L) (deriv γ L) +
      bilinForm4 (g (γ 0)) (A_ε 0) (deriv γ 0) +
      ∫ τ in (0 : ℝ)..L,
        (-quadForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) -
         (bilinForm4 (g (γ τ)) (covDerivAlongCurve4 g γ V τ) (deriv γ τ)) ^ 2 +
         tidalCurv4 g (γ τ) (V τ) (deriv γ τ)) := by
    rw [hcongr_d2, hftc_A]
    ring
  rwa [hfinal_eq] at hd2_raw

/-! #### Free-Sphere Second-Variation Inequalities and Smooth Corner-Rounding Index Bound `(5)` -/

lemma covDerivAlongCurve4_smul_parallel {g : Sym2Field4} {γ E_vec : ℝ → Vec4}
    {f : ℝ → ℝ} {τ : ℝ}
    (hf : DifferentiableAt ℝ f τ)
    (hE : DifferentiableAt ℝ E_vec τ)
    (hpar : covDerivAlongCurve4 g γ E_vec τ = 0) :
    covDerivAlongCurve4 g γ (fun u => f u • E_vec u) τ = deriv f τ • E_vec τ := by
  ext σ
  have hpar_σ : deriv (fun u => E_vec u σ) τ +
      ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * E_vec τ ν = 0 := by
    have h := congrArg (fun v : Vec4 => v σ) hpar
    simpa [covDerivAlongCurve4_apply] using h
  have hd_prod : HasDerivAt (fun u => f u * E_vec u σ)
      (deriv f τ * E_vec τ σ + f τ * deriv (fun u => E_vec u σ) τ) τ := by
    have hdE : HasDerivAt (fun u => E_vec u σ) (deriv (fun u => E_vec u σ) τ) τ := by
      rw [deriv_coord_vec4 hE σ]
      exact (EuclideanSpace.proj σ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ hE.hasDerivAt
    exact hf.hasDerivAt.mul hdE
  simp only [covDerivAlongCurve4_apply]
  have hsmul_coord : (fun u => (f u • E_vec u) σ) = fun u => f u * E_vec u σ := rfl
  rw [hsmul_coord, hd_prod.deriv]
  change deriv f τ * E_vec τ σ + f τ * deriv (fun u => E_vec u σ) τ +
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * (f τ * E_vec τ ν) =
    deriv f τ * E_vec τ σ
  have hfactor :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * (f τ * E_vec τ ν)) =
      f τ * (∑ μ : Fin 4, ∑ ν : Fin 4,
        christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * E_vec τ ν) := by
    simp only [Fin.sum_univ_four]
    ring
  rw [hfactor]
  have hmul : f τ * (deriv (fun u => E_vec u σ) τ +
      ∑ μ : Fin 4, ∑ ν : Fin 4, christoffel4 g (γ τ) σ μ ν * deriv γ τ μ * E_vec τ ν) = 0 := by
    rw [hpar_σ, mul_zero]
  linarith

/-- Second-variation inequality along `γ` for a parallel unit spacelike vector field `E_vec`
initially tangent to a curve `α : (-ε₁, ε₁) → endSphere4 S R 0` (`α 0 = γ 0`, `α' 0 = E_vec 0`),
weighted by any smooth scalar profile `f : ℝ → ℝ` with `f 0 = 1` and `f L = 0`. -/
lemma free_sphere_single_index_bound (S : SmoothStationaryMassDOC4)
    {R s L δ ε₁ : ℝ} (hR : S.R_end < R)
    (hL_eq : sphereMaxTime4 S R s = L) (hL_pos : 0 < L) (hδ_pos : 0 < δ) (hε₁ : 0 < ε₁)
    {γ E_vec α : ℝ → Vec4}
    (hγ0_mem : γ 0 ∈ endSphere4 S R 0) (hγL_mem : γ L ∈ endSphere4 S R s)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (S.g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 S.ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 S.g 0 L γ = L)
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0)
    (hE_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_vec (Set.Ioo (-δ) (L + δ)))
    (hE_par : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ E_vec τ = 0)
    (hE_orth : ∀ τ ∈ Icc 0 L, bilinForm4 (S.g (γ τ)) (E_vec τ) (deriv γ τ) = 0)
    (hE_unit : ∀ τ ∈ Icc 0 L, quadForm4 (S.g (γ τ)) (E_vec τ) = 1)
    (hα_sm : ContDiffOn ℝ (⊤ : ℕ∞) α (Set.Ioo (-ε₁) ε₁))
    (hα0 : α 0 = γ 0) (hα_deriv0 : deriv α 0 = E_vec 0)
    (hα_mem : ∀ ε ∈ Set.Ioo (-ε₁) ε₁, α ε ∈ endSphere4 S R 0)
    {f : ℝ → ℝ} (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : f 0 = 1) (hfL : f L = 0) :
    0 ≤ -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g α (deriv α) 0) (deriv γ 0) +
        (∫ τ in (0 : ℝ)..L, (deriv f τ) ^ 2) -
        (∫ τ in (0 : ℝ)..L, (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let Φ : ℝ × ℝ → Vec4 := fun z =>
    γ z.2 + f z.2 • (α z.1 - γ 0) + (z.1 * f z.2) • (E_vec z.2 - E_vec 0)
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => γ z.2) (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
      hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => f z.2 • (α z.1 - γ 0))
        (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
      (hf_sm.comp contDiff_snd).contDiffOn.smul
        ((hα_sm.comp contDiff_fst.contDiffOn fun _ hz => hz.1).sub contDiffOn_const)
    have h3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1 * f z.2) • (E_vec z.2 - E_vec 0))
        (Set.Ioo (-ε₁) ε₁ ×ˢ I_dom) :=
      (contDiff_fst.mul (hf_sm.comp contDiff_snd)).contDiffOn.smul
        ((hE_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2).sub contDiffOn_const)
    exact (h1.add h2).add h3
  have hΦ0 : (fun τ => Φ (0, τ)) = γ := by
    funext τ
    simp [Φ, hα0]
  have hΦ0_pt : ∀ τ : ℝ, Φ (0, τ) = γ τ := congr_fun hΦ0
  have hpT0 : ∀ τ : ℝ, partialTau4 Φ 0 τ = deriv γ τ := by
    intro τ; unfold partialTau4; rw [hΦ0]
  obtain ⟨ε₀, δ₀, hε₀_pos, hε₀_lt, hδ₀_pos, hδ₀_lt, htube⟩ :=
    exists_timelike_variation_tube4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.ϑ_smooth hL_pos hδ_pos hε₁ hΦ_sm
      (fun τ hτ => by rw [hΦ0_pt τ]; exact hγ_maps (hI_sub hτ))
      (fun τ hτ => by rw [hΦ0_pt τ, hpT0 τ, (hγ_unit τ (hI_sub hτ)).1]; norm_num)
      (fun τ hτ => by rw [hΦ0_pt τ, hpT0 τ]; exact (hγ_unit τ (hI_sub hτ)).2)
  have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
    hΦ_sm.mono (Set.prod_mono
      (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have h2nd := hasDerivAt_second_properTime_geodesic_variation4 S.exteriorDomain_isOpen
    S.timelike_convergence.smooth S.timelike_convergence.lorentzian
    hL_pos hδ₀_pos hε₀_pos hΦ_sub
    (fun z hz => (htube z.1 hz.1 z.2 hz.2).1)
    (fun ε hε τ hτ => (htube ε hε τ hτ).2.1)
    (fun τ hτ => by
      rw [hΦ0_pt τ, hpT0 τ]
      exact (hγ_unit τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
    (fun τ hτ => by rw [hΦ0]; exact hgeo τ hτ)
  let 𝓛 : ℝ → ℝ := fun ε => pieceProperTime4 S.g 0 L (fun τ => Φ (ε, τ))
  have hlocmax : IsLocalMax 𝓛 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
      with ε hε
    dsimp [𝓛]
    rw [hΦ0, hγ_len]
    let c_ε : ℝ → Vec4 := fun τ => Φ (ε, τ)
    have hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 L c_ε := by
      refine ⟨hL_pos, ?_, ?_, ?_⟩
      · intro τ hτ
        exact (htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      · intro τ hτ
        have hz : (ε, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
          ⟨hε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
          (contDiff_const.prodMk contDiff_id).contDiffAt
      · intro τ hτ
        have hin := htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact ⟨le_of_lt hin.2.1, hin.2.2⟩
    have hε_in₁ : ε ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith [hε.1], by linarith [hε.2]⟩
    have hαE : α ε ∈ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0 (hα_mem ε hε_in₁)
    have hc0 : c_ε 0 = α ε := by
      dsimp [c_ε, Φ]
      rw [hf0, one_smul, sub_self, smul_zero, add_zero, add_sub_cancel]
    have hcL : c_ε L = γ L := by
      dsimp [c_ε, Φ]
      rw [hfL, zero_smul, mul_zero, zero_smul, add_zero, add_zero]
    let P_ε : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (α ε) (γ L) :=
      .snoc (.nil hαE) 0 L c_ε hpc hc0 hcL
    have hle1 := properTimeLength_le_lorentzDistance4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact P_ε
    have hle2 := lorentzDistance4_le_sphereMaxTime4 S hR (hα_mem ε hε_in₁) hγL_mem
    have hPlen : P_ε.properTimeLength = pieceProperTime4 S.g 0 L c_ε := by
      simp [P_ε, FutureCausalChainIn4.properTimeLength]
    linarith [hPlen, hle1, hle2, hL_eq]
  have hdiff_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ 𝓛 u := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
      with u hu
    exact h2nd.1 u hu
  have hd2_nonpos := second_deriv_nonpos_of_isLocalMax hlocmax hdiff_nhds
    hlocmax.deriv_eq_zero h2nd.2
  -- Evaluate `V`, `A_ε(0)`, and `A_ε(L)` explicitly
  have hV_eq : ∀ τ : ℝ, partialEps4 Φ 0 τ = f τ • E_vec τ := by
    intro τ
    unfold partialEps4
    have hα_d : HasDerivAt α (E_vec 0) 0 := by
      rw [← hα_deriv0]
      exact (((hα_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).of_le
        (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 : HasDerivAt (fun e : ℝ => f τ • (α e - γ 0)) (f τ • E_vec 0) 0 :=
      (hα_d.sub_const (γ 0)).const_smul (f τ)
    have hd2 : HasDerivAt (fun e : ℝ => (e * f τ) • (E_vec τ - E_vec 0))
        ((1 * f τ) • (E_vec τ - E_vec 0)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (f τ)).smul_const (E_vec τ - E_vec 0)
    have hd_all := (hd1.const_add (γ τ)).add hd2
    change HasDerivAt (fun e => Φ (e, τ)) _ 0 at hd_all
    rw [hd_all.deriv, one_mul, smul_sub]
    abel
  have hA0_eq : covDerivEps4 S.g Φ (fun w => partialEps4 Φ w.1 w.2) 0 0 =
      covDerivAlongCurve4 S.g α (deriv α) 0 := by
    unfold covDerivEps4 partialEps4
    have hcurve0 : (fun e => Φ (e, 0)) = α := by
      funext e
      dsimp [Φ]
      rw [hf0, one_smul, sub_self, smul_zero, add_zero, add_sub_cancel]
    have hdcurve0 : (fun e => deriv (fun e' => Φ (e', 0)) e) = deriv α := by
      funext e
      rw [hcurve0]
    rw [hcurve0, hdcurve0]
  have hAL_eq : covDerivEps4 S.g Φ (fun w => partialEps4 Φ w.1 w.2) 0 L = 0 := by
    unfold covDerivEps4 partialEps4
    have hcurveL : (fun e => Φ (e, L)) = fun _ => γ L := by
      funext e
      dsimp [Φ]
      rw [hfL, zero_smul, mul_zero, zero_smul, add_zero, add_zero]
    have hdcurveL : (fun e => deriv (fun e' => Φ (e', L)) e) = fun _ => (0 : Vec4) := by
      funext e
      rw [hcurveL, deriv_const]
    ext σ
    rw [covDerivAlongCurve4_apply, hcurveL, hdcurveL]
    simp
  have hV_fn : (fun τ => partialEps4 Φ 0 τ) = fun τ => f τ • E_vec τ := funext hV_eq
  -- Simplify the integral in `hd2_nonpos`
  have hcovV_pt : ∀ τ ∈ Icc 0 L,
      covDerivAlongCurve4 S.g γ (fun u => f u • E_vec u) τ = deriv f τ • E_vec τ := by
    intro τ hτ
    exact covDerivAlongCurve4_smul_parallel
      (hf_sm.differentiable one_ne_zero τ)
      (((hE_sm.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub hτ))).of_le (by simp)).differentiableAt
        one_ne_zero)
      (hE_par τ hτ)
  have hint_eq :
      (∫ τ in (0 : ℝ)..L,
        (-quadForm4 (S.g (Φ (0, τ)))
            (covDerivAlongCurve4 S.g (fun u => Φ (0, u)) (fun u => partialEps4 Φ 0 u) τ) -
         (bilinForm4 (S.g (Φ (0, τ)))
            (covDerivAlongCurve4 S.g (fun u => Φ (0, u)) (fun u => partialEps4 Φ 0 u) τ)
            (deriv (fun u => Φ (0, u)) τ)) ^ 2 +
         tidalCurv4 S.g (Φ (0, τ)) (partialEps4 Φ 0 τ) (deriv (fun u => Φ (0, u)) τ))) =
      -(∫ τ in (0 : ℝ)..L, (deriv f τ) ^ 2) +
      (∫ τ in (0 : ℝ)..L, (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) := by
    rw [hΦ0, hV_fn]
    have hint_df : IntervalIntegrable (fun τ => (deriv f τ) ^ 2) volume 0 L := by
      have hdf_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := hf_sm.deriv' (by simp)
      exact (hdf_sm.continuous.pow 2).intervalIntegrable 0 L
    have hint_tid : IntervalIntegrable
        (fun τ => (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) volume 0 L := by
      have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I_dom :=
        hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
      have hc_tid : ContinuousOn
          (fun τ => tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) (Icc 0 L) := by
        unfold tidalCurv4
        refine ContinuousOn.neg (continuousOn_finsetSum univ fun β _ =>
          continuousOn_finsetSum univ fun σ _ => continuousOn_finsetSum univ fun ρ _ =>
          continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_)
        have hg_c : ContinuousOn (fun τ => S.g (γ τ) β σ) (Icc 0 L) :=
          ((S.timelike_convergence.smooth β σ).continuousOn.comp
            (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
        have hr_c : ContinuousOn (fun τ => riemann4 S.g (γ τ) σ ρ μ ν) (Icc 0 L) :=
          ((contDiffOn_riemann4 S.exteriorDomain_isOpen S.timelike_convergence.smooth
            S.timelike_convergence.lorentzian σ ρ μ ν).continuousOn.comp
            (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
        have hKb : ContinuousOn (fun τ => deriv γ τ β) (Icc 0 L) :=
          ((contDiff_vec4_coord β).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
        have hEr : ContinuousOn (fun τ => E_vec τ ρ) (Icc 0 L) :=
          ((contDiff_vec4_coord ρ).continuous.comp_continuousOn hE_sm.continuousOn).mono hI_sub
        have hEm : ContinuousOn (fun τ => E_vec τ μ) (Icc 0 L) :=
          ((contDiff_vec4_coord μ).continuous.comp_continuousOn hE_sm.continuousOn).mono hI_sub
        have hKn : ContinuousOn (fun τ => deriv γ τ ν) (Icc 0 L) :=
          ((contDiff_vec4_coord ν).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
        exact ((((hg_c.mul hr_c).mul hKb).mul hEr).mul hEm).mul hKn
      exact ((hf_sm.continuous.pow 2).continuousOn.mul hc_tid).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint_df.neg hint_tid]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
    rw [hcovV_pt τ hτ, tidalCurv4_smul_left]
    have hq_smul : quadForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) = (deriv f τ) ^ 2 := by
      have h1 : quadForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) =
          (deriv f τ) ^ 2 * quadForm4 (S.g (γ τ)) (E_vec τ) := by
        unfold quadForm4 bilinForm4
        have hc : ∀ α : Fin 4, (deriv f τ • E_vec τ) α = deriv f τ * E_vec τ α := fun _ => rfl
        simp only [Fin.sum_univ_four, hc]
        ring
      rw [h1, hE_unit τ hτ, mul_one]
    have hb_smul : bilinForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) (deriv γ τ) = 0 := by
      have h1 : bilinForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) (deriv γ τ) =
          deriv f τ * bilinForm4 (S.g (γ τ)) (E_vec τ) (deriv γ τ) := by
        unfold bilinForm4
        have hc : ∀ α : Fin 4, (deriv f τ • E_vec τ) α = deriv f τ * E_vec τ α := fun _ => rfl
        simp only [Fin.sum_univ_four, hc]
        ring
      rw [h1, hE_orth τ hτ, mul_zero]
    rw [hq_smul, hb_smul]
    ring
  dsimp only at hd2_nonpos
  rw [hint_eq, hΦ0, hA0_eq, hAL_eq] at hd2_nonpos
  have hbL0 : bilinForm4 (S.g (γ L)) 0 (deriv γ L) = 0 := by unfold bilinForm4; simp
  rw [hbL0] at hd2_nonpos
  linarith

/-- Second-variation inequality along `γ` for a parallel unit spacelike vector field `E_vec`
perpendicular to `γ̇` with fixed endpoints (`f 0 = 0`, `f L = 0`). -/
lemma fixed_endpoints_single_index_bound (S : SmoothStationaryMassDOC4)
    {R s L δ : ℝ} (hR : S.R_end < R)
    (hL_eq : sphereMaxTime4 S R s = L) (hL_pos : 0 < L) (hδ_pos : 0 < δ)
    {γ E_vec : ℝ → Vec4}
    (hγ0_mem : γ 0 ∈ endSphere4 S R 0) (hγL_mem : γ L ∈ endSphere4 S R s)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (S.g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 S.ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 S.g 0 L γ = L)
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0)
    (hE_sm : ContDiffOn ℝ (⊤ : ℕ∞) E_vec (Set.Ioo (-δ) (L + δ)))
    (hE_par : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ E_vec τ = 0)
    (hE_orth : ∀ τ ∈ Icc 0 L, bilinForm4 (S.g (γ τ)) (E_vec τ) (deriv γ τ) = 0)
    (hE_unit : ∀ τ ∈ Icc 0 L, quadForm4 (S.g (γ τ)) (E_vec τ) = 1)
    {f : ℝ → ℝ} (hf_sm : ContDiff ℝ (⊤ : ℕ∞) f) (hf0 : f 0 = 0) (hfL : f L = 0) :
    0 ≤ (∫ τ in (0 : ℝ)..L, (deriv f τ) ^ 2) -
        (∫ τ in (0 : ℝ)..L, (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) := by
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  let Φ : ℝ × ℝ → Vec4 := fun z => γ z.2 + (z.1 * f z.2) • E_vec z.2
  have hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => γ z.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) :=
      hγ_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2
    have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => (z.1 * f z.2) • E_vec z.2)
        (Set.Ioo (-1 : ℝ) 1 ×ˢ I_dom) :=
      (contDiff_fst.mul (hf_sm.comp contDiff_snd)).contDiffOn.smul
        (hE_sm.comp contDiff_snd.contDiffOn fun _ hz => hz.2)
    exact h1.add h2
  have hΦ0 : (fun τ => Φ (0, τ)) = γ := by funext τ; simp [Φ]
  have hΦ0_pt : ∀ τ : ℝ, Φ (0, τ) = γ τ := congr_fun hΦ0
  have hpT0 : ∀ τ : ℝ, partialTau4 Φ 0 τ = deriv γ τ := by
    intro τ; unfold partialTau4; rw [hΦ0]
  obtain ⟨ε₀, δ₀, hε₀_pos, _, hδ₀_pos, _, htube⟩ :=
    exists_timelike_variation_tube4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.ϑ_smooth hL_pos hδ_pos one_pos hΦ_sm
      (fun τ hτ => by rw [hΦ0_pt τ]; exact hγ_maps (hI_sub hτ))
      (fun τ hτ => by rw [hΦ0_pt τ, hpT0 τ, (hγ_unit τ (hI_sub hτ)).1]; norm_num)
      (fun τ hτ => by rw [hΦ0_pt τ, hpT0 τ]; exact (hγ_unit τ (hI_sub hτ)).2)
  have hΦ_sub : ContDiffOn ℝ (⊤ : ℕ∞) Φ (Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀)) :=
    hΦ_sm.mono (Set.prod_mono
      (fun e he => ⟨by linarith [he.1], by linarith [he.2]⟩)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  have h2nd := hasDerivAt_second_properTime_geodesic_variation4 S.exteriorDomain_isOpen
    S.timelike_convergence.smooth S.timelike_convergence.lorentzian
    hL_pos hδ₀_pos hε₀_pos hΦ_sub
    (fun z hz => (htube z.1 hz.1 z.2 hz.2).1)
    (fun ε hε τ hτ => (htube ε hε τ hτ).2.1)
    (fun τ hτ => by
      rw [hΦ0_pt τ, hpT0 τ]
      exact (hγ_unit τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1)
    (fun τ hτ => by rw [hΦ0]; exact hgeo τ hτ)
  let 𝓛 : ℝ → ℝ := fun ε => pieceProperTime4 S.g 0 L (fun τ => Φ (ε, τ))
  have hlocmax : IsLocalMax 𝓛 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
      with ε hε
    dsimp [𝓛]
    rw [hΦ0, hγ_len]
    let c_ε : ℝ → Vec4 := fun τ => Φ (ε, τ)
    have hpc : IsFutureCausalPieceOn4 S.g S.ϑ S.exteriorDomain 0 L c_ε := by
      refine ⟨hL_pos, ?_, ?_, ?_⟩
      · intro τ hτ
        exact (htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      · intro τ hτ
        have hz : (ε, τ) ∈ Set.Ioo (-ε₀) ε₀ ×ˢ Set.Ioo (-δ₀) (L + δ₀) :=
          ⟨hε, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩⟩
        exact (hΦ_sub.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).comp τ
          (contDiff_const.prodMk contDiff_id).contDiffAt
      · intro τ hτ
        have hin := htube ε hε τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        exact ⟨le_of_lt hin.2.1, hin.2.2⟩
    have hγ0E : γ 0 ∈ S.exteriorDomain := endSphere4_subset_exteriorDomain S hR 0 hγ0_mem
    have hc0 : c_ε 0 = γ 0 := by dsimp [c_ε, Φ]; rw [hf0, mul_zero, zero_smul, add_zero]
    have hcL : c_ε L = γ L := by dsimp [c_ε, Φ]; rw [hfL, mul_zero, zero_smul, add_zero]
    let P_ε : FutureCausalChainIn4 S.g S.ϑ S.exteriorDomain (γ 0) (γ L) :=
      .snoc (.nil hγ0E) 0 L c_ε hpc hc0 hcL
    have hle1 := properTimeLength_le_lorentzDistance4 S.exteriorDomain_isOpen
      S.timelike_convergence.smooth S.timelike_convergence.lorentzian
      S.ϑ_smooth S.ϑ_timelike_gradient S.exterior_causal_diamonds_compact P_ε
    have hle2 := lorentzDistance4_le_sphereMaxTime4 S hR hγ0_mem hγL_mem
    have hPlen : P_ε.properTimeLength = pieceProperTime4 S.g 0 L c_ε := by
      simp [P_ε, FutureCausalChainIn4.properTimeLength]
    linarith [hPlen, hle1, hle2, hL_eq]
  have hdiff_nhds : ∀ᶠ u in 𝓝 (0 : ℝ), DifferentiableAt ℝ 𝓛 u := by
    filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀)]
      with u hu
    exact h2nd.1 u hu
  have hd2_nonpos := second_deriv_nonpos_of_isLocalMax hlocmax hdiff_nhds
    hlocmax.deriv_eq_zero h2nd.2
  have hV_eq : ∀ τ : ℝ, partialEps4 Φ 0 τ = f τ • E_vec τ := by
    intro τ
    unfold partialEps4
    have hd : HasDerivAt (fun e : ℝ => γ τ + (e * f τ) • E_vec τ) ((1 * f τ) • E_vec τ) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (f τ)).smul_const (E_vec τ)).const_add (γ τ)
    rw [one_mul] at hd
    exact hd.deriv
  have hA0_eq : covDerivEps4 S.g Φ (fun w => partialEps4 Φ w.1 w.2) 0 0 = 0 := by
    unfold covDerivEps4 partialEps4
    have hcurve0 : (fun e => Φ (e, 0)) = fun _ => γ 0 := by
      funext e; dsimp [Φ]; rw [hf0, mul_zero, zero_smul, add_zero]
    have hdcurve0 : (fun e => deriv (fun e' => Φ (e', 0)) e) = fun _ => (0 : Vec4) := by
      funext e; rw [hcurve0, deriv_const]
    ext σ; rw [covDerivAlongCurve4_apply, hcurve0, hdcurve0]; simp
  have hAL_eq : covDerivEps4 S.g Φ (fun w => partialEps4 Φ w.1 w.2) 0 L = 0 := by
    unfold covDerivEps4 partialEps4
    have hcurveL : (fun e => Φ (e, L)) = fun _ => γ L := by
      funext e; dsimp [Φ]; rw [hfL, mul_zero, zero_smul, add_zero]
    have hdcurveL : (fun e => deriv (fun e' => Φ (e', L)) e) = fun _ => (0 : Vec4) := by
      funext e; rw [hcurveL, deriv_const]
    ext σ; rw [covDerivAlongCurve4_apply, hcurveL, hdcurveL]; simp
  have hV_fn : (fun τ => partialEps4 Φ 0 τ) = fun τ => f τ • E_vec τ := funext hV_eq
  have hcovV_pt : ∀ τ ∈ Icc 0 L,
      covDerivAlongCurve4 S.g γ (fun u => f u • E_vec u) τ = deriv f τ • E_vec τ := fun τ hτ =>
    covDerivAlongCurve4_smul_parallel (hf_sm.differentiable one_ne_zero τ)
      (((hE_sm.contDiffAt (isOpen_Ioo.mem_nhds (hI_sub hτ))).of_le (by simp)).differentiableAt
        one_ne_zero)
      (hE_par τ hτ)
  have hint_eq :
      (∫ τ in (0 : ℝ)..L,
        (-quadForm4 (S.g (Φ (0, τ)))
            (covDerivAlongCurve4 S.g (fun u => Φ (0, u)) (fun u => partialEps4 Φ 0 u) τ) -
         (bilinForm4 (S.g (Φ (0, τ)))
            (covDerivAlongCurve4 S.g (fun u => Φ (0, u)) (fun u => partialEps4 Φ 0 u) τ)
            (deriv (fun u => Φ (0, u)) τ)) ^ 2 +
         tidalCurv4 S.g (Φ (0, τ)) (partialEps4 Φ 0 τ) (deriv (fun u => Φ (0, u)) τ))) =
      -(∫ τ in (0 : ℝ)..L, (deriv f τ) ^ 2) +
      (∫ τ in (0 : ℝ)..L, (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) := by
    rw [hΦ0, hV_fn]
    have hint_df : IntervalIntegrable (fun τ => (deriv f τ) ^ 2) volume 0 L :=
      (((hf_sm.deriv' (by simp)).continuous.pow 2).intervalIntegrable 0 L)
    have hint_tid : IntervalIntegrable
        (fun τ => (f τ) ^ 2 * tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) volume 0 L := by
      have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I_dom :=
        hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
      have hc_tid : ContinuousOn
          (fun τ => tidalCurv4 S.g (γ τ) (E_vec τ) (deriv γ τ)) (Icc 0 L) := by
        unfold tidalCurv4
        refine ContinuousOn.neg (continuousOn_finsetSum univ fun β _ =>
          continuousOn_finsetSum univ fun σ _ => continuousOn_finsetSum univ fun ρ _ =>
          continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_)
        have hg_c : ContinuousOn (fun τ => S.g (γ τ) β σ) (Icc 0 L) :=
          ((S.timelike_convergence.smooth β σ).continuousOn.comp
            (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
        have hr_c : ContinuousOn (fun τ => riemann4 S.g (γ τ) σ ρ μ ν) (Icc 0 L) :=
          ((contDiffOn_riemann4 S.exteriorDomain_isOpen S.timelike_convergence.smooth
            S.timelike_convergence.lorentzian σ ρ μ ν).continuousOn.comp
            (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
        have hKb : ContinuousOn (fun τ => deriv γ τ β) (Icc 0 L) :=
          ((contDiff_vec4_coord β).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
        have hEr : ContinuousOn (fun τ => E_vec τ ρ) (Icc 0 L) :=
          ((contDiff_vec4_coord ρ).continuous.comp_continuousOn hE_sm.continuousOn).mono hI_sub
        have hEm : ContinuousOn (fun τ => E_vec τ μ) (Icc 0 L) :=
          ((contDiff_vec4_coord μ).continuous.comp_continuousOn hE_sm.continuousOn).mono hI_sub
        have hKn : ContinuousOn (fun τ => deriv γ τ ν) (Icc 0 L) :=
          ((contDiff_vec4_coord ν).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
        exact ((((hg_c.mul hr_c).mul hKb).mul hEr).mul hEm).mul hKn
      exact ((hf_sm.continuous.pow 2).continuousOn.mul hc_tid).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hint_df.neg hint_tid]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le (le_of_lt hL_pos)] at hτ
    rw [hcovV_pt τ hτ, tidalCurv4_smul_left]
    have hq_smul : quadForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) = (deriv f τ) ^ 2 := by
      have h1 : quadForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) =
          (deriv f τ) ^ 2 * quadForm4 (S.g (γ τ)) (E_vec τ) := by
        unfold quadForm4 bilinForm4
        have hc : ∀ α : Fin 4, (deriv f τ • E_vec τ) α = deriv f τ * E_vec τ α := fun _ => rfl
        simp only [Fin.sum_univ_four, hc]; ring
      rw [h1, hE_unit τ hτ, mul_one]
    have hb_smul : bilinForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) (deriv γ τ) = 0 := by
      have h1 : bilinForm4 (S.g (γ τ)) (deriv f τ • E_vec τ) (deriv γ τ) =
          deriv f τ * bilinForm4 (S.g (γ τ)) (E_vec τ) (deriv γ τ) := by
        unfold bilinForm4
        have hc : ∀ α : Fin 4, (deriv f τ • E_vec τ) α = deriv f τ * E_vec τ α := fun _ => rfl
        simp only [Fin.sum_univ_four, hc]; ring
      rw [h1, hE_orth τ hτ, mul_zero]
    rw [hq_smul, hb_smul]
    ring
  dsimp only at hd2_nonpos
  rw [hint_eq, hΦ0, hA0_eq, hAL_eq] at hd2_nonpos
  have hb0 : bilinForm4 (S.g (γ 0)) 0 (deriv γ 0) = 0 := by unfold bilinForm4; simp
  have hbL : bilinForm4 (S.g (γ L)) 0 (deriv γ L) = 0 := by unfold bilinForm4; simp
  rw [hb0, hbL] at hd2_nonpos
  linarith

/-- Smooth `C^∞` corner-rounding approximation to `f_lim(τ) = min (1 + m_A (τ - ℓ)) (1 + m_B (τ - ℓ))`
on `[0, L]` (`0 < ℓ < L`, `m_B < m_A`), preserving exact endpoint values `f 0 = f_lim 0` and
`f L = f_lim L`, controlling the Dirichlet integral `∫_0^L (f')² dτ ≤ ℓ m_A² + (L - ℓ) m_B² + ε`
via a closed-form elementary antiderivative, and approximating `∫_0^L f² κ dτ` within `ε` for any
continuous weight `κ` on `[0, L]`. -/
lemma exists_smooth_min_hinge_approx
    {L ℓ m_A m_B : ℝ} (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < L) (hm : m_B < m_A)
    {κ : ℝ → ℝ} (hκ_cont : ContinuousOn κ (Icc 0 L))
    {ε : ℝ} (hε : 0 < ε) :
    let A : ℝ → ℝ := fun τ => 1 + m_A * (τ - ℓ)
    let B : ℝ → ℝ := fun τ => 1 + m_B * (τ - ℓ)
    let f_lim : ℝ → ℝ := fun τ => min (A τ) (B τ)
    ∃ f : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) f ∧
      f 0 = A 0 ∧
      f L = B L ∧
      (∫ τ in (0 : ℝ)..L, (deriv f τ) ^ 2) ≤ ℓ * m_A ^ 2 + (L - ℓ) * m_B ^ 2 + ε ∧
      |(∫ τ in (0 : ℝ)..L, (f τ) ^ 2 * κ τ) -
       (∫ τ in (0 : ℝ)..L, (f_lim τ) ^ 2 * κ τ)| ≤ ε := by
  intro A B f_lim
  have hL_pos : 0 < L := hℓ_pos.trans hℓ_lt
  let Δm : ℝ := m_A - m_B
  have hΔm_pos : 0 < Δm := sub_pos.mpr hm
  have hflim_cont : Continuous f_lim :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  -- Uniform bounds `M_f` on `|f_lim|` and `M_κ` on `|κ|` over `[0, L]`
  obtain ⟨τ_f, _, hmax_f⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_of_lt hL_pos⟩
    (continuous_abs.comp hflim_cont).continuousOn
  obtain ⟨τ_κ, _, hmax_κ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_of_lt hL_pos⟩
    (continuous_abs.comp_continuousOn hκ_cont)
  let M_f : ℝ := |f_lim τ_f| + 1
  let M_κ : ℝ := |κ τ_κ| + 1
  have hMf_pos : 0 < M_f := by positivity
  have hMκ_pos : 0 < M_κ := by positivity
  let M_g : ℝ := (|m_A + m_B| + Δm) / 2
  have hMg_nonneg : 0 ≤ M_g := by positivity
  let C_E : ℝ := |m_A + m_B| / 2 + 2 * M_g + 1 / L
  let C_K : ℝ := L * (2 * M_f + 1) * M_κ
  have hCE_pos : 0 < C_E := by positivity
  have hCK_pos : 0 < C_K := by positivity
  let η : ℝ := min 1 (min (ε / C_E) (ε / C_K)) / 2
  have hη_min_pos : 0 < min 1 (min (ε / C_E) (ε / C_K)) :=
    lt_min one_pos (lt_min (div_pos hε hCE_pos) (div_pos hε hCK_pos))
  have hη_pos : 0 < η := half_pos hη_min_pos
  have hη_lt1 : η < 1 := lt_of_lt_of_le (half_lt_self hη_min_pos) (min_le_left _ _)
  have hη_lt_E : η < ε / C_E :=
    lt_of_lt_of_le (half_lt_self hη_min_pos) ((min_le_right _ _).trans (min_le_left _ _))
  have hη_lt_K : η < ε / C_K :=
    lt_of_lt_of_le (half_lt_self hη_min_pos) ((min_le_right _ _).trans (min_le_right _ _))
  -- Define `S(τ) = √((Δm (τ - ℓ))² + η²)` and `g_η(τ) = (A(τ) + B(τ) - S(τ)) / 2`
  let S_fn : ℝ → ℝ := fun τ => Real.sqrt ((Δm * (τ - ℓ)) ^ 2 + η ^ 2)
  have hS_rad_pos : ∀ τ : ℝ, 0 < (Δm * (τ - ℓ)) ^ 2 + η ^ 2 := fun τ => by positivity
  have hS_pos : ∀ τ : ℝ, 0 < S_fn τ := fun τ => Real.sqrt_pos.mpr (hS_rad_pos τ)
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S_fn := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (Δm * (u - ℓ)) ^ 2 + η ^ 2) :=
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).pow 2).add contDiff_const
    exact hrad.contDiffAt.sqrt (ne_of_gt (hS_rad_pos τ))
  let g_η : ℝ → ℝ := fun τ => (A τ + B τ - S_fn τ) / 2
  have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g_η := by
    have hA_sm : ContDiff ℝ (⊤ : ℕ∞) A :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    have hB_sm : ContDiff ℝ (⊤ : ℕ∞) B :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact ((hA_sm.add hB_sm).sub hS_sm).div_const 2
  -- Basic `Real.sqrt` bound `|d| ≤ √(d² + η²) ≤ |d| + η`
  have hsqrt_gap : ∀ d : ℝ, 0 ≤ Real.sqrt (d ^ 2 + η ^ 2) - |d| ∧
      Real.sqrt (d ^ 2 + η ^ 2) - |d| ≤ η := by
    intro d
    constructor
    · have h1 : |d| = Real.sqrt (d ^ 2) := (Real.sqrt_sq_eq_abs d).symm
      rw [h1, sub_nonneg]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    · have h2 : d ^ 2 + η ^ 2 ≤ (|d| + η) ^ 2 := by
        have habs_sq : |d| ^ 2 = d ^ 2 := sq_abs d
        nlinarith [abs_nonneg d, hη_pos, habs_sq]
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity : 0 ≤ |d| + η)] at h3
      linarith
  have hg_gap : ∀ τ : ℝ, 0 ≤ f_lim τ - g_η τ ∧ f_lim τ - g_η τ ≤ η / 2 := by
    intro τ
    have hmin_id : min (A τ) (B τ) = (A τ + B τ - |A τ - B τ|) / 2 := by
      rcases le_total (A τ) (B τ) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have hAB_diff : A τ - B τ = Δm * (τ - ℓ) := by dsimp [A, B, Δm]; ring
    have hd := hsqrt_gap (Δm * (τ - ℓ))
    have hdiff_eq : f_lim τ - g_η τ = (S_fn τ - |Δm * (τ - ℓ)|) / 2 := by
      dsimp [f_lim, g_η, S_fn]
      rw [hmin_id, hAB_diff]
      ring
    rw [hdiff_eq]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  -- Endpoint affine correction `f(τ) = g_η(τ) + ((L - τ)/L) δ₀ + (τ/L) δ_L`
  let δ₀ : ℝ := A 0 - g_η 0
  let δ_L : ℝ := B L - g_η L
  have hflim_0 : f_lim 0 = A 0 := by
    dsimp [f_lim]
    apply min_eq_left
    dsimp [A, B]
    nlinarith
  have hflim_L : f_lim L = B L := by
    dsimp [f_lim]
    apply min_eq_right
    dsimp [A, B]
    nlinarith
  have hδ₀_bounds : 0 ≤ δ₀ ∧ δ₀ ≤ η / 2 := by
    simpa [δ₀, hflim_0] using hg_gap 0
  have hδL_bounds : 0 ≤ δ_L ∧ δ_L ≤ η / 2 := by
    simpa [δ_L, hflim_L] using hg_gap L
  let f : ℝ → ℝ := fun τ => g_η τ + ((L - τ) / L) * δ₀ + (τ / L) * δ_L
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f :=
    (hg_sm.add (((contDiff_const.sub contDiff_id).div_const L).mul contDiff_const)).add
      ((contDiff_id.div_const L).mul contDiff_const)
  have hf0 : f 0 = A 0 := by
    dsimp [f, δ₀]
    rw [sub_zero, div_self (ne_of_gt hL_pos), zero_div]
    ring
  have hfL : f L = B L := by
    dsimp [f, δ_L]
    rw [sub_self, zero_div, div_self (ne_of_gt hL_pos)]
    ring
  refine ⟨f, hf_sm, hf0, hfL, ?_, ?_⟩
  · -- Closed-form antiderivative upper bound for `∫_0^L (f')² dτ`
    let u_fn : ℝ → ℝ := fun τ => Δm * (τ - ℓ) / S_fn τ
    have hu_sq_le : ∀ τ : ℝ, (u_fn τ) ^ 2 ≤ 1 := by
      intro τ
      dsimp [u_fn, S_fn]
      rw [div_pow, Real.sq_sqrt (le_of_lt (hS_rad_pos τ)), div_le_one (hS_rad_pos τ)]
      linarith [sq_nonneg η]
    have hu_abs_le : ∀ τ : ℝ, |u_fn τ| ≤ 1 :=
      fun τ => abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hu_sq_le τ)
    have hS_deriv : ∀ τ : ℝ, HasDerivAt S_fn (Δm * u_fn τ) τ := by
      intro τ
      have hd_in : HasDerivAt (fun w : ℝ => (Δm * (w - ℓ)) ^ 2 + η ^ 2)
          (2 * (Δm * (τ - ℓ)) * Δm) τ := by
        have h1 : HasDerivAt (fun w : ℝ => Δm * (w - ℓ)) (Δm * 1) τ :=
          ((hasDerivAt_id τ).sub_const ℓ).const_mul Δm
        rw [mul_one] at h1
        have h2 := h1.pow 2
        simpa using h2.add_const (η ^ 2)
      have hd_sq := hd_in.sqrt (ne_of_gt (hS_rad_pos τ))
      have hval : 2 * (Δm * (τ - ℓ)) * Δm / (2 * S_fn τ) = Δm * u_fn τ := by
        dsimp [u_fn]
        have hne : S_fn τ ≠ 0 := ne_of_gt (hS_pos τ)
        field_simp [hne]
        ring
      change HasDerivAt S_fn _ τ at hd_sq
      rwa [hval] at hd_sq
    let g_deriv : ℝ → ℝ := fun τ => (m_A + m_B) / 2 - (Δm / 2) * u_fn τ
    let c_η : ℝ := (δ_L - δ₀) / L
    have hf_deriv : ∀ τ : ℝ, HasDerivAt f (g_deriv τ + c_η) τ := by
      intro τ
      have hdA : HasDerivAt A m_A τ := by
        have h1 := ((hasDerivAt_id τ).sub_const ℓ).const_mul m_A
        rw [mul_one] at h1
        exact h1.const_add 1
      have hdB : HasDerivAt B m_B τ := by
        have h1 := ((hasDerivAt_id τ).sub_const ℓ).const_mul m_B
        rw [mul_one] at h1
        exact h1.const_add 1
      have hdg : HasDerivAt g_η (g_deriv τ) τ := by
        have h1 := ((hdA.add hdB).sub (hS_deriv τ)).div_const 2
        have hv : (m_A + m_B - Δm * u_fn τ) / 2 = g_deriv τ := by dsimp [g_deriv]; ring
        rwa [hv] at h1
      have hd_aff1 : HasDerivAt (fun w : ℝ => ((L - w) / L) * δ₀) (-(1 / L) * δ₀) τ := by
        have h1 := (((hasDerivAt_id τ).const_sub L).div_const L).mul_const δ₀
        have hv : -1 / L * δ₀ = -(1 / L) * δ₀ := by ring
        rwa [hv] at h1
      have hd_aff2 : HasDerivAt (fun w : ℝ => (w / L) * δ_L) ((1 / L) * δ_L) τ := by
        have h1 := ((hasDerivAt_id τ).div_const L).mul_const δ_L
        have hv : 1 / L * δ_L = (1 / L) * δ_L := by ring
        rwa [hv] at h1
      have hall := (hdg.add hd_aff1).add hd_aff2
      have hv : g_deriv τ + -(1 / L) * δ₀ + (1 / L) * δ_L = g_deriv τ + c_η := by
        dsimp [c_η]; ring
      rwa [hv] at hall
    have hcη_abs : |c_η| ≤ η / (2 * L) := by
      dsimp [c_η]
      rw [abs_div, abs_of_pos hL_pos]
      have h1 : |δ_L - δ₀| ≤ η / 2 := by
        rw [abs_le]
        exact ⟨by linarith [hδ₀_bounds.2, hδL_bounds.1],
               by linarith [hδ₀_bounds.1, hδL_bounds.2]⟩
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hL_pos)
      have hr : η / 2 / L = η / (2 * L) := by ring
      rwa [hr] at h2
    have hgd_abs : ∀ τ : ℝ, |g_deriv τ| ≤ M_g := by
      intro τ
      dsimp [g_deriv, M_g]
      have htri : |(m_A + m_B) / 2 - Δm / 2 * u_fn τ| ≤
          |(m_A + m_B) / 2| + |Δm / 2 * u_fn τ| := by
        simpa [sub_eq_add_neg] using abs_add_le ((m_A + m_B) / 2) (-(Δm / 2 * u_fn τ))
      have h1 : |(m_A + m_B) / 2| = |m_A + m_B| / 2 := by rw [abs_div]; norm_num
      have h2 : |Δm / 2 * u_fn τ| ≤ Δm / 2 := by
        rw [abs_mul, abs_div, abs_of_pos hΔm_pos]
        norm_num
        nlinarith [hu_abs_le τ]
      linarith
    -- Pointwise majorant `e_maj(τ)` with closed-form primitive `P_E(τ)`
    let e_maj : ℝ → ℝ := fun τ =>
      ((m_A ^ 2 + m_B ^ 2) / 2 - ((m_A + m_B) / 2) * (Δm * u_fn τ)) +
      (2 * M_g * (η / L) + (η / L) ^ 2)
    let P_E : ℝ → ℝ := fun τ =>
      ((m_A ^ 2 + m_B ^ 2) / 2) * τ - ((m_A + m_B) / 2) * S_fn τ +
      (2 * M_g * (η / L) + (η / L) ^ 2) * τ
    have hPE_deriv : ∀ τ : ℝ, HasDerivAt P_E (e_maj τ) τ := by
      intro τ
      have h1 : HasDerivAt (fun w : ℝ => ((m_A ^ 2 + m_B ^ 2) / 2) * w)
          (((m_A ^ 2 + m_B ^ 2) / 2) * 1) τ :=
        (hasDerivAt_id τ).const_mul ((m_A ^ 2 + m_B ^ 2) / 2)
      rw [mul_one] at h1
      have h2 := (hS_deriv τ).const_mul ((m_A + m_B) / 2)
      have h3 : HasDerivAt (fun w : ℝ => (2 * M_g * (η / L) + (η / L) ^ 2) * w)
          ((2 * M_g * (η / L) + (η / L) ^ 2) * 1) τ :=
        (hasDerivAt_id τ).const_mul (2 * M_g * (η / L) + (η / L) ^ 2)
      rw [mul_one] at h3
      exact (h1.sub h2).add h3
    have hpt_le : ∀ τ ∈ Icc 0 L, (deriv f τ) ^ 2 ≤ e_maj τ := by
      intro τ _
      rw [(hf_deriv τ).deriv]
      have h_alg : (g_deriv τ) ^ 2 =
          ((m_A ^ 2 + m_B ^ 2) / 2 - ((m_A + m_B) / 2) * (Δm * u_fn τ)) -
          (Δm ^ 2 / 4) * (1 - (u_fn τ) ^ 2) := by
        dsimp [g_deriv, Δm]
        ring
      have h_conv : (g_deriv τ) ^ 2 ≤
          (m_A ^ 2 + m_B ^ 2) / 2 - ((m_A + m_B) / 2) * (Δm * u_fn τ) := by
        have hnonneg : 0 ≤ (Δm ^ 2 / 4) * (1 - (u_fn τ) ^ 2) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (hu_sq_le τ))
        linarith [h_alg]
      have hc_le : |c_η| ≤ η / L := by
        have : η / (2 * L) ≤ η / L := by
          apply div_le_div_of_nonneg_left (le_of_lt hη_pos) hL_pos
          linarith
        exact hcη_abs.trans this
      have hcross : 2 * g_deriv τ * c_η ≤ 2 * M_g * (η / L) := by
        have h1 : g_deriv τ * c_η ≤ |g_deriv τ * c_η| := le_abs_self _
        rw [abs_mul] at h1
        have h2 : |g_deriv τ| * |c_η| ≤ M_g * (η / L) :=
          mul_le_mul (hgd_abs τ) hc_le (abs_nonneg _) hMg_nonneg
        linarith
      have hcsq : c_η ^ 2 ≤ (η / L) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos (div_pos hη_pos hL_pos)])
      have hexp : (g_deriv τ + c_η) ^ 2 = (g_deriv τ) ^ 2 + 2 * g_deriv τ * c_η + c_η ^ 2 := by ring
      dsimp [e_maj]
      linarith
    have hdf_int : IntervalIntegrable (fun τ => (deriv f τ) ^ 2) volume 0 L :=
      (((hf_sm.deriv' (by simp)).continuous.pow 2).intervalIntegrable 0 L)
    have hemaj_cont : Continuous e_maj := by
      have hu_cont : Continuous u_fn :=
        (continuous_const.mul (continuous_id.sub continuous_const)).div hS_sm.continuous
          fun τ => ne_of_gt (hS_pos τ)
      exact (continuous_const.sub (continuous_const.mul (continuous_const.mul hu_cont))).add
        continuous_const
    have hmono := intervalIntegral.integral_mono_on (le_of_lt hL_pos)
      hdf_int (hemaj_cont.intervalIntegrable 0 L) hpt_le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => hPE_deriv τ) (hemaj_cont.intervalIntegrable 0 L)
    rw [hftc] at hmono
    -- Bound `P_E L - P_E 0` cleanly
    have hSL : 0 ≤ S_fn L - Δm * (L - ℓ) ∧ S_fn L - Δm * (L - ℓ) ≤ η := by
      have hd := hsqrt_gap (Δm * (L - ℓ))
      have habs : |Δm * (L - ℓ)| = Δm * (L - ℓ) :=
        abs_of_pos (mul_pos hΔm_pos (sub_pos.mpr hℓ_lt))
      rw [habs] at hd
      exact hd
    have hS0 : 0 ≤ S_fn 0 - Δm * ℓ ∧ S_fn 0 - Δm * ℓ ≤ η := by
      have hd := hsqrt_gap (Δm * (0 - ℓ))
      have habs : |Δm * (0 - ℓ)| = Δm * ℓ := by
        have hneg : Δm * (0 - ℓ) = -(Δm * ℓ) := by ring
        rw [hneg, abs_neg, abs_of_pos (mul_pos hΔm_pos hℓ_pos)]
      rw [habs] at hd
      exact hd
    have hS_diff_abs : |(S_fn L - S_fn 0) - Δm * (L - 2 * ℓ)| ≤ η := by
      rw [abs_le]
      exact ⟨by linarith [hSL.1, hS0.2], by linarith [hSL.2, hS0.1]⟩
    have hPE_exact :
        ((m_A ^ 2 + m_B ^ 2) / 2) * L - ((m_A + m_B) / 2) * (Δm * (L - 2 * ℓ)) =
        ℓ * m_A ^ 2 + (L - ℓ) * m_B ^ 2 := by
      dsimp [Δm]; ring
    have hPE_rem :
        -((m_A + m_B) / 2) * ((S_fn L - S_fn 0) - Δm * (L - 2 * ℓ)) ≤
        (|m_A + m_B| / 2) * η := by
      have h1 : -((m_A + m_B) / 2) * ((S_fn L - S_fn 0) - Δm * (L - 2 * ℓ)) ≤
          |-((m_A + m_B) / 2) * ((S_fn L - S_fn 0) - Δm * (L - 2 * ℓ))| := le_abs_self _
      rw [abs_mul, abs_neg, abs_div, show |(2 : ℝ)| = 2 by norm_num] at h1
      have h2 := mul_le_mul_of_nonneg_left hS_diff_abs (by positivity : 0 ≤ |m_A + m_B| / 2)
      linarith
    have hPE_diff : P_E L - P_E 0 ≤
        ℓ * m_A ^ 2 + (L - ℓ) * m_B ^ 2 +
        (|m_A + m_B| / 2 + 2 * M_g + η / L) * η := by
      have hdecomp : P_E L - P_E 0 =
          (((m_A ^ 2 + m_B ^ 2) / 2) * L - ((m_A + m_B) / 2) * (Δm * (L - 2 * ℓ))) +
          (-((m_A + m_B) / 2) * ((S_fn L - S_fn 0) - Δm * (L - 2 * ℓ))) +
          (2 * M_g * (η / L) + (η / L) ^ 2) * L := by
        dsimp [P_E]
        ring
      have htail : (2 * M_g * (η / L) + (η / L) ^ 2) * L = (2 * M_g + η / L) * η := by
        field_simp [ne_of_gt hL_pos]
        ring
      rw [hdecomp, hPE_exact, htail]
      linarith [hPE_rem]
    have hCE_bound : (|m_A + m_B| / 2 + 2 * M_g + η / L) * η < ε := by
      have hle_CE : |m_A + m_B| / 2 + 2 * M_g + η / L ≤ C_E := by
        dsimp [C_E]
        have : η / L ≤ 1 / L := div_le_div_of_nonneg_right (le_of_lt hη_lt1) (le_of_lt hL_pos)
        linarith
      have h1 : (|m_A + m_B| / 2 + 2 * M_g + η / L) * η ≤ C_E * η :=
        mul_le_mul_of_nonneg_right hle_CE (le_of_lt hη_pos)
      have h2 : C_E * η < ε := by
        have := (lt_div_iff₀ hCE_pos).mp hη_lt_E
        linarith
      exact lt_of_le_of_lt h1 h2
    linarith [hmono, hPE_diff, hCE_bound]
  · -- Uniform approximation `|∫_0^L f² κ - ∫_0^L f_lim² κ| ≤ ε`
    have hf_unif : ∀ τ ∈ Icc 0 L, |f τ - f_lim τ| ≤ η := by
      intro τ hτ
      have hg_d := hg_gap τ
      have hw1 : 0 ≤ (L - τ) / L := div_nonneg (sub_nonneg.mpr hτ.2) (le_of_lt hL_pos)
      have hw2 : 0 ≤ τ / L := div_nonneg hτ.1 (le_of_lt hL_pos)
      have hw_sum : (L - τ) / L + τ / L = 1 := by field_simp [ne_of_gt hL_pos]; ring
      have haff_nonneg : 0 ≤ ((L - τ) / L) * δ₀ + (τ / L) * δ_L :=
        add_nonneg (mul_nonneg hw1 hδ₀_bounds.1) (mul_nonneg hw2 hδL_bounds.1)
      have haff_le : ((L - τ) / L) * δ₀ + (τ / L) * δ_L ≤ η / 2 := by
        calc ((L - τ) / L) * δ₀ + (τ / L) * δ_L
            ≤ ((L - τ) / L) * (η / 2) + (τ / L) * (η / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hδ₀_bounds.2 hw1)
                (mul_le_mul_of_nonneg_left hδL_bounds.2 hw2)
          _ = ((L - τ) / L + τ / L) * (η / 2) := by ring
          _ = η / 2 := by rw [hw_sum, one_mul]
      have hdiff_eq : f τ - f_lim τ =
          (((L - τ) / L) * δ₀ + (τ / L) * δ_L) - (f_lim τ - g_η τ) := by
        dsimp [f]; ring
      rw [hdiff_eq, abs_le]
      exact ⟨by linarith [hg_d.2], by linarith [hg_d.1]⟩
    have hpt_κ : ∀ τ ∈ Icc 0 L,
        ‖(f τ) ^ 2 * κ τ - (f_lim τ) ^ 2 * κ τ‖ ≤ (2 * M_f + 1) * M_κ * η := by
      intro τ hτ
      have hflim_le : |f_lim τ| ≤ M_f := by
        have h1 : |f_lim τ| ≤ |f_lim τ_f| := hmax_f hτ
        dsimp [M_f]; linarith
      have hκ_le : |κ τ| ≤ M_κ := by
        have h1 : |κ τ| ≤ |κ τ_κ| := hmax_κ hτ
        dsimp [M_κ]; linarith
      have hsum_abs : |f τ + f_lim τ| ≤ 2 * M_f + 1 := by
        have h1 : f τ + f_lim τ = (f τ - f_lim τ) + 2 * f_lim τ := by ring
        rw [h1]
        have htri := abs_add_le (f τ - f_lim τ) (2 * f_lim τ)
        rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at htri
        have hu := hf_unif τ hτ
        linarith [hη_lt1]
      rw [Real.norm_eq_abs, show (f τ) ^ 2 * κ τ - (f_lim τ) ^ 2 * κ τ =
          (f τ - f_lim τ) * (f τ + f_lim τ) * κ τ by ring, abs_mul, abs_mul]
      have h1 : |f τ - f_lim τ| * |f τ + f_lim τ| ≤ η * (2 * M_f + 1) :=
        mul_le_mul (hf_unif τ hτ) hsum_abs (abs_nonneg _) (le_of_lt hη_pos)
      have h2 : (|f τ - f_lim τ| * |f τ + f_lim τ|) * |κ τ| ≤ (η * (2 * M_f + 1)) * M_κ :=
        mul_le_mul h1 hκ_le (abs_nonneg _) (by positivity)
      linarith [show (η * (2 * M_f + 1)) * M_κ = (2 * M_f + 1) * M_κ * η by ring]
    have hint1 : IntervalIntegrable (fun τ => (f τ) ^ 2 * κ τ) volume 0 L :=
      (((hf_sm.continuous.pow 2).continuousOn).mul hκ_cont).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    have hint2 : IntervalIntegrable (fun τ => (f_lim τ) ^ 2 * κ τ) volume 0 L :=
      (((hflim_cont.pow 2).continuousOn).mul hκ_cont).intervalIntegrable_of_Icc (le_of_lt hL_pos)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (C := (2 * M_f + 1) * M_κ * η) fun τ hτ => by
        have hτ_Icc : τ ∈ Icc 0 L := by
          have := uIoc_subset_uIcc hτ
          rwa [uIcc_of_le (le_of_lt hL_pos)] at this
        exact hpt_κ τ hτ_Icc
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL_pos] at hnorm
    have hCK_lt : (2 * M_f + 1) * M_κ * η * L < ε := by
      have heq_C : (2 * M_f + 1) * M_κ * η * L = C_K * η := by dsimp [C_K]; ring
      rw [heq_C]
      have := (lt_div_iff₀ hCK_pos).mp hη_lt_K
      linarith
    exact le_of_lt (lt_of_le_of_lt hnorm hCK_lt)

/-- **Free-Initial-Sphere Second-Variation Index Inequality `(5)`**:
Let `γ : (-δ, L + δ) → S.exteriorDomain` (`L = sphereMaxTime4 S R s > 0`, `R > S.R_end`) be a
smooth unit-speed proper-time maximizing geodesic from `γ 0 ∈ endSphere4 S R 0` to
`γ L ∈ endSphere4 S R s`, `(E_fr 0, E_fr 1, E_fr 2)` a smooth parallel spacelike orthonormal frame
perpendicular to `γ̇` along `[0, L]`, and `α : Fin 2 → ℝ → Vec4` two smooth curves in
`endSphere4 S R 0` through `γ 0` with `deriv (α 0) 0 = E_fr 0 0` and `deriv (α 1) 0 = E_fr 1 0`.
Then for every intermediate proper time `0 < ℓ < L`,
`0 ≤ -∑_{i=0}^1 g(D_s α_i'(0), γ̇(0)) + 1 / ℓ + 3 / (L - ℓ) + ∫_0^ℓ (1 - τ² / ℓ²) 𝓡(E_fr 2, γ̇) dτ`. -/
theorem free_sphere_index_inequality4 (S : SmoothStationaryMassDOC4)
    {R s L ℓ δ ε₁ : ℝ} (hR : S.R_end < R)
    (hL_eq : sphereMaxTime4 S R s = L) (hℓ_pos : 0 < ℓ) (hℓ_lt : ℓ < L)
    (hδ_pos : 0 < δ) (hε₁ : 0 < ε₁)
    {γ : ℝ → Vec4} {E_fr : Fin 3 → ℝ → Vec4} {α : Fin 2 → ℝ → Vec4}
    (hγ0_mem : γ 0 ∈ endSphere4 S R 0) (hγL_mem : γ L ∈ endSphere4 S R s)
    (hγ_maps : MapsTo γ (Set.Ioo (-δ) (L + δ)) S.exteriorDomain)
    (hγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Ioo (-δ) (L + δ)))
    (hγ_unit : ∀ τ ∈ Set.Ioo (-δ) (L + δ),
      quadForm4 (S.g (γ τ)) (deriv γ τ) = -1 ∧ 0 < dirDeriv4 S.ϑ (γ τ) (deriv γ τ))
    (hγ_len : pieceProperTime4 S.g 0 L γ = L)
    (hgeo : ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (deriv γ) τ = 0)
    (hE_sm : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (E_fr i) (Set.Ioo (-δ) (L + δ)))
    (hE_par : ∀ i : Fin 3, ∀ τ ∈ Icc 0 L, covDerivAlongCurve4 S.g γ (E_fr i) τ = 0)
    (hE_orth : ∀ i : Fin 3, ∀ τ ∈ Icc 0 L, bilinForm4 (S.g (γ τ)) (E_fr i τ) (deriv γ τ) = 0)
    (hE_on : ∀ τ ∈ Icc 0 L, ∀ i j : Fin 3,
      bilinForm4 (S.g (γ τ)) (E_fr i τ) (E_fr j τ) = if i = j then 1 else 0)
    (hα_sm : ∀ i : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (α i) (Set.Ioo (-ε₁) ε₁))
    (hα0 : ∀ i : Fin 2, α i 0 = γ 0)
    (hα_deriv0 : ∀ i : Fin 2, deriv (α i) 0 = E_fr i.castSucc 0)
    (hα_mem : ∀ i : Fin 2, ∀ ε ∈ Set.Ioo (-ε₁) ε₁, α i ε ∈ endSphere4 S R 0) :
    0 ≤ -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 0) (deriv (α 0)) 0) (deriv γ 0) -
        bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 1) (deriv (α 1)) 0) (deriv γ 0) +
        1 / ℓ + 3 / (L - ℓ) +
        ∫ τ in (0 : ℝ)..ℓ,
          (1 - τ ^ 2 / ℓ ^ 2) * tidalCurv4 S.g (γ τ) (E_fr 2 τ) (deriv γ τ) := by
  have hL_pos : 0 < L := hℓ_pos.trans hℓ_lt
  have hsub_pos : 0 < L - ℓ := sub_pos.mpr hℓ_lt
  let I_dom : Set ℝ := Set.Ioo (-δ) (L + δ)
  have hI_sub : Icc 0 L ⊆ I_dom := fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdγ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv γ) I_dom :=
    hγ_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  let κ : Fin 3 → ℝ → ℝ := fun i τ => tidalCurv4 S.g (γ τ) (E_fr i τ) (deriv γ τ)
  have hκ_cont : ∀ i : Fin 3, ContinuousOn (κ i) (Icc 0 L) := by
    intro i
    unfold κ tidalCurv4
    refine ContinuousOn.neg (continuousOn_finsetSum univ fun β _ =>
      continuousOn_finsetSum univ fun σ _ => continuousOn_finsetSum univ fun ρ _ =>
      continuousOn_finsetSum univ fun μ _ => continuousOn_finsetSum univ fun ν _ => ?_)
    have hg_c : ContinuousOn (fun τ => S.g (γ τ) β σ) (Icc 0 L) :=
      ((S.timelike_convergence.smooth β σ).continuousOn.comp
        (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
    have hr_c : ContinuousOn (fun τ => riemann4 S.g (γ τ) σ ρ μ ν) (Icc 0 L) :=
      ((contDiffOn_riemann4 S.exteriorDomain_isOpen S.timelike_convergence.smooth
        S.timelike_convergence.lorentzian σ ρ μ ν).continuousOn.comp
        (hγ_sm.continuousOn.mono hI_sub) fun τ hτ => hγ_maps (hI_sub hτ))
    have hKb : ContinuousOn (fun τ => deriv γ τ β) (Icc 0 L) :=
      ((contDiff_vec4_coord β).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
    have hEr : ContinuousOn (fun τ => E_fr i τ ρ) (Icc 0 L) :=
      ((contDiff_vec4_coord ρ).continuous.comp_continuousOn (hE_sm i).continuousOn).mono hI_sub
    have hEm : ContinuousOn (fun τ => E_fr i τ μ) (Icc 0 L) :=
      ((contDiff_vec4_coord μ).continuous.comp_continuousOn (hE_sm i).continuousOn).mono hI_sub
    have hKn : ContinuousOn (fun τ => deriv γ τ ν) (Icc 0 L) :=
      ((contDiff_vec4_coord ν).continuous.comp_continuousOn hdγ_sm.continuousOn).mono hI_sub
    exact ((((hg_c.mul hr_c).mul hKb).mul hEr).mul hEm).mul hKn
  -- Limiting piecewise-linear profiles `f₁(τ) = min 1 ((L - τ)/(L - ℓ))` and `f₃(τ) = min (τ/ℓ) ((L - τ)/(L - ℓ))`
  let A₁ : ℝ → ℝ := fun τ => 1 + (0 : ℝ) * (τ - ℓ)
  let B_lin : ℝ → ℝ := fun τ => 1 + (-1 / (L - ℓ)) * (τ - ℓ)
  let A₃ : ℝ → ℝ := fun τ => 1 + (1 / ℓ) * (τ - ℓ)
  let f₁_lim : ℝ → ℝ := fun τ => min (A₁ τ) (B_lin τ)
  let f₃_lim : ℝ → ℝ := fun τ => min (A₃ τ) (B_lin τ)
  -- Compare `-∫_0^L (f₁_lim² (κ 0 + κ 1) + f₃_lim² (κ 2)) dτ` with `∫_0^ℓ (1 - τ²/ℓ²) (κ 2) dτ` via `Ric(γ̇, γ̇) ≥ 0`
  have hcurv_sum_le :
      -((∫ τ in (0 : ℝ)..L, (f₁_lim τ) ^ 2 * (κ 0 τ + κ 1 τ)) +
        (∫ τ in (0 : ℝ)..L, (f₃_lim τ) ^ 2 * κ 2 τ)) ≤
      ∫ τ in (0 : ℝ)..ℓ, (1 - τ ^ 2 / ℓ ^ 2) * κ 2 τ := by
    have hf₁_cont : Continuous f₁_lim :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hf₃_cont : Continuous f₃_lim :=
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
    have hint1 : IntervalIntegrable (fun τ => (f₁_lim τ) ^ 2 * (κ 0 τ + κ 1 τ)) volume 0 L :=
      (((hf₁_cont.pow 2).continuousOn).mul ((hκ_cont 0).add (hκ_cont 1))).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    have hint3 : IntervalIntegrable (fun τ => (f₃_lim τ) ^ 2 * κ 2 τ) volume 0 L :=
      (((hf₃_cont.pow 2).continuousOn).mul (hκ_cont 2)).intervalIntegrable_of_Icc (le_of_lt hL_pos)
    let g_tot : ℝ → ℝ := fun τ => -((f₁_lim τ) ^ 2 * (κ 0 τ + κ 1 τ) + (f₃_lim τ) ^ 2 * κ 2 τ)
    have hgtot_cont : ContinuousOn g_tot (Icc 0 L) :=
      ((((hf₁_cont.pow 2).continuousOn).mul ((hκ_cont 0).add (hκ_cont 1))).add
        (((hf₃_cont.pow 2).continuousOn).mul (hκ_cont 2))).neg
    have hcomb : -((∫ τ in (0 : ℝ)..L, (f₁_lim τ) ^ 2 * (κ 0 τ + κ 1 τ)) +
        (∫ τ in (0 : ℝ)..L, (f₃_lim τ) ^ 2 * κ 2 τ)) = ∫ τ in (0 : ℝ)..L, g_tot τ := by
      rw [← intervalIntegral.integral_add hint1 hint3, ← intervalIntegral.integral_neg]
    rw [hcomb]
    have hint_0ℓ : IntervalIntegrable g_tot volume 0 ℓ :=
      (hgtot_cont.mono fun w hw => ⟨hw.1, hw.2.trans (le_of_lt hℓ_lt)⟩).intervalIntegrable_of_Icc
        (le_of_lt hℓ_pos)
    have hint_ℓL : IntervalIntegrable g_tot volume ℓ L :=
      (hgtot_cont.mono fun w hw => ⟨(le_of_lt hℓ_pos).trans hw.1, hw.2⟩).intervalIntegrable_of_Icc
        (le_of_lt hℓ_lt)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0ℓ hint_ℓL]
    -- Pointwise Ricci nonnegativity `κ 0 τ + κ 1 τ + κ 2 τ ≥ 0` across `[0, L]`
    have hric_nonneg : ∀ τ ∈ Icc 0 L, 0 ≤ κ 0 τ + κ 1 τ + κ 2 τ := by
      intro τ hτ
      have hγE : γ τ ∈ S.exteriorDomain := hγ_maps (hI_sub hτ)
      have hKK : bilinForm4 (S.g (γ τ)) (deriv γ τ) (deriv γ τ) = -1 := (hγ_unit τ (hI_sub hτ)).1
      have htr := sum_tidalCurv4_orthonormal_eq_ricciQuadForm4 S.exteriorDomain_isOpen
        S.timelike_convergence.smooth S.timelike_convergence.lorentzian hγE
        (E_fr := fun i => E_fr i τ) hKK
        (fun i => hE_orth i τ hτ) (fun i j => hE_on τ hτ i j)
      have hsum3 : κ 0 τ + κ 1 τ + κ 2 τ = ∑ i : Fin 3, tidalCurv4 S.g (γ τ) (E_fr i τ) (deriv γ τ) := by
        simp only [Fin.sum_univ_three, κ]
      rw [hsum3, htr]
      exact S.timelike_convergence.timelike_ricci_nonneg (γ τ) hγE (deriv γ τ)
        (by change bilinForm4 _ _ _ < 0; linarith)
    have hle_0ℓ : (∫ τ in (0 : ℝ)..ℓ, g_tot τ) ≤
        ∫ τ in (0 : ℝ)..ℓ, (1 - τ ^ 2 / ℓ ^ 2) * κ 2 τ := by
      have hint_rhs : IntervalIntegrable (fun τ => (1 - τ ^ 2 / ℓ ^ 2) * κ 2 τ) volume 0 ℓ := by
        have hc1 : ContinuousOn (fun τ : ℝ => 1 - τ ^ 2 / ℓ ^ 2) (Icc 0 ℓ) :=
          continuousOn_const.sub ((continuousOn_id.pow 2).div_const (ℓ ^ 2))
        exact (hc1.mul ((hκ_cont 2).mono fun w hw =>
          ⟨hw.1, hw.2.trans (le_of_lt hℓ_lt)⟩)).intervalIntegrable_of_Icc (le_of_lt hℓ_pos)
      refine intervalIntegral.integral_mono_on (le_of_lt hℓ_pos) hint_0ℓ hint_rhs fun τ hτ => ?_
      have hτ_L : τ ∈ Icc 0 L := ⟨hτ.1, hτ.2.trans (le_of_lt hℓ_lt)⟩
      have hf1_eq : f₁_lim τ = 1 := by
        dsimp [f₁_lim, A₁, B_lin]
        have hle : 1 + (0 : ℝ) * (τ - ℓ) ≤ 1 + (-1 / (L - ℓ)) * (τ - ℓ) := by
          have : 0 ≤ (-1 / (L - ℓ)) * (τ - ℓ) :=
            mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hsub_pos))
              (sub_nonpos.mpr hτ.2)
          linarith
        rw [min_eq_left hle]
        ring
      have hf3_eq : f₃_lim τ = τ / ℓ := by
        dsimp [f₃_lim, A₃, B_lin]
        have hle : 1 + (1 / ℓ) * (τ - ℓ) ≤ 1 + (-1 / (L - ℓ)) * (τ - ℓ) := by
          have h1 : (1 / ℓ) * (τ - ℓ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hτ.2)
          have h2 : 0 ≤ (-1 / (L - ℓ)) * (τ - ℓ) :=
            mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hsub_pos))
              (sub_nonpos.mpr hτ.2)
          linarith
        rw [min_eq_left hle]
        field_simp [ne_of_gt hℓ_pos]
        ring
      dsimp [g_tot]
      rw [hf1_eq, hf3_eq, div_pow]
      linarith [hric_nonneg τ hτ_L]
    have hle_ℓL : (∫ τ in ℓ..L, g_tot τ) ≤ 0 := by
      have h0_int : (∫ _ in ℓ..L, (0 : ℝ)) = 0 := by simp
      rw [← h0_int]
      refine intervalIntegral.integral_mono_on (le_of_lt hℓ_lt) hint_ℓL intervalIntegrable_const
        fun τ hτ => ?_
      have hτ_L : τ ∈ Icc 0 L := ⟨(le_of_lt hℓ_pos).trans hτ.1, hτ.2⟩
      have hf1_eq : f₁_lim τ = B_lin τ := by
        dsimp [f₁_lim, A₁, B_lin]
        apply min_eq_right
        have : (-1 / (L - ℓ)) * (τ - ℓ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hsub_pos))
            (sub_nonneg.mpr hτ.1)
        linarith
      have hf3_eq : f₃_lim τ = B_lin τ := by
        dsimp [f₃_lim, A₃, B_lin]
        apply min_eq_right
        have h1 : (-1 / (L - ℓ)) * (τ - ℓ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hsub_pos))
            (sub_nonneg.mpr hτ.1)
        have h2 : 0 ≤ (1 / ℓ) * (τ - ℓ) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hτ.1)
        linarith
      dsimp [g_tot]
      rw [hf1_eq, hf3_eq]
      have hprod : 0 ≤ (B_lin τ) ^ 2 * (κ 0 τ + κ 1 τ + κ 2 τ) :=
        mul_nonneg (sq_nonneg _) (hric_nonneg τ hτ_L)
      nlinarith
    linarith [hle_0ℓ, hle_ℓL]
  -- Prove the inequality up to arbitrary `ε > 0` via `exists_smooth_min_hinge_approx`
  by_contra hlt_zero
  push Not at hlt_zero
  let RHS : ℝ :=
    -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 0) (deriv (α 0)) 0) (deriv γ 0) -
    bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 1) (deriv (α 1)) 0) (deriv γ 0) +
    1 / ℓ + 3 / (L - ℓ) +
    ∫ τ in (0 : ℝ)..ℓ, (1 - τ ^ 2 / ℓ ^ 2) * κ 2 τ
  have hRHS_neg : RHS < 0 := hlt_zero
  let ε : ℝ := (-RHS) / 8
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hm₁ : -1 / (L - ℓ) < (0 : ℝ) :=
    div_neg_of_neg_of_pos (by norm_num) hsub_pos
  have hm₃ : -1 / (L - ℓ) < 1 / ℓ :=
    hm₁.trans (by positivity)
  obtain ⟨f₁, hf₁_sm, hf₁_0, hf₁_L, hf₁_dir, hf₁_κ⟩ :=
    exists_smooth_min_hinge_approx hℓ_pos hℓ_lt hm₁ ((hκ_cont 0).add (hκ_cont 1)) hε_pos
  obtain ⟨f₃, hf₃_sm, hf₃_0, hf₃_L, hf₃_dir, hf₃_κ⟩ :=
    exists_smooth_min_hinge_approx hℓ_pos hℓ_lt hm₃ (hκ_cont 2) hε_pos
  have hf₁_0_val : f₁ 0 = 1 := by rw [hf₁_0]; dsimp [A₁]; ring
  have hf₁_L_val : f₁ L = 0 := by
    rw [hf₁_L]; dsimp [B_lin]; field_simp [ne_of_gt hsub_pos]; ring
  have hf₃_0_val : f₃ 0 = 0 := by
    rw [hf₃_0]; dsimp [A₃]; field_simp [ne_of_gt hℓ_pos]; ring
  have hf₃_L_val : f₃ L = 0 := by
    rw [hf₃_L]; dsimp [B_lin]; field_simp [ne_of_gt hsub_pos]; ring
  have hE_unit : ∀ i : Fin 3, ∀ τ ∈ Icc 0 L, quadForm4 (S.g (γ τ)) (E_fr i τ) = 1 := by
    intro i τ hτ
    simpa [quadForm4] using hE_on τ hτ i i
  have hb0 := free_sphere_single_index_bound S hR hL_eq hL_pos hδ_pos hε₁
    hγ0_mem hγL_mem hγ_maps hγ_sm hγ_unit hγ_len hgeo
    (hE_sm 0) (hE_par 0) (hE_orth 0) (hE_unit 0)
    (hα_sm 0) (hα0 0) (hα_deriv0 0) (hα_mem 0) hf₁_sm hf₁_0_val hf₁_L_val
  have hb1 := free_sphere_single_index_bound S hR hL_eq hL_pos hδ_pos hε₁
    hγ0_mem hγL_mem hγ_maps hγ_sm hγ_unit hγ_len hgeo
    (hE_sm 1) (hE_par 1) (hE_orth 1) (hE_unit 1)
    (hα_sm 1) (hα0 1) (hα_deriv0 1) (hα_mem 1) hf₁_sm hf₁_0_val hf₁_L_val
  have hb2 := fixed_endpoints_single_index_bound S hR hL_eq hL_pos hδ_pos
    hγ0_mem hγL_mem hγ_maps hγ_sm hγ_unit hγ_len hgeo
    (hE_sm 2) (hE_par 2) (hE_orth 2) (hE_unit 2) hf₃_sm hf₃_0_val hf₃_L_val
  have hdir1_val : ℓ * (0 : ℝ) ^ 2 + (L - ℓ) * (-1 / (L - ℓ)) ^ 2 = 1 / (L - ℓ) := by
    field_simp [ne_of_gt hsub_pos]; ring
  have hdir3_val : ℓ * (1 / ℓ) ^ 2 + (L - ℓ) * (-1 / (L - ℓ)) ^ 2 = 1 / ℓ + 1 / (L - ℓ) := by
    field_simp [ne_of_gt hℓ_pos, ne_of_gt hsub_pos]; ring
  rw [hdir1_val] at hf₁_dir
  rw [hdir3_val] at hf₃_dir
  have hsplit_f₁ :
      (∫ τ in (0 : ℝ)..L, (f₁ τ) ^ 2 * (κ 0 τ + κ 1 τ)) =
      (∫ τ in (0 : ℝ)..L, (f₁ τ) ^ 2 * κ 0 τ) +
      (∫ τ in (0 : ℝ)..L, (f₁ τ) ^ 2 * κ 1 τ) := by
    have hi0 : IntervalIntegrable (fun τ => (f₁ τ) ^ 2 * κ 0 τ) volume 0 L :=
      (((hf₁_sm.continuous.pow 2).continuousOn).mul (hκ_cont 0)).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    have hi1 : IntervalIntegrable (fun τ => (f₁ τ) ^ 2 * κ 1 τ) volume 0 L :=
      (((hf₁_sm.continuous.pow 2).continuousOn).mul (hκ_cont 1)).intervalIntegrable_of_Icc
        (le_of_lt hL_pos)
    rw [← intervalIntegral.integral_add hi0 hi1]
    refine intervalIntegral.integral_congr fun τ _ => by ring
  rw [hsplit_f₁] at hf₁_κ
  have hκ1_lb := (abs_le.mp hf₁_κ).1
  have hκ3_lb := (abs_le.mp hf₃_κ).1
  change 0 ≤ -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 0) (deriv (α 0)) 0) (deriv γ 0) +
      (∫ τ in (0 : ℝ)..L, (deriv f₁ τ) ^ 2) -
      (∫ τ in (0 : ℝ)..L, (f₁ τ) ^ 2 * κ 0 τ) at hb0
  change 0 ≤ -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 1) (deriv (α 1)) 0) (deriv γ 0) +
      (∫ τ in (0 : ℝ)..L, (deriv f₁ τ) ^ 2) -
      (∫ τ in (0 : ℝ)..L, (f₁ τ) ^ 2 * κ 1 τ) at hb1
  change 0 ≤ (∫ τ in (0 : ℝ)..L, (deriv f₃ τ) ^ 2) -
      (∫ τ in (0 : ℝ)..L, (f₃ τ) ^ 2 * κ 2 τ) at hb2
  have hRHS_def : RHS =
      -bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 0) (deriv (α 0)) 0) (deriv γ 0) -
      bilinForm4 (S.g (γ 0)) (covDerivAlongCurve4 S.g (α 1) (deriv (α 1)) 0) (deriv γ 0) +
      1 / ℓ + 3 / (L - ℓ) +
      ∫ τ in (0 : ℝ)..ℓ, (1 - τ ^ 2 / ℓ ^ 2) * κ 2 τ := rfl
  have h3_div : 1 / (L - ℓ) + 1 / (L - ℓ) + (1 / ℓ + 1 / (L - ℓ)) = 1 / ℓ + 3 / (L - ℓ) := by ring
  linarith [hb0, hb1, hb2, hf₁_dir, hf₃_dir, hκ1_lb, hκ3_lb, hcurv_sum_le, hRHS_def, h3_div,
    show ε = (-RHS) / 8 from rfl]

end TruthMines.Results.StationaryProperTimeMass
