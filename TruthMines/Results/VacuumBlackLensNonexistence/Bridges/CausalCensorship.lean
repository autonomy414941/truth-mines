module

public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Raychaudhuri
public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.Geroch
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AffineEnergy
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEndpointGraph
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.PushUp
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Causality
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Five-Dimensional Null Raychaudhuri, Geroch `π₁` Splitting, and Avez–Seifert Null Geodesics

Connects `TruthMines.Core.Geometry.Lorentzian.{NullOptics,CauchySplitting,GlobalMaximization}`
directly to Track 3's topological censorship infrastructure (`OrbitSpace.Causality`):

1. **Five-dimensional Null Raychaudhuri & Focusing Obstruction**:
   Core's `NullOptics.Raychaudhuri` and `FocusingBound` hardcode `finrank ℝ E = 4` (`-θ²/2`).
   Using Core's dimension-independent `ObserverFrame.observer_basis_signed_indexed` and
   `NullOptics.affine_expansion_rate`, we prove the exact 5D counterparts (`finrank ℝ E = 5`,
   3D spacelike screen):
   - `observer_basis_signed_pair_5d` (aligned 5D signed orthonormal frame `(t, u, e₂, e₃, e₄)`),
   - `trace_square_shear_signed_5d` & `expansion_sq_le_three_trace_square_5d`
     (`(tr B)² ≤ 3 tr(B²)`),
   - `shearSquared5` & `null_raychaudhuri_eq_5d`
     (`dθ/ds = -θ²/3 - σ² - Ric(K, K)` with `0 ≤ σ²`),
   - `affine_length_lt_of_optical_inequality_5d` & `null_focusing_time_lt_5d`
     (`b - a < -3 / θ(a)`),
   - `no_neg_to_pos_expansion_5d` (`θ(a) < 0` and `Ric(K, K) ≥ 0` forbid `0 < θ(b)`).
2. **Geroch Splitting Fundamental-Group Bridge**:
   Combines `CauchySplitting.globallyHyperbolic_topological_splitting` (`(ℝ × A) ≃ₜ M`) with
   `fundamentalGroup_prod_real_equiv` to prove
   - `fundamentalGroup_equiv_cauchy_of_globallyHyperbolic` (`π₁(M, p) ≃* π₁(A, q)` for every
     achronal Cauchy hypersurface `A`),
   - `cauchy_simplyConnected_of_causal_homotopy` (combining directly with Track 3's
     `OrbitSpace.fundamentalGroup_subsingleton_of_causal_homotopy`).
3. **Avez–Seifert Achronal Null Geodesic Realization**:
   Combines `GeodesicExponential.avez_seifert` with `SmoothCurvePiece.timelike_of_affine_positive_length`
   and `SmoothCurvePiece.affine_energy` to prove `exists_null_geodesic_of_causal_not_chronological`:
   any distinct achronal causal pair (`T.Causal p q`, `p ≠ q`, `¬ T.Chronological p q`) in a
   globally hyperbolic spacetime is joined by a single smooth affine future-directed **null**
   geodesic (`g(c', c') = 0` everywhere on `[a, b]`).
4. **Compact Time-of-Flight Minimizer & Topological Censorship Obstruction**:
   Combines `GeodesicExponential.globallyHyperbolic_isClosed_causal`,
   `TimeOrientation.isOpen_chronologicalFuture`, `exists_null_geodesic_of_causal_not_chronological`,
   and Track 3's `OrbitSpace.null_index_sum_neg` to prove
   `exists_minimal_timeOfFlight_pair`, `not_chronological_of_minimal_timeOfFlight`,
   `exists_timeOfFlight_minimizer_null_geodesic`, and `no_achronal_minimizer_of_index_neg`.

## Residual Boundary for Unconditional Manifold `π₁(ℰ) = 1`
To close the full manifold-level topological censorship theorem unconditionally from an
asymptotically flat 5D globally hyperbolic vacuum exterior without extra hypotheses, two
general manifold primitives remain outside current Mathlib/Core:
1. Smooth Lorentzian universal covering manifold (`π : M̃ → M` with lifted `LorentzianMetric`,
   `TimeOrientation`, and global hyperbolicity preservation),
2. Smooth manifold second-variation / index-form formula for null geodesics with
   boundary-orthogonal screen fields (`∑ i : Fin 3, I_i = θ_init - θ_final - ∫ Ric(γ', γ')`)
   yielding an actual `T.TimelikePiece` from `OrbitSpace.null_index_sum_neg` +
   `OrbitSpace.timelike_variation_shift_of_neg_index`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Bundle FiberBundle Filter Topology
open scoped Manifold ContDiff Real

namespace TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.NullOptics
open TruthMines.Core.Geometry.Lorentzian.ObserverFrame
open TruthMines.Core.Geometry.Lorentzian.CauchySplitting
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace

/-! ## 1. Five-dimensional Null Raychaudhuri equation and focusing bound -/

section NullOptics5D

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Field5" => PseudoRiemannianMetric.TangentField I M

omit [CompleteSpace E] in
/-- Five-dimensional aligned signed orthonormal frame prescribing the unit timelike observer `t`
and a perpendicular unit spacelike vector `u`, constructed from Core's dimension-independent
`ObserverFrame.observer_basis_signed_indexed` via a positive-orthogonal Householder reflection. -/
theorem observer_basis_signed_pair_5d (g : LorentzianMetric I M) {p : M}
    (hdim : Module.finrank ℝ E = 5) {t u : TangentSpace I p}
    (ht : g.form p t t = -1) (htu : g.form p t u = 0) (hu : g.form p u u = 1) :
    ∃ b : Module.Basis (Fin 5) ℝ (TangentSpace I p), b 0 = t ∧ b 1 = u ∧
      ∀ i j : Fin 5, g.form p (b i) (b j) =
        if i = j then (if i = 0 then -1 else 1) else 0 := by
  obtain ⟨b, hb, hG⟩ := observer_basis_signed_indexed g (0 : Fin 5) (by simpa using hdim) ht
  by_cases h : b 1 = u
  · exact ⟨b, hb, h, hG⟩
  let w : TangentSpace I p := b 1 - u
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have ht1 : g.form p t (b 1) = 0 := by rw [← hb, hG]; norm_num
  have hw_t : g.form p t w = 0 := by simp [w, ht1, htu]
  have hww : 0 < g.form p w w := positive_perpendicular g (by linarith [ht]) hw hw_t
  let a : ℝ := 2 / g.form p w w
  let R : TangentSpace I p →L[ℝ] TangentSpace I p :=
    ContinuousLinearMap.id ℝ (TangentSpace I p) - (a • g.form p w).smulRight w
  have act (v : TangentSpace I p) : R v = v - (a * g.form p w v) • w := by
    simp [R, smul_eq_mul]
  have mul_a : a * g.form p w w = 2 := div_mul_cancel₀ 2 hww.ne'
  have pairing (v : TangentSpace I p) : g.form p w (R v) = -g.form p w v := by
    rw [act]
    simp only [map_sub, map_smul, smul_eq_mul]
    calc
      _ = g.form p w v - (a * g.form p w w) * g.form p w v := by ring
      _ = _ := by rw [mul_a]; ring
  have inv (v : TangentSpace I p) : R (R v) = v := by
    rw [act (R v), pairing, act v]
    module
  have preserve (v z : TangentSpace I p) : g.form p (R v) (R z) = g.form p v z := by
    rw [act v]
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [pairing, act z]
    simp only [map_sub, map_smul, smul_eq_mul, g.symmetric p v w]
    ring
  have fix : R t = t := by
    rw [act, g.symmetric p w t, hw_t, mul_zero, zero_smul, sub_zero]
  have b11 : g.form p (b 1) (b 1) = 1 := by rw [hG]; norm_num
  have ww : g.form p w w = 2 * g.form p w (b 1) := by
    simp [w, hu, b11, g.symmetric p u (b 1)]
    ring
  have mult : a * g.form p w (b 1) = 1 := by
    rw [ww] at mul_a
    nlinarith [mul_a]
  have aim : R (b 1) = u := by
    rw [act, mult, one_smul]
    simp [w]
  let L : TangentSpace I p ≃ₗ[ℝ] TangentSpace I p := LinearEquiv.ofInvolutive R.toLinearMap inv
  let b' := b.map L
  have eq (i : Fin 5) : b' i = R (b i) := rfl
  refine ⟨b', ?_, ?_, ?_⟩
  · rw [eq, hb, fix]
  · rw [eq, aim]
  · intro i j
    rw [eq, eq, preserve, hG]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Exact five-dimensional optical shear identity in a signed orthonormal frame aligned with
the null ray `b 0 + b 1` (3D spacelike screen spanned by `b 2, b 3, b 4`). -/
theorem trace_square_shear_signed_5d (g : LorentzianMetric I M) {p : M}
    (b : Module.Basis (Fin 5) ℝ (TangentSpace I p))
    (B : TangentSpace I p →ₗ[ℝ] TangentSpace I p)
    (gram : ∀ i j : Fin 5, g.form p (b i) (b j) =
      if i = j then (if i = 0 then -1 else 1) else 0)
    (hgeo : B (b 0 + b 1) = 0)
    (hnull : ∀ v, g.form p (b 0 + b 1) (B v) = 0)
    (htwist23 : g.form p (b 2) (B (b 3)) = g.form p (b 3) (B (b 2)))
    (htwist34 : g.form p (b 3) (B (b 4)) = g.form p (b 4) (B (b 3)))
    (htwist42 : g.form p (b 4) (B (b 2)) = g.form p (b 2) (B (b 4))) :
    3 * LinearMap.trace ℝ (TangentSpace I p) (B * B) -
      (LinearMap.trace ℝ (TangentSpace I p) B) ^ 2 =
      (g.form p (b 2) (B (b 2)) - g.form p (b 3) (B (b 3))) ^ 2 +
      (g.form p (b 3) (B (b 3)) - g.form p (b 4) (B (b 4))) ^ 2 +
      (g.form p (b 4) (B (b 4)) - g.form p (b 2) (B (b 2))) ^ 2 +
      6 * (g.form p (b 2) (B (b 3)) ^ 2 + g.form p (b 3) (B (b 4)) ^ 2 +
        g.form p (b 4) (B (b 2)) ^ 2) := by
  classical
  let A := LinearMap.toMatrix b b B
  have coef (i : Fin 5) : (g.form p (b i)).toLinearMap =
      (if i = 0 then -1 else 1 : ℝ) • b.coord i := by
    apply b.ext
    intro j
    change g.form p (b i) (b j) = (if i = 0 then -1 else 1 : ℝ) * b.repr (b j) i
    rw [gram]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  have entries (i j : Fin 5) : g.form p (b i) (B (b j)) =
      (if i = 0 then -1 else 1 : ℝ) * A i j := by
    simpa only [A, LinearMap.toMatrix_apply, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, ContinuousLinearMap.coe_coe] using
      DFunLike.congr_fun (coef i) (B (b j))
  have col (i : Fin 5) : A i 1 = -A i 0 := by
    have e := congrArg (b.coord i) hgeo
    simp only [map_add, map_zero] at e
    have e' : A i 0 + A i 1 = 0 := by
      simpa only [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using e
    linarith
  have row (j : Fin 5) : A 1 j = A 0 j := by
    have e := hnull (b j)
    simp only [map_add, _root_.add_apply, entries] at e
    norm_num at e
    linarith
  have sym32 : A 3 2 = A 2 3 := by simpa [entries] using htwist23.symm
  have sym43 : A 4 3 = A 3 4 := by simpa [entries] using htwist34.symm
  have sym24 : A 2 4 = A 4 2 := by simpa [entries] using htwist42.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_mul]
  change 3 * (A * A).trace - A.trace ^ 2 = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_five,
    row, col, entries, sym32, sym43, sym24]
  norm_num
  ring

omit [CompleteSpace E] in
/-- Five-dimensional intrinsic shear inequality: for any self-adjoint screen endomorphism of
a null direction in a 5D Lorentzian tangent space, `(tr B)² ≤ 3 tr(B²)`. -/
theorem expansion_sq_le_three_trace_square_5d (g : LorentzianMetric I M) {p : M}
    (hdim : Module.finrank ℝ E = 5) {k : TangentSpace I p} (hk : k ≠ 0)
    (hkk : g.form p k k = 0)
    (B : TangentSpace I p →ₗ[ℝ] TangentSpace I p) (hgeo : B k = 0)
    (hnull : ∀ v, g.form p k (B v) = 0)
    (twist : ∀ u v, g.form p k u = 0 → g.form p k v = 0 →
      g.form p u (B v) = g.form p v (B u)) :
    (LinearMap.trace ℝ (TangentSpace I p) B) ^ 2 ≤
      3 * LinearMap.trace ℝ (TangentSpace I p) (B * B) := by
  classical
  obtain ⟨t, htt, hpos⟩ := g.index_one p
  let a : ℝ := -(g.form p t k)
  have ha : a ≠ 0 := by
    intro h
    have htk : g.form p t k = 0 := neg_eq_zero.mp h
    exact (hpos k htk hk).ne' hkk
  have htk : g.form p t k = -a := by simp [a]
  have hkt : g.form p k t = -a := (g.symmetric p k t).trans htk
  let u : TangentSpace I p := a⁻¹ • k - t
  have htu : g.form p t u = 0 := by
    simp [u, htk, htt, smul_eq_mul, ha]
  have huu : g.form p u u = 1 := by
    simp [u, smul_eq_mul, hkk, htt, hkt, htk, ha]
  obtain ⟨b, hb0, hb1, gram⟩ := observer_basis_signed_pair_5d g hdim htt htu huu
  have axis : b 0 + b 1 = a⁻¹ • k := by rw [hb0, hb1]; dsimp [u]; abel
  have geo : B (b 0 + b 1) = 0 := by simp [axis, hgeo]
  have null : ∀ v, g.form p (b 0 + b 1) (B v) = 0 := by
    intro v; simp [axis, hnull]
  have ker (j : Fin 5) (h0 : j ≠ 0) (h1 : j ≠ 1) : g.form p k (b j) = 0 := by
    have z : g.form p (b 0 + b 1) (b j) = 0 := by
      simp [gram, Ne.symm h0, Ne.symm h1]
    rw [axis] at z
    simpa [smul_eq_mul, ha] using z
  have sh := trace_square_shear_signed_5d g b B gram geo null
    (twist (b 2) (b 3) (ker 2 (by decide) (by decide)) (ker 3 (by decide) (by decide)))
    (twist (b 3) (b 4) (ker 3 (by decide) (by decide)) (ker 4 (by decide) (by decide)))
    (twist (b 4) (b 2) (ker 4 (by decide) (by decide)) (ker 2 (by decide) (by decide)))
  nlinarith [sq_nonneg (g.form p (b 2) (B (b 2)) - g.form p (b 3) (B (b 3))),
    sq_nonneg (g.form p (b 3) (B (b 3)) - g.form p (b 4) (B (b 4))),
    sq_nonneg (g.form p (b 4) (B (b 4)) - g.form p (b 2) (B (b 2))),
    sq_nonneg (g.form p (b 2) (B (b 3))),
    sq_nonneg (g.form p (b 3) (B (b 4))),
    sq_nonneg (g.form p (b 4) (B (b 2)))]

/-- Squared norm of the trace-free optical shear tensor on the 3D spacelike screen of a
five-dimensional null geodesic congruence: `σ² = tr(B²) - θ² / 3`. -/
def shearSquared5 (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Field5) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) ((D K p).toLinearMap * (D K p).toLinearMap) -
    (expansion D K p) ^ 2 / 3

/-- **Five-dimensional Null Raychaudhuri equation**:
for any smooth irrotational affine null geodesic congruence on an open subset of a 5D
Lorentzian manifold, `dθ/ds = -θ²/3 - σ² - Ric(K, K)` with `0 ≤ σ²`. -/
theorem null_raychaudhuri_eq_5d (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 5)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field5) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K))
    (hne : ∀ q ∈ U, K q ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0)
    (hgeo : ∀ q ∈ U, D K q (K q) = 0)
    (hw : IsIrrotationalOn g D K U) :
    MDiffAt (expansion D K) p ∧
    mvfderiv I (expansion D K) p (K p) =
      -(expansion D K p) ^ 2 / 3 - shearSquared5 D K p -
        ricciTensor D hs ht p (K p) (K p) ∧
    0 ≤ shearSquared5 D K p := by
  have hr := affine_expansion_rate D hs ht K hU hp hK hgeo
  have ha := expansion_sq_le_three_trace_square_5d g hdim (hne p hp) (hnull p hp)
    (D K p).toLinearMap (hgeo p hp)
    (optical_image_perpendicular g D hc K hU hp hK hnull)
    (hw p hp)
  refine ⟨hr.1, ?_, ?_⟩
  · rw [hr.2, shearSquared5]
    ring
  · unfold shearSquared5 expansion
    linarith

/-- Sharp five-dimensional real-variable optical comparison: if `θ' ≤ -θ²/3` on `(a, b)`
and `θ(a) < 0`, then `θ < 0` everywhere on `[a, b]` and `b - a < -(3 / θ(a))`. -/
theorem affine_length_lt_of_optical_inequality_5d {a b : ℝ} (hab : a ≤ b)
    {θ d : ℝ → ℝ} (hd : ∀ s ∈ Icc a b, HasDerivWithinAt θ (d s) (Icc a b) s)
    (hineq : ∀ s ∈ interior (Icc a b), d s ≤ -(θ s ^ 2) / 3) (ha : θ a < 0) :
    (∀ s ∈ Icc a b, θ s < 0) ∧ b - a < -(3 / θ a) := by
  have hda : ∀ s ∈ interior (Icc a b), HasDerivAt θ (d s) s :=
    fun s hs => (hd s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
  have hm : AntitoneOn θ (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun s hs => (hd s hs).continuousWithinAt
    · exact fun s hs => (hda s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hda s hs).deriv]
      linarith [hineq s hs, sq_nonneg (θ s)]
  have hneg : ∀ s ∈ Icc a b, θ s < 0 :=
    fun s hs => lt_of_le_of_lt (hm (left_mem_Icc.mpr hab) hs hs.1) ha
  have hinv : ∀ s ∈ interior (Icc a b), HasDerivAt θ⁻¹ (-d s / θ s ^ 2) s :=
    fun s hs => (hda s hs).inv (hneg s (interior_subset hs)).ne
  have hrate : ∀ s ∈ interior (Icc a b), (1 / 3 : ℝ) ≤ deriv θ⁻¹ s := by
    intro s hs
    rw [(hinv s hs).deriv]
    apply (le_div_iff₀ (sq_pos_of_ne_zero (hneg s (interior_subset hs)).ne)).mpr
    linarith [hineq s hs]
  have hdiff := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (f := θ⁻¹) (fun s hs => ((hd s hs).inv (hneg s hs).ne).continuousWithinAt)
    (fun s hs => (hinv s hs).differentiableAt.differentiableWithinAt) hrate
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  change 1 / 3 * (b - a) ≤ (θ b)⁻¹ - (θ a)⁻¹ at hdiff
  refine ⟨hneg, ?_⟩
  rw [div_eq_mul_inv]
  linarith [inv_lt_zero.mpr (hneg b (right_mem_Icc.mpr hab))]

/-- **Five-dimensional affine focusing bound & negative-to-positive expansion obstruction**:
along any integral curve of a smooth irrotational affine null geodesic congruence on a 5D
Lorentzian manifold with `0 ≤ Ric(K, K)` (in particular any vacuum spacetime), if
`expansion D K (γ a) < 0` then:
1. `expansion D K (γ s) < 0` for all `s ∈ Icc a b` (in particular, `¬ 0 < expansion D K (γ b)`),
2. `b - a < -(3 / expansion D K (γ a))`. -/
theorem null_focusing_time_lt_5d (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 5)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field5) {U : Set M} (hU : IsOpen U)
    (hK : CMDiff[U] ∞ (T% K))
    (hne : ∀ q ∈ U, K q ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0)
    (hgeo : ∀ q ∈ U, D K q (K q) = 0)
    (hw : IsIrrotationalOn g D K U)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → M) (hγ : MapsTo γ (Icc a b) U)
    (hvel : ∀ s ∈ Icc a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s))))
    (hRic : ∀ s ∈ Icc a b, 0 ≤ ricciTensor D hs ht (γ s) (K (γ s)) (K (γ s)))
    (ha : expansion D K (γ a) < 0) :
    (∀ s ∈ Icc a b, expansion D K (γ s) < 0) ∧ b - a < -(3 / expansion D K (γ a)) := by
  let θ := (expansion D K) ∘ γ
  let d := fun s => mvfderiv I (expansion D K) (γ s) (K (γ s))
  have hRay (s : ℝ) (h : s ∈ Icc a b) :=
    null_raychaudhuri_eq_5d g hdim D hs ht hc K hU (hγ h) hK hne hnull hgeo hw
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt θ (d s) (Icc a b) s := by
    intro s h
    have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ (Icc a b) s
        ((mfderiv I 𝓘(ℝ, ℝ) (expansion D K) (γ s)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))) :=
      (hRay s h).1.hasMFDerivAt.comp_hasMFDerivWithinAt s (hvel s h)
    let T : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ, ℝ) (expansion D K) (γ s)).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))
    have H : HasFDerivWithinAt θ T (Icc a b) s := hm.hasFDerivWithinAt
    have eq : T 1 = d s := by
      change ((mfderiv I 𝓘(ℝ, ℝ) (expansion D K) (γ s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))) 1 = _
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul]
      rfl
    rw [← eq]
    exact (hasFDerivWithinAt_iff_hasDerivWithinAt (f' := T)).mp H
  have hi : ∀ s ∈ interior (Icc a b), d s ≤ -(θ s) ^ 2 / 3 := by
    intro s h
    have e := (hRay s (interior_subset h)).2
    have hr := hRic s (interior_subset h)
    change mvfderiv I (expansion D K) (γ s) (K (γ s)) ≤ -(expansion D K (γ s)) ^ 2 / 3
    linarith [e.1, e.2]
  exact affine_length_lt_of_optical_inequality_5d hab hd hi ha

/-- **5D Topological-Censorship No-Negative-to-Positive-Expansion Obstruction**:
a smooth irrotational affine null geodesic congruence in a 5D spacetime satisfying the null
convergence condition (`0 ≤ Ric(K, K)`) cannot remain regular while transitioning from
initially contracting (`θ(γ a) < 0`) to finally expanding (`0 < θ(γ b)`). -/
theorem no_neg_to_pos_expansion_5d (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 5)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field5) {U : Set M} (hU : IsOpen U)
    (hK : CMDiff[U] ∞ (T% K))
    (hne : ∀ q ∈ U, K q ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0)
    (hgeo : ∀ q ∈ U, D K q (K q) = 0)
    (hw : IsIrrotationalOn g D K U)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → M) (hγ : MapsTo γ (Icc a b) U)
    (hvel : ∀ s ∈ Icc a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s))))
    (hRic : ∀ s ∈ Icc a b, 0 ≤ ricciTensor D hs ht (γ s) (K (γ s)) (K (γ s)))
    (ha : expansion D K (γ a) < 0) (hb : 0 < expansion D K (γ b)) : False := by
  have hneg := (null_focusing_time_lt_5d g hdim D hs ht hc K hU hK hne hnull hgeo hw
    hab γ hγ hvel hRic ha).1 b (right_mem_Icc.mpr hab)
  linarith

end NullOptics5D

/-! ## 2. Geroch splitting fundamental-group bridge -/

section GerochFundamentalGroup

/-- Homeomorphisms induce multiplicative isomorphisms on fundamental groups. -/
def fundamentalGroupCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv g := by
    rw [FundamentalGroup.mapOfEq_apply]
    rcases g with ⟨q⟩
    refine Quotient.inductionOn q fun p => ?_
    change FundamentalGroup.fromArrow
      ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map ⟦p⟧ ⟨e, e.continuous⟩)
        ⟨e.symm, e.symm.continuous⟩).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) =
      FundamentalGroup.fromArrow ⟦p⟧
    congr 1
    apply Quotient.sound
    change Path.Homotopic (((p.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) p
    have heq : ((p.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = p := by
      ext t; exact e.symm_apply_apply (p t)
    rw [heq]
  right_inv g := by
    rw [FundamentalGroup.mapOfEq_apply]
    rcases g with ⟨q⟩
    refine Quotient.inductionOn q fun p => ?_
    change FundamentalGroup.fromArrow (Path.Homotopic.Quotient.map
      ((Path.Homotopic.Quotient.map ⟦p⟧ ⟨e.symm, e.symm.continuous⟩).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) ⟨e, e.continuous⟩) =
      FundamentalGroup.fromArrow ⟦p⟧
    congr 1
    apply Quotient.sound
    change Path.Homotopic ((((p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm).map e.continuous)) p
    have heq : (((p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm).map e.continuous) = p := by
      ext t; exact e.apply_symm_apply (p t)
    rw [heq]
  map_mul' := (FundamentalGroup.map ⟨e, e.continuous⟩ x).map_mul

/-- Multiplying a topological space by `ℝ` does not change its fundamental group:
`π₁(ℝ × Σ, (t₀, q)) ≃* π₁(Σ, q)`. -/
def fundamentalGroupProdRealEquiv {S : Type*} [TopologicalSpace S] (t₀ : ℝ) (q : S) :
    FundamentalGroup (ℝ × S) (t₀, q) ≃* FundamentalGroup S q where
  toFun := FundamentalGroup.map ContinuousMap.snd (t₀, q)
  invFun := FundamentalGroup.map ⟨fun y => (t₀, y), continuous_const.prodMk continuous_id⟩ q
  left_inv g := by
    rcases g with ⟨r⟩
    refine Quotient.inductionOn r fun p => ?_
    change FundamentalGroup.fromArrow (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map ⟦p⟧ ContinuousMap.snd)
      ⟨fun y => (t₀, y), continuous_const.prodMk continuous_id⟩) =
      FundamentalGroup.fromArrow ⟦p⟧
    congr 1
    apply Quotient.sound
    refine ⟨{
      toFun := fun z =>
        ((1 - (z.1 : ℝ)) * t₀ + (z.1 : ℝ) * (p z.2).1, (p z.2).2)
      continuous_toFun := by
        refine Continuous.prodMk ?_ (continuous_snd.comp (p.continuous.comp continuous_snd))
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_fst.comp (p.continuous.comp continuous_snd)))
      map_zero_left := fun t => by
        show ((1 - (0 : ℝ)) * t₀ + (0 : ℝ) * (p t).1, (p t).2) = (t₀, (p t).2)
        apply Prod.ext <;> [ring; rfl]
      map_one_left := fun t => by
        show ((1 - (1 : ℝ)) * t₀ + (1 : ℝ) * (p t).1, (p t).2) = p t
        apply Prod.ext <;> [ring; rfl]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · have hs := p.source
          apply Prod.ext
          · show (1 - (s : ℝ)) * t₀ + (s : ℝ) * (p 0).1 = t₀
            rw [hs]; ring
          · show (p 0).2 = (p 0).2
            rfl
        · have ht' := p.target
          apply Prod.ext
          · show (1 - (s : ℝ)) * t₀ + (s : ℝ) * (p 1).1 = t₀
            rw [ht']; ring
          · show (p 1).2 = (p 1).2
            rfl }⟩
  right_inv g := by
    rcases g with ⟨r⟩
    refine Quotient.inductionOn r fun p => ?_
    change FundamentalGroup.fromArrow (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map ⟦p⟧ ⟨fun y => (t₀, y), continuous_const.prodMk continuous_id⟩)
      ContinuousMap.snd) =
      FundamentalGroup.fromArrow ⟦p⟧
    congr 1
  map_mul' := (FundamentalGroup.map ContinuousMap.snd (t₀, q)).map_mul

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [Nonempty M] [SecondCountableTopology M]

/-- **Geroch Splitting Fundamental-Group Bridge**:
on any globally hyperbolic spacetime `(M, G, T)` (`T.StronglyCausal` and compact causal diamonds),
for every achronal Cauchy hypersurface `A` and every basepoint `p : M`, there exists `q : A` such
that `π₁(M, p) ≃* π₁(A, q)` (obtained directly from `CauchySplitting.globallyHyperbolic_topological_splitting`). -/
theorem fundamentalGroup_equiv_cauchy_of_globallyHyperbolic
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    (hCompact : ∀ x y : M, IsCompact (T.causalDiamond x y))
    {A : Set M} (hCauchy : T.IsCauchyOn A univ) (hAch : Achronal T A) (p : M) :
    ∃ q : A, Nonempty (FundamentalGroup M p ≃* FundamentalGroup A q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hSplitA, _⟩ :=
    globallyHyperbolic_topological_splitting hStrong hCompact
  obtain ⟨e, _⟩ := hSplitA A hCauchy hAch
  let z := e.symm p
  refine ⟨z.2, ⟨?_⟩⟩
  have h1 : FundamentalGroup M p ≃* FundamentalGroup (ℝ × A) z :=
    fundamentalGroupCongr e.symm p
  have h2 : FundamentalGroup (ℝ × A) z ≃* FundamentalGroup A z.2 :=
    fundamentalGroupProdRealEquiv z.1 z.2
  exact h1.trans h2

/-- **Direct Track 3 + Core Geroch Bridge**:
combining `fundamentalGroup_equiv_cauchy_of_globallyHyperbolic` with Track 3's
`OrbitSpace.fundamentalGroup_subsingleton_of_causal_homotopy`, if every causal path between
asymptotic endpoints in `M_ext` is homotopic into `M_ext`, then EVERY achronal Cauchy
hypersurface `A` of a globally hyperbolic spacetime has trivial fundamental group `π₁(A, q) = 1`. -/
theorem cauchy_simplyConnected_of_causal_homotopy
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    (hCompact : ∀ x y : M, IsCompact (T.causalDiamond x y))
    {A : Set M} (hCauchy : T.IsCauchyOn A univ) (hAch : Achronal T A)
    (M_ext : Set M)
    (hExtSimplyConn : ∀ x₀ ∈ M_ext, ∀ μ : Path x₀ x₀, (∀ t, μ t ∈ M_ext) →
      μ.Homotopic (Path.refl x₀))
    (IsCausal : ∀ {a b : M}, Path a b → Prop)
    (hCausal_trans : ∀ {a b c : M} {p : Path a b} {q : Path b c},
      IsCausal p → IsCausal q → IsCausal (p.trans q))
    (hLocal : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ (a b : M), a ∈ M_ext ∧ b ∈ M_ext ∧
      ∃ (cp : Path a p) (dp : Path p b), IsCausal cp ∧ IsCausal dp ∧
      ∃ (τ : ∀ q ∈ U, Path p q),
        (∀ (q : M) (hq : q ∈ U), ∃ c' : Path a q, IsCausal c' ∧ (cp.trans (τ q hq)).Homotopic c') ∧
        (∀ (q : M) (hq : q ∈ U), ∃ d' : Path q b, IsCausal d' ∧ ((τ q hq).symm.trans dp).Homotopic d') ∧
        (∀ {y z : M} (hy : y ∈ U) (hz : z ∈ U) (segP : Path y z),
          (∀ t, segP t ∈ U) → segP.Homotopic ((τ y hy).symm.trans (τ z hz))))
    (hCausalTriv : ∀ {a b : M}, a ∈ M_ext → b ∈ M_ext → ∀ γ : Path a b, IsCausal γ →
      ∃ μ : Path a b, (∀ t, μ t ∈ M_ext) ∧ γ.Homotopic μ)
    {x₀ : M} (hx₀ : x₀ ∈ M_ext) :
    ∃ q : A, Subsingleton (FundamentalGroup A q) := by
  have hSubM : Subsingleton (FundamentalGroup M x₀) :=
    fundamentalGroup_subsingleton_of_causal_homotopy M_ext hExtSimplyConn IsCausal
      hCausal_trans hLocal hCausalTriv hx₀
  obtain ⟨q, ⟨e⟩⟩ := fundamentalGroup_equiv_cauchy_of_globallyHyperbolic
    hStrong hCompact hCauchy hAch x₀
  exact ⟨q, e.symm.injective.subsingleton⟩

end GerochFundamentalGroup

/-! ## 3. Avez–Seifert achronal null geodesic realization and time-of-flight minimizers -/

section AvezSeifertNullGeodesic

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **Avez–Seifert Achronal Null Geodesic Realization**:
in a strongly causal spacetime, any distinct causal pair `(p, q)` with compact causal diamond
`J⁺(p) ∩ J⁻(q)` that is **achronal** (`¬ T.Chronological p q`) is joined by a single smooth
affine future-directed **null** geodesic `c : SmoothCurvePiece 𝓘(ℝ, E) p q` satisfying
`G.form (c.curve t) (c'(t)) (c'(t)) = 0` for all `t ∈ Icc c.start c.finish`. -/
theorem exists_null_geodesic_of_causal_not_chronological
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    {p q : M} (hCausal : T.Causal p q) (hne : p ≠ q)
    (hCompact : IsCompact (T.causalDiamond p q))
    (hNotChron : ¬ T.Chronological p q) :
    ∃ D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _),
      G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
      ∃ c : SmoothCurvePiece 𝓘(ℝ, E) p q,
        c.IsFutureCausal T ∧ c.IsAffineGeodesic D ∧ c.properTime G = 0 ∧
        ∀ t ∈ Icc c.start c.finish,
          G.form (c.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c.curve t)
            (curveVelocity (I := 𝓘(ℝ, E)) c.curve t) = 0 := by
  obtain ⟨D, hmet, htor, c, hc, hgeo, _⟩ := avez_seifert hStrong hCausal hne hCompact
  have hlen_nonpos : c.properTime G ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have htl : c.IsFutureTimelike T := c.timelike_of_affine_positive_length hmet hgeo hc hpos
    have hchr : T.Chronological p q := TimeOrientation.TimelikePiece.chronological ⟨c, htl⟩
    exact hNotChron hchr
  have hspeed_nonneg : 0 ≤ c.properTimeSpeed G c.start := Real.sqrt_nonneg _
  have hlen_eq : c.properTime G = (c.finish - c.start) * c.properTimeSpeed G c.start :=
    c.affine_length hmet hgeo
  have hlen_nonneg : 0 ≤ c.properTime G := by
    rw [hlen_eq]
    exact mul_nonneg (sub_nonneg.mpr c.ordered.le) hspeed_nonneg
  have hlen_zero : c.properTime G = 0 := le_antisymm hlen_nonpos hlen_nonneg
  have hspeed_zero : c.properTimeSpeed G c.start = 0 := by
    rw [hlen_zero] at hlen_eq
    exact (mul_eq_zero.mp hlen_eq.symm).resolve_left (sub_pos.mpr c.ordered).ne'
  have hstart_le : G.form (c.curve c.start) (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start) ≤ 0 :=
    (hc c.start (left_mem_Icc.mpr c.ordered.le)).1.1
  have hstart_zero : G.form (c.curve c.start) (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start)
      (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start) = 0 := by
    unfold SmoothCurvePiece.properTimeSpeed at hspeed_zero
    have hneg_zero : -(G.form (c.curve c.start) (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start)
        (curveVelocity (I := 𝓘(ℝ, E)) c.curve c.start)) = 0 :=
      (Real.sqrt_eq_zero (neg_nonneg.mpr hstart_le)).mp hspeed_zero
    linarith
  refine ⟨D, hmet, htor, c, hc, hgeo, hlen_zero, fun t ht => ?_⟩
  rw [c.affine_energy hmet hgeo ht, hstart_zero]

/-- **Compact Time-of-Flight Minimizer Attainment**:
in a globally hyperbolic spacetime, for any two compact sets `K₀, K₁ ⊆ M` admitting at least one
causal pair and any continuous objective `F : M × M → ℝ` (e.g. asymptotic arrival time),
`F` attains its global minimum over `(K₀ ×ˢ K₁) ∩ {z | T.Causal z.1 z.2}`. -/
theorem exists_minimal_timeOfFlight_pair
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    (hCompact : ∀ x y : M, IsCompact (T.causalDiamond x y))
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
    (hNonempty : ∃ p ∈ K₀, ∃ q ∈ K₁, T.Causal p q)
    {F : M × M → ℝ} (hF : Continuous F) :
    ∃ p ∈ K₀, ∃ q ∈ K₁, T.Causal p q ∧
      ∀ p' ∈ K₀, ∀ q' ∈ K₁, T.Causal p' q' → F (p, q) ≤ F (p', q') := by
  let S : Set (M × M) := (K₀ ×ˢ K₁) ∩ {z : M × M | T.Causal z.1 z.2}
  have hClosed : IsClosed {z : M × M | T.Causal z.1 z.2} :=
    globallyHyperbolic_isClosed_causal hStrong hCompact
  have hS_comp : IsCompact S := (hK₀.prod hK₁).inter_right hClosed
  obtain ⟨p₀, hp₀, q₀, hq₀, hC₀⟩ := hNonempty
  have hS_ne : S.Nonempty := ⟨(p₀, q₀), ⟨hp₀, hq₀⟩, hC₀⟩
  obtain ⟨z, hzS, hzMin⟩ := hS_comp.exists_isMinOn hS_ne hF.continuousOn
  refine ⟨z.1, hzS.1.1, z.2, hzS.1.2, hzS.2, fun p' hp' q' hq' hC' => ?_⟩
  exact hzMin ⟨⟨hp', hq'⟩, hC'⟩

omit [T2Space M] in
/-- **Achronality of Time-of-Flight Minimizers**:
if `(p, q)` minimizes `F` among causal pairs in `K₀ ×ˢ K₁` and `q` admits arbitrarily nearby
points in `K₁` with strictly smaller `F(p, ·)` (e.g. shifting backward along an asymptotic
timelike cylinder), then `(p, q)` CANNOT be chronologically related (`¬ T.Chronological p q`),
directly by openness of `I⁺(p)` (`TimeOrientation.isOpen_chronologicalFuture`). -/
theorem not_chronological_of_minimal_timeOfFlight
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    {K₀ K₁ : Set M} {F : M × M → ℝ} {p q : M}
    (hp : p ∈ K₀)
    (hMin : ∀ p' ∈ K₀, ∀ q' ∈ K₁, T.Causal p' q' → F (p, q) ≤ F (p', q'))
    (hPert : ∀ U : Set M, IsOpen U → q ∈ U → ∃ q' ∈ U ∩ K₁, F (p, q') < F (p, q)) :
    ¬ T.Chronological p q := by
  intro hChron
  have hOpen : IsOpen (T.chronologicalFuture {p}) := T.isOpen_chronologicalFuture {p}
  have hqMem : q ∈ T.chronologicalFuture {p} := ⟨p, mem_singleton p, hChron⟩
  obtain ⟨q', ⟨hq'Fut, hq'K₁⟩, hlt⟩ := hPert (T.chronologicalFuture {p}) hOpen hqMem
  obtain ⟨p₁, hp₁, hChron'⟩ := hq'Fut
  rw [mem_singleton_iff.mp hp₁] at hChron'
  have hle : F (p, q) ≤ F (p, q') := hMin p hp q' hq'K₁ hChron'.causal
  linarith

/-- **Time-of-Flight Minimizer Realization by a Smooth Affine Null Geodesic**:
combining `exists_minimal_timeOfFlight_pair`, `not_chronological_of_minimal_timeOfFlight`,
and `exists_null_geodesic_of_causal_not_chronological`, on any globally hyperbolic spacetime with
disjoint compact source/target sets `K₀, K₁` where `K₁` admits local `F`-decreasing perturbations,
the minimal-time causal connection between `K₀` and `K₁` is achronal and realized by a single
smooth affine future-directed null geodesic. -/
theorem exists_timeOfFlight_minimizer_null_geodesic
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    (hCompact : ∀ x y : M, IsCompact (T.causalDiamond x y))
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hDisj : Disjoint K₀ K₁)
    (hNonempty : ∃ p ∈ K₀, ∃ q ∈ K₁, T.Causal p q)
    {F : M × M → ℝ} (hF : Continuous F)
    (hPert : ∀ p ∈ K₀, ∀ q ∈ K₁, T.Chronological p q →
      ∀ U : Set M, IsOpen U → q ∈ U → ∃ q' ∈ U ∩ K₁, F (p, q') < F (p, q)) :
    ∃ p ∈ K₀, ∃ q ∈ K₁,
      (∀ p' ∈ K₀, ∀ q' ∈ K₁, T.Causal p' q' → F (p, q) ≤ F (p', q')) ∧
      ¬ T.Chronological p q ∧
      ∃ D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _),
        G.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
        ∃ c : SmoothCurvePiece 𝓘(ℝ, E) p q,
          c.IsFutureCausal T ∧ c.IsAffineGeodesic D ∧ c.properTime G = 0 ∧
          ∀ t ∈ Icc c.start c.finish,
            G.form (c.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c.curve t)
              (curveVelocity (I := 𝓘(ℝ, E)) c.curve t) = 0 := by
  obtain ⟨p, hp, q, hq, hC, hMin⟩ :=
    exists_minimal_timeOfFlight_pair hStrong hCompact hK₀ hK₁ hNonempty hF
  have hNotChron : ¬ T.Chronological p q := fun hChron =>
    not_chronological_of_minimal_timeOfFlight hp hMin (hPert p hp q hq hChron) hChron
  have hne : p ≠ q := fun heq => Set.disjoint_left.mp hDisj hp (heq ▸ hq)
  obtain ⟨D, hmet, htor, c, hc, hgeo, hlen, hnull⟩ :=
    exists_null_geodesic_of_causal_not_chronological hStrong hC hne (hCompact p q) hNotChron
  exact ⟨p, hp, q, hq, hMin, hNotChron, D, hmet, htor, c, hc, hgeo, hlen, hnull⟩

/-- **Topological Censorship Index-Sum Contradiction Bridge**:
directly couples `exists_timeOfFlight_minimizer_null_geodesic` with Track 3's
`OrbitSpace.null_index_sum_neg`: if a globally hyperbolic spacetime admits a causal pair between
disjoint compact sets `K₀, K₁` with local `F`-decreasing perturbations on `K₁`, and every
achronal null geodesic connecting `K₀` to `K₁` has a 5D screen index sum satisfying
`∑ i : Fin 3, I_i = θ_init - θ_final - ∫ ric` (`θ_init < 0`, `θ_final > 0`, `ric ≥ 0`) where
negative index produces a timelike connection (`T.Chronological p q`), contradiction ensues. -/
theorem no_causal_connection_of_negative_index_bridge
    {G : LorentzianMetric 𝓘(ℝ, E) M} {T : TimeOrientation G}
    (hStrong : T.StronglyCausal)
    (hCompact : ∀ x y : M, IsCompact (T.causalDiamond x y))
    {K₀ K₁ : Set M} (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) (hDisj : Disjoint K₀ K₁)
    {F : M × M → ℝ} (hF : Continuous F)
    (hPert : ∀ p ∈ K₀, ∀ q ∈ K₁, T.Chronological p q →
      ∀ U : Set M, IsOpen U → q ∈ U → ∃ q' ∈ U ∩ K₁, F (p, q') < F (p, q))
    (hIndexShortcut : ∀ p ∈ K₀, ∀ q ∈ K₁,
      ∀ (D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _)),
        G.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
        ∀ c : SmoothCurvePiece 𝓘(ℝ, E) p q,
          c.IsFutureCausal T → c.IsAffineGeodesic D →
          (∀ t ∈ Icc c.start c.finish,
            G.form (c.curve t) (curveVelocity (I := 𝓘(ℝ, E)) c.curve t)
              (curveVelocity (I := 𝓘(ℝ, E)) c.curve t) = 0) →
          ∃ (L : ℝ) (I_val : Fin 3 → ℝ) (θ_init θ_final : ℝ) (ric : ℝ → ℝ),
            0 ≤ L ∧
            (∑ i : Fin 3, I_val i = θ_init - θ_final - ∫ s in (0 : ℝ)..L, ric s) ∧
            θ_init < 0 ∧ 0 < θ_final ∧ (∀ s ∈ Icc 0 L, 0 ≤ ric s) ∧
            ((∃ i : Fin 3, I_val i < 0) → T.Chronological p q)) :
    ∀ p ∈ K₀, ∀ q ∈ K₁, ¬ T.Causal p q := by
  intro p₀ hp₀ q₀ hq₀ hC₀
  obtain ⟨p, hp, q, hq, _, hNotChron, D, hmet, htor, c, hc, hgeo, _, hnull⟩ :=
    exists_timeOfFlight_minimizer_null_geodesic hStrong hCompact hK₀ hK₁ hDisj
      ⟨p₀, hp₀, q₀, hq₀, hC₀⟩ hF hPert
  obtain ⟨L, I_val, θ_init, θ_final, ric, hL, hSum, hInit, hFinal, hRic, hShort⟩ :=
    hIndexShortcut p hp q hq D hmet htor c hc hgeo hnull
  have hNeg := null_index_sum_neg hL I_val θ_init θ_final ric hSum hInit hFinal hRic
  exact hNotChron (hShort hNeg)

end AvezSeifertNullGeodesic

end

end TruthMines.Results.VacuumBlackLensNonexistence.Bridges
