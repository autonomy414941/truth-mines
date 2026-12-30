/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonPartialCalculus

/-!
# Periodic affine Raychaudhuri on the actual degenerate horizon

The radial column of the Gaussian-null metric is constant. At the
zero-radius slice the affine generator connection and its relevant
normal derivative vanish, and the angular optical matrix is exactly
one half the inverse angular metric times its generator derivative.
The vacuum Ricci component then gives the true periodic
Raychaudhuri equation. Positivity of the angular block forces the
generator derivative of that block to vanish.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Filter Set Matrix Finset
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
namespace NormalChart4

open TruthMines.Core.Geometry.Lorentzian

variable {S : HorizonShell4} (c : NormalChart4 S)

def Γc (g : MetricField) := Coordinate.christoffel D (c.metric g)

def angularTimeDerivative (g : MetricField) (z : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => D 0 (fun y => c.metric g y (angularIndex a) (angularIndex b)) z

def opticalMatrix (g : MetricField) (z : E) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • ((c.angularMetric g z)⁻¹ * c.angularTimeDerivative g z)

def generatorExpansion (g : MetricField) (z : E) : ℝ :=
  ∑ i : I, c.Γc g z i i 0

lemma connection_smooth {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (a i j : I) :
    ContDiffOn ℝ ∞ (fun z => c.Γc g z a i j) c.spacetimeDomain :=
  Coordinate.smooth_christoffel e c.spacetimeDomain_open (c.metric_smooth hg)
    (fun _ h => c.metric_det_ne_zero hg h) a i j

lemma expansion_smooth {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) :
    ContDiffOn ℝ ∞ (c.generatorExpansion g) c.spacetimeDomain :=
  ContDiffOn.sum fun i _ => c.connection_smooth hg i i 0

lemma metric_deriv_symm {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (a i j : I) :
    D a (fun y => c.metric g y i j) z = D a (fun y => c.metric g y j i) z :=
  Coordinate.partial_symm e c.spacetimeDomain_open (c.metric_symmetric hg) hz a i j

lemma horizon_metric_lapse_derivatives {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (i : I) :
    D i (fun y => c.metric g y 0 0) z = 0 := by
  by_cases hi : i = 1
  · subst i
    exact c.metric_horizon_radial_lapse_zero hg hz h0
  · exact (c.metric_horizon_time_tangent_deriv_zero hg hz h0 hi).1

lemma horizon_metric_time_derivative {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ}
    {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (i : I) :
    D 0 (fun y => c.metric g y 0 i) z = 0 := by
  fin_cases i
  · exact c.horizon_metric_lapse_derivatives hg hz h0 0
  · exact (c.metric_radial_deriv_zero hg hz 0 0).2
  · exact (c.metric_horizon_time_tangent_deriv_zero hg hz h0 (by decide : (0 : I) ≠ 1)).2 0
  · exact (c.metric_horizon_time_tangent_deriv_zero hg hz h0 (by decide : (0 : I) ≠ 1)).2 1
  · exact (c.metric_horizon_time_tangent_deriv_zero hg hz h0 (by decide : (0 : I) ≠ 1)).2 2

/-- The actual generator is affine on the horizon. -/
lemma horizon_connection_generator_zero {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ}
    {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (i : I) :
    c.Γc g z i 0 0 = 0 := by
  unfold Γc Coordinate.christoffel
  simp only [c.horizon_metric_time_derivative hg hz h0, c.horizon_metric_lapse_derivatives hg hz h0,
    add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

/-- Inverse radial row at the horizon. -/
lemma horizon_inverse_radial_row {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ}
    {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (i : I) :
    (c.metric g z)⁻¹ 1 i = (e i) 0 := by
  rw [c.metric_inverse_horizon hg hz h0]
  fin_cases i <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
    e, Pi.single_apply, Fin.sum_univ_three]

lemma horizon_connection_radial_time_zero {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ}
    {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (j : I) :
    c.Γc g z 1 0 j = 0 := by
  unfold Γc Coordinate.christoffel
  rw [Fin.sum_univ_five]
  simp only [c.horizon_inverse_radial_row hg hz h0, e, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, if_true, if_false, one_mul, zero_mul, add_zero,
    c.horizon_metric_lapse_derivatives hg hz h0,
    c.metric_deriv_symm hg hz 0 j 0, sub_self, mul_zero]

lemma horizon_connection_time_radial_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (j : I) :
    c.Γc g z 0 j 1 = 0 := by
  have hI : ∀ i : I, (c.metric g z)⁻¹ 0 i = (e i) 1 := by
    rw [c.metric_inverse_eq_GNI hg hz]
    intro i
    fin_cases i <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
      e, Pi.single_apply]
  unfold Γc Coordinate.christoffel
  rw [Fin.sum_univ_five]
  simp only [hI, e, Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false,
    one_mul, zero_mul, add_zero, zero_add, c.metric_radial_deriv_zero hg hz j 1,
    c.metric_radial_deriv_zero hg hz 1 j, sub_zero, mul_zero]

lemma horizon_connection_upper_angular {Ω δ : ℝ} {g : MetricField} {Γ : E4 → ℝ}
    {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) (a b : Fin 3) :
    c.Γc g z (angularIndex a) 0 (angularIndex b) = c.opticalMatrix g z a b := by
  have hI0 : (c.metric g z)⁻¹ (angularIndex a) 0 = 0 := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> rfl
  have hI1 : (c.metric g z)⁻¹ (angularIndex a) 1 = 0 := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> simp [TruthMines.Results.FiveDimDegenerateHawkingRigidity.gncBlockInvMat5,
      angularIndex, Fin.sum_univ_three]
  have hIa (d : Fin 3) : (c.metric g z)⁻¹ (angularIndex a) (angularIndex d) =
      (c.angularMetric g z)⁻¹ a d := by
    rw [c.metric_inverse_horizon hg hz h0]
    fin_cases a <;> fin_cases d <;> rfl
  have hz0 (i : Fin 3) : angularIndex i ≠ 1 := by fin_cases i <;> decide
  have hb (d : Fin 3) :
      D (angularIndex b) (fun y => c.metric g y 0 (angularIndex d)) z = 0 ∧
      D (angularIndex d) (fun y => c.metric g y 0 (angularIndex b)) z = 0 :=
    ⟨(c.metric_horizon_time_tangent_deriv_zero hg hz h0 (hz0 b)).2 d,
      (c.metric_horizon_time_tangent_deriv_zero hg hz h0 (hz0 d)).2 b⟩
  unfold Γc Coordinate.christoffel opticalMatrix angularTimeDerivative
  rw [Fin.sum_univ_five, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
    show (4 : I) = angularIndex 2 from rfl]
  simp only [hI0, hI1, zero_mul, zero_add, hIa, (hb 0).1, (hb 0).2, (hb 1).1,
    (hb 1).2, (hb 2).1, (hb 2).2, add_zero, sub_zero, smul_eq_mul]

/-- In the radial derivative of the affine generator connection,
all terms containing a derivative of the inverse multiply zero.
The only remaining contribution is a mixed derivative of the lapse,
which is zero by the zero surface gravity hypothesis on the whole
horizon. -/
lemma horizon_connection_radial_deriv_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 1 (fun y => c.Γc g y 1 0 0) z = 0 := by
  let F := fun i : I => fun y : E =>
    D 0 (fun x => c.metric g x 0 i) y +
      D 0 (fun x => c.metric g x 0 i) y - D i (fun x => c.metric g x 0 0) y
  let M := fun i : I => fun y : E => (c.metric g y)⁻¹ 1 i
  have hF0 (i : I) : F i z = 0 := by
    simp [F, c.horizon_metric_time_derivative hg hz h0, c.horizon_metric_lapse_derivatives hg hz h0]
  have hF (i : I) : ContDiffOn ℝ ∞ (F i) c.spacetimeDomain :=
    ((D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 i) 0).add
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 i) 0)).sub
        (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 0) i)
  have hM (i : I) : ContDiffOn ℝ ∞ (M i) c.spacetimeDomain :=
    Coordinate.smooth_inv (c.metric_smooth hg) (fun _ hx => c.metric_det_ne_zero hg hx) 1 i
  have hD_F (i : I) : DifferentiableAt ℝ (F i) z :=
    ((hF i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hD_M (i : I) : DifferentiableAt ℝ (M i) z :=
    ((hM i).contDiffAt (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hF_0 : D 1 (F 0) z = 0 := by
    have hev : F 0 = fun y => D 0 (fun x => c.metric g x 0 0) y := by
      funext y; simp [F]
    rw [hev, D_commute c.spacetimeDomain_open (c.metric_smooth hg 0 0) hz 1 0]
    exact D_tangent_zero c.spacetimeDomain_open
      (D_smooth c.spacetimeDomain_open (c.metric_smooth hg 0 0) 1)
      (fun _ hy h => c.metric_horizon_radial_lapse_zero hg hy h) hz h0 (by decide)
  have hMrow (i : I) : M i z = e i 0 := c.horizon_inverse_radial_row hg hz h0 i
  have hsum : D 1 (fun y => ∑ i : I, M i y * F i y) z = 0 := by
    change Coordinate.partialAlong e 1 (fun y => ∑ i : I, M i y * F i y) z = 0
    rw [Coordinate.partialAlong_sum e Finset.univ (fun i _ => (hD_M i).mul (hD_F i))]
    simp_rw [Coordinate.partialAlong_mul e (hD_M _) (hD_F _)]
    change (∑ i : I, D 1 (M i) z * F i z + M i z * D 1 (F i) z) = 0
    simp only [hF0, mul_zero, zero_add, hMrow, e, Pi.single_apply]
    rw [Fin.sum_univ_five]
    simp [hF_0]
  have hs : DifferentiableAt ℝ (fun y => ∑ i : I, M i y * F i y) z :=
    DifferentiableAt.sum fun i _ => (hD_M i).mul (hD_F i)
  change D 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = 0
  change Coordinate.partialAlong e 1 (fun y => (1 / 2 : ℝ) * ∑ i : I, M i y * F i y) z = 0
  rw [Coordinate.partialAlong_mul e differentiableAt_const hs, Coordinate.partialAlong_const]
  change 0 * (∑ i : I, M i z * F i z) + (1 / 2 : ℝ) * D 1 (fun y => ∑ i : I, M i y * F i y) z = 0
  rw [hsum, mul_zero, zero_mul, zero_add]

/-- Native coordinate form of the affine vacuum Raychaudhuri identity
on the derived radius-zero horizon. -/
theorem horizon_expansion_derivative {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    D 0 (c.generatorExpansion g) z =
      -Matrix.trace (c.opticalMatrix g z * c.opticalMatrix g z) := by
  have hd0 (i : I) : D i (fun y => c.Γc g y i 0 0) z = 0 := by
    by_cases hi : i = 1
    · subst i
      exact c.horizon_connection_radial_deriv_zero hg hz h0
    · exact D_tangent_zero c.spacetimeDomain_open (c.connection_smooth hg i 0 0)
        (fun _ hy h => c.horizon_connection_generator_zero hg hy h i) hz h0 hi
  have hs0 : (∑ i : I, D i (fun y => c.Γc g y i 0 0) z) = 0 :=
    Finset.sum_eq_zero fun i _ => hd0 i
  have hs (i j a : I) : c.Γc g z a i j = c.Γc g z a j i :=
    Coordinate.christoffel_symm e c.spacetimeDomain_open (c.metric_symmetric hg) hz a i j
  have htraceD : D 0 (c.generatorExpansion g) z = ∑ i : I,
      D 0 (fun y => c.Γc g y i i 0) z :=
    Coordinate.partialAlong_sum e Finset.univ (fun i _ =>
      ((c.connection_smooth hg i i 0).contDiffAt
        (c.spacetimeDomain_open.mem_nhds hz)).differentiableAt (by simp)) 0
  have hL : (∑ i : I, ∑ j : I, c.Γc g z i 0 j * c.Γc g z j i 0) =
      Matrix.trace (c.opticalMatrix g z * c.opticalMatrix g z) := by
    rw [show (∑ i : I, ∑ j : I, c.Γc g z i 0 j * c.Γc g z j i 0) =
        ∑ i : I, ∑ j : I, c.Γc g z i 0 j * c.Γc g z j 0 i from by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hs i 0 j]]
    simp only [Fin.sum_univ_five, c.horizon_connection_generator_zero hg hz h0,
      c.horizon_connection_radial_time_zero hg hz h0, zero_mul, mul_zero, add_zero, zero_add]
    rw [show (2 : I) = angularIndex 0 from rfl, show (3 : I) = angularIndex 1 from rfl,
      show (4 : I) = angularIndex 2 from rfl]
    simp only [c.horizon_connection_upper_angular hg hz h0, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_three]
  have hvac := c.metric_vacuum hg hz 0 0
  change (∑ i : I,
    (D i (fun y => c.Γc g y i 0 0) z - D 0 (fun y => c.Γc g y i i 0) z) +
      ∑ j : I, (c.Γc g z i i j * c.Γc g z j 0 0 -
        c.Γc g z i 0 j * c.Γc g z j i 0)) = 0 at hvac
  simp only [c.horizon_connection_generator_zero hg hz h0, mul_zero, zero_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hs0, hL,
    ← htraceD] at hvac
  linarith

/-- Coordinate derivatives of a smooth periodic field are periodic
under the same actual generator translation. -/
lemma D_periodic_translation {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f c.spacetimeDomain)
    {P : ℝ} (hper : ∀ z ∈ c.spacetimeDomain, f (HorizonShell4.vTranslationFlow P z) = f z)
    {z : E} (hz : z ∈ c.spacetimeDomain) (i : I) :
    D i f (HorizonShell4.vTranslationFlow P z) = D i f z := by
  let T := HorizonShell4.vTranslationFlow P
  have hz' : T z ∈ c.spacetimeDomain := hz
  have hf' := (hf.contDiffAt (c.spacetimeDomain_open.mem_nhds hz')).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ T z := by
    dsimp [T]
    rw [HorizonShell4.vTranslationFlow_eq_add]
    exact ((hasFDerivAt_id z).add_const (P • e 0)).differentiableAt
  have hcomp := fderiv_comp z hf' hT
  have he : f ∘ T =ᶠ[𝓝 z] f := by
    filter_upwards [c.spacetimeDomain_open.mem_nhds hz] with y hy
    exact hper y hy
  have h := hcomp.symm.trans he.fderiv_eq
  rw [show fderiv ℝ T z = ContinuousLinearMap.id ℝ E from
    HorizonShell4.vTranslationFlow_fderiv P z, ContinuousLinearMap.comp_id] at h
  exact DFunLike.congr_fun h (e i)

lemma connection_periodic_translation {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (a i j : I) :
    c.Γc g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) a i j =
      c.Γc g z a i j := by
  have hG := c.spacetimeInverse_periodic hg hΩ hz
  have hD (i j a : I) : D a (fun y => c.metric g y i j)
      (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω) z) =
      D a (fun y => c.metric g y i j) z :=
    c.D_periodic_translation (c.metric_smooth hg i j)
      (fun y hy => congrFun (congrFun (c.spacetimeInverse_periodic hg hΩ hy) i) j) hz a
  unfold Γc Coordinate.christoffel
  simp only [hG, hD]

lemma angularTimeDerivative_hermitian {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) : (c.angularTimeDerivative g z).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, angularTimeDerivative] using
    c.metric_deriv_symm hg hz 0 (angularIndex j) (angularIndex i)

lemma optical_trace_eq (g : MetricField) (z : E) :
    Matrix.trace (c.opticalMatrix g z * c.opticalMatrix g z) =
      (1 / 4 : ℝ) * Matrix.trace
        (((c.angularMetric g z)⁻¹ * c.angularTimeDerivative g z) *
          ((c.angularMetric g z)⁻¹ * c.angularTimeDerivative g z)) := by
  unfold opticalMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul]
  norm_num [smul_eq_mul]

lemma optical_trace_nonneg_and_eq_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) {z : E}
    (hz : z ∈ c.spacetimeDomain) :
    0 ≤ Matrix.trace (c.opticalMatrix g z * c.opticalMatrix g z) ∧
      (Matrix.trace (c.opticalMatrix g z * c.opticalMatrix g z) = 0 ↔
        c.angularTimeDerivative g z = 0) := by
  rw [c.optical_trace_eq]
  obtain ⟨hn, hz'⟩ := mixed_deformation_trace_sq (c.angularMetric_posDef hg hz)
    (c.angularTimeDerivative_hermitian hg hz)
  refine ⟨mul_nonneg (by norm_num) hn, ?_⟩
  exact (mul_eq_zero.trans (or_iff_right (by norm_num))).trans hz'

/-- Actual zeroth-order angular horizon rigidity. No stationarity of
the horizon metric is an additional entry assumption. -/
theorem angularTimeDerivative_horizon_zero {Ω δ : ℝ} {g : MetricField}
    {Γ : E4 → ℝ} {k : E4 → E4}
    (hg : SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ : Ω ≠ 0)
    {z : E} (hz : z ∈ c.spacetimeDomain) (h0 : z 1 = 0) :
    c.angularTimeDerivative g z = 0 := by
  let y := proj4 z
  have hy : y ∈ c.coord.target := hz
  let θ := fun t : ℝ => c.generatorExpansion g (c.generatorLine y t)
  let B := fun t : ℝ => Matrix.trace (c.opticalMatrix g (c.generatorLine y t) *
    c.opticalMatrix g (c.generatorLine y t))
  have hhor (t : ℝ) : c.generatorLine y t 1 = 0 := h0
  have hθ (t : ℝ) : HasDerivAt θ (-B t) t := by
    have h := c.hasDerivAt_generatorLine (c.expansion_smooth hg) hy t
    rw [c.horizon_expansion_derivative hg (c.generatorLine_mem hy t) (hhor t)] at h
    exact h
  have hper : Function.Periodic θ (HorizonShell4.period Ω) := by
    intro t
    change c.generatorExpansion g (HorizonShell4.vTranslationFlow (HorizonShell4.period Ω)
      (c.generatorLine y t)) = c.generatorExpansion g (c.generatorLine y t)
    unfold generatorExpansion
    simp only [c.connection_periodic_translation hg hΩ (c.generatorLine_mem hy t)]
  have hB (t : ℝ) : 0 ≤ B t :=
    (c.optical_trace_nonneg_and_eq_zero hg (c.generatorLine_mem hy t)).1
  have h := periodic_negative_derivative_zero (HorizonShell4.period_pos hΩ) hper hθ hB (z 0)
  have hz' : c.generatorLine y (z 0) = z := embed4_proj4 z
  change Matrix.trace (c.opticalMatrix g (c.generatorLine y (z 0)) *
    c.opticalMatrix g (c.generatorLine y (z 0))) = 0 at h
  rw [hz'] at h
  exact (c.optical_trace_nonneg_and_eq_zero hg hz).2.mp h

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
