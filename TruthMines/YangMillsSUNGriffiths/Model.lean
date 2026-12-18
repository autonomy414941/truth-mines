module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.Unitary

/-!
# `d`-Dimensional `SU(N)` Wilson Lattice Yang–Mills Model, Bi-Invariant Haar Measure, and Loops

Standard homogeneous isotropic `d`-dimensional `SU(N)` Wilson lattice gauge theory on periodic
hypercubic tori `(ℤ / M ℤ)^d` for general rank `N ≥ 2` and spacetime dimension `d`:
- The compact Lie group `SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ` equipped with its unique
  normalized bi-invariant Borel probability Haar measure `sunHaar N` and exact `ℤ_N` center phase
  subgroup `centerPhase N`;
- `d`-dimensional periodic hypercubic lattice sites `Site d M`, directed links `Link d M`, oriented
  elementary plaquettes `Plaquette d M`, gauge configurations `GaugeConfig d N M := Link d M → SUN N`,
  and product Haar probability measure `configHaar d N M`;
- Oriented plaquette holonomy `plaquetteHolonomy`, normalized fundamental real plaquette trace
  `plaquetteRealTrace U p = (1 / N) Re Tr(U_p)`, standard Wilson action
  `wilsonAction β U = β ∑_p (1 - (1 / N) Re Tr(U_p))`, partition function positivity, Gibbs
  expectation `wilsonExpectation`, connected covariance `wilsonCovariance`, and exact
  fluctuation–dissipation `β`-derivative `d/dβ ⟨F⟩_β = ∑_Q Cov_β(F, (1 / N) Re Tr(U_Q))`;
- General oriented lattice paths and simple (vertex-disjoint, link-disjoint, non-self-intersecting)
  closed Wilson loops `IsSimpleClosedLoop`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMillsSUNGriffiths

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Compactness and Bi-Invariant Probability Haar Measure on `SU(N)` -/

/-- The special unitary gauge group `SU(N)` of `N × N` complex unitary matrices of determinant `1`. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

private theorem continuous_matrix_mul_sun (N : ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

private theorem continuous_matrix_conjTranspose_sun (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
  continuous_id.matrix_conjTranspose

private theorem continuous_matrix_det_sun (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.det) :=
  continuous_id.matrix_det

theorem entry_norm_le_one_of_mem_unitaryGroup {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i j : Fin N) :
    ‖U i j‖ ≤ 1 := by
  have hrow := TruthMines.Core.unitary_row_normSq_sum hU i
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

instance instCompactSpaceSUN (N : ℕ) : CompactSpace (SUN N) := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin N) ℂ :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        ((fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ * A) ⁻¹' {1}) ∩
        ((fun A : Matrix (Fin N) (Fin N) ℂ => A.det) ⁻¹' {1}) := by
      ext A
      simp [SetLike.mem_coe, Matrix.mem_specialUnitaryGroup_iff,
        Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    rw [heq]
    have hc1 : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ * A) :=
      (continuous_matrix_mul_sun N).comp
        ((continuous_matrix_conjTranspose_sun N).prodMk continuous_id)
    exact (isClosed_singleton.preimage hc1).inter
      (isClosed_singleton.preimage (continuous_matrix_det_sun N))
  let box : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_le_one_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp hA).1) i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupSUN (N : ℕ) : IsTopologicalGroup (SUN N) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_mul_sun N).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun g : SUN N => star (g.1 : Matrix (Fin N) (Fin N) ℂ))
    have hinv : (fun g : SUN N => star (g.1 : Matrix (Fin N) (Fin N) ℂ)) =
        fun g : SUN N => g.1ᴴ := by
      funext g
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    exact (continuous_matrix_conjTranspose_sun N).comp continuous_subtype_val

noncomputable instance instMeasurableSpaceSUN (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)

instance instBorelSpaceSUN (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

instance instSecondCountableMatrixComplex (N : ℕ) :
    SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
  change SecondCountableTopology (Fin N → Fin N → ℂ)
  infer_instance

instance instSecondCountableSUN (N : ℕ) : SecondCountableTopology (SUN N) :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instMeasurableInvSUN (N : ℕ) : MeasurableInv (SUN N) :=
  ⟨continuous_inv.measurable⟩

/-- Full compact group `SU(N)` as a `PositiveCompacts` normalization carrier. -/
noncomputable def sunUniv (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Unique normalized bi-invariant Borel probability Haar measure on `SU(N)`. -/
noncomputable def sunHaar (N : ℕ) : Measure (SUN N) :=
  Measure.haarMeasure (sunUniv N)

theorem sunHaar_univ (N : ℕ) : sunHaar N Set.univ = 1 :=
  Measure.haarMeasure_self

instance instIsProbabilityMeasureSUNHaar (N : ℕ) : IsProbabilityMeasure (sunHaar N) :=
  ⟨sunHaar_univ N⟩

instance instIsHaarMeasureSUNHaar (N : ℕ) : Measure.IsHaarMeasure (sunHaar N) :=
  Measure.isHaarMeasure_haarMeasure (sunUniv N)

instance instIsMulLeftInvariantSUNHaar (N : ℕ) : Measure.IsMulLeftInvariant (sunHaar N) :=
  Measure.isMulLeftInvariant_haarMeasure (sunUniv N)

/-- Conjugation `x ↦ g⁻¹ * x * g` as a continuous group automorphism of `SU(N)`. -/
noncomputable def sunConjEquiv {N : ℕ} (g : SUN N) : SUN N ≃ₜ* SUN N where
  toFun x := g⁻¹ * x * g
  invFun x := g * x * g⁻¹
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

instance instIsMulRightInvariantSUNHaar (N : ℕ) : Measure.IsMulRightInvariant (sunHaar N) where
  map_mul_right_eq_self g := by
    let φ := sunConjEquiv (N := N) g
    have hconj : (sunHaar N).map φ = sunHaar N := by
      have h1 := MeasureTheory.mulEquivHaarChar_smul_map (sunHaar N) φ
      rw [MeasureTheory.mulEquivHaarChar_eq_one_of_compactSpace φ, one_smul] at h1
      exact h1
    have hcomp : (fun x : SUN N => x * g) = (fun y : SUN N => g * y) ∘ ⇑φ := by
      funext x
      change x * g = g * (g⁻¹ * x * g)
      group
    have hφ_meas : Measurable (⇑φ) := (map_continuous φ).measurable
    rw [hcomp, ← Measure.map_map (measurable_const_mul g) hφ_meas,
      hconj, (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self g]

instance instIsInvInvariantSUNHaar (N : ℕ) : Measure.IsInvInvariant (sunHaar N) where
  inv_eq_self := by
    let ν : Measure (SUN N) := Measure.map Inv.inv (sunHaar N)
    have hν_left : Measure.IsMulLeftInvariant ν := ⟨by
      intro g
      have hcomp : (fun y : SUN N => g * y) ∘ (Inv.inv : SUN N → SUN N) =
          (Inv.inv : SUN N → SUN N) ∘ (fun x : SUN N => x * g⁻¹) := by
        funext x
        change g * x⁻¹ = (x * g⁻¹)⁻¹
        group
      dsimp only [ν]
      rw [Measure.map_map (measurable_const_mul g) measurable_inv, hcomp,
        ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
        (instIsMulRightInvariantSUNHaar N).map_mul_right_eq_self g⁻¹]⟩
    have hν_reg : Measure.Regular ν :=
      Measure.Regular.map (Homeomorph.inv (SUN N))
    have hν_smul : ν = Measure.haarScalarFactor ν (sunHaar N) • sunHaar N :=
      Measure.isMulLeftInvariant_eq_smul_of_regular ν (sunHaar N)
    have hν_univ : ν Set.univ = 1 := by
      dsimp only [ν]
      rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, sunHaar_univ]
    have hfactor : (Measure.haarScalarFactor ν (sunHaar N) : ENNReal) = 1 := by
      have hu := congrArg (fun m : Measure (SUN N) => m Set.univ) hν_smul
      rw [hν_univ, Measure.smul_apply, sunHaar_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
      exact hu.symm
    change ν = sunHaar N
    rw [hν_smul]
    have hnn : Measure.haarScalarFactor ν (sunHaar N) = 1 := by exact_mod_cast hfactor
    rw [hnn, one_smul]

/-! ## Section 2: `ℤ_N` Center Subgroup `Z(SU(N))` and Character Orthogonality -/

/-- The scalar `N`-th root of unity `ω_N^k = exp(2πi k / N)` for `k : ZMod N`. -/
noncomputable def centerScalar (N : ℕ) (k : ZMod N) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ))

theorem norm_centerScalar (N : ℕ) (k : ZMod N) : ‖centerScalar N k‖ = 1 := by
  unfold centerScalar
  have hre : (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hre, Complex.norm_exp_ofReal_mul_I]

theorem centerScalar_conj_mul (N : ℕ) (k : ZMod N) :
    star (centerScalar N k) * centerScalar N k = 1 := by
  rw [TruthMines.Core.complex_star_mul_eq_norm_sq, norm_centerScalar]
  norm_num

theorem centerScalar_pow_eq_one (N : ℕ) [NeZero N] (k : ZMod N) :
    centerScalar N k ^ N = 1 := by
  unfold centerScalar
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) =
      (k.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    field_simp [hN]
  rw [harg, Complex.exp_nat_mul_two_pi_mul_I]

theorem centerScalar_zero (N : ℕ) [NeZero N] : centerScalar N 0 = 1 := by
  unfold centerScalar
  simp

theorem centerScalar_add (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerScalar N (j + k) = centerScalar N j * centerScalar N k := by
  unfold centerScalar
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : ((j + k).val : ℕ) + N * ((j.val + k.val) / N) = j.val + k.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (j.val + k.val) N
  set q : ℕ := (j.val + k.val) / N
  have hcast : (((j + k).val : ℂ) + (N : ℂ) * (q : ℂ)) = (j.val : ℂ) + (k.val : ℂ) := by
    exact_mod_cast hmod
  have hdiff : 2 * ↑Real.pi * Complex.I * ((j.val : ℂ) + (k.val : ℂ)) / (N : ℂ) =
      2 * ↑Real.pi * Complex.I * ((j + k).val : ℂ) / (N : ℂ) +
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [← hcast]
    field_simp [hN]
  have hsum : 2 * ↑Real.pi * Complex.I * (j.val : ℂ) / (N : ℂ) +
      2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ) =
      2 * ↑Real.pi * Complex.I * ((j.val : ℂ) + (k.val : ℂ)) / (N : ℂ) := by
    ring
  rw [hsum, hdiff, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
    mul_one]

/-- Embedding of the cyclic center `ℤ_N` into `SU(N)` via `k ↦ ω_N^k I_N`. -/
noncomputable def centerPhase (N : ℕ) [NeZero N] (k : ZMod N) : SUN N :=
  ⟨centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        centerScalar_conj_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, centerScalar_pow_eq_one]⟩

theorem centerPhase_inv (N : ℕ) [NeZero N] (k : ZMod N) :
    (centerPhase N k)⁻¹ = centerPhase N (-k) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (centerScalar N (-k) • (1 : Matrix (Fin N) (Fin N) ℂ)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    ← centerScalar_add, add_neg_cancel, centerScalar_zero, one_smul]

theorem centerScalar_zmod_pow_ne_one {N : ℕ} [NeZero N] {k : ZMod N} (hk : k ≠ 0) :
    centerScalar N k ≠ 1 := by
  unfold centerScalar
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : (k.val : ℂ) = (m : ℂ) * (N : ℂ) := by
    apply mul_left_cancel₀ hpi_ne
    calc
      (2 * ↑Real.pi * Complex.I : ℂ) * (k.val : ℂ) =
          (2 * ↑Real.pi * Complex.I * (k.val : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN_ne]
      _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
      _ = (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
  have hmz : (k.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hm'
  have hlt : k.val < N := ZMod.val_lt k
  have hm_nn : 0 ≤ m := by
    by_contra hneg
    have hneg' : m < 0 := lt_of_not_ge hneg
    have hN_pos : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    have : m * (N : ℤ) < 0 := mul_neg_of_neg_of_pos hneg' hN_pos
    linarith [Int.natCast_nonneg k.val]
  rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
  · have hkv : k.val = 0 := by omega
    exact hk ((ZMod.val_eq_zero k).mp hkv)
  · have hge : (N : ℤ) ≤ m * (N : ℤ) := by
      have : (1 : ℤ) ≤ m := hm_pos
      nlinarith
    omega

/-! ## Section 3: `d`-Dimensional Periodic Hypercubic `SU(N)` Wilson Lattice Gauge Theory -/

/-- Sites of the `d`-dimensional periodic hypercubic torus `(ℤ / M ℤ)^d`. -/
abbrev Site (d M : ℕ) := Fin d → ZMod M

/-- Unit forward shift `x + e_μ` along spacetime axis `μ ∈ Fin d`. -/
def shiftSite {d M : ℕ} (x : Site d M) (μ : Fin d) : Site d M :=
  Function.update x μ (x μ + 1)

/-- Directed lattice links `(x, μ)` of the `d`-dimensional periodic torus. -/
abbrev Link (d M : ℕ) := Site d M × Fin d

/-- Positively oriented elementary plaquettes `(x, μ, ν)` with `0 ≤ μ < ν < d`. -/
abbrev Plaquette (d M : ℕ) :=
  { p : Site d M × Fin d × Fin d // p.2.1 < p.2.2 }

/-- `d`-dimensional `SU(N)` lattice gauge field configurations. -/
abbrev GaugeConfig (d N M : ℕ) := Link d M → SUN N

/-- Product Haar probability measure on `d`-dimensional `SU(N)` gauge field configurations. -/
noncomputable def configHaar (d N M : ℕ) [NeZero M] : Measure (GaugeConfig d N M) :=
  Measure.pi (fun _ : Link d M => sunHaar N)

instance instIsProbabilityMeasureConfigHaar (d N M : ℕ) [NeZero M] :
    IsProbabilityMeasure (configHaar d N M) := by
  unfold configHaar; infer_instance

instance instIsMulLeftInvariantConfigHaar (d N M : ℕ) [NeZero M] :
    Measure.IsMulLeftInvariant (configHaar d N M) := by
  unfold configHaar; infer_instance

/-- Oriented elementary plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹ ∈ SU(N)`. -/
def plaquetteHolonomy {d N M : ℕ} (U : GaugeConfig d N M) (p : Plaquette d M) : SUN N :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

theorem continuous_plaquetteHolonomy {d N M : ℕ} (p : Plaquette d M) :
    Continuous (fun U : GaugeConfig d N M => plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy
  exact (((continuous_apply (p.1.1, p.1.2.1)).mul
    (continuous_apply (shiftSite p.1.1 p.1.2.1, p.1.2.2))).mul
    (continuous_apply (shiftSite p.1.1 p.1.2.2, p.1.2.1)).inv).mul
    (continuous_apply (p.1.1, p.1.2.2)).inv

theorem abs_re_trace_le_dim_of_sun {N : ℕ} (g : SUN N) : |g.1.trace.re| ≤ (N : ℝ) := by
  have hU : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hnorm : ‖g.1.trace‖ ≤ (N : ℝ) := by
    unfold Matrix.trace Matrix.diag
    calc
      ‖∑ i : Fin N, g.1 i i‖ ≤ ∑ i : Fin N, ‖g.1 i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup hU i i
      _ = (N : ℝ) := by simp
  exact (Complex.abs_re_le_norm g.1.trace).trans hnorm

/-- Normalized fundamental real plaquette trace `u(U_p) = (1 / N) Re Tr(U_p) ∈ [-1, 1]`. -/
noncomputable def plaquetteRealTrace {d N M : ℕ} (U : GaugeConfig d N M)
    (p : Plaquette d M) : ℝ :=
  (plaquetteHolonomy U p).1.trace.re / (N : ℝ)

theorem continuous_plaquetteRealTrace {d N M : ℕ} (p : Plaquette d M) :
    Continuous (fun U : GaugeConfig d N M => plaquetteRealTrace U p) := by
  unfold plaquetteRealTrace
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const (N : ℝ)

theorem abs_plaquetteRealTrace_le_one {d N M : ℕ} [NeZero N] (U : GaugeConfig d N M)
    (p : Plaquette d M) :
    |plaquetteRealTrace U p| ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold plaquetteRealTrace
  rw [abs_div, abs_of_pos hN, div_le_one hN]
  exact abs_re_trace_le_dim_of_sun (plaquetteHolonomy U p)

/-- Unit-coupling `d`-dimensional `SU(N)` Wilson action `S₁(U) = ∑_p (1 - (1 / N) Re Tr(U_p))`. -/
noncomputable def unitWilsonAction {d N M : ℕ} [NeZero M] (U : GaugeConfig d N M) : ℝ :=
  ∑ p : Plaquette d M, (1 - plaquetteRealTrace U p)

/-- Standard `d`-dimensional `SU(N)` Wilson lattice action `S_W(β, U) = β ∑_p (1 - (1 / N) Re Tr(U_p))`. -/
noncomputable def wilsonAction {d N M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig d N M) : ℝ :=
  β * unitWilsonAction U

/-- Sum of all normalized real plaquette traces `H(U) = ∑_p (1 / N) Re Tr(U_p)`. -/
noncomputable def totalPlaquetteRealTrace {d N M : ℕ} [NeZero M] (U : GaugeConfig d N M) : ℝ :=
  ∑ p : Plaquette d M, plaquetteRealTrace U p

theorem unitWilsonAction_eq_card_sub {d N M : ℕ} [NeZero M] (U : GaugeConfig d N M) :
    unitWilsonAction U = (Fintype.card (Plaquette d M) : ℝ) - totalPlaquetteRealTrace U := by
  unfold unitWilsonAction totalPlaquetteRealTrace
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_unitWilsonAction {d N M : ℕ} [NeZero M] :
    Continuous (unitWilsonAction (d := d) (N := N) (M := M)) := by
  unfold unitWilsonAction
  exact continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_plaquetteRealTrace p)

theorem continuous_totalPlaquetteRealTrace {d N M : ℕ} [NeZero M] :
    Continuous (totalPlaquetteRealTrace (d := d) (N := N) (M := M)) := by
  unfold totalPlaquetteRealTrace
  exact continuous_finsetSum _ fun p _ => continuous_plaquetteRealTrace p

theorem abs_totalPlaquetteRealTrace_le_card {d N M : ℕ} [NeZero N] [NeZero M]
    (U : GaugeConfig d N M) :
    |totalPlaquetteRealTrace U| ≤ (Fintype.card (Plaquette d M) : ℝ) := by
  unfold totalPlaquetteRealTrace
  calc
    |∑ p : Plaquette d M, plaquetteRealTrace U p|
        ≤ ∑ p : Plaquette d M, |plaquetteRealTrace U p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette d M, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => abs_plaquetteRealTrace_le_one U p
    _ = (Fintype.card (Plaquette d M) : ℝ) := by simp

theorem abs_unitWilsonAction_le_two_card {d N M : ℕ} [NeZero N] [NeZero M]
    (U : GaugeConfig d N M) :
    |unitWilsonAction U| ≤ 2 * (Fintype.card (Plaquette d M) : ℝ) := by
  rw [unitWilsonAction_eq_card_sub]
  have h1 := abs_sub ((Fintype.card (Plaquette d M) : ℝ)) (totalPlaquetteRealTrace U)
  have h2 := abs_totalPlaquetteRealTrace_le_card U
  have h3 : |(Fintype.card (Plaquette d M) : ℝ)| = (Fintype.card (Plaquette d M) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  linarith

/-- Unnormalized Wilson Boltzmann factor `exp(-S_W(β, U))`. -/
noncomputable def boltzmannWeight {d N M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig d N M) : ℝ :=
  Real.exp (-wilsonAction β U)

theorem continuous_boltzmannWeight {d N M : ℕ} [NeZero M] (β : ℝ) :
    Continuous (fun U : GaugeConfig d N M => boltzmannWeight β U) := by
  unfold boltzmannWeight wilsonAction
  exact Real.continuous_exp.comp (continuous_const.mul continuous_unitWilsonAction).neg

/-- Partition function `Z_{d, N, M}(β) = ∫ exp(-S_W(β, U)) dμ(U)`. -/
noncomputable def partitionFunction (d N M : ℕ) [NeZero M] (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig d N M, boltzmannWeight β U ∂(configHaar d N M)

theorem partitionFunction_pos (d N M : ℕ) [NeZero N] [NeZero M] (β : ℝ) :
    0 < partitionFunction d N M β := by
  have : CompactSpace (GaugeConfig d N M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(|β| * (2 * (Fintype.card (Plaquette d M) : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable (fun U : GaugeConfig d N M => boltzmannWeight β U) (configHaar d N M) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ partitionFunction d N M β := by
    have hc_int : ∫ _U : GaugeConfig d N M, c ∂(configHaar d N M) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    unfold boltzmannWeight wilsonAction
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    calc
      β * unitWilsonAction U ≤ |β * unitWilsonAction U| := le_abs_self _
      _ = |β| * |unitWilsonAction U| := abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette d M) : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_unitWilsonAction_le_two_card U) (abs_nonneg β)
  exact lt_of_lt_of_le hc_pos hle

/-- Normalized `d`-dimensional `SU(N)` Wilson Gibbs expectation `⟨F⟩_{d, N, M, β}`. -/
noncomputable def wilsonExpectation (d N M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig d N M → ℝ) : ℝ :=
  (∫ U : GaugeConfig d N M, F U * boltzmannWeight β U ∂(configHaar d N M)) /
    partitionFunction d N M β

/-- Connected `d`-dimensional `SU(N)` Wilson covariance `Cov(F, G) = ⟨(F - ⟨F⟩)(G - ⟨G⟩)⟩`. -/
noncomputable def wilsonCovariance (d N M : ℕ) [NeZero M] (β : ℝ)
    (F G : GaugeConfig d N M → ℝ) : ℝ :=
  wilsonExpectation d N M β
    (fun U => (F U - wilsonExpectation d N M β F) * (G U - wilsonExpectation d N M β G))

theorem wilsonExpectation_const (d N M : ℕ) [NeZero N] [NeZero M] (β c : ℝ) :
    wilsonExpectation d N M β (fun _ => c) = c := by
  unfold wilsonExpectation
  have hZ : (∫ U : GaugeConfig d N M, boltzmannWeight β U ∂(configHaar d N M)) =
      partitionFunction d N M β := rfl
  rw [integral_const_mul, hZ, mul_div_assoc,
    div_self (ne_of_gt (partitionFunction_pos d N M β)), mul_one]

theorem wilsonExpectation_const_mul (d N M : ℕ) [NeZero M] (β c : ℝ)
    (F : GaugeConfig d N M → ℝ) :
    wilsonExpectation d N M β (fun U => c * F U) = c * wilsonExpectation d N M β F := by
  unfold wilsonExpectation
  have hpt : (fun U : GaugeConfig d N M => (c * F U) * boltzmannWeight β U) =
      fun U => c * (F U * boltzmannWeight β U) := by funext U; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

theorem wilsonExpectation_add (d N M : ℕ) [NeZero M] (β : ℝ)
    {F G : GaugeConfig d N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonExpectation d N M β (fun U => F U + G U) =
      wilsonExpectation d N M β F + wilsonExpectation d N M β G := by
  have : CompactSpace (GaugeConfig d N M) := Pi.compactSpace
  unfold wilsonExpectation
  have hpt : (fun U : GaugeConfig d N M => (F U + G U) * boltzmannWeight β U) =
      fun U => F U * boltzmannWeight β U + G U * boltzmannWeight β U := by
    funext U; ring
  have hiF : Integrable (fun U => F U * boltzmannWeight β U) (configHaar d N M) :=
    (hF.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun U => G U * boltzmannWeight β U) (configHaar d N M) :=
    (hG.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_add hiF hiG, add_div]

theorem wilsonExpectation_finset_sum (d N M : ℕ) [NeZero N] [NeZero M] {ι : Type*} [DecidableEq ι]
    (β : ℝ) (s : Finset ι) (F : ι → GaugeConfig d N M → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation d N M β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation d N M β (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using wilsonExpectation_const d N M β 0
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Continuous (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hpt : (fun U : GaugeConfig d N M => ∑ i ∈ insert a s, F i U) =
        fun U => F a U + ∑ i ∈ s, F i U := by
      funext U; exact Finset.sum_insert ha
    rw [hpt, wilsonExpectation_add d N M β hFa (continuous_finsetSum s hFs),
      Finset.sum_insert ha, ih hFs]

theorem wilsonCovariance_eq_expectation_mul_sub (d N M : ℕ) [NeZero N] [NeZero M] (β : ℝ)
    {F G : GaugeConfig d N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovariance d N M β F G =
      wilsonExpectation d N M β (fun U => F U * G U) -
        wilsonExpectation d N M β F * wilsonExpectation d N M β G := by
  unfold wilsonCovariance
  set cF : ℝ := wilsonExpectation d N M β F
  set cG : ℝ := wilsonExpectation d N M β G
  have hpt : (fun U : GaugeConfig d N M => (F U - cF) * (G U - cG)) =
      fun U => (F U * G U + (-cG) * F U) + ((-cF) * G U + cF * cG) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig d N M => F U * G U) := hF.mul hG
  have hc2 : Continuous (fun U : GaugeConfig d N M => (-cG) * F U) := continuous_const.mul hF
  have hc3 : Continuous (fun U : GaugeConfig d N M => (-cF) * G U) := continuous_const.mul hG
  have hc12 : Continuous (fun U : GaugeConfig d N M => F U * G U + (-cG) * F U) := hc1.add hc2
  have hc34 : Continuous (fun U : GaugeConfig d N M => (-cF) * G U + cF * cG) :=
    hc3.add continuous_const
  rw [hpt,
    wilsonExpectation_add d N M β (F := fun U => F U * G U + (-cG) * F U)
      (G := fun U => (-cF) * G U + cF * cG) hc12 hc34,
    wilsonExpectation_add d N M β (F := fun U => F U * G U) (G := fun U => (-cG) * F U) hc1 hc2,
    wilsonExpectation_add d N M β (F := fun U => (-cF) * G U) (G := fun _ => cF * cG)
      hc3 continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const]
  ring

theorem wilsonCovariance_finset_sum_right (d N M : ℕ) [NeZero N] [NeZero M]
    {ι : Type*} [DecidableEq ι] (β : ℝ) {F : GaugeConfig d N M → ℝ} (hF : Continuous F)
    (s : Finset ι) (G : ι → GaugeConfig d N M → ℝ) (hG : ∀ i ∈ s, Continuous (G i)) :
    wilsonCovariance d N M β F (fun U => ∑ i ∈ s, G i U) =
      ∑ i ∈ s, wilsonCovariance d N M β F (G i) := by
  rw [wilsonCovariance_eq_expectation_mul_sub d N M β hF (continuous_finsetSum s hG)]
  have hmul : (fun U : GaugeConfig d N M => F U * ∑ i ∈ s, G i U) =
      fun U => ∑ i ∈ s, F U * G i U := by
    funext U; exact Finset.mul_sum s (fun i => G i U) (F U)
  rw [hmul, wilsonExpectation_finset_sum d N M β s (fun i U => F U * G i U)
    (fun i hi => hF.mul (hG i hi)),
    wilsonExpectation_finset_sum d N M β s G hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (wilsonCovariance_eq_expectation_mul_sub d N M β hF (hG i hi)).symm

/-- Shifted-exponent representation canceling the constant `exp(-β |Plaq(d, M)|)` factor. -/
theorem wilsonExpectation_eq_shifted (d N M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig d N M → ℝ) :
    wilsonExpectation d N M β F =
      (∫ U : GaugeConfig d N M,
          F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)) /
        (∫ U : GaugeConfig d N M,
          Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)) := by
  unfold wilsonExpectation partitionFunction
  set C : ℝ := Real.exp (-(β * (Fintype.card (Plaquette d M) : ℝ)))
  have hC : C ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hbw : ∀ U : GaugeConfig d N M,
      boltzmannWeight β U = C * Real.exp (β * totalPlaquetteRealTrace U) := by
    intro U
    unfold boltzmannWeight wilsonAction
    rw [unitWilsonAction_eq_card_sub]
    dsimp only [C]
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : (fun U : GaugeConfig d N M => F U * boltzmannWeight β U) =
      fun U => C * (F U * Real.exp (β * totalPlaquetteRealTrace U)) := by
    funext U; rw [hbw U]; ring
  have hden : (fun U : GaugeConfig d N M => boltzmannWeight β U) =
      fun U => C * Real.exp (β * totalPlaquetteRealTrace U) := by
    funext U; exact hbw U
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hC]

theorem hasDerivAt_integral_mul_exp_shifted (d N M : ℕ) [NeZero N] [NeZero M]
    {F : GaugeConfig d N M → ℝ} (hF : Continuous F) (β₀ : ℝ) :
    HasDerivAt
      (fun β : ℝ => ∫ U : GaugeConfig d N M,
        F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M))
      (∫ U : GaugeConfig d N M,
        F U * totalPlaquetteRealTrace U *
          Real.exp (β₀ * totalPlaquetteRealTrace U) ∂(configHaar d N M))
      β₀ := by
  have : CompactSpace (GaugeConfig d N M) := Pi.compactSpace
  obtain ⟨CF, hCF⟩ : ∃ C : ℝ, ∀ U : GaugeConfig d N M, |F U| ≤ C := by
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.abs.continuousOn
    exact ⟨|F U₀|, fun U => hmax (Set.mem_univ U)⟩
  let A : ℝ := (Fintype.card (Plaquette d M) : ℝ)
  have hA_nn : 0 ≤ A := Nat.cast_nonneg _
  let bound : GaugeConfig d N M → ℝ :=
    fun _ => (max CF 0) * A * Real.exp ((|β₀| + 1) * A)
  have hcont_exp : ∀ β : ℝ, Continuous (fun U : GaugeConfig d N M =>
      Real.exp (β * totalPlaquetteRealTrace U)) :=
    fun β => Real.continuous_exp.comp (continuous_const.mul continuous_totalPlaquetteRealTrace)
  have hF_meas : ∀ᶠ β in 𝓝 β₀,
      AEStronglyMeasurable
        (fun U : GaugeConfig d N M => F U * Real.exp (β * totalPlaquetteRealTrace U))
        (configHaar d N M) :=
    Filter.Eventually.of_forall fun β => (hF.mul (hcont_exp β)).aestronglyMeasurable
  have hF_int : Integrable
      (fun U : GaugeConfig d N M => F U * Real.exp (β₀ * totalPlaquetteRealTrace U))
      (configHaar d N M) :=
    (hF.mul (hcont_exp β₀)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun U : GaugeConfig d N M =>
        F U * totalPlaquetteRealTrace U * Real.exp (β₀ * totalPlaquetteRealTrace U))
      (configHaar d N M) :=
    ((hF.mul continuous_totalPlaquetteRealTrace).mul (hcont_exp β₀)).aestronglyMeasurable
  have hbound_int : Integrable bound (configHaar d N M) := integrable_const _
  have hderiv : ∀ U : GaugeConfig d N M, ∀ β ∈ Metric.ball β₀ 1,
      HasDerivAt (fun b : ℝ => F U * Real.exp (b * totalPlaquetteRealTrace U))
        (F U * totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U)) β := by
    intro U β _
    have h1 : HasDerivAt (fun b : ℝ => b * totalPlaquetteRealTrace U)
        (totalPlaquetteRealTrace U) β := by
      simpa [one_mul] using (hasDerivAt_id β).mul_const (totalPlaquetteRealTrace U)
    have h2 := (h1.exp).const_mul (F U)
    convert h2 using 1
    ring
  have hle : ∀ᵐ U ∂(configHaar d N M), ∀ β ∈ Metric.ball β₀ 1,
      ‖F U * totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U)‖ ≤ bound U := by
    refine Filter.Eventually.of_forall fun U β hβ => ?_
    rw [Metric.mem_ball, Real.dist_eq] at hβ
    have hβ_abs : |β| ≤ |β₀| + 1 := by
      have h1 : |β| - |β₀| ≤ |β - β₀| := abs_sub_abs_le_abs_sub β β₀
      linarith
    have hH_abs : |totalPlaquetteRealTrace U| ≤ A := abs_totalPlaquetteRealTrace_le_card U
    have hexp_le : Real.exp (β * totalPlaquetteRealTrace U) ≤ Real.exp ((|β₀| + 1) * A) := by
      apply Real.exp_le_exp.mpr
      have hprod : |β * totalPlaquetteRealTrace U| ≤ (|β₀| + 1) * A := by
        rw [abs_mul]
        exact mul_le_mul hβ_abs hH_abs (abs_nonneg _) (by positivity)
      linarith [le_abs_self (β * totalPlaquetteRealTrace U)]
    have hCF_le : |F U| ≤ max CF 0 := le_trans (hCF U) (le_max_left _ _)
    have hCF_nn : 0 ≤ max CF 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [bound]
    exact mul_le_mul (mul_le_mul hCF_le hH_abs (abs_nonneg _) hCF_nn) hexp_le
      (le_of_lt (Real.exp_pos _)) (mul_nonneg hCF_nn hA_nn)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds β₀ zero_lt_one) hF_meas hF_int hF'_meas hle hbound_int
    (Filter.Eventually.of_forall hderiv)).2

theorem shiftedPartition_pos (d N M : ℕ) [NeZero N] [NeZero M] (β : ℝ) :
    0 < ∫ U : GaugeConfig d N M, Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M) := by
  have : CompactSpace (GaugeConfig d N M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(|β| * (Fintype.card (Plaquette d M) : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable
      (fun U : GaugeConfig d N M => Real.exp (β * totalPlaquetteRealTrace U)) (configHaar d N M) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_totalPlaquetteRealTrace)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ ∫ U : GaugeConfig d N M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M) := by
    have hc_int : ∫ _U : GaugeConfig d N M, c ∂(configHaar d N M) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    apply Real.exp_le_exp.mpr
    have hprod : |β * totalPlaquetteRealTrace U| ≤
        |β| * (Fintype.card (Plaquette d M) : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_totalPlaquetteRealTrace_le_card U) (abs_nonneg β)
    linarith [neg_abs_le (β * totalPlaquetteRealTrace U)]
  exact lt_of_lt_of_le hc_pos hle

/-- Exact `d`-dimensional `SU(N)` fluctuation–dissipation theorem:
`d/dβ ⟨F⟩_{d, N, M, β} = ∑_Q Cov_{d, N, M, β}(F, (1 / N) Re Tr(U_Q))`. -/
theorem hasDerivAt_wilsonExpectation (d N M : ℕ) [NeZero N] [NeZero M]
    {F : GaugeConfig d N M → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b : ℝ => wilsonExpectation d N M b F)
      (∑ Q : Plaquette d M,
        wilsonCovariance d N M β F (fun U => plaquetteRealTrace U Q))
      β := by
  have hnum := hasDerivAt_integral_mul_exp_shifted d N M hF β
  have hden0 := hasDerivAt_integral_mul_exp_shifted d N M
    (F := fun _ => (1 : ℝ)) continuous_const β
  have hden : HasDerivAt
      (fun b : ℝ => ∫ U : GaugeConfig d N M,
        Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar d N M))
      (∫ U : GaugeConfig d N M,
        totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M))
      β := by
    simpa [one_mul] using hden0
  have hZne : (∫ U : GaugeConfig d N M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)) ≠ 0 :=
    ne_of_gt (shiftedPartition_pos d N M β)
  have hquot := HasDerivAt.div hnum hden hZne
  have hfun : (fun b : ℝ => wilsonExpectation d N M b F) =
      fun b : ℝ =>
        (∫ U : GaugeConfig d N M, F U * Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar d N M)) /
        (∫ U : GaugeConfig d N M, Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar d N M)) := by
    funext b; exact wilsonExpectation_eq_shifted d N M b F
  rw [hfun]
  convert hquot using 1
  rw [← wilsonCovariance_finset_sum_right d N M β hF Finset.univ
    (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)]
  have hH : (fun U : GaugeConfig d N M => ∑ Q : Plaquette d M, plaquetteRealTrace U Q) =
      totalPlaquetteRealTrace := rfl
  rw [hH, wilsonCovariance_eq_expectation_mul_sub d N M β hF continuous_totalPlaquetteRealTrace,
    wilsonExpectation_eq_shifted d N M β (fun U => F U * totalPlaquetteRealTrace U),
    wilsonExpectation_eq_shifted d N M β F,
    wilsonExpectation_eq_shifted d N M β totalPlaquetteRealTrace]
  set Zs : ℝ := ∫ U : GaugeConfig d N M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)
  set IF : ℝ := ∫ U : GaugeConfig d N M,
      F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)
  set IH : ℝ := ∫ U : GaugeConfig d N M,
      totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)
  set IFH : ℝ := ∫ U : GaugeConfig d N M,
      F U * totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar d N M)
  change IFH / Zs - (IF / Zs) * (IH / Zs) = (IFH * Zs - IF * IH) / Zs ^ 2
  have hZs : Zs ≠ 0 := hZne
  field_simp [hZs]

/-! ## Section 4: Oriented Lattice Paths and Simple Closed Wilson Loops -/

/-- Oriented link step `(e, dirFlag)`: `(e, true)` traverses `e = (x, μ)` forward from `x` to
`x + e_μ`; `(e, false)` traverses `e` backward from `x + e_μ` to `x`. -/
abbrev OrientedLink (d M : ℕ) := Link d M × Bool

/-- Initial site of an oriented link step. -/
def startSite {d M : ℕ} (oe : OrientedLink d M) : Site d M :=
  if oe.2 then oe.1.1 else shiftSite oe.1.1 oe.1.2

/-- Terminal site of an oriented link step. -/
def endSite {d M : ℕ} (oe : OrientedLink d M) : Site d M :=
  if oe.2 then shiftSite oe.1.1 oe.1.2 else oe.1.1

/-- Single-step `SU(N)` holonomy `U(e)` (forward) or `U(e)⁻¹` (backward). -/
def stepHolonomy {d N M : ℕ} (U : GaugeConfig d N M) (oe : OrientedLink d M) : SUN N :=
  if oe.2 then U oe.1 else (U oe.1)⁻¹

/-- Ordered path/loop holonomy `∏_{oe ∈ γ} U(oe) ∈ SU(N)`. -/
def loopHolonomy {d N M : ℕ} (U : GaugeConfig d N M) (γ : List (OrientedLink d M)) : SUN N :=
  (γ.map (stepHolonomy U)).prod

/-- Normalized fundamental real Wilson loop observable `u(U_γ) = (1 / N) Re Tr(U_γ) ∈ [-1, 1]`. -/
noncomputable def wilsonLoopReal {d N M : ℕ} (γ : List (OrientedLink d M))
    (U : GaugeConfig d N M) : ℝ :=
  (loopHolonomy U γ).1.trace.re / (N : ℝ)

theorem continuous_stepHolonomy {d N M : ℕ} (oe : OrientedLink d M) :
    Continuous (fun U : GaugeConfig d N M => stepHolonomy U oe) := by
  unfold stepHolonomy
  split_ifs
  · exact continuous_apply oe.1
  · exact (continuous_apply oe.1).inv

theorem continuous_loopHolonomy {d N M : ℕ} (γ : List (OrientedLink d M)) :
    Continuous (fun U : GaugeConfig d N M => loopHolonomy U γ) := by
  induction γ with
  | nil =>
    simpa [loopHolonomy] using
      (continuous_const : Continuous (fun _ : GaugeConfig d N M => (1 : SUN N)))
  | cons oe rest ih =>
    have hcons : (fun U : GaugeConfig d N M => loopHolonomy U (oe :: rest)) =
        fun U => stepHolonomy U oe * loopHolonomy U rest := by
      funext U; simp [loopHolonomy]
    rw [hcons]
    exact (continuous_stepHolonomy oe).mul ih

theorem continuous_wilsonLoopReal {d N M : ℕ} (γ : List (OrientedLink d M)) :
    Continuous (wilsonLoopReal (N := N) γ) := by
  unfold wilsonLoopReal
  exact (Complex.continuous_re.comp
    ((continuous_loopHolonomy γ).subtype_val.matrix_trace)).div_const (N : ℝ)

theorem abs_wilsonLoopReal_le_one {d N M : ℕ} [NeZero N] (γ : List (OrientedLink d M))
    (U : GaugeConfig d N M) :
    |wilsonLoopReal γ U| ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold wilsonLoopReal
  rw [abs_div, abs_of_pos hN, div_le_one hN]
  exact abs_re_trace_le_dim_of_sun (loopHolonomy U γ)

/-- Composable walk from `u` to `v` on `Site d M`. -/
def IsWalkFromTo {d M : ℕ} : List (OrientedLink d M) → Site d M → Site d M → Prop
  | [], u, v => u = v
  | oe :: rest, u, v => startSite oe = u ∧ IsWalkFromTo rest (endSite oe) v

/-- Non-empty closed oriented lattice loop on `Site d M`. -/
def IsClosedLoop {d M : ℕ} (γ : List (OrientedLink d M)) : Prop :=
  γ ≠ [] ∧ ∃ x₀ : Site d M, IsWalkFromTo γ x₀ x₀

/-- Simple (strictly degree-2, vertex-disjoint and link-disjoint, non-self-intersecting) closed
lattice loop on `Site d M`. -/
def IsSimpleClosedLoop {d M : ℕ} (γ : List (OrientedLink d M)) : Prop :=
  IsClosedLoop γ ∧ (γ.map startSite).Nodup ∧ (γ.map Prod.fst).Nodup

end TruthMines.YangMillsSUNGriffiths
