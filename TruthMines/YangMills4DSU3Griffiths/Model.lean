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
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# 4D `SU(3)` Wilson Lattice Yang–Mills Model, Bi-Invariant Haar Measure, and Simple Closed Loops

Standard homogeneous isotropic four-dimensional `SU(3)` Wilson lattice gauge theory on periodic
4D hypercubic tori `(ℤ / M ℤ)⁴`:
- The compact Lie group `SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ` equipped with its unique
  normalized bi-invariant Borel probability Haar measure `su3Haar` and exact `ℤ₃` center phase
  subgroup `centerPhase3`;
- 4D periodic hypercubic lattice sites `Site4D M`, directed links `Link4D M`, oriented elementary
  plaquettes `Plaquette4D M`, gauge configurations `GaugeConfig3 M := Link4D M → SU3`, and product
  Haar probability measure `configHaar3 M`;
- Oriented plaquette holonomy `plaquetteHolonomy`, normalized real plaquette trace
  `plaquetteRealTrace U p = (1 / 3) Re Tr(U_p)`, standard 4D `SU(3)` Wilson action
  `wilsonAction3 β U = β ∑_p (1 - (1 / 3) Re Tr(U_p))`, partition function positivity, Gibbs
  expectation `wilsonExpectation3`, connected covariance `wilsonCovariance3`, and exact
  fluctuation–dissipation `β`-derivative `d/dβ ⟨F⟩_β = ∑_Q Cov_β(F, (1 / 3) Re Tr(U_Q))`;
- General oriented lattice paths and simple (vertex-disjoint, link-disjoint, non-self-intersecting)
  closed Wilson loops `IsSimpleClosedLoop`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-- The special unitary gauge group `SU(3)` of `3 × 3` complex unitary matrices of determinant `1`. -/
abbrev SU3 := Matrix.specialUnitaryGroup (Fin 3) ℂ

/-! ## Section 1: Compactness and Bi-Invariant Probability Haar Measure on `SU(3)` -/

private theorem continuous_matrix_mul_su3 :
    Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × Matrix (Fin 3) (Fin 3) ℂ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

private theorem continuous_matrix_conjTranspose_su3 :
    Continuous (fun A : Matrix (Fin 3) (Fin 3) ℂ => Aᴴ) :=
  continuous_id.matrix_conjTranspose

private theorem continuous_matrix_det_su3 :
    Continuous (fun A : Matrix (Fin 3) (Fin 3) ℂ => A.det) :=
  continuous_id.matrix_det

theorem entry_norm_le_one_of_mem_unitaryGroup3
    {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 3) ℂ) (i j : Fin 3) :
    ‖U i j‖ ≤ 1 := by
  have hrow := TruthMines.Core.unitary_row_normSq_sum hU i
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

instance instCompactSpaceSU3 : CompactSpace SU3 := by
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin 3) ℂ :
      Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
        ((fun A : Matrix (Fin 3) (Fin 3) ℂ => Aᴴ * A) ⁻¹' {1}) ∩
        ((fun A : Matrix (Fin 3) (Fin 3) ℂ => A.det) ⁻¹' {1}) := by
      ext A
      simp [SetLike.mem_coe, Matrix.mem_specialUnitaryGroup_iff,
        Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
    rw [heq]
    have hc1 : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℂ => Aᴴ * A) :=
      continuous_matrix_mul_su3.comp
        (continuous_matrix_conjTranspose_su3.prodMk continuous_id)
    exact (isClosed_singleton.preimage hc1).inter
      (isClosed_singleton.preimage continuous_matrix_det_su3)
  let box : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) ⊆ box := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_norm_le_one_of_mem_unitaryGroup3
      ((Matrix.mem_specialUnitaryGroup_iff.mp hA).1) i j
  exact isCompact_iff_compactSpace.mp (hbox.of_isClosed_subset hclosed hsub)

instance instIsTopologicalGroupSU3 : IsTopologicalGroup SU3 where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_matrix_mul_su3.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun g : SU3 => star (g.1 : Matrix (Fin 3) (Fin 3) ℂ))
    have hinv : (fun g : SU3 => star (g.1 : Matrix (Fin 3) (Fin 3) ℂ)) =
        fun g : SU3 => g.1ᴴ := by
      funext g
      simp [Matrix.star_eq_conjTranspose]
    rw [hinv]
    exact continuous_matrix_conjTranspose_su3.comp continuous_subtype_val

noncomputable instance instMeasurableSpaceSU3 : MeasurableSpace SU3 := borel SU3

instance instBorelSpaceSU3 : BorelSpace SU3 := ⟨rfl⟩

instance instSecondCountableMatrix3Complex :
    SecondCountableTopology (Matrix (Fin 3) (Fin 3) ℂ) := by
  change SecondCountableTopology (Fin 3 → Fin 3 → ℂ)
  infer_instance

instance instSecondCountableSU3 : SecondCountableTopology SU3 :=
  TopologicalSpace.Subtype.secondCountableTopology _

instance instMeasurableInvSU3 : MeasurableInv SU3 :=
  ⟨continuous_inv.measurable⟩

/-- Full compact group `SU(3)` as a `PositiveCompacts` normalization carrier. -/
noncomputable def su3Univ : TopologicalSpace.PositiveCompacts SU3 where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Unique normalized bi-invariant Borel probability Haar measure on `SU(3)`. -/
noncomputable def su3Haar : Measure SU3 :=
  Measure.haarMeasure su3Univ

theorem su3Haar_univ : su3Haar Set.univ = 1 :=
  Measure.haarMeasure_self

instance instIsProbabilityMeasureSU3Haar : IsProbabilityMeasure su3Haar :=
  ⟨su3Haar_univ⟩

instance instIsHaarMeasureSU3Haar : Measure.IsHaarMeasure su3Haar :=
  Measure.isHaarMeasure_haarMeasure su3Univ

instance instIsMulLeftInvariantSU3Haar : Measure.IsMulLeftInvariant su3Haar :=
  Measure.isMulLeftInvariant_haarMeasure su3Univ

/-- Conjugation `x ↦ g⁻¹ * x * g` as a continuous multiplicative automorphism of `SU(3)`. -/
noncomputable def su3ConjEquiv (g : SU3) : SU3 ≃ₜ* SU3 where
  toFun x := g⁻¹ * x * g
  invFun x := g * x * g⁻¹
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

instance instIsMulRightInvariantSU3Haar : Measure.IsMulRightInvariant su3Haar where
  map_mul_right_eq_self g := by
    let φ := su3ConjEquiv g
    have hconj : su3Haar.map φ = su3Haar := by
      have h1 := MeasureTheory.mulEquivHaarChar_smul_map su3Haar φ
      rw [MeasureTheory.mulEquivHaarChar_eq_one_of_compactSpace φ, one_smul] at h1
      exact h1
    have hcomp : (fun x : SU3 => x * g) = (fun y : SU3 => g * y) ∘ ⇑φ := by
      funext x
      change x * g = g * (g⁻¹ * x * g)
      group
    have hφ_meas : Measurable (⇑φ) := (map_continuous φ).measurable
    rw [hcomp, ← Measure.map_map (measurable_const_mul g) hφ_meas,
      hconj, instIsMulLeftInvariantSU3Haar.map_mul_left_eq_self g]

instance instIsInvInvariantSU3Haar : Measure.IsInvInvariant su3Haar where
  inv_eq_self := by
    let ν : Measure SU3 := Measure.map Inv.inv su3Haar
    have hν_left : Measure.IsMulLeftInvariant ν := ⟨by
      intro g
      have hcomp : (fun y : SU3 => g * y) ∘ (Inv.inv : SU3 → SU3) =
          (Inv.inv : SU3 → SU3) ∘ (fun x : SU3 => x * g⁻¹) := by
        funext x
        change g * x⁻¹ = (x * g⁻¹)⁻¹
        group
      dsimp only [ν]
      rw [Measure.map_map (measurable_const_mul g) measurable_inv, hcomp,
        ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
        instIsMulRightInvariantSU3Haar.map_mul_right_eq_self g⁻¹]⟩
    have hν_reg : Measure.Regular ν :=
      Measure.Regular.map (Homeomorph.inv SU3)
    have hν_smul : ν = Measure.haarScalarFactor ν su3Haar • su3Haar :=
      Measure.isMulLeftInvariant_eq_smul_of_regular ν su3Haar
    have hν_univ : ν Set.univ = 1 := by
      dsimp only [ν]
      rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, su3Haar_univ]
    have hfactor : (Measure.haarScalarFactor ν su3Haar : ENNReal) = 1 := by
      have hu := congrArg (fun m : Measure SU3 => m Set.univ) hν_smul
      rw [hν_univ, Measure.smul_apply, su3Haar_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
      exact hu.symm
    change ν = su3Haar
    rw [hν_smul]
    have hnn : Measure.haarScalarFactor ν su3Haar = 1 := by exact_mod_cast hfactor
    rw [hnn, one_smul]

/-! ## Section 2: Algebraic `ℤ₃` Center Subgroup `Z(SU(3))` -/

/-- Primitive cube root of unity `ω = -1/2 + (√3 / 2) i ∈ ℂ`. -/
noncomputable def omega3 : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem omega3_conj_mul : star omega3 * omega3 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega3, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re]
    nlinarith [hs]
  · simp only [omega3, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im]
    ring

theorem omega3_cubed : omega3 ^ 3 = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [omega3, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_re]
    nlinarith [hs]
  · simp only [omega3, pow_three, Complex.mul_re, Complex.mul_im, Complex.one_im]
    calc
      -1 / 2 * (-1 / 2 * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-1 / 2)) +
          Real.sqrt 3 / 2 * (-1 / 2 * (-1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2))
        = (3 - Real.sqrt 3 * Real.sqrt 3) * (Real.sqrt 3 / 8) := by ring
      _ = 0 := by rw [hs]; ring

/-- Center character `k ↦ ω^(k.val)` on `ZMod 3`. -/
noncomputable def omega3Pow (k : ZMod 3) : ℂ :=
  omega3 ^ k.val

theorem omega3Pow_zero : omega3Pow 0 = 1 := by
  simp [omega3Pow]

theorem omega3Pow_conj_mul (k : ZMod 3) : star (omega3Pow k) * omega3Pow k = 1 := by
  unfold omega3Pow
  change (starRingEnd ℂ) (omega3 ^ k.val) * omega3 ^ k.val = 1
  rw [map_pow]
  change star omega3 ^ k.val * omega3 ^ k.val = 1
  rw [← mul_pow, omega3_conj_mul, one_pow]

theorem omega3Pow_cubed (k : ZMod 3) : omega3Pow k ^ 3 = 1 := by
  unfold omega3Pow
  rw [← pow_mul, mul_comm, pow_mul, omega3_cubed, one_pow]

theorem omega3Pow_add (a b : ZMod 3) : omega3Pow (a + b) = omega3Pow a * omega3Pow b := by
  unfold omega3Pow
  rw [← pow_add]
  have hmod : (a + b).val + 3 * ((a.val + b.val) / 3) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) 3
  rw [← hmod, pow_add, pow_mul, omega3_cubed, one_pow, mul_one]

private theorem omega3_sq_re : (omega3 ^ 2).re = -1 / 2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [omega3, pow_two, Complex.mul_re]
  nlinarith [hs]

theorem omega3Pow_eq_one_iff (k : ZMod 3) : omega3Pow k = 1 ↔ k = 0 := by
  constructor
  · intro hk
    fin_cases k
    · rfl
    · exfalso
      have hre : (omega3 ^ (1 : ℕ)).re = (1 : ℂ).re := congrArg Complex.re hk
      simp [omega3] at hre
      norm_num at hre
    · exfalso
      have hre : (omega3 ^ (2 : ℕ)).re = (1 : ℂ).re := congrArg Complex.re hk
      rw [omega3_sq_re, Complex.one_re] at hre
      norm_num at hre
  · rintro rfl
    exact omega3Pow_zero

/-- Center element `ω^k I₃ ∈ SU(3)` for `k : ZMod 3`. -/
noncomputable def centerPhase3 (k : ZMod 3) : SU3 :=
  ⟨omega3Pow k • (1 : Matrix (Fin 3) (Fin 3) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        omega3Pow_conj_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, omega3Pow_cubed]⟩

theorem centerPhase3_inv (k : ZMod 3) : (centerPhase3 k)⁻¹ = centerPhase3 (-k) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change (omega3Pow k • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (omega3Pow (-k) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    ← omega3Pow_add, add_neg_cancel, omega3Pow_zero, one_smul]

/-! ## Section 3: 4D Periodic Hypercubic `SU(3)` Wilson Lattice Gauge Theory -/

/-- Sites of the 4D periodic hypercubic torus `(ℤ / M ℤ)⁴`. -/
abbrev Site4D (M : ℕ) := Fin 4 → ZMod M

/-- Unit forward shift `x + e_μ` along spacetime axis `μ ∈ Fin 4`. -/
def shiftSite {M : ℕ} (x : Site4D M) (μ : Fin 4) : Site4D M :=
  Function.update x μ (x μ + 1)

/-- Directed lattice links `(x, μ)` of the 4D periodic torus. -/
abbrev Link4D (M : ℕ) := Site4D M × Fin 4

/-- Positively oriented elementary plaquettes `(x, μ, ν)` with `0 ≤ μ < ν < 4`. -/
abbrev Plaquette4D (M : ℕ) :=
  { p : Site4D M × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- 4D `SU(3)` lattice gauge field configurations. -/
abbrev GaugeConfig3 (M : ℕ) := Link4D M → SU3

/-- Product Haar probability measure on 4D `SU(3)` gauge field configurations. -/
noncomputable def configHaar3 (M : ℕ) [NeZero M] : Measure (GaugeConfig3 M) :=
  Measure.pi (fun _ : Link4D M => su3Haar)

instance instIsProbabilityMeasureConfigHaar3 (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (configHaar3 M) := by
  unfold configHaar3; infer_instance

instance instIsMulLeftInvariantConfigHaar3 (M : ℕ) [NeZero M] :
    Measure.IsMulLeftInvariant (configHaar3 M) := by
  unfold configHaar3; infer_instance

/-- Oriented elementary plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹ ∈ SU(3)`. -/
def plaquetteHolonomy {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) : SU3 :=
  U (p.1.1, p.1.2.1) * U (shiftSite p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSite p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

theorem continuous_plaquetteHolonomy {M : ℕ} (p : Plaquette4D M) :
    Continuous (fun U : GaugeConfig3 M => plaquetteHolonomy U p) := by
  unfold plaquetteHolonomy
  exact (((continuous_apply (p.1.1, p.1.2.1)).mul
    (continuous_apply (shiftSite p.1.1 p.1.2.1, p.1.2.2))).mul
    (continuous_apply (shiftSite p.1.1 p.1.2.2, p.1.2.1)).inv).mul
    (continuous_apply (p.1.1, p.1.2.2)).inv

theorem abs_re_trace_le_three_of_su3 (g : SU3) : |g.1.trace.re| ≤ 3 := by
  have hU : g.1 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hnorm : ‖g.1.trace‖ ≤ 3 := by
    unfold Matrix.trace Matrix.diag
    calc
      ‖∑ i : Fin 3, g.1 i i‖ ≤ ∑ i : Fin 3, ‖g.1 i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup3 hU i i
      _ = 3 := by norm_num
  exact (Complex.abs_re_le_norm g.1.trace).trans hnorm

/-- Normalized fundamental real plaquette trace `u(U_p) = (1 / 3) Re Tr(U_p) ∈ [-1, 1]`. -/
noncomputable def plaquetteRealTrace {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) : ℝ :=
  (plaquetteHolonomy U p).1.trace.re / 3

theorem continuous_plaquetteRealTrace {M : ℕ} (p : Plaquette4D M) :
    Continuous (fun U : GaugeConfig3 M => plaquetteRealTrace U p) := by
  unfold plaquetteRealTrace
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const 3

theorem abs_plaquetteRealTrace_le_one {M : ℕ} (U : GaugeConfig3 M) (p : Plaquette4D M) :
    |plaquetteRealTrace U p| ≤ 1 := by
  unfold plaquetteRealTrace
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  exact abs_re_trace_le_three_of_su3 (plaquetteHolonomy U p)

/-- Unit-coupling 4D `SU(3)` Wilson action `S₁(U) = ∑_p (1 - (1 / 3) Re Tr(U_p))`. -/
noncomputable def unitWilsonAction3 {M : ℕ} [NeZero M] (U : GaugeConfig3 M) : ℝ :=
  ∑ p : Plaquette4D M, (1 - plaquetteRealTrace U p)

/-- Standard 4D `SU(3)` Wilson lattice action `S_W(β, U) = β ∑_p (1 - (1 / 3) Re Tr(U_p))`. -/
noncomputable def wilsonAction3 {M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig3 M) : ℝ :=
  β * unitWilsonAction3 U

/-- Sum of all normalized real plaquette traces `H(U) = ∑_p (1 / 3) Re Tr(U_p)`. -/
noncomputable def totalPlaquetteRealTrace {M : ℕ} [NeZero M] (U : GaugeConfig3 M) : ℝ :=
  ∑ p : Plaquette4D M, plaquetteRealTrace U p

theorem unitWilsonAction3_eq_card_sub {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    unitWilsonAction3 U = (Fintype.card (Plaquette4D M) : ℝ) - totalPlaquetteRealTrace U := by
  unfold unitWilsonAction3 totalPlaquetteRealTrace
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_unitWilsonAction3 {M : ℕ} [NeZero M] :
    Continuous (unitWilsonAction3 (M := M)) := by
  unfold unitWilsonAction3
  exact continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_plaquetteRealTrace p)

theorem continuous_totalPlaquetteRealTrace {M : ℕ} [NeZero M] :
    Continuous (totalPlaquetteRealTrace (M := M)) := by
  unfold totalPlaquetteRealTrace
  exact continuous_finsetSum _ fun p _ => continuous_plaquetteRealTrace p

theorem abs_totalPlaquetteRealTrace_le_card {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    |totalPlaquetteRealTrace U| ≤ (Fintype.card (Plaquette4D M) : ℝ) := by
  unfold totalPlaquetteRealTrace
  calc
    |∑ p : Plaquette4D M, plaquetteRealTrace U p|
        ≤ ∑ p : Plaquette4D M, |plaquetteRealTrace U p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Plaquette4D M, (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => abs_plaquetteRealTrace_le_one U p
    _ = (Fintype.card (Plaquette4D M) : ℝ) := by simp

theorem abs_unitWilsonAction3_le_two_card {M : ℕ} [NeZero M] (U : GaugeConfig3 M) :
    |unitWilsonAction3 U| ≤ 2 * (Fintype.card (Plaquette4D M) : ℝ) := by
  rw [unitWilsonAction3_eq_card_sub]
  have h1 := abs_sub ((Fintype.card (Plaquette4D M) : ℝ)) (totalPlaquetteRealTrace U)
  have h2 := abs_totalPlaquetteRealTrace_le_card U
  have h3 : |(Fintype.card (Plaquette4D M) : ℝ)| = (Fintype.card (Plaquette4D M) : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  linarith

/-- Unnormalized Wilson Boltzmann factor `exp(-S_W(β, U))`. -/
noncomputable def boltzmannWeight3 {M : ℕ} [NeZero M] (β : ℝ) (U : GaugeConfig3 M) : ℝ :=
  Real.exp (-wilsonAction3 β U)

theorem continuous_boltzmannWeight3 {M : ℕ} [NeZero M] (β : ℝ) :
    Continuous (fun U : GaugeConfig3 M => boltzmannWeight3 β U) := by
  unfold boltzmannWeight3 wilsonAction3
  exact Real.continuous_exp.comp (continuous_const.mul continuous_unitWilsonAction3).neg

/-- Partition function `Z_{3, M}(β) = ∫ exp(-S_W(β, U)) dμ_M(U)`. -/
noncomputable def partitionFunction3 (M : ℕ) [NeZero M] (β : ℝ) : ℝ :=
  ∫ U : GaugeConfig3 M, boltzmannWeight3 β U ∂(configHaar3 M)

theorem partitionFunction3_pos (M : ℕ) [NeZero M] (β : ℝ) :
    0 < partitionFunction3 M β := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(|β| * (2 * (Fintype.card (Plaquette4D M) : ℝ))))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable (fun U : GaugeConfig3 M => boltzmannWeight3 β U) (configHaar3 M) :=
    (continuous_boltzmannWeight3 β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ partitionFunction3 M β := by
    have hc_int : ∫ _U : GaugeConfig3 M, c ∂(configHaar3 M) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    unfold boltzmannWeight3 wilsonAction3
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    calc
      β * unitWilsonAction3 U ≤ |β * unitWilsonAction3 U| := le_abs_self _
      _ = |β| * |unitWilsonAction3 U| := abs_mul _ _
      _ ≤ |β| * (2 * (Fintype.card (Plaquette4D M) : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_unitWilsonAction3_le_two_card U) (abs_nonneg β)
  exact lt_of_lt_of_le hc_pos hle

/-- Normalized 4D `SU(3)` Wilson Gibbs expectation `⟨F⟩_{3, M, β}`. -/
noncomputable def wilsonExpectation3 (M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig3 M → ℝ) : ℝ :=
  (∫ U : GaugeConfig3 M, F U * boltzmannWeight3 β U ∂(configHaar3 M)) /
    partitionFunction3 M β

/-- Connected 4D `SU(3)` Wilson covariance `Cov_{3, M, β}(F, G) = ⟨(F - ⟨F⟩)(G - ⟨G⟩)⟩_{3, M, β}`. -/
noncomputable def wilsonCovariance3 (M : ℕ) [NeZero M] (β : ℝ)
    (F G : GaugeConfig3 M → ℝ) : ℝ :=
  wilsonExpectation3 M β
    (fun U => (F U - wilsonExpectation3 M β F) * (G U - wilsonExpectation3 M β G))

theorem wilsonExpectation3_const (M : ℕ) [NeZero M] (β c : ℝ) :
    wilsonExpectation3 M β (fun _ => c) = c := by
  unfold wilsonExpectation3
  have hZ : (∫ U : GaugeConfig3 M, boltzmannWeight3 β U ∂(configHaar3 M)) =
      partitionFunction3 M β := rfl
  rw [integral_const_mul, hZ, mul_div_assoc, div_self (ne_of_gt (partitionFunction3_pos M β)),
    mul_one]

theorem wilsonExpectation3_const_mul (M : ℕ) [NeZero M] (β c : ℝ)
    (F : GaugeConfig3 M → ℝ) :
    wilsonExpectation3 M β (fun U => c * F U) = c * wilsonExpectation3 M β F := by
  unfold wilsonExpectation3
  have hpt : (fun U : GaugeConfig3 M => (c * F U) * boltzmannWeight3 β U) =
      fun U => c * (F U * boltzmannWeight3 β U) := by funext U; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

theorem wilsonExpectation3_add (M : ℕ) [NeZero M] (β : ℝ)
    {F G : GaugeConfig3 M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonExpectation3 M β (fun U => F U + G U) =
      wilsonExpectation3 M β F + wilsonExpectation3 M β G := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  unfold wilsonExpectation3
  have hpt : (fun U : GaugeConfig3 M => (F U + G U) * boltzmannWeight3 β U) =
      fun U => F U * boltzmannWeight3 β U + G U * boltzmannWeight3 β U := by
    funext U; ring
  have hiF : Integrable (fun U => F U * boltzmannWeight3 β U) (configHaar3 M) :=
    (hF.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun U => G U * boltzmannWeight3 β U) (configHaar3 M) :=
    (hG.mul (continuous_boltzmannWeight3 β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpt, integral_add hiF hiG, add_div]

theorem wilsonExpectation3_finset_sum (M : ℕ) [NeZero M] {ι : Type*} [DecidableEq ι]
    (β : ℝ) (s : Finset ι) (F : ι → GaugeConfig3 M → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    wilsonExpectation3 M β (fun U => ∑ i ∈ s, F i U) =
      ∑ i ∈ s, wilsonExpectation3 M β (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using wilsonExpectation3_const M β 0
  | insert a s ha ih =>
    have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ i ∈ s, Continuous (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hpt : (fun U : GaugeConfig3 M => ∑ i ∈ insert a s, F i U) =
        fun U => F a U + ∑ i ∈ s, F i U := by
      funext U; exact Finset.sum_insert ha
    rw [hpt, wilsonExpectation3_add M β hFa (continuous_finsetSum s hFs),
      Finset.sum_insert ha, ih hFs]

theorem wilsonCovariance3_eq_expectation_mul_sub (M : ℕ) [NeZero M] (β : ℝ)
    {F G : GaugeConfig3 M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovariance3 M β F G =
      wilsonExpectation3 M β (fun U => F U * G U) -
        wilsonExpectation3 M β F * wilsonExpectation3 M β G := by
  unfold wilsonCovariance3
  set cF : ℝ := wilsonExpectation3 M β F
  set cG : ℝ := wilsonExpectation3 M β G
  have hpt : (fun U : GaugeConfig3 M => (F U - cF) * (G U - cG)) =
      fun U => (F U * G U + (-cG) * F U) + ((-cF) * G U + cF * cG) := by
    funext U; ring
  have hc1 : Continuous (fun U : GaugeConfig3 M => F U * G U) := hF.mul hG
  have hc2 : Continuous (fun U : GaugeConfig3 M => (-cG) * F U) := continuous_const.mul hF
  have hc3 : Continuous (fun U : GaugeConfig3 M => (-cF) * G U) := continuous_const.mul hG
  have hc12 : Continuous (fun U : GaugeConfig3 M => F U * G U + (-cG) * F U) := hc1.add hc2
  have hc34 : Continuous (fun U : GaugeConfig3 M => (-cF) * G U + cF * cG) :=
    hc3.add continuous_const
  rw [hpt,
    wilsonExpectation3_add M β (F := fun U => F U * G U + (-cG) * F U)
      (G := fun U => (-cF) * G U + cF * cG) hc12 hc34,
    wilsonExpectation3_add M β (F := fun U => F U * G U) (G := fun U => (-cG) * F U) hc1 hc2,
    wilsonExpectation3_add M β (F := fun U => (-cF) * G U) (G := fun _ => cF * cG)
      hc3 continuous_const,
    wilsonExpectation3_const_mul, wilsonExpectation3_const_mul, wilsonExpectation3_const]
  ring

theorem wilsonCovariance3_finset_sum_right (M : ℕ) [NeZero M] {ι : Type*} [DecidableEq ι]
    (β : ℝ) {F : GaugeConfig3 M → ℝ} (hF : Continuous F)
    (s : Finset ι) (G : ι → GaugeConfig3 M → ℝ) (hG : ∀ i ∈ s, Continuous (G i)) :
    wilsonCovariance3 M β F (fun U => ∑ i ∈ s, G i U) =
      ∑ i ∈ s, wilsonCovariance3 M β F (G i) := by
  rw [wilsonCovariance3_eq_expectation_mul_sub M β hF (continuous_finsetSum s hG)]
  have hmul : (fun U : GaugeConfig3 M => F U * ∑ i ∈ s, G i U) =
      fun U => ∑ i ∈ s, F U * G i U := by
    funext U; exact Finset.mul_sum s (fun i => G i U) (F U)
  rw [hmul, wilsonExpectation3_finset_sum M β s (fun i U => F U * G i U)
    (fun i hi => hF.mul (hG i hi)),
    wilsonExpectation3_finset_sum M β s G hG, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact (wilsonCovariance3_eq_expectation_mul_sub M β hF (hG i hi)).symm

/-- Shifted-exponent representation canceling the constant `exp(-β |Plaq(M)|)` factor:
`⟨F⟩_{3, M, β} = (∫ F(U) exp(β H(U)) dμ_M) / (∫ exp(β H(U)) dμ_M)`. -/
theorem wilsonExpectation3_eq_shifted (M : ℕ) [NeZero M] (β : ℝ)
    (F : GaugeConfig3 M → ℝ) :
    wilsonExpectation3 M β F =
      (∫ U : GaugeConfig3 M,
          F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)) /
        (∫ U : GaugeConfig3 M,
          Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)) := by
  unfold wilsonExpectation3 partitionFunction3
  set C : ℝ := Real.exp (-(β * (Fintype.card (Plaquette4D M) : ℝ)))
  have hC : C ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hbw : ∀ U : GaugeConfig3 M,
      boltzmannWeight3 β U = C * Real.exp (β * totalPlaquetteRealTrace U) := by
    intro U
    unfold boltzmannWeight3 wilsonAction3
    rw [unitWilsonAction3_eq_card_sub]
    dsimp only [C]
    rw [← Real.exp_add]
    congr 1
    ring
  have hnum : (fun U : GaugeConfig3 M => F U * boltzmannWeight3 β U) =
      fun U => C * (F U * Real.exp (β * totalPlaquetteRealTrace U)) := by
    funext U; rw [hbw U]; ring
  have hden : (fun U : GaugeConfig3 M => boltzmannWeight3 β U) =
      fun U => C * Real.exp (β * totalPlaquetteRealTrace U) := by
    funext U; exact hbw U
  rw [hnum, hden, integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hC]

theorem hasDerivAt_integral_mul_exp_shifted (M : ℕ) [NeZero M]
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (β₀ : ℝ) :
    HasDerivAt
      (fun β : ℝ => ∫ U : GaugeConfig3 M,
        F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      (∫ U : GaugeConfig3 M,
        F U * totalPlaquetteRealTrace U *
          Real.exp (β₀ * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      β₀ := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  obtain ⟨CF, hCF⟩ : ∃ C : ℝ, ∀ U : GaugeConfig3 M, |F U| ≤ C := by
    obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.abs.continuousOn
    exact ⟨|F U₀|, fun U => hmax (Set.mem_univ U)⟩
  let A : ℝ := (Fintype.card (Plaquette4D M) : ℝ)
  have hA_nn : 0 ≤ A := Nat.cast_nonneg _
  let bound : GaugeConfig3 M → ℝ :=
    fun _ => (max CF 0) * A * Real.exp ((|β₀| + 1) * A)
  have hcont_exp : ∀ β : ℝ, Continuous (fun U : GaugeConfig3 M =>
      Real.exp (β * totalPlaquetteRealTrace U)) :=
    fun β => Real.continuous_exp.comp (continuous_const.mul continuous_totalPlaquetteRealTrace)
  have hF_meas : ∀ᶠ β in 𝓝 β₀,
      AEStronglyMeasurable
        (fun U : GaugeConfig3 M => F U * Real.exp (β * totalPlaquetteRealTrace U))
        (configHaar3 M) :=
    Filter.Eventually.of_forall fun β => (hF.mul (hcont_exp β)).aestronglyMeasurable
  have hF_int : Integrable
      (fun U : GaugeConfig3 M => F U * Real.exp (β₀ * totalPlaquetteRealTrace U))
      (configHaar3 M) :=
    (hF.mul (hcont_exp β₀)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF'_meas : AEStronglyMeasurable
      (fun U : GaugeConfig3 M =>
        F U * totalPlaquetteRealTrace U * Real.exp (β₀ * totalPlaquetteRealTrace U))
      (configHaar3 M) :=
    ((hF.mul continuous_totalPlaquetteRealTrace).mul (hcont_exp β₀)).aestronglyMeasurable
  have hbound_int : Integrable bound (configHaar3 M) := integrable_const _
  have hderiv : ∀ U : GaugeConfig3 M, ∀ β ∈ Metric.ball β₀ 1,
      HasDerivAt (fun b : ℝ => F U * Real.exp (b * totalPlaquetteRealTrace U))
        (F U * totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U)) β := by
    intro U β _
    have h1 : HasDerivAt (fun b : ℝ => b * totalPlaquetteRealTrace U)
        (totalPlaquetteRealTrace U) β := by
      simpa [one_mul] using (hasDerivAt_id β).mul_const (totalPlaquetteRealTrace U)
    have h2 := (h1.exp).const_mul (F U)
    convert h2 using 1
    ring
  have hle : ∀ᵐ U ∂(configHaar3 M), ∀ β ∈ Metric.ball β₀ 1,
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

theorem shiftedPartition3_pos (M : ℕ) [NeZero M] (β : ℝ) :
    0 < ∫ U : GaugeConfig3 M, Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M) := by
  have : CompactSpace (GaugeConfig3 M) := Pi.compactSpace
  set c : ℝ := Real.exp (-(|β| * (Fintype.card (Plaquette4D M) : ℝ)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hint : Integrable
      (fun U : GaugeConfig3 M => Real.exp (β * totalPlaquetteRealTrace U)) (configHaar3 M) :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_totalPlaquetteRealTrace)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : c ≤ ∫ U : GaugeConfig3 M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M) := by
    have hc_int : ∫ _U : GaugeConfig3 M, c ∂(configHaar3 M) = c := by
      simp [Measure.real, measure_univ]
    rw [← hc_int]
    refine integral_mono (integrable_const c) hint fun U => ?_
    apply Real.exp_le_exp.mpr
    have hprod : |β * totalPlaquetteRealTrace U| ≤
        |β| * (Fintype.card (Plaquette4D M) : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_totalPlaquetteRealTrace_le_card U) (abs_nonneg β)
    linarith [neg_abs_le (β * totalPlaquetteRealTrace U)]
  exact lt_of_lt_of_le hc_pos hle

/-- Exact 4D `SU(3)` fluctuation–dissipation theorem:
`d/dβ ⟨F⟩_{3, M, β} = Cov_{3, M, β}(F, H) = ∑_Q Cov_{3, M, β}(F, (1 / 3) Re Tr(U_Q))`. -/
theorem hasDerivAt_wilsonExpectation3 (M : ℕ) [NeZero M]
    {F : GaugeConfig3 M → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt (fun b : ℝ => wilsonExpectation3 M b F)
      (∑ Q : Plaquette4D M,
        wilsonCovariance3 M β F (fun U => plaquetteRealTrace U Q))
      β := by
  have hnum := hasDerivAt_integral_mul_exp_shifted M hF β
  have hden0 := hasDerivAt_integral_mul_exp_shifted M (F := fun _ => (1 : ℝ)) continuous_const β
  have hden : HasDerivAt
      (fun b : ℝ => ∫ U : GaugeConfig3 M,
        Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      (∫ U : GaugeConfig3 M,
        totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M))
      β := by
    simpa [one_mul] using hden0
  have hZne : (∫ U : GaugeConfig3 M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)) ≠ 0 :=
    ne_of_gt (shiftedPartition3_pos M β)
  have hquot := HasDerivAt.div hnum hden hZne
  have hfun : (fun b : ℝ => wilsonExpectation3 M b F) =
      fun b : ℝ =>
        (∫ U : GaugeConfig3 M, F U * Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar3 M)) /
        (∫ U : GaugeConfig3 M, Real.exp (b * totalPlaquetteRealTrace U) ∂(configHaar3 M)) := by
    funext b; exact wilsonExpectation3_eq_shifted M b F
  rw [hfun]
  convert hquot using 1
  rw [← wilsonCovariance3_finset_sum_right M β hF Finset.univ
    (fun Q U => plaquetteRealTrace U Q) (fun Q _ => continuous_plaquetteRealTrace Q)]
  have hH : (fun U : GaugeConfig3 M => ∑ Q : Plaquette4D M, plaquetteRealTrace U Q) =
      totalPlaquetteRealTrace := rfl
  rw [hH, wilsonCovariance3_eq_expectation_mul_sub M β hF continuous_totalPlaquetteRealTrace,
    wilsonExpectation3_eq_shifted M β (fun U => F U * totalPlaquetteRealTrace U),
    wilsonExpectation3_eq_shifted M β F,
    wilsonExpectation3_eq_shifted M β totalPlaquetteRealTrace]
  set Zs : ℝ := ∫ U : GaugeConfig3 M,
      Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)
  set IF : ℝ := ∫ U : GaugeConfig3 M,
      F U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)
  set IH : ℝ := ∫ U : GaugeConfig3 M,
      totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)
  set IFH : ℝ := ∫ U : GaugeConfig3 M,
      F U * totalPlaquetteRealTrace U * Real.exp (β * totalPlaquetteRealTrace U) ∂(configHaar3 M)
  change IFH / Zs - (IF / Zs) * (IH / Zs) = (IFH * Zs - IF * IH) / Zs ^ 2
  have hZs : Zs ≠ 0 := hZne
  field_simp [hZs]

/-! ## Section 4: Oriented Lattice Paths, Simple Closed Wilson Loops, and Local Gauge Invariance -/

/-- Oriented link step `(e, dirFlag)`: `(e, true)` traverses `e = (x, μ)` forward from `x` to
`x + e_μ`; `(e, false)` traverses `e` backward from `x + e_μ` to `x`. -/
abbrev OrientedLink4D (M : ℕ) := Link4D M × Bool

/-- Initial site of an oriented link step. -/
def startSite {M : ℕ} (oe : OrientedLink4D M) : Site4D M :=
  if oe.2 then oe.1.1 else shiftSite oe.1.1 oe.1.2

/-- Terminal site of an oriented link step. -/
def endSite {M : ℕ} (oe : OrientedLink4D M) : Site4D M :=
  if oe.2 then shiftSite oe.1.1 oe.1.2 else oe.1.1

/-- Single-step `SU(3)` holonomy `U(e)` (forward) or `U(e)⁻¹` (backward). -/
def stepHolonomy {M : ℕ} (U : GaugeConfig3 M) (oe : OrientedLink4D M) : SU3 :=
  if oe.2 then U oe.1 else (U oe.1)⁻¹

/-- Ordered path/loop holonomy `∏_{oe ∈ γ} U(oe) ∈ SU(3)`. -/
def loopHolonomy {M : ℕ} (U : GaugeConfig3 M) (γ : List (OrientedLink4D M)) : SU3 :=
  (γ.map (stepHolonomy U)).prod

/-- Normalized fundamental real Wilson loop observable `u(U_γ) = (1 / 3) Re Tr(U_γ) ∈ [-1, 1]`. -/
noncomputable def wilsonLoopReal {M : ℕ} (γ : List (OrientedLink4D M))
    (U : GaugeConfig3 M) : ℝ :=
  (loopHolonomy U γ).1.trace.re / 3

theorem continuous_stepHolonomy {M : ℕ} (oe : OrientedLink4D M) :
    Continuous (fun U : GaugeConfig3 M => stepHolonomy U oe) := by
  unfold stepHolonomy
  split_ifs
  · exact continuous_apply oe.1
  · exact (continuous_apply oe.1).inv

theorem continuous_loopHolonomy {M : ℕ} (γ : List (OrientedLink4D M)) :
    Continuous (fun U : GaugeConfig3 M => loopHolonomy U γ) := by
  induction γ with
  | nil =>
    simpa [loopHolonomy] using (continuous_const : Continuous (fun _ : GaugeConfig3 M => (1 : SU3)))
  | cons oe rest ih =>
    have hcons : (fun U : GaugeConfig3 M => loopHolonomy U (oe :: rest)) =
        fun U => stepHolonomy U oe * loopHolonomy U rest := by
      funext U; simp [loopHolonomy]
    rw [hcons]
    exact (continuous_stepHolonomy oe).mul ih

theorem continuous_wilsonLoopReal {M : ℕ} (γ : List (OrientedLink4D M)) :
    Continuous (wilsonLoopReal γ) := by
  unfold wilsonLoopReal
  exact (Complex.continuous_re.comp
    ((continuous_loopHolonomy γ).subtype_val.matrix_trace)).div_const 3

theorem abs_wilsonLoopReal_le_one {M : ℕ} (γ : List (OrientedLink4D M))
    (U : GaugeConfig3 M) :
    |wilsonLoopReal γ U| ≤ 1 := by
  unfold wilsonLoopReal
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), div_le_one (by norm_num : (0 : ℝ) < 3)]
  exact abs_re_trace_le_three_of_su3 (loopHolonomy U γ)

/-- Composable walk from `u` to `v` on `Site4D M`. -/
def IsWalkFromTo {M : ℕ} : List (OrientedLink4D M) → Site4D M → Site4D M → Prop
  | [], u, v => u = v
  | oe :: rest, u, v => startSite oe = u ∧ IsWalkFromTo rest (endSite oe) v

/-- Non-empty closed oriented lattice loop on `Site4D M`. -/
def IsClosedLoop {M : ℕ} (γ : List (OrientedLink4D M)) : Prop :=
  γ ≠ [] ∧ ∃ x₀ : Site4D M, IsWalkFromTo γ x₀ x₀

/-- Simple (strictly degree-2, vertex-disjoint and link-disjoint, non-self-intersecting) closed
lattice loop on `Site4D M`. -/
def IsSimpleClosedLoop {M : ℕ} (γ : List (OrientedLink4D M)) : Prop :=
  IsClosedLoop γ ∧ (γ.map startSite).Nodup ∧ (γ.map Prod.fst).Nodup

end TruthMines.YangMills4DSU3Griffiths
