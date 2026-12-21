module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Compact `SU(N)` Probability Haar Measure and `ℤ_N` Center Phase Symmetry

Foundational Lie-group and center-character infrastructure for 4D non-Abelian `SU(N)` (`N ≥ 2`)
Wilson lattice Yang–Mills theory:
- Compactness, topological group structure, and normalized **bi-invariant** Borel probability Haar
  measure `sunHaar N` on `SUN N := Matrix.specialUnitaryGroup (Fin N) ℂ` (left, right, and
  inversion invariant);
- Exact embedding of the cyclic center `ℤ_N ↪ SU(N)` via `centerPhase N k` (`ω^k I_N` with
  `ω = exp(2πi / N)`), determinant-`1` verification, and character orthogonality
  `∑ k : ZMod N, centerScalar N k = 0` for `N ≥ 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-- The special unitary gauge group `SU(N)` of `N × N` complex unitary matrices of determinant `1`. -/
abbrev SUN (N : ℕ) := Matrix.specialUnitaryGroup (Fin N) ℂ

/-! ## Section 1: Compactness and Bi-Invariant Probability Haar Measure on `SU(N)` -/

private theorem continuous_matrix_mul_complex (N : ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.1 * p.2) :=
  continuous_fst.matrix_mul continuous_snd

private theorem continuous_matrix_conjTranspose_complex (N : ℕ) :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
  continuous_id.matrix_conjTranspose

private theorem continuous_matrix_det_complex (N : ℕ) :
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
      (continuous_matrix_mul_complex N).comp
        ((continuous_matrix_conjTranspose_complex N).prodMk continuous_id)
    exact (isClosed_singleton.preimage hc1).inter
      (isClosed_singleton.preimage (continuous_matrix_det_complex N))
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
    exact (continuous_matrix_mul_complex N).comp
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
    exact (continuous_matrix_conjTranspose_complex N).comp continuous_subtype_val

noncomputable instance instMeasurableSpaceSUN (N : ℕ) : MeasurableSpace (SUN N) := borel (SUN N)

instance instBorelSpaceSUN (N : ℕ) : BorelSpace (SUN N) := ⟨rfl⟩

/-- The full compact group `SU(N)` as a `PositiveCompacts` normalization set. -/
noncomputable def sunUniv (N : ℕ) : TopologicalSpace.PositiveCompacts (SUN N) where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := by simp

/-- Normalized bi-invariant Borel probability Haar measure on `SU(N)`. -/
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

/-- The scalar `N`-th root of unity `ω^k = exp(2πi k / N)` for `k : ZMod N`. -/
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

/-- Embedding of the cyclic center `ℤ_N` into `SU(N)` via `k ↦ ω^k I_N`. -/
noncomputable def centerPhase (N : ℕ) [NeZero N] (k : ZMod N) : SUN N :=
  ⟨centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, ?_⟩
    · rw [star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        centerScalar_conj_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, centerScalar_pow_eq_one]⟩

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

theorem centerPhase_mul (N : ℕ) [NeZero N] (j k : ZMod N) :
    centerPhase N (j + k) = centerPhase N j * centerPhase N k := by
  apply Subtype.ext
  ext a b
  change (centerScalar N (j + k) • (1 : Matrix (Fin N) (Fin N) ℂ)) a b =
    ((centerScalar N j • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (centerScalar N k • (1 : Matrix (Fin N) (Fin N) ℂ))) a b
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, centerScalar_add]

theorem sum_centerScalar_eq_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    ∑ k : ZMod N, centerScalar N k = 0 := by
  have h1_ne : centerScalar N 1 ≠ 1 := by
    unfold centerScalar
    rw [Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have hFact : Fact (1 < N) := ⟨by omega⟩
    have hval1 : ((1 : ZMod N).val : ℕ) = 1 := @ZMod.val_one N hFact
    rw [hval1, Nat.cast_one, mul_one] at hm
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (1 : ℂ) = (m : ℂ) * (N : ℂ) := by
      apply mul_left_cancel₀ hpi_ne
      calc
        (2 * ↑Real.pi * Complex.I : ℂ) * 1 =
            (2 * ↑Real.pi * Complex.I / (N : ℂ)) * (N : ℂ) := by field_simp [hN_ne]
        _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
        _ = (2 * ↑Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by ring
    have hmz : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast hm'
    have hdvd : (N : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  have hshift : centerScalar N 1 * (∑ k : ZMod N, centerScalar N k) =
      ∑ k : ZMod N, centerScalar N k := by
    rw [Finset.mul_sum]
    simp_rw [← centerScalar_add]
    exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod N)) _ _ (fun _ => rfl)
  have hzero : (centerScalar N 1 - 1) * (∑ k : ZMod N, centerScalar N k) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr h1_ne)


end TruthMines.YangMills4DMassGap
