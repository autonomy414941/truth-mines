module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.FiniteGauge
import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.FiniteChoice

/-!
# Almost all finite Euler-corrected gauges have total mass one

Integral coefficients and unit discriminant make the original local
model minimal with good reduction. At such places the differential
factor is one and the smooth reduction subgroup is the entire group.
These conditions hold at all but finitely many places of any given
elliptic Weierstrass curve over a number field.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Set MeasureTheory WeierstrassCurve Filter NumberField
open IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open scoped Classical ENNReal

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic

variable {K : Type*} [Field K] [NumberField K]
variable {p : ℕ} [Fact p.Prime] (v : PPlace K p)
local notation "L" => v.place.Completion
local notation "O" => integers L

/-- Choose the identity when the original equation is minimal. Else use
the same minimalizing change as the certified height infrastructure. -/
def gaugeMinimalizingChangeAt (W : WeierstrassCurve K) :
    MinimalizingHeightChangeAtPPlace v W :=
  if h : (W.baseChange L).IsMinimal O then ⟨1, by simpa only [one_smul] using h⟩
  else chooseMinimalizingHeightChangeAtPPlace v W

theorem gaugeMinimalizingChangeAt_val_eq_one_of_isMinimal (W : WeierstrassCurve K)
    (h : (W.baseChange L).IsMinimal O) : (gaugeMinimalizingChangeAt v W).val = 1 := by
  unfold gaugeMinimalizingChangeAt
  rw [dite_eq_left h]

/-- The smooth-reduction index, computed using the chosen actual
minimal model and its native smooth reduction subgroup. -/
def finiteGaugeIndexAt (W : WeierstrassCurve K) [W.IsElliptic] : ℕ :=
  let C := gaugeMinimalizingChangeAt v W
  let : (C.val • W.baseChange L).IsMinimal O := C.property
  (placeNativeSmoothReductionSubgroup v (C.val • W.baseChange L)).index

/-- The smooth-reduction index computed by the native gauge is independent of
the auxiliary minimalizing change. -/
theorem finiteGaugeIndexAt_eq_index_of_minimalizing (W : WeierstrassCurve K) [W.IsElliptic]
    (C : MinimalizingHeightChangeAtPPlace v W) :
    letI : (C.val • W.baseChange L).IsMinimal O := C.property
    finiteGaugeIndexAt v W =
      (placeNativeSmoothReductionSubgroup v (C.val • W.baseChange L)).index := by
  let : (C.val • W.baseChange L).IsMinimal O := C.property
  let C₀ := gaugeMinimalizingChangeAt v W
  have h₀ := finiteLocalGauge_univ v W C₀
  have h₁ := finiteLocalGauge_univ v W C
  have hm := congrArg (fun μ ↦ μ Set.univ) (finiteLocalGauge_independent v W C₀ C)
  rw [h₀, h₁, finiteDifferentialScale_independent v W C₀ C] at hm
  have h := congrArg ENNReal.toReal hm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  have hs := finiteDifferentialScale_pos_finite v C.val
  exact (Nat.cast_injective (R := ℝ))
    (mul_right_cancel₀ (ENNReal.toReal_pos hs.1.ne' hs.2.ne).ne' h)

/-- The native index is invariant under changing the global equation:
one can choose the same minimal equation for both models. -/
theorem finiteGaugeIndexAt_variableChange (W : WeierstrassCurve K) [W.IsElliptic]
    (A : VariableChange K) :
    finiteGaugeIndexAt v (A • W) = finiteGaugeIndexAt v W := by
  let D := gaugeMinimalizingChangeAt v (A • W)
  have h : (D.val * A.map (algebraMap K L)) • W.baseChange L =
      D.val • (A • W).baseChange L := by
    rw [mul_smul]
    exact congrArg (D.val • ·) (W.map_variableChange A (algebraMap K L))
  let C : MinimalizingHeightChangeAtPPlace v W :=
    ⟨D.val * A.map (algebraMap K L), h.symm ▸ D.property⟩
  let : (D.val • (A • W).baseChange L).IsMinimal O := D.property
  let : (C.val • W.baseChange L).IsMinimal O := C.property
  have hi (U U' : WeierstrassCurve L) [U.IsElliptic] [U'.IsElliptic]
      [U.IsMinimal O] [U'.IsMinimal O] (hu : U = U') :
      (placeNativeSmoothReductionSubgroup v U).index =
        (placeNativeSmoothReductionSubgroup v U').index := by
    subst U'
    rfl
  exact (finiteGaugeIndexAt_eq_index_of_minimalizing v (A • W) D).trans
    ((hi _ _ h.symm).trans (finiteGaugeIndexAt_eq_index_of_minimalizing v W C).symm)

/-- The finite local measure and its proven normalization on the original curve. -/
structure FiniteGaugeData (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) where
  measure : Measure (NativeCompletionPoint W (Place.fin z))
  index : ℕ
  scale : ℝ≥0∞
  mass_eq : measure univ = (index : ℝ≥0∞) * scale
  isHaar : measure.IsAddHaarMeasure

/-- Assemble the proven finite local gauge, index and differential modulus. -/
def finiteGaugeDataAt (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    FiniteGaugeData W z := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let w : PPlace K z.resPrime.val := ⟨z,rfl⟩
  let C := gaugeMinimalizingChangeAt w W
  exact ⟨finiteLocalGauge w W C, finiteGaugeIndexAt w W, finiteDifferentialScale w C.val,
    finiteLocalGauge_univ w W C, finiteLocalGauge_isAddHaarMeasure w W C⟩

/-- The product measure factor at the finite place without a supplied choice. -/
def finiteGaugeAt (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    Measure (NativeCompletionPoint W (Place.fin z)) :=
  (finiteGaugeDataAt W z).measure

/-- Smooth-reduction index at a finite place of the number field. -/
def finiteGaugeIndex (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) : ℕ :=
  (finiteGaugeDataAt W z).index

/-- The local differential factor on converting the given equation to
minimal coordinates at the specified finite place. -/
def finiteGaugeScale (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) : ℝ≥0∞ :=
  (finiteGaugeDataAt W z).scale

theorem finiteGaugeAt_univ_eq_index_mul_scale (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    finiteGaugeAt W z univ = (finiteGaugeIndex W z : ℝ≥0∞) * finiteGaugeScale W z :=
  (finiteGaugeDataAt W z).mass_eq

private theorem finiteDifferentialScaleAt_eq_one_of_minimal (W : WeierstrassCurve K)
    (h : (W.baseChange L).IsMinimal O) :
    finiteDifferentialScale v (gaugeMinimalizingChangeAt v W).val = 1 := by
  rw [gaugeMinimalizingChangeAt_val_eq_one_of_isMinimal v W h]
  have hu : (↑(VariableChange.u (1 : VariableChange L)) : L) = 1 := rfl
  simp [finiteDifferentialScale,hu]

/-- A minimal equation needs no differential correction at that place. -/
theorem finiteGaugeScale_eq_one_of_isMinimal (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K)
    (h : (W.baseChange (Place.fin z).Completion).IsMinimal (integers (Place.fin z).Completion)) :
    finiteGaugeScale W z = 1 := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let w : PPlace K z.resPrime.val := ⟨z,rfl⟩
  exact finiteDifferentialScaleAt_eq_one_of_minimal w W h

/-- The native factor at a finite place is Haar for the original topology. -/
theorem finiteGaugeAt_isAddHaarMeasure (W : WeierstrassCurve K) [W.IsElliptic] (z : FinPlace K) :
    (finiteGaugeAt W z).IsAddHaarMeasure :=
  (finiteGaugeDataAt W z).isHaar

/-- Smooth reduction is all of the actual point group at good reduction. -/
theorem smoothIndex_eq_one_of_goodReduction (V : WeierstrassCurve L) [V.IsElliptic] [V.IsMinimal O]
    (hV : V.HasGoodReduction O) :
    (placeNativeSmoothReductionSubgroup v V).index = 1 := by
  have htop : placeNativeSmoothReductionSubgroup v V = ⊤ := by
    ext P
    simp only [AddSubgroup.mem_top, iff_true]
    cases P with
    | zero => exact (placeNativeSmoothReductionSubgroup v V).zero_mem
    | some x y hP => exact some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction v V hV hP
  rw [htop, AddSubgroup.index_top]

private theorem finiteGaugeIndexAt_eq_one_of_goodReduction (W : WeierstrassCurve K) [W.IsElliptic]
    (hV : (W.baseChange L).HasGoodReduction O) :
    finiteGaugeIndexAt v W = 1 := by
  let V := W.baseChange L
  let C := gaugeMinimalizingChangeAt v W
  let : (C.val • V).IsMinimal O := C.property
  have hC : C.val = 1 := gaugeMinimalizingChangeAt_val_eq_one_of_isMinimal v W hV.toIsMinimal
  have hGood : (C.val • V).HasGoodReduction O := by
    rw [hC, one_smul]
    exact hV
  exact smoothIndex_eq_one_of_goodReduction v _ hGood

/-- Explicit coefficient conditions under which both finite volume factors
are one, without assuming a minimal global equation. -/
theorem finiteGaugeAt_factors_eq_one_of_integral_unit (W : WeierstrassCurve K) [W.IsElliptic]
    (z : FinPlace K) (h : integralGoodModelAt W (Place.fin z)) :
    finiteGaugeIndex W z = 1 ∧ finiteGaugeScale W z = 1 := by
  let : Fact z.resPrime.val.Prime := ⟨z.resPrime.property⟩
  let w : PPlace K z.resPrime.val := ⟨z,rfl⟩
  have h' : integralGoodModelAt W w.place := h
  have hV : (W.baseChange w.place.Completion).HasGoodReduction (integers w.place.Completion) :=
    completionGoodReduction_of_smallCoeffs w W h'
  have hIndex : finiteGaugeIndexAt w W = 1 :=
    finiteGaugeIndexAt_eq_one_of_goodReduction w W hV
  have hScale : finiteDifferentialScale w (gaugeMinimalizingChangeAt w W).val = 1 :=
    finiteDifferentialScaleAt_eq_one_of_minimal w W hV.toIsMinimal
  exact ⟨by simpa only [finiteGaugeIndex, finiteGaugeDataAt] using hIndex,
    by simpa only [finiteGaugeScale, finiteGaugeDataAt] using hScale⟩

theorem finiteGaugeAt_eventually_factors_eq_one (W : WeierstrassCurve K) [W.IsElliptic] :
    ∀ᶠ z : FinPlace K in cofinite, finiteGaugeIndex W z = 1 ∧ finiteGaugeScale W z = 1 := by
  exact (integralGoodModelAt_eventually W).mono
    (fun z ↦ finiteGaugeAt_factors_eq_one_of_integral_unit W z)

/-- The Euler-normalized masses are one off the existing finite
coefficient/discriminant support cover. -/
theorem finiteGaugeAt_eventually_univ_eq_one (W : WeierstrassCurve K) [W.IsElliptic] :
    ∀ᶠ z : FinPlace K in cofinite, finiteGaugeAt W z univ = 1 :=
  (finiteGaugeAt_eventually_factors_eq_one W).mono fun z h ↦ by
    rw [finiteGaugeAt_univ_eq_index_mul_scale, h.1, h.2, Nat.cast_one, mul_one]

/-- The smooth-reduction indices have finite multiplicative support. -/
theorem finiteGaugeIndex_finiteSupport (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.HasFiniteMulSupport (fun z ↦ (finiteGaugeIndex W z : ℝ≥0∞)) :=
  eventually_cofinite.mp ((finiteGaugeAt_eventually_factors_eq_one W).mono
    (fun z h ↦ by change (finiteGaugeIndex W z : ℝ≥0∞) = 1; rw [h.1, Nat.cast_one]))

/-- The differential correction has finite multiplicative support. -/
theorem finiteGaugeScale_finiteSupport (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.HasFiniteMulSupport (finiteGaugeScale W) :=
  eventually_cofinite.mp ((finiteGaugeAt_eventually_factors_eq_one W).mono (fun _ h ↦ h.2))

end TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
