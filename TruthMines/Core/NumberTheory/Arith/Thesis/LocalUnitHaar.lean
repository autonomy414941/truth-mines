/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-!
# Additive Haar measure of unit mass on the finite-place integer ring

Starting with the existing self-dual additive Haar, this normalization fixes the
simple-root measure of a standard intertwining integral and its Tate Jacobian.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Arith

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal Pointwise

noncomputable section

variable {K : Type*} [Field K] [NumberField K]

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "O[" v "]" => (Place.subring (Place.fin v) : Set F[v])

/-- The existing additive Haar assigns the integer ring positive mass. -/
theorem finitePlace_dx_integers_ne_zero (v : FinPlace K) :
    (Place.fin v).dx O[v] ≠ 0 :=
  (measure_pos_of_nonempty_interior (Place.fin v).dx (by
    rw [(Place.fin v).isOpen_subring.interior_eq]
    exact ⟨0, (Place.fin v).subring.zero_mem⟩)).ne'

/-- The integer ring is compact, so its additive Haar mass is finite. -/
theorem finitePlace_dx_integers_ne_top (v : FinPlace K) :
    (Place.fin v).dx O[v] ≠ ∞ :=
  ((Place.fin v).isCompact_subring (by simp)).measure_ne_top

/-- Local additive Haar with unit mass on the existing integer ring. -/
def unitAdditiveHaar (v : FinPlace K) : Measure F[v] :=
  ((Place.fin v).dx O[v])⁻¹ • (Place.fin v).dx

instance unitAdditiveHaar_isAddHaar (v : FinPlace K) : IsAddHaarMeasure (unitAdditiveHaar v) := by
  apply Measure.IsAddHaarMeasure.smul
  · simpa only [ne_eq, ENNReal.inv_eq_zero] using finitePlace_dx_integers_ne_top v
  · exact ENNReal.inv_ne_top.mpr (finitePlace_dx_integers_ne_zero v)

@[simp] theorem unitAdditiveHaar_integers (v : FinPlace K) :
    unitAdditiveHaar v O[v] = 1 := by
  rw [unitAdditiveHaar, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (finitePlace_dx_integers_ne_zero v) (finitePlace_dx_integers_ne_top v)

/-- The multiplicative module of a unit in the completed field, expressed using normalized
integer valuation and the residue cardinality. -/
theorem finitePlace_moduleCharacter_eq_zpow (v : FinPlace K) (a : F[v]ˣ) :
    (Place.fin v).moduleCharacter a = (v.asIdeal.absNorm : ℝ) ^ (-v.ord a) := by
  rw [Place.moduleCharacter_def, Place.deg_fin]
  exact v.norm_pow_deg a

/-- The Tate module on the integer powers of the existing uniformizer. -/
theorem moduleCharacter_uniformizer_zpow (v : FinPlace K) (z : ℤ) :
    (Place.fin v).moduleCharacter (↑(v.uniformizer ^ z) : F[v]) =
      (v.asIdeal.absNorm : ℝ) ^ (-z) := by
  rw [finitePlace_moduleCharacter_eq_zpow, v.ord_zpow, v.ord_uniformizer, mul_one]

theorem unitAdditiveHaar_smul_set (v : FinPlace K) (a : F[v]ˣ) (S : Set F[v]) :
    unitAdditiveHaar v (a • S) =
      ENNReal.ofReal ((Place.fin v).moduleCharacter a) * unitAdditiveHaar v S := by
  simp only [unitAdditiveHaar, Measure.smul_apply, smul_eq_mul]
  rw [Place.dx_smul, mul_left_comm]

theorem unitAdditiveHaar_map_mul (v : FinPlace K) (a : F[v]ˣ) :
    Measure.map (fun x : F[v] => (a : F[v]) * x) (unitAdditiveHaar v) =
      ENNReal.ofReal (((Place.fin v).moduleCharacter a)⁻¹) • unitAdditiveHaar v := by
  rw [unitAdditiveHaar, Measure.map_smul, Place.map_mul_dx, smul_comm]
  fun_prop

theorem unitAdditiveHaar_map_affine (v : FinPlace K) (a : F[v]ˣ) (b : F[v]) :
    Measure.map (fun x : F[v] => (a : F[v]) * x + b) (unitAdditiveHaar v) =
      ENNReal.ofReal (((Place.fin v).moduleCharacter a)⁻¹) • unitAdditiveHaar v := by
  change Measure.map ((· + b) ∘ ((a : F[v]) * ·)) _ = _
  rw [← Measure.map_map (by fun_prop : Measurable (· + b))
    (by fun_prop : Measurable ((a : F[v]) * ·)), unitAdditiveHaar_map_mul,
    Measure.map_smul, map_add_right_eq_self]
  fun_prop

theorem unitAdditiveHaar_integrable_affine (v : FinPlace K) (a : F[v]ˣ) (b : F[v])
    {E : Type*} [NormedAddCommGroup E] {f : F[v] → E}
    (hf : Integrable f (unitAdditiveHaar v)) :
    Integrable (fun x : F[v] => f ((a : F[v]) * x + b)) (unitAdditiveHaar v) := by
  have hm : MeasurableEmbedding (fun x : F[v] => (a : F[v]) * x + b) :=
    ((Homeomorph.mulLeft₀ _ a.ne_zero).trans (Homeomorph.addRight b)).measurableEmbedding
  apply hm.integrable_map_iff.mp
  rw [unitAdditiveHaar_map_affine]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem unitAdditiveHaar_integral_affine (v : FinPlace K) (a : F[v]ˣ) (b : F[v])
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : F[v] → E) :
    ∫ x, f ((a : F[v]) * x + b) ∂unitAdditiveHaar v =
      ((Place.fin v).moduleCharacter a)⁻¹ • ∫ x, f x ∂unitAdditiveHaar v := by
  have hm : MeasurableEmbedding (fun x : F[v] => (a : F[v]) * x + b) :=
    ((Homeomorph.mulLeft₀ _ a.ne_zero).trans (Homeomorph.addRight b)).measurableEmbedding
  rw [← hm.integral_map, unitAdditiveHaar_map_affine, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr ((Place.fin v).moduleCharacter_pos a)).le]

end

end TruthMines.Core.NumberTheory.Arith
