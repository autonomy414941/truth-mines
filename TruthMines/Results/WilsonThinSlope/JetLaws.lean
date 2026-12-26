module
public import TruthMines.Results.WilsonThinSlope.Statement



@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

open Complex (I)

/-- The constant jet and two identities of different sizes. -/
def atom (z : ℂ) := jet z 0 0 0 0 0 0 0 0 0
def eye : Block := fun i j => if i = j then atom 1 else 0
def baseWire : Axis → Jet := fun _ => atom 1

lemma mul_zero_left (b : Jet) : mul 0 b = 0 := by
  funext k
  fin_cases k <;> simp [mul, jet]

lemma mul_zero_right (a : Jet) : mul a 0 = 0 := by
  funext k
  fin_cases k <;> simp [mul, jet]

lemma mul_one_left (b : Jet) : mul (atom 1) b = b := by
  funext k
  fin_cases k <;> simp [mul, atom, jet]

lemma mul_one_right (a : Jet) : mul a (atom 1) = a := by
  funext k
  fin_cases k <;> simp [mul, atom, jet]

lemma dagger_one : dagger (atom 1) = atom 1 := by
  funext k
  fin_cases k <;> simp [dagger, atom, jet]

lemma sandwich_base (a : Block) : sandwich baseWire a = a := by
  funext i j
  simp only [sandwich, baseWire, dagger_one, mul_one_left, mul_one_right]

lemma mul_scale_left (z : ℂ) (a b : Jet) : mul (z • a) b = z • mul a b := by
  funext k
  fin_cases k <;> simp [mul, jet] <;> ring

lemma mul_scale_right (z : ℂ) (a b : Jet) : mul a (z • b) = z • mul a b := by
  funext k
  fin_cases k <;> simp [mul, jet] <;> ring

lemma sandwich_scale (z : ℂ) (a : Block) (c : Axis → Jet) :
    sandwich c (z • a) = z • sandwich c a := by
  funext i j
  simp only [sandwich, Pi.smul_apply, mul_scale_left, mul_scale_right]

lemma recip_scale {z : ℂ} (hz : z ≠ 0) (a : Jet) :
    recip (z • a) = z⁻¹ • recip a := by
  funext k
  fin_cases k <;> simp [recip, jet, mul_inv_rev] <;> field_simp

lemma firstInv_scale {z : ℂ} (hz : z ≠ 0) (a : Block) :
    firstInv (z • a) = z⁻¹ • firstInv a := by
  funext i j
  simp only [firstInv, Pi.smul_apply, recip_scale hz, smul_add,
    apply_ite (fun x : Jet => z⁻¹ • x), smul_zero]
  congr 1
  funext k
  fin_cases k <;> simp [jet] <;> field_simp

lemma inv_scale {z : ℂ} (hz : z ≠ 0) (a : Block) :
    inv (z • a) = z⁻¹ • inv a := by
  funext i j
  simp only [inv, Pi.smul_apply, firstInv_scale hz, smul_add, mul_scale_left,
    mul_scale_right, smul_eq_mul]
  congr 1
  funext k
  fin_cases k <;> simp [jet, div_eq_mul_inv]
  ring_nf
  simp only [mul_inv_cancel₀ hz, one_mul]
  ring

lemma orbital_scale {z : ℂ} (hz : z ≠ 0) (a : Jet) :
    orbital (z • a) = orbital a := by
  simp only [orbital, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_pow]
  field_simp

lemma scalar_scale {z : ℂ} (hz : z ≠ 0) (a : Jet) :
    scalar (z • a) = scalar a := by
  simp only [scalar, orbital_scale hz, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
    mul_inv_rev, mul_pow]
  congr 1
  field_simp

lemma trace_scale {z : ℂ} (hz : z ≠ 0) (a : Block) :
    trace (z • a) = trace a := by
  simp only [trace, Pi.smul_apply, orbital_scale hz, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_mul_left _ _ hz]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp

lemma longitudinal_scale {z : ℂ} (hz : z ≠ 0) (g : Axis → Jet) (a : Block) :
    longitudinal g (z • a) = z⁻¹ • longitudinal g a := by
  simp only [longitudinal, inv_scale hz, Pi.smul_apply, mul_scale_right, mul_scale_left,
    Finset.smul_sum]

def correction (g : Axis → Jet) (a : Block) : ℝ :=
  2 * trace a + 2 * scalar (longitudinal g a)

lemma correction_scale {z : ℂ} (hz : z ≠ 0) (g : Axis → Jet) (a : Block) :
    correction g (z • a) = correction g a := by
  rw [correction, correction, trace_scale hz, longitudinal_scale hz, scalar_scale (inv_ne_zero hz)]

end

end TruthMines.Results.WilsonThinSlope
