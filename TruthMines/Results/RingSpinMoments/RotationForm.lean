module

public import TruthMines.Results.RingSpinMoments.Lowered
public import TruthMines.Results.RingSpinMoments.ScreenResponse
import Mathlib.Tactic.Ring

/-! The symmetric frame contributes a symmetric derivative at top angular degree. -/
@[expose] public noncomputable section
open Matrix Filter
open scoped Topology
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def form (H L : SymmetricField) (i : Axis) : MatFn :=
  (full L)ᵀ * (lowerPart H i * full L + full H * L.coeffs.map (act i))

def spinForm (H L : SymmetricField) (i : Axis) : MatFn :=
  (1/4 : ℂ) • ∑ j, ∑ k, times (form H L i j k) (bivector j k)

lemma rotation_divide (H L : SymmetricField) {p : Point} (hp : (realMatrix H p).det ≠ 0)
    (i : Axis) : rotation H L p i = value p t • atPoint p (form H L i) := by
  have hD : (Matrix.of fun j k => (physical i (fun q => realMatrix L q j k) p : ℂ)) =
      value p t • atPoint p (L.coeffs.map (act i)) := by
    apply Matrix.ext
    intro j k
    exact entry_derivative L p i j k
  have ht : atPoint p ((full L)ᵀ) = (atPoint p (full L))ᵀ := rfl
  simp only [rotation,hD,lowered_eq H hp,form,map_add,map_mul,ht,smul_mul_assoc,
    mul_smul_comm,← smul_add]
  rfl

lemma atPoint_times (p : Point) (f : FieldFn) (M : Mat) :
    atPoint p (times f M) = value p f • M := by
  apply Matrix.ext
  intro i j
  simp [atPoint_apply,times,mul_comm]

lemma spin_divide (H L : SymmetricField) {p : Point} (hp : (realMatrix H p).det ≠ 0)
    (i : Axis) : spin (rotation H L p i) = value p t • atPoint p (spinForm H L i) := by
  rw [rotation_divide H L hp,spin,spinForm,map_smul,smul_comm (value p t)]
  simp only [Matrix.smul_apply, map_sum, atPoint_times, atPoint_apply, smul_eq_mul,
    Finset.smul_sum, mul_smul]

lemma jet_full {n : Vec} (hn : Null n) (H : SymmetricField) :
    (jet n).mapMatrix (full H) = 1 := by
  rw [full,map_add,map_one]
  have e : (jet n).mapMatrix (t • H.coeffs) = 0 := by
    apply Matrix.ext
    intro i j
    change jet n (t * H.coeffs i j) = 0
    rw [map_mul,hn.jet_t,zero_mul]
  rw [e,add_zero]

lemma jet_form {n : Vec} (hn : Null n) (H L : SymmetricField) (i j k : Axis) :
    jet n (form H L i j k) = jet n (lowerPart H i j k) + jet n (act i (L.coeffs j k)) := by
  have ht : (jet n).mapMatrix ((full L)ᵀ) = ((jet n).mapMatrix (full L))ᵀ := rfl
  change (jet n).mapMatrix (form H L i) j k = _
  rw [form,map_mul,ht,map_add,map_mul,map_mul,jet_full hn L,jet_full hn H,
    Matrix.transpose_one,one_mul,mul_one,one_mul]
  rfl

end Kelvin

end TruthMines.Results.RingSpinMoments
