module

public import TruthMines.Results.EFunctions.Multiplication

/-! # Cancellation of the original connection in lifted tests -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset PowerSeries

variable {α J K ι : Type} [Fintype α] {g : Poly} {A : Matrix α α Poly} {F : α → Series}

/-- A polynomial differential system. This allows zeros of `g`. -/
def Solution (g : Poly) (A : Matrix α α Poly) (F : α → Series) : Prop :=
  ∀ i, g • derivative (F i) = ∑ j, A i j • F j

lemma deriv_smul (q : Poly) (y : Series) :
    derivative (q • y) = Polynomial.derivative q • y + q • derivative y := by
  change derivative ((q : Series) * y) = (↑(Polynomial.derivative q) : Series) * y + (q : Series) * _
  rw [Derivation.leibniz, derivative_coe, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

lemma testRow_eq_sum (F : α → Series) (p : α → Poly) :
    testRow F p = ∑ i, p i • F i := rfl

lemma Solution.op (h : Solution g A F) (p : α → Poly) :
    testRow F ((Connection.coordinates g Aᵀ).op p) = g • derivative (testRow F p) := by
  simp only [testRow_eq_sum, coordinates_op, transpose_apply, add_smul, sum_smul, map_sum,
    deriv_smul, smul_sum, smul_add, sum_add_distrib, ← mul_smul]
  congr 1
  conv => rhs; arg 2; ext i; rw [mul_comm, mul_smul, h, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← mul_smul, mul_comm]

lemma Solution.compatible (h : Solution g A F) (w : Unit → ℕ) :
    Compatible (Connection.coordinates g Aᵀ) (fun _ => testRow F) w := by
  intro p l n hp _
  rw [h.op]
  exact dvd_mul_of_dvd_right (dvd_deriv hp) _

namespace Enlargement

variable [Fintype J] [Fintype K] [Fintype ι] (e : Enlargement g A J K)

def row (F : α → Series) (c : ι → α → ℚ) (u : K) : Test (ι × J) where
  toFun p := ∑ k, e.mult c k p u • F k
  map_add' p q := by simp [add_smul, sum_add_distrib]
  map_smul' a p := by simp [mul_smul, smul_sum]

lemma row_apply (c : ι → α → ℚ) (u : K) (p : ι × J → Poly) :
    e.row F c u p = ∑ k, e.mult c k p u • F k := rfl

lemma arithmetic (hf : ∀ i, Arithmetic (F i)) (c : ι → α → ℚ) (u : K) (p : ι × J → Poly) :
    Arithmetic (e.row F c u p) := by
  rw [row_apply]
  exact arithmetic_sum fun i _ => (hf i).smul _

variable [DecidableEq ι]

theorem row_op (hs : Solution g A F) (c : ι → α → ℚ) (u : K) (p : ι × J → Poly) :
    e.row F c u ((Connection.coordinates g (e.src.block ι)).op p) =
      g • derivative (e.row F c u p) + ∑ v, e.tgt.mat u v • e.row F c v p := by
  have he : testRow F ((Connection.coordinates g Aᵀ).op (fun k => e.mult c k p u)) =
      g • derivative (e.row F c u p) := hs.op _
  rw [← he]
  simp only [row_apply, testRow_eq_sum, mult_op, coordinates_op, Finset.sum_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, transpose_apply, add_smul, sum_smul, sum_add_distrib, smul_sum,
    ← mul_smul]
  rw [add_right_comm, sum_comm (f := fun k v => (e.tgt.mat u v * e.mult c k p v) • F k)]

theorem compatible (hs : Solution g A F) (c : ι → ι → α → ℚ) (w : ι → ℕ) :
    Compatible (Connection.coordinates g (e.src.block ι))
      (fun a : ι × K => e.row F (c a.1) a.2) (fun a => w a.1) := by
  rintro p ⟨l,u⟩ n hp hh
  rw [e.row_op hs]
  apply dvd_add (dvd_mul_of_dvd_right (dvd_deriv hp) _)
  exact dvd_sum fun v _ => dvd_mul_of_dvd_right (hh (l,v) le_rfl) _

end Enlargement
end TruthMines.EFunctions
