import TruthMines.InseparableSlice.Factors
import Mathlib.FieldTheory.IntermediateField.Basic

/-! Symmetric multiplication tables and their diagonal cubics. -/

open Finset Matrix Module TruthMines.InseparableSlice

namespace TruthMines.CubicStrength

noncomputable section

variable {ι : Type} [Fintype ι] {K A : Type} [Field K] [CommRing A] [Algebra K A]

def table (D : A →ₗ[K] K) (b : ι → A) : Table ι K :=
  fun i j k => D (b i * b j * b k)

def assemble (K : Type) [Field K] [Algebra K A] (b : ι → A) : (ι → K) →ₗ[K] A where
  toFun x := ∑ i, x i • b i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

theorem expand_form (T : Table ι K) (x y z : ι → K) :
    form T x y z = ∑ i, ∑ j, ∑ k, x i * y j * z k * T i j k := by
  simp only [form, contraction, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, of_apply, sum_mul]
  rw [sum_comm (f := fun i j => ∑ k, x i * y j * z k * T i j k)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ac_rfl

theorem form_table (D : A →ₗ[K] K) (b : ι → A) (x y z : ι → K) :
    form (table D b) x y z = D (assemble K b x * assemble K b y * assemble K b z) := by
  rw [expand_form]
  simp only [assemble, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum, map_sum,
    smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, table]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ac_rfl

variable {E : Type} [Field E] [Algebra K E]

theorem basis_table (L : IntermediateField K E) (D : E →ₗ[K] K) (b : Basis ι K L)
    (x y z : ι → K) :
    form (table D (fun i => (b i : E))) x y z =
      D ((b.equivFun.symm x : E) * (b.equivFun.symm y : E) * (b.equivFun.symm z : E)) := by
  have he (v : ι → K) : assemble K (fun i => (b i : E)) v = (b.equivFun.symm v : E) := by
    rw [Basis.equivFun_symm_apply]
    change _ = L.val _
    simp [assemble]
  rw [form_table, he, he, he]

end
end TruthMines.CubicStrength
