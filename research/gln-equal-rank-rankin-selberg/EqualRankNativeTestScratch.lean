import EqualRankIwasawaScratch
import TruthMines.Core.LinearAlgebra.GeneralLinear.Unitriangular

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Bv" => finitePlaceBorel (n + 1) v
local notation "Kv" => finitePlaceIntegralSubgroup (n + 1) v
local notation "Nv" => Gn.N (n + 1) Fv

private theorem native_unipotent_mem_borel (u : Nv) :
    u.val ∈ upperBorel (F := Fv) (n + 1) := by
  apply mem_upperBorel_of_triangular
  intro i j h
  have hij : j < i := h
  have hu := (Gn.mem_N u.val).1 u.property (le_of_lt hij)
  simpa [Matrix.one_apply, ne_of_gt hij] using hu

private theorem native_unipotent_diag (u : Nv) (i : Fin (n + 1)) :
    u.val i i = 1 := by
  simpa using ((Gn.mem_N u.val).1 u.property (show i ≤ i from le_rfl))

theorem sphericalIwasawaOrders_mul_unipotent (u : Nv) (g : Gv) :
    sphericalIwasawaOrders v n (u.val * g) = sphericalIwasawaOrders v n g := by
  let b : Bv := ⟨u.val, native_unipotent_mem_borel v n u⟩
  apply sphericalIwasawaOrders_mul_upper_order_zero v n g b
  intro i
  have he : upperBorelDiagonal (n + 1) b i = 1 := Units.ext (by
    simpa only [upperBorelDiagonal_val, Units.val_one, b] using native_unipotent_diag v n u i)
  simp [he]

theorem sphericalRowTest_eval_lastRow (g : Gv) :
    sphericalRowTest v n (g (Fin.last n)) =
      if 0 ≤ sphericalIwasawaOrders v n g (Fin.last n) then 1 else 0 := by
  classical
  have h : g (Fin.last n) ∈ integralRowSet v n ↔
      0 ≤ sphericalIwasawaOrders v n g (Fin.last n) := by
    simpa only [integralRowSet, Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe, lastRowIntegral] using
      lastRowIntegral_iff_nonneg_IwasawaOrder v n g
  simp [sphericalRowTest, Set.indicator_apply, h]

/-- The genuine vector test is constant on each upper-unipotent/compact cell. -/
theorem sphericalRowTest_eval_unipotent_compact (u : Nv) (g : Gv) (k : Kv) :
    sphericalRowTest v n (((u.val * g) * k.val) (Fin.last n)) =
      sphericalRowTest v n (g (Fin.last n)) := by
  simp only [sphericalRowTest_eval_lastRow, sphericalIwasawaOrders_mul_integral,
    sphericalIwasawaOrders_mul_unipotent]

theorem sphericalRowTest_eval_uniformizer_diagonal (ℓ : Fin (n + 1) → ℤ) :
    sphericalRowTest v n ((diagonalInBorel (fun i => v.uniformizer ^ ℓ i)).val (Fin.last n)) =
      if 0 ≤ ℓ (Fin.last n) then 1 else 0 := by
  rw [sphericalRowTest_eval_lastRow, sphericalIwasawaOrders_diagonal]

#print axioms sphericalIwasawaOrders_mul_unipotent
#print axioms sphericalRowTest_eval_unipotent_compact
#print axioms sphericalRowTest_eval_uniformizer_diagonal

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
