module

public import TruthMines.TolerantRadon.Reorientation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic

/-! # The generalized McMullen number restricted to real realizations -/

@[expose] public section

namespace TruthMines.TolerantRadon

open Finset

/-- A real vector realization represents the underlying independence relation and
realizes the chosen circuit signs by coefficients of minimal linear dependencies. -/
def HasRealRealization {n : ℕ} {M : Matroid (Fin n)} (O : Orientation M) (r : ℕ) : Prop :=
  ∃ v : Fin n → Fin r → ℝ,
    (∀ S : Finset (Fin n), M.Indep (S : Set (Fin n)) ↔
      LinearIndependent ℝ (fun i : S => v i.val)) ∧
    ∀ (C : Finset (Fin n)) (hC : M.IsCircuit (C : Set (Fin n))), ∃ w : C → ℝ,
      (∑ i : C, w i • v i.val) = 0 ∧
      ∀ i : C, w i ≠ 0 ∧ (0 < w i ↔ i.val ∈ (O.circuitPlus C hC).val)

/-- The capacity restricted to real vector configurations. -/
noncomputable def realNeighborlyCapacity (r k : ℕ) : ENat :=
  sSup {v | ∃ n : ℕ, v = (n : ENat) ∧ r ≤ n ∧ ∀ M : Matroid (Fin n),
    IsUniformOfRank M r → ∀ O : Orientation M, HasRealRealization O r →
      ∃ z, IsNeighborlyAfter O k z}

/-- Every uniform guarantee also holds on the realizable subclass. -/
theorem neighborlyCapacity_le_real (r k : ℕ) :
    neighborlyCapacity r k ≤ realNeighborlyCapacity r k := by
  apply sSup_le
  rintro _ ⟨n, rfl, hr, h⟩
  exact le_sSup ⟨n, rfl, hr, fun M hu O _ => h M hu O⟩

end TruthMines.TolerantRadon
