module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicRankFiber

/-!
# Column conjugation and the mirabolic character orbit

The top-left block of the existing mirabolic is a group projection.
The genuine column conjugation and last-row fibers determine the orbit
used by the twisted coinvariants.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

variable {F : Type*} [Field F] {n : ℕ}

/-- Last-column deletion as a homomorphism on the canonical mirabolic. -/
def mirabolicLeviProjection (n : ℕ) (F : Type*) [Field F] :
    mirabolicSubgroup (n + 1) F →* Gn n F where
  toFun := mirabolicTopLeft
  map_one' := by
    simpa only [map_one] using
      (mirabolicTopLeft_levi (1 : Gn n F))
  map_mul' := mirabolicTopLeft_mul

@[simp] theorem mirabolicLeviProjection_levi (A : Gn n F) :
    mirabolicLeviProjection n F (mirabolicLevi n F A) = A :=
  mirabolicTopLeft_levi A

/-- Moving a column past a mirabolic element applies its actual top-left block. -/
theorem mirabolic_mul_column (p : mirabolicSubgroup (n + 1) F) (b : Fin n → F) :
    p * mirabolicColumn n F (Multiplicative.ofAdd b) =
      mirabolicColumn n F
        (Multiplicative.ofAdd ((mirabolicLeviProjection n F p).val *ᵥ b)) * p := by
  let A := mirabolicLeviProjection n F p
  let col := mirabolicColumn n F
  let u := Multiplicative.ofAdd b
  let u' := Multiplicative.ofAdd (A.val *ᵥ b)
  obtain ⟨c, hc⟩ := mirabolic_eq_column_mul_levi p
  let t := Multiplicative.ofAdd c
  let h := mirabolicLevi n F A
  have hp : p = col t * h := hc
  have hcomm : col t * col u' = col u' * col t := by
    calc
      _ = col (t * u') := (map_mul col t u').symm
      _ = col (u' * t) := congrArg col (mul_comm t u')
      _ = _ := map_mul col u' t
  change p * col u = col u' * p
  calc
    _ = (col t * h) * col u := congrArg (· * col u) hp
    _ = col t * (h * col u) := mul_assoc _ _ _
    _ = col t * (col u' * h) :=
      congrArg (col t * ·) (mirabolicLevi_mul_mirabolicColumn A b)
    _ = (col t * col u') * h := (mul_assoc _ _ _).symm
    _ = (col u' * col t) * h := congrArg (· * h) hcomm
    _ = col u' * (col t * h) := mul_assoc _ _ _
    _ = _ := congrArg (col u' * ·) hp.symm

/-- The inverse image of the lower mirabolic in the actual top-left projection. -/
def mirabolicColumnOrbitStabilizer (n : ℕ) (F : Type*) [Field F] :
    Subgroup (mirabolicSubgroup (n + 2) F) :=
  (mirabolicSubgroup (n + 1) F).comap (mirabolicLeviProjection (n + 1) F)

/-- Last row of the projected lower-rank matrix. -/
def mirabolicColumnOrbitRow (p : mirabolicSubgroup (n + 2) F) : Fin (n + 1) → F :=
  lastMatrixRow (mirabolicLeviProjection (n + 1) F p)

theorem mirabolicColumnOrbitRow_ne_zero (p : mirabolicSubgroup (n + 2) F) :
    mirabolicColumnOrbitRow p ≠ 0 :=
  lastMatrixRow_ne_zero _

theorem mirabolicColumnOrbitRow_eq_iff (p q : mirabolicSubgroup (n + 2) F) :
    mirabolicColumnOrbitRow p = mirabolicColumnOrbitRow q ↔
      p * q⁻¹ ∈ mirabolicColumnOrbitStabilizer n F := by
  let a := mirabolicLeviProjection (n + 1) F
  change lastMatrixRow (a p) = lastMatrixRow (a q) ↔
    a (p * q⁻¹) ∈ mirabolicSubgroup (n + 1) F
  rw [map_mul, map_inv]
  exact lastMatrixRow_eq_iff_mul_inv _ _

/-- An actual mirabolic representative of a row in the indicated nonzero chart. -/
def mirabolicColumnOrbitSection (j : Fin (n + 1))
    (x : {x : Fin (n + 1) → F // x j ≠ 0}) : mirabolicSubgroup (n + 2) F :=
  mirabolicLevi (n + 1) F (lastRowSection j x)

@[simp] theorem mirabolicColumnOrbitRow_section (j : Fin (n + 1))
    (x : {x : Fin (n + 1) → F // x j ≠ 0}) :
    mirabolicColumnOrbitRow (mirabolicColumnOrbitSection j x) = x.val := by
  simp only [mirabolicColumnOrbitRow, mirabolicColumnOrbitSection,
    mirabolicLeviProjection_levi, lastMatrixRow_lastRowSection]

variable [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F]

theorem continuous_mirabolicColumnOrbitRow :
    Continuous (mirabolicColumnOrbitRow (F := F) (n := n)) :=
  continuous_lastMatrixRow.comp (continuous_mirabolicTopLeft (F := F) (n := n + 1))

theorem continuous_mirabolicColumnOrbitSection (j : Fin (n + 1)) :
    Continuous (mirabolicColumnOrbitSection (F := F) j) :=
  (continuous_mirabolicLevi (F := F) (n := n + 1)).comp (continuous_lastRowSection j)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
