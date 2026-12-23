/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry
public import TruthMines.Core.NumberTheory.Automorphic.UnipotentCoordinates

import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
import TruthMines.Core.NumberTheory.Automorphic.Whittaker.UnipotentLevels

/-! The Iwasawa stabilizer mass in the actual normalized unipotent Haar. -/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure NumberField Set Topology TopologicalSpace
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open scoped ENNReal Pointwise

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "G[" v "]" => FinitePlaceGL n v
local notation "I[" v "]" => Place.subring (Place.fin v)
local notation "K[" v "]" => finitePlaceIntegralSubgroup n v
local notation "N[" v "]" => Gn.N n F[v]
local notation "Root[" n "]" => PatternUnipotent.Index (Pattern.full n)

/-- On the actual upper unitriangular group, integrality of the root entries
suffices for integrality of the element and its inverse. -/
private theorem unipotent_mem_hyperspecial_iff (v : FinPlace F) (u : N[v]) :
    u.val ∈ K[v] ↔ ∀ j : Root[n], u.val j.val.1 j.val.2 ∈ I[v] := by
  constructor
  · intro hu j
    rw [finitePlaceIntegralSubgroup, integralSubgroup_eq_matrix_units] at hu
    exact ((Submonoid.mem_units_iff _ _).mp hu).1 j.val.1 j.val.2
  · intro hu
    let z (j : Root[n]) : I[v] := ⟨u.val j.val.1 j.val.2, hu j⟩
    let w := PatternUnipotent.grpOfCoords (Pattern.full n) z
    change u.val ∈ integralSubgroup n I[v]
    refine ⟨w.val, ?_⟩
    apply Units.ext
    ext i j
    change (I[v]).subtype (w.val i j) = u.val i j
    by_cases h : (Pattern.full n).lt i j
    · rw [show w.val i j = z ⟨(i,j), h⟩ from
        PatternUnipotent.grpOfCoords_apply_of_lt _ _ h]
      rfl
    · rw [u.property h]
      change (I[v]).subtype (PatternUnipotent.matrixOfCoords (Pattern.full n) z i j) = _
      rw [PatternUnipotent.matrixOfCoords, dite_eq_right h, Matrix.one_apply, Matrix.one_apply]
      split <;> simp

/-- Identify the existing normalized Haar with the common root-entry
product measure, rather than introducing a second unipotent measure. -/
theorem finitePlaceUnipotentHaar_eq_coordinateMeasure (v : FinPlace F) :
    finitePlaceUnipotentHaar n v =
      PatternUnipotent.coordinateMeasure (Pattern.full n) (unitAdditiveHaar v) := by
  let e := PatternUnipotent.homeomorphCoordsRing (Pattern.full n) F[v]
  let C : Set N[v] := K[v].comap (N[v]).subtype
  let μ := unitAdditiveHaar v
  let ν := PatternUnipotent.coordinateMeasure (Pattern.full n) μ
  have hCo : IsOpen C :=
    (finitePlaceIntegralSubgroup_isOpen n v).preimage continuous_subtype_val
  let eC := finitePlaceUnipotent_subtypeClosedEmbedding (n := n) v
  have hCc : IsCompact C := eC.isCompact_preimage (finitePlaceIntegralSubgroup_isCompact n v)
  have hCi : (interior C).Nonempty := by
    rw [hCo.interior_eq]
    exact ⟨1, (K[v].comap (N[v]).subtype).one_mem⟩
  let P : PositiveCompacts N[v] := ⟨⟨C, hCc⟩, hCi⟩
  let _ : SecondCountableTopology G[v] := generalLinearGroup_secondCountable n
  let _ : SecondCountableTopology N[v] := eC.isEmbedding.secondCountableTopology
  let _ : LocallyCompactSpace N[v] := P.locallyCompactSpace_of_group
  let _ : IsHaarMeasure ν := PatternUnipotent.coordinateMeasure_isHaar _ μ
  have hpre : e.symm ⁻¹' C = Set.pi Set.univ (fun _ : Root[n] => (I[v] : Set F[v])) := by
    ext x
    change (e.symm x).val ∈ K[v] ↔ x ∈ Set.pi Set.univ _
    rw [unipotent_mem_hyperspecial_iff]
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_congr' fun j => by
      have h := congrFun (e.apply_symm_apply x) j
      change (e.symm x).val j.val.1 j.val.2 = x j at h
      rw [h]
      rfl
  have hn : ν C = 1 := by
    change (Measure.map e.symm (Measure.pi fun _ : Root[n] => μ)) C = 1
    rw [Measure.map_apply e.symm.continuous.measurable hCo.measurableSet, hpre, Measure.pi_pi]
    simp [μ]
  exact ((haarMeasure_eq_iff P (finitePlaceUnipotentHaar n v)).mpr
    (finitePlaceUnipotentHaar_unitMass (n := n) v)).symm.trans
    ((haarMeasure_eq_iff P ν).mpr hn)

private theorem inv_mul_mem_integers_iff (v : FinPlace F) (b : F[v]ˣ) (x : F[v]) :
    ((b⁻¹ : F[v]ˣ) : F[v]) * x ∈ I[v] ↔ x ∈ b • (I[v] : Set F[v]) := by
  constructor
  · intro hx
    refine ⟨_, hx, ?_⟩
    change (b : F[v]) * (((b⁻¹ : F[v]ˣ) : F[v]) * x) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  · rintro ⟨y, hy, rfl⟩
    change ((b⁻¹ : F[v]ˣ) : F[v]) * ((b : F[v]) * y) ∈ I[v]
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- The genuine stabilizer has mass the product of the local positive-root
modules. The base of each power is the residue-field cardinality. -/
theorem finitePlaceUnipotentHaar_diagonalStabilizer (v : FinPlace F) (ell : Fin n → ℤ) :
    finitePlaceUnipotentHaar n v (compactStabilizer N[v] K[v]
        (Gn.diag (fun i => v.uniformizer ^ ell i))) =
      ∏ j : Root[n], ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (ell j.val.2 - ell j.val.1)) := by
  let r := Pattern.full n
  let shift (i : Fin n) : F[v]ˣ := v.uniformizer ^ ell i
  let a : G[v] := Gn.diag shift
  let c (j : Root[n]) : F[v]ˣ := v.uniformizer ^ (ell j.val.1 - ell j.val.2)
  let e := PatternUnipotent.homeomorphCoordsRing r F[v]
  let S : Set N[v] := compactStabilizer N[v] K[v] a
  have hs : IsOpen S := isOpen_compactStabilizer a (finitePlaceIntegralSubgroup_isOpen n v)
  have hpre : e.symm ⁻¹' S = Set.pi Set.univ (fun j : Root[n] => c j • (I[v] : Set F[v])) := by
    ext x
    let u := e.symm x
    let u' : Intertwining.inversionUnipotent F[v] (Fin.revPerm (n := n)) :=
      ⟨u.val, by simpa only [Whittaker.Exhaustion.longestInversion_eq_upperUnipotent] using u.property⟩
    let z := Whittaker.Exhaustion.diagConjUpper v shift⁻¹ u'
    have hz : z.val ∈ N[v] := by
      simpa only [Whittaker.Exhaustion.longestInversion_eq_upperUnipotent] using z.property
    let w : N[v] := ⟨z.val, hz⟩
    have hw : w.val = a⁻¹ * u.val * a := by
      change Gn.diag shift⁻¹ * u.val * (Gn.diag shift⁻¹)⁻¹ = _
      simp only [a, map_inv, inv_inv]
    change a⁻¹ * u.val * a ∈ K[v] ↔ x ∈ Set.pi Set.univ _
    rw [← hw, unipotent_mem_hyperspecial_iff]
    simp only [Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun j => ?_
    have hcoord := congrFun (e.apply_symm_apply x) j
    change u.val j.val.1 j.val.2 = x j at hcoord
    have hr : shift⁻¹ j.val.1 / shift⁻¹ j.val.2 = (c j)⁻¹ := by
      change (v.uniformizer ^ ell j.val.1)⁻¹ / (v.uniformizer ^ ell j.val.2)⁻¹ =
        (v.uniformizer ^ (ell j.val.1 - ell j.val.2))⁻¹
      calc
        _ = v.uniformizer ^ (-ell j.val.1 - -ell j.val.2) := by
          rw [_root_.zpow_sub, _root_.zpow_neg, _root_.zpow_neg, div_eq_mul_inv]
        _ = _ := by
          rw [← _root_.zpow_neg]
          exact congrArg (fun k : ℤ => v.uniformizer ^ k) (by omega)
    have hwj : w.val j.val.1 j.val.2 = ((c j)⁻¹ : F[v]ˣ).val * x j := by
      change (Gn.diag shift⁻¹ * u.val * (Gn.diag shift⁻¹)⁻¹) j.val.1 j.val.2 = _
      rw [Gn.diag_conj, hr, hcoord]
    rw [hwj, inv_mul_mem_integers_iff]
  change finitePlaceUnipotentHaar n v S = _
  rw [finitePlaceUnipotentHaar_eq_coordinateMeasure]
  change (Measure.map e.symm (Measure.pi fun _ : Root[n] => unitAdditiveHaar v)) S = _
  rw [Measure.map_apply e.symm.continuous.measurable hs.measurableSet, hpre, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [unitAdditiveHaar_smul_set, unitAdditiveHaar_integers, mul_one]
  simp only [c, moduleCharacter_uniformizer_zpow, neg_sub]

/-- For the canonical integer diagonal, the mass is the existing
positive-root order sum evaluated at the actual residue cardinality. -/
theorem finitePlaceUnipotentHaar_diagonalStabilizer_eq_zpow
    (v : FinPlace F) (ell : Fin n → ℤ) :
    finitePlaceUnipotentHaar n v (compactStabilizer N[v] K[v] (iwasawaDiagonal v ell)) =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ positiveRootOrderSum ell) := by
  classical
  let q : ℝ := v.asIdeal.absNorm
  have hq : 0 < q := by
    change 0 < (v.asIdeal.absNorm : ℝ)
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [iwasawaDiagonal, finitePlaceUnipotentHaar_diagonalStabilizer]
  change (∏ j : Root[n], ENNReal.ofReal (q ^ (ell j.val.2 - ell j.val.1))) =
    ENNReal.ofReal (q ^ positiveRootOrderSum ell)
  rw [← Finset.prod_subtype
      (p := fun j : Fin n × Fin n => (Pattern.full n).lt j.1 j.2)
      (positiveRootPairs n) (by simp [positiveRootPairs])
      (fun j => ENNReal.ofReal (q ^ (ell j.2 - ell j.1)))]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (zpow_pos hq _).le)]
  congr 1
  rw [positiveRootOrderSum]
  generalize positiveRootPairs n = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hq.ne']

/-- The denominator in the full local Iwasawa integral is exactly the
positive root modulus with its inverse orientation. -/
theorem finitePlaceUnipotentHaar_diagonalStabilizer_inv_eq_zpow
    (v : FinPlace F) (ell : Fin n → ℤ) :
    (finitePlaceUnipotentHaar n v (compactStabilizer N[v] K[v] (iwasawaDiagonal v ell)))⁻¹ =
      ENNReal.ofReal ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum ell)) := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rw [finitePlaceUnipotentHaar_diagonalStabilizer_eq_zpow, _root_.zpow_neg,
    ENNReal.ofReal_inv_of_pos (zpow_pos hq _)]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
