/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnFrequencies
import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.MirabolicProjectiveDensity
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
import Mathlib.Tactic.Group

/-!
# Transitivity on the nonzero rational column frequencies

The change is performed through genuine rational leading mirabolic
matrices. It keeps the fixed quotient and its actual Haar normalization.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix _root_.MeasureTheory NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]

theorem columnVector_rational_iff (hrn : r < n) (x : Fin r → Adele K) :
    columnVector hrn x ∈ PatternUnipotent.rationalSubgroup (singleColumn n r) K ↔
      x ∈ (principalVec (Fin r) K) := by
  rw [mem_patternRational_iff_ambient_rational, mem_principalVec]
  constructor
  · rintro ⟨q, hq⟩ i
    let c : K := q (Fin.castLE (Nat.le_of_lt hrn) i) ⟨r, hrn⟩
    have hc : algebraMap K (Adele K) c = x i := by
      have he := congrArg (fun g : AdelicGL n K =>
        g (Fin.castLE (Nat.le_of_lt hrn) i) ⟨r, hrn⟩) hq
      exact he.trans (columnVector_entry hrn x i)
    exact hc ▸ (Adele.principalEquiv K c).property
  · intro hx
    let z (i : Fin r) : Adele.principal K := ⟨x i, hx i⟩
    let b (i : Fin r) : K := (Adele.principalEquiv K).symm (z i)
    have hx' : (algebraMap K (Adele K)) ∘ b = x := by
      funext i
      exact congrArg (fun u : Adele.principal K => u.val)
        ((Adele.principalEquiv K).apply_symm_apply (z i))
    refine ⟨(columnVector hrn b).val, ?_⟩
    change Gn.map (algebraMap K (Adele K)) (columnVector hrn b).val = _
    rw [columnVector_map, hx']

omit [NumberField K] in
/-- The general-ring leading block specializes to the adopted rational
mirabolic Levi, with exactly the same matrix entries. -/
theorem mirabolicLevi_val_eq_leadingBlock (a : Gn r K) :
    (Whittaker.mirabolicLevi r K a).val = leadingBlockGL (Nat.le_succ r) a := by
  apply GeneralLinearGroup.ext
  intro i j
  let h := Nat.le_succ r
  let t : Fin (r + 1 - r) := ⟨0, by omega⟩
  have ht : tailIndex h t = Fin.last r := Fin.ext (by simp [tailIndex, t])
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [← ht]
    change (Whittaker.mirabolicBlock a 0).val (tailIndex h t) (tailIndex h t) =
      leadingBlockGL h a (tailIndex h t) (tailIndex h t)
    rw [leadingBlockGL_inr_inr, ht, Whittaker.mirabolicBlock_entry₂₂, Matrix.one_apply_eq]
  · change (Whittaker.mirabolicBlock a 0).val (Fin.last r) j.castSucc =
      leadingBlockGL h a (Fin.last r) (Fin.castLE h j)
    rw [← ht, leadingBlockGL_inr_inl, ht, Whittaker.mirabolicBlock_entry₂₁]
  · change (Whittaker.mirabolicBlock a 0).val i.castSucc (Fin.last r) =
      leadingBlockGL h a (Fin.castLE h i) (Fin.last r)
    rw [← ht, leadingBlockGL_inl_inr, ht, Whittaker.mirabolicBlock_entry₁₂, Matrix.zero_apply]
  · change (Whittaker.mirabolicBlock a 0).val i.castSucc j.castSucc =
      leadingBlockGL h a (Fin.castLE h i) (Fin.castLE h j)
    rw [Whittaker.mirabolicBlock_entry₁₁, leadingBlockGL_inl_inl]

/-- Leading rational mirabolic used to move a nonzero rational column
frequency. -/
def columnRationalMover (hrn : r < n) (a : Gn r K) : AdelicGL n K :=
  rationalGL n K (leadingBlockGL (Nat.succ_le_of_lt hrn) (Whittaker.mirabolicLevi r K a).val)

theorem columnRationalMover_mem_mirabolic (hrn : r < n) (a : Gn r K) :
    columnRationalMover hrn a ∈ mirabolicSubgroup n (Adele K) := by
  change Gn.map (algebraMap K (Adele K))
    (leadingBlockGL (Nat.succ_le_of_lt hrn) (Whittaker.mirabolicLevi r K a).val) ∈ _
  rw [← leadingBlockGL_map]
  exact leadingBlockGL_mem_mirabolic (Nat.succ_le_of_lt hrn)
    (mirabolicMap r (algebraMap K (Adele K)) (Whittaker.mirabolicLevi r K a))

theorem columnRationalMover_conj (hrn : r < n) (a : Gn r K) (x : Fin r → Adele K) :
    columnRationalMover hrn a * (columnVector hrn x).val * (columnRationalMover hrn a)⁻¹ =
      (columnVector hrn ((Gn.map (algebraMap K (Adele K)) a).val *ᵥ x)).val := by
  let h := Nat.succ_le_of_lt hrn
  let aA := Gn.map (algebraMap K (Adele K)) a
  have hd : columnRationalMover hrn a = leadingBlockGL h (leadingBlockGL (Nat.le_succ r) aA) := by
    change Gn.map (algebraMap K (Adele K)) (leadingBlockGL h (Whittaker.mirabolicLevi r K a).val) = _
    rw [mirabolicLevi_val_eq_leadingBlock, ← leadingBlockGL_map, ← leadingBlockGL_map]
  rw [hd, ← leadingBlockGL_columnVector hrn x, ← (leadingBlockGL h).map_inv, ← (leadingBlockGL h).map_mul,
    ← (leadingBlockGL h).map_mul]
  rw [leadingBlockGL_conj_columnVector (Nat.lt_succ_self r), leadingBlockGL_columnVector hrn]

theorem columnRationalMover_inv (hrn : r < n) (a : Gn r K) :
    columnRationalMover hrn a⁻¹ = (columnRationalMover hrn a)⁻¹ := by
  simp only [columnRationalMover, map_inv, Subgroup.coe_inv]

theorem columnWhittakerPeriod_left_mover (hrn : r < n)
    {φ : AdelicGL n K → ℂ} (hφ : IsLeftRationalGLInvariant φ) (a : Gn r K)
    (g : AdelicGL n K) :
    columnWhittakerPeriod (r + 1) φ (columnRationalMover hrn a * g) =
      columnWhittakerPeriod (r + 1) φ g :=
  columnWhittakerPeriod_left_leading_mirabolic r (Nat.succ_le_of_lt hrn)
    (Whittaker.mirabolicLevi r K a) hφ g

/-- Pairing with the rational last row agrees with the last coordinate
of the matrix-vector action over the actual Adele ring. -/
theorem vecChar_neg_eq_mover_last (hr : 1 ≤ r) (A : Gn r K)
    (a : Fin r → K) (hA : ∀ k, A (columnLast r hr) k = a k) (x : Fin r → Adele K) :
    vecChar (Fin r) K (-a) x =
      Adele.psi (-((Gn.map (algebraMap K (Adele K)) A).val *ᵥ x) (columnLast r hr)) := by
  have hEntry (k : Fin r) : (Gn.map (algebraMap K (Adele K)) A).val (columnLast r hr) k =
      algebraMap K (Adele K) (a k) := by
    rw [← hA k]
    rfl
  have hmv : ((Gn.map (algebraMap K (Adele K)) A).val *ᵥ x) (columnLast r hr) =
      ∑ k, algebraMap K (Adele K) (a k) * x k := by
    simp only [Matrix.mulVec, dotProduct, hEntry]
  rw [hmv]
  change Adele.psi (∑ k, algebraMap K (Adele K) ((-a) k) * x k) = _
  simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

/-- The coefficient at a row equals the preceding partial Whittaker
period translated by any rational invertible matrix with that last row.
The same rational representative works simultaneously for every cusp
function. -/
theorem columnFourier_eq_mover (hrn : r < n) (hr : 1 ≤ r)
    {φ : AdelicGL n K → ℂ} (hcont : Continuous φ) (hφ : IsLeftRationalGLInvariant φ) (g : AdelicGL n K)
    (a : Fin r → K) (A : Gn r K) (hA : ∀ j, A (columnLast r hr) j = a j) :
    columnFourier hrn φ g a = columnWhittakerPeriod r φ (columnRationalMover hrn A * g) := by
  let p := singleColumn n r
  let d := columnRationalMover hrn A
  have hdRat : d ∈ (rationalGL n K).range := ⟨_, rfl⟩
  have hd (x : p.grp (Adele K)) : d * x.val * d⁻¹ ∈ p.grp (Adele K) := by
    obtain ⟨v, hv⟩ := (columnVectorHomeomorph (K := K) hrn).surjective x
    rw [← hv, columnVectorHomeomorph_apply, columnRationalMover_conj hrn A]
    exact (columnVector hrn _).property
  have hdi (x : p.grp (Adele K)) : d⁻¹ * x.val * d ∈ p.grp (Adele K) := by
    obtain ⟨v, hv⟩ := (columnVectorHomeomorph (K := K) hrn).surjective x
    rw [← hv, columnVectorHomeomorph_apply,
      show d⁻¹ = columnRationalMover hrn A⁻¹ from (columnRationalMover_inv hrn A).symm]
    rw [show d = (columnRationalMover hrn A⁻¹)⁻¹ by rw [columnRationalMover_inv, inv_inv]]
    rw [columnRationalMover_conj hrn A⁻¹]
    exact (columnVector hrn _).property
  let e := radicalConjugation p d hd hdi
  let F := fun x : p.grp (Adele K) =>
    columnWhittakerPeriod (r + 1) φ (x.val * (d * g)) * ((singleColumnPhase n r K x)⁻¹ : ℂˣ).val
  have hRat (z : PatternUnipotent.rationalSubgroup p K) (x : p.grp (Adele K)) :
      F (z.val * x) = F x := by
    obtain ⟨u, hu⟩ := (columnVectorHomeomorph (K := K) hrn).surjective z.val
    obtain ⟨v, hv⟩ := (columnVectorHomeomorph (K := K) hrn).surjective x
    rw [columnVectorHomeomorph_apply] at hu hv
    have hz : u ∈ (principalVec (Fin r) K) := (columnVector_rational_iff hrn u).mp (hu ▸ z.property)
    have hψ : singleColumnPhase n r K z.val = 1 :=
      radicalGenericCharacter_rational p _ z.val z.property
    change columnWhittakerPeriod (r + 1) φ ((z.val.val * x.val) * (d * g)) *
      ((singleColumnPhase n r K (z.val * x))⁻¹ : ℂˣ).val = F x
    rw [map_mul, hψ, one_mul, ← hu, ← hv]
    rw [← Subgroup.coe_mul, ← columnVector_add hrn u v]
    change columnSlice hrn φ (d * g) (u + v) * _ = columnSlice hrn φ (d * g) v * _
    have hp := columnSlice_periodic hrn hφ (d * g) (⟨u, hz⟩ : (principalVec (Fin r) K)) v
    change columnSlice hrn φ (d * g) (u + v) = columnSlice hrn φ (d * g) v at hp
    rw [hp]
  have hphase (x : Fin r → Adele K) :
      ((singleColumnPhase n r K (e (columnVector hrn x)))⁻¹ : ℂˣ).val = vecChar (Fin r) K (-a) x := by
    let y := (Gn.map (algebraMap K (Adele K)) A).val *ᵥ x
    have he : e (columnVector hrn x) = columnVector hrn y :=
      Subtype.ext (columnRationalMover_conj hrn A x)
    rw [he, singleColumnPhase_columnVector_eq_psi hrn hr]
    exact (vecChar_neg_eq_mover_last hr A a hA x).symm
  rw [columnWhittakerPeriod_eq_weighted_column r hcont hφ]
  change columnFourier hrn φ g a = ∫ u in PatternUnipotent.fundamentalDomain p K,
    F u ∂PatternUnipotent.adelicHaar p K
  rw [← setIntegral_radicalAutomorphism p e (radicalConjugation_rational p d hd hdi hdRat) F hRat]
  change columnFourier hrn φ g a = ∫ u in PatternUnipotent.domainOfSet p (exists_compact_exact_adele_domain K).choose,
    F (e u) ∂PatternUnipotent.adelicHaar p K
  rw [setIntegral_columnVector hrn]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change columnSlice hrn φ g x * vecChar (Fin r) K (-a) x =
    columnWhittakerPeriod (r + 1) φ ((e (columnVector hrn x)).val * (d * g)) *
      ((singleColumnPhase n r K (e (columnVector hrn x)))⁻¹ : ℂˣ).val
  rw [hphase]
  change columnWhittakerPeriod (r + 1) φ ((columnVector hrn x).val * g) * _ =
    columnWhittakerPeriod (r + 1) φ ((d * (columnVector hrn x).val * d⁻¹) * (d * g)) * _
  have he : (d * (columnVector hrn x).val * d⁻¹) * (d * g) =
      d * ((columnVector hrn x).val * g) := by group
  rw [he, columnWhittakerPeriod_left_mover hrn hφ A]


/-- Every nonzero Fourier coefficient arises from a rational mirabolic
translate of the preceding partial Whittaker period. -/
theorem columnFourier_nonzero (hrn : r < n) (hr : 1 ≤ r)
    {φ : AdelicGL n K → ℂ} (hφ : IsCuspidalAutomorphicFunction φ) (g : AdelicGL n K)
    (a : Fin r → K) (ha : a ≠ 0) :
    ∃ d : mirabolicSubgroup n (Adele K),
      columnFourier hrn φ g a = columnWhittakerPeriod r φ (d.val * g) := by
  have hpiv : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨j, hj⟩ := hpiv
  obtain ⟨A, hA⟩ := integral_row_completion_of_unit_pivot (columnLast r hr) j a
    (isUnit_iff_ne_zero.mpr hj)
  exact ⟨⟨columnRationalMover hrn A,columnRationalMover_mem_mirabolic hrn A⟩,
    columnFourier_eq_mover hrn hr hφ.continuous hφ.left_invariant g a A hA⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
