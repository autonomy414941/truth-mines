/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.GeneralLinear.LeadingBlock
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.RationalRadicalSymmetry
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.ColumnVector
import Mathlib.Tactic.Group

/-!
# Rational leading-mirabolic invariance of a partial Whittaker period

Both conjugation and its phase are computed in the actual matrix group.
The leading mirabolic condition fixes exactly the cross-block simple root.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open Matrix _root_.MeasureTheory NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {m n : ℕ} {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [NumberField K]

/-- Cross-block coordinates of the actual parabolic radical. -/
def radicalCrossBlock (h : m ≤ n) (u : (afterColumns n m).grp R) :
    Matrix (Fin m) (Fin (n - m)) R :=
  u.val.val.submatrix (Fin.castLE h) (tailIndex h)

/-- Lower-right block of the actual parabolic radical. -/
def radicalTailBlock (h : m ≤ n) (u : (afterColumns n m).grp R) :
    Matrix (Fin (n - m)) (Fin (n - m)) R :=
  u.val.val.submatrix (tailIndex h) (tailIndex h)

theorem leading_head_ne_tail (h : m ≤ n) (i : Fin m) (j : Fin (n - m)) :
    Fin.castLE h i ≠ tailIndex h j := by
  intro he
  have hv : i.val = m + j.val := congrArg Fin.val he
  exact (not_lt_of_ge (by omega)) i.isLt

/-- The defining root pattern is the actual upper block matrix with the
identity in its leading square. -/
theorem radical_matrix_eq_upperBlocks (h : m ≤ n) (u : (afterColumns n m).grp R) :
    u.val.val = upperBlocks h 1 (radicalCrossBlock h u) (radicalTailBlock h u) := by
  apply Matrix.ext
  intro i j
  rcases leadingBlockIndex_cases h i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [upperBlocks_apply_head_head]
    have hn : ¬ (afterColumns n m).lt (Fin.castLE h i) (Fin.castLE h j) :=
      fun hj => (not_le_of_gt j.isLt) ((afterColumns_lt m _ _).mp hj).2
    rw [u.property hn]
    have he : Fin.castLE h i = Fin.castLE h j ↔ i = j := by
      constructor
      · intro hh
        exact Fin.ext (congrArg (fun k : Fin n => k.val) hh)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, he]
  · rw [upperBlocks_apply_head_tail]
    rfl
  · rw [upperBlocks_apply_tail_head]
    have hn : ¬ (afterColumns n m).lt (tailIndex h i) (Fin.castLE h j) :=
      fun hj => (not_le_of_gt j.isLt) ((afterColumns_lt m _ _).mp hj).2
    rw [u.property hn, Matrix.one_apply_ne (leading_head_ne_tail h j i).symm]
  · rw [upperBlocks_apply_tail_tail]
    rfl

theorem leadingBlock_conj_radical_matrix (h : m ≤ n) (a : Gn m R)
    (u : (afterColumns n m).grp R) :
    (leadingBlockGL h a * u.val * (leadingBlockGL h a)⁻¹).val =
      upperBlocks h 1 (a.val * radicalCrossBlock h u) (radicalTailBlock h u) := by
  change (leadingBlockGL h a).val * u.val.val * ((leadingBlockGL h a)⁻¹).val = _
  conv_lhs => rw [radical_matrix_eq_upperBlocks h u]
  exact leadingBlockGL_conj_upperBlocks h a _ _

theorem leadingBlock_conj_radical_mem (h : m ≤ n) (a : Gn m R) (u : (afterColumns n m).grp R) :
    leadingBlockGL h a * u.val * (leadingBlockGL h a)⁻¹ ∈ (afterColumns n m).grp R := by
  intro i j hij
  rw [leadingBlock_conj_radical_matrix]
  rcases leadingBlockIndex_cases h i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases leadingBlockIndex_cases h j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [upperBlocks_apply_head_head]
    have he : Fin.castLE h i = Fin.castLE h j ↔ i = j := by
      constructor
      · intro hh
        exact Fin.ext (congrArg (fun k : Fin n => k.val) hh)
      · rintro rfl
        rfl
    simp only [Matrix.one_apply, he]
  · exact (hij ((afterColumns_lt m _ _).mpr
      ⟨by change i.val < m + j.val; omega, by change m ≤ m + j.val; omega⟩)).elim
  · rw [upperBlocks_apply_tail_head, Matrix.one_apply_ne (leading_head_ne_tail h j i).symm]
  · rw [upperBlocks_apply_tail_tail]
    exact u.property hij

/-- The boundary simple-root entry and all later simple-root coordinates
are fixed by head conjugation by the actual leading mirabolic. -/
theorem mirabolic_conj_radical_simpleRootSum (r : ℕ) (h : r + 1 ≤ n)
    (a : mirabolicSubgroup (r + 1) R) (u : (afterColumns n (r + 1)).grp R) :
    globalSimpleRootSum
      (Subgroup.inclusion (afterColumns_le_full (r + 1) R)
        ⟨_, leadingBlock_conj_radical_mem h a.val u⟩) =
      globalSimpleRootSum (Subgroup.inclusion (afterColumns_le_full (r + 1) R) u) := by
  unfold globalSimpleRootSum
  apply Finset.sum_congr rfl
  intro i _
  let row : Fin n := ⟨i.val, by omega⟩
  let col : Fin n := ⟨i.val + 1, by omega⟩
  change (leadingBlockGL h a.val * u.val * (leadingBlockGL h a.val)⁻¹).val row col = u.val.val row col
  rw [leadingBlock_conj_radical_matrix]
  conv_rhs => rw [radical_matrix_eq_upperBlocks h u]
  rcases leadingBlockIndex_cases h row with ⟨row', hrow'⟩ | ⟨row', hrow'⟩ <;>
    rcases leadingBlockIndex_cases h col with ⟨col', hcol'⟩ | ⟨col', hcol'⟩ <;>
    rw [← hrow', ← hcol']
  · simp only [upperBlocks_apply_head_head]
  · simp only [upperBlocks_apply_head_tail]
    have hi : row' = Fin.last r := by
      have hrow : row'.val = i.val := congrArg Fin.val hrow'
      have hcol : r + 1 + col'.val = i.val + 1 := congrArg Fin.val hcol'
      apply Fin.ext
      change row'.val = r
      omega
    rw [hi, Matrix.mul_apply]
    have hlast := ((mem_mirabolicSubgroup_succ a.val).mp a.property)
    simp_rw [hlast, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    simp
  · simp only [upperBlocks_apply_tail_head]
  · simp only [upperBlocks_apply_tail_tail]

/-- Scalar extension carries the actual mirabolic into the actual
mirabolic. -/
def mirabolicMap {S : Type*} [CommRing S] (r : ℕ) (f : R →+* S)
    (a : mirabolicSubgroup (r + 1) R) : mirabolicSubgroup (r + 1) S :=
  ⟨Gn.map f a.val, by
    rw [mem_mirabolicSubgroup_succ]
    intro j
    change f (a.val (Fin.last r) j) = _
    rw [((mem_mirabolicSubgroup_succ a.val).mp a.property) j]
    by_cases h : Fin.last r = j <;> simp [Matrix.one_apply, h]⟩

/-- Partial Whittaker periods are left invariant by the leading rational
mirabolic corresponding to the gap to their first retained column. -/
theorem columnWhittakerPeriod_left_leading_mirabolic (r : ℕ) (h : r + 1 ≤ n)
    (a : mirabolicSubgroup (r + 1) K) {φ : AdelicGL n K → ℂ}
    (hφ : IsLeftRationalGLInvariant φ) (g : AdelicGL n K) :
    columnWhittakerPeriod (r + 1) φ (rationalGL n K (leadingBlockGL h a.val) * g) =
      columnWhittakerPeriod (r + 1) φ g := by
  let p := afterColumns n (r + 1)
  let aA := mirabolicMap r (algebraMap K (Adele K)) a
  let d := leadingBlockGL h aA.val
  have hd_eq : rationalGL n K (leadingBlockGL h a.val) = d :=
    (leadingBlockGL_map h (algebraMap K (Adele K)) a.val).symm
  have hdRat : d ∈ (rationalGL n K).range := ⟨_, hd_eq⟩
  have hr_d (x : AdelicGL n K) : φ (d * x) = φ x := by rw [← hd_eq, hφ]
  have hd (u : p.grp (Adele K)) : d * u.val * d⁻¹ ∈ p.grp (Adele K) :=
    leadingBlock_conj_radical_mem h aA.val u
  have hdi (u : p.grp (Adele K)) : d⁻¹ * u.val * d ∈ p.grp (Adele K) := by
    have hx := leadingBlock_conj_radical_mem h (aA⁻¹).val u
    change leadingBlockGL h aA.val⁻¹ * u.val * (leadingBlockGL h aA.val⁻¹)⁻¹ ∈
      p.grp (Adele K) at hx
    simpa only [map_inv, inv_inv] using hx
  let E := radicalConjugation p d hd hdi
  let e := E.symm
  have he (x : p.grp (Adele K)) :
      e x ∈ PatternUnipotent.rationalSubgroup p K ↔ x ∈ PatternUnipotent.rationalSubgroup p K := by
    have hr := (radicalConjugation_rational p d hd hdi hdRat (e x)).symm
    change e x ∈ PatternUnipotent.rationalSubgroup p K ↔
      E (E.symm x) ∈ PatternUnipotent.rationalSubgroup p K at hr
    simpa only [E.apply_symm_apply] using hr
  let χ := afterColumnsPhase n (r + 1) K
  have hxPhase (x : p.grp (Adele K)) : χ (E x) = χ x := by
    apply Units.ext
    exact congrArg (fun z : Adele K => Adele.psi z) (mirabolic_conj_radical_simpleRootSum r h aA x)
  have hxPhaseInv (x : p.grp (Adele K)) : χ (e x) = χ x := by
    have hs := hxPhase (e x)
    change χ (E (E.symm x)) = χ (e x) at hs
    exact (by rw [E.apply_symm_apply] at hs; exact hs.symm)
  let f := fun u : p.grp (Adele K) => φ (u.val * g) * ((χ u)⁻¹ : ℂˣ).val
  have hfr (z : PatternUnipotent.rationalSubgroup p K) (u : p.grp (Adele K)) :
      f (z.val * u) = f u := by
    obtain ⟨q, hq⟩ := (mem_patternRational_iff_ambient_rational p z.val).mp z.property
    change φ ((z.val.val * u.val) * g) * ((χ (z.val * u))⁻¹ : ℂˣ).val = _
    have hχZ : χ z.val = 1 := radicalGenericCharacter_rational _ _ _ z.property
    rw [mul_assoc, ← hq, hφ, map_mul, hχZ, one_mul]
  rw [hd_eq]
  change (∫ u in PatternUnipotent.fundamentalDomain p K,
      φ (u.val * (d * g)) * ((χ u)⁻¹ : ℂˣ).val ∂PatternUnipotent.adelicHaar p K) =
    (∫ u in PatternUnipotent.fundamentalDomain p K, f u ∂PatternUnipotent.adelicHaar p K)
  rw [← setIntegral_radicalAutomorphism p e he f hfr]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  change φ (x.val * (d * g)) * ((χ x)⁻¹ : ℂˣ).val =
    φ ((e x).val * g) * ((χ (e x))⁻¹ : ℂˣ).val
  rw [hxPhaseInv]
  congr 1
  calc
    φ (x.val * (d * g)) = φ (d * ((d⁻¹ * x.val * d) * g)) := congrArg φ (by group)
    _ = φ ((d⁻¹ * x.val * d) * g) := hr_d _
    _ = φ ((e x).val * g) := rfl

end TruthMines.Core.NumberTheory.Automorphic.Global
