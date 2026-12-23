/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WeilQuotient
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries

/-!
# Integral Iwasawa orbits in the genuine left unipotent quotient

Use the existing Borel–hyperspecial factorization and its integral overlap,
and keep the standard upper unitriangular subgroup and compact-open
quotient from Weil integration.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix Set NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

local notation "F[" v "]" => Place.Completion (Place.fin v)
local notation "G[" v "]" => FinitePlaceGL n v
local notation "B[" v "]" => finitePlaceBorel n v
local notation "K[" v "]" => finitePlaceIntegralSubgroup n v
local notation "N[" v "]" => Gn.N n F[v]
/-- The diagonal section of the integer valuative torus coordinates. -/
def iwasawaDiagonal (v : FinPlace F) (ell : Fin n → ℤ) : G[v] :=
  Gn.diag (fun i => v.uniformizer ^ ell i)

local notation "a[" v ", " ell "]" => iwasawaDiagonal v ell

private theorem diagonalInBorel_integral (v : FinPlace F) (t : Fin n → F[v]ˣ)
    (ht : ∀ i, v.ord (t i) = 0) : (diagonalInBorel t).val ∈ K[v] := by
  rw [finitePlaceIntegralSubgroup, integralSubgroup_eq_matrix_units, Submonoid.mem_units_iff]
  have hp (i : Fin n) := ((Place.fin v).mem_subgroup_subring (t i)).mp
    ((Place.mem_subgroup_fin v _).mpr ((v.ord_eq_zero_iff _).mp (ht i)))
  constructor
  · intro i j
    change (Matrix.diagonal (fun k => (t k : F[v]))) i j ∈ (Place.fin v).subring
    by_cases h : i = j
    · subst j
      simpa using (hp i).1
    · simpa only [Matrix.diagonal_apply_ne _ h] using (Place.fin v).subring.zero_mem
  · intro i j
    change (Matrix.diagonal (fun k => ((t k)⁻¹ : F[v]ˣ).val)) i j ∈ (Place.fin v).subring
    by_cases h : i = j
    · subst j
      simpa using (hp i).2
    · simpa only [Matrix.diagonal_apply_ne _ h] using (Place.fin v).subring.zero_mem

private theorem diagonalInBorel_mul_here {L : Type*} [Field L] (a b : Fin n → Lˣ) :
    diagonalInBorel (a * b) = diagonalInBorel a * diagonalInBorel b := by
  apply Subtype.ext
  simp [diagonalInBorel, map_mul]

private theorem val_diagonalInBorel_eq_diag {L : Type*} [Field L] (d : Fin n → Lˣ) :
    (diagonalInBorel d).val = Gn.diag d := by
  apply Units.ext
  rfl

private theorem mem_upperUnipotent_of_diagonal_one (v : FinPlace F) (b : B[v])
    (hb : upperBorelDiagonal n b = 1) : b.val ∈ N[v] := by
  apply (Gn.mem_N b.val).mpr
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | heq
  · rw [Matrix.one_apply_ne hlt.ne']
    exact b.property.1 hlt
  · subst j
    have h := congrArg (fun z : F[v]ˣ => (z : F[v])) (congrFun hb i)
    simpa only [upperBorelDiagonal_val, Pi.one_apply, Units.val_one, Matrix.one_apply_eq] using h

private theorem unipotent_mem_borel (v : FinPlace F) (u : N[v]) : u.val ∈ B[v] := by
  apply mem_upperBorel_of_triangular
  intro i j hij
  have he := (Gn.mem_N u.val).mp u.property hij.le
  change u.val i j = (1 : Matrix (Fin n) (Fin n) F[v]) i j at he
  change j < i at hij
  exact he.trans (Matrix.one_apply_ne hij.ne')

private theorem unipotent_borel_diagonal_one (v : FinPlace F) (u : N[v]) :
    upperBorelDiagonal n (⟨u.val, unipotent_mem_borel v u⟩ : B[v]) = 1 := by
  funext i
  apply Units.ext
  simpa only [upperBorelDiagonal_val, Pi.one_apply, Units.val_one, Matrix.one_apply_eq] using
    (Gn.mem_N u.val).mp u.property (le_refl i)

/-- Every local matrix has an Iwasawa expression with integer diagonal
exponents, with no dominance constraint on those exponents. -/
theorem exists_unipotent_diagonal_hyperspecial (v : FinPlace F) (g : G[v]) :
    ∃ (u : N[v]) (ell : Fin n → ℤ) (k : K[v]),
      g = u.val * a[v, ell] * k.val := by
  let bk := borelIntegralFactor v g
  let b := bk.val.1
  let a := upperBorelDiagonal n b
  let ell (i : Fin n) := v.ord (a i)
  let t (i : Fin n) := v.uniformizer ^ (-ell i) * a i
  let aB : B[v] := diagonalInBorel (fun i => v.uniformizer ^ ell i)
  let uB := b * (diagonalInBorel a)⁻¹
  have ht (i : Fin n) : v.ord (t i) = 0 := by
    simp only [t, ell, FinPlace.ord_mul, v.ord_zpow, v.ord_uniformizer, mul_one, neg_add_cancel]
  have hd : aB * diagonalInBorel t = diagonalInBorel a := by
    unfold aB
    rw [← diagonalInBorel_mul_here]
    congr 1
    funext i
    change v.uniformizer ^ ell i * (v.uniformizer ^ (-ell i) * a i) = a i
    rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  let u : N[v] := ⟨uB.val, mem_upperUnipotent_of_diagonal_one v uB (by simp [uB, a])⟩
  let k : K[v] := ⟨(diagonalInBorel t).val * bk.val.2.val,
    (K[v]).mul_mem (diagonalInBorel_integral v t ht) bk.val.2.property⟩
  refine ⟨u, ell, k, ?_⟩
  change g = (b.val * (diagonalInBorel a).val⁻¹) * a[v, ell] *
    ((diagonalInBorel t).val * bk.val.2.val)
  rw [iwasawaDiagonal, ← val_diagonalInBorel_eq_diag]
  calc
    g = b.val * bk.val.2.val := bk.property
    _ = (b.val * (diagonalInBorel a).val⁻¹) * (diagonalInBorel a).val * bk.val.2.val := by group
    _ = _ := by rw [← hd]; simp only [Subgroup.coe_mul, mul_assoc, aB]

/-- The diagonal exponent recovered from the Borel coordinate is unchanged
by any choice of the compact factor. -/
theorem diagonalOrder_eq_of_hyperspecial_eq (v : FinPlace F) {b b' : B[v]} {k k' : K[v]}
    (h : b.val * k.val = b'.val * k'.val) (i : Fin n) :
    v.ord (upperBorelDiagonal n b i) = v.ord (upperBorelDiagonal n b' i) := by
  have ho := diagonalOrder_eq_zero_of_integral v (b'⁻¹ * b)
    (borelIntegralOverlap_mem v h) i
  simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, v.ord_mul, v.ord_inv] at ho
  omega

/-- Uniqueness of the integer exponent in the actual unipotent–diagonal–
hyperspecial factorization. -/
theorem iwasawa_exponent_unique (v : FinPlace F) (u u' : N[v])
    (ell ell' : Fin n → ℤ) (k k' : K[v])
    (h : u.val * a[v, ell] * k.val = u'.val * a[v, ell'] * k'.val) :
    ell = ell' := by
  let ub : B[v] := ⟨u.val, unipotent_mem_borel v u⟩
  let ub' : B[v] := ⟨u'.val, unipotent_mem_borel v u'⟩
  let ab : B[v] := diagonalInBorel (fun i => v.uniformizer ^ ell i)
  let ab' : B[v] := diagonalInBorel (fun i => v.uniformizer ^ ell' i)
  have hh : (ub * ab).val * k.val = (ub' * ab').val * k'.val := by
    simpa only [Subgroup.coe_mul, ub, ub', ab, ab', val_diagonalInBorel_eq_diag, iwasawaDiagonal] using h
  funext i
  simpa only [map_mul, ub, ub', ab, ab', unipotent_borel_diagonal_one,
    upperBorelDiagonal_diagonalInBorel, one_mul, v.ord_zpow, v.ord_uniformizer, mul_one] using
    diagonalOrder_eq_of_hyperspecial_eq v hh i

/-- The genuine compact-open orbit of an integer Iwasawa diagonal in N\G. -/
def iwasawaQuotientOrbit (v : FinPlace F) (ell : Fin n → ℤ) :
    Set (LeftUnipotentQuotient n v) :=
  leftUnipotentProjection v '' compactSlice K[v] a[v, ell]

theorem mem_iwasawaQuotientOrbit_iff (v : FinPlace F) (ell : Fin n → ℤ)
    (q : LeftUnipotentQuotient n v) :
    q ∈ iwasawaQuotientOrbit v ell ↔
      ∃ k : K[v], leftUnipotentProjection v (a[v, ell] * k.val) = q := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    let k : K[v] := ⟨a[v, ell]⁻¹ * g, hg⟩
    exact ⟨k, by simp [k]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨_, ?_, rfl⟩
    change a[v, ell]⁻¹ * (a[v, ell] * k.val) ∈ K[v]
    rw [← mul_assoc, inv_mul_cancel, one_mul]
    exact k.property

/-- The integer-weight hyperspecial orbits in the actual left quotient
are pairwise disjoint and cover the whole quotient. -/
theorem iwasawaQuotientOrbit_partition (v : FinPlace F) :
    Pairwise (fun ell ell' : Fin n → ℤ =>
      Disjoint (iwasawaQuotientOrbit v ell) (iwasawaQuotientOrbit v ell')) ∧
      (⋃ ell, iwasawaQuotientOrbit (n := n) v ell) = Set.univ := by
  constructor
  · intro ell ell' hne
    apply Set.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨k, hk⟩ := (mem_iwasawaQuotientOrbit_iff v ell q).mp hq
    obtain ⟨k', hk'⟩ := (mem_iwasawaQuotientOrbit_iff v ell' q).mp hq'
    obtain ⟨u, hu⟩ := (inverseCoset_eq_iff N[v] (a[v, ell] * k.val)
      (a[v, ell'] * k'.val)).mp (hk.trans hk'.symm)
    apply hne
    apply iwasawa_exponent_unique v u 1 ell ell' k k'
    simpa only [Subgroup.coe_one, one_mul, mul_assoc] using hu.symm
  · ext q
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      obtain ⟨g, rfl⟩ := inverseCoset_surj (N[v]) q
      obtain ⟨u, ell, k, hg⟩ := exists_unipotent_diagonal_hyperspecial v g
      refine Set.mem_iUnion.mpr ⟨ell, (mem_iwasawaQuotientOrbit_iff _ _ _).mpr ⟨k, ?_⟩⟩
      change inverseCoset N[v] (a[v, ell] * k.val) = inverseCoset N[v] g
      rw [hg, mul_assoc, inverseCoset_subgroup_mul]

theorem isOpen_iwasawaQuotientOrbit (v : FinPlace F) (ell : Fin n → ℤ) :
    IsOpen (iwasawaQuotientOrbit v ell) :=
  isOpenMap_inverseCoset N[v] _ (isOpen_compactSlice _ (finitePlaceIntegralSubgroup_isOpen n v))

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
