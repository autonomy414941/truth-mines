module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Obstruction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projective coordinates for Chowdhury's matrix

An affine chart over the algebraic closure accommodates all projective
parameters, even when the subarc contains the entire rational parameter line.
A solution to a column-space equation persists under scalar extension. Raw
arc matrices also preserve coordinate-unit membership under projective changes
of point representatives.
-/

@[expose] public section

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

open Matrix Finset TruthMines.ArcMatrix
open scoped Matrix

variable {F : Type*} [Field F] {m b e : ℕ}

private theorem exists_chart [Infinite F] (x y : Fin m → F)
    (hm : 2 ≤ m) (hd : DistinctParameters x y) :
    ∃ s t : Fin m → F, (∀ i, s i ≠ 0) ∧ Function.Injective t ∧
      ∀ i j, x i * y j - x j * y i = s i * s j * (t i - t j) := by
  classical
  obtain ⟨z, hz⟩ := (Set.finite_range (fun i => -y i / x i)).exists_notMem
  let s := fun i => y i + z * x i
  let t := fun i => x i / s i
  have hs (i) : s i ≠ 0 := by
    intro h0
    by_cases hx : x i = 0
    · have hy : y i = 0 := by simpa [s, hx] using h0
      have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
      obtain ⟨j, hj⟩ := exists_ne i
      exact hd hj (by simp [hx, hy])
    · apply hz
      refine ⟨i, (eq_div_iff hx).mpr ?_ |>.symm⟩
      exact (eq_neg_of_add_eq_zero_left (show z * x i + y i = 0 by
        simpa [s, add_comm] using h0))
  have he (i j) : x i * y j - x j * y i = s i * s j * (t i - t j) := by
    dsimp only [t]
    field_simp [hs]
    dsimp [s]
    ring
  refine ⟨s, t, hs, ?_, he⟩
  intro i j hij
  by_contra hne
  exact hd hne (by rw [he, hij, sub_self, mul_zero])

/-- Mapping arc coordinates along a field homomorphism maps every Chowdhury entry. -/
theorem chowdhury_map {E : Type*} [Field E] (φ : F →+* E)
    (v : Matrix (Fin m) (Fin (b + 1)) F) :
    chowdhury (v.map φ) e = (chowdhury v e).map φ := by
  classical
  have hm (C : Row m b) (u : Fin m) : minor (v.map φ) C u = φ (minor v C u) :=
    (φ.map_det _).symm
  ext C d
  simp only [Matrix.map_apply, chowdhury]
  split_ifs
  · simp [hm]
  · simp

/-- Descent of a missing coordinate unit from a chart over the algebraic
closure to the original field of homogeneous point representatives. -/
theorem projective_missing_unit_of_chart (x y : Fin m → F) (hm : 2 ≤ m)
    (hd : DistinctParameters x y)
    (hchart : ∀ x y s t : Fin m → AlgebraicClosure F, DistinctParameters x y →
      (∀ i, s i ≠ 0) → (∀ i j, x i * y j - x j * y i = s i * s j * (t i - t j)) →
      Function.Injective t →
      ∃ C : Row m b, Pi.single C 1 ∉ Set.range
        (chowdhury (rectVandermonde x y (b + 1)) e).mulVec) :
    ∃ C : Row m b, Pi.single C 1 ∉ Set.range
      (chowdhury (rectVandermonde x y (b + 1)) e).mulVec := by
  classical
  let K := AlgebraicClosure F
  let φ := algebraMap F K
  let X := φ ∘ x
  let Y := φ ∘ y
  have hXY : DistinctParameters X Y := by
    intro i j hij
    simpa [X, Y, ← map_mul, ← map_sub] using φ.injective.ne (hd hij)
  obtain ⟨s, t, hs, ht, he⟩ := exists_chart X Y hm hXY
  obtain ⟨C, hC⟩ := hchart X Y s t hXY hs he ht
  refine ⟨C, ?_⟩
  rintro ⟨a, ha⟩
  apply hC
  refine ⟨φ ∘ a, ?_⟩
  have hV : rectVandermonde X Y (b + 1) = (rectVandermonde x y (b + 1)).map φ := by
    ext i j
    simp [X, Y, rectVandermonde_apply]
  rw [hV, chowdhury_map]
  ext D
  rw [← RingHom.map_mulVec, ha]
  by_cases h : D = C
  · subst D
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Projective change of ambient coordinates with an independent scaling of
each point representative. Points index the rows. -/
def changeRepresentatives {k : ℕ} (v : Matrix (Fin m) (Fin k) F)
    (T : Matrix (Fin k) (Fin k) F) (a : Fin m → F) : Matrix (Fin m) (Fin k) F :=
  .of fun i j => a i * (v * T) i j

private theorem minor_change (v : Matrix (Fin m) (Fin (b+1)) F)
    (T : Matrix (Fin (b+1)) (Fin (b+1)) F) (a : Fin m → F)
    (C : Row m b) (u : Fin m) :
    minor (changeRepresentatives v T a) C u =
      (a u * ∏ c ∈ C.val, a c) * (minor v C u * T.det) := by
  classical
  let f : Fin (b+1) → Fin m := Fin.cons u (C.val.orderEmbOfFin C.property)
  change (.of (fun i j => a (f i) * (v.submatrix f id * T) i j) :
    Matrix (Fin (b + 1)) (Fin (b + 1)) F).det = _
  rw [Matrix.det_mul_column, Matrix.det_mul, Fin.prod_univ_succ]
  simp only [f, Fin.cons_zero, Fin.cons_succ]
  congr 2
  conv_rhs => rw [← C.val.map_orderEmbOfFin_univ C.property, Finset.prod_map]
  rfl

private theorem chowdhury_change (v : Matrix (Fin m) (Fin (b+1)) F)
    (T : Matrix (Fin (b+1)) (Fin (b+1)) F) (a : Fin m → F)
    (C : Row m b) (d : Col m b e) :
    chowdhury (changeRepresentatives v T a) e C d =
      ((∏ i ∈ C.val, a i) ^ e) * (T.det ^ e * ∏ i ∈ d.val.1, a i) * chowdhury v e C d := by
  classical
  simp only [chowdhury]
  split_ifs
  · simp only [minor_change, Finset.prod_mul_distrib, Finset.prod_const, d.property.1]
    ring
  · simp

/-- Removing nonzero row factors and arbitrary column factors preserves any
coordinate unit already attained by the scaled matrix. -/
theorem unit_mem_of_scaled {I J : Type*} [Fintype J] [DecidableEq I]
    {M N : Matrix I J F} {r : I → F} {c : J → F}
    (hr : ∀ i, r i ≠ 0) (he : ∀ i j, N i j = r i * c j * M i j)
    {i₀ : I} (hn : Pi.single i₀ 1 ∈ Set.range N.mulVec) :
    Pi.single i₀ 1 ∈ Set.range M.mulVec := by
  classical
  obtain ⟨x, hx⟩ := hn
  refine ⟨fun j => c j * x j * r i₀, ?_⟩
  ext i
  let z := ∑ j, M i j * c j * x j
  have hz : r i * z = (Pi.single i₀ (1 : F) : I → F) i := by
    rw [← hx]
    simp only [z, Finset.mul_sum, Matrix.mulVec, dotProduct, he]
    exact Finset.sum_congr rfl fun j _ => by ring
  change ∑ j, M i j * (c j * x j * r i₀) = _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  change z * r i₀ = _
  obtain rfl | hn := eq_or_ne i i₀
  · exact (mul_comm ..).trans hz
  · rw [Pi.single_eq_of_ne hn] at hz ⊢
    rw [((mul_eq_zero.mp hz).resolve_left (hr i)), zero_mul]

/-- Coordinate-unit membership is independent of the basis of the ambient
space and of the nonzero representatives of projective points. -/
theorem coordinateUnit_change_iff (v : Matrix (Fin m) (Fin (b+1)) F)
    (T : Matrix (Fin (b+1)) (Fin (b+1)) F) (a : Fin m → F)
    (hT : T.det ≠ 0) (ha : ∀ i, a i ≠ 0) (C : Row m b) :
    Pi.single C 1 ∈ Set.range (chowdhury (changeRepresentatives v T a) e).mulVec ↔
      Pi.single C 1 ∈ Set.range (chowdhury v e).mulVec := by
  classical
  let r (D : Row m b) := (∏ i ∈ D.val, a i) ^ e
  let c (d : Col m b e) := T.det ^ e * ∏ i ∈ d.val.1, a i
  have hr (D) : r D ≠ 0 := pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => ha i)
  have hc (d) : c d ≠ 0 := mul_ne_zero (pow_ne_zero _ hT) (prod_ne_zero_iff.mpr fun i _ => ha i)
  have he (D d) : chowdhury (changeRepresentatives v T a) e D d = r D * c d * chowdhury v e D d :=
    chowdhury_change v T a D d
  constructor
  · exact unit_mem_of_scaled hr he
  · apply unit_mem_of_scaled (r := fun D => (r D)⁻¹) (c := fun d => (c d)⁻¹)
      (fun D => inv_ne_zero (hr D))
    intro D d
    rw [he]
    field_simp [hr, hc]

/-- Any choice of independent nonzero row scalings and an invertible ambient
change of basis preserves the rank of the raw arc matrix. -/
theorem rank_changeRepresentatives (v : Matrix (Fin m) (Fin (b+1)) F)
    (T : Matrix (Fin (b+1)) (Fin (b+1)) F) (a : Fin m → F)
    (hT : T.det ≠ 0) (ha : ∀ i, a i ≠ 0) :
    (chowdhury (changeRepresentatives v T a) e).rank = (chowdhury v e).rank := by
  classical
  let r (D : Row m b) := (∏ i ∈ D.val, a i) ^ e
  let c (d : Col m b e) := T.det ^ e * ∏ i ∈ d.val.1, a i
  have he : chowdhury (changeRepresentatives v T a) e =
      Matrix.diagonal r * chowdhury v e * Matrix.diagonal c := by
    ext D d
    rw [chowdhury_change, Matrix.mul_diagonal, Matrix.diagonal_mul]
    dsimp [c, r]
    ring
  have hr : (Matrix.diagonal r).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun D _ => pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => ha i)
  have hc : (Matrix.diagonal c).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun d _ => mul_ne_zero (pow_ne_zero _ hT)
      (prod_ne_zero_iff.mpr fun i _ => ha i)
  rw [he, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hc,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hr]

/-- Homogeneous representatives of distinct points on a normal rational curve,
allowing any invertible change of ambient coordinates. -/
def IsNormalRationalSubarc (v : Matrix (Fin m) (Fin (b+1)) F) : Prop :=
  ∃ x y : Fin m → F, DistinctParameters x y ∧
    ∃ (T : Matrix (Fin (b+1)) (Fin (b+1)) F) (a : Fin m → F),
      T.det ≠ 0 ∧ (∀ i, a i ≠ 0) ∧
        v = changeRepresentatives (rectVandermonde x y (b+1)) T a

/-- Rank deficiency above Fan's upper endpoint for arbitrary homogeneous
parameters, including a tuple that exhausts the projective parameter line. -/
theorem homogeneous_rank_deficient {p : ℕ} [Fact p.Prime] [CharP F p]
    (x y : Fin m → F) (hd : DistinctParameters x y) (hb : 1 ≤ b)
    (hgap : b+e+min (b-1) ((e+1)*(p-2)) < m) :
    (chowdhury (rectVandermonde x y (b+1)) e).rank < Fintype.card (Row m b) := by
  classical
  obtain ⟨C, hC⟩ := projective_missing_unit_of_chart (b := b) (e := e) x y
    (by omega) hd (fun _ _ _ _ h hs hc ht => chart_missing_unit h hs hc ht hb (by omega) hgap)
  refine lt_of_le_of_ne (Matrix.rank_le_card_height _) fun he => hC ?_
  exact (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he) (Pi.single C 1)

/-- The upper obstruction in Theorem C applies in every projective coordinate
system and for every choice of point representatives. -/
theorem nrc_rank_deficient {p : ℕ} [Fact p.Prime] [CharP F p]
    {v : Matrix (Fin m) (Fin (b+1)) F} (hv : IsNormalRationalSubarc v) (hb : 1 ≤ b)
    (hgap : b+e+min (b-1) ((e+1)*(p-2)) < m) :
    (chowdhury v e).rank < Fintype.card (Row m b) := by
  obtain ⟨x, y, hd, T, a, hT, ha, rfl⟩ := hv
  rw [rank_changeRepresentatives _ T a hT ha]
  exact homogeneous_rank_deficient x y hd hb hgap

end TruthMines.ChowdhuryArcMatrixRankSeparation
