module

public import TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs
public import TruthMines.Results.FanSubfieldObstruction.HeightDiagonal
public import TruthMines.Results.FanSubfieldObstruction.NrcHeightInterpolation
public import TruthMines.Results.FanSubfieldObstruction.NrcSecantReciprocal

/-! An external quartic point lies outside every span of four rational quartic points. -/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

variable {K : Type*} [Field K]

private def num (p : Fin 10) : F9 :=
  if h : p.val < 9 then node ⟨p.val,h⟩ else 1
private def den (p : Fin 10) : F9 := if p.val < 9 then 1 else 0

private theorem homogeneous_base : ∀ (p : Fin 10) (j : Fin 5),
    base p j = homMomentVec 5 (num p) (den p) j := by
  intro p j
  by_cases hp : p.val < 9
  · simp only [base, num, den, homMomentVec, hp, ↓reduceDIte, ↓reduceIte, one_pow, mul_one]
    fin_cases j <;> simp [pow_zero, pow_one, sq]
  · simp only [base, num, den, homMomentVec, hp, ↓reduceDIte, ↓reduceIte, one_pow, one_mul]
    fin_cases j <;> simp

private theorem distinct_base : ∀ p q : Fin 10, p ≠ q →
    num p * den q - num q * den p ≠ 0 := by
  intro p q hpq
  by_cases hp : p.val < 9 <;> by_cases hq : q.val < 9
  · simp only [num, den, hp, hq, ↓reduceDIte, ↓reduceIte, mul_one]
    apply sub_ne_zero.mpr
    intro he
    rw [node, fin9ToF9_eq_f9OfNat, fin9ToF9_eq_f9OfNat, f9OfNat_eq_iff,
      Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] at he
    exact hpq (Fin.ext he)
  · simp [num, den, hp, hq]
  · simp [num, den, hp, hq]
  · exact absurd (Fin.ext (by omega)) hpq

private theorem quartic_det_ne (φ : F9 →+* K) (b : K) (hb : ∀ s, b ≠ φ s)
    (f : Fin 4 → Fin 10) (hf : Function.Injective f) :
    (Matrix.of (Fin.cons (homMomentVec 5 b 1) (fun i j => φ (base (f i) j)))).det ≠ 0 := by
  let u : Fin 5 → K := Fin.cons b (fun i => φ (num (f i)))
  let w : Fin 5 → K := Fin.cons (1 : K) (fun i => φ (den (f i)))
  have hmat : Matrix.of (Fin.cons (homMomentVec 5 b 1) (fun i j => φ (base (f i) j))) =
      Matrix.of (fun i => homMomentVec 5 (u i) (w i)) := by
    apply Matrix.ext; intro i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [u,w,homogeneous_base,homMomentVec]
  have hc (p : Fin 10) : b * φ (den p) - φ (num p) ≠ 0 := by
    by_cases he : p.val < 9
    · simpa [num,den,he] using sub_ne_zero.mpr (hb (node ⟨p.val,he⟩))
    · simp [num,den,he]
  have hd : ∀ i j, i ≠ j → u i * w j - u j * w i ≠ 0 := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (hij rfl)
      | succ j => simpa [u,w] using hc (f j)
    | succ i =>
      cases j using Fin.cases with
      | zero => simpa [u,w,ne_comm] using (sub_ne_zero.mpr (sub_ne_zero.mp (hc (f i))).symm)
      | succ j =>
        simpa only [u,w,Fin.cons_succ,map_sub,map_mul] using
          (map_ne_zero φ).mpr (distinct_base (f i) (f j) (hf.ne (fun e => hij (congrArg Fin.succ e))))
  rw [hmat,det_homMomentVec u w hd]
  exact prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    hd j i (ne_of_gt (mem_Ioi.mp hj))

/-- Every external quartic evaluation works simultaneously on all four-faces and every height. -/
theorem external_quartic_transverse (φ : F9 →+* K) (h : Fin 10 → K) (b : K)
    (hb : ∀ s, b ≠ φ s) :
    TransverseAt (normalLift φ h) 0 (Fin.cons 0 (homMomentVec 5 b 1)) := by
  intro S hs hz
  let idx := S.orderEmbOfFin hs
  have hn (i : Fin 4) : idx i ≠ 0 := fun e => hz (e ▸ S.orderEmbOfFin_mem hs i)
  let f (i : Fin 4) := (idx i).pred (hn i)
  have hfs (i : Fin 4) : (f i).succ = idx i := Fin.succ_pred _ _
  have hf : Function.Injective f := by
    intro i j he
    apply idx.injective
    rw [← hfs i,← hfs j,he]
  let A := Matrix.of (Fin.cons (normalLift φ h 0) (Fin.cons (Fin.cons 0 (homMomentVec 5 b 1))
    (fun j : Fin 4 => normalLift φ h (idx j))))
  change A.det ≠ 0
  have hm : A.submatrix Fin.succ Fin.succ =
      Matrix.of (Fin.cons (homMomentVec 5 b 1) (fun i j => φ (base (f i) j))) := by
    apply Matrix.ext; intro i j
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [A, ← hfs i,normalLift]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, hm]
  simpa [A,normalLift] using quartic_det_ne φ b hb f hf

/-- The value at an external argument of the quartic interpolated from one five-set. -/
noncomputable def quarticInterpolantAt (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) (b : K) : K :=
  ∑ i : Fin 5, vecMul (homMomentVec 5 b 1) ((minor d).map φ)⁻¹ i * h (label d i)

/-- The common diagonal is the negative interpolated quartic. This identity holds
at rational arguments and for inadmissible heights as well. -/
theorem heightDiagonal_eq_interpolant (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) (b : K) :
    heightDiagonal (normalLift φ h) 0 (Fin.cons 0 (homMomentVec 5 b 1)) (row d).val =
      -quarticInterpolantAt φ h d b := by
  let B := (minor d).map φ
  let A := heightBasis φ h d
  let w : Fin 6 → K := Fin.cons 0 (homMomentVec 5 b 1)
  let L := vecMul (homMomentVec 5 b 1) B⁻¹
  let c : Fin 6 → K := Fin.cons (-quarticInterpolantAt φ h d b) L
  have hB : B.det ≠ 0 := (RingHom.map_det φ (minor d)) ▸
    (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (inverse_ok d))
  have hL : vecMul L B = homMomentVec 5 b 1 := by
    rw [show L = _ from rfl,vecMul_vecMul,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),vecMul_one]
  have hv : (∑ k : Fin 6, c k • A k) = w := by
    funext j
    cases j using Fin.cases with
    | zero => simp [c,w,A,heightBasis,normalLift,L,B,quarticInterpolantAt,Fin.sum_univ_succ]
    | succ j =>
      have he := congrFun hL j
      change (∑ i : Fin 5, L i * φ (point (label d i) j)) = _ at he
      simpa [c,w,A,heightBasis,normalLift,Fin.sum_univ_succ,Finset.sum_apply,point_eq] using he
  have he : detRow (Function.update (normalLift φ h) 0 w) 0 (row d).val =
      (A.updateRow 0 w).det := by
    simp only [detRow,dite_eq_left (row d).property.1,Function.update_self]
    congr 1
    apply Matrix.ext; intro i j
    cases i using Fin.cases <;> simp [A,heightBasis,Matrix.updateRow,Function.update,ordered_label]
  unfold heightDiagonal
  change detRow (Function.update (normalLift φ h) 0 w) 0 (row d).val /
    detRow (normalLift φ h) 0 (row d).val = _
  rw [div_eq_iff (height_center_det_ne φ h d), he, height_center_eq, ← hv, det_updateRow_sum]
  rfl

/-- On the full quartic base, the mixed system is exactly two unsigned boundary equations,
one with a single weight per five-set. The same external parameter works for every face. -/
theorem normalLift_heightPencil_iff_diagonal (φ : F9 →+* K) (h : Fin 10 → K)
    (ha : IsArc (normalLift φ h)) (b : K) (hb : ∀ s, b ≠ φ s) (x : Finset (Fin 11) → K) :
    InHeightPencil (normalLift φ h) 0 pivot x ↔ ∀ S, S.card = 4 → 0 ∉ S →
      outsideBoundary 0 x S = 0 ∧ outsideBoundary 0
        (fun C => x C * heightDiagonal (normalLift φ h) 0 (Fin.cons 0 (homMomentVec 5 b 1)) C) S = 0 :=
  heightPencil_iff_diagonal ha 0 pivot pivot_ok (external_quartic_transverse φ h b hb) x

end TruthMines.FanSubfieldObstruction.NrcSecant
