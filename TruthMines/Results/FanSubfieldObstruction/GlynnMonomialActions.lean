module

public import TruthMines.Results.FanSubfieldObstruction.GlynnRationalLines

/-!
# Monomial symmetries of Glynn heights

A pair of row determinants is the determinant of a mixed Gram matrix.
Its summation over the five-set is independent of the order of the labels.
This makes relabeling exact on the degree-two Chowdhury equations.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- The mixed Gram determinant expresses a product of two Chowdhury row
determinants without choosing an orientation on the row set. -/
theorem detRow_pair_eq_gram {m r : ℕ} (v : Fin m → Fin (r+2) → K)
    (a b : Fin m) {C : Finset (Fin m)} (hC : C.card = r+1) :
    detRow v a C * detRow v b C =
      (Matrix.of (fun j k => v a j * v b k + ∑ i ∈ C, v i j * v i k)).det := by
  let A (u : Fin m) : Matrix (Fin (r+2)) (Fin (r+2)) K :=
    Matrix.of (Fin.cons (v u) (fun i => v (C.orderEmbOfFin hC i)))
  simp only [detRow, dite_eq_left hC]
  change (A a).det * (A b).det = _
  rw [← Matrix.det_transpose (A a), ← Matrix.det_mul]
  congr 1
  apply Matrix.ext
  intro j k
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  change v a j * v b k + _ = v a j * v b k + _
  congr 1
  refine (Fintype.sum_equiv (C.orderIsoOfFin hC).toEquiv _ (fun i => v i.val j * v i.val k)
    (fun _ => rfl)).trans ?_
  exact C.sum_attach (fun i => v i j * v i k)

private theorem relabel_kernel {m r : ℕ} (v : Fin m → Fin (r+2) → K)
    (σ : Equiv.Perm (Fin m)) {y} (hy : InChowdhuryLeftKernel v 2 y) :
    InChowdhuryLeftKernel (v ∘ σ) 2 (fun C => y (C.map σ.toEmbedding)) := by
  intro S U hS hU hd
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hU
  let σS := S.map σ.toEmbedding
  have hh := hy σS (({a,b} : Finset (Fin m)).map σ.toEmbedding)
    (by simpa [σS]) (by simp [hab]) ((disjoint_map _).mpr hd)
  have hmap : (univ \ S).map σ.toEmbedding = univ \ σS := by simp [map_sdiff, σS]
  rw [← hmap, sum_map] at hh
  convert hh using 1
  apply sum_congr rfl
  intro i hi
  let C := insert i S
  have hc : C.card = r+1 := by rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hS]
  simp only [map_insert, map_singleton, Equiv.coe_toEmbedding, prod_pair hab,
    prod_pair (σ.injective.ne hab)]
  change y (insert (σ i) σS) * _ = _
  congr 1
  have hmapC : C.map σ.toEmbedding = insert (σ i) σS := by simp [C,σS]
  rw [detRow_pair_eq_gram _ _ _ hc, ← hmapC,
    detRow_pair_eq_gram _ _ _ (by simpa using hc)]
  simp [sum_map]

/-- An arc with a nonzero degree-two Chowdhury left kernel on its row support. -/
def DegreeTwoDeficientArc {m r : ℕ} (v : Fin m → Fin (r+2) → K) : Prop :=
  IsArc v ∧ ∃ y, (∃ C, C.card = r+1 ∧ y C ≠ 0) ∧ InChowdhuryLeftKernel v 2 y

private theorem relabel_bad {m r : ℕ} (v : Fin m → Fin (r+2) → K) (σ : Equiv.Perm (Fin m))
    (h : DegreeTwoDeficientArc v) : DegreeTwoDeficientArc (v ∘ σ) := by
  obtain ⟨ha,y,⟨D,hD,hne⟩,hy⟩ := h
  refine ⟨fun f hf => ha (σ ∘ f) (σ.injective.comp hf), _, ⟨D.map σ.symm.toEmbedding,
    by simpa, ?_⟩, relabel_kernel v σ hy⟩
  have hem : (D.map σ.symm.toEmbedding).map σ.toEmbedding = D := by
    ext x
    simp
  simpa only [hem] using hne

private theorem relabel_bad_iff {m r : ℕ} (v : Fin m → Fin (r+2) → K) (σ : Equiv.Perm (Fin m)) :
    DegreeTwoDeficientArc (v ∘ σ) ↔ DegreeTwoDeficientArc v := by
  constructor
  · intro h
    simpa [Function.comp_def] using relabel_bad _ σ.symm h
  · exact relabel_bad v σ

/-- Relabeling, an invertible coordinate change, and nonzero point factors
preserve the existence of a degree-two arc kernel. -/
theorem degreeTwoDeficientArc_monomial_iff {m r : ℕ} (v : Fin m → Fin (r+2) → K)
    (σ : Equiv.Perm (Fin m)) (P : Matrix (Fin (r+2)) (Fin (r+2)) K)
    (s : Fin m → K) (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    DegreeTwoDeficientArc (fun i => s i • P.mulVec (v (σ i))) ↔ DegreeTwoDeficientArc v := by
  refine Iff.trans ?_ (relabel_bad_iff v σ)
  unfold DegreeTwoDeficientArc
  rw [isArc_transform_iff hP hs, inChowdhuryLeftKernel_transform_iff hP hs]
  rfl

/-- A permutation and point factors on the ten labels, with its inverse
change of coordinates on the projected five-space. -/
structure GlynnMonomial where
  perm : Equiv.Perm (Fin 10)
  scale : Fin 10 → F9
  nonzero : ∀ i, scale i ≠ 0
  change : Matrix (Fin 5) (Fin 5) F9
  invertible : change.det ≠ 0
  preserves : ∀ i, scale i • change.mulVec (glynn10 (perm i)) = glynn10 i

def GlynnMonomial.act (g : GlynnMonomial) (φ : F9 →+* K) (h : Fin 10 → K) (i : Fin 10) :=
  φ (g.scale i) * h (g.perm i)

private def fixCenter (σ : Equiv.Perm (Fin 10)) : Equiv.Perm (Fin 11) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

/-- A monomial symmetry of the ten projected points transports every
deficient height over every field extension. -/
theorem GlynnMonomial.deficient_iff (g : GlynnMonomial) (φ : F9 →+* K) (h : Fin 10 → K) :
    DeficientGlynnHeight φ (g.act φ h) ↔ DeficientGlynnHeight φ h := by
  let P : Matrix (Fin 6) (Fin 6) K := Matrix.of
    (Fin.cons (Pi.single 0 1) (fun i => Fin.cons 0 (fun j => φ (g.change i j))))
  let s : Fin 11 → K := Fin.cons 1 (fun i => φ (g.scale i))
  have hm : P.submatrix Fin.succ Fin.succ = g.change.map φ := rfl
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.succAbove_zero, hm]
    simp [P]
    exact (RingHom.map_det φ g.change) ▸ (map_ne_zero φ).mpr g.invertible
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    cases i using Fin.cases <;> simp [s,g.nonzero]
  let v := glynnLift φ h ∘ fixCenter g.perm
  have he : glynnLift φ (g.act φ h) = fun i => s i • P.mulVec (v i) := by
    funext i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases <;> simp [s,P,v,fixCenter,glynnLift]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [s,P,v,fixCenter,glynnLift,GlynnMonomial.act,mulVec,dotProduct,Pi.single_apply]
      | succ j =>
        have hh := congrArg φ (congrFun (g.preserves i) j)
        simpa [s,P,v,fixCenter,glynnLift,mulVec,dotProduct,Fin.sum_univ_succ] using hh.symm
  change DegreeTwoDeficientArc (glynnLift φ (g.act φ h)) ↔ _
  rw [he]
  apply Iff.trans _ (relabel_bad_iff (glynnLift φ h) (fixCenter g.perm))
  unfold DegreeTwoDeficientArc
  rw [isArc_transform_iff hP hs, inChowdhuryLeftKernel_transform_iff hP hs]

def permutationTable : Fin 4 → Fin 10 → Fin 10 :=
  ![![1, 2, 0, 4, 5, 3, 7, 8, 6, 9],
    ![3, 4, 5, 6, 7, 8, 0, 1, 2, 9],
    ![0, 3, 6, 2, 5, 8, 1, 4, 7, 9],
    ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]]

def inversePermutation : Fin 4 → Fin 10 → Fin 10 :=
  ![![2, 0, 1, 5, 3, 4, 8, 6, 7, 9],
    ![6, 7, 8, 0, 1, 2, 3, 4, 5, 9],
    ![0, 6, 3, 1, 7, 4, 2, 8, 5, 9],
    ![9, 1, 2, 6, 5, 4, 3, 8, 7, 0]]

def pointFactors : Fin 4 → Fin 10 → Fin 9 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, 2, 2, 1, 2, 2, 1]]

def coordinateTable : Fin 4 → Fin 5 → Fin 5 → Fin 9 :=
  ![![![1, 0, 0, 0, 0], ![2, 1, 0, 0, 0], ![5, 1, 1, 4, 0], ![2, 0, 0, 1, 0], ![1, 2, 0, 2, 1]],
    ![![1, 0, 0, 0, 0], ![6, 1, 0, 0, 0], ![7, 3, 1, 7, 0], ![3, 0, 0, 1, 0], ![1, 3, 0, 6, 1]],
    ![![1, 0, 0, 0, 0], ![0, 6, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 3, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]]

def inverseTable : Fin 4 → Fin 5 → Fin 5 → Fin 9 :=
  ![![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![5, 2, 1, 8, 0], ![1, 0, 0, 1, 0], ![1, 1, 0, 1, 1]],
    ![![1, 0, 0, 0, 0], ![3, 1, 0, 0, 0], ![7, 6, 1, 5, 0], ![6, 0, 0, 1, 0], ![1, 6, 0, 3, 1]],
    ![![1, 0, 0, 0, 0], ![0, 3, 0, 0, 0], ![0, 0, 2, 0, 0], ![0, 0, 0, 6, 0], ![0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 1], ![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0]]]


theorem undo_label : ∀ g i, inversePermutation g (permutationTable g i) = i := by decide
theorem redo_label : ∀ g i, permutationTable g (inversePermutation g i) = i := by decide

def changeOf (g : Fin 4) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => fin9ToF9 (coordinateTable g i j)

def undoChange (g : Fin 4) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => fin9ToF9 (inverseTable g i j)

private def checkUndoChange : Bool :=
  allRange 0 4 fun g =>
    allRange 0 5 fun i =>
      allRange 0 5 fun j =>
        f9SumAux (fun k =>
          f9Mul (inverseTable (Fin.ofNat 4 g) (Fin.ofNat 5 i) (Fin.ofNat 5 k)).val
                (coordinateTable (Fin.ofNat 4 g) (Fin.ofNat 5 k) (Fin.ofNat 5 j)).val) 5 ==
        if i == j then 1 else 0

private theorem checkUndoChange_eq : checkUndoChange = true := rfl

theorem undo_change : ∀ g, undoChange g * changeOf g = 1 := by
  intro g
  apply Matrix.ext
  intro i j
  have h1 := allRange_sound checkUndoChange_eq g.val g.isLt
  rw [Nat.zero_add] at h1
  have h2 := allRange_sound h1 i.val i.isLt
  rw [Nat.zero_add] at h2
  have h3 := allRange_sound h2 j.val j.isLt
  rw [Nat.zero_add] at h3
  have h3 := beq_iff_eq.mp h3
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ k : Fin 5, undoChange g i k * changeOf g k j) =
      f9OfNat (f9SumAux (fun k =>
        f9Mul (inverseTable (Fin.ofNat 4 g.val) (Fin.ofNat 5 i.val) (Fin.ofNat 5 k)).val
              (coordinateTable (Fin.ofNat 4 g.val) (Fin.ofNat 5 k) (Fin.ofNat 5 j.val)).val) 5) := by
    apply f9OfNat_sum_fin
    intro k
    have hg : Fin.ofNat 4 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
    have hi : Fin.ofNat 5 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hj : Fin.ofNat 5 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hk : Fin.ofNat 5 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [undoChange, changeOf, hg, hi, hj, hk, fin9ToF9_eq_f9OfNat, f9OfNat_mul]
  rw [hsum, h3]
  by_cases hij : i = j
  · subst hij; simp [f9OfNat_one]
  · have hne : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
    simp [hij, hne, f9OfNat_zero]

theorem nonzero_factors : ∀ g i, fin9ToF9 (pointFactors g i) ≠ 0 := by
  intro g i; fin_cases g <;> fin_cases i <;> decide

private def checkFixedPoints : Bool :=
  allRange 0 4 fun g =>
    allRange 0 10 fun i =>
      allRange 0 5 fun k =>
        let fg := Fin.ofNat 4 g
        let fi := Fin.ofNat 10 i
        let fk := Fin.ofNat 5 k
        let p := (permutationTable fg fi).val
        f9Mul (pointFactors fg fi).val
          (f9SumAux (fun j => f9Mul (coordinateTable fg fk (Fin.ofNat 5 j)).val (glynn10Code p j)) 5) ==
        glynn10Code i k

private theorem checkFixedPoints_eq : checkFixedPoints = true := rfl

theorem fixed_points : ∀ g i, fin9ToF9 (pointFactors g i) •
    (changeOf g).mulVec (glynn10 (permutationTable g i)) = glynn10 i := by
  intro g i
  funext k
  have h1 := allRange_sound checkFixedPoints_eq g.val g.isLt
  rw [Nat.zero_add] at h1
  have h2 := allRange_sound h1 i.val i.isLt
  rw [Nat.zero_add] at h2
  have h3 := allRange_sound h2 k.val k.isLt
  rw [Nat.zero_add] at h3
  have h3 := beq_iff_eq.mp h3
  have hg : Fin.ofNat 4 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
  have hi : Fin.ofNat 10 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hk : Fin.ofNat 5 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin 5, changeOf g k j * glynn10 (permutationTable g i) j) =
      f9OfNat (f9SumAux (fun j =>
        f9Mul (coordinateTable g k (Fin.ofNat 5 j)).val
              (glynn10Code (permutationTable g i).val j)) 5) := by
    apply f9OfNat_sum_fin
    intro j
    have hj : Fin.ofNat 5 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp only [changeOf, hj, fin9ToF9_eq_f9OfNat, glynn10_eq_f9OfNat, f9OfNat_mul]
  rw [hsum, fin9ToF9_eq_f9OfNat, f9OfNat_mul, glynn10_eq_f9OfNat]
  exact congrArg f9OfNat (by simpa only [hg, hi, hk] using h3)

/-- Translation by one, translation by a square root of minus one,
multiplication by that root, and inversion on the projective parameter line. -/
def glynnMonomialGenerator (g : Fin 4) : GlynnMonomial where
  perm := ⟨permutationTable g, inversePermutation g, undo_label g, redo_label g⟩
  scale := fun i => fin9ToF9 (pointFactors g i)
  nonzero := nonzero_factors g
  change := changeOf g
  invertible := Matrix.det_ne_zero_of_left_inverse (undo_change g)
  preserves := fixed_points g

end TruthMines.FanSubfieldObstruction
