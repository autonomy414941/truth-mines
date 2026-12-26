module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
public import TruthMines.Core.NumberTheory.Automorphic.MirabolicSubgroup
import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic

/-!
# Last-row orbits of the mirabolic subgroup

The geometry is carried out on the existing matrix general linear group.
The last row is constant on each left mirabolic orbit, and it separates
these orbits. The statements specialize to every existing finite-place
completion without introducing a new local matrix group.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix

variable {F : Type*} [Field F] {n : ℕ}

/-- The bottom row of the actual matrix underlying an element of GL. -/
def lastMatrixRow (g : GeneralLinearGroup (Fin (n + 1)) F) : Fin (n + 1) → F :=
  fun j => g.val (Fin.last n) j

private theorem lastMatrixRow_mul_of_lastMatrixRow_eq (g g' h :
    GeneralLinearGroup (Fin (n + 1)) F)
    (he : lastMatrixRow g = lastMatrixRow g') :
    lastMatrixRow (g * h) = lastMatrixRow (g' * h) := by
  funext j
  change (g.val * h.val) (Fin.last n) j = (g'.val * h.val) (Fin.last n) j
  simp only [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (fun x => x * h.val k j) (congrFun he k)

/-- Matrix-row coordinates for membership in the shared mirabolic subgroup. -/
theorem mem_mirabolicSubgroup_iff_lastMatrixRow (g : GeneralLinearGroup (Fin (n + 1)) F) :
    g ∈ mirabolicSubgroup (n + 1) F ↔ lastMatrixRow g = lastMatrixRow 1 := by
  rw [mem_mirabolicSubgroup_succ, funext_iff]
  rfl

/-- Multiplication on the left by the mirabolic subgroup leaves the row unchanged. -/
theorem lastMatrixRow_mirabolic_mul {g : GeneralLinearGroup (Fin (n + 1)) F}
    (hg : g ∈ mirabolicSubgroup (n + 1) F) (h : GeneralLinearGroup (Fin (n + 1)) F) :
    lastMatrixRow (g * h) = lastMatrixRow h := by
  simpa only [one_mul] using
    lastMatrixRow_mul_of_lastMatrixRow_eq g 1 h ((mem_mirabolicSubgroup_iff_lastMatrixRow g).1 hg)

/-- Equality of rows is exactly the relation defining left mirabolic orbits. -/
theorem lastMatrixRow_eq_iff_mul_inv (g h : GeneralLinearGroup (Fin (n + 1)) F) :
    lastMatrixRow g = lastMatrixRow h ↔ g * h⁻¹ ∈ mirabolicSubgroup (n + 1) F := by
  constructor
  · intro he
    rw [mem_mirabolicSubgroup_iff_lastMatrixRow]
    simpa only [mul_inv_cancel] using
      lastMatrixRow_mul_of_lastMatrixRow_eq g h h⁻¹ he
  · intro he
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      lastMatrixRow_mirabolic_mul he h

theorem lastMatrixRow_ne_zero (g : GeneralLinearGroup (Fin (n + 1)) F) :
    lastMatrixRow g ≠ 0 := by
  intro he
  have hz (j : Fin (n + 1)) : g.val (Fin.last n) j = 0 := congrFun he j
  have h := congrArg (fun x : GeneralLinearGroup (Fin (n + 1)) F =>
    x.val (Fin.last n) (Fin.last n)) (mul_inv_cancel g)
  change (g.val * g⁻¹.val) (Fin.last n) (Fin.last n) =
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (Fin.last n) (Fin.last n) at h
  simp [Matrix.mul_apply, hz] at h


section Blocks

open scoped Matrix

/-- Finite block reindexing at the last row and column. -/
abbrev lastBlockRingEquiv (n : ℕ) (F : Type*) [Field F] :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F ≃+*
      Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.reindexRingEquiv F finSumFinEquiv

/-- The actual block matrix with bottom row (0, …, 0, 1). -/
noncomputable def mirabolicBlock (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) : GeneralLinearGroup (Fin (n + 1)) F :=
  Units.map (lastBlockRingEquiv n F).toMonoidHom
    (GeneralLinearGroup.mkOfDetNeZero (fromBlocks A.val B 0 1)
      (by
        rw [det_fromBlocks_zero₂₁, det_one, mul_one]
        exact (GeneralLinearGroup.det A).ne_zero))

private theorem mirabolicBlock_val (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) :
    (mirabolicBlock A B).val = lastBlockRingEquiv n F (fromBlocks A.val B 0 1) :=
  rfl

@[simp] theorem mirabolicBlock_entry₁₁ (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) (i j : Fin n) :
    (mirabolicBlock A B).val i.castSucc j.castSucc = A.val i j := by
  change fromBlocks A.val B 0 (1 : Matrix (Fin 1) (Fin 1) F)
    (finSumFinEquiv.symm i.castSucc) (finSumFinEquiv.symm j.castSucc) = _
  simp

@[simp] theorem mirabolicBlock_entry₁₂ (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) (i : Fin n) :
    (mirabolicBlock A B).val i.castSucc (Fin.last n) = B i 0 := by
  change fromBlocks A.val B 0 (1 : Matrix (Fin 1) (Fin 1) F)
    (finSumFinEquiv.symm i.castSucc) (finSumFinEquiv.symm (Fin.last n)) = _
  simp

@[simp] theorem mirabolicBlock_entry₂₁ (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) (j : Fin n) :
    (mirabolicBlock A B).val (Fin.last n) j.castSucc = 0 := by
  change fromBlocks A.val B 0 (1 : Matrix (Fin 1) (Fin 1) F)
    (finSumFinEquiv.symm (Fin.last n)) (finSumFinEquiv.symm j.castSucc) = _
  simp

@[simp] theorem mirabolicBlock_entry₂₂ (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) :
    (mirabolicBlock A B).val (Fin.last n) (Fin.last n) = 1 := by
  change fromBlocks A.val B 0 (1 : Matrix (Fin 1) (Fin 1) F)
    (finSumFinEquiv.symm (Fin.last n)) (finSumFinEquiv.symm (Fin.last n)) = _
  simp

theorem mirabolicBlock_mem (A : GeneralLinearGroup (Fin n) F)
    (B : Matrix (Fin n) (Fin 1) F) : mirabolicBlock A B ∈ mirabolicSubgroup (n + 1) F := by
  rw [mem_mirabolicSubgroup_iff_lastMatrixRow]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [lastMatrixRow]
  · have he : Fin.last n ≠ i.castSucc := by
      intro hi
      exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi).symm
    simp [lastMatrixRow, he]

theorem mirabolicBlock_one :
    mirabolicBlock (1 : GeneralLinearGroup (Fin n) F) 0 = 1 := by
  apply Units.ext
  rw [mirabolicBlock_val]
  change lastBlockRingEquiv n F (fromBlocks 1 0 0 1) = 1
  simp

theorem mirabolicBlock_mul (A C : GeneralLinearGroup (Fin n) F)
    (B D : Matrix (Fin n) (Fin 1) F) :
    mirabolicBlock A B * mirabolicBlock C D = mirabolicBlock (A * C) (A.val * D + B) := by
  apply Units.ext
  simp only [Units.val_mul, mirabolicBlock_val, ← map_mul]
  congr 1
  simp [Matrix.fromBlocks_multiply]

/-- Block diagonal inclusion of the previous-rank general linear group. -/
noncomputable def mirabolicLevi (n : ℕ) (F : Type*) [Field F] :
    GeneralLinearGroup (Fin n) F →* mirabolicSubgroup (n + 1) F where
  toFun A := ⟨mirabolicBlock A 0, mirabolicBlock_mem A 0⟩
  map_one' := Subtype.ext mirabolicBlock_one
  map_mul' A C := by
    apply Subtype.ext
    change mirabolicBlock (A * C) 0 = mirabolicBlock A 0 * mirabolicBlock C 0
    rw [mirabolicBlock_mul, Matrix.mul_zero, zero_add]

/-- Last-column additive unipotent subgroup, embedded in the mirabolic group. -/
noncomputable def mirabolicColumn (n : ℕ) (F : Type*) [Field F] :
    Multiplicative (Fin n → F) →* mirabolicSubgroup (n + 1) F where
  toFun b := ⟨mirabolicBlock 1 (Matrix.of fun i _ => b.toAdd i), mirabolicBlock_mem _ _⟩
  map_one' := Subtype.ext mirabolicBlock_one
  map_mul' b d := by
    apply Subtype.ext
    change mirabolicBlock 1 (Matrix.of fun i _ => (b * d).toAdd i) =
      mirabolicBlock 1 (Matrix.of fun i _ => b.toAdd i) * mirabolicBlock 1 (Matrix.of fun i _ => d.toAdd i)
    rw [mirabolicBlock_mul]
    simp only [one_mul, Units.val_one, Matrix.one_mul]
    congr 1
    ext i j
    change (b.toAdd i + d.toAdd i) = d.toAdd i + b.toAdd i
    exact add_comm _ _

/-- The actual semidirect-product action of the smaller GL on the last column. -/
theorem mirabolicLevi_mul_mirabolicColumn (A : GeneralLinearGroup (Fin n) F)
    (b : Fin n → F) :
    mirabolicLevi n F A * mirabolicColumn n F (Multiplicative.ofAdd b) =
      mirabolicColumn n F (Multiplicative.ofAdd (A.val *ᵥ b)) * mirabolicLevi n F A := by
  apply Subtype.ext
  change mirabolicBlock A 0 * mirabolicBlock 1 (Matrix.of fun i _ => b i) =
    mirabolicBlock 1 (Matrix.of fun i _ => (A.val *ᵥ b) i) * mirabolicBlock A 0
  rw [mirabolicBlock_mul, mirabolicBlock_mul]
  simp only [mul_one, one_mul, add_zero, Matrix.mul_zero, zero_add]
  rfl

end Blocks


section RowChart

theorem det_updateRow_one {R : Type*} [CommRing R] {m : ℕ} (j : Fin m) (x : Fin m → R) :
    (Matrix.updateRow (1 : Matrix (Fin m) (Fin m) R) j x).det = x j := by
  have he : (∑ k, (x k) • (1 : Matrix (Fin m) (Fin m) R) k) = x := by
    funext i
    simp [Matrix.one_apply, mul_ite]
  simpa only [he, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Fin m) (Fin m) R) j x

/-- Integral completion of a row with a unit pivot. -/
theorem integral_row_completion_of_unit_pivot {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (row : Fin n → R)
    (hj : IsUnit (row j)) :
    ∃ g : GeneralLinearGroup (Fin n) R, ∀ k, g i k = row k := by
  let A := Matrix.updateRow (1 : Matrix (Fin n) (Fin n) R) j row
  have hA : IsUnit A.det := by simpa [A,det_updateRow_one] using hj
  let a := GeneralLinearGroup.mk'' A hA
  refine ⟨TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.perm R (Equiv.swap i j) * a,fun k => ?_⟩
  change (((TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.perm R (Equiv.swap i j)).val)*A) i k = row k
  have hsw (l : Fin n) : i = Equiv.swap i j l ↔ l = j := by
    constructor
    · intro h
      exact (Equiv.swap i j).injective (h.symm.trans (Equiv.swap_apply_right i j).symm)
    · intro hl
      rw [hl,Equiv.swap_apply_right]
  simp only [Matrix.mul_apply,TruthMines.Core.LinearAlgebra.GeneralLinear.Gn.perm_apply,hsw,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single j]
  · simp [A]
  · intro b _ hb
    simp [hb]
  · simp



/-- Select a matrix with prescribed nonzero last row, on the chart where
its j-th coordinate does not vanish. -/
noncomputable def lastRowSection (j : Fin (n + 1))
    (x : {x : Fin (n + 1) → F // x j ≠ 0}) :
    GeneralLinearGroup (Fin (n + 1)) F :=
  GeneralLinearGroup.mkOfDetNeZero
    ((Matrix.updateRow 1 j x.val).submatrix (Equiv.swap (Fin.last n) j) id)
    (by
      rw [Matrix.det_permute, det_updateRow_one]
      exact mul_ne_zero
        (Units.ne_zero (Units.map (Int.castRingHom F).toMonoidHom
          (Equiv.Perm.sign (Equiv.swap (Fin.last n) j)))) x.prop)

theorem lastMatrixRow_lastRowSection (j : Fin (n + 1))
    (x : {x : Fin (n + 1) → F // x j ≠ 0}) :
    lastMatrixRow (lastRowSection j x) = x.val := by
  funext k
  change Matrix.updateRow 1 j x.val (Equiv.swap (Fin.last n) j (Fin.last n)) k = x.val k
  simp

variable [TopologicalSpace F]

theorem continuous_lastMatrixRow : Continuous (lastMatrixRow (F := F) (n := n)) := by
  apply continuous_pi
  intro i
  have hval : Continuous (fun g : GeneralLinearGroup (Fin (n + 1)) F =>
      (g.val : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) := Units.continuous_val
  exact (continuous_apply i).comp ((continuous_apply (Fin.last n)).comp hval)

variable [IsTopologicalRing F] [ContinuousInv₀ F]

theorem continuous_lastRowSection (j : Fin (n + 1)) :
    Continuous (lastRowSection (F := F) j) := by
  apply (generalLinearGroup_val_isEmbedding (F := F) (n + 1)).continuous_iff.2
  change Continuous (fun x : {x : Fin (n + 1) → F // x j ≠ 0} =>
    (Matrix.updateRow 1 j x.val).submatrix (Equiv.swap (Fin.last n) j) id)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  by_cases h : Equiv.swap (Fin.last n) j i = j
  · simpa [Matrix.submatrix_apply, Matrix.updateRow_apply, h, Function.comp_def] using
      (continuous_apply k).comp (@continuous_subtype_val (Fin (n + 1) → F) _ (fun x => x j ≠ 0))
  · simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, ite_eq_right h, id_eq]
    exact continuous_const

end RowChart


section Decomposition

/-- Split the last index of an actual mirabolic matrix into a one-dimensional block. -/
def mirabolicSplitMatrix (g : mirabolicSubgroup (n + 1) F) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) F :=
  (lastBlockRingEquiv n F).symm g.val.val

@[simp] theorem mirabolicSplitMatrix_lowerLeft (g : mirabolicSubgroup (n + 1) F) :
    (mirabolicSplitMatrix g).toBlocks₂₁ = 0 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change g.val.val (Fin.last n) j.castSucc = 0
  have he := congrFun ((mem_mirabolicSubgroup_iff_lastMatrixRow g.val).1 g.prop) j.castSucc
  have hj : Fin.last n ≠ j.castSucc := by
    intro hh
    exact (Nat.ne_of_lt j.isLt) (congrArg Fin.val hh).symm
  simpa [lastMatrixRow, hj] using he

@[simp] theorem mirabolicSplitMatrix_lowerRight (g : mirabolicSubgroup (n + 1) F) :
    (mirabolicSplitMatrix g).toBlocks₂₂ = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i j
  change g.val.val (Fin.last n) (Fin.last n) = (1 : Matrix (Fin 1) (Fin 1) F) 0 0
  simpa [lastMatrixRow] using congrFun ((mem_mirabolicSubgroup_iff_lastMatrixRow g.val).1 g.prop) (Fin.last n)

theorem mirabolicSplitMatrix_blocks (g : mirabolicSubgroup (n + 1) F) :
    fromBlocks (mirabolicSplitMatrix g).toBlocks₁₁ (mirabolicSplitMatrix g).toBlocks₁₂ 0 1 =
      mirabolicSplitMatrix g := by
  simpa only [mirabolicSplitMatrix_lowerLeft, mirabolicSplitMatrix_lowerRight] using
    fromBlocks_toBlocks (mirabolicSplitMatrix g)

/-- The top-left block of a mirabolic matrix remains invertible. -/
theorem mirabolicSplitMatrix_topLeft_det_ne_zero (g : mirabolicSubgroup (n + 1) F) :
    ((mirabolicSplitMatrix g).toBlocks₁₁).det ≠ 0 := by
  have hg : g.val.val.det ≠ 0 := (GeneralLinearGroup.det g.val).ne_zero
  have hm : (mirabolicSplitMatrix g).det = g.val.val.det := by
    change (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm g.val.val).det = _
    rw [Matrix.det_reindex_self]
  rw [← hm, ← mirabolicSplitMatrix_blocks g, det_fromBlocks_zero₂₁, det_one, mul_one] at hg
  exact hg

/-- The invertible top-left block of a mirabolic matrix in the standard coordinates. -/
noncomputable def mirabolicTopLeft (g : mirabolicSubgroup (n + 1) F) : GeneralLinearGroup (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (mirabolicSplitMatrix g).toBlocks₁₁
    (mirabolicSplitMatrix_topLeft_det_ne_zero g)

@[simp] theorem mirabolicTopLeft_val_entry (g : mirabolicSubgroup (n + 1) F) (i j : Fin n) :
    (mirabolicTopLeft g).val i j = g.val.val i.castSucc j.castSucc := rfl

/-- Factor a matrix in the genuine mirabolic group into its column part
and its embedded lower-rank general linear part. -/
theorem mirabolic_eq_column_mul_levi (g : mirabolicSubgroup (n + 1) F) :
    ∃ b : Fin n → F,
      g = mirabolicColumn n F (Multiplicative.ofAdd b) *
        mirabolicLevi n F (mirabolicTopLeft g) := by
  let B := (mirabolicSplitMatrix g).toBlocks₁₂
  let b : Fin n → F := fun i => B i 0
  have hb : (Matrix.of fun i (_ : Fin 1) => b i) = B := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  refine ⟨b, Subtype.ext ?_⟩
  change g.val = mirabolicBlock (1 : GeneralLinearGroup (Fin n) F)
    (Matrix.of fun i _ => b i) * mirabolicBlock (mirabolicTopLeft g) 0
  rw [mirabolicBlock_mul, one_mul, Matrix.mul_zero, zero_add, hb]
  apply Units.ext
  rw [mirabolicBlock_val]
  change g.val.val = lastBlockRingEquiv n F
    (fromBlocks (mirabolicSplitMatrix g).toBlocks₁₁ (mirabolicSplitMatrix g).toBlocks₁₂ 0 1)
  rw [mirabolicSplitMatrix_blocks, mirabolicSplitMatrix, RingEquiv.apply_symm_apply]

end Decomposition

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
