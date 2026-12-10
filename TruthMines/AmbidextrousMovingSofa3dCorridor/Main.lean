import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean `SO(3)` Geodesic & `K_4` Swept-Block Geometry for the 3D Snaky Corridor

Formalizes the geometric foundation of Problem 6.64 of Georgiev, Gómez-Serrano, Tao, and Wagner
(`arXiv:2511.02864`) and Definition 2.1 of Tang (`arXiv:2610.14051`) for the three-dimensional
snaky corridor `K_4 = S_X ∪ S_Y ∪ S_Z` (`M = 4`):

1. **Corridor `K_4` & 8-Corner Exactness**: Proves that any non-empty axis-aligned box lies inside
   `K_4` if and only if its 8 vertices lie in `K_4`, and that this condition is equivalent to the
   6-clause `BoxFastK4` predicate (`k4_eightCorner_exactness_theorem`, `k4_boxCorners_iff_fast6`).
2. **Right-Handed `SO(3)` Algebra & Frobenius-to-Rodrigues Bridge**: Proves `A = cofactor3 A` and
   `A Aᵀ = I₃` for all `A ∈ SO(3)`, derives the exact polynomial logarithm identity
   `(1 + c) A = (1 + c)(I + [v]_×) + [v]_×²` with `‖v‖₂² = 1 - c²`, and proves
   `exists_rodrigues_of_isSO3_frobenius_le`: any two rotations `R₀, R₁ ∈ SO(3)` satisfying
   `u² := ‖R₁ - R₀‖_F² / 8 ≤ 1/4` are joined by an explicit unit-axis Rodrigues rotation
   `R₁ = rodriguesRot w θ * R₀` with `0 ≤ θ` and `(1/8) θ² ≤ (1/2) u² (1 + u²)²`, plus
   `isSO3_rodriguesRot`.
3. **Geodesic Swept-Block Enclosure**: Proves via Rolle's theorem that every point of an arbitrary
   positive-side grid block `blockCube N b v` stays inside `sweptBlockBox` across the continuous
   Rodrigues geodesic `s ∈ [0, 1]` (`sweptBlockBox_encloses_geodesic_block`), as well as endpoint
   containment in `ChamberSX` and `ChamberSZExit`.
-/

set_option autoImplicit false

namespace TruthMines.AmbidextrousMovingSofa3dCorridor

noncomputable section

/-- A point in Euclidean 3-space `ℝ³`. -/
abbrev Pt3 := Fin 3 → ℝ

/-- A `3 × 3` real matrix. -/
abbrev Mat3 := Fin 3 → Fin 3 → ℝ

/-- Integer 3D grid index `(jx, jy, jz)` in body-scaled coordinates `q ∈ [j/N, (j+b)/N]`. -/
abbrev VoxelIdx := ℤ × ℤ × ℤ

/-! ## Section 1: Snaky Corridor `K_4` (`M = 4`) & 8-Corner Box Exactness -/

def ChamberSX : Set Pt3 :=
  {p | p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

def ChamberSY : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 5 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

def ChamberSZ : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2}

def ChamberSZExit : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 1 ≤ p 2}

def CorridorK4 : Set Pt3 :=
  ChamberSX ∪ ChamberSY ∪ ChamberSZ

theorem chamberSZExit_subset_chamberSZ : ChamberSZExit ⊆ ChamberSZ := by
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2]⟩

theorem mem_corridorK4_iff_branches (p : Pt3) :
    p ∈ CorridorK4 ↔
      (p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
      (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
      (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2) := by
  simp only [CorridorK4, ChamberSX, ChamberSY, ChamberSZ, Set.mem_union]
  change ((p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
          (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 5 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1)) ∨
          (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2) ↔ _
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl ⟨by linarith [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h)
    · by_cases hx : p 0 ≤ 0
      · exact Or.inl (Or.inl ⟨hx, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      · exact Or.inl (Or.inr ⟨by linarith, h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2.1, h.2.2.2.2⟩)
    · by_cases hy : p 1 ≤ 5
      · exact Or.inl (Or.inr ⟨h.1, h.2.1, h.2.2.1, hy, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      · exact Or.inr ⟨h.1, h.2.1, by linarith, h.2.2.2.1, h.2.2.2.2.1⟩
    · exact Or.inr h

structure Box3 where
  xl : ℝ
  xh : ℝ
  yl : ℝ
  yh : ℝ
  zl : ℝ
  zh : ℝ
  hxl : xl ≤ xh
  hyl : yl ≤ yh
  hzl : zl ≤ zh

def boxSet (B : Box3) : Set Pt3 :=
  {p | B.xl ≤ p 0 ∧ p 0 ≤ B.xh ∧ B.yl ≤ p 1 ∧ p 1 ≤ B.yh ∧ B.zl ≤ p 2 ∧ p 2 ≤ B.zh}

def mkPt3 (x y z : ℝ) : Pt3 :=
  fun i => match i with | 0 => x | 1 => y | 2 => z

def boxCorners (B : Box3) : Set Pt3 :=
  {p | ∃ (x y z : ℝ), (x = B.xl ∨ x = B.xh) ∧ (y = B.yl ∨ y = B.yh) ∧
    (z = B.zl ∨ z = B.zh) ∧ p = mkPt3 x y z}

theorem boxCorners_subset_boxSet (B : Box3) : boxCorners B ⊆ boxSet B := by
  rintro p ⟨x, y, z, hx, hy, hz, rfl⟩
  change B.xl ≤ (mkPt3 x y z) 0 ∧ (mkPt3 x y z) 0 ≤ B.xh ∧
         B.yl ≤ (mkPt3 x y z) 1 ∧ (mkPt3 x y z) 1 ≤ B.yh ∧
         B.zl ≤ (mkPt3 x y z) 2 ∧ (mkPt3 x y z) 2 ≤ B.zh
  simp only [mkPt3]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    exact ⟨by linarith [B.hxl], by linarith [B.hxl], by linarith [B.hyl],
           by linarith [B.hyl], by linarith [B.hzl], by linarith [B.hzl]⟩

def BoxFastK4 (B : Box3) : Prop :=
  B.xh ≤ 1 ∧ 0 ≤ B.yl ∧ B.yh ≤ 6 ∧ 0 ≤ B.zl ∧
  (0 ≤ B.xl ∨ (B.yh ≤ 1 ∧ B.zh ≤ 1)) ∧
  (B.zh ≤ 1 ∨ (0 ≤ B.xl ∧ 5 ≤ B.yl))

private lemma corner_mem_boxCorners (B : Box3) {x y z : ℝ}
    (hx : x = B.xl ∨ x = B.xh) (hy : y = B.yl ∨ y = B.yh) (hz : z = B.zl ∨ z = B.zh) :
    mkPt3 x y z ∈ boxCorners B :=
  ⟨x, y, z, hx, hy, hz, rfl⟩

theorem k4_boxCorners_iff_fast6 (B : Box3) :
    boxCorners B ⊆ CorridorK4 ↔ BoxFastK4 B := by
  constructor
  · intro hC
    have c_hhh := (mem_corridorK4_iff_branches _).mp
      (hC (corner_mem_boxCorners B (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)))
    have c_lll := (mem_corridorK4_iff_branches _).mp
      (hC (corner_mem_boxCorners B (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)))
    have c_lhh := (mem_corridorK4_iff_branches _).mp
      (hC (corner_mem_boxCorners B (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)))
    have c_llh := (mem_corridorK4_iff_branches _).mp
      (hC (corner_mem_boxCorners B (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)))
    simp only [mkPt3] at c_hhh c_lll c_lhh c_llh
    have hxh : B.xh ≤ 1 := by rcases c_hhh with h | h | h <;> linarith
    have hyl : 0 ≤ B.yl := by rcases c_lll with h | h | h <;> linarith
    have hyh : B.yh ≤ 6 := by rcases c_hhh with h | h | h <;> linarith
    have hzl : 0 ≤ B.zl := by rcases c_lll with h | h | h <;> linarith
    have h5 : 0 ≤ B.xl ∨ (B.yh ≤ 1 ∧ B.zh ≤ 1) := by
      rcases c_lhh with h | h | h
      · exact Or.inr ⟨h.2.2.1, h.2.2.2.2⟩
      · exact Or.inl h.1
      · exact Or.inl h.1
    have h6 : B.zh ≤ 1 ∨ (0 ≤ B.xl ∧ 5 ≤ B.yl) := by
      rcases c_llh with h | h | h
      · exact Or.inl h.2.2.2.2
      · exact Or.inl h.2.2.2.2.2
      · exact Or.inr ⟨h.1, h.2.2.1⟩
    exact ⟨hxh, hyl, hyh, hzl, h5, h6⟩
  · intro ⟨hxh, hyl, hyh, hzl, h5, h6⟩ p hp
    have hpB : B.xl ≤ p 0 ∧ p 0 ≤ B.xh ∧ B.yl ≤ p 1 ∧ p 1 ≤ B.yh ∧ B.zl ≤ p 2 ∧ p 2 ≤ B.zh :=
      boxCorners_subset_boxSet B hp
    rw [mem_corridorK4_iff_branches]
    rcases h6 with hzh1 | ⟨hxl0, hyl5⟩
    · rcases h5 with hxl0 | ⟨hyh1, _⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
      · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

theorem k4_eightCorner_exactness_theorem (B : Box3) :
    boxSet B ⊆ CorridorK4 ↔ boxCorners B ⊆ CorridorK4 := by
  constructor
  · exact fun h => Set.Subset.trans (boxCorners_subset_boxSet B) h
  · intro hC p (hp : B.xl ≤ p 0 ∧ p 0 ≤ B.xh ∧ B.yl ≤ p 1 ∧ p 1 ≤ B.yh ∧ B.zl ≤ p 2 ∧ p 2 ≤ B.zh)
    obtain ⟨hxh, hyl, hyh, hzl, h5, h6⟩ := (k4_boxCorners_iff_fast6 B).mp hC
    rw [mem_corridorK4_iff_branches]
    rcases h6 with hzh1 | ⟨hxl0, hyl5⟩
    · rcases h5 with hxl0 | ⟨hyh1, _⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩)
      · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)

/-! ## Section 2: `SO(3)` Algebra, Cayley Poses, & Frobenius-to-Rodrigues Bridge -/

def det3 (R : Mat3) : ℝ :=
  R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1) -
  R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0) +
  R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0)

def matMul3 (A B : Mat3) : Mat3 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def matTrans3 (A : Mat3) : Mat3 :=
  fun i j => A j i

def matVec3 (R : Mat3) (q : Pt3) : Pt3 :=
  fun i => R i 0 * q 0 + R i 1 * q 1 + R i 2 * q 2

def rigidMap (R : Mat3) (t q : Pt3) : Pt3 :=
  fun i => matVec3 R q i + t i

lemma matMul3_assoc (A B C : Mat3) :
    matMul3 (matMul3 A B) C = matMul3 A (matMul3 B C) := by
  ext i j
  simp only [matMul3]
  ring

lemma matVec3_matMul3 (A B : Mat3) (q : Pt3) (i : Fin 3) :
    matVec3 (matMul3 A B) q i = matVec3 A (matVec3 B q) i := by
  simp only [matVec3, matMul3]
  ring

def IsSO3 (R : Mat3) : Prop :=
  (∀ i j : Fin 3, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0) ∧
  det3 R = 1

def mkMat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

def idMat3 : Mat3 := mkMat3 1 0 0 0 1 0 0 0 1

lemma matMul3_idMat3_left (R : Mat3) : matMul3 idMat3 R = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMul3, idMat3, mkMat3]

lemma matMul3_idMat3_right (R : Mat3) : matMul3 R idMat3 = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matMul3, idMat3, mkMat3]

theorem isSO3_idMat3 : IsSO3 idMat3 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> simp [idMat3, mkMat3]
  · simp [det3, idMat3, mkMat3]

def cofactor3 (A : Mat3) : Mat3 :=
  mkMat3
    (A 1 1 * A 2 2 - A 1 2 * A 2 1) (A 1 2 * A 2 0 - A 1 0 * A 2 2) (A 1 0 * A 2 1 - A 1 1 * A 2 0)
    (A 2 1 * A 0 2 - A 2 2 * A 0 1) (A 2 2 * A 0 0 - A 2 0 * A 0 2) (A 2 0 * A 0 1 - A 2 1 * A 0 0)
    (A 0 1 * A 1 2 - A 0 2 * A 1 1) (A 0 2 * A 1 0 - A 0 0 * A 1 2) (A 0 0 * A 1 1 - A 0 1 * A 1 0)

private lemma isSO3_trans_mul_self {A : Mat3} (hA : IsSO3 A) :
    matMul3 (matTrans3 A) A = idMat3 := by
  ext i j
  have h := hA.1 i j
  fin_cases i <;> fin_cases j <;> simpa [matMul3, matTrans3, idMat3, mkMat3] using h

private lemma mul_trans_cofactor3_of_det_one {A : Mat3} (hdet : det3 A = 1) :
    matMul3 A (matTrans3 (cofactor3 A)) = idMat3 := by
  have hdet' : A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) = 1 := hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [matMul3, matTrans3, cofactor3, idMat3, mkMat3]; linarith [hdet'])

/-- Every matrix in `SO(3)` equals its own cofactor matrix entrywise. -/
theorem isSO3_eq_cofactor3 {A : Mat3} (hA : IsSO3 A) : A = cofactor3 A := by
  have h1 := isSO3_trans_mul_self hA
  have h2 := mul_trans_cofactor3_of_det_one hA.2
  have htr : matTrans3 A = matTrans3 (cofactor3 A) := by
    calc
      matTrans3 A = matMul3 (matTrans3 A) idMat3 := (matMul3_idMat3_right _).symm
      _ = matMul3 (matTrans3 A) (matMul3 A (matTrans3 (cofactor3 A))) := by rw [h2]
      _ = matMul3 (matMul3 (matTrans3 A) A) (matTrans3 (cofactor3 A)) := (matMul3_assoc _ _ _).symm
      _ = matMul3 idMat3 (matTrans3 (cofactor3 A)) := by rw [h1]
      _ = matTrans3 (cofactor3 A) := matMul3_idMat3_left _
  ext i j
  exact congr_fun (congr_fun htr j) i

theorem isSO3_mul_trans_self {A : Mat3} (hA : IsSO3 A) :
    matMul3 A (matTrans3 A) = idMat3 := by
  have hcof := isSO3_eq_cofactor3 hA
  have h2 := mul_trans_cofactor3_of_det_one hA.2
  simpa [← hcof] using h2

theorem isSO3_matMul3 {A B : Mat3} (hA : IsSO3 A) (hB : IsSO3 B) : IsSO3 (matMul3 A B) := by
  rcases hA with ⟨hAo, hAd⟩
  rcases hB with ⟨hBo, hBd⟩
  have a00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by simpa using hAo 0 0
  have a01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by simpa using hAo 0 1
  have a02 : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by simpa using hAo 0 2
  have a11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by simpa using hAo 1 1
  have a12 : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by simpa using hAo 1 2
  have a22 : A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by simpa using hAo 2 2
  constructor
  · intro i j
    calc
      (matMul3 A B) 0 i * (matMul3 A B) 0 j +
        (matMul3 A B) 1 i * (matMul3 A B) 1 j +
        (matMul3 A B) 2 i * (matMul3 A B) 2 j
        = (A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0) * (B 0 i * B 0 j) +
          (A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1) * (B 1 i * B 1 j) +
          (A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2) * (B 2 i * B 2 j) +
          (A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1) * (B 0 i * B 1 j + B 1 i * B 0 j) +
          (A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2) * (B 0 i * B 2 j + B 2 i * B 0 j) +
          (A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2) * (B 1 i * B 2 j + B 2 i * B 1 j) := by
        simp only [matMul3]; ring
      _ = B 0 i * B 0 j + B 1 i * B 1 j + B 2 i * B 2 j := by
        rw [a00, a11, a22, a01, a02, a12]; ring
      _ = if i = j then 1 else 0 := hBo i j
  · calc
      det3 (matMul3 A B) = det3 A * det3 B := by simp only [det3, matMul3]; ring
      _ = 1 := by rw [hAd, hBd]; ring

theorem isSO3_trans {A : Mat3} (hA : IsSO3 A) : IsSO3 (matTrans3 A) := by
  have hrr := isSO3_mul_trans_self hA
  constructor
  · intro i j
    have hij := congr_fun (congr_fun hrr i) j
    fin_cases i <;> fin_cases j <;> simpa [matMul3, matTrans3, idMat3, mkMat3] using hij
  · calc
      det3 (matTrans3 A) = det3 A := by simp only [det3, matTrans3]; ring
      _ = 1 := hA.2

theorem isSO3_preserves_normSq {R : Mat3} (hR : IsSO3 R) (q : Pt3) :
    (matVec3 R q 0) ^ 2 + (matVec3 R q 1) ^ 2 + (matVec3 R q 2) ^ 2 =
      q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  have hAo := hR.1
  have a00 : R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 = 1 := by simpa using hAo 0 0
  have a01 : R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0 := by simpa using hAo 0 1
  have a02 : R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0 := by simpa using hAo 0 2
  have a11 : R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 = 1 := by simpa using hAo 1 1
  have a12 : R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0 := by simpa using hAo 1 2
  have a22 : R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 = 1 := by simpa using hAo 2 2
  calc
    (matVec3 R q 0) ^ 2 + (matVec3 R q 1) ^ 2 + (matVec3 R q 2) ^ 2
      = (R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0) * q 0 ^ 2 +
        (R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1) * q 1 ^ 2 +
        (R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2) * q 2 ^ 2 +
        2 * (R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1) * (q 0 * q 1) +
        2 * (R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2) * (q 0 * q 2) +
        2 * (R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2) * (q 1 * q 2) := by
      simp only [matVec3]; ring
    _ = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [a00, a11, a22, a01, a02, a12]; ring

def rotX (β : ℝ) : Mat3 :=
  mkMat3 1 0 0 0 (Real.cos β) (-Real.sin β) 0 (Real.sin β) (Real.cos β)

def rotY (θ : ℝ) : Mat3 :=
  mkMat3 (Real.cos θ) 0 (Real.sin θ) 0 1 0 (-Real.sin θ) 0 (Real.cos θ)

def rotZ (α : ℝ) : Mat3 :=
  mkMat3 (Real.cos α) (-Real.sin α) 0 (Real.sin α) (Real.cos α) 0 0 0 1

def rot3 (α θ β : ℝ) : Mat3 :=
  matMul3 (rotX β) (matMul3 (rotY θ) (rotZ α))

theorem rot3_isSO3 (α θ β : ℝ) : IsSO3 (rot3 α θ β) := by
  have hx : IsSO3 (rotX β) := by
    have hcs := Real.cos_sq_add_sin_sq β
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rotX, mkMat3] <;> linarith
    · simp [det3, rotX, mkMat3]; linarith
  have hy : IsSO3 (rotY θ) := by
    have hcs := Real.cos_sq_add_sin_sq θ
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rotY, mkMat3] <;> linarith
    · simp [det3, rotY, mkMat3]; linarith
  have hz : IsSO3 (rotZ α) := by
    have hcs := Real.cos_sq_add_sin_sq α
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [rotZ, mkMat3] <;> linarith
    · simp [det3, rotZ, mkMat3]; linarith
  exact isSO3_matMul3 hx (isSO3_matMul3 hy hz)

theorem finalPose_rot3_R_xz_eq_one :
    rot3 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 0 2 = 1 ∧
    rot3 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 1 1 = -1 ∧
    rot3 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) 2 0 = 1 := by
  simp [rot3, rotX, rotY, rotZ, matMul3, mkMat3, Real.cos_pi_div_two, Real.sin_pi_div_two]

def cayleyCos (Q p : ℝ) : ℝ := (Q ^ 2 - p ^ 2) / (Q ^ 2 + p ^ 2)
def cayleySin (Q p : ℝ) : ℝ := (2 * p * Q) / (Q ^ 2 + p ^ 2)

lemma cayley_sq_add_sq {Q : ℝ} (hQ : Q ≠ 0) (p : ℝ) :
    cayleyCos Q p ^ 2 + cayleySin Q p ^ 2 = 1 := by
  have hpos : Q ^ 2 + p ^ 2 ≠ 0 := by
    have hq2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
    linarith [sq_nonneg p]
  simp only [cayleyCos, cayleySin]
  field_simp [hpos]
  ring

def cayleyRot3 (Q pa pt pb : ℝ) : Mat3 :=
  let Rx := mkMat3 1 0 0 0 (cayleyCos Q pb) (-cayleySin Q pb) 0 (cayleySin Q pb) (cayleyCos Q pb)
  let Ry := mkMat3 (cayleyCos Q pt) 0 (cayleySin Q pt) 0 1 0 (-cayleySin Q pt) 0 (cayleyCos Q pt)
  let Rz := mkMat3 (cayleyCos Q pa) (-cayleySin Q pa) 0 (cayleySin Q pa) (cayleyCos Q pa) 0 0 0 1
  matMul3 Rx (matMul3 Ry Rz)

theorem cayleyRot3_isSO3 {Q : ℝ} (hQ : Q ≠ 0) (pa pt pb : ℝ) :
    IsSO3 (cayleyRot3 Q pa pt pb) := by
  have hx : IsSO3 (mkMat3 1 0 0 0 (cayleyCos Q pb) (-cayleySin Q pb) 0 (cayleySin Q pb) (cayleyCos Q pb)) := by
    have hcs := cayley_sq_add_sq hQ pb
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [mkMat3] <;> linarith
    · simp [det3, mkMat3]; linarith
  have hy : IsSO3 (mkMat3 (cayleyCos Q pt) 0 (cayleySin Q pt) 0 1 0 (-cayleySin Q pt) 0 (cayleyCos Q pt)) := by
    have hcs := cayley_sq_add_sq hQ pt
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [mkMat3] <;> linarith
    · simp [det3, mkMat3]; linarith
  have hz : IsSO3 (mkMat3 (cayleyCos Q pa) (-cayleySin Q pa) 0 (cayleySin Q pa) (cayleyCos Q pa) 0 0 0 1) := by
    have hcs := cayley_sq_add_sq hQ pa
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> simp [mkMat3] <;> linarith
    · simp [det3, mkMat3]; linarith
  exact isSO3_matMul3 hx (isSO3_matMul3 hy hz)

theorem cayleyFinalPose_R_xz_eq_one {Q : ℝ} (hQ : Q ≠ 0) :
    cayleyRot3 Q Q Q Q 0 2 = 1 ∧ cayleyRot3 Q Q Q Q 1 1 = -1 ∧ cayleyRot3 Q Q Q Q 2 0 = 1 := by
  have hc : cayleyCos Q Q = 0 := by simp [cayleyCos]
  have hs : cayleySin Q Q = 1 := by
    have h2 : Q ^ 2 + Q ^ 2 ≠ 0 := by
      have hq2 : 0 < Q ^ 2 := sq_pos_of_ne_zero hQ
      linarith
    simp only [cayleySin]; field_simp [h2]; ring
  simp [cayleyRot3, matMul3, mkMat3, hc, hs]

def skewMat (w : Pt3) : Mat3 :=
  mkMat3 0 (-w 2) (w 1) (w 2) 0 (-w 0) (-w 1) (w 0) 0

def rodriguesRot (w : Pt3) (θ : ℝ) : Mat3 :=
  fun i j => idMat3 i j + Real.sin θ * skewMat w i j +
    (1 - Real.cos θ) * matMul3 (skewMat w) (skewMat w) i j

theorem rodriguesRot_zero (w : Pt3) : rodriguesRot w 0 = idMat3 := by
  ext i j
  simp [rodriguesRot]

theorem isSO3_rodriguesRot {w : Pt3} (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) (θ : ℝ) :
    IsSO3 (rodriguesRot w θ) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  constructor
  · intro i j
    have hcol :
        rodriguesRot w θ 0 i * rodriguesRot w θ 0 j +
        rodriguesRot w θ 1 i * rodriguesRot w θ 1 j +
        rodriguesRot w θ 2 i * rodriguesRot w θ 2 j - (if i = j then 1 else 0) =
        ((1 - (Real.cos θ ^ 2 + Real.sin θ ^ 2)) +
          (1 - (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) * (1 - Real.cos θ) ^ 2) *
          matMul3 (skewMat w) (skewMat w) i j := by
      fin_cases i <;> fin_cases j <;>
        (simp [-Real.cos_sq_add_sin_sq, rodriguesRot, skewMat, matMul3, idMat3, mkMat3]; ring)
    have hzero :
        rodriguesRot w θ 0 i * rodriguesRot w θ 0 j +
        rodriguesRot w θ 1 i * rodriguesRot w θ 1 j +
        rodriguesRot w θ 2 i * rodriguesRot w θ 2 j - (if i = j then 1 else 0) = 0 := by
      rw [hcol, hcs, hw]; ring
    linarith
  · have hdet :
        det3 (rodriguesRot w θ) =
        (1 - (1 - Real.cos θ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 +
        Real.sin θ ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      simp only [det3, rodriguesRot, skewMat, matMul3, idMat3, mkMat3]
      ring
    rw [hdet, hw]
    linarith [hcs]

/-- Squared Frobenius norm `‖A - B‖_F²` of the difference of two `3 × 3` matrices. -/
def frobSqDiff3 (A B : Mat3) : ℝ :=
  (A 0 0 - B 0 0) ^ 2 + (A 0 1 - B 0 1) ^ 2 + (A 0 2 - B 0 2) ^ 2 +
  (A 1 0 - B 1 0) ^ 2 + (A 1 1 - B 1 1) ^ 2 + (A 1 2 - B 1 2) ^ 2 +
  (A 2 0 - B 2 0) ^ 2 + (A 2 1 - B 2 1) ^ 2 + (A 2 2 - B 2 2) ^ 2

theorem frobSqDiff3_nonneg (A B : Mat3) : 0 ≤ frobSqDiff3 A B := by
  unfold frobSqDiff3
  positivity

theorem frobSqDiff3_eq_six_sub_two_trace {R1 R0 : Mat3} (hR1 : IsSO3 R1) (hR0 : IsSO3 R0) :
    let A := matMul3 R1 (matTrans3 R0)
    frobSqDiff3 R1 R0 = 6 - 2 * (A 0 0 + A 1 1 + A 2 2) := by
  intro A
  have r1_0 : R1 0 0 ^ 2 + R1 1 0 ^ 2 + R1 2 0 ^ 2 = 1 := by simpa [sq] using hR1.1 0 0
  have r1_1 : R1 0 1 ^ 2 + R1 1 1 ^ 2 + R1 2 1 ^ 2 = 1 := by simpa [sq] using hR1.1 1 1
  have r1_2 : R1 0 2 ^ 2 + R1 1 2 ^ 2 + R1 2 2 ^ 2 = 1 := by simpa [sq] using hR1.1 2 2
  have r0_0 : R0 0 0 ^ 2 + R0 1 0 ^ 2 + R0 2 0 ^ 2 = 1 := by simpa [sq] using hR0.1 0 0
  have r0_1 : R0 0 1 ^ 2 + R0 1 1 ^ 2 + R0 2 1 ^ 2 = 1 := by simpa [sq] using hR0.1 1 1
  have r0_2 : R0 0 2 ^ 2 + R0 1 2 ^ 2 + R0 2 2 ^ 2 = 1 := by simpa [sq] using hR0.1 2 2
  have hexp :
      frobSqDiff3 R1 R0 =
        (R1 0 0 ^ 2 + R1 1 0 ^ 2 + R1 2 0 ^ 2) +
        (R1 0 1 ^ 2 + R1 1 1 ^ 2 + R1 2 1 ^ 2) +
        (R1 0 2 ^ 2 + R1 1 2 ^ 2 + R1 2 2 ^ 2) +
        (R0 0 0 ^ 2 + R0 1 0 ^ 2 + R0 2 0 ^ 2) +
        (R0 0 1 ^ 2 + R0 1 1 ^ 2 + R0 2 1 ^ 2) +
        (R0 0 2 ^ 2 + R0 1 2 ^ 2 + R0 2 2 ^ 2) -
        2 * (A 0 0 + A 1 1 + A 2 2) := by
    dsimp [frobSqDiff3, A, matMul3, matTrans3]
    ring
  rw [hexp, r1_0, r1_1, r1_2, r0_0, r0_1, r0_2]
  ring

private lemma isSO3_skewVec_identities {A : Mat3} (hA : IsSO3 A) :
    let c : ℝ := (A 0 0 + A 1 1 + A 2 2 - 1) / 2
    let v : Pt3 := mkPt3 ((A 2 1 - A 1 2) / 2) ((A 0 2 - A 2 0) / 2) ((A 1 0 - A 0 1) / 2)
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 - c ^ 2 ∧
    ∀ i j : Fin 3,
      (1 + c) * A i j =
        (1 + c) * (idMat3 i j + skewMat v i j) + matMul3 (skewMat v) (skewMat v) i j := by
  intro c v
  have hcof := isSO3_eq_cofactor3 hA
  have htr := isSO3_trans_mul_self hA
  have hrr := isSO3_mul_trans_self hA
  have cf00 : A 0 0 = A 1 1 * A 2 2 - A 1 2 * A 2 1 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 0) 0
  have cf01 : A 0 1 = A 1 2 * A 2 0 - A 1 0 * A 2 2 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 0) 1
  have cf02 : A 0 2 = A 1 0 * A 2 1 - A 1 1 * A 2 0 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 0) 2
  have cf10 : A 1 0 = A 2 1 * A 0 2 - A 2 2 * A 0 1 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 1) 0
  have cf11 : A 1 1 = A 2 2 * A 0 0 - A 2 0 * A 0 2 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 1) 1
  have cf12 : A 1 2 = A 2 0 * A 0 1 - A 2 1 * A 0 0 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 1) 2
  have cf20 : A 2 0 = A 0 1 * A 1 2 - A 0 2 * A 1 1 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 2) 0
  have cf21 : A 2 1 = A 0 2 * A 1 0 - A 0 0 * A 1 2 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 2) 1
  have cf22 : A 2 2 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by simpa [cofactor3, mkMat3] using congr_fun (congr_fun hcof 2) 2
  have c00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 0) 0
  have c11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 1) 1
  have c22 : A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 2) 2
  have c01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 0) 1
  have c02 : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 0) 2
  have c12 : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun htr 1) 2
  have r00 : A 0 0 * A 0 0 + A 0 1 * A 0 1 + A 0 2 * A 0 2 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 0) 0
  have r11 : A 1 0 * A 1 0 + A 1 1 * A 1 1 + A 1 2 * A 1 2 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 1) 1
  have r22 : A 2 0 * A 2 0 + A 2 1 * A 2 1 + A 2 2 * A 2 2 = 1 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 2) 2
  have r01 : A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 0) 1
  have r02 : A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 0) 2
  have r12 : A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2 = 0 := by simpa [matMul3, matTrans3, idMat3, mkMat3] using congr_fun (congr_fun hrr 1) 2
  have hnorm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 - c ^ 2 := by
    dsimp [v, c, mkPt3]
    ring_nf at cf00 cf11 cf22 c00 c11 c22 ⊢
    linarith [c00, c11, c22, cf00, cf11, cf22]
  refine ⟨hnorm, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    (dsimp [v, c, mkPt3, idMat3, skewMat, matMul3, mkMat3];
     ring_nf at cf00 cf01 cf02 cf10 cf11 cf12 cf20 cf21 cf22 c00 c11 c22 c01 c02 c12 r00 r11 r22 r01 r02 r12 ⊢;
     linarith [cf00, cf01, cf02, cf10, cf11, cf12, cf20, cf21, cf22,
               c00, c11, c22, c01, c02, c12, r00, r11, r22, r01, r02, r12])

/-- Rational chord-to-angle upper bound on `[0, 1/2]`: `arcsin u ≤ u (1 + u²)`. -/
theorem arcsin_le_cubic_on_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.arcsin u ≤ u * (1 + u ^ 2) := by
  by_cases h0 : u = 0
  · subst h0; simp
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    let ψ : ℝ → ℝ := fun x => x * (1 + x ^ 2) - Real.arcsin x
    let η : ℝ → ℝ := fun x => ψ x - (ψ u / u) * x
    let η' : ℝ → ℝ := fun x => 1 + 3 * x ^ 2 - 1 / Real.sqrt (1 - x ^ 2) - ψ u / u
    have hη_cont : ContinuousOn η (Set.Icc 0 u) := by
      have hψc : Continuous ψ :=
        (continuous_id.mul (continuous_const.add (continuous_id.pow 2))).sub Real.continuous_arcsin
      exact (hψc.sub (continuous_const.mul continuous_id)).continuousOn
    have hη0 : η 0 = 0 := by simp [η, ψ]
    have hηu : η u = 0 := by
      dsimp [η]; field_simp [hu_ne]; ring
    have hη_d : ∀ x ∈ Set.Ioo 0 u, HasDerivAt η (η' x) x := by
      intro x hx
      have hxm1 : x ≠ -1 := by linarith [hx.1]
      have hxp1 : x ≠ 1 := by linarith [hx.2, hu1]
      have hpoly : HasDerivAt (fun y => y * (1 + y ^ 2)) (1 + 3 * x ^ 2) x := by
        have hsq := (hasDerivAt_id x).mul (hasDerivAt_id x)
        have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).add hsq)
        convert h1 using 1
        · ext y; change y * (1 + y ^ 2) = y * (1 + y * y); ring
        · simp; ring
      have harc := Real.hasDerivAt_arcsin hxm1 hxp1
      have hlin := (hasDerivAt_const x (ψ u / u)).mul (hasDerivAt_id x)
      convert (hpoly.sub harc).sub hlin using 1
      · ext y; rfl
      · change 1 + 3 * x ^ 2 - 1 / Real.sqrt (1 - x ^ 2) - ψ u / u = _
        simp
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_zero hu_pos hη_cont (by rw [hη0, hηu]) hη_d
    have hc_lt : c < 1 / 2 := lt_of_lt_of_le hc.2 hu1
    have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc_lt]
    have hsq_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr h1mc2
    have hprod_ge : 1 ≤ (1 + 3 * c ^ 2) * Real.sqrt (1 - c ^ 2) := by
      have hnn : 0 ≤ (1 + 3 * c ^ 2) * Real.sqrt (1 - c ^ 2) :=
        mul_nonneg (by nlinarith [sq_nonneg c]) (le_of_lt hsq_pos)
      have hsq_eq : ((1 + 3 * c ^ 2) * Real.sqrt (1 - c ^ 2)) ^ 2 = (1 + 3 * c ^ 2) ^ 2 * (1 - c ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt h1mc2)]
      have hpoly_ge : 1 ≤ (1 + 3 * c ^ 2) ^ 2 * (1 - c ^ 2) := by
        have hc2 : c ^ 2 ≤ 1 / 4 := by nlinarith [hc.1, hc_lt]
        have hc4 : c ^ 4 ≤ 1 / 16 := by nlinarith [hc2, sq_nonneg (c ^ 2)]
        have hident : (1 + 3 * c ^ 2) ^ 2 * (1 - c ^ 2) - 1 =
            c ^ 2 * (5 * (1 - 4 * c ^ 4) + 3 * c ^ 2 + 11 * c ^ 4) := by ring
        nlinarith [hident, sq_nonneg c, hc4]
      nlinarith [hnn, hsq_eq, hpoly_ge]
    have hdiv_le : 1 / Real.sqrt (1 - c ^ 2) ≤ 1 + 3 * c ^ 2 :=
      (div_le_iff₀ hsq_pos).mpr hprod_ge
    have hslope_nn : 0 ≤ ψ u / u := by dsimp [η'] at hc_eq; linarith
    have hψu_nn : 0 ≤ ψ u := by
      have := mul_nonneg hslope_nn (le_of_lt hu_pos)
      rwa [div_mul_cancel₀ _ hu_ne] at this
    dsimp [ψ] at hψu_nn
    linarith

private lemma rodriguesRot_of_skew_identities {A : Mat3} {c s : ℝ} {v : Pt3} (θ : ℝ)
    (hs_ne : s ≠ 0) (h1pc_ne : 1 + c ≠ 0)
    (hcos : Real.cos θ = c) (hsin : Real.sin θ = s) (hs_sq : s ^ 2 = 1 - c ^ 2)
    (hv_norm : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 - c ^ 2)
    (hv_mat : ∀ i j : Fin 3,
      (1 + c) * A i j =
        (1 + c) * (idMat3 i j + skewMat v i j) + matMul3 (skewMat v) (skewMat v) i j) :
    let w : Pt3 := fun i => v i / s
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧ rodriguesRot w θ = A := by
  intro w
  have hs2_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
  have hw_unit : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    dsimp [w]
    calc
      (v 0 / s) ^ 2 + (v 1 / s) ^ 2 + (v 2 / s) ^ 2
        = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / s ^ 2 := by ring
      _ = (1 - c ^ 2) / (1 - c ^ 2) := by rw [hv_norm, hs_sq]
      _ = 1 := div_self (by rw [← hs_sq]; exact hs2_ne)
  refine ⟨hw_unit, ?_⟩
  ext i j
  have hij := hv_mat i j
  have hskew_w : s * skewMat w i j = skewMat v i j := by
    fin_cases i <;> fin_cases j <;> (simp [skewMat, mkMat3, w]; try field_simp [hs_ne])
  have hskew2_w : matMul3 (skewMat w) (skewMat w) i j =
      matMul3 (skewMat v) (skewMat v) i j / s ^ 2 := by
    fin_cases i <;> fin_cases j <;> (simp [matMul3, skewMat, mkMat3, w]; try field_simp [hs_ne])
  dsimp [rodriguesRot]
  rw [hsin, hcos, hskew_w, hskew2_w, hs_sq]
  have h1mc2_fac : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
  have h1mc_ne : 1 - c ≠ 0 := by
    intro h0
    apply hs2_ne
    rw [hs_sq, h1mc2_fac, h0, zero_mul]
  have hcancel : (1 - c) * (matMul3 (skewMat v) (skewMat v) i j / (1 - c ^ 2)) =
      matMul3 (skewMat v) (skewMat v) i j / (1 + c) := by
    rw [h1mc2_fac]
    field_simp [h1mc_ne, h1pc_ne]
  rw [hcancel]
  apply mul_left_cancel₀ h1pc_ne
  have hmul : (1 + c) * (idMat3 i j + skewMat v i j + matMul3 (skewMat v) (skewMat v) i j / (1 + c)) =
      (1 + c) * (idMat3 i j + skewMat v i j) + matMul3 (skewMat v) (skewMat v) i j := by
    field_simp [h1pc_ne]
  rw [hmul, ← hij]

/-- **Frobenius-to-Rodrigues Bridge Theorem**: Any two rotations `R₀, R₁ ∈ SO(3)` satisfying
    `u² := ‖R₁ - R₀‖_F² / 8 ≤ 1/4` are linked by an explicit unit-axis Rodrigues step
    `R₁ = rodriguesRot w θ * R₀` with `0 ≤ θ` and `(1/8) θ² ≤ (1/2) u² (1 + u²)²`. -/
theorem exists_rodrigues_of_isSO3_frobenius_le {R0 R1 : Mat3}
    (hR0 : IsSO3 R0) (hR1 : IsSO3 R1)
    (hu2_le : frobSqDiff3 R1 R0 / 8 ≤ 1 / 4) :
    let u2 := frobSqDiff3 R1 R0 / 8
    ∃ (w : Pt3) (θ : ℝ),
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧
      0 ≤ θ ∧
      R1 = matMul3 (rodriguesRot w θ) R0 ∧
      (1 / 8) * θ ^ 2 ≤ (1 / 2) * u2 * (1 + u2) ^ 2 := by
  intro u2
  have hu2_def : u2 = frobSqDiff3 R1 R0 / 8 := rfl
  let A : Mat3 := matMul3 R1 (matTrans3 R0)
  have hA : IsSO3 A := isSO3_matMul3 hR1 (isSO3_trans hR0)
  have hR1_eq_AR0 : R1 = matMul3 A R0 := by
    calc
      R1 = matMul3 R1 idMat3 := (matMul3_idMat3_right R1).symm
      _ = matMul3 R1 (matMul3 (matTrans3 R0) R0) := by rw [isSO3_trans_mul_self hR0]
      _ = matMul3 A R0 := (matMul3_assoc R1 (matTrans3 R0) R0).symm
  have hu2_nn : 0 ≤ u2 := div_nonneg (frobSqDiff3_nonneg R1 R0) (by norm_num)
  have hfrob : frobSqDiff3 R1 R0 = 6 - 2 * (A 0 0 + A 1 1 + A 2 2) :=
    frobSqDiff3_eq_six_sub_two_trace hR1 hR0
  obtain ⟨hv_norm, hv_mat⟩ := isSO3_skewVec_identities hA
  set c : ℝ := (A 0 0 + A 1 1 + A 2 2 - 1) / 2 with hc_def
  set v : Pt3 := mkPt3 ((A 2 1 - A 1 2) / 2) ((A 0 2 - A 2 0) / 2) ((A 1 0 - A 0 1) / 2)
  have hc_eq : c = 1 - 2 * u2 := by
    rw [hc_def, hu2_def, hfrob]
    ring
  have h1pc_pos : 0 < 1 + c := by linarith [hc_eq, hu2_le]
  have h1pc_ne : 1 + c ≠ 0 := ne_of_gt h1pc_pos
  by_cases hu0 : u2 = 0
  · refine ⟨mkPt3 1 0 0, 0, ?_, le_rfl, ?_, ?_⟩
    · simp [mkPt3]
    · have hc1 : c = 1 := by linarith [hc_eq, hu0]
      have hv_zero_sum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
        have hvn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 - c ^ 2 := hv_norm
        rw [hvn, hc1]; ring
      have hv0 : v 0 = 0 := by nlinarith [hv_zero_sum, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv1 : v 1 = 0 := by nlinarith [hv_zero_sum, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [hv_zero_sum, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hA_id : A = idMat3 := by
        ext i j
        have hij : (1 + c) * A i j =
            (1 + c) * (idMat3 i j + skewMat v i j) + matMul3 (skewMat v) (skewMat v) i j := hv_mat i j
        have hsv : skewMat v = mkMat3 0 0 0 0 0 0 0 0 0 := by
          ext r s; fin_cases r <;> fin_cases s <;> simp [skewMat, mkMat3, hv0, hv1, hv2]
        rw [hc1, hsv] at hij
        fin_cases i <;> fin_cases j <;> (simp [matMul3, idMat3, mkMat3] at hij ⊢; linarith)
      rw [rodriguesRot_zero, ← hA_id, ← hR1_eq_AR0]
    · rw [hu0]; norm_num
  · have hu2_pos : 0 < u2 := lt_of_le_of_ne hu2_nn (Ne.symm hu0)
    set u : ℝ := Real.sqrt u2
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos
    have hu_nn : 0 ≤ u := le_of_lt hu_pos
    have hu_sq : u ^ 2 = u2 := Real.sq_sqrt hu2_nn
    have hu_le : u ≤ 1 / 2 := by
      have hsq_le : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hu_sq]; linarith [hu2_le]
      nlinarith [hu_nn, hsq_le]
    set θ : ℝ := 2 * Real.arcsin u with hθ_def
    have harcsin_nn : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr hu_nn
    have hθ_nn : 0 ≤ θ := by rw [hθ_def]; linarith
    have hsin_half : Real.sin (Real.arcsin u) = u :=
      Real.sin_arcsin (by linarith [hu_nn]) (by linarith [hu_le])
    have hcos_half : Real.cos (Real.arcsin u) = Real.sqrt (1 - u ^ 2) :=
      Real.cos_arcsin u
    have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [hu_sq, hu2_le]
    have hcos_half_pos : 0 < Real.cos (Real.arcsin u) := by
      rw [hcos_half]; exact Real.sqrt_pos.mpr h1mu2_pos
    have hsinθ : Real.sin θ = 2 * u * Real.cos (Real.arcsin u) := by
      rw [hθ_def, Real.sin_two_mul, hsin_half]
    have hsinθ_pos : 0 < Real.sin θ := by
      rw [hsinθ]; positivity
    have hsinθ_ne : Real.sin θ ≠ 0 := ne_of_gt hsinθ_pos
    have hcosθ : Real.cos θ = c := by
      rw [hθ_def, Real.cos_two_mul, hcos_half, Real.sq_sqrt (le_of_lt h1mu2_pos), hu_sq, hc_eq]
      ring
    have hsinθ_sq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq θ
      rw [hcosθ] at hcs
      linarith
    obtain ⟨hw_unit, hrod_eq_A⟩ := rodriguesRot_of_skew_identities θ
      hsinθ_ne h1pc_ne hcosθ rfl hsinθ_sq hv_norm hv_mat
    have hθ_bound : (1 / 8) * θ ^ 2 ≤ (1 / 2) * u2 * (1 + u2) ^ 2 := by
      have harc := arcsin_le_cubic_on_half hu_nn hu_le
      have hθ_le : θ ≤ 2 * (u * (1 + u ^ 2)) := by rw [hθ_def]; linarith
      have hrhs_nn : 0 ≤ 2 * (u * (1 + u ^ 2)) := by positivity
      have hθ2_le : θ ^ 2 ≤ (2 * (u * (1 + u ^ 2))) ^ 2 := by
        nlinarith [hθ_nn, hθ_le, hrhs_nn]
      calc
        (1 / 8) * θ ^ 2 ≤ (1 / 8) * (2 * (u * (1 + u ^ 2))) ^ 2 := by linarith
        _ = (1 / 2) * u ^ 2 * (1 + u ^ 2) ^ 2 := by ring
        _ = (1 / 2) * u2 * (1 + u2) ^ 2 := by rw [hu_sq]
    refine ⟨fun i => v i / Real.sin θ, θ, hw_unit, hθ_nn, ?_, hθ_bound⟩
    rw [hrod_eq_A, ← hR1_eq_AR0]

/-! ## Section 3: Geodesic Chord-Arc Bound & General Octree Block Swept Enclosure -/

theorem second_deriv_chord_deviation_bound {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hbound : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, |f'' ξ| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |f s - ((1 - s) * f 0 + s * f 1)| ≤ M / 8 := by
  have hs_quad : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  by_cases hs0 : s = 0
  · subst hs0; simp; linarith
  · by_cases hs1 : s = 1
    · subst hs1; simp; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      have hden_pos : 0 < s * (1 - s) := mul_pos hs_pos (by linarith)
      have hden : s * (1 - s) ≠ 0 := ne_of_gt hden_pos
      let K : ℝ := 2 * (f s - ((1 - s) * f 0 + s * f 1)) / (s * (1 - s))
      let φ : ℝ → ℝ := fun t => f t - ((1 - t) * f 0 + t * f 1) - (K / 2) * t * (1 - t)
      let φ' : ℝ → ℝ := fun t => f' t - (f 1 - f 0) - (K / 2) * (1 - 2 * t)
      let φ'' : ℝ → ℝ := fun t => f'' t + K
      have hφ : ∀ t, HasDerivAt φ (φ' t) t := by
        intro t
        have hlin : HasDerivAt (fun t => (1 - t) * f 0 + t * f 1) (f 1 - f 0) t := by
          have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hasDerivAt_const t (f 0))
          have h2 := (hasDerivAt_id t).mul (hasDerivAt_const t (f 1))
          convert h1.add h2 using 1
          · ext y; simp
          · simp; ring
        have hq : HasDerivAt (fun t => (K / 2) * t * (1 - t)) ((K / 2) * (1 - 2 * t)) t := by
          have h1 := (hasDerivAt_const t (K / 2)).mul (hasDerivAt_id t)
          have h2 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
          convert h1.mul h2 using 1
          · ext y; simp
          · simp; ring
        exact ((hf t).sub hlin).sub hq
      have hφ' : ∀ t, HasDerivAt φ' (φ'' t) t := by
        intro t
        have h1 := (hf' t).sub (hasDerivAt_const t (f 1 - f 0))
        have h2 := (hasDerivAt_const t (K / 2)).mul
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)))
        convert h1.sub h2 using 1
        · ext y; simp [φ']
        · simp [φ'']
      have hφ_cont : ∀ a b, ContinuousOn φ (Set.Icc a b) :=
        fun _ _ x _ => (hφ x).continuousAt.continuousWithinAt
      have hφ'_cont : ∀ a b, ContinuousOn φ' (Set.Icc a b) :=
        fun _ _ x _ => (hφ' x).continuousAt.continuousWithinAt
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ1 : φ 1 = 0 := by simp [φ]
      have hφs : φ s = 0 := by
        dsimp [φ, K]
        field_simp [hden]
        ring
      obtain ⟨c1, hc1, hc1_eq⟩ :=
        exists_hasDerivAt_eq_zero hs_pos (hφ_cont 0 s) (by rw [hφ0, hφs]) (fun x _ => hφ x)
      obtain ⟨c2, hc2, hc2_eq⟩ :=
        exists_hasDerivAt_eq_zero hs_lt1 (hφ_cont s 1) (by rw [hφs, hφ1]) (fun x _ => hφ x)
      have hc12 : c1 < c2 := lt_trans hc1.2 hc2.1
      obtain ⟨ξ, hξ, hξ_eq⟩ :=
        exists_hasDerivAt_eq_zero hc12 (hφ'_cont c1 c2) (by rw [hc1_eq, hc2_eq]) (fun x _ => hφ' x)
      have hξ_in : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hc1.1 hξ.1, lt_trans hξ.2 hc2.2⟩
      have hK_eq : K = -f'' ξ := by dsimp [φ''] at hξ_eq; linarith
      have hK_le : |K| ≤ M := by rw [hK_eq, abs_neg]; exact hbound ξ hξ_in
      have hrep : f s - ((1 - s) * f 0 + s * f 1) = K * (s * (1 - s) / 2) := by
        dsimp [K]; field_simp [hden]
      have hpos2 : 0 ≤ s * (1 - s) / 2 := by linarith
      rw [hrep, abs_mul, abs_of_nonneg hpos2]
      nlinarith

private lemma skew_row_amplitude_sq_le (w p : Pt3)
    (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) (m : Fin 3) :
    (matVec3 (skewMat w) p m) ^ 2 + (matVec3 (matMul3 (skewMat w) (skewMat w)) p m) ^ 2 ≤
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have hlag : (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) =
      (w 0 * p 0 + w 1 * p 1 + w 2 * p 2) ^ 2 +
      ((w 0 * p 1 - w 1 * p 0) ^ 2 + (w 1 * p 2 - w 2 * p 1) ^ 2 + (w 2 * p 0 - w 0 * p 2) ^ 2) := by
    ring
  have hcross_le :
      (w 0 * p 1 - w 1 * p 0) ^ 2 + (w 1 * p 2 - w 2 * p 1) ^ 2 + (w 2 * p 0 - w 0 * p 2) ^ 2 ≤
        p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    nlinarith [hlag, hw, sq_nonneg (w 0 * p 0 + w 1 * p 1 + w 2 * p 2)]
  fin_cases m
  · change (matVec3 (skewMat w) p 0) ^ 2 + (matVec3 (matMul3 (skewMat w) (skewMat w)) p 0) ^ 2 ≤ _
    have hid : (matVec3 (matMul3 (skewMat w) (skewMat w)) p 0) ^ 2 +
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (matVec3 (skewMat w) p 0) ^ 2 =
        (w 1 ^ 2 + w 2 ^ 2) *
          ((w 0 * p 1 - w 1 * p 0) ^ 2 + (w 1 * p 2 - w 2 * p 1) ^ 2 + (w 2 * p 0 - w 0 * p 2) ^ 2) := by
      simp only [matVec3, matMul3, skewMat, mkMat3]; ring
    rw [hw, one_mul] at hid
    have hs2 : w 1 ^ 2 + w 2 ^ 2 ≤ 1 := by nlinarith [hw, sq_nonneg (w 0)]
    nlinarith [hid, hcross_le, hs2,
      sq_nonneg (w 0 * p 1 - w 1 * p 0), sq_nonneg (w 1 * p 2 - w 2 * p 1), sq_nonneg (w 2 * p 0 - w 0 * p 2)]
  · change (matVec3 (skewMat w) p 1) ^ 2 + (matVec3 (matMul3 (skewMat w) (skewMat w)) p 1) ^ 2 ≤ _
    have hid : (matVec3 (matMul3 (skewMat w) (skewMat w)) p 1) ^ 2 +
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (matVec3 (skewMat w) p 1) ^ 2 =
        (w 0 ^ 2 + w 2 ^ 2) *
          ((w 0 * p 1 - w 1 * p 0) ^ 2 + (w 1 * p 2 - w 2 * p 1) ^ 2 + (w 2 * p 0 - w 0 * p 2) ^ 2) := by
      simp only [matVec3, matMul3, skewMat, mkMat3]; ring
    rw [hw, one_mul] at hid
    have hs2 : w 0 ^ 2 + w 2 ^ 2 ≤ 1 := by nlinarith [hw, sq_nonneg (w 1)]
    nlinarith [hid, hcross_le, hs2,
      sq_nonneg (w 0 * p 1 - w 1 * p 0), sq_nonneg (w 1 * p 2 - w 2 * p 1), sq_nonneg (w 2 * p 0 - w 0 * p 2)]
  · change (matVec3 (skewMat w) p 2) ^ 2 + (matVec3 (matMul3 (skewMat w) (skewMat w)) p 2) ^ 2 ≤ _
    have hid : (matVec3 (matMul3 (skewMat w) (skewMat w)) p 2) ^ 2 +
        (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (matVec3 (skewMat w) p 2) ^ 2 =
        (w 0 ^ 2 + w 1 ^ 2) *
          ((w 0 * p 1 - w 1 * p 0) ^ 2 + (w 1 * p 2 - w 2 * p 1) ^ 2 + (w 2 * p 0 - w 0 * p 2) ^ 2) := by
      simp only [matVec3, matMul3, skewMat, mkMat3]; ring
    rw [hw, one_mul] at hid
    have hs2 : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by nlinarith [hw, sq_nonneg (w 2)]
    nlinarith [hid, hcross_le, hs2,
      sq_nonneg (w 0 * p 1 - w 1 * p 0), sq_nonneg (w 1 * p 2 - w 2 * p 1), sq_nonneg (w 2 * p 0 - w 0 * p 2)]

theorem rodrigues_geodesic_chord_arc_bound {R0 : Mat3} (hR0 : IsSO3 R0)
    {w : Pt3} (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) (θ : ℝ) (t0 t1 q : Pt3)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (m : Fin 3) :
    let ts : Pt3 := fun i => (1 - s) * t0 i + s * t1 i
    let R1 : Mat3 := matMul3 (rodriguesRot w θ) R0
    let Rs : Mat3 := matMul3 (rodriguesRot w (s * θ)) R0
    |rigidMap Rs ts q m - ((1 - s) * rigidMap R0 t0 q m + s * rigidMap R1 t1 q m)| ≤
      (1 / 8) * θ ^ 2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
  intro ts R1 Rs
  let p : Pt3 := matVec3 R0 q
  let um : ℝ := matVec3 (skewMat w) p m
  let vm : ℝ := matVec3 (matMul3 (skewMat w) (skewMat w)) p m
  let rq : ℝ := Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
  let M : ℝ := θ ^ 2 * rq
  have hrq_nn : 0 ≤ rq := Real.sqrt_nonneg _
  have hM_nn : 0 ≤ M := mul_nonneg (sq_nonneg θ) hrq_nn
  let f : ℝ → ℝ := fun ξ => p m + Real.sin (ξ * θ) * um + (1 - Real.cos (ξ * θ)) * vm +
    ((1 - ξ) * t0 m + ξ * t1 m)
  let f' : ℝ → ℝ := fun ξ => θ * Real.cos (ξ * θ) * um + θ * Real.sin (ξ * θ) * vm + (t1 m - t0 m)
  let f'' : ℝ → ℝ := fun ξ => -(θ ^ 2) * (Real.sin (ξ * θ) * um - Real.cos (ξ * θ) * vm)
  have hf_eq : ∀ ξ, rigidMap (matMul3 (rodriguesRot w (ξ * θ)) R0)
      (fun i => (1 - ξ) * t0 i + ξ * t1 i) q m = f ξ := by
    intro ξ
    have hidp : matVec3 idMat3 p m = p m := by fin_cases m <;> simp [matVec3, idMat3, mkMat3]
    rw [rigidMap, matVec3_matMul3]
    have hrod : matVec3 (rodriguesRot w (ξ * θ)) p m =
        matVec3 idMat3 p m + Real.sin (ξ * θ) * um + (1 - Real.cos (ξ * θ)) * vm := by
      simp only [matVec3, rodriguesRot, um, vm]; ring
    rw [hrod, hidp]
  have hf0 : rigidMap R0 t0 q m = f 0 := by
    have h0 := hf_eq 0
    simpa [rodriguesRot_zero, matMul3_idMat3_left] using h0
  have hf1 : rigidMap R1 t1 q m = f 1 := by
    have h1 := hf_eq 1
    simpa [R1] using h1
  have hfs : rigidMap Rs ts q m = f s := hf_eq s
  have hf_d : ∀ ξ, HasDerivAt f (f' ξ) ξ := by
    intro ξ
    have harg : HasDerivAt (fun x => x * θ) θ ξ := by
      convert (hasDerivAt_id ξ).mul (hasDerivAt_const ξ θ) using 1
      · ext y; simp
      · simp
    have hsin := (Real.hasDerivAt_sin (ξ * θ)).comp ξ harg
    have hcos := (Real.hasDerivAt_cos (ξ * θ)).comp ξ harg
    have ht1 := ((hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ)).mul (hasDerivAt_const ξ (t0 m))
    have ht2 := (hasDerivAt_id ξ).mul (hasDerivAt_const ξ (t1 m))
    have hmain := (((hasDerivAt_const ξ (p m)).add (hsin.mul (hasDerivAt_const ξ um))).add
      (((hasDerivAt_const ξ (1 : ℝ)).sub hcos).mul (hasDerivAt_const ξ vm))).add (ht1.add ht2)
    convert hmain using 1
    · ext y; simp [f]
    · simp [f']; ring
  have hf'_d : ∀ ξ, HasDerivAt f' (f'' ξ) ξ := by
    intro ξ
    have harg : HasDerivAt (fun x => x * θ) θ ξ := by
      convert (hasDerivAt_id ξ).mul (hasDerivAt_const ξ θ) using 1
      · ext y; simp
      · simp
    have hsin := (Real.hasDerivAt_sin (ξ * θ)).comp ξ harg
    have hcos := (Real.hasDerivAt_cos (ξ * θ)).comp ξ harg
    have h1 := ((hasDerivAt_const ξ θ).mul hcos).mul (hasDerivAt_const ξ um)
    have h2 := ((hasDerivAt_const ξ θ).mul hsin).mul (hasDerivAt_const ξ vm)
    have hmain := (h1.add h2).add (hasDerivAt_const ξ (t1 m - t0 m))
    convert hmain using 1
    · ext y; simp [f']
    · simp [f'']; ring
  have hamp_sq : um ^ 2 + vm ^ 2 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    calc
      um ^ 2 + vm ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := skew_row_amplitude_sq_le w p hw m
      _ = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := isSO3_preserves_normSq hR0 q
  have hbound : ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, |f'' ξ| ≤ M := by
    intro ξ _
    have hcs := Real.cos_sq_add_sin_sq (ξ * θ)
    have htrig_sq : (Real.sin (ξ * θ) * um - Real.cos (ξ * θ) * vm) ^ 2 ≤ rq ^ 2 := by
      have hsum : (Real.sin (ξ * θ) * um - Real.cos (ξ * θ) * vm) ^ 2 +
          (Real.cos (ξ * θ) * um + Real.sin (ξ * θ) * vm) ^ 2 =
          (Real.cos (ξ * θ) ^ 2 + Real.sin (ξ * θ) ^ 2) * (um ^ 2 + vm ^ 2) := by ring
      have hrq_sq : rq ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)])
      nlinarith [hsum, hcs, hamp_sq, hrq_sq,
        sq_nonneg (Real.cos (ξ * θ) * um + Real.sin (ξ * θ) * vm)]
    have habs_le : |Real.sin (ξ * θ) * um - Real.cos (ξ * θ) * vm| ≤ rq := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrq_nn]
      exact Real.sqrt_le_sqrt htrig_sq
    dsimp [f'', M]
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg θ)]
    exact mul_le_mul_of_nonneg_left habs_le (sq_nonneg θ)
  rw [hfs, hf0, hf1]
  have hmain := second_deriv_chord_deviation_bound hM_nn hf_d hf'_d hbound hs
  dsimp [M, rq] at hmain
  linarith

/-- Closed octree block `[jx/N, (jx+b)/N] × [jy/N, (jy+b)/N] × [jz/N, (jz+b)/N]`. -/
def blockCube (N b : ℕ) (v : VoxelIdx) : Set Pt3 :=
  {q | (v.1 : ℝ) / (N : ℝ) ≤ q 0 ∧ q 0 ≤ ((v.1 : ℝ) + (b : ℝ)) / (N : ℝ) ∧
       (v.2.1 : ℝ) / (N : ℝ) ≤ q 1 ∧ q 1 ≤ ((v.2.1 : ℝ) + (b : ℝ)) / (N : ℝ) ∧
       (v.2.2 : ℝ) / (N : ℝ) ≤ q 2 ∧ q 2 ≤ ((v.2.2 : ℝ) + (b : ℝ)) / (N : ℝ)}

/-- Unit voxel cube `b = 1`. -/
def voxelCube (N : ℕ) (v : VoxelIdx) : Set Pt3 :=
  blockCube N 1 v

theorem voxelCube_subset_blockCube (N b : ℕ) (v u : VoxelIdx) (hN : 0 < N)
    (hx0 : v.1 ≤ u.1) (hx1 : u.1 + 1 ≤ v.1 + (b : ℤ))
    (hy0 : v.2.1 ≤ u.2.1) (hy1 : u.2.1 + 1 ≤ v.2.1 + (b : ℤ))
    (hz0 : v.2.2 ≤ u.2.2) (hz1 : u.2.2 + 1 ≤ v.2.2 + (b : ℤ)) :
    voxelCube N u ⊆ blockCube N b v := by
  intro q hq
  simp only [voxelCube, blockCube, Nat.cast_one] at hq ⊢
  rcases hq with ⟨qx0, qx1, qy0, qy1, qz0, qz1⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx0' : (v.1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hx0
  have hx1' : (u.1 : ℝ) + 1 ≤ (v.1 : ℝ) + (b : ℝ) := by exact_mod_cast hx1
  have hy0' : (v.2.1 : ℝ) ≤ (u.2.1 : ℝ) := by exact_mod_cast hy0
  have hy1' : (u.2.1 : ℝ) + 1 ≤ (v.2.1 : ℝ) + (b : ℝ) := by exact_mod_cast hy1
  have hz0' : (v.2.2 : ℝ) ≤ (u.2.2 : ℝ) := by exact_mod_cast hz0
  have hz1' : (u.2.2 : ℝ) + 1 ≤ (v.2.2 : ℝ) + (b : ℝ) := by exact_mod_cast hz1
  refine ⟨le_trans (div_le_div_of_nonneg_right hx0' (le_of_lt hNr)) qx0,
          le_trans qx1 (div_le_div_of_nonneg_right hx1' (le_of_lt hNr)),
          le_trans (div_le_div_of_nonneg_right hy0' (le_of_lt hNr)) qy0,
          le_trans qy1 (div_le_div_of_nonneg_right hy1' (le_of_lt hNr)),
          le_trans (div_le_div_of_nonneg_right hz0' (le_of_lt hNr)) qz0,
          le_trans qz1 (div_le_div_of_nonneg_right hz1' (le_of_lt hNr))⟩

def blockCenter (N b : ℕ) (v : VoxelIdx) : Pt3 :=
  mkPt3 (((v.1 : ℝ) + (b : ℝ) / 2) / (N : ℝ))
        (((v.2.1 : ℝ) + (b : ℝ) / 2) / (N : ℝ))
        (((v.2.2 : ℝ) + (b : ℝ) / 2) / (N : ℝ))

def blockRadiusMax (N b : ℕ) (v : VoxelIdx) : ℝ :=
  let hw := (b : ℝ) / (2 * (N : ℝ))
  let c := blockCenter N b v
  Real.sqrt ((|c 0| + hw) ^ 2 + (|c 1| + hw) ^ 2 + (|c 2| + hw) ^ 2)

def blockRowL1Pad (N b : ℕ) (R : Mat3) (m : Fin 3) : ℝ :=
  ((b : ℝ) / (2 * (N : ℝ))) * (|R m 0| + |R m 1| + |R m 2|)

theorem row_l1_block_support_bound {N : ℕ} (hN : 0 < N) (b : ℕ) (v : VoxelIdx)
    (R : Mat3) (t : Pt3) {q : Pt3} (hq : q ∈ blockCube N b v) (m : Fin 3) :
    |rigidMap R t q m - rigidMap R t (blockCenter N b v) m| ≤ blockRowL1Pad N b R m := by
  rcases hq with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
  let c := blockCenter N b v
  have hdx : |q 0 - c 0| ≤ (b : ℝ) / (2 * (N : ℝ)) := by
    dsimp [c, blockCenter, mkPt3]
    rw [abs_le]; constructor <;> (field_simp [hNne] at hx0 hx1 ⊢; linarith)
  have hdy : |q 1 - c 1| ≤ (b : ℝ) / (2 * (N : ℝ)) := by
    dsimp [c, blockCenter, mkPt3]
    rw [abs_le]; constructor <;> (field_simp [hNne] at hy0 hy1 ⊢; linarith)
  have hdz : |q 2 - c 2| ≤ (b : ℝ) / (2 * (N : ℝ)) := by
    dsimp [c, blockCenter, mkPt3]
    rw [abs_le]; constructor <;> (field_simp [hNne] at hz0 hz1 ⊢; linarith)
  have hdiff : rigidMap R t q m - rigidMap R t c m =
      R m 0 * (q 0 - c 0) + R m 1 * (q 1 - c 1) + R m 2 * (q 2 - c 2) := by
    simp only [rigidMap, matVec3]; ring
  rw [hdiff]
  have htri1 := abs_add_le (R m 0 * (q 0 - c 0) + R m 1 * (q 1 - c 1)) (R m 2 * (q 2 - c 2))
  have htri2 := abs_add_le (R m 0 * (q 0 - c 0)) (R m 1 * (q 1 - c 1))
  rw [abs_mul] at htri1
  rw [abs_mul, abs_mul] at htri2
  have hm0 := mul_le_mul_of_nonneg_left hdx (abs_nonneg (R m 0))
  have hm1 := mul_le_mul_of_nonneg_left hdy (abs_nonneg (R m 1))
  have hm2 := mul_le_mul_of_nonneg_left hdz (abs_nonneg (R m 2))
  dsimp [blockRowL1Pad]
  linarith

theorem norm_le_blockRadiusMax {N : ℕ} (hN : 0 < N) {b : ℕ} {v : VoxelIdx} {q : Pt3}
    (hq : q ∈ blockCube N b v) :
    Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) ≤ blockRadiusMax N b v := by
  rcases hq with ⟨hx0, hx1, hy0, hy1, hz0, hz1⟩
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
  let hw := (b : ℝ) / (2 * (N : ℝ))
  let c := blockCenter N b v
  have hhw_nn : 0 ≤ hw := by dsimp [hw]; positivity
  have hdx : |q 0| ≤ |c 0| + hw := by
    have h1 : |q 0 - c 0| ≤ hw := by
      dsimp [c, blockCenter, mkPt3, hw]
      rw [abs_le]; constructor <;> (field_simp [hNne] at hx0 hx1 ⊢; linarith)
    have h2 := abs_add_le (q 0 - c 0) (c 0)
    ring_nf at h2 ⊢
    linarith
  have hdy : |q 1| ≤ |c 1| + hw := by
    have h1 : |q 1 - c 1| ≤ hw := by
      dsimp [c, blockCenter, mkPt3, hw]
      rw [abs_le]; constructor <;> (field_simp [hNne] at hy0 hy1 ⊢; linarith)
    have h2 := abs_add_le (q 1 - c 1) (c 1)
    ring_nf at h2 ⊢
    linarith
  have hdz : |q 2| ≤ |c 2| + hw := by
    have h1 : |q 2 - c 2| ≤ hw := by
      dsimp [c, blockCenter, mkPt3, hw]
      rw [abs_le]; constructor <;> (field_simp [hNne] at hz0 hz1 ⊢; linarith)
    have h2 := abs_add_le (q 2 - c 2) (c 2)
    ring_nf at h2 ⊢
    linarith
  unfold blockRadiusMax
  apply Real.sqrt_le_sqrt
  have sx : q 0 ^ 2 ≤ (|c 0| + hw) ^ 2 := by nlinarith [abs_nonneg (q 0), sq_abs (q 0), hdx]
  have sy : q 1 ^ 2 ≤ (|c 1| + hw) ^ 2 := by nlinarith [abs_nonneg (q 1), sq_abs (q 1), hdy]
  have sz : q 2 ^ 2 ≤ (|c 2| + hw) ^ 2 := by nlinarith [abs_nonneg (q 2), sq_abs (q 2), hdz]
  dsimp [c, hw] at sx sy sz
  linarith

theorem sweptBlock_fastK4_encloses_geodesic {N : ℕ} (hN : 0 < N) (b : ℕ) (v : VoxelIdx)
    {R0 R1 : Mat3} (hR0 : IsSO3 R0) {w : Pt3} (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1)
    (θ : ℝ) (hR1 : R1 = matMul3 (rodriguesRot w θ) R0)
    (t0 t1 : Pt3) {B : Box3} {pad : ℝ}
    (hpad_ge : (1 / 8) * θ ^ 2 * blockRadiusMax N b v ≤ pad)
    (hxl : B.xl ≤ min (rigidMap R0 t0 (blockCenter N b v) 0 - blockRowL1Pad N b R0 0)
                      (rigidMap R1 t1 (blockCenter N b v) 0 - blockRowL1Pad N b R1 0) - pad)
    (hxh : max (rigidMap R0 t0 (blockCenter N b v) 0 + blockRowL1Pad N b R0 0)
               (rigidMap R1 t1 (blockCenter N b v) 0 + blockRowL1Pad N b R1 0) + pad ≤ B.xh)
    (hyl : B.yl ≤ min (rigidMap R0 t0 (blockCenter N b v) 1 - blockRowL1Pad N b R0 1)
                      (rigidMap R1 t1 (blockCenter N b v) 1 - blockRowL1Pad N b R1 1) - pad)
    (hyh : max (rigidMap R0 t0 (blockCenter N b v) 1 + blockRowL1Pad N b R0 1)
               (rigidMap R1 t1 (blockCenter N b v) 1 + blockRowL1Pad N b R1 1) + pad ≤ B.yh)
    (hzl : B.zl ≤ min (rigidMap R0 t0 (blockCenter N b v) 2 - blockRowL1Pad N b R0 2)
                      (rigidMap R1 t1 (blockCenter N b v) 2 - blockRowL1Pad N b R1 2) - pad)
    (hzh : max (rigidMap R0 t0 (blockCenter N b v) 2 + blockRowL1Pad N b R0 2)
               (rigidMap R1 t1 (blockCenter N b v) 2 + blockRowL1Pad N b R1 2) + pad ≤ B.zh)
    (hfast : BoxFastK4 B) :
    ∀ q ∈ blockCube N b v, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      rigidMap (matMul3 (rodriguesRot w (s * θ)) R0)
        (fun i => (1 - s) * t0 i + s * t1 i) q ∈ CorridorK4 := by
  intro q hq s hs
  have hB_sub : boxSet B ⊆ CorridorK4 :=
    (k4_eightCorner_exactness_theorem B).mpr ((k4_boxCorners_iff_fast6 B).mpr hfast)
  apply hB_sub
  subst hR1
  let R1' := matMul3 (rodriguesRot w θ) R0
  have hcoord : ∀ m : Fin 3,
      min (rigidMap R0 t0 (blockCenter N b v) m - blockRowL1Pad N b R0 m)
          (rigidMap R1' t1 (blockCenter N b v) m - blockRowL1Pad N b R1' m) - pad ≤
        rigidMap (matMul3 (rodriguesRot w (s * θ)) R0) (fun i => (1 - s) * t0 i + s * t1 i) q m ∧
      rigidMap (matMul3 (rodriguesRot w (s * θ)) R0) (fun i => (1 - s) * t0 i + s * t1 i) q m ≤
        max (rigidMap R0 t0 (blockCenter N b v) m + blockRowL1Pad N b R0 m)
            (rigidMap R1' t1 (blockCenter N b v) m + blockRowL1Pad N b R1' m) + pad := by
    intro m
    have hgeo := rodrigues_geodesic_chord_arc_bound hR0 hw θ t0 t1 q hs m
    have hrm := norm_le_blockRadiusMax hN hq
    have hpad_q : (1 / 8) * θ ^ 2 * Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) ≤ pad :=
      le_trans (mul_le_mul_of_nonneg_left hrm (by positivity)) hpad_ge
    have hsup0 := abs_le.mp (row_l1_block_support_bound hN b v R0 t0 hq m)
    have hsup1 := abs_le.mp (row_l1_block_support_bound hN b v R1' t1 hq m)
    have hgeo' := abs_le.mp (le_trans hgeo hpad_q)
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
    have hmin0 := min_le_left (rigidMap R0 t0 (blockCenter N b v) m - blockRowL1Pad N b R0 m)
                              (rigidMap R1' t1 (blockCenter N b v) m - blockRowL1Pad N b R1' m)
    have hmin1 := min_le_right (rigidMap R0 t0 (blockCenter N b v) m - blockRowL1Pad N b R0 m)
                               (rigidMap R1' t1 (blockCenter N b v) m - blockRowL1Pad N b R1' m)
    have hmax0 := le_max_left (rigidMap R0 t0 (blockCenter N b v) m + blockRowL1Pad N b R0 m)
                              (rigidMap R1' t1 (blockCenter N b v) m + blockRowL1Pad N b R1' m)
    have hmax1 := le_max_right (rigidMap R0 t0 (blockCenter N b v) m + blockRowL1Pad N b R0 m)
                               (rigidMap R1' t1 (blockCenter N b v) m + blockRowL1Pad N b R1' m)
    constructor <;> nlinarith
  exact ⟨le_trans hxl (hcoord 0).1, le_trans (hcoord 0).2 hxh,
         le_trans hyl (hcoord 1).1, le_trans (hcoord 1).2 hyh,
         le_trans hzl (hcoord 2).1, le_trans (hcoord 2).2 hzh⟩

theorem endpointBlock_subset_chamberSX {N : ℕ} (hN : 0 < N) (b : ℕ) (v : VoxelIdx)
    (R : Mat3) (t : Pt3)
    (hxh : rigidMap R t (blockCenter N b v) 0 + blockRowL1Pad N b R 0 ≤ 0)
    (hyl : 0 ≤ rigidMap R t (blockCenter N b v) 1 - blockRowL1Pad N b R 1)
    (hyh : rigidMap R t (blockCenter N b v) 1 + blockRowL1Pad N b R 1 ≤ 1)
    (hzl : 0 ≤ rigidMap R t (blockCenter N b v) 2 - blockRowL1Pad N b R 2)
    (hzh : rigidMap R t (blockCenter N b v) 2 + blockRowL1Pad N b R 2 ≤ 1) :
    ∀ q ∈ blockCube N b v, rigidMap R t q ∈ ChamberSX := by
  intro q hq
  have h0 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 0)
  have h1 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 1)
  have h2 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 2)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem endpointBlock_subset_chamberSZExit {N : ℕ} (hN : 0 < N) (b : ℕ) (v : VoxelIdx)
    (R : Mat3) (t : Pt3)
    (hxl : 0 ≤ rigidMap R t (blockCenter N b v) 0 - blockRowL1Pad N b R 0)
    (hxh : rigidMap R t (blockCenter N b v) 0 + blockRowL1Pad N b R 0 ≤ 1)
    (hyl : 5 ≤ rigidMap R t (blockCenter N b v) 1 - blockRowL1Pad N b R 1)
    (hyh : rigidMap R t (blockCenter N b v) 1 + blockRowL1Pad N b R 1 ≤ 6)
    (hzl : 1 ≤ rigidMap R t (blockCenter N b v) 2 - blockRowL1Pad N b R 2) :
    ∀ q ∈ blockCube N b v, rigidMap R t q ∈ ChamberSZExit := by
  intro q hq
  have h0 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 0)
  have h1 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 1)
  have h2 := abs_le.mp (row_l1_block_support_bound hN b v R t hq 2)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Section 4: Polycube Compactness, Topological Connectedness, 3D Volume, & Continuous `SE(3)` Motion -/

def voxelCoord (v : VoxelIdx) (i : Fin 3) : ℤ :=
  match i with
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

theorem voxelCoord_injective {u v : VoxelIdx} (h : ∀ i : Fin 3, voxelCoord u i = voxelCoord v i) :
    u = v := by
  rcases u with ⟨ux, uy, uz⟩
  rcases v with ⟨vx, vy, vz⟩
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [voxelCoord] at h0 h1 h2
  simp [h0, h1, h2]

def bodySet (N : ℕ) (V : Finset VoxelIdx) : Set Pt3 :=
  ⋃ v ∈ V, voxelCube N v

theorem voxelCube_eq_univ_pi (N : ℕ) (v : VoxelIdx) :
    voxelCube N v =
      Set.univ.pi (fun i : Fin 3 =>
        Set.Icc ((voxelCoord v i : ℝ) / (N : ℝ)) (((voxelCoord v i : ℝ) + 1) / (N : ℝ))) := by
  ext q
  simp only [voxelCube, blockCube, Nat.cast_one, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
    Set.mem_Icc, true_imp_iff]
  constructor
  · intro ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ i
    fin_cases i <;> simp [voxelCoord, h0a, h0b, h1a, h1b, h2a, h2b]
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp [voxelCoord] at h0 h1 h2
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩

theorem isCompact_voxelCube (N : ℕ) (v : VoxelIdx) : IsCompact (voxelCube N v) := by
  rw [voxelCube_eq_univ_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem isCompact_bodySet (N : ℕ) (V : Finset VoxelIdx) : IsCompact (bodySet N V) :=
  V.finite_toSet.isCompact_biUnion (fun v _ => isCompact_voxelCube N v)

theorem measurableSet_voxelCube (N : ℕ) (v : VoxelIdx) : MeasurableSet (voxelCube N v) := by
  rw [voxelCube_eq_univ_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem convex_voxelCube (N : ℕ) (v : VoxelIdx) : Convex ℝ (voxelCube N v) := by
  rw [voxelCube_eq_univ_pi]
  exact convex_pi (fun _ _ => convex_Icc _ _)

theorem blockCenter_one_mem_voxelCube {N : ℕ} (hN : 0 < N) (v : VoxelIdx) :
    blockCenter N 1 v ∈ voxelCube N v := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [voxelCube, blockCube, blockCenter, mkPt3, Nat.cast_one, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply div_le_div_of_nonneg_right _ (le_of_lt hNr); linarith)

theorem isConnected_voxelCube {N : ℕ} (hN : 0 < N) (v : VoxelIdx) :
    IsConnected (voxelCube N v) :=
  (convex_voxelCube N v).isConnected ⟨blockCenter N 1 v, blockCenter_one_mem_voxelCube hN v⟩

def AreFaceAdjacent6 (u v : VoxelIdx) : Prop :=
  |u.1 - v.1| + |u.2.1 - v.2.1| + |u.2.2 - v.2.2| = 1

def IsFaceConnected6 (V : Finset VoxelIdx) : Prop :=
  V.Nonempty ∧
  ∀ u ∈ V, ∀ v ∈ V,
    ∃ path : List VoxelIdx,
      path.head? = some u ∧
      path.getLast? = some v ∧
      (∀ w ∈ path, w ∈ V) ∧
      path.IsChain AreFaceAdjacent6

private lemma faceAdj_inter_nonempty {N : ℕ} (hN : 0 < N) {u v : VoxelIdx}
    (hadj : AreFaceAdjacent6 u v) :
    ∃ p : Pt3, p ∈ voxelCube N u ∧ p ∈ voxelCube N v := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have habs0 : |u.1 - v.1| ≤ 1 := by
    unfold AreFaceAdjacent6 at hadj
    have h1 := abs_nonneg (u.2.1 - v.2.1)
    have h2 := abs_nonneg (u.2.2 - v.2.2)
    omega
  have habs1 : |u.2.1 - v.2.1| ≤ 1 := by
    unfold AreFaceAdjacent6 at hadj
    have h0 := abs_nonneg (u.1 - v.1)
    have h2 := abs_nonneg (u.2.2 - v.2.2)
    omega
  have habs2 : |u.2.2 - v.2.2| ≤ 1 := by
    unfold AreFaceAdjacent6 at hadj
    have h0 := abs_nonneg (u.1 - v.1)
    have h1 := abs_nonneg (u.2.1 - v.2.1)
    omega
  have hx : -1 ≤ (u.1 : ℝ) - (v.1 : ℝ) ∧ (u.1 : ℝ) - (v.1 : ℝ) ≤ 1 := by
    have h := abs_le.mp habs0
    constructor <;> exact_mod_cast (by omega : _)
  have hy : -1 ≤ (u.2.1 : ℝ) - (v.2.1 : ℝ) ∧ (u.2.1 : ℝ) - (v.2.1 : ℝ) ≤ 1 := by
    have h := abs_le.mp habs1
    constructor <;> exact_mod_cast (by omega : _)
  have hz : -1 ≤ (u.2.2 : ℝ) - (v.2.2 : ℝ) ∧ (u.2.2 : ℝ) - (v.2.2 : ℝ) ≤ 1 := by
    have h := abs_le.mp habs2
    constructor <;> exact_mod_cast (by omega : _)
  let p : Pt3 := mkPt3
    (((u.1 : ℝ) + (v.1 : ℝ) + 1) / (2 * (N : ℝ)))
    (((u.2.1 : ℝ) + (v.2.1 : ℝ) + 1) / (2 * (N : ℝ)))
    (((u.2.2 : ℝ) + (v.2.2 : ℝ) + 1) / (2 * (N : ℝ)))
  have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  refine ⟨p, ?_, ?_⟩
  · simp only [p, voxelCube, blockCube, mkPt3, Nat.cast_one, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  · simp only [p, voxelCube, blockCube, mkPt3, Nat.cast_one, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)

private lemma isPreconnected_list_union {N : ℕ} (hN : 0 < N) :
    ∀ (path : List VoxelIdx), path ≠ [] → path.IsChain AreFaceAdjacent6 →
      IsPreconnected (⋃ w ∈ path, voxelCube N w)
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
      have heq : (⋃ w ∈ ([a] : List VoxelIdx), voxelCube N w) = voxelCube N a := by simp
      rw [heq]
      exact (isConnected_voxelCube hN a).isPreconnected
  | a :: b :: tl, _, hchain => by
      rw [List.isChain_cons_cons] at hchain
      obtain ⟨hadj, htail⟩ := hchain
      have ih := isPreconnected_list_union hN (b :: tl) (List.cons_ne_nil b tl) htail
      obtain ⟨p, hpa, hpb⟩ := faceAdj_inter_nonempty hN hadj
      have hpb_rest : p ∈ ⋃ w ∈ (b :: tl : List VoxelIdx), voxelCube N w :=
        Set.mem_biUnion (List.mem_cons_self) hpb
      have heq : (⋃ w ∈ (a :: b :: tl : List VoxelIdx), voxelCube N w) =
          voxelCube N a ∪ (⋃ w ∈ (b :: tl : List VoxelIdx), voxelCube N w) := by
        ext q; simp
      rw [heq]
      exact IsPreconnected.union p hpa hpb_rest (isConnected_voxelCube hN a).isPreconnected ih

/-- **Topological Connectedness Theorem**: 6-neighbor combinatorial face-connectivity of the
    integer voxel set implies Euclidean topological connectedness (`IsConnected`) of the solid
    polycube `bodySet N V ⊂ ℝ³`. -/
theorem isConnected_bodySet_of_isFaceConnected6 {N : ℕ} (hN : 0 < N) {V : Finset VoxelIdx}
    (hfc : IsFaceConnected6 V) :
    IsConnected (bodySet N V) := by
  rcases hfc with ⟨⟨v0, hv0⟩, hpaths⟩
  refine ⟨⟨blockCenter N 1 v0, Set.mem_biUnion hv0 (blockCenter_one_mem_voxelCube hN v0)⟩, ?_⟩
  intro U W hU hW hcov ⟨x, hxB, hxU⟩ ⟨y, hyB, hyW⟩
  obtain ⟨u, huV, hxu⟩ := Set.mem_iUnion₂.mp hxB
  obtain ⟨v, hvV, hyv⟩ := Set.mem_iUnion₂.mp hyB
  obtain ⟨path, hhead, hlast, hsub, hchain⟩ := hpaths u huV v hvV
  have hne : path ≠ [] := by
    intro hnil; subst hnil; simp at hhead
  have hu_mem : u ∈ path := List.mem_of_head? hhead
  have hv_mem : v ∈ path := List.mem_of_getLast? hlast
  let S : Set Pt3 := ⋃ w ∈ path, voxelCube N w
  have hS_sub : S ⊆ bodySet N V := by
    intro q hq
    obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_biUnion (hsub w hw) hqw
  have hS_pre : IsPreconnected S := isPreconnected_list_union hN path hne hchain
  have hS_U : (S ∩ U).Nonempty := ⟨x, Set.mem_biUnion hu_mem hxu, hxU⟩
  have hS_W : (S ∩ W).Nonempty := ⟨y, Set.mem_biUnion hv_mem hyv, hyW⟩
  obtain ⟨z, hzS, hzUW⟩ := hS_pre U W hU hW (Set.Subset.trans hS_sub hcov) hS_U hS_W
  exact ⟨z, hS_sub hzS, hzUW⟩

/-! ### Exact 3D Lebesgue Volume of `bodySet N V` -/

private def voxelCubeIco (N : ℕ) (v : VoxelIdx) : Set Pt3 :=
  Set.univ.pi (fun i : Fin 3 =>
    Set.Ico ((voxelCoord v i : ℝ) / (N : ℝ)) (((voxelCoord v i : ℝ) + 1) / (N : ℝ)))

private def voxelUpperFace (N : ℕ) (v : VoxelIdx) (i : Fin 3) : Set Pt3 :=
  Set.univ.pi (fun j : Fin 3 =>
    if j = i then
      Set.Icc (((voxelCoord v i : ℝ) + 1) / (N : ℝ)) (((voxelCoord v i : ℝ) + 1) / (N : ℝ))
    else
      Set.Icc ((voxelCoord v j : ℝ) / (N : ℝ)) (((voxelCoord v j : ℝ) + 1) / (N : ℝ)))

private lemma voxelCubeIco_subset_voxelCube (N : ℕ) (v : VoxelIdx) :
    voxelCubeIco N v ⊆ voxelCube N v := by
  rw [voxelCube_eq_univ_pi]
  intro q hq i hi
  exact Set.Ico_subset_Icc_self (hq i hi)

private lemma measurableSet_voxelCubeIco (N : ℕ) (v : VoxelIdx) :
    MeasurableSet (voxelCubeIco N v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

private lemma disjoint_voxelCubeIco {N : ℕ} (hN : 0 < N) {u v : VoxelIdx} (huv : u ≠ v) :
    Disjoint (voxelCubeIco N u) (voxelCubeIco N v) := by
  rw [Set.disjoint_left]
  intro q hqu hqv
  apply huv
  apply voxelCoord_injective
  intro i
  by_contra hne
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hu_i := hqu i (Set.mem_univ i)
  have hv_i := hqv i (Set.mem_univ i)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (voxelCoord u i : ℝ) + 1 ≤ (voxelCoord v i : ℝ) := by
      have : voxelCoord u i + 1 ≤ voxelCoord v i := by omega
      exact_mod_cast this
    have hdiv : ((voxelCoord u i : ℝ) + 1) / (N : ℝ) ≤ (voxelCoord v i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hle (le_of_lt hNr)
    linarith [hu_i.2, hv_i.1]
  · have hle : (voxelCoord v i : ℝ) + 1 ≤ (voxelCoord u i : ℝ) := by
      have : voxelCoord v i + 1 ≤ voxelCoord u i := by omega
      exact_mod_cast this
    have hdiv : ((voxelCoord v i : ℝ) + 1) / (N : ℝ) ≤ (voxelCoord u i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hle (le_of_lt hNr)
    linarith [hv_i.2, hu_i.1]

private lemma volume_voxelCubeIco {N : ℕ} (hN : 0 < N) (v : VoxelIdx) :
    MeasureTheory.volume (voxelCubeIco N v) = (ENNReal.ofReal (1 / (N : ℝ))) ^ 3 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
  unfold voxelCubeIco
  rw [MeasureTheory.volume_pi_pi]
  have hterm : ∀ i : Fin 3,
      MeasureTheory.volume (Set.Ico ((voxelCoord v i : ℝ) / (N : ℝ))
        (((voxelCoord v i : ℝ) + 1) / (N : ℝ))) = ENNReal.ofReal (1 / (N : ℝ)) := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    field_simp [hNne]
    ring
  simp [hterm, pow_three]

private lemma volume_voxelUpperFace_zero (N : ℕ) (v : VoxelIdx) (i : Fin 3) :
    MeasureTheory.volume (voxelUpperFace N v i) = 0 := by
  unfold voxelUpperFace
  rw [MeasureTheory.volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

private lemma voxelCube_subset_ico_union_faces (N : ℕ) (v : VoxelIdx) :
    voxelCube N v ⊆
      voxelCubeIco N v ∪ (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2) := by
  rw [voxelCube_eq_univ_pi]
  intro q hq
  by_cases hico : ∀ i : Fin 3, q i < ((voxelCoord v i : ℝ) + 1) / (N : ℝ)
  · left
    intro i _
    exact ⟨(hq i (Set.mem_univ i)).1, hico i⟩
  · right
    simp only [not_forall, not_lt] at hico
    obtain ⟨i, hi_ge⟩ := hico
    have hi_eq : q i = ((voxelCoord v i : ℝ) + 1) / (N : ℝ) :=
      le_antisymm (hq i (Set.mem_univ i)).2 hi_ge
    have hmem_face : q ∈ voxelUpperFace N v i := by
      intro j _
      by_cases hji : j = i
      · subst hji; simp [hi_eq]
      · simp [hji, hq j (Set.mem_univ j)]
    fin_cases i
    · exact Or.inl (Or.inl hmem_face)
    · exact Or.inl (Or.inr hmem_face)
    · exact Or.inr hmem_face

/-- **Exact 3D Lebesgue Volume Theorem**: The 3D Lebesgue measure of the solid polycube
    `bodySet N V = ⋃ v ∈ V, voxelCube N v` equals `|V| · (1 / N)³`. -/
theorem volume_bodySet_eq {N : ℕ} (hN : 0 < N) (V : Finset VoxelIdx) :
    MeasureTheory.volume (bodySet N V) =
      (V.card : ENNReal) * (ENNReal.ofReal (1 / (N : ℝ))) ^ 3 := by
  have hpair : (V : Set VoxelIdx).PairwiseDisjoint (voxelCubeIco N) :=
    fun _ _ _ _ huv => disjoint_voxelCubeIco hN huv
  have hvol_ico : MeasureTheory.volume (⋃ v ∈ V, voxelCubeIco N v) =
      (V.card : ENNReal) * (ENNReal.ofReal (1 / (N : ℝ))) ^ 3 := by
    rw [MeasureTheory.measure_biUnion_finset hpair (fun v _ => measurableSet_voxelCubeIco N v)]
    simp [volume_voxelCubeIco hN]
  apply le_antisymm
  · have hsub : bodySet N V ⊆
        (⋃ v ∈ V, voxelCubeIco N v) ∪
        (⋃ v ∈ V, (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2)) := by
      intro q hq
      obtain ⟨v, hvV, hqv⟩ := Set.mem_iUnion₂.mp hq
      rcases voxelCube_subset_ico_union_faces N v hqv with h1 | h2
      · exact Or.inl (Set.mem_biUnion hvV h1)
      · exact Or.inr (Set.mem_biUnion hvV h2)
    have hfaces_zero :
        MeasureTheory.volume (⋃ v ∈ V,
          (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2)) = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine le_trans (MeasureTheory.measure_biUnion_finset_le V _) ?_
      have hterm0 : ∀ v ∈ V,
          MeasureTheory.volume (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2) = 0 := by
        intro v _
        rw [← nonpos_iff_eq_zero]
        calc
          MeasureTheory.volume (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2)
            ≤ MeasureTheory.volume (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1) +
              MeasureTheory.volume (voxelUpperFace N v 2) := MeasureTheory.measure_union_le _ _
          _ ≤ MeasureTheory.volume (voxelUpperFace N v 0) +
              MeasureTheory.volume (voxelUpperFace N v 1) +
              MeasureTheory.volume (voxelUpperFace N v 2) :=
                add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
          _ = 0 := by
                rw [volume_voxelUpperFace_zero, volume_voxelUpperFace_zero, volume_voxelUpperFace_zero]
                simp
      simp [Finset.sum_eq_zero hterm0]
    calc
      MeasureTheory.volume (bodySet N V)
        ≤ MeasureTheory.volume ((⋃ v ∈ V, voxelCubeIco N v) ∪
            (⋃ v ∈ V, (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2))) :=
              MeasureTheory.measure_mono hsub
      _ ≤ MeasureTheory.volume (⋃ v ∈ V, voxelCubeIco N v) +
          MeasureTheory.volume (⋃ v ∈ V,
            (voxelUpperFace N v 0 ∪ voxelUpperFace N v 1 ∪ voxelUpperFace N v 2)) :=
              MeasureTheory.measure_union_le _ _
      _ = (V.card : ENNReal) * (ENNReal.ofReal (1 / (N : ℝ))) ^ 3 := by
              rw [hvol_ico, hfaces_zero, add_zero]
  · rw [← hvol_ico]
    apply MeasureTheory.measure_mono
    intro q hq
    obtain ⟨v, hvV, hqv⟩ := Set.mem_iUnion₂.mp hq
    exact Set.mem_biUnion hvV (voxelCubeIco_subset_voxelCube N v hqv)

/-! ### Global Continuous `SE(3)` Geodesic Trajectory on `[0, 1]` -/

def segClamp (P k : ℕ) (τ : ℝ) : ℝ :=
  min 1 (max 0 ((P : ℝ) * τ - (k : ℝ)))

private lemma continuous_segClamp (P k : ℕ) : Continuous (segClamp P k) := by
  unfold segClamp
  exact continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))

private lemma segClamp_eq_zero {P k : ℕ} {τ : ℝ} (h : (P : ℝ) * τ ≤ (k : ℝ)) :
    segClamp P k τ = 0 := by
  unfold segClamp
  have h1 : max 0 ((P : ℝ) * τ - (k : ℝ)) = 0 := max_eq_left (by linarith)
  rw [h1]
  exact min_eq_right (by norm_num)

private lemma segClamp_eq_one {P k : ℕ} {τ : ℝ} (h : ((k + 1 : ℕ) : ℝ) ≤ (P : ℝ) * τ) :
    segClamp P k τ = 1 := by
  unfold segClamp
  push_cast at h
  have h1 : 1 ≤ max 0 ((P : ℝ) * τ - (k : ℝ)) :=
    le_trans (by linarith) (le_max_right 0 ((P : ℝ) * τ - (k : ℝ)))
  exact min_eq_left h1

private lemma segClamp_mem_Icc (P k : ℕ) (τ : ℝ) :
    segClamp P k τ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold segClamp
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

def trajRotAux (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ) (R0 : Mat3) : ℕ → ℝ → Mat3
  | 0, _ => R0
  | k + 1, τ => matMul3 (rodriguesRot (w k) (segClamp P k τ * dtheta k)) (trajRotAux P w dtheta R0 k τ)

def trajTransAux (P : ℕ) (t_pose : ℕ → Pt3) : ℕ → ℝ → Pt3
  | 0, _ => t_pose 0
  | k + 1, τ => fun i => trajTransAux P t_pose k τ i + segClamp P k τ * (t_pose (k + 1) i - t_pose k i)

theorem continuous_trajRotAux (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ) (R0 : Mat3) :
    ∀ m : ℕ, Continuous (trajRotAux P w dtheta R0 m)
  | 0 => continuous_const
  | k + 1 => by
      have ih := continuous_trajRotAux P w dtheta R0 k
      have hθ : Continuous (fun τ => segClamp P k τ * dtheta k) :=
        (continuous_segClamp P k).mul continuous_const
      have hrod : Continuous (fun τ => rodriguesRot (w k) (segClamp P k τ * dtheta k)) := by
        apply continuous_pi; intro i; apply continuous_pi; intro j
        dsimp [rodriguesRot]
        exact (continuous_const.add ((Real.continuous_sin.comp hθ).mul continuous_const)).add
          ((continuous_const.sub (Real.continuous_cos.comp hθ)).mul continuous_const)
      apply continuous_pi; intro i; apply continuous_pi; intro j
      dsimp [trajRotAux, matMul3]
      have hij : ∀ r : Fin 3, Continuous (fun τ => rodriguesRot (w k) (segClamp P k τ * dtheta k) i r *
          trajRotAux P w dtheta R0 k τ r j) := fun r =>
        ((continuous_apply r).comp ((continuous_apply i).comp hrod)).mul
          ((continuous_apply j).comp ((continuous_apply r).comp ih))
      exact ((hij 0).add (hij 1)).add (hij 2)

theorem continuous_trajTransAux (P : ℕ) (t_pose : ℕ → Pt3) :
    ∀ m : ℕ, Continuous (trajTransAux P t_pose m)
  | 0 => continuous_const
  | k + 1 => by
      have ih := continuous_trajTransAux P t_pose k
      apply continuous_pi; intro i
      dsimp [trajTransAux]
      exact ((continuous_apply i).comp ih).add ((continuous_segClamp P k).mul continuous_const)

theorem isSO3_trajRotAux (P : ℕ) {w : ℕ → Pt3} (dtheta : ℕ → ℝ) {R0 : Mat3} (hR0 : IsSO3 R0) :
    ∀ (m : ℕ), (∀ k < m, (w k 0) ^ 2 + (w k 1) ^ 2 + (w k 2) ^ 2 = 1) →
      ∀ τ : ℝ, IsSO3 (trajRotAux P w dtheta R0 m τ)
  | 0, _, _ => hR0
  | k + 1, hw, τ =>
      isSO3_matMul3 (isSO3_rodriguesRot (hw k (Nat.lt_succ_self k)) _)
        (isSO3_trajRotAux P dtheta hR0 k (fun j hj => hw j (Nat.lt_succ_of_lt hj)) τ)

private lemma trajAux_eq_pose_of_le (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ)
    (R_pose : ℕ → Mat3) (t_pose : ℕ → Pt3) (τ : ℝ) :
    ∀ m : ℕ, (∀ k < m, R_pose (k + 1) = matMul3 (rodriguesRot (w k) (dtheta k)) (R_pose k)) →
      (m : ℝ) ≤ (P : ℝ) * τ →
      trajRotAux P w dtheta (R_pose 0) m τ = R_pose m ∧
      trajTransAux P t_pose m τ = t_pose m
  | 0, _, _ => ⟨rfl, rfl⟩
  | k + 1, hstep, hm => by
      have hk_le : (k : ℝ) ≤ (P : ℝ) * τ := by
        push_cast at hm; linarith
      obtain ⟨ihR, ihT⟩ := trajAux_eq_pose_of_le P w dtheta R_pose t_pose τ k
        (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hk_le
      have hs1 : segClamp P k τ = 1 := segClamp_eq_one hm
      refine ⟨?_, ?_⟩
      · simp only [trajRotAux, hs1, one_mul, ihR]
        exact (hstep k (Nat.lt_succ_self k)).symm
      · ext i
        simp only [trajTransAux, hs1, one_mul, ihT]
        ring

private lemma trajAux_freeze_above (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ)
    (R0 : Mat3) (t_pose : ℕ → Pt3) (τ : ℝ) (k0 : ℕ) (hτ : (P : ℝ) * τ ≤ (k0 : ℝ)) :
    ∀ d : ℕ,
      trajRotAux P w dtheta R0 (k0 + d) τ = trajRotAux P w dtheta R0 k0 τ ∧
      trajTransAux P t_pose (k0 + d) τ = trajTransAux P t_pose k0 τ
  | 0 => ⟨rfl, rfl⟩
  | d + 1 => by
      obtain ⟨ihR, ihT⟩ := trajAux_freeze_above P w dtheta R0 t_pose τ k0 hτ d
      have hkd : (P : ℝ) * τ ≤ ((k0 + d : ℕ) : ℝ) := by
        have : (k0 : ℝ) ≤ ((k0 + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k0 d
        linarith
      have hs0 : segClamp P (k0 + d) τ = 0 := segClamp_eq_zero hkd
      have hadd : k0 + (d + 1) = (k0 + d) + 1 := by omega
      rw [hadd]
      refine ⟨?_, ?_⟩
      · simp only [trajRotAux, hs0, zero_mul, rodriguesRot_zero, matMul3_idMat3_left, ihR]
      · ext i
        simp only [trajTransAux, hs0, zero_mul, add_zero, ihT]

private lemma exists_unit_bin :
    ∀ {P : ℕ}, 1 ≤ P → ∀ {x : ℝ}, 0 ≤ x → x ≤ (P : ℝ) →
      ∃ k < P, (k : ℝ) ≤ x ∧ x ≤ ((k + 1 : ℕ) : ℝ)
  | 0, hP, _, _, _ => absurd hP (by omega)
  | 1, _, x, hx0, hx1 => ⟨0, by omega, by simpa using hx0, by simpa using hx1⟩
  | P + 2, _, x, hx0, hx1 => by
      rcases le_total x ((P + 1 : ℕ) : ℝ) with hle | hge
      · obtain ⟨k, hk, hkl, hkh⟩ := exists_unit_bin (P := P + 1) (by omega) hx0 hle
        exact ⟨k, by omega, hkl, hkh⟩
      · exact ⟨P + 1, by omega, hge, hx1⟩

theorem trajAux_eval_zero (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ)
    (R_pose : ℕ → Mat3) (t_pose : ℕ → Pt3) :
    trajRotAux P w dtheta (R_pose 0) P 0 = R_pose 0 ∧
    trajTransAux P t_pose P 0 = t_pose 0 := by
  have h0 : (P : ℝ) * 0 ≤ ((0 : ℕ) : ℝ) := by simp
  simpa [trajRotAux, trajTransAux] using trajAux_freeze_above P w dtheta (R_pose 0) t_pose 0 0 h0 P

theorem trajAux_eval_one (P : ℕ) (w : ℕ → Pt3) (dtheta : ℕ → ℝ)
    (R_pose : ℕ → Mat3) (t_pose : ℕ → Pt3)
    (hstep : ∀ k < P, R_pose (k + 1) = matMul3 (rodriguesRot (w k) (dtheta k)) (R_pose k)) :
    trajRotAux P w dtheta (R_pose 0) P 1 = R_pose P ∧
    trajTransAux P t_pose P 1 = t_pose P :=
  trajAux_eq_pose_of_le P w dtheta R_pose t_pose 1 P hstep (by simp)

theorem trajAux_mem_segment_on_Icc {P : ℕ} (hP : 1 ≤ P)
    (w : ℕ → Pt3) (dtheta : ℕ → ℝ) (R_pose : ℕ → Mat3) (t_pose : ℕ → Pt3)
    (hstep : ∀ k < P, R_pose (k + 1) = matMul3 (rodriguesRot (w k) (dtheta k)) (R_pose k))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : ℕ) (_hk : k < P) (s : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 ∧
      trajRotAux P w dtheta (R_pose 0) P τ = matMul3 (rodriguesRot (w k) (s * dtheta k)) (R_pose k) ∧
      trajTransAux P t_pose P τ = (fun i => (1 - s) * t_pose k i + s * t_pose (k + 1) i) := by
  have hx0 : 0 ≤ (P : ℝ) * τ := mul_nonneg (Nat.cast_nonneg P) hτ.1
  have hx1 : (P : ℝ) * τ ≤ (P : ℝ) := by
    calc
      (P : ℝ) * τ ≤ (P : ℝ) * 1 := mul_le_mul_of_nonneg_left hτ.2 (Nat.cast_nonneg P)
      _ = (P : ℝ) := mul_one _
  obtain ⟨k, hk, hkl, hkh⟩ := exists_unit_bin hP hx0 hx1
  obtain ⟨hRk, hTk⟩ := trajAux_eq_pose_of_le P w dtheta R_pose t_pose τ k
    (fun j hj => hstep j (lt_trans hj hk)) hkl
  have hP_split : P = (k + 1) + (P - (k + 1)) := by omega
  obtain ⟨hfrR, hfrT⟩ := trajAux_freeze_above P w dtheta (R_pose 0) t_pose τ (k + 1) hkh (P - (k + 1))
  rw [← hP_split] at hfrR hfrT
  let s := segClamp P k τ
  refine ⟨k, hk, s, segClamp_mem_Icc P k τ, ?_, ?_⟩
  · rw [hfrR]
    simp only [trajRotAux, hRk, s]
  · rw [hfrT]
    ext i
    simp only [trajTransAux, hTk, s]
    ring


/-! ## Section 5: Outward `2^54` Integer Linear Form Soundness & Cayley Schedule Master Theorem -/

/-- Soundness of the positive-multiplier outward integer upper bound used in `verify.py`:
    at `S_OUT = 2 * N * S_MAT > 0`, for `AX = 2*(nx - ix0) - b > 0`, `PY = 2*iy0 + b > 0`,
    `PZ = 2*iz0 + b > 0`, and `b > 0`, ceiling-scaled integer coefficients bound
    `rigidMap R t (blockCenter N b (ix0 - nx, iy0, iz0)) m + blockRowL1Pad N b R m`. -/
theorem int_outward_upper_bound_sound {N b : ℕ} (hN : 0 < N) (hb : 0 < b)
    (nx ix0 iy0 iz0 : ℤ) {S_MAT : ℤ} (hSM : 0 < S_MAT)
    (hAX : 0 < 2 * (nx - ix0) - (b : ℤ))
    (hPY : 0 < 2 * iy0 + (b : ℤ))
    (hPZ : 0 < 2 * iz0 + (b : ℤ))
    (R : Mat3) (t : Pt3) (m : Fin 3)
    (A B C Rho T : ℤ)
    (hA : -R m 0 * (S_MAT : ℝ) ≤ (A : ℝ))
    (hB : R m 1 * (S_MAT : ℝ) ≤ (B : ℝ))
    (hC : R m 2 * (S_MAT : ℝ) ≤ (C : ℝ))
    (hRho : (|R m 0| + |R m 1| + |R m 2|) * (S_MAT : ℝ) ≤ (Rho : ℝ))
    (hT : t m * (2 * (N : ℝ) * (S_MAT : ℝ)) ≤ (T : ℝ)) :
    let AX : ℤ := 2 * (nx - ix0) - (b : ℤ)
    let PY : ℤ := 2 * iy0 + (b : ℤ)
    let PZ : ℤ := 2 * iz0 + (b : ℤ)
    let S_OUT : ℝ := 2 * (N : ℝ) * (S_MAT : ℝ)
    rigidMap R t (blockCenter N b (ix0 - nx, iy0, iz0)) m + blockRowL1Pad N b R m ≤
      ((A * AX + B * PY + C * PZ + Rho * (b : ℤ) + T : ℤ) : ℝ) / S_OUT := by
  intro AX PY PZ S_OUT
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hSMr : (0 : ℝ) < (S_MAT : ℝ) := Int.cast_pos.mpr hSM
  have hSOUTr : 0 < S_OUT := by dsimp [S_OUT]; positivity
  have hAXr : (0 : ℝ) < (AX : ℝ) := Int.cast_pos.mpr hAX
  have hPYr : (0 : ℝ) < (PY : ℝ) := Int.cast_pos.mpr hPY
  have hPZr : (0 : ℝ) < (PZ : ℝ) := Int.cast_pos.mpr hPZ
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hSOUTr]
  have mA := mul_le_mul_of_nonneg_right hA (le_of_lt hAXr)
  have mB := mul_le_mul_of_nonneg_right hB (le_of_lt hPYr)
  have mC := mul_le_mul_of_nonneg_right hC (le_of_lt hPZr)
  have mRho := mul_le_mul_of_nonneg_right hRho (le_of_lt hbr)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNr
  have hlhs :
      (rigidMap R t (blockCenter N b (ix0 - nx, iy0, iz0)) m + blockRowL1Pad N b R m) * S_OUT =
        (-R m 0 * (S_MAT : ℝ)) * (AX : ℝ) +
        (R m 1 * (S_MAT : ℝ)) * (PY : ℝ) +
        (R m 2 * (S_MAT : ℝ)) * (PZ : ℝ) +
        ((|R m 0| + |R m 1| + |R m 2|) * (S_MAT : ℝ)) * (b : ℝ) +
        t m * (2 * (N : ℝ) * (S_MAT : ℝ)) := by
    dsimp [rigidMap, matVec3, blockCenter, blockRowL1Pad, mkPt3, S_OUT, AX, PY, PZ]
    push_cast
    field_simp [hNne]
    ring
  rw [hlhs]
  push_cast
  linarith

/-- **Master Cayley-Octree Soundness Theorem (`cayley_octree_witness_implies_corridor_transit`)**:
    Eliminates unconstructed Rodrigues axes: directly from an integer/rational Cayley pose schedule
    `R_k = cayleyRot3 Q (pa k) (pt k) (pb k) ∈ SO(3)` with chord parameter `u_k² ≤ 1/4`, hierarchical
    block enclosures using the rational pad `(1/2) u_k² (1 + u_k²)²`, endpoint inclusions, and
    6-neighbor face-connectivity of `V`, constructs:
    - the compact (`IsCompact`), topologically connected (`IsConnected`) Euclidean body
      `B = bodySet N V ⊂ ℝ³` of exact 3D Lebesgue volume `|V| · (1/N)³`; and
    - globally `Continuous` trajectories `R_traj : ℝ → Mat3`, `t_traj : ℝ → Pt3` in `SO(3) × ℝ³`
      transporting `B` from `ChamberSX` at `τ = 0` to `ChamberSZExit ⊆ ChamberSZ` at `τ = 1`
      completely inside `CorridorK4` for all `τ ∈ [0, 1]`. -/
theorem cayley_octree_witness_implies_corridor_transit
    {N Q P_steps : ℕ} (hN : 0 < N) (hQ : 0 < Q) (hP : 1 ≤ P_steps)
    (V : Finset VoxelIdx) (hconn : IsFaceConnected6 V)
    (pa pt pb : ℕ → ℤ) (t_pose : ℕ → Pt3)
    (hu2 : ∀ k < P_steps,
      frobSqDiff3
        (cayleyRot3 (Q : ℝ) (pa (k + 1) : ℝ) (pt (k + 1) : ℝ) (pb (k + 1) : ℝ))
        (cayleyRot3 (Q : ℝ) (pa k : ℝ) (pt k : ℝ) (pb k : ℝ)) / 8 ≤ 1 / 4)
    (hstart : ∀ v ∈ V, ∀ q ∈ voxelCube N v,
      rigidMap (cayleyRot3 (Q : ℝ) (pa 0 : ℝ) (pt 0 : ℝ) (pb 0 : ℝ)) (t_pose 0) q ∈ ChamberSX)
    (hend : ∀ v ∈ V, ∀ q ∈ voxelCube N v,
      rigidMap (cayleyRot3 (Q : ℝ) (pa P_steps : ℝ) (pt P_steps : ℝ) (pb P_steps : ℝ))
        (t_pose P_steps) q ∈ ChamberSZExit)
    (hseg : ∀ k < P_steps, ∀ v ∈ V,
      let R0 := cayleyRot3 (Q : ℝ) (pa k : ℝ) (pt k : ℝ) (pb k : ℝ)
      let R1 := cayleyRot3 (Q : ℝ) (pa (k + 1) : ℝ) (pt (k + 1) : ℝ) (pb (k + 1) : ℝ)
      let u2 := frobSqDiff3 R1 R0 / 8
      ∃ (b : ℕ) (u : VoxelIdx) (B_box : Box3) (pad : ℝ),
        voxelCube N v ⊆ blockCube N b u ∧
        (1 / 2) * u2 * (1 + u2) ^ 2 * blockRadiusMax N b u ≤ pad ∧
        B_box.xl ≤ min (rigidMap R0 (t_pose k) (blockCenter N b u) 0 - blockRowL1Pad N b R0 0)
                       (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 0 - blockRowL1Pad N b R1 0) - pad ∧
        max (rigidMap R0 (t_pose k) (blockCenter N b u) 0 + blockRowL1Pad N b R0 0)
            (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 0 + blockRowL1Pad N b R1 0) + pad ≤ B_box.xh ∧
        B_box.yl ≤ min (rigidMap R0 (t_pose k) (blockCenter N b u) 1 - blockRowL1Pad N b R0 1)
                       (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 1 - blockRowL1Pad N b R1 1) - pad ∧
        max (rigidMap R0 (t_pose k) (blockCenter N b u) 1 + blockRowL1Pad N b R0 1)
            (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 1 + blockRowL1Pad N b R1 1) + pad ≤ B_box.yh ∧
        B_box.zl ≤ min (rigidMap R0 (t_pose k) (blockCenter N b u) 2 - blockRowL1Pad N b R0 2)
                       (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 2 - blockRowL1Pad N b R1 2) - pad ∧
        max (rigidMap R0 (t_pose k) (blockCenter N b u) 2 + blockRowL1Pad N b R0 2)
            (rigidMap R1 (t_pose (k + 1)) (blockCenter N b u) 2 + blockRowL1Pad N b R1 2) + pad ≤ B_box.zh ∧
        BoxFastK4 B_box) :
    ∃ (B : Set Pt3) (R_traj : ℝ → Mat3) (t_traj : ℝ → Pt3),
      IsCompact B ∧
      IsConnected B ∧
      MeasureTheory.volume B = (V.card : ENNReal) * (ENNReal.ofReal (1 / (N : ℝ))) ^ 3 ∧
      Continuous R_traj ∧
      Continuous t_traj ∧
      (∀ τ : ℝ, IsSO3 (R_traj τ)) ∧
      rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX ∧
      rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZExit ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) := by
  have hQne : (Q : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hQ)
  let R_pose : ℕ → Mat3 := fun k => cayleyRot3 (Q : ℝ) (pa k : ℝ) (pt k : ℝ) (pb k : ℝ)
  have hSO3 : ∀ k, IsSO3 (R_pose k) := fun k => cayleyRot3_isSO3 hQne _ _ _
  have hrod_ex : ∀ k, ∃ (w : Pt3) (θ : ℝ),
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧
      (k < P_steps →
        0 ≤ θ ∧
        R_pose (k + 1) = matMul3 (rodriguesRot w θ) (R_pose k) ∧
        (1 / 8) * θ ^ 2 ≤ (1 / 2) * (frobSqDiff3 (R_pose (k + 1)) (R_pose k) / 8) *
          (1 + frobSqDiff3 (R_pose (k + 1)) (R_pose k) / 8) ^ 2) := by
    intro k
    by_cases hk : k < P_steps
    · obtain ⟨w, θ, hw, hθ0, hR1, hpad⟩ :=
        exists_rodrigues_of_isSO3_frobenius_le (hSO3 k) (hSO3 (k + 1)) (hu2 k hk)
      exact ⟨w, θ, hw, fun _ => ⟨hθ0, hR1, hpad⟩⟩
    · exact ⟨mkPt3 1 0 0, 0, by simp [mkPt3], fun h => absurd h hk⟩
  choose w_axis dtheta hw_unit hstep_all using hrod_ex
  have hstep_rot : ∀ k < P_steps,
      R_pose (k + 1) = matMul3 (rodriguesRot (w_axis k) (dtheta k)) (R_pose k) :=
    fun k hk => (hstep_all k hk).2.1
  let B := bodySet N V
  let R_traj := trajRotAux P_steps w_axis dtheta (R_pose 0) P_steps
  let t_traj := trajTransAux P_steps t_pose P_steps
  refine ⟨B, R_traj, t_traj,
    isCompact_bodySet N V,
    isConnected_bodySet_of_isFaceConnected6 hN hconn,
    volume_bodySet_eq hN V,
    continuous_trajRotAux P_steps w_axis dtheta (R_pose 0) P_steps,
    continuous_trajTransAux P_steps t_pose P_steps,
    isSO3_trajRotAux P_steps dtheta (hSO3 0) P_steps (fun k _ => hw_unit k),
    ?_, ?_, ?_⟩
  · obtain ⟨hR0, hT0⟩ := trajAux_eval_zero P_steps w_axis dtheta R_pose t_pose
    change rigidMap (trajRotAux P_steps w_axis dtheta (R_pose 0) P_steps 0)
      (trajTransAux P_steps t_pose P_steps 0) '' B ⊆ ChamberSX
    rw [hR0, hT0]
    rintro _ ⟨q, hqB, rfl⟩
    obtain ⟨v, hvV, hqv⟩ := Set.mem_iUnion₂.mp hqB
    exact hstart v hvV q hqv
  · obtain ⟨hR1, hT1⟩ := trajAux_eval_one P_steps w_axis dtheta R_pose t_pose hstep_rot
    change rigidMap (trajRotAux P_steps w_axis dtheta (R_pose 0) P_steps 1)
      (trajTransAux P_steps t_pose P_steps 1) '' B ⊆ ChamberSZExit
    rw [hR1, hT1]
    rintro _ ⟨q, hqB, rfl⟩
    obtain ⟨v, hvV, hqv⟩ := Set.mem_iUnion₂.mp hqB
    exact hend v hvV q hqv
  · intro τ hτ
    obtain ⟨k, hk, s, hs, hRτ, hTτ⟩ :=
      trajAux_mem_segment_on_Icc hP w_axis dtheta R_pose t_pose hstep_rot hτ
    change rigidMap (trajRotAux P_steps w_axis dtheta (R_pose 0) P_steps τ)
      (trajTransAux P_steps t_pose P_steps τ) '' B ⊆ CorridorK4
    rw [hRτ, hTτ]
    rintro _ ⟨q, hqB, rfl⟩
    obtain ⟨v, hvV, hqv⟩ := Set.mem_iUnion₂.mp hqB
    obtain ⟨b, u, B_box, pad, hv_sub, hpad_u2, hxl, hxh, hyl, hyh, hzl, hzh, hfast⟩ := hseg k hk v hvV
    have hrm_nn : 0 ≤ blockRadiusMax N b u := by
      unfold blockRadiusMax; exact Real.sqrt_nonneg _
    have hθ_pad : (1 / 8) * (dtheta k) ^ 2 * blockRadiusMax N b u ≤ pad :=
      le_trans (mul_le_mul_of_nonneg_right (hstep_all k hk).2.2 hrm_nn) hpad_u2
    exact sweptBlock_fastK4_encloses_geodesic hN b u (hSO3 k) (hw_unit k) (dtheta k)
      (hstep_rot k hk) (t_pose k) (t_pose (k + 1)) hθ_pad hxl hxh hyl hyh hzl hzh hfast
      q (hv_sub hqv) s hs

end

end TruthMines.AmbidextrousMovingSofa3dCorridor
