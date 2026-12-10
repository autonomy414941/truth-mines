import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import TruthMines.AmbidextrousMovingSofa3dCorridor.Main

/-!
# Two-Angle `SO(3)` Upper Bounds Below `2√2` for the 3D Snaky Corridor `K_M` and `K_4`

Establishes strict improvements over the single-angle `2√2 ≈ 2.8284271247` upper bound of
Tomar (Dec 2026) for Problem 6.64 of Georgiev, Gómez-Serrano, Tao, and Wagner (`arXiv:2511.02864`):

1. **General `M > 2 + √2` Rational Upper Bound (`corridorKM_volume_le_fourteen_fifths`)**:
   Every bounded connected set `B ⊂ ℝ³` admitting a continuous `SO(3)` rigid passage from
   `ChamberSX` to `ChamberSZM M` inside `CorridorKM M` has 3D outer Lebesgue measure at most
   `14 / 5 = 2.80 < 2√2` (`corridorKM_volume_lt_two_mul_sqrt_two`).
2. **Sharper `M = 4` (`CorridorK4`) Rational Upper Bound (`corridorK4_volume_le_557_div_200`)**:
   Every bounded connected set `B ⊂ ℝ³` admitting a continuous `SO(3)` rigid passage from
   `ChamberSX` to `ChamberSZ` inside `CorridorK4` (`M = 4`) has 3D outer Lebesgue measure at most
   `557 / 200 = 2.785 < 14 / 5 = 2.80 < 2√2` (`corridorK4_volume_lt_two_mul_sqrt_two`).
-/

set_option autoImplicit false

namespace TruthMines.AmbidextrousMovingSofa3dCorridor

open MeasureTheory

noncomputable section

/-! ## Section 1: Parameterized Snaky Corridor `K_M`, `O(3)` Volume Invariance & Fiber Fubini -/

/-- Middle arm `[0, 1] × [0, 1 + M] × [0, 1]` of the snaky corridor `K_M` of clear length `M`. -/
def ChamberSYM (M : ℝ) : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 + M ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

/-- Exit arm `[0, 1] × [1 + M, 2 + M] × [0, ∞)` of the snaky corridor `K_M`. -/
def ChamberSZM (M : ℝ) : Set Pt3 :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 + M ≤ p 1 ∧ p 1 ≤ 2 + M ∧ 0 ≤ p 2}

/-- Three-dimensional snaky corridor `K_M = S_X ∪ S_Y(M) ∪ S_Z(M)`. -/
def CorridorKM (M : ℝ) : Set Pt3 :=
  ChamberSX ∪ ChamberSYM M ∪ ChamberSZM M

/-- First-elbow union `W_1 ∪ W_2(M)` covering `CorridorKM M ∩ {y < 1 + M}`. -/
def FirstElbowM (M : ℝ) : Set Pt3 :=
  {p | p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} ∪
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 + M ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

/-- The entry cylinder `T_0 = ℝ × [0, 1] × [0, 1]` containing `ChamberSX`. -/
def EntryTubeX : Set Pt3 :=
  {p | 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1}

theorem corridorKM_four_eq_corridorK4 : CorridorKM 4 = CorridorK4 := by
  ext p
  simp only [CorridorKM, CorridorK4, ChamberSYM, ChamberSY, ChamberSZM, ChamberSZ, Set.mem_union]
  change ((p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
    (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 + 4 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1)) ∨
    (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 + 4 ≤ p 1 ∧ p 1 ≤ 2 + 4 ∧ 0 ≤ p 2) ↔
    ((p 0 ≤ 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1) ∨
    (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 5 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1)) ∨
    (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2)
  norm_num

theorem chamberSZM_four_eq_chamberSZ : ChamberSZM 4 = ChamberSZ := by
  ext p
  change (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 1 + 4 ≤ p 1 ∧ p 1 ≤ 2 + 4 ∧ 0 ≤ p 2) ↔
    (0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 5 ≤ p 1 ∧ p 1 ≤ 6 ∧ 0 ≤ p 2)
  norm_num

theorem isClosed_chamberSX : IsClosed ChamberSX := by
  have h : ChamberSX =
      (fun p : Pt3 => p 0) ⁻¹' Set.Iic 0 ∩
      ((fun p : Pt3 => p 1) ⁻¹' Set.Icc 0 1 ∩ (fun p : Pt3 => p 2) ⁻¹' Set.Icc 0 1) := by
    ext p; simp [ChamberSX, and_assoc]
  rw [h]
  exact (isClosed_Iic.preimage (continuous_apply 0)).inter
    ((isClosed_Icc.preimage (continuous_apply 1)).inter
     (isClosed_Icc.preimage (continuous_apply 2)))

theorem isClosed_chamberSZM (M : ℝ) : IsClosed (ChamberSZM M) := by
  have h : ChamberSZM M =
      (fun p : Pt3 => p 0) ⁻¹' Set.Icc 0 1 ∩
      ((fun p : Pt3 => p 1) ⁻¹' Set.Icc (1 + M) (2 + M) ∩ (fun p : Pt3 => p 2) ⁻¹' Set.Ici 0) := by
    ext p; simp [ChamberSZM, and_assoc]
  rw [h]
  exact (isClosed_Icc.preimage (continuous_apply 0)).inter
    ((isClosed_Icc.preimage (continuous_apply 1)).inter
     (isClosed_Ici.preimage (continuous_apply 2)))

theorem isClosed_firstElbowM (M : ℝ) : IsClosed (FirstElbowM M) := by
  have h1 : IsClosed {p : Pt3 | p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
    have heq : {p : Pt3 | p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} =
        (fun p : Pt3 => p 0) ⁻¹' Set.Iic 1 ∩
        ((fun p : Pt3 => p 1) ⁻¹' Set.Icc 0 1 ∩ (fun p : Pt3 => p 2) ⁻¹' Set.Icc 0 1) := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (isClosed_Iic.preimage (continuous_apply 0)).inter
      ((isClosed_Icc.preimage (continuous_apply 1)).inter
       (isClosed_Icc.preimage (continuous_apply 2)))
  have h2 : IsClosed {p : Pt3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 + M ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} := by
    have heq : {p : Pt3 | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 + M ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} =
        (fun p : Pt3 => p 0) ⁻¹' Set.Icc 0 1 ∩
        ((fun p : Pt3 => p 1) ⁻¹' Set.Icc 0 (2 + M) ∩ (fun p : Pt3 => p 2) ⁻¹' Set.Icc 0 1) := by
      ext p; simp [and_assoc]
    rw [heq]
    exact (isClosed_Icc.preimage (continuous_apply 0)).inter
      ((isClosed_Icc.preimage (continuous_apply 1)).inter
       (isClosed_Icc.preimage (continuous_apply 2)))
  exact h1.union h2

theorem isClosed_corridorKM (M : ℝ) : IsClosed (CorridorKM M) := by
  have hSY : IsClosed (ChamberSYM M) := by
    have heq : ChamberSYM M =
        (fun p : Pt3 => p 0) ⁻¹' Set.Icc 0 1 ∩
        ((fun p : Pt3 => p 1) ⁻¹' Set.Icc 0 (1 + M) ∩ (fun p : Pt3 => p 2) ⁻¹' Set.Icc 0 1) := by
      ext p; simp [ChamberSYM, and_assoc]
    rw [heq]
    exact (isClosed_Icc.preimage (continuous_apply 0)).inter
      ((isClosed_Icc.preimage (continuous_apply 1)).inter
       (isClosed_Icc.preimage (continuous_apply 2)))
  exact (isClosed_chamberSX.union hSY).union (isClosed_chamberSZM M)

/-- Orthogonal `3 × 3` matrices (row-orthonormal, `|det| = 1`), covering both `SO(3)` and
    `x`-reflected poses. -/
def IsRowOrtho3 (R : Mat3) : Prop :=
  (∀ i j : Fin 3, R i 0 * R j 0 + R i 1 * R j 1 + R i 2 * R j 2 = if i = j then 1 else 0) ∧
  |det3 R| = 1

theorem isRowOrtho3_of_isSO3 {R : Mat3} (hR : IsSO3 R) : IsRowOrtho3 R := by
  have hrr := isSO3_mul_trans_self hR
  refine ⟨?_, by rw [hR.2, abs_one]⟩
  intro i j
  have hij := congr_fun (congr_fun hrr i) j
  fin_cases i <;> fin_cases j <;> simpa [matMul3, matTrans3, idMat3, mkMat3] using hij

def reflXPt (p : Pt3) : Pt3 := mkPt3 (-p 0) (p 1) (p 2)

def reflXMat (R : Mat3) : Mat3 :=
  fun i j => if j = 0 then -R i 0 else R i j

lemma reflXPt_involutive (p : Pt3) : reflXPt (reflXPt p) = p := by
  ext i; fin_cases i <;> simp [reflXPt, mkPt3]

lemma rigidMap_reflXMat (R : Mat3) (t p : Pt3) :
    rigidMap (reflXMat R) t (reflXPt p) = rigidMap R t p := by
  ext i
  fin_cases i <;> simp [rigidMap, matVec3, reflXMat, reflXPt, mkPt3]

lemma isRowOrtho3_reflXMat {R : Mat3} (hR : IsRowOrtho3 R) : IsRowOrtho3 (reflXMat R) := by
  refine ⟨?_, ?_⟩
  · intro i j
    have hij := hR.1 i j
    simpa [reflXMat] using hij
  · have hdet : det3 (reflXMat R) = -det3 R := by
      simp only [det3, reflXMat]; norm_num; ring
    rw [hdet, abs_neg, hR.2]

/-- Every rigid motion with `|det R| = 1` preserves 3D outer Lebesgue measure on `Pt3`. -/
theorem volume_rigidMap_image_of_abs_det_one {R : Mat3} (hdet : |det3 R| = 1) (t : Pt3)
    (S : Set Pt3) : volume (rigidMap R t '' S) = volume S := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of R
  have hcomp : rigidMap R t '' S = (fun p : Pt3 => p + t) '' (⇑(Matrix.toLin' M) '' S) := by
    ext q
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(Matrix.toLin' M) p, ⟨p, hp, rfl⟩, ?_⟩
      ext i
      fin_cases i <;>
        simp [rigidMap, matVec3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, M]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      ext i
      fin_cases i <;>
        simp [rigidMap, matVec3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, M]
  rw [hcomp, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap volume (Matrix.toLin' M), LinearMap.det_toLin']
  have hMdet : M.det = det3 R := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, det3]
    ring
  rw [hMdet, hdet, ENNReal.ofReal_one, one_mul]

theorem volume_reflXPt_image (S : Set Pt3) : volume (reflXPt '' S) = volume S := by
  let Rneg : Mat3 := mkMat3 (-1) 0 0 0 1 0 0 0 1
  have hdet : |det3 Rneg| = 1 := by
    simp [det3, Rneg, mkMat3]
  have heq : reflXPt '' S = rigidMap Rneg (mkPt3 0 0 0) '' S := by
    ext q; simp only [Set.mem_image]
    refine ⟨fun ⟨p, hp, hq⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, hq⟩ => ⟨p, hp, ?_⟩⟩ <;>
    · rw [← hq]; ext i; fin_cases i <;> simp [reflXPt, rigidMap, matVec3, Rneg, mkMat3, mkPt3]
  rw [heq, volume_rigidMap_image_of_abs_det_one hdet]

/-- `Pt3 = (Fin 3 → ℝ)` is measure-preservingly equivalent to `ℝ × (ℝ × ℝ)` via
    `p ↦ (p 0, (p 1, p 2))`. -/
def pt3EquivProd : Pt3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.refl ℝ |>.prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))

theorem measurePreserving_pt3EquivProd :
    MeasurePreserving pt3EquivProd volume (volume.prod (volume.prod volume)) := by
  rw [volume_pi]
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      (volume.prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h2 : MeasurePreserving
      (MeasurableEquiv.refl ℝ |>.prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)))
      (volume.prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)))
      (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure ℝ)))
  exact h2.comp h1

lemma pt3EquivProd_symm_apply (x y z : ℝ) :
    pt3EquivProd.symm (x, (y, z)) = mkPt3 x y z := by
  ext i
  fin_cases i <;> rfl

/-- Fubini fiber integration on `EntryTubeX = ℝ × [0, 1]²`: integrates any measurable `(y, z)`
    fiber upper bound over `[0, 1] × [0, 1]`. -/
theorem volume_subset_entryTubeX_le_lintegral {K : Set Pt3} (hK : MeasurableSet K)
    (hsub : K ⊆ EntryTubeX) {f : ℝ × ℝ → ENNReal} (_hf : Measurable f)
    (hfib : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {x : ℝ | mkPt3 x y z ∈ K} ≤ f (y, z)) :
    volume K ≤ ∫⁻ yz in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, f yz ∂(volume.prod volume) := by
  let S : Set (ℝ × (ℝ × ℝ)) := pt3EquivProd.symm ⁻¹' K
  have hS : MeasurableSet S := pt3EquivProd.symm.measurable hK
  have hvol : volume K = (volume.prod (volume.prod volume)) S := by
    rw [← measurePreserving_pt3EquivProd.measure_preimage hS.nullMeasurableSet]
    congr 1
    ext p
    simp [S]
  rw [hvol, Measure.prod_apply_symm hS]
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  calc
    ∫⁻ yz : ℝ × ℝ, volume ((fun x : ℝ => (x, yz)) ⁻¹' S) ∂(volume.prod volume)
      = ∫⁻ yz : ℝ × ℝ, Q.indicator (fun p => volume ((fun x : ℝ => (x, p)) ⁻¹' S)) yz
          ∂(volume.prod volume) := by
        congr 1; ext ⟨y, z⟩
        simp only [Set.indicator_apply]
        split_ifs with hyz
        · rfl
        · symm
          have hemp : (fun x : ℝ => (x, (y, z))) ⁻¹' S = ∅ := by
            ext x
            simp only [Set.mem_preimage, S, pt3EquivProd_symm_apply, Set.mem_empty_iff_false,
              iff_false]
            intro hmem
            have ht := hsub hmem
            exact hyz ⟨⟨ht.1, ht.2.1⟩, ⟨ht.2.2.1, ht.2.2.2⟩⟩
          rw [hemp, measure_empty]
    _ ≤ ∫⁻ yz : ℝ × ℝ, Q.indicator f yz ∂(volume.prod volume) := by
        apply lintegral_mono
        intro ⟨y, z⟩
        simp only [Set.indicator_apply]
        split_ifs with hyz
        · have hsec : (fun x : ℝ => (x, (y, z))) ⁻¹' S = {x : ℝ | mkPt3 x y z ∈ K} := by
            ext x; simp [S, pt3EquivProd_symm_apply]
          rw [hsec]
          exact hfib y hyz.1 z hyz.2
        · exact le_rfl
    _ = ∫⁻ yz in Q, f yz ∂(volume.prod volume) := lintegral_indicator hQ f

/-- Constant fiber upper bound over `EntryTubeX = ℝ × [0, 1]²`. -/
theorem volume_subset_entryTubeX_le_const {K : Set Pt3} (hK : MeasurableSet K)
    (hsub : K ⊆ EntryTubeX) {L : ℝ}
    (hfib : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {x : ℝ | mkPt3 x y z ∈ K} ≤ ENNReal.ofReal L) :
    volume K ≤ ENNReal.ofReal L := by
  have h := volume_subset_entryTubeX_le_lintegral hK hsub measurable_const hfib
  refine le_trans h ?_
  rw [setLIntegral_const, Measure.prod_prod, Real.volume_Icc]
  norm_num

/-! ## Section 2: 1D Linear-Slab Measure Bounds & Affine Layer-Cake Integration on `[0, 1]²` -/

/-- Any 1D linear slab `{x : ℝ | u ≤ a * x + b ∧ a * x + b ≤ v}` with `a ≠ 0` and `u ≤ v` has
    1D Lebesgue measure at most `(v - u) / |a|`. -/
lemma volume_linear_slab_le {a b u v : ℝ} (ha : a ≠ 0) (_huv : u ≤ v) :
    volume {x : ℝ | u ≤ a * x + b ∧ a * x + b ≤ v} ≤ ENNReal.ofReal ((v - u) / |a|) := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · have hsub : {x : ℝ | u ≤ a * x + b ∧ a * x + b ≤ v} ⊆
        Set.Icc ((v - b) / a) ((u - b) / a) := by
      intro x ⟨h1, h2⟩
      constructor
      · rw [div_le_iff_of_neg hneg]; linarith
      · rw [le_div_iff_of_neg hneg]; linarith
    refine le_trans (measure_mono hsub) ?_
    rw [Real.volume_Icc, abs_of_neg hneg]
    apply ENNReal.ofReal_le_ofReal
    have hEq : (u - b) / a - (v - b) / a = (v - u) / (-a) := by
      field_simp [ne_of_lt hneg]; ring
    linarith
  · exact absurd rfl ha
  · have hsub : {x : ℝ | u ≤ a * x + b ∧ a * x + b ≤ v} ⊆
        Set.Icc ((u - b) / a) ((v - b) / a) := by
      intro x ⟨h1, h2⟩
      constructor
      · rw [div_le_iff₀ hpos]; linarith
      · rw [le_div_iff₀ hpos]; linarith
    refine le_trans (measure_mono hsub) ?_
    rw [Real.volume_Icc, abs_of_pos hpos]
    apply ENNReal.ofReal_le_ofReal
    have hEq : (v - b) / a - (u - b) / a = (v - u) / a := by
      field_simp [ne_of_gt hpos]; ring
    linarith

/-- Any 2D affine strip `{(y, z) ∈ [0, 1]² | u ≤ gy * y + gz * z + d0 ≤ v}` with `u ≤ v`,
    `0 < G`, and `G ≤ max |gy| |gz|` has 2D Lebesgue measure at most `(v - u) / G`. -/
lemma volume_unitSquare_affine_strip_le {gy gz d0 u v G : ℝ}
    (hG : 0 < G) (hmax : G ≤ max |gy| |gz|) (huv : u ≤ v) :
    (volume.prod volume)
      ({yz : ℝ × ℝ | yz.1 ∈ Set.Icc (0 : ℝ) 1 ∧ yz.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        u ≤ gy * yz.1 + gz * yz.2 + d0 ∧ gy * yz.1 + gz * yz.2 + d0 ≤ v}) ≤
      ENNReal.ofReal ((v - u) / G) := by
  let E : Set (ℝ × ℝ) :=
    {yz : ℝ × ℝ | yz.1 ∈ Set.Icc (0 : ℝ) 1 ∧ yz.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      u ≤ gy * yz.1 + gz * yz.2 + d0 ∧ gy * yz.1 + gz * yz.2 + d0 ≤ v}
  have hEm : MeasurableSet E := by
    have hcl : IsClosed E := by
      have heq : E = (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩
          (fun yz : ℝ × ℝ => gy * yz.1 + gz * yz.2 + d0) ⁻¹' Set.Icc u v := by
        ext ⟨y, z⟩; simp [E, Set.mem_Icc]; tauto
      rw [heq]
      refine (isClosed_Icc.prod isClosed_Icc).inter (isClosed_Icc.preimage ?_)
      exact ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
        continuous_const
    exact hcl.measurableSet
  rcases le_max_iff.mp hmax with hgy | hgz
  · have hgy_ne : gy ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hgy; linarith
    rw [Measure.prod_apply_symm hEm]
    have hsec : ∀ z : ℝ, volume ((fun y : ℝ => (y, z)) ⁻¹' E) ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((v - u) / G)) z := by
      intro z
      simp only [Set.indicator_apply]
      split_ifs with hz
      · have hsub : (fun y : ℝ => (y, z)) ⁻¹' E ⊆
            {y : ℝ | u ≤ gy * y + (gz * z + d0) ∧ gy * y + (gz * z + d0) ≤ v} := by
          intro y hy
          exact ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
        refine le_trans (measure_mono hsub) (le_trans (volume_linear_slab_le hgy_ne huv) ?_)
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_left (by linarith) hG hgy
      · have hemp : (fun y : ℝ => (y, z)) ⁻¹' E = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hyE
          exact hz hyE.2.1
        rw [hemp, measure_empty]
    refine le_trans (lintegral_mono hsec) ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num
  · have hgz_ne : gz ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hgz; linarith
    rw [Measure.prod_apply hEm]
    have hsec : ∀ y : ℝ, volume (Prod.mk y ⁻¹' E) ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => ENNReal.ofReal ((v - u) / G)) y := by
      intro y
      simp only [Set.indicator_apply]
      split_ifs with hy
      · have hsub : Prod.mk y ⁻¹' E ⊆
            {z : ℝ | u ≤ gz * z + (gy * y + d0) ∧ gz * z + (gy * y + d0) ≤ v} := by
          intro z hz
          exact ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
        refine le_trans (measure_mono hsub) (le_trans (volume_linear_slab_le hgz_ne huv) ?_)
        apply ENNReal.ofReal_le_ofReal
        exact div_le_div_of_nonneg_left (by linarith) hG hgz
      · have hemp : Prod.mk y ⁻¹' E = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hzE
          exact hy hzE.1
        rw [hemp, measure_empty]
    refine le_trans (lintegral_mono hsec) ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    norm_num

/-- Integrates a baseline `C` plus a finite sum of affine-strip bumps over `EntryTubeX`. -/
theorem volume_subset_entryTubeX_le_affine_bump {K : Set Pt3} (hK : MeasurableSet K)
    (hsub : K ⊆ EntryTubeX) {C gy gz d0 G : ℝ} (hC : 0 ≤ C) (hG : 0 < G)
    (hmax : G ≤ max |gy| |gz|) (N : ℕ) (c u v : ℕ → ℝ)
    (hc : ∀ k < N, 0 ≤ c k) (huv : ∀ k < N, u k ≤ v k)
    (hfib : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {x : ℝ | mkPt3 x y z ∈ K} ≤
        ENNReal.ofReal (C + ∑ k ∈ Finset.range N,
          if u k ≤ gy * y + gz * z + d0 ∧ gy * y + gz * z + d0 ≤ v k then c k else 0)) :
    volume K ≤ ENNReal.ofReal (C + (1 / G) * ∑ k ∈ Finset.range N, c k * (v k - u k)) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  let strip : ℕ → Set (ℝ × ℝ) := fun k =>
    (fun yz : ℝ × ℝ => gy * yz.1 + gz * yz.2 + d0) ⁻¹' Set.Icc (u k) (v k)
  have hstrip_m : ∀ k, MeasurableSet (strip k) := fun k => by
    have haff : Measurable (fun yz : ℝ × ℝ => gy * yz.1 + gz * yz.2 + d0) :=
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).add
        measurable_const
    exact measurableSet_Icc.preimage haff
  let F : ℝ × ℝ → ENNReal := fun yz =>
    ENNReal.ofReal C + ∑ k ∈ Finset.range N, (strip k).indicator (fun _ => ENNReal.ofReal (c k)) yz
  have hFm : Measurable F := by
    have hsum_m : Measurable (fun yz : ℝ × ℝ =>
        ∑ k ∈ Finset.range N, (strip k).indicator (fun _ => ENNReal.ofReal (c k)) yz) :=
      Finset.measurable_sum _ fun k _ => measurable_const.indicator (hstrip_m k)
    exact measurable_const.add hsum_m
  have hfib' : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {x : ℝ | mkPt3 x y z ∈ K} ≤ F (y, z) := by
    intro y hy z hz
    refine le_trans (hfib y hy z hz) ?_
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N,
        if u k ≤ gy * y + gz * z + d0 ∧ gy * y + gz * z + d0 ≤ v k then c k else 0 :=
      Finset.sum_nonneg fun k hk => by
        split_ifs
        · exact hc k (Finset.mem_range.mp hk)
        · exact le_rfl
    rw [ENNReal.ofReal_add hC hsum_nn, ENNReal.ofReal_sum_of_nonneg]
    · apply le_of_eq; simp only [F]; congr 1; apply Finset.sum_congr rfl
      intro k _
      by_cases hcond : u k ≤ gy * y + gz * z + d0 ∧ gy * y + gz * z + d0 ≤ v k
      · have hmem : (y, z) ∈ strip k := hcond
        simp [hcond, hmem]
      · have hmem : (y, z) ∉ strip k := hcond
        simp [hcond, hmem]
    · intro k hk; split_ifs
      · exact hc k (Finset.mem_range.mp hk)
      · exact le_rfl
  refine le_trans (volume_subset_entryTubeX_le_lintegral hK hsub hFm hfib') ?_
  rw [ ← lintegral_indicator hQ F ]
  have hind_split : ∀ yz : ℝ × ℝ, Q.indicator F yz =
      Q.indicator (fun _ => ENNReal.ofReal C) yz +
      ∑ k ∈ Finset.range N, (Q ∩ strip k).indicator (fun _ => ENNReal.ofReal (c k)) yz := by
    intro yz
    by_cases hyz : yz ∈ Q
    · simp only [Set.indicator_apply, hyz, ↓reduceIte, F]
      congr 1; apply Finset.sum_congr rfl; intro k _
      by_cases hs : yz ∈ strip k
      · have hqs : yz ∈ Q ∩ strip k := ⟨hyz, hs⟩
        simp [hs, hqs]
      · have hns : yz ∉ Q ∩ strip k := fun h => hs h.2
        simp [hs, hns]
    · have hns : ∀ k, yz ∉ Q ∩ strip k := fun _ h => hyz h.1
      simp [hyz, hns]
  simp_rw [hind_split]
  rw [lintegral_add_left (measurable_const.indicator hQ),
      lintegral_finsetSum _ (fun k _ => measurable_const.indicator (hQ.inter (hstrip_m k))),
      lintegral_indicator hQ, setLIntegral_const, Measure.prod_prod, Real.volume_Icc]
  have hQone : ENNReal.ofReal C * (ENNReal.ofReal (1 - 0) * ENNReal.ofReal (1 - 0)) =
      ENNReal.ofReal C := by norm_num
  rw [hQone]
  have hterm_le : ∀ k ∈ Finset.range N,
      ∫⁻ yz : ℝ × ℝ, (Q ∩ strip k).indicator (fun _ => ENNReal.ofReal (c k)) yz
        ∂(volume.prod volume) ≤
      ENNReal.ofReal (c k * ((v k - u k) / G)) := by
    intro k hk
    have hkN := Finset.mem_range.mp hk
    rw [lintegral_indicator (hQ.inter (hstrip_m k)), setLIntegral_const]
    have hsub_eq : Q ∩ strip k =
        {yz : ℝ × ℝ | yz.1 ∈ Set.Icc (0 : ℝ) 1 ∧ yz.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          u k ≤ gy * yz.1 + gz * yz.2 + d0 ∧ gy * yz.1 + gz * yz.2 + d0 ≤ v k} := by
      ext ⟨y, z⟩; simp [Q, strip, Set.mem_Icc]; tauto
    rw [hsub_eq, ENNReal.ofReal_mul (hc k hkN)]
    exact mul_le_mul_right (volume_unitSquare_affine_strip_le hG hmax (huv k hkN)) _
  refine le_trans (add_le_add_right (Finset.sum_le_sum hterm_le) _) ?_
  have hterm_nn : ∀ k ∈ Finset.range N, 0 ≤ c k * ((v k - u k) / G) := fun k hk => by
    have hkN := Finset.mem_range.mp hk
    exact mul_nonneg (hc k hkN) (div_nonneg (by linarith [huv k hkN]) (le_of_lt hG))
  rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn, ← ENNReal.ofReal_add hC (Finset.sum_nonneg hterm_nn)]
  apply ENNReal.ofReal_le_ofReal
  have hpull : ∑ k ∈ Finset.range N, c k * ((v k - u k) / G) =
      (1 / G) * ∑ k ∈ Finset.range N, c k * (v k - u k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  linarith

/-- Single-slab volume bound: if a linear functional `a * p 0 + b * p 1 + c * p 2 + d` takes values
    in `[0, 1]` across `K ⊆ EntryTubeX` with `a ≠ 0`, then `volume K ≤ 1 / |a|`. -/
theorem volume_le_inv_abs_of_slab {K : Set Pt3} (hK : MeasurableSet K) (hsub : K ⊆ EntryTubeX)
    {a b c d : ℝ} (ha : a ≠ 0)
    (hslab : ∀ p ∈ K, 0 ≤ a * p 0 + b * p 1 + c * p 2 + d ∧
      a * p 0 + b * p 1 + c * p 2 + d ≤ 1) :
    volume K ≤ ENNReal.ofReal (1 / |a|) := by
  refine volume_subset_entryTubeX_le_const hK hsub fun y _ z _ => ?_
  have hfib_sub : {x : ℝ | mkPt3 x y z ∈ K} ⊆
      {x : ℝ | 0 ≤ a * x + (b * y + c * z + d) ∧ a * x + (b * y + c * z + d) ≤ 1} := by
    intro x hx
    have hp := hslab (mkPt3 x y z) hx
    simp only [mkPt3] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  refine le_trans (measure_mono hfib_sub) ?_
  simpa using volume_linear_slab_le (a := a) (b := b * y + c * z + d) (u := 0) (v := 1)
    ha (by norm_num)

/-- Opposite-sign `x`/`y` slope volume bound: if `g(K) ⊆ FirstElbowM M` with `s = R 1 0 > 0` and
    `a = R 0 0 < 0`, every `(y, z)`-fiber has measure at most `max (1 / s) (1 / |a|)`. -/
theorem volume_le_of_neg_x_pos_y_slope {K : Set Pt3} (hK : MeasurableSet K)
    (hsub : K ⊆ EntryTubeX) {M : ℝ} {R : Mat3} {t : Pt3}
    (hmov : rigidMap R t '' K ⊆ FirstElbowM M)
    (hs : 0 < R 1 0) (ha : R 0 0 < 0) :
    volume K ≤ ENNReal.ofReal (max (1 / R 1 0) (1 / |R 0 0|)) := by
  refine volume_subset_entryTubeX_le_const hK hsub fun y _ z _ => ?_
  let qx := R 0 1 * y + R 0 2 * z + t 0
  let qy := R 1 1 * y + R 1 2 * z + t 1
  let α := -qy / R 1 0
  let β := -qx / R 0 0
  by_cases hβ : β ≤ α + 1 / R 1 0
  · have hfib_sub : {x : ℝ | mkPt3 x y z ∈ K} ⊆ Set.Icc α (α + 1 / R 1 0) := by
      intro x hx
      have hmem := hmov ⟨mkPt3 x y z, hx, rfl⟩
      have hY_fn : rigidMap R t (mkPt3 x y z) 1 = R 1 0 * x + qy := by
        simp [rigidMap, matVec3, mkPt3, qy]; ring
      have hX_fn : rigidMap R t (mkPt3 x y z) 0 = R 0 0 * x + qx := by
        simp [rigidMap, matVec3, mkPt3, qx]; ring
      rcases hmem with hW1 | hW2
      · constructor
        · have hY0 : 0 ≤ R 1 0 * x + qy := by linarith [hW1.2.1, hY_fn]
          have : -qy ≤ x * R 1 0 := by linarith
          exact (div_le_iff₀ hs).mpr this
        · have hY1 : R 1 0 * x + qy ≤ 1 := by linarith [hW1.2.2.1, hY_fn]
          have : x ≤ (1 - qy) / R 1 0 := (le_div_iff₀ hs).mpr (by linarith)
          have hsplit : (1 - qy) / R 1 0 = α + 1 / R 1 0 := by simp [α]; ring
          linarith
      · constructor
        · have hY0 : 0 ≤ R 1 0 * x + qy := by linarith [hW2.2.2.1, hY_fn]
          exact (div_le_iff₀ hs).mpr (by linarith)
        · have hX0 : 0 ≤ R 0 0 * x + qx := by linarith [hW2.1, hX_fn]
          have hxβ : x ≤ β := (le_div_iff_of_neg ha).mpr (by linarith)
          linarith
    refine le_trans (measure_mono hfib_sub) ?_
    rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    linarith [le_max_left (1 / R 1 0) (1 / |R 0 0|)]
  · have hβ' : α + 1 / R 1 0 < β := lt_of_not_ge hβ
    have hfib_sub : {x : ℝ | mkPt3 x y z ∈ K} ⊆
        {x : ℝ | 0 ≤ R 0 0 * x + qx ∧ R 0 0 * x + qx ≤ 1} := by
      intro x hx
      have hmem := hmov ⟨mkPt3 x y z, hx, rfl⟩
      have hY_fn : rigidMap R t (mkPt3 x y z) 1 = R 1 0 * x + qy := by
        simp [rigidMap, matVec3, mkPt3, qy]; ring
      have hX_fn : rigidMap R t (mkPt3 x y z) 0 = R 0 0 * x + qx := by
        simp [rigidMap, matVec3, mkPt3, qx]; ring
      rcases hmem with hW1 | hW2
      · by_cases hXpos : 0 ≤ R 0 0 * x + qx
        · exact ⟨hXpos, by linarith [hW1.1, hX_fn]⟩
        · have hXneg : R 0 0 * x + qx < 0 := lt_of_not_ge hXpos
          have hx_gt_β : β < x := (div_lt_iff_of_neg ha).mpr (by linarith)
          have hY1 : R 1 0 * x + qy ≤ 1 := by linarith [hW1.2.2.1, hY_fn]
          have hx_le : x ≤ α + 1 / R 1 0 := by
            have : x ≤ (1 - qy) / R 1 0 := (le_div_iff₀ hs).mpr (by linarith)
            have hsplit : (1 - qy) / R 1 0 = α + 1 / R 1 0 := by simp [α]; ring
            linarith
          linarith
      · exact ⟨by linarith [hW2.1, hX_fn], by linarith [hW2.2.1, hX_fn]⟩
    refine le_trans (measure_mono hfib_sub) ?_
    refine le_trans (volume_linear_slab_le (ne_of_lt ha) (by norm_num)) ?_
    apply ENNReal.ofReal_le_ofReal
    have : (1 - 0) / |R 0 0| = 1 / |R 0 0| := by ring
    linarith [le_max_right (1 / R 1 0) (1 / |R 0 0|)]

/-! ## Section 3: Two-Pose Positive-Quadrant Tent Decomposition & `O(3)` Gradient Identity -/

/-- Exact `O(3)` row-orthonormality identity for the `(y, z)` gradient of the corner-gap affine
    function `δ₁(y, z) = β₁(y, z) - α₁(y, z) - 1 / s₁`. -/
lemma rowOrtho_gap_gradient_normSq {R : Mat3} (hR : IsRowOrtho3 R)
    (ha : R 0 0 ≠ 0) (hs : R 1 0 ≠ 0) :
    ((R 0 0 * R 1 1 - R 1 0 * R 0 1) / (R 0 0 * R 1 0)) ^ 2 +
    ((R 0 0 * R 1 2 - R 1 0 * R 0 2) / (R 0 0 * R 1 0)) ^ 2 =
      1 / (R 1 0) ^ 2 + 1 / (R 0 0) ^ 2 := by
  have h00 : R 0 0 * R 0 0 + R 0 1 * R 0 1 + R 0 2 * R 0 2 = 1 := by simpa using hR.1 0 0
  have h11 : R 1 0 * R 1 0 + R 1 1 * R 1 1 + R 1 2 * R 1 2 = 1 := by simpa using hR.1 1 1
  have h01 : R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2 = 0 := by simpa using hR.1 0 1
  have hnum : (R 0 0 * R 1 1 - R 1 0 * R 0 1) ^ 2 + (R 0 0 * R 1 2 - R 1 0 * R 0 2) ^ 2 =
      (R 0 0) ^ 2 + (R 1 0) ^ 2 := by
    calc
      (R 0 0 * R 1 1 - R 1 0 * R 0 1) ^ 2 + (R 0 0 * R 1 2 - R 1 0 * R 0 2) ^ 2
        = (R 0 0) ^ 2 * (R 1 0 * R 1 0 + R 1 1 * R 1 1 + R 1 2 * R 1 2) +
          (R 1 0) ^ 2 * (R 0 0 * R 0 0 + R 0 1 * R 0 1 + R 0 2 * R 0 2) -
          2 * R 0 0 * R 1 0 * (R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2) := by ring
      _ = (R 0 0) ^ 2 * 1 + (R 1 0) ^ 2 * 1 - 2 * R 0 0 * R 1 0 * 0 := by rw [h11, h00, h01]
      _ = (R 0 0) ^ 2 + (R 1 0) ^ 2 := by ring
  have hden : R 0 0 * R 1 0 ≠ 0 := mul_ne_zero ha hs
  field_simp [ha, hs, hden]
  linarith [hnum]

/-- Pointwise horizontal layer-cake upper bound for the clipped asymmetric tent
    `min Mcap (C + tent(δ))` over `N ≥ 1` levels. -/
lemma clipped_tent_le_staircase {C Mcap ds W2 δ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hC_lt : C < Mcap) :
    min Mcap (if δ ≤ 0 then C + ds + δ else max C (C + W2 - δ)) ≤
      C + ∑ k ∈ Finset.range N,
        if -max 0 (ds - (k : ℝ) / (N : ℝ) * (Mcap - C)) ≤ δ ∧
            δ ≤ max 0 (W2 - (k : ℝ) / (N : ℝ) * (Mcap - C))
        then (Mcap - C) / (N : ℝ) else 0 := by
  let h := Mcap - C
  have hh : 0 < h := by dsimp [h]; linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let step := h / (N : ℝ)
  have hstep : 0 < step := div_pos hh hNpos
  let u : ℕ → ℝ := fun k => -max 0 (ds - (k : ℝ) / (N : ℝ) * h)
  let v : ℕ → ℝ := fun k => max 0 (W2 - (k : ℝ) / (N : ℝ) * h)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, if u k ≤ δ ∧ δ ≤ v k then step else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith
  let t : ℝ := if δ ≤ 0 then min h (max 0 (ds + δ)) else min h (max 0 (W2 - δ))
  have ht_le_h : t ≤ h := by dsimp [t]; split_ifs <;> exact min_le_left _ _
  have hlhs : min Mcap (if δ ≤ 0 then C + ds + δ else max C (C + W2 - δ)) ≤ C + t := by
    by_cases hδ : δ ≤ 0
    · simp only [hδ, ↓reduceIte, t]
      by_cases h1 : Mcap ≤ C + ds + δ
      · rw [min_eq_left h1]
        have : min h (max 0 (ds + δ)) = h :=
          min_eq_left (le_trans (by dsimp [h]; linarith) (le_max_right 0 _))
        rw [this]; dsimp [h]; linarith
      · rw [min_eq_right (le_of_not_ge h1)]
        have : C + ds + δ ≤ C + min h (max 0 (ds + δ)) := by
          have hm : ds + δ ≤ min h (max 0 (ds + δ)) :=
            le_min (by dsimp [h]; linarith) (le_max_right 0 _)
          linarith
        exact this
    · simp only [hδ, ↓reduceIte, t]
      by_cases hW : W2 - δ ≤ 0
      · have hmaxC : max C (C + W2 - δ) = C := max_eq_left (by linarith)
        rw [hmaxC, min_eq_right (le_of_lt hC_lt)]
        have : min h (max 0 (W2 - δ)) = 0 := by
          rw [max_eq_left hW, min_eq_right (le_of_lt hh)]
        linarith
      · have hmaxW : max C (C + W2 - δ) = C + W2 - δ := max_eq_right (by linarith)
        rw [hmaxW]
        by_cases h1 : Mcap ≤ C + W2 - δ
        · rw [min_eq_left h1]
          have : min h (max 0 (W2 - δ)) = h :=
            min_eq_left (le_trans (by dsimp [h]; linarith) (le_max_right 0 _))
          rw [this]; dsimp [h]; linarith
        · rw [min_eq_right (le_of_not_ge h1)]
          have hm : W2 - δ ≤ min h (max 0 (W2 - δ)) :=
            le_min (by dsimp [h]; linarith) (le_max_right 0 _)
          linarith
  refine le_trans hlhs ?_
  by_cases ht0 : t ≤ 0
  · linarith
  · have ht_pos : 0 < t := lt_of_not_ge ht0
    let q : ℕ := Nat.floor ((N : ℝ) * t / h)
    let m : ℕ := min N (q + 1)
    have hm_le_N : m ≤ N := min_le_left _ _
    have hsub : Finset.range m ⊆ Finset.range N := Finset.range_mono hm_le_N
    have hall_active : ∀ k ∈ Finset.range m, (if u k ≤ δ ∧ δ ≤ v k then step else 0) = step := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hkq : k ≤ q := Nat.le_of_lt_succ (lt_of_lt_of_le hkm (min_le_right _ _))
      have hk_le_Nt : (k : ℝ) ≤ (N : ℝ) * t / h :=
        le_trans (Nat.cast_le.mpr hkq) (Nat.floor_le (by positivity))
      have hkh_le_t : (k : ℝ) / (N : ℝ) * h ≤ t := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hNpos).mpr ((le_div_iff₀ hh).mp hk_le_Nt |>.trans_eq (by ring))
      have hcond_k : u k ≤ δ ∧ δ ≤ v k := by
        by_cases hδ : δ ≤ 0
        · have ht_le : t ≤ max 0 (ds + δ) := by simp only [t, hδ, ↓reduceIte]; exact min_le_right _ _
          have hpos_ds : 0 < ds + δ := by
            by_contra hle
            have : max 0 (ds + δ) = 0 := max_eq_left (le_of_not_gt hle)
            linarith
          have h1 : (k : ℝ) / (N : ℝ) * h ≤ ds + δ := by
            rw [max_eq_right (le_of_lt hpos_ds)] at ht_le; linarith
          refine ⟨?_, le_trans hδ (le_max_left 0 _)⟩
          dsimp [u]
          have : -max 0 (ds - (k : ℝ) / (N : ℝ) * h) ≤ -(ds - (k : ℝ) / (N : ℝ) * h) :=
            neg_le_neg (le_max_right 0 _)
          linarith
        · have hδ_pos : 0 < δ := lt_of_not_ge hδ
          have ht_le : t ≤ max 0 (W2 - δ) := by simp only [t, hδ, ↓reduceIte]; exact min_le_right _ _
          have hpos_W : 0 < W2 - δ := by
            by_contra hle
            have : max 0 (W2 - δ) = 0 := max_eq_left (le_of_not_gt hle)
            linarith
          have h1 : (k : ℝ) / (N : ℝ) * h ≤ W2 - δ := by
            rw [max_eq_right (le_of_lt hpos_W)] at ht_le; linarith
          refine ⟨le_trans (neg_nonpos.mpr (le_max_left 0 _)) (le_of_lt hδ_pos), ?_⟩
          dsimp [v]
          exact le_trans (by linarith) (le_max_right 0 _)
      simp [hcond_k]
    have hsum_ge : (m : ℝ) * step ≤
        ∑ k ∈ Finset.range N, if u k ≤ δ ∧ δ ≤ v k then step else 0 := by
      calc
        (m : ℝ) * step = ∑ _k ∈ Finset.range m, step := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ∑ k ∈ Finset.range m, (if u k ≤ δ ∧ δ ≤ v k then step else 0) :=
          (Finset.sum_congr rfl hall_active).symm
        _ ≤ ∑ k ∈ Finset.range N, (if u k ≤ δ ∧ δ ≤ v k then step else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> linarith
    have ht_le_mstep : t ≤ (m : ℝ) * step := by
      rcases le_total N (q + 1) with hNq | hqN
      · have hmN : m = N := min_eq_left hNq
        rw [hmN]
        have : (N : ℝ) * step = h := by dsimp [step]; field_simp [ne_of_gt hNpos]
        linarith
      · have hmq : m = q + 1 := min_eq_right hqN
        rw [hmq, Nat.cast_add, Nat.cast_one]
        have hlt : (N : ℝ) * t / h < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        dsimp [step]
        rw [← mul_div_assoc]
        have h1 : (N : ℝ) * t < ((q : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hlt
        exact le_of_lt ((lt_div_iff₀ hNpos).mpr (by linarith))
    linarith

/-- Two-pose fiberwise tent bound in the positive quadrant `a₁ = R₁ 0 0 > 0`, `a₂ = R₂ 0 0 > 0`,
    `s₁ = R₁ 1 0 > 0`, `s₂ = R₂ 1 0 > 0`. -/
theorem two_pose_positive_quadrant_volume_bound {K : Set Pt3} (hK : MeasurableSet K)
    (hsub : K ⊆ EntryTubeX) {M : ℝ} {R1 R2 : Mat3} {t1 t2 : Pt3}
    (hO1 : IsRowOrtho3 R1)
    (hmov1 : rigidMap R1 t1 '' K ⊆ FirstElbowM M)
    (hmov2 : rigidMap R2 t2 '' K ⊆ FirstElbowM M)
    (hs1 : 0 < R1 1 0) (hs2 : 0 < R2 1 0)
    (ha1 : 0 < R1 0 0) (ha2 : 0 < R2 0 0)
    {C Mcap ds W2 G : ℝ} (N : ℕ) (hN : 1 ≤ N)
    (hC1 : 1 / R1 0 0 + 1 / R2 1 0 ≤ C)
    (hC_s1 : 1 / R1 1 0 ≤ C)
    (hC_ds : 1 / R1 0 0 + 1 / R1 1 0 ≤ C + ds)
    (hC_W2 : 1 / R2 0 0 + 1 / R2 1 0 ≤ C + W2)
    (hMcap : 1 / R2 0 0 + 1 / R2 1 0 ≤ Mcap ∨
      (R1 2 0 ≠ 0 ∧ 1 / |R1 2 0| ≤ Mcap) ∨
      (R2 2 0 ≠ 0 ∧ 1 / |R2 2 0| ≤ Mcap))
    (hG : 0 < G) (hG_sq : 2 * G ^ 2 ≤ 1 / (R1 1 0) ^ 2 + 1 / (R1 0 0) ^ 2) :
    volume K ≤ ENNReal.ofReal (if Mcap ≤ C then Mcap else
      C + (1 / G) * ∑ k ∈ Finset.range N, ((Mcap - C) / (N : ℝ)) *
        (max 0 (ds - (k : ℝ) / (N : ℝ) * (Mcap - C)) +
         max 0 (W2 - (k : ℝ) / (N : ℝ) * (Mcap - C)))) := by
  let a1 := R1 0 0
  let s1 := R1 1 0
  let a2 := R2 0 0
  let s2 := R2 1 0
  have hfib_cap : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      volume {x : ℝ | mkPt3 x y z ∈ K} ≤ ENNReal.ofReal Mcap := by
    intro y _ z _
    rcases hMcap with hA2S2 | ⟨hb1, hZ1⟩ | ⟨hb2, hZ2⟩
    · let qx2 := R2 0 1 * y + R2 0 2 * z + t2 0
      let qy2 := R2 1 1 * y + R2 1 2 * z + t2 1
      let α2 := -qy2 / s2
      let β2 := -qx2 / a2
      have hsub2 : {x : ℝ | mkPt3 x y z ∈ K} ⊆
          Set.Icc α2 (α2 + 1 / s2) ∪ Set.Icc β2 (β2 + 1 / a2) := by
        intro x hx
        have hm := hmov2 ⟨mkPt3 x y z, hx, rfl⟩
        have hX : rigidMap R2 t2 (mkPt3 x y z) 0 = a2 * x + qx2 := by
          simp [rigidMap, matVec3, mkPt3, qx2, a2]; ring
        have hY : rigidMap R2 t2 (mkPt3 x y z) 1 = s2 * x + qy2 := by
          simp [rigidMap, matVec3, mkPt3, qy2, s2]; ring
        by_cases hxβ : x < β2
        · left
          have hXneg : a2 * x + qx2 < 0 := by
            have := (lt_div_iff₀ ha2).mp hxβ; linarith
          rcases hm with hW1 | hW2
          · refine ⟨(div_le_iff₀ hs2).mpr (by linarith [hW1.2.1, hY]), ?_⟩
            have : x ≤ (1 - qy2) / s2 := (le_div_iff₀ hs2).mpr (by linarith [hW1.2.2.1, hY])
            have hsp : (1 - qy2) / s2 = α2 + 1 / s2 := by simp [α2]; ring
            linarith
          · linarith [hW2.1, hX]
        · right
          have hxβ' : β2 ≤ x := le_of_not_gt hxβ
          refine ⟨hxβ', ?_⟩
          have hX1 : a2 * x + qx2 ≤ 1 := by
            rcases hm with hW1 | hW2
            · linarith [hW1.1, hX]
            · linarith [hW2.2.1, hX]
          have : x ≤ (1 - qx2) / a2 := (le_div_iff₀ ha2).mpr (by linarith)
          have hsp : (1 - qx2) / a2 = β2 + 1 / a2 := by simp [β2]; ring
          linarith
      refine le_trans (measure_mono hsub2) (le_trans (measure_union_le _ _) ?_)
      have hp_s2 : 0 ≤ (α2 + 1 / s2) - α2 := by
        have : 0 < 1 / s2 := div_pos zero_lt_one hs2; linarith
      have hp_a2 : 0 ≤ (β2 + 1 / a2) - β2 := by
        have : 0 < 1 / a2 := div_pos zero_lt_one ha2; linarith
      rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add hp_s2 hp_a2]
      apply ENNReal.ofReal_le_ofReal
      linarith
    · have hslab : {x : ℝ | mkPt3 x y z ∈ K} ⊆
          {x : ℝ | 0 ≤ R1 2 0 * x + (R1 2 1 * y + R1 2 2 * z + t1 2) ∧
            R1 2 0 * x + (R1 2 1 * y + R1 2 2 * z + t1 2) ≤ 1} := by
        intro x hx
        have hm := hmov1 ⟨mkPt3 x y z, hx, rfl⟩
        have hZ : rigidMap R1 t1 (mkPt3 x y z) 2 =
            R1 2 0 * x + (R1 2 1 * y + R1 2 2 * z + t1 2) := by
          simp [rigidMap, matVec3, mkPt3]; ring
        rcases hm with hW1 | hW2
        · exact ⟨by linarith [hW1.2.2.2.1, hZ], by linarith [hW1.2.2.2.2, hZ]⟩
        · exact ⟨by linarith [hW2.2.2.2.2.1, hZ], by linarith [hW2.2.2.2.2.2, hZ]⟩
      refine le_trans (measure_mono hslab) (le_trans (volume_linear_slab_le hb1 (by norm_num)) ?_)
      apply ENNReal.ofReal_le_ofReal; linarith
    · have hslab : {x : ℝ | mkPt3 x y z ∈ K} ⊆
          {x : ℝ | 0 ≤ R2 2 0 * x + (R2 2 1 * y + R2 2 2 * z + t2 2) ∧
            R2 2 0 * x + (R2 2 1 * y + R2 2 2 * z + t2 2) ≤ 1} := by
        intro x hx
        have hm := hmov2 ⟨mkPt3 x y z, hx, rfl⟩
        have hZ : rigidMap R2 t2 (mkPt3 x y z) 2 =
            R2 2 0 * x + (R2 2 1 * y + R2 2 2 * z + t2 2) := by
          simp [rigidMap, matVec3, mkPt3]; ring
        rcases hm with hW1 | hW2
        · exact ⟨by linarith [hW1.2.2.2.1, hZ], by linarith [hW1.2.2.2.2, hZ]⟩
        · exact ⟨by linarith [hW2.2.2.2.2.1, hZ], by linarith [hW2.2.2.2.2.2, hZ]⟩
      refine le_trans (measure_mono hslab) (le_trans (volume_linear_slab_le hb2 (by norm_num)) ?_)
      apply ENNReal.ofReal_le_ofReal; linarith
  by_cases hMC : Mcap ≤ C
  · simp only [hMC, ↓reduceIte]
    exact volume_subset_entryTubeX_le_const hK hsub hfib_cap
  · simp only [hMC, ↓reduceIte]
    have hC_lt : C < Mcap := lt_of_not_ge hMC
    have hC_nn : 0 ≤ C := le_trans (by positivity) hC_s1
    let gy := (a1 * R1 1 1 - s1 * R1 0 1) / (a1 * s1)
    let gz := (a1 * R1 1 2 - s1 * R1 0 2) / (a1 * s1)
    let d0 := -t1 0 / a1 + t1 1 / s1 - 1 / s1
    have hgrad_sq : gy ^ 2 + gz ^ 2 = 1 / s1 ^ 2 + 1 / a1 ^ 2 :=
      rowOrtho_gap_gradient_normSq hO1 (ne_of_gt ha1) (ne_of_gt hs1)
    have hG_max : G ≤ max |gy| |gz| := by
      have hm_sq : 2 * G ^ 2 ≤ 2 * (max |gy| |gz|) ^ 2 := by
        have h1 : gy ^ 2 ≤ (max |gy| |gz|) ^ 2 := by
          rw [← sq_abs gy]; exact sq_le_sq' (by linarith [abs_nonneg gy, le_max_left |gy| |gz|]) (le_max_left _ _)
        have h2 : gz ^ 2 ≤ (max |gy| |gz|) ^ 2 := by
          rw [← sq_abs gz]; exact sq_le_sq' (by linarith [abs_nonneg gz, le_max_right |gy| |gz|]) (le_max_right _ _)
        linarith
      have hsq_le : G ^ 2 ≤ (max |gy| |gz|) ^ 2 := by linarith
      have hm_nn : 0 ≤ max |gy| |gz| := le_trans (abs_nonneg gy) (le_max_left |gy| |gz|)
      nlinarith
    let c_fn : ℕ → ℝ := fun _ => (Mcap - C) / (N : ℝ)
    let u_fn : ℕ → ℝ := fun k => -max 0 (ds - (k : ℝ) / (N : ℝ) * (Mcap - C))
    let v_fn : ℕ → ℝ := fun k => max 0 (W2 - (k : ℝ) / (N : ℝ) * (Mcap - C))
    have hc_nn : ∀ k < N, 0 ≤ c_fn k := fun _ _ => by dsimp [c_fn]; positivity
    have huv_le : ∀ k < N, u_fn k ≤ v_fn k := fun _ _ => by
      dsimp [u_fn, v_fn]
      exact le_trans (neg_nonpos.mpr (le_max_left 0 _)) (le_max_left 0 _)
    have hfib_tent : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
        volume {x : ℝ | mkPt3 x y z ∈ K} ≤
          ENNReal.ofReal (C + ∑ k ∈ Finset.range N,
            if u_fn k ≤ gy * y + gz * z + d0 ∧ gy * y + gz * z + d0 ≤ v_fn k then c_fn k else 0) := by
      intro y hy z hz
      let qx1 := R1 0 1 * y + R1 0 2 * z + t1 0
      let qy1 := R1 1 1 * y + R1 1 2 * z + t1 1
      let α1 := -qy1 / s1
      let β1 := -qx1 / a1
      let δ := gy * y + gz * z + d0
      have hδ_eq : δ = β1 - α1 - 1 / s1 := by
        have ha1_ne : a1 ≠ 0 := ne_of_gt ha1
        have hs1_ne : s1 ≠ 0 := ne_of_gt hs1
        dsimp [δ, gy, gz, d0, β1, α1, qx1, qy1]
        field_simp [ha1_ne, hs1_ne]
        ring
      have htent_raw : volume {x : ℝ | mkPt3 x y z ∈ K} ≤
          ENNReal.ofReal (if δ ≤ 0 then C + ds + δ else max C (C + W2 - δ)) := by
        by_cases hδ : δ ≤ 0
        · simp only [hδ, ↓reduceIte]
          have hβ_le : β1 ≤ α1 + 1 / s1 := by linarith [hδ_eq]
          have hsub1 : {x : ℝ | mkPt3 x y z ∈ K} ⊆ Set.Icc α1 (β1 + 1 / a1) := by
            intro x hx
            have hm := hmov1 ⟨mkPt3 x y z, hx, rfl⟩
            have hX : rigidMap R1 t1 (mkPt3 x y z) 0 = a1 * x + qx1 := by
              simp [rigidMap, matVec3, mkPt3, qx1, a1]; ring
            have hY : rigidMap R1 t1 (mkPt3 x y z) 1 = s1 * x + qy1 := by
              simp [rigidMap, matVec3, mkPt3, qy1, s1]; ring
            rcases hm with hW1 | hW2
            · refine ⟨(div_le_iff₀ hs1).mpr (by linarith [hW1.2.1, hY]), ?_⟩
              have : x ≤ (1 - qx1) / a1 := (le_div_iff₀ ha1).mpr (by linarith [hW1.1, hX])
              have hsp : (1 - qx1) / a1 = β1 + 1 / a1 := by simp [β1]; ring
              linarith
            · refine ⟨(div_le_iff₀ hs1).mpr (by linarith [hW2.2.2.1, hY]), ?_⟩
              have : x ≤ (1 - qx1) / a1 := (le_div_iff₀ ha1).mpr (by linarith [hW2.2.1, hX])
              have hsp : (1 - qx1) / a1 = β1 + 1 / a1 := by simp [β1]; ring
              linarith
          refine le_trans (measure_mono hsub1) ?_
          rw [Real.volume_Icc]
          apply ENNReal.ofReal_le_ofReal
          linarith [hδ_eq, hC_ds]
        · simp only [hδ, ↓reduceIte]
          have hδ_pos : 0 < δ := lt_of_not_ge hδ
          have hgap : α1 + 1 / s1 < β1 := by linarith [hδ_eq]
          let qx2 := R2 0 1 * y + R2 0 2 * z + t2 0
          let qy2 := R2 1 1 * y + R2 1 2 * z + t2 1
          let α2 := -qy2 / s2
          let β2 := -qx2 / a2
          have hp1_mem : ∀ x, mkPt3 x y z ∈ K →
              x ∈ Set.Icc α1 (α1 + 1 / s1) ∨ x ∈ Set.Icc β1 (β1 + 1 / a1) := by
            intro x hx
            have hm := hmov1 ⟨mkPt3 x y z, hx, rfl⟩
            have hX : rigidMap R1 t1 (mkPt3 x y z) 0 = a1 * x + qx1 := by
              simp [rigidMap, matVec3, mkPt3, qx1, a1]; ring
            have hY : rigidMap R1 t1 (mkPt3 x y z) 1 = s1 * x + qy1 := by
              simp [rigidMap, matVec3, mkPt3, qy1, s1]; ring
            by_cases hxβ : x < β1
            · left
              have hXneg : a1 * x + qx1 < 0 := by
                have := (lt_div_iff₀ ha1).mp hxβ; linarith
              rcases hm with hW1 | hW2
              · refine ⟨(div_le_iff₀ hs1).mpr (by linarith [hW1.2.1, hY]), ?_⟩
                have : x ≤ (1 - qy1) / s1 := (le_div_iff₀ hs1).mpr (by linarith [hW1.2.2.1, hY])
                have hsp : (1 - qy1) / s1 = α1 + 1 / s1 := by simp [α1]; ring
                linarith
              · linarith [hW2.1, hX]
            · right
              refine ⟨le_of_not_gt hxβ, ?_⟩
              have hX1 : a1 * x + qx1 ≤ 1 := by
                rcases hm with hW1 | hW2 <;> [linarith [hW1.1, hX]; linarith [hW2.2.1, hX]]
              have : x ≤ (1 - qx1) / a1 := (le_div_iff₀ ha1).mpr (by linarith)
              have hsp : (1 - qx1) / a1 = β1 + 1 / a1 := by simp [β1]; ring
              linarith
          have hp2_split : ∀ x, mkPt3 x y z ∈ K →
              (x < β2 ∧ x ∈ Set.Icc α2 (α2 + 1 / s2)) ∨
              (β2 ≤ x ∧ x ≤ β2 + 1 / a2) := by
            intro x hx
            have hm := hmov2 ⟨mkPt3 x y z, hx, rfl⟩
            have hX : rigidMap R2 t2 (mkPt3 x y z) 0 = a2 * x + qx2 := by
              simp [rigidMap, matVec3, mkPt3, qx2, a2]; ring
            have hY : rigidMap R2 t2 (mkPt3 x y z) 1 = s2 * x + qy2 := by
              simp [rigidMap, matVec3, mkPt3, qy2, s2]; ring
            by_cases hxβ : x < β2
            · left; refine ⟨hxβ, ?_⟩
              have hXneg : a2 * x + qx2 < 0 := by
                have := (lt_div_iff₀ ha2).mp hxβ; linarith
              rcases hm with hW1 | hW2
              · refine ⟨(div_le_iff₀ hs2).mpr (by linarith [hW1.2.1, hY]), ?_⟩
                have : x ≤ (1 - qy2) / s2 := (le_div_iff₀ hs2).mpr (by linarith [hW1.2.2.1, hY])
                have hsp : (1 - qy2) / s2 = α2 + 1 / s2 := by simp [α2]; ring
                linarith
              · linarith [hW2.1, hX]
            · right; refine ⟨le_of_not_gt hxβ, ?_⟩
              have hX1 : a2 * x + qx2 ≤ 1 := by
                rcases hm with hW1 | hW2 <;> [linarith [hW1.1, hX]; linarith [hW2.2.1, hX]]
              have : x ≤ (1 - qx2) / a2 := (le_div_iff₀ ha2).mpr (by linarith)
              have hsp : (1 - qx2) / a2 = β2 + 1 / a2 := by simp [β2]; ring
              linarith
          by_cases h2a : α1 + 1 / s1 ≤ β2
          · have hsub_a : {x : ℝ | mkPt3 x y z ∈ K} ⊆
                (Set.Icc α2 (α2 + 1 / s2) ∪ Set.Icc β1 (β1 + 1 / a1)) ∪ {α1 + 1 / s1} := by
              intro x hx
              rcases hp2_split x hx with ⟨_, hB2⟩ | ⟨hge, _⟩
              · exact Or.inl (Or.inl hB2)
              · rcases hp1_mem x hx with hB1 | hA1
                · right; simp only [Set.mem_singleton_iff]; linarith [hB1.2, hge, h2a]
                · exact Or.inl (Or.inr hA1)
            refine le_trans (measure_mono hsub_a) (le_trans (measure_union_le _ _) ?_)
            rw [Real.volume_singleton, add_zero]
            refine le_trans (measure_union_le _ _) ?_
            have hp_s2 : 0 ≤ (α2 + 1 / s2) - α2 := by
              have : 0 < 1 / s2 := div_pos zero_lt_one hs2; linarith
            have hp_a1 : 0 ≤ (β1 + 1 / a1) - β1 := by
              have : 0 < 1 / a1 := div_pos zero_lt_one ha1; linarith
            rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add hp_s2 hp_a1]
            apply ENNReal.ofReal_le_ofReal
            linarith [le_max_left C (C + W2 - δ), hC1]
          · by_cases h2b : β2 + 1 / a2 ≤ β1
            · have hsub_b : {x : ℝ | mkPt3 x y z ∈ K} ⊆
                  Set.Icc α1 (α1 + 1 / s1) ∪ {β1} := by
                intro x hx
                have hx_le : x ≤ β1 := by
                  rcases hp2_split x hx with ⟨hlt, _⟩ | ⟨_, hle⟩
                  · have : 0 < 1 / a2 := div_pos zero_lt_one ha2
                    linarith
                  · linarith
                rcases hp1_mem x hx with hB1 | hA1
                · exact Or.inl hB1
                · right; simp only [Set.mem_singleton_iff]; linarith [hA1.1, hx_le]
              refine le_trans (measure_mono hsub_b) (le_trans (measure_union_le _ _) ?_)
              rw [Real.volume_singleton, add_zero, Real.volume_Icc]
              apply ENNReal.ofReal_le_ofReal
              linarith [le_max_left C (C + W2 - δ), hC_s1]
            · have hsub_c : {x : ℝ | mkPt3 x y z ∈ K} ⊆
                  (Set.Icc α2 (α2 + 1 / s2) ∪ Set.Icc β2 (α1 + 1 / s1)) ∪
                  Set.Icc β1 (β2 + 1 / a2) := by
                intro x hx
                rcases hp2_split x hx with ⟨_, hB2⟩ | ⟨hge, hle⟩
                · exact Or.inl (Or.inl hB2)
                · rcases hp1_mem x hx with hB1 | hA1
                  · exact Or.inl (Or.inr ⟨hge, hB1.2⟩)
                  · exact Or.inr ⟨hA1.1, hle⟩
              refine le_trans (measure_mono hsub_c) (le_trans (measure_union_le _ _) ?_)
              refine le_trans (add_le_add_left (measure_union_le _ _) _) ?_
              rw [Real.volume_Icc, Real.volume_Icc, Real.volume_Icc]
              have hlen1 : 0 ≤ (α2 + 1 / s2) - α2 := by
                have : 0 < 1 / s2 := div_pos zero_lt_one hs2; linarith
              have hlen2 : 0 ≤ (α1 + 1 / s1) - β2 := by linarith
              have hlen3 : 0 ≤ (β2 + 1 / a2) - β1 := by linarith
              rw [← ENNReal.ofReal_add hlen1 hlen2,
                  ← ENNReal.ofReal_add (add_nonneg hlen1 hlen2) hlen3]
              apply ENNReal.ofReal_le_ofReal
              linarith [le_max_right C (C + W2 - δ), hδ_eq, hC_W2]
      have hmin_both : volume {x : ℝ | mkPt3 x y z ∈ K} ≤
          ENNReal.ofReal (min Mcap (if δ ≤ 0 then C + ds + δ else max C (C + W2 - δ))) := by
        rw [ENNReal.ofReal_min]
        exact le_min (hfib_cap y hy z hz) htent_raw
      refine le_trans hmin_both ?_
      apply ENNReal.ofReal_le_ofReal
      exact clipped_tent_le_staircase hN hC_lt
    refine le_trans (volume_subset_entryTubeX_le_affine_bump hK hsub hC_nn hG hG_max N c_fn u_fn
      v_fn hc_nn huv_le hfib_tent) ?_
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    congr 2
    apply Finset.sum_congr rfl; intro k _
    dsimp [c_fn, u_fn, v_fn]; ring

/-! ## Section 4: Forced First-Turn Tilt & Two-Angle Intermediate-Value Passage Reduction -/

private lemma sq_le_one_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have h1 := abs_le.mp h
  nlinarith

private lemma sq_lt_sq_of_abs_lt {x c : ℝ} (h : |x| < c) : x ^ 2 < c ^ 2 := by
  have hm := mul_self_lt_mul_self (abs_nonneg x) h
  have h1 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
  have h2 : c * c = c ^ 2 := (sq c).symm
  linarith

/-- Algebraic forced-tilt inequality for `M > 2 + √2`: if `Δq = R Δp` with `R ∈ SO(3)`,
    `(Δq)₁ = M`, `|(Δq)₀| ≤ 1`, `|(Δq)₂| ≤ 1`, `|(Δp)₁| ≤ 1`, and `|(Δp)₂| ≤ 1`, then
    `|R 1 0| ≥ 1 / √2`. -/
lemma forced_tilt_general_M {M : ℝ} (hM : 2 + Real.sqrt 2 < M) {R : Mat3} (hR : IsSO3 R)
    {dp : Pt3} (hdp1 : |dp 1| ≤ 1) (hdp2 : |dp 2| ≤ 1)
    (hdq0 : |matVec3 R dp 0| ≤ 1) (hdq1 : matVec3 R dp 1 = M) (hdq2 : |matVec3 R dp 2| ≤ 1) :
    1 / Real.sqrt 2 ≤ |R 1 0| := by
  have hs2_pos_raw : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq_raw : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra hlt
  have hw_lt_raw : |R 1 0| < 1 / Real.sqrt 2 := lt_of_not_ge hlt
  have hw_nn_raw : 0 ≤ |R 1 0| := abs_nonneg _
  have hw_mul_raw : |R 1 0| * Real.sqrt 2 < 1 := (lt_div_iff₀ hs2_pos_raw).mp hw_lt_raw
  have hw_sq_lt_raw : |R 1 0| ^ 2 < 1 / 2 := by
    have h1 : (|R 1 0| * Real.sqrt 2) ^ 2 < 1 ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg hw_nn_raw (le_of_lt hs2_pos_raw)), abs_one]
        exact hw_mul_raw)
    rw [mul_pow, hs2_sq_raw] at h1; linarith
  have hw1_nn : 0 ≤ 1 - |R 1 0| ^ 2 := by linarith
  have hcw_nn_raw : 0 ≤ Real.sqrt (1 - |R 1 0| ^ 2) := Real.sqrt_nonneg _
  have hcw_sq_raw : Real.sqrt (1 - |R 1 0| ^ 2) ^ 2 = 1 - |R 1 0| ^ 2 := Real.sq_sqrt hw1_nn
  have hr_nn_raw : 0 ≤ Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := Real.sqrt_nonneg _
  have hr_sq_raw : Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ^ 2 = dp 1 ^ 2 + dp 2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr_le_raw : Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith [sq_le_one_of_abs_le_one hdp1, sq_le_one_of_abs_le_one hdp2]
  have hrow1 : (R 1 0) ^ 2 + (R 1 1) ^ 2 + (R 1 2) ^ 2 = 1 := by
    have hrr := congr_fun (congr_fun (isSO3_mul_trans_self hR) 1) 1
    simpa [matMul3, matTrans3, idMat3, mkMat3, sq] using hrr
  have hnorm_raw : dp 0 ^ 2 + Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ^ 2 ≤ M ^ 2 + 2 := by
    have hpres := isSO3_preserves_normSq hR dp
    rw [hdq1] at hpres
    linarith [hr_sq_raw, hpres, sq_le_one_of_abs_le_one hdq0, sq_le_one_of_abs_le_one hdq2]
  have hcs_raw : |R 1 1 * dp 1 + R 1 2 * dp 2| ≤
      Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := by
    have hsq : (R 1 1 * dp 1 + R 1 2 * dp 2) ^ 2 ≤
        (Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2)) ^ 2 := by
      rw [mul_pow, hcw_sq_raw, hr_sq_raw, sq_abs]
      have hlag : (1 - R 1 0 ^ 2) * (dp 1 ^ 2 + dp 2 ^ 2) - (R 1 1 * dp 1 + R 1 2 * dp 2) ^ 2 =
          ((1 - R 1 0 ^ 2) - (R 1 1 ^ 2 + R 1 2 ^ 2)) * (dp 1 ^ 2 + dp 2 ^ 2) +
          (R 1 1 * dp 2 - R 1 2 * dp 1) ^ 2 := by ring
      have hzero : (1 - R 1 0 ^ 2) - (R 1 1 ^ 2 + R 1 2 ^ 2) = 0 := by linarith
      rw [hzero, zero_mul, zero_add] at hlag
      linarith [sq_nonneg (R 1 1 * dp 2 - R 1 2 * dp 1)]
    have hcr_nn : 0 ≤ Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) :=
      mul_nonneg hcw_nn_raw hr_nn_raw
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hcr_nn)
  have hM_le_raw : M ≤ |R 1 0| * |dp 0| +
      Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := by
    have h1 : M ≤ |R 1 0 * dp 0 + (R 1 1 * dp 1 + R 1 2 * dp 2)| := by
      have hexp : matVec3 R dp 1 = R 1 0 * dp 0 + (R 1 1 * dp 1 + R 1 2 * dp 2) := by
        simp [matVec3]; ring
      rw [← hexp, hdq1]; exact le_abs_self M
    have h2 := le_trans h1 (abs_add_le _ _)
    rw [abs_mul] at h2
    linarith [hcs_raw]
  have habs0_sq : |dp 0| ^ 2 = dp 0 ^ 2 := sq_abs _
  have habs0_nn : 0 ≤ |dp 0| := abs_nonneg _
  generalize Real.sqrt 2 = s2 at hM hs2_pos_raw hs2_sq_raw hw_mul_raw hr_le_raw
  generalize |R 1 0| = w at hw_nn_raw hw_mul_raw hw_sq_lt_raw hcw_nn_raw hcw_sq_raw hM_le_raw
  generalize Real.sqrt (1 - w ^ 2) = cw at hcw_nn_raw hcw_sq_raw hM_le_raw
  generalize Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) = r at hr_nn_raw hr_le_raw hnorm_raw hM_le_raw
  generalize |dp 0| = u at habs0_sq habs0_nn hM_le_raw
  have hu_le : u ≤ M + s2 - r := by
    have h1 : u ^ 2 ≤ (M + s2 - r) ^ 2 := by
      have hdiff : (M + s2 - r) ^ 2 - (M ^ 2 + s2 ^ 2 - r ^ 2) = 2 * (s2 - r) * (M - r) := by ring
      rw [hs2_sq_raw] at hdiff
      have hnn : 0 ≤ 2 * (s2 - r) * (M - r) := mul_nonneg (by linarith) (by linarith)
      linarith [habs0_sq, hnorm_raw]
    exact (abs_le_of_sq_le_sq' h1 (by linarith)).2
  have hcw_ge_w : w ≤ cw :=
    (abs_le_of_sq_le_sq' (by linarith [hcw_sq_raw, hw_sq_lt_raw]) hcw_nn_raw).2
  have hstep1 : w * u + cw * r ≤ w * M + s2 * cw := by
    have hm1 : w * u ≤ w * (M + s2 - r) := mul_le_mul_of_nonneg_left hu_le hw_nn_raw
    have hm2 : (cw - w) * r ≤ (cw - w) * s2 := mul_le_mul_of_nonneg_left hr_le_raw (by linarith)
    linarith
  have h1mw_pos : 0 < 1 - w := by
    have hw_lt1 : w < 1 := by
      by_contra hge
      have hw1 : 1 ≤ w := le_of_not_gt hge
      have : (1 : ℝ) * 1 ≤ w * w := mul_le_mul hw1 hw1 zero_le_one hw_nn_raw
      have hsqw : w * w = w ^ 2 := (sq w).symm
      linarith [hw_sq_lt_raw]
    linarith
  have hstep2 : s2 * cw ≤ (1 - w) * (2 + s2) := by
    have hsq : (s2 * cw) ^ 2 ≤ ((1 - w) * (2 + s2)) ^ 2 := by
      have hdiff : ((1 - w) * (2 + s2)) ^ 2 - (s2 * cw) ^ 2 =
          (1 - w) * ((4 + 4 * s2) * (1 - w * s2) + 4 * w * (s2 ^ 2 - 2)) := by
        calc ((1 - w) * (2 + s2)) ^ 2 - (s2 * cw) ^ 2
            = (1 - w) ^ 2 * (4 + 4 * s2 + s2 ^ 2) - s2 ^ 2 * cw ^ 2 := by ring
          _ = (1 - w) ^ 2 * (4 + 4 * s2 + 2) - 2 * (1 - w ^ 2) := by rw [hs2_sq_raw, hcw_sq_raw]
          _ = (1 - w) * ((4 + 4 * s2) - w * (8 + 4 * s2)) := by ring
          _ = (1 - w) * ((4 + 4 * s2) * (1 - w * s2) + 4 * w * (s2 ^ 2 - 2)) := by ring
      rw [hs2_sq_raw] at hdiff
      have h1 : 0 ≤ 4 + 4 * s2 := by linarith
      have h2 : 0 ≤ 1 - w * s2 := by linarith
      have hprod : 0 ≤ (1 - w) * ((4 + 4 * s2) * (1 - w * s2) + 4 * w * (2 - 2)) :=
        mul_nonneg (le_of_lt h1mw_pos) (by linarith [mul_nonneg h1 h2])
      linarith
    have hrhs_nn : 0 ≤ (1 - w) * (2 + s2) :=
      mul_nonneg (le_of_lt h1mw_pos) (by linarith)
    exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2
  have hstrict : (1 - w) * (2 + s2) < (1 - w) * M := mul_lt_mul_of_pos_left hM h1mw_pos
  linarith

/-- Sharper algebraic forced-tilt inequality at `M = 4`: under the same hypotheses with `(Δq)₁ = 4`,
    `|R 1 0| ≥ 7 / 9`. -/
lemma forced_tilt_M_eq_four {R : Mat3} (hR : IsSO3 R)
    {dp : Pt3} (hdp1 : |dp 1| ≤ 1) (hdp2 : |dp 2| ≤ 1)
    (hdq0 : |matVec3 R dp 0| ≤ 1) (hdq1 : matVec3 R dp 1 = 4) (hdq2 : |matVec3 R dp 2| ≤ 1) :
    (7 : ℝ) / 9 ≤ |R 1 0| := by
  have hs2_pos_raw : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq_raw : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra hlt
  have hw_lt_raw : |R 1 0| < 7 / 9 := lt_of_not_ge hlt
  have hw_nn_raw : 0 ≤ |R 1 0| := abs_nonneg _
  have hrow1 : (R 1 0) ^ 2 + (R 1 1) ^ 2 + (R 1 2) ^ 2 = 1 := by
    have hrr := congr_fun (congr_fun (isSO3_mul_trans_self hR) 1) 1
    simpa [matMul3, matTrans3, idMat3, mkMat3, sq] using hrr
  have hw1_nn : 0 ≤ 1 - |R 1 0| ^ 2 := by
    have h1 : |R 1 0| ^ 2 < (7 / 9) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 9)]; exact hw_lt_raw)
    linarith
  have hcw_nn_raw : 0 ≤ Real.sqrt (1 - |R 1 0| ^ 2) := Real.sqrt_nonneg _
  have hcw_sq_raw : Real.sqrt (1 - |R 1 0| ^ 2) ^ 2 = 1 - |R 1 0| ^ 2 := Real.sq_sqrt hw1_nn
  have hr_nn_raw : 0 ≤ Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := Real.sqrt_nonneg _
  have hr_sq_raw : Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ^ 2 = dp 1 ^ 2 + dp 2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr_le_raw : Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    linarith [sq_le_one_of_abs_le_one hdp1, sq_le_one_of_abs_le_one hdp2]
  have hnorm_raw : dp 0 ^ 2 + Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) ^ 2 ≤ 18 := by
    have hpres := isSO3_preserves_normSq hR dp
    rw [hdq1] at hpres
    linarith [hr_sq_raw, hpres, sq_le_one_of_abs_le_one hdq0, sq_le_one_of_abs_le_one hdq2]
  have hcs_raw : |R 1 1 * dp 1 + R 1 2 * dp 2| ≤
      Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := by
    have hsq : (R 1 1 * dp 1 + R 1 2 * dp 2) ^ 2 ≤
        (Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2)) ^ 2 := by
      rw [mul_pow, hcw_sq_raw, hr_sq_raw, sq_abs]
      have hlag : (1 - R 1 0 ^ 2) * (dp 1 ^ 2 + dp 2 ^ 2) - (R 1 1 * dp 1 + R 1 2 * dp 2) ^ 2 =
          ((1 - R 1 0 ^ 2) - (R 1 1 ^ 2 + R 1 2 ^ 2)) * (dp 1 ^ 2 + dp 2 ^ 2) +
          (R 1 1 * dp 2 - R 1 2 * dp 1) ^ 2 := by ring
      have hzero : (1 - R 1 0 ^ 2) - (R 1 1 ^ 2 + R 1 2 ^ 2) = 0 := by linarith
      rw [hzero, zero_mul, zero_add] at hlag
      linarith [sq_nonneg (R 1 1 * dp 2 - R 1 2 * dp 1)]
    have hcr_nn : 0 ≤ Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) :=
      mul_nonneg hcw_nn_raw hr_nn_raw
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hcr_nn)
  have h4_le_raw : 4 ≤ |R 1 0| * |dp 0| +
      Real.sqrt (1 - |R 1 0| ^ 2) * Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) := by
    have h1 : 4 ≤ |R 1 0 * dp 0 + (R 1 1 * dp 1 + R 1 2 * dp 2)| := by
      have hexp : matVec3 R dp 1 = R 1 0 * dp 0 + (R 1 1 * dp 1 + R 1 2 * dp 2) := by
        simp [matVec3]; ring
      rw [← hexp, hdq1]; norm_num
    have h2 := le_trans h1 (abs_add_le _ _)
    rw [abs_mul] at h2
    linarith [hcs_raw]
  have habs0_sq : |dp 0| ^ 2 = dp 0 ^ 2 := sq_abs _
  generalize Real.sqrt 2 = s2 at hs2_pos_raw hs2_sq_raw hr_le_raw
  generalize |R 1 0| = w at hw_lt_raw hw_nn_raw hcw_nn_raw hcw_sq_raw h4_le_raw
  generalize Real.sqrt (1 - w ^ 2) = cw at hcw_nn_raw hcw_sq_raw h4_le_raw
  generalize Real.sqrt (dp 1 ^ 2 + dp 2 ^ 2) = r at hr_nn_raw hr_le_raw hnorm_raw h4_le_raw
  generalize |dp 0| = u at habs0_sq h4_le_raw
  have hu_le : u ≤ 4 + (2 - r ^ 2) / 8 := by
    have : 0 ≤ (u - 4) ^ 2 := sq_nonneg _
    linarith
  have h4_le : 4 ≤ w * (4 + (2 - r ^ 2) / 8) + cw * r := by
    have : w * u ≤ w * (4 + (2 - r ^ 2) / 8) := mul_le_mul_of_nonneg_left hu_le hw_nn_raw
    linarith
  have hcw_gt : 4 * s2 / 9 < cw := by
    have hw2_lt : w ^ 2 < (7 / 9) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hw_nn_raw, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 9)]; exact hw_lt_raw)
    have hsq : (4 * s2 / 9) ^ 2 < cw ^ 2 := by
      calc (4 * s2 / 9) ^ 2 = 16 * s2 ^ 2 / 81 := by ring
        _ = 32 / 81 := by rw [hs2_sq_raw]; norm_num
        _ < 1 - w ^ 2 := by linarith
        _ = cw ^ 2 := hcw_sq_raw.symm
    by_contra hle
    have hge : cw ≤ 4 * s2 / 9 := le_of_not_gt hle
    have : cw * cw ≤ (4 * s2 / 9) * (4 * s2 / 9) := mul_le_mul hge hge hcw_nn_raw (by linarith)
    linarith [sq cw, sq (4 * s2 / 9)]
  have hcw_r : cw * r ≤ (4 * s2 / 9) * r + (7 / 4) * (7 / 9 - w) := by
    have hdiff_sq : (cw - 4 * s2 / 9) * (cw + 4 * s2 / 9) = (7 / 9 - w) * (7 / 9 + w) := by
      calc (cw - 4 * s2 / 9) * (cw + 4 * s2 / 9)
          = cw ^ 2 - 16 * s2 ^ 2 / 81 := by ring
        _ = (1 - w ^ 2) - 16 * 2 / 81 := by rw [hcw_sq_raw, hs2_sq_raw]
        _ = (7 / 9 - w) * (7 / 9 + w) := by ring
    have hprod : (cw - 4 * s2 / 9) * (8 * s2 / 9) ≤ (14 / 9) * (7 / 9 - w) := by
      have h1 : (cw - 4 * s2 / 9) * (8 * s2 / 9) ≤ (cw - 4 * s2 / 9) * (cw + 4 * s2 / 9) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (7 / 9 - w) * (7 / 9 + w) ≤ (7 / 9 - w) * (14 / 9) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hmul_r : (cw - 4 * s2 / 9) * (8 * s2 / 9) * r ≤ (14 / 9) * (7 / 9 - w) * s2 :=
      mul_le_mul hprod hr_le_raw hr_nn_raw (by linarith)
    have hsim : (cw - 4 * s2 / 9) * r * (8 * s2 / 9) ≤ ((7 / 4) * (7 / 9 - w)) * (8 * s2 / 9) := by
      have : (14 / 9) * (7 / 9 - w) * s2 = ((7 / 4) * (7 / 9 - w)) * (8 * s2 / 9) := by ring
      linarith
    have h8_pos : 0 < 8 * s2 / 9 := by linarith
    have := le_of_mul_le_mul_right hsim h8_pos
    linarith
  have hr2_le : r ^ 2 ≤ 2 := by
    have h := mul_self_le_mul_self hr_nn_raw hr_le_raw
    have h1 : r * r = r ^ 2 := (sq r).symm
    have h2 : s2 * s2 = s2 ^ 2 := (sq s2).symm
    linarith [hs2_sq_raw]
  have hw_part : w * (4 + (2 - r ^ 2) / 8) ≤
      (7 / 9) * (4 + (2 - r ^ 2) / 8) - 4 * (7 / 9 - w) := by
    have hdiff : ((7 / 9) * (4 + (2 - r ^ 2) / 8) - 4 * (7 / 9 - w)) -
        w * (4 + (2 - r ^ 2) / 8) = (7 / 9 - w) * ((2 - r ^ 2) / 8) := by ring
    have hnn : 0 ≤ (7 / 9 - w) * ((2 - r ^ 2) / 8) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hquad_le4 : (7 / 9) * (4 + (2 - r ^ 2) / 8) + (4 * s2 / 9) * r ≤ 4 := by
    have hfac : 4 - ((7 / 9) * (4 + (2 - r ^ 2) / 8) + (4 * s2 / 9) * r) =
        (1 / 72) * (s2 - r) * (25 * s2 - 7 * r) := by
      calc 4 - ((7 / 9) * (4 + (2 - r ^ 2) / 8) + (4 * s2 / 9) * r)
          = (50 - 32 * s2 * r + 7 * r ^ 2) / 72 := by ring
        _ = (25 * 2 - 32 * s2 * r + 7 * r ^ 2) / 72 := by norm_num
        _ = (25 * s2 ^ 2 - 32 * s2 * r + 7 * r ^ 2) / 72 := by rw [← hs2_sq_raw]
        _ = (1 / 72) * (s2 - r) * (25 * s2 - 7 * r) := by ring
    have hprod_nn : 0 ≤ (s2 - r) * (25 * s2 - 7 * r) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith

private lemma continuous_rigidMap_pt (R : Mat3) (t : Pt3) : Continuous (rigidMap R t) := by
  apply continuous_pi; intro i
  exact (((continuous_const.mul (continuous_apply 0)).add
    (continuous_const.mul (continuous_apply 1))).add
    (continuous_const.mul (continuous_apply 2))).add continuous_const

private lemma extract_two_tilted_poses {M s1 s2 τs' : ℝ}
    (hs1_pos : 0 < s1) (hs12 : s1 < s2) (hτs_pos : 0 < τs')
    {B K : Set Pt3} (hK_comp : IsCompact K) (hK_meas : MeasurableSet K)
    (hK_tube : K ⊆ EntryTubeX) (hvol_B_le_K : volume B ≤ volume K)
    {Rc : ℝ → Mat3} {vc : ℝ → Pt3} (hRc_cont : Continuous Rc)
    (hRc0 : Rc 0 = idMat3) (hRc_SO3 : ∀ τ : ℝ, IsSO3 (Rc τ))
    (hall_elbow : ∀ τ ∈ Set.Icc (0 : ℝ) τs', rigidMap (Rc τ) (vc τ) '' K ⊆ FirstElbowM M)
    (hwy_ge_s2 : s2 ≤ |Rc τs' 1 0|) :
    ∃ (K0 : Set Pt3) (R1 R2 : Mat3) (v1 v2 : Pt3),
      MeasurableSet K0 ∧ K0 ⊆ EntryTubeX ∧ volume B ≤ volume K0 ∧
      IsRowOrtho3 R1 ∧ IsRowOrtho3 R2 ∧
      (R1 0 0) ^ 2 + (R1 1 0) ^ 2 + (R1 2 0) ^ 2 = 1 ∧
      (R2 0 0) ^ 2 + (R2 1 0) ^ 2 + (R2 2 0) ^ 2 = 1 ∧
      R1 1 0 = s1 ∧ R2 1 0 = s2 ∧
      rigidMap R1 v1 '' K0 ⊆ FirstElbowM M ∧
      rigidMap R2 v2 '' K0 ⊆ FirstElbowM M := by
  have hwy_cont : Continuous (fun τ : ℝ => Rc τ 1 0) :=
    (continuous_apply 0).comp ((continuous_apply 1).comp hRc_cont)
  have hwy0 : Rc 0 1 0 = 0 := by simp [hRc0, idMat3, mkMat3]
  have hcol : ∀ τ : ℝ, (Rc τ 0 0) ^ 2 + (Rc τ 1 0) ^ 2 + (Rc τ 2 0) ^ 2 = 1 :=
    fun τ => by simpa [sq] using (hRc_SO3 τ).1 0 0
  rcases le_abs.mp hwy_ge_s2 with hpos_wy | hneg_wy
  · have hmem1 : s1 ∈ Set.Icc (Rc 0 1 0) (Rc τs' 1 0) :=
      ⟨by rw [hwy0]; linarith, le_trans (le_of_lt hs12) hpos_wy⟩
    have hmem2 : s2 ∈ Set.Icc (Rc 0 1 0) (Rc τs' 1 0) :=
      ⟨by rw [hwy0]; linarith, hpos_wy⟩
    obtain ⟨τ1, hτ1_Icc, hτ1_eq⟩ := intermediate_value_Icc (le_of_lt hτs_pos)
      hwy_cont.continuousOn hmem1
    obtain ⟨τ2, hτ2_Icc, hτ2_eq⟩ := intermediate_value_Icc (le_of_lt hτs_pos)
      hwy_cont.continuousOn hmem2
    exact ⟨K, Rc τ1, Rc τ2, vc τ1, vc τ2, hK_meas, hK_tube, hvol_B_le_K,
      isRowOrtho3_of_isSO3 (hRc_SO3 τ1), isRowOrtho3_of_isSO3 (hRc_SO3 τ2),
      hcol τ1, hcol τ2, hτ1_eq, hτ2_eq, hall_elbow τ1 hτ1_Icc, hall_elbow τ2 hτ2_Icc⟩
  · have hle_neg : Rc τs' 1 0 ≤ -s2 := by linarith
    have hmem1 : -s1 ∈ Set.Icc (Rc τs' 1 0) (Rc 0 1 0) :=
      ⟨by linarith, by rw [hwy0]; linarith⟩
    have hmem2 : -s2 ∈ Set.Icc (Rc τs' 1 0) (Rc 0 1 0) :=
      ⟨hle_neg, by rw [hwy0]; linarith⟩
    obtain ⟨τ1, hτ1_Icc, hτ1_eq⟩ := intermediate_value_Icc' (le_of_lt hτs_pos)
      hwy_cont.continuousOn hmem1
    obtain ⟨τ2, hτ2_Icc, hτ2_eq⟩ := intermediate_value_Icc' (le_of_lt hτs_pos)
      hwy_cont.continuousOn hmem2
    let Kr := reflXPt '' K
    have hKr_meas : MeasurableSet Kr :=
      (hK_comp.image (by
        apply continuous_pi; intro i; fin_cases i <;>
          simp [reflXPt, mkPt3] <;> [exact (continuous_apply 0).neg; exact continuous_apply 1;
            exact continuous_apply 2])).isClosed.measurableSet
    have hKr_tube : Kr ⊆ EntryTubeX := by
      rintro _ ⟨p, hp, rfl⟩
      have ht := hK_tube hp
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
    have hvol_Kr : volume B ≤ volume Kr := by rw [volume_reflXPt_image]; exact hvol_B_le_K
    have hmov_refl : ∀ τ ∈ Set.Icc (0 : ℝ) τs',
        rigidMap (reflXMat (Rc τ)) (vc τ) '' Kr ⊆ FirstElbowM M := by
      intro τ hτ
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [rigidMap_reflXMat]
      exact hall_elbow τ hτ ⟨p, hp, rfl⟩
    exact ⟨Kr, reflXMat (Rc τ1), reflXMat (Rc τ2), vc τ1, vc τ2,
      hKr_meas, hKr_tube, hvol_Kr,
      isRowOrtho3_reflXMat (isRowOrtho3_of_isSO3 (hRc_SO3 τ1)),
      isRowOrtho3_reflXMat (isRowOrtho3_of_isSO3 (hRc_SO3 τ2)),
      by simpa [reflXMat] using hcol τ1, by simpa [reflXMat] using hcol τ2,
      by simp [reflXMat, hτ1_eq], by simp [reflXMat, hτ2_eq],
      hmov_refl τ1 hτ1_Icc, hmov_refl τ2 hτ2_Icc⟩

private lemma tendsto_inv_add_two :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring

private lemma subcaseA_forced_peak_tilt {M s_peak : ℝ} (hM_pos : 0 < M)
    (hforceA : ∀ (R : Mat3) (dp : Pt3), IsSO3 R →
      |dp 1| ≤ 1 → |dp 2| ≤ 1 →
      |matVec3 R dp 0| ≤ 1 → matVec3 R dp 1 = M → |matVec3 R dp 2| ≤ 1 →
      s_peak ≤ |R 1 0|)
    {K : Set Pt3} (hK_comp : IsCompact K) (hK_conn : IsConnected K) (hK_tube : K ⊆ EntryTubeX)
    {R : Mat3} {v : Pt3} (hR : IsSO3 R) (helbow : rigidMap R v '' K ⊆ FirstElbowM M)
    {p_plus : Pt3} (hp_plus : p_plus ∈ K) (hp_plus_eq : rigidMap R v p_plus 1 = 1 + M)
    {p0 : Pt3} (hp0 : p0 ∈ K) (hp0_le1 : rigidMap R v p0 1 ≤ 1) :
    s_peak ≤ |R 1 0| := by
  have hinv_tendsto := tendsto_inv_add_two
  have hf_cont_K : ContinuousOn (fun p : Pt3 => rigidMap R v p 1) K :=
    ((continuous_apply 1).comp (continuous_rigidMap_pt R v)).continuousOn
  have hex_qn : ∀ n : ℕ, ∃ q ∈ K, rigidMap R v q 1 = 1 + M / ((n : ℝ) + 2) := by
    intro n
    have hdiv_pos : 0 < M / ((n : ℝ) + 2) := div_pos hM_pos (by positivity)
    have hdiv_lt : M / ((n : ℝ) + 2) < M :=
      div_lt_self hM_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmem_Icc : 1 + M / ((n : ℝ) + 2) ∈
        Set.Icc (rigidMap R v p0 1) (rigidMap R v p_plus 1) :=
      ⟨by linarith, by linarith [hp_plus_eq]⟩
    exact hK_conn.isPreconnected.intermediate_value hp0 hp_plus hf_cont_K hmem_Icc
  choose qn hqn_K hqn_y using hex_qn
  obtain ⟨p_minus, hp_minus, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hqn_K
  have hg_tend : Filter.Tendsto
      (fun n : ℕ => rigidMap R v (qn (φ n))) Filter.atTop (nhds (rigidMap R v p_minus)) :=
    ((continuous_rigidMap_pt R v).tendsto p_minus).comp hφ_tend
  have hqn_box : ∀ n : ℕ,
      0 ≤ rigidMap R v (qn n) 0 ∧ rigidMap R v (qn n) 0 ≤ 1 ∧
      0 ≤ rigidMap R v (qn n) 2 ∧ rigidMap R v (qn n) 2 ≤ 1 := by
    intro n
    have hm := helbow ⟨qn n, hqn_K n, rfl⟩
    have hy_gt1 : 1 < rigidMap R v (qn n) 1 := by
      rw [hqn_y n]; have : 0 < M / ((n : ℝ) + 2) := div_pos hM_pos (by positivity); linarith
    rcases hm with hW1 | hW2
    · linarith [hW1.2.2.1]
    · exact ⟨hW2.1, hW2.2.1, hW2.2.2.2.2.1, hW2.2.2.2.2.2⟩
  have hp_minus_box :
      0 ≤ rigidMap R v p_minus 0 ∧ rigidMap R v p_minus 0 ≤ 1 ∧
      rigidMap R v p_minus 1 = 1 ∧
      0 ≤ rigidMap R v p_minus 2 ∧ rigidMap R v p_minus 2 ≤ 1 := by
    have hx0 : 0 ≤ rigidMap R v p_minus 0 :=
      ge_of_tendsto ((continuous_apply 0).tendsto _ |>.comp hg_tend)
        (Filter.Eventually.of_forall fun n => (hqn_box (φ n)).1)
    have hx1 : rigidMap R v p_minus 0 ≤ 1 :=
      le_of_tendsto ((continuous_apply 0).tendsto _ |>.comp hg_tend)
        (Filter.Eventually.of_forall fun n => (hqn_box (φ n)).2.1)
    have hz0 : 0 ≤ rigidMap R v p_minus 2 :=
      ge_of_tendsto ((continuous_apply 2).tendsto _ |>.comp hg_tend)
        (Filter.Eventually.of_forall fun n => (hqn_box (φ n)).2.2.1)
    have hz1 : rigidMap R v p_minus 2 ≤ 1 :=
      le_of_tendsto ((continuous_apply 2).tendsto _ |>.comp hg_tend)
        (Filter.Eventually.of_forall fun n => (hqn_box (φ n)).2.2.2)
    have hy_lim : Filter.Tendsto (fun n : ℕ => 1 + M / (((φ n : ℕ) : ℝ) + 2))
        Filter.atTop (nhds 1) := by
      have h2 : Filter.Tendsto (fun n : ℕ => 1 + M * (1 / (((φ n : ℕ) : ℝ) + 2)))
          Filter.atTop (nhds (1 + M * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (hinv_tendsto.comp hφ_mono.tendsto_atTop))
      simpa [div_eq_mul_inv] using h2
    have hy_tend' : Filter.Tendsto (fun n : ℕ => 1 + M / (((φ n : ℕ) : ℝ) + 2))
        Filter.atTop (nhds (rigidMap R v p_minus 1)) := by
      have ht := ((continuous_apply 1).tendsto _).comp hg_tend
      exact ht.congr fun n => hqn_y (φ n)
    exact ⟨hx0, hx1, tendsto_nhds_unique hy_tend' hy_lim, hz0, hz1⟩
  have hp_plus_box :
      0 ≤ rigidMap R v p_plus 0 ∧ rigidMap R v p_plus 0 ≤ 1 ∧
      0 ≤ rigidMap R v p_plus 2 ∧ rigidMap R v p_plus 2 ≤ 1 := by
    rcases helbow ⟨p_plus, hp_plus, rfl⟩ with hW1 | hW2
    · linarith [hW1.2.2.1, hp_plus_eq]
    · exact ⟨hW2.1, hW2.2.1, hW2.2.2.2.2.1, hW2.2.2.2.2.2⟩
  let dp : Pt3 := fun i => p_plus i - p_minus i
  have hmat_diff : ∀ i : Fin 3, matVec3 R dp i = rigidMap R v p_plus i - rigidMap R v p_minus i := by
    intro i; simp [dp, rigidMap, matVec3]; ring
  have hpt_plus_tube := hK_tube hp_plus
  have hpt_minus_tube := hK_tube hp_minus
  exact hforceA R dp hR
    (abs_le.mpr ⟨by dsimp [dp]; linarith [hpt_plus_tube.1, hpt_minus_tube.2.1],
                 by dsimp [dp]; linarith [hpt_plus_tube.2.1, hpt_minus_tube.1]⟩)
    (abs_le.mpr ⟨by dsimp [dp]; linarith [hpt_plus_tube.2.2.1, hpt_minus_tube.2.2.2],
                 by dsimp [dp]; linarith [hpt_plus_tube.2.2.2, hpt_minus_tube.2.2.1]⟩)
    (abs_le.mpr ⟨by rw [hmat_diff 0]; linarith [hp_plus_box.1, hp_minus_box.2.1],
                 by rw [hmat_diff 0]; linarith [hp_plus_box.2.1, hp_minus_box.1]⟩)
    (by rw [hmat_diff 1, hp_plus_eq, hp_minus_box.2.2.1]; ring)
    (abs_le.mpr ⟨by rw [hmat_diff 2]; linarith [hp_plus_box.2.2.1, hp_minus_box.2.2.2],
                 by rw [hmat_diff 2]; linarith [hp_plus_box.2.2.2, hp_minus_box.2.2.1]⟩)

/-- Passage-to-two-poses reduction: any bounded connected set `B ⊂ ℝ³` admitting a continuous
    `SO(3)` passage through `CorridorKM M` (`M > 0`) either has `volume B ≤ 9 / 4` (from Subcase B
    when `s_peak ≤ 7 / 9`), or yields a compact subset `K₀ ⊆ EntryTubeX` with `volume B ≤ volume K₀`
    and two row-orthogonal poses `(R₁, t₁), (R₂, t₂)` inside `FirstElbowM M` achieving any prescribed
    positive tilt pair `0 < s₁ < s₂ ≤ s_peak` (`R₁ 1 0 = s₁`, `R₂ 1 0 = s₂`), provided `s_peak`
    is forced in Subcase A. -/
theorem two_angle_passage_reduction {M s1 s2 s_peak : ℝ} (hM_pos : 0 < M)
    (hs1_pos : 0 < s1) (hs12 : s1 < s2) (hs2_peak : s2 ≤ s_peak) (hpeak_bound : s_peak ≤ 7 / 9)
    (hforceA : ∀ (R : Mat3) (dp : Pt3), IsSO3 R →
      |dp 1| ≤ 1 → |dp 2| ≤ 1 →
      |matVec3 R dp 0| ≤ 1 → matVec3 R dp 1 = M → |matVec3 R dp 2| ≤ 1 →
      s_peak ≤ |R 1 0|)
    {B : Set Pt3} (hB_bdd : Bornology.IsBounded B) (hB_conn : IsConnected B)
    {R_traj : ℝ → Mat3} {t_traj : ℝ → Pt3}
    (hR_cont : ContinuousOn R_traj (Set.Icc 0 1))
    (ht_cont : ContinuousOn t_traj (Set.Icc 0 1))
    (hSO3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ))
    (hstart : rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX)
    (hend : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZM M)
    (hcorr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorKM M) :
    volume B ≤ ENNReal.ofReal (9 / 4) ∨
    ∃ (K0 : Set Pt3) (R1 R2 : Mat3) (v1 v2 : Pt3),
      MeasurableSet K0 ∧ K0 ⊆ EntryTubeX ∧ volume B ≤ volume K0 ∧
      IsRowOrtho3 R1 ∧ IsRowOrtho3 R2 ∧
      (R1 0 0) ^ 2 + (R1 1 0) ^ 2 + (R1 2 0) ^ 2 = 1 ∧
      (R2 0 0) ^ 2 + (R2 1 0) ^ 2 + (R2 2 0) ^ 2 = 1 ∧
      R1 1 0 = s1 ∧ R2 1 0 = s2 ∧
      rigidMap R1 v1 '' K0 ⊆ FirstElbowM M ∧
      rigidMap R2 v2 '' K0 ⊆ FirstElbowM M := by
  let K1 : Set Pt3 := closure B
  have hK1_comp : IsCompact K1 := hB_bdd.isCompact_closure
  have hK1_conn : IsConnected K1 := hB_conn.closure
  have hstart1 : rigidMap (R_traj 0) (t_traj 0) '' K1 ⊆ ChamberSX :=
    Set.Subset.trans (image_closure_subset_closure_image (continuous_rigidMap_pt _ _))
      (isClosed_chamberSX.closure_subset_iff.mpr hstart)
  have hend1 : rigidMap (R_traj 1) (t_traj 1) '' K1 ⊆ ChamberSZM M :=
    Set.Subset.trans (image_closure_subset_closure_image (continuous_rigidMap_pt _ _))
      ((isClosed_chamberSZM M).closure_subset_iff.mpr hend)
  have hcorr1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' K1 ⊆ CorridorKM M :=
    fun τ hτ => Set.Subset.trans (image_closure_subset_closure_image (continuous_rigidMap_pt _ _))
      ((isClosed_corridorKM M).closure_subset_iff.mpr (hcorr τ hτ))
  let clamp01 : ℝ → ℝ := fun τ => max 0 (min 1 τ)
  have hclamp_cont : Continuous clamp01 :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ τ : ℝ, clamp01 τ ∈ Set.Icc (0 : ℝ) 1 := fun τ =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_id : ∀ τ ∈ Set.Icc (0 : ℝ) 1, clamp01 τ = τ := fun τ ⟨h0, h1⟩ => by
    simp [clamp01, min_eq_right h1, max_eq_right h0]
  let R0 := R_traj 0
  let t0 := t_traj 0
  have hR0 : IsSO3 R0 := hSO3 0 ⟨by norm_num, by norm_num⟩
  let K : Set Pt3 := rigidMap R0 t0 '' K1
  have hK_comp : IsCompact K := hK1_comp.image (continuous_rigidMap_pt R0 t0)
  have hK_conn : IsConnected K := hK1_conn.image _ (continuous_rigidMap_pt R0 t0).continuousOn
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_SX : K ⊆ ChamberSX := hstart1
  have hK_tube : K ⊆ EntryTubeX := fun p hp =>
    ⟨(hK_SX hp).2.1, (hK_SX hp).2.2.1, (hK_SX hp).2.2.2.1, (hK_SX hp).2.2.2.2⟩
  have hvol_B_le_K : volume B ≤ volume K := by
    have hdet0 : |det3 R0| = 1 := by rw [hR0.2, abs_one]
    rw [volume_rigidMap_image_of_abs_det_one hdet0 t0 K1]
    exact measure_mono subset_closure
  let Rc : ℝ → Mat3 := fun τ => matMul3 (R_traj (clamp01 τ)) (matTrans3 R0)
  let vc : ℝ → Pt3 := fun τ i => t_traj (clamp01 τ) i - matVec3 (Rc τ) t0 i
  have hRc_SO3 : ∀ τ : ℝ, IsSO3 (Rc τ) := fun τ =>
    isSO3_matMul3 (hSO3 _ (hclamp_mem τ)) (isSO3_trans hR0)
  have hRc_cont : Continuous Rc := by
    have hRt : Continuous (fun τ => R_traj (clamp01 τ)) :=
      hR_cont.comp_continuous hclamp_cont hclamp_mem
    apply continuous_pi; intro i; apply continuous_pi; intro j
    simp only [Rc, matMul3]
    have c0 : Continuous (fun τ => R_traj (clamp01 τ) i 0) :=
      (continuous_apply 0).comp ((continuous_apply i).comp hRt)
    have c1 : Continuous (fun τ => R_traj (clamp01 τ) i 1) :=
      (continuous_apply 1).comp ((continuous_apply i).comp hRt)
    have c2 : Continuous (fun τ => R_traj (clamp01 τ) i 2) :=
      (continuous_apply 2).comp ((continuous_apply i).comp hRt)
    exact ((c0.mul continuous_const).add (c1.mul continuous_const)).add (c2.mul continuous_const)
  have hvc_cont : Continuous vc := by
    have htt : Continuous (fun τ => t_traj (clamp01 τ)) :=
      ht_cont.comp_continuous hclamp_cont hclamp_mem
    apply continuous_pi; intro i
    have ci : Continuous (fun τ => t_traj (clamp01 τ) i) := (continuous_apply i).comp htt
    have r0 : Continuous (fun τ => Rc τ i 0) := (continuous_apply 0).comp ((continuous_apply i).comp hRc_cont)
    have r1 : Continuous (fun τ => Rc τ i 1) := (continuous_apply 1).comp ((continuous_apply i).comp hRc_cont)
    have r2 : Continuous (fun τ => Rc τ i 2) := (continuous_apply 2).comp ((continuous_apply i).comp hRc_cont)
    simp only [vc, matVec3]
    exact ci.sub (((r0.mul continuous_const).add (r1.mul continuous_const)).add (r2.mul continuous_const))
  have hcomp_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : Pt3,
      rigidMap (Rc τ) (vc τ) (rigidMap R0 t0 p) = rigidMap (R_traj τ) (t_traj τ) p := by
    intro τ hτ p
    have hcτ : clamp01 τ = τ := hclamp_id τ hτ
    have htr_id : matMul3 (matTrans3 R0) R0 = idMat3 := by
      ext i j; have h := hR0.1 i j
      fin_cases i <;> fin_cases j <;> simpa [matMul3, matTrans3, idMat3, mkMat3] using h
    ext i
    have hlin : matVec3 (Rc τ) (rigidMap R0 t0 p) i =
        matVec3 (R_traj τ) p i + matVec3 (Rc τ) t0 i := by
      have hadd : matVec3 (Rc τ) (rigidMap R0 t0 p) i =
          matVec3 (Rc τ) (matVec3 R0 p) i + matVec3 (Rc τ) t0 i := by
        simp only [rigidMap, matVec3]; ring
      rw [hadd, ← matVec3_matMul3]
      have hmul : matMul3 (Rc τ) R0 = R_traj τ := by
        dsimp [Rc]; rw [hcτ, matMul3_assoc, htr_id, matMul3_idMat3_right]
      rw [hmul]
    simp only [rigidMap, vc]; rw [hlin, hcτ]; ring
  have hRc0 : Rc 0 = idMat3 := by
    dsimp [Rc]; rw [hclamp_id 0 ⟨by norm_num, by norm_num⟩]; exact isSO3_mul_trans_self hR0
  have hvc0 : vc 0 = mkPt3 0 0 0 := by
    ext i; have hc0 : clamp01 0 = 0 := hclamp_id 0 ⟨by norm_num, by norm_num⟩
    fin_cases i <;> simp [vc, hRc0, hc0, idMat3, mkMat3, matVec3, mkPt3, t0]
  have hK_corr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (Rc τ) (vc τ) '' K ⊆ CorridorKM M := by
    intro τ hτ; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hcomp_eq τ hτ p]; exact hcorr1 τ hτ ⟨p, hp, rfl⟩
  have hK_end : rigidMap (Rc 1) (vc 1) '' K ⊆ ChamberSZM M := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [hcomp_eq 1 ⟨by norm_num, by norm_num⟩ p]; exact hend1 ⟨p, hp, rfl⟩
  have hjoint_cont : Continuous (fun x : ℝ × Pt3 => rigidMap (Rc x.1) (vc x.1) x.2) := by
    apply continuous_pi; intro i
    have r0 : Continuous (fun x : ℝ × Pt3 => Rc x.1 i 0) :=
      (continuous_apply 0).comp ((continuous_apply i).comp (hRc_cont.comp continuous_fst))
    have r1 : Continuous (fun x : ℝ × Pt3 => Rc x.1 i 1) :=
      (continuous_apply 1).comp ((continuous_apply i).comp (hRc_cont.comp continuous_fst))
    have r2 : Continuous (fun x : ℝ × Pt3 => Rc x.1 i 2) :=
      (continuous_apply 2).comp ((continuous_apply i).comp (hRc_cont.comp continuous_fst))
    have vi : Continuous (fun x : ℝ × Pt3 => vc x.1 i) :=
      (continuous_apply i).comp (hvc_cont.comp continuous_fst)
    have p0 : Continuous (fun x : ℝ × Pt3 => x.2 0) := (continuous_apply 0).comp continuous_snd
    have p1 : Continuous (fun x : ℝ × Pt3 => x.2 1) := (continuous_apply 1).comp continuous_snd
    have p2 : Continuous (fun x : ℝ × Pt3 => x.2 2) := (continuous_apply 2).comp continuous_snd
    simp only [rigidMap, matVec3]
    exact (((r0.mul p0).add (r1.mul p1)).add (r2.mul p2)).add vi
  let Pset : Set (ℝ × Pt3) :=
    (Set.Icc (0 : ℝ) 1 ×ˢ K) ∩ {x : ℝ × Pt3 | 1 + M ≤ rigidMap (Rc x.1) (vc x.1) x.2 1}
  have hP_comp : IsCompact Pset :=
    (isCompact_Icc.prod hK_comp).inter_right
      (isClosed_le continuous_const ((continuous_apply 1).comp hjoint_cont))
  let Z : Set ℝ := Prod.fst '' Pset
  have hZ_comp : IsCompact Z := hP_comp.image continuous_fst
  obtain ⟨p_any, hp_any⟩ := hK_conn.nonempty
  have hZ_ne : Z.Nonempty :=
    ⟨1, ⟨(1, p_any), ⟨⟨⟨by norm_num, by norm_num⟩, hp_any⟩, (hK_end ⟨p_any, hp_any, rfl⟩).2.2.1⟩, rfl⟩⟩
  let τs : ℝ := sInf Z
  rcases hZ_comp.sInf_mem hZ_ne with ⟨⟨τs_pt, p_plus⟩, ⟨⟨hτs_Icc_raw, hp_plus⟩, hge_1M_raw⟩, hτ_eq⟩
  simp only at hτ_eq
  rw [hτ_eq] at hτs_Icc_raw hge_1M_raw
  have hτs_pos : 0 < τs := by
    rcases eq_or_lt_of_le hτs_Icc_raw.1 with h0 | hpos
    · exfalso
      have hge0 : 1 + M ≤ rigidMap (Rc 0) (vc 0) p_plus 1 := by rw [h0]; exact hge_1M_raw
      rw [hRc0, hvc0] at hge0
      have hid : rigidMap idMat3 (mkPt3 0 0 0) p_plus 1 = p_plus 1 := by
        simp [rigidMap, matVec3, idMat3, mkMat3, mkPt3]
      rw [hid] at hge0
      linarith [(hK_SX hp_plus).2.2.1]
    · exact hpos
  have hbefore_lt : ∀ τ ∈ Set.Ico (0 : ℝ) τs, ∀ p ∈ K, rigidMap (Rc τ) (vc τ) p 1 < 1 + M := by
    intro τ ⟨h0, hlt⟩ p hp; by_contra hge
    have hmemZ : τ ∈ Z :=
      ⟨(τ, p), ⟨⟨⟨h0, le_trans (le_of_lt hlt) hτs_Icc_raw.2⟩, hp⟩, le_of_not_gt hge⟩, rfl⟩
    exact not_lt_of_ge (csInf_le hZ_comp.bddBelow hmemZ) hlt
  have hbefore_elbow : ∀ τ ∈ Set.Ico (0 : ℝ) τs, rigidMap (Rc τ) (vc τ) '' K ⊆ FirstElbowM M := by
    intro τ hτ; rintro _ ⟨p, hp, rfl⟩
    have hlt := hbefore_lt τ hτ p hp
    rcases hK_corr τ ⟨hτ.1, le_trans (le_of_lt hτ.2) hτs_Icc_raw.2⟩ ⟨p, hp, rfl⟩ with (hSX | hSY) | hSZ
    · exact Or.inl ⟨by linarith [hSX.1], hSX.2.1, hSX.2.2.1, hSX.2.2.2.1, hSX.2.2.2.2⟩
    · exact Or.inr ⟨hSY.1, hSY.2.1, hSY.2.2.1, by linarith [hSY.2.2.2.1], hSY.2.2.2.2.1, hSY.2.2.2.2.2⟩
    · linarith [hSZ.2.2.1]
  have hseq_tendsto : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * τs)
      Filter.atTop (nhds τs) := by
    have h2 : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * τs) Filter.atTop
        (nhds ((1 - 0) * τs)) := (tendsto_const_nhds.sub tendsto_inv_add_two).mul tendsto_const_nhds
    simpa using h2
  have hseq_Ico : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) * τs ∈ Set.Ico (0 : ℝ) τs := fun n => by
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hn2_pos
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2_pos]; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨mul_nonneg (by linarith) (le_of_lt hτs_pos), ?_⟩
    have : (1 - 1 / ((n : ℝ) + 2)) * τs < 1 * τs :=
      mul_lt_mul_of_pos_right (by linarith) hτs_pos
    linarith
  have hpt_seq_cont : ∀ p : Pt3, Continuous (fun τ : ℝ => rigidMap (Rc τ) (vc τ) p) := fun p => by
    apply continuous_pi; intro i
    have r0 : Continuous (fun τ : ℝ => Rc τ i 0) :=
      (continuous_apply 0).comp ((continuous_apply i).comp hRc_cont)
    have r1 : Continuous (fun τ : ℝ => Rc τ i 1) :=
      (continuous_apply 1).comp ((continuous_apply i).comp hRc_cont)
    have r2 : Continuous (fun τ : ℝ => Rc τ i 2) :=
      (continuous_apply 2).comp ((continuous_apply i).comp hRc_cont)
    have vi : Continuous (fun τ : ℝ => vc τ i) := (continuous_apply i).comp hvc_cont
    simp only [rigidMap, matVec3]
    exact (((r0.mul continuous_const).add (r1.mul continuous_const)).add
      (r2.mul continuous_const)).add vi
  have helbow_at_star : rigidMap (Rc τs) (vc τs) '' K ⊆ FirstElbowM M := by
    rintro _ ⟨p, hp, rfl⟩
    exact (isClosed_firstElbowM M).mem_of_tendsto
      (((hpt_seq_cont p).tendsto τs).comp hseq_tendsto)
      (Filter.Eventually.of_forall fun n => hbefore_elbow _ (hseq_Ico n) ⟨p, hp, rfl⟩)
  have hall_elbow : ∀ τ ∈ Set.Icc (0 : ℝ) τs, rigidMap (Rc τ) (vc τ) '' K ⊆ FirstElbowM M := by
    intro τ ⟨h0, hle⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact helbow_at_star
    · exact hbefore_elbow τ ⟨h0, hlt⟩
  have hp_plus_eq : rigidMap (Rc τs) (vc τs) p_plus 1 = 1 + M := by
    have hge_1M : 1 + M ≤ rigidMap (Rc τs) (vc τs) p_plus 1 := hge_1M_raw
    have hle : rigidMap (Rc τs) (vc τs) p_plus 1 ≤ 1 + M := by
      have htend : Filter.Tendsto
          (fun n : ℕ => rigidMap (Rc ((1 - 1 / ((n : ℝ) + 2)) * τs))
            (vc ((1 - 1 / ((n : ℝ) + 2)) * τs)) p_plus 1)
          Filter.atTop (nhds (rigidMap (Rc τs) (vc τs) p_plus 1)) :=
        (((continuous_apply 1).comp (hpt_seq_cont p_plus)).tendsto τs).comp hseq_tendsto
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n =>
        le_of_lt (hbefore_lt _ (hseq_Ico n) p_plus hp_plus))
    linarith
  by_cases hsubA : ∃ p0 ∈ K, rigidMap (Rc τs) (vc τs) p0 1 ≤ 1
  · rcases hsubA with ⟨p0, hp0, hp0_le1⟩
    have hforce := subcaseA_forced_peak_tilt hM_pos hforceA hK_comp hK_conn hK_tube
      (hRc_SO3 τs) helbow_at_star hp_plus hp_plus_eq hp0 hp0_le1
    exact Or.inr (extract_two_tilted_poses hs1_pos hs12 hτs_pos hK_comp hK_meas hK_tube
      hvol_B_le_K hRc_cont hRc0 hRc_SO3 hall_elbow (le_trans hs2_peak hforce))
  · by_cases hwy_ge : s2 ≤ |Rc τs 1 0|
    · exact Or.inr (extract_two_tilted_poses hs1_pos hs12 hτs_pos hK_comp hK_meas hK_tube
        hvol_B_le_K hRc_cont hRc0 hRc_SO3 hall_elbow hwy_ge)
    · left
      have hwy_lt : |Rc τs 1 0| < 7 / 9 :=
        lt_of_lt_of_le (lt_of_not_ge hwy_ge) (le_trans hs2_peak hpeak_bound)
      have hcol0 : (Rc τs 0 0) ^ 2 + (Rc τs 1 0) ^ 2 + (Rc τs 2 0) ^ 2 = 1 := by
        simpa [sq] using (hRc_SO3 τs).1 0 0
      have hsum_gt : (32 : ℝ) / 81 < (Rc τs 0 0) ^ 2 + (Rc τs 2 0) ^ 2 := by
        have := sq_lt_sq_of_abs_lt hwy_lt
        linarith
      have hbox_all : ∀ p ∈ K,
          (0 ≤ rigidMap (Rc τs) (vc τs) p 0 ∧ rigidMap (Rc τs) (vc τs) p 0 ≤ 1) ∧
          (0 ≤ rigidMap (Rc τs) (vc τs) p 2 ∧ rigidMap (Rc τs) (vc τs) p 2 ≤ 1) := by
        intro p hp
        have hy_gt1 : 1 < rigidMap (Rc τs) (vc τs) p 1 := by
          by_contra hle; exact hsubA ⟨p, hp, le_of_not_gt hle⟩
        rcases helbow_at_star ⟨p, hp, rfl⟩ with hW1 | hW2
        · linarith [hW1.2.2.1]
        · exact ⟨⟨hW2.1, hW2.2.1⟩, hW2.2.2.2.2⟩
      by_cases ha_ge : (4 : ℝ) / 9 ≤ |Rc τs 0 0|
      · have ha_ne : Rc τs 0 0 ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha_ge; linarith
        refine le_trans hvol_B_le_K (le_trans (volume_le_inv_abs_of_slab
          (b := Rc τs 0 1) (c := Rc τs 0 2) (d := vc τs 0) hK_meas hK_tube ha_ne ?_) ?_)
        · intro p hp
          have hb := (hbox_all p hp).1
          simpa [rigidMap, matVec3, add_assoc] using hb
        · apply ENNReal.ofReal_le_ofReal
          have : 1 / |Rc τs 0 0| ≤ 1 / ((4 : ℝ) / 9) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_ge
          linarith
      · have ha_lt : |Rc τs 0 0| < 4 / 9 := lt_of_not_ge ha_ge
        have hb_ge : (4 : ℝ) / 9 ≤ |Rc τs 2 0| := by
          have ha2 : (Rc τs 0 0) ^ 2 < (4 / 9) ^ 2 := sq_lt_sq_of_abs_lt ha_lt
          have hb2 : (16 : ℝ) / 81 < (Rc τs 2 0) ^ 2 := by linarith
          by_contra hlt2
          have : (Rc τs 2 0) ^ 2 < (4 / 9) ^ 2 := sq_lt_sq_of_abs_lt (lt_of_not_ge hlt2)
          linarith
        have hb_ne : Rc τs 2 0 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hb_ge; linarith
        refine le_trans hvol_B_le_K (le_trans (volume_le_inv_abs_of_slab
          (b := Rc τs 2 1) (c := Rc τs 2 2) (d := vc τs 2) hK_meas hK_tube hb_ne ?_) ?_)
        · intro p hp
          have hb := (hbox_all p hp).2
          simpa [rigidMap, matVec3, add_assoc] using hb
        · apply ENNReal.ofReal_le_ofReal
          have : 1 / |Rc τs 2 0| ≤ 1 / ((4 : ℝ) / 9) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb_ge
          linarith

end

/-! ## Section 5: Pure-`Nat` Scaled-Integer Certificate Soundness & World-Record Upper Bounds -/

/-- One positive-axis interval `[uLo / D, uHi / D]` with precomputed upper bounds on
    `D / uLo` (`invLoUp`), `D / |b|` (`invZUp`, or `0` when uncapped near `q / r`), and
    a lower bound `gradLo / D` on the `1 / √2`-scaled `(y, z)`-gradient norm. -/
structure AxisBox where
  uLo : Nat
  uHi : Nat
  invLoUp : Nat
  invZUp : Nat
  gradLo : Nat

/-- Pure-`Nat` scaled-integer certificate for the two-pose `SO(3)` volume bound at rational
    Pythagorean tilts `s₁ = p₁ / r₁` (`p₁² + q₁² = r₁²`) and `s₂ = p₂ / r₂` (`p₂² + q₂² = r₂²`). -/
structure TwoPoseCert where
  D : Nat
  targetD : Nat
  p1 : Nat
  q1 : Nat
  r1 : Nat
  p2 : Nat
  q2 : Nat
  r2 : Nat
  nSteps : Nat
  invS1Up : Nat
  invS2Up : Nat
  dsUp : Nat
  u1Zero : Nat
  u1Max : Nat
  u2Zero : Nat
  u2Max : Nat
  boxes1 : List AxisBox
  boxes2 : List AxisBox

/-- Verifies that `boxes` covers `(uCur, uTarget]` by overlapping intervals `[b.uLo, b.uHi]`. -/
def coversChain (uCur uTarget : Nat) : List AxisBox → Bool
  | [] => decide (uTarget ≤ uCur)
  | b :: bs => decide (b.uLo ≤ uCur) && decide (uCur < b.uHi) && coversChain b.uHi uTarget bs

/-- Scaled horizontal layer-cake staircase sum over `0 ≤ k < m`. -/
def stairSum (nSteps dsUp W2 h : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stairSum nSteps dsUp W2 h k + ((nSteps * dsUp - k * h) + (nSteps * W2 - k * h))

/-- Pure-`Nat` validity check for a pose-1 `a₁`-interval box. -/
def checkBox1 (D p1 q1 r1 invS1Up invS2Up : Nat) (b : AxisBox) : Bool :=
  decide (0 < b.uLo) &&
  decide (b.uLo ≤ b.uHi) &&
  decide (D * D ≤ b.uLo * b.invLoUp) &&
  decide (invS1Up ≤ b.invLoUp + invS2Up) &&
  decide (0 < b.gradLo) &&
  decide (2 * b.gradLo * b.gradLo * p1 * p1 * b.uHi * b.uHi ≤
    r1 * r1 * b.uHi * b.uHi * D * D + p1 * p1 * D * D * D * D) &&
  (if 0 < b.invZUp then
    decide (r1 * r1 * D * D * D * D + r1 * r1 * b.uHi * b.uHi * b.invZUp * b.invZUp ≤
      q1 * q1 * D * D * b.invZUp * b.invZUp)
  else true)

/-- Pure-`Nat` validity check for a pose-2 `a₂`-interval box. -/
def checkBox2 (D q2 r2 : Nat) (b : AxisBox) : Bool :=
  decide (0 < b.uLo) &&
  decide (b.uLo ≤ b.uHi) &&
  decide (D * D ≤ b.uLo * b.invLoUp) &&
  (if 0 < b.invZUp then
    decide (r2 * r2 * D * D * D * D + r2 * r2 * b.uHi * b.uHi * b.invZUp * b.invZUp ≤
      q2 * q2 * D * D * b.invZUp * b.invZUp)
  else true)

/-- Pure-`Nat` two-pose staircase bound check on cell `(b1, b2)`. -/
def checkCellPair (targetD nSteps invS2Up dsUp : Nat) (b1 b2 : AxisBox) : Bool :=
  let Ci := b1.invLoUp + invS2Up
  let Mc0 := b2.invLoUp + invS2Up
  let Mc1 := if 0 < b1.invZUp then min Mc0 b1.invZUp else Mc0
  let Mc  := if 0 < b2.invZUp then min Mc1 b2.invZUp else Mc1
  if Mc ≤ Ci then
    decide (Mc ≤ targetD)
  else
    let h := Mc - Ci
    let W2 := b2.invLoUp - b1.invLoUp
    let sSum := stairSum nSteps dsUp W2 h nSteps
    decide (Ci ≤ targetD) &&
    decide (h * sSum ≤ (targetD - Ci) * nSteps * nSteps * b1.gradLo)

/-- Complete pure-`Nat` decidable checker for a `TwoPoseCert`. -/
def checkTwoPoseCert (c : TwoPoseCert) : Bool :=
  decide (0 < c.D) &&
  decide (0 < c.targetD) &&
  decide (0 < c.p1) && decide (0 < c.q1) && decide (0 < c.r1) &&
  decide (0 < c.p2) && decide (0 < c.q2) && decide (0 < c.r2) &&
  decide (0 < c.nSteps) &&
  decide (c.p1 * c.p1 + c.q1 * c.q1 = c.r1 * c.r1) &&
  decide (c.p2 * c.p2 + c.q2 * c.q2 = c.r2 * c.r2) &&
  decide (c.p1 * c.r2 < c.p2 * c.r1) &&
  decide (c.r1 * c.D ≤ c.p1 * c.invS1Up) &&
  decide (c.r2 * c.D ≤ c.p2 * c.invS2Up) &&
  decide (c.r1 * c.D ≤ c.p1 * (c.invS2Up + c.dsUp)) &&
  decide (c.r1 * c.D ≤ c.p1 * c.targetD) &&
  decide (c.r2 * c.D ≤ c.p2 * c.targetD) &&
  decide (0 < c.u1Zero) && decide (0 < c.u2Zero) &&
  decide (c.D * c.D ≤ c.u1Zero * c.targetD) &&
  decide (c.D * c.D ≤ c.u2Zero * c.targetD) &&
  decide (c.r1 * c.r1 * c.D * c.D * c.D * c.D +
    c.r1 * c.r1 * c.u1Zero * c.u1Zero * c.targetD * c.targetD ≤
    c.q1 * c.q1 * c.D * c.D * c.targetD * c.targetD) &&
  decide (c.r2 * c.r2 * c.D * c.D * c.D * c.D +
    c.r2 * c.r2 * c.u2Zero * c.u2Zero * c.targetD * c.targetD ≤
    c.q2 * c.q2 * c.D * c.D * c.targetD * c.targetD) &&
  decide (c.q1 * c.D ≤ c.r1 * c.u1Max) &&
  decide (c.q2 * c.D ≤ c.r2 * c.u2Max) &&
  coversChain c.u1Zero c.u1Max c.boxes1 &&
  coversChain c.u2Zero c.u2Max c.boxes2 &&
  c.boxes1.all (checkBox1 c.D c.p1 c.q1 c.r1 c.invS1Up c.invS2Up) &&
  c.boxes2.all (checkBox2 c.D c.q2 c.r2) &&
  c.boxes1.all (fun b1 => c.boxes2.all (fun b2 =>
    checkCellPair c.targetD c.nSteps c.invS2Up c.dsUp b1 b2))

/-- Certificate for all `M > 2 + √2`: Pythagorean tilts `(33, 56, 65)` and `(696, 697, 985)`
    certifying `volume B ≤ 280000 / 100000 = 14 / 5 = 2.80 < 2√2`. -/
def twoPoseCertLongCorridor : TwoPoseCert := {
  D := 100000, targetD := 280000,
  p1 := 33, q1 := 56, r1 := 65,
  p2 := 696, q2 := 697, r2 := 985,
  nSteps := 20,
  invS1Up := 196970, invS2Up := 141523, dsUp := 55447,
  u1Zero := 78402, u1Max := 86154,
  u2Zero := 61087, u2Max := 70762,
  boxes1 := [⟨78402, 79239, 127548, 295700, 165414⟩, ⟨79239, 80029, 126201, 313444, 164940⟩,
    ⟨80029, 80771, 124955, 333606, 164507⟩, ⟨80771, 81465, 123807, 356703, 164111⟩,
    ⟨81465, 82111, 122753, 383407, 163751⟩, ⟨82111, 82709, 121787, 414618, 163424⟩,
    ⟨82709, 83259, 120906, 451559, 163129⟩, ⟨83259, 83761, 120108, 495938, 162865⟩,
    ⟨83761, 84216, 119388, 550357, 162629⟩, ⟨84216, 84623, 118743, 618472, 162421⟩,
    ⟨84623, 84982, 118172, 706146, 162240⟩, ⟨84982, 85293, 117672, 823138, 162084⟩,
    ⟨85293, 85556, 117243, 986979, 161954⟩, ⟨85556, 85771, 116883, 1232590, 161848⟩,
    ⟨85771, 85939, 116590, 1644580, 161766⟩, ⟨85939, 86058, 116362, 2461395, 161709⟩,
    ⟨86058, 86130, 116201, 4933653, 161674⟩, ⟨86130, 86154, 116104, 0, 161662⟩],
  boxes2 := [⟨61087, 62132, 163701, 295296, 0⟩, ⟨62132, 63118, 160948, 312608, 0⟩,
    ⟨63118, 64043, 158434, 332288, 0⟩, ⟨64043, 64909, 156146, 354887, 0⟩,
    ⟨64909, 65715, 154062, 381048, 0⟩, ⟨65715, 66462, 152173, 411701, 0⟩,
    ⟨66462, 67149, 150462, 448026, 0⟩, ⟨67149, 67776, 148923, 491716, 0⟩,
    ⟨67776, 68343, 147545, 545210, 0⟩, ⟨68343, 68851, 146321, 612313, 0⟩,
    ⟨68851, 69299, 145242, 698725, 0⟩, ⟨69299, 69687, 144303, 814056, 0⟩,
    ⟨69687, 70015, 143499, 975536, 0⟩, ⟨70015, 70284, 142827, 1218624, 0⟩,
    ⟨70284, 70493, 142280, 1624017, 0⟩, ⟨70493, 70643, 141859, 2443732, 0⟩,
    ⟨70643, 70732, 141557, 4901182, 0⟩, ⟨70732, 70762, 141379, 0, 0⟩]
}

theorem twoPoseCertLongCorridor_valid : checkTwoPoseCert twoPoseCertLongCorridor = true := by
  decide

/-- Certificate for `CorridorK4` (`M = 4`, Problem 6.64): Pythagorean tilts `(60, 91, 109)` and
    `(420, 341, 541)` certifying `volume B ≤ 278500 / 100000 = 557 / 200 = 2.785 < 2√2`. -/
def twoPoseCertCorridorK4 : TwoPoseCert := {
  D := 100000, targetD := 278500,
  p1 := 60, q1 := 91, r1 := 109,
  p2 := 420, q2 := 341, r2 := 541,
  nSteps := 32,
  invS1Up := 181667, invS2Up := 128810, dsUp := 52857,
  u1Zero := 75370, u1Max := 83487,
  u2Zero := 51804, u2Max := 63032,
  boxes1 := [⟨75370, 75815, 132679, 286061, 158745⟩, ⟨75815, 76247, 131901, 294074, 158435⟩,
    ⟨76247, 76666, 131153, 302576, 158139⟩, ⟨76666, 77074, 130436, 311657, 157855⟩,
    ⟨77074, 77468, 129746, 321303, 157584⟩, ⟨77468, 77850, 129086, 331619, 157325⟩,
    ⟨77850, 78220, 128453, 342679, 157078⟩, ⟨78220, 78577, 127845, 354529, 156842⟩,
    ⟨78577, 78921, 127264, 367254, 156617⟩, ⟨78921, 79253, 126709, 380994, 156402⟩,
    ⟨79253, 79573, 126179, 395876, 156198⟩, ⟨79573, 79879, 125671, 411939, 156005⟩,
    ⟨79879, 80174, 125190, 429505, 155820⟩, ⟨80174, 80456, 124729, 448659, 155645⟩,
    ⟨80456, 80725, 124292, 469621, 155480⟩, ⟨80725, 80982, 123878, 492744, 155324⟩,
    ⟨80982, 81226, 123485, 518275, 155176⟩, ⟨81226, 81458, 123114, 546729, 155037⟩,
    ⟨81458, 81677, 122763, 578490, 154907⟩, ⟨81677, 81884, 122434, 614339, 154785⟩,
    ⟨81884, 82078, 122124, 654906, 154671⟩, ⟨82078, 82259, 121836, 701157, 154566⟩,
    ⟨82259, 82429, 121568, 755041, 154467⟩, ⟨82429, 82585, 121317, 817397, 154377⟩,
    ⟨82585, 82729, 121088, 891350, 154295⟩, ⟨82729, 82861, 120877, 980550, 154219⟩,
    ⟨82861, 82980, 120685, 1089330, 154151⟩, ⟨82980, 83086, 120511, 1224727, 154091⟩,
    ⟨83086, 83180, 120358, 1399737, 154038⟩, ⟨83180, 83262, 120222, 1635364, 153992⟩,
    ⟨83262, 83330, 120103, 1958785, 153954⟩, ⟨83330, 83387, 120005, 2457347, 153922⟩,
    ⟨83387, 83431, 119923, 3293278, 153897⟩, ⟨83431, 83462, 119860, 4971140, 153880⟩,
    ⟨83462, 83481, 119816, 10692508, 153869⟩, ⟨83481, 83487, 119788, 0, 153866⟩],
  boxes2 := [⟨51804, 52419, 193036, 285690, 0⟩, ⟨52419, 53017, 190771, 293338, 0⟩,
    ⟨53017, 53597, 188619, 301468, 0⟩, ⟨53597, 54160, 186578, 310139, 0⟩,
    ⟨54160, 54706, 184639, 319404, 0⟩, ⟨54706, 55235, 182796, 329323, 0⟩,
    ⟨55235, 55746, 181045, 339943, 0⟩, ⟨55746, 56240, 179386, 351360, 0⟩,
    ⟨56240, 56716, 177810, 363636, 0⟩, ⟨56716, 57175, 176318, 376895, 0⟩,
    ⟨57175, 57617, 174902, 391258, 0⟩, ⟨57617, 58042, 173560, 406866, 0⟩,
    ⟨58042, 58449, 172290, 423838, 0⟩, ⟨58449, 58839, 171090, 442404, 0⟩,
    ⟨58839, 59211, 169956, 462736, 0⟩, ⟨59211, 59567, 168888, 485224, 0⟩,
    ⟨59567, 59904, 167879, 509998, 0⟩, ⟨59904, 60225, 166934, 537674, 0⟩,
    ⟨60225, 60528, 166045, 568585, 0⟩, ⟨60528, 60814, 165213, 603443, 0⟩,
    ⟨60814, 61083, 164436, 643054, 0⟩, ⟨61083, 61334, 163712, 688265, 0⟩,
    ⟨61334, 61568, 163042, 740555, 0⟩, ⟨61568, 61784, 162423, 801418, 0⟩,
    ⟨61784, 61984, 161855, 873891, 0⟩, ⟨61984, 62166, 161332, 960701, 0⟩,
    ⟨62166, 62330, 160860, 1066420, 0⟩, ⟨62330, 62478, 160437, 1199868, 0⟩,
    ⟨62478, 62607, 160057, 1369428, 0⟩, ⟨62607, 62720, 159727, 1597968, 0⟩,
    ⟨62720, 62815, 159439, 1916142, 0⟩, ⟨62815, 62893, 159198, 2395193, 0⟩,
    ⟨62893, 62954, 159001, 3201873, 0⟩, ⟨62954, 62997, 158847, 4801087, 0⟩,
    ⟨62997, 63023, 158738, 9704655, 0⟩, ⟨63023, 63032, 158673, 0, 0⟩]
}

theorem twoPoseCertCorridorK4_valid : checkTwoPoseCert twoPoseCertCorridorK4 = true := by
  decide

noncomputable section

private lemma exists_box_of_coversChain {uCur uTarget : ℕ} {boxes : List AxisBox}
    (hcov : coversChain uCur uTarget boxes = true) {x : ℝ}
    (hlo : (uCur : ℝ) < x) (hhi : x ≤ (uTarget : ℝ)) :
    ∃ b ∈ boxes, (b.uLo : ℝ) ≤ x ∧ x ≤ (b.uHi : ℝ) := by
  induction boxes generalizing uCur with
  | nil =>
    simp only [coversChain, decide_eq_true_iff] at hcov
    have hle : (uTarget : ℝ) ≤ (uCur : ℝ) := Nat.cast_le.mpr hcov
    linarith
  | cons b bs ih =>
    simp only [coversChain, Bool.and_eq_true, decide_eq_true_iff] at hcov
    rcases hcov with ⟨⟨h1, _⟩, hrest⟩
    by_cases hx : x ≤ (b.uHi : ℝ)
    · refine ⟨b, List.mem_cons.mpr (Or.inl rfl), ?_, hx⟩
      have h1R : (b.uLo : ℝ) ≤ (uCur : ℝ) := Nat.cast_le.mpr h1
      linarith
    · rcases ih hrest (lt_of_not_ge hx) with ⟨b', hb', hblo, hbhi⟩
      exact ⟨b', List.mem_cons.mpr (Or.inr hb'), hblo, hbhi⟩

private lemma axis_le_pythag_leg {p q r : ℕ} (hr : 0 < r) (hpyth : p * p + q * q = r * r)
    {a b : ℝ} (hcol : a ^ 2 + ((p : ℝ) / (r : ℝ)) ^ 2 + b ^ 2 = 1) :
    a ≤ (q : ℝ) / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hpythR : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
    have : (p : ℝ) * (p : ℝ) + (q : ℝ) * (q : ℝ) = (r : ℝ) * (r : ℝ) := by exact_mod_cast hpyth
    linarith [sq (p : ℝ), sq (q : ℝ), sq (r : ℝ)]
  have h1 : ((p : ℝ) / (r : ℝ)) ^ 2 + ((q : ℝ) / (r : ℝ)) ^ 2 = 1 := by
    field_simp [hr_ne]; linarith [hpythR]
  have hsq : a ^ 2 ≤ ((q : ℝ) / (r : ℝ)) ^ 2 := by linarith [hcol, sq_nonneg b]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

private lemma inv_abs_z_le_of_pythag_bound {D p q r u Z : ℕ}
    (hD : 0 < D) (hr : 0 < r) (hZ : 0 < Z)
    (hpyth : p * p + q * q = r * r)
    (hbound : r * r * D * D * D * D + r * r * u * u * Z * Z ≤ q * q * D * D * Z * Z)
    {a b : ℝ} (hcol : a ^ 2 + ((p : ℝ) / (r : ℝ)) ^ 2 + b ^ 2 = 1)
    (ha : |a| ≤ (u : ℝ) / (D : ℝ)) :
    b ≠ 0 ∧ 1 / |b| ≤ (Z : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := Nat.cast_pos.mpr hZ
  have hpythR : (p : ℝ) ^ 2 + (q : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
    have : (p : ℝ) * (p : ℝ) + (q : ℝ) * (q : ℝ) = (r : ℝ) * (r : ℝ) := by exact_mod_cast hpyth
    linarith [sq (p : ℝ), sq (q : ℝ), sq (r : ℝ)]
  have hboundR : (r : ℝ) ^ 2 * (D : ℝ) ^ 4 + (r : ℝ) ^ 2 * (u : ℝ) ^ 2 * (Z : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Z : ℝ) ^ 2 := by
    have hcast : ((r * r * D * D * D * D + r * r * u * u * Z * Z : ℕ) : ℝ) ≤
        ((q * q * D * D * Z * Z : ℕ) : ℝ) := Nat.cast_le.mpr hbound
    push_cast at hcast
    linarith [show (r : ℝ) * r * D * D * D * D = (r : ℝ) ^ 2 * (D : ℝ) ^ 4 by ring,
      show (r : ℝ) * r * u * u * Z * Z = (r : ℝ) ^ 2 * (u : ℝ) ^ 2 * (Z : ℝ) ^ 2 by ring,
      show (q : ℝ) * q * D * D * Z * Z = (q : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Z : ℝ) ^ 2 by ring]
  have hb_sq : b ^ 2 = ((q : ℝ) / (r : ℝ)) ^ 2 - a ^ 2 := by
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have h1 : ((p : ℝ) / (r : ℝ)) ^ 2 + ((q : ℝ) / (r : ℝ)) ^ 2 = 1 := by
      field_simp [hr_ne]; linarith [hpythR]
    linarith [hcol]
  have ha_sq : a ^ 2 ≤ ((u : ℝ) / (D : ℝ)) ^ 2 := by
    have hm := mul_self_le_mul_self (abs_nonneg a) ha
    have h1 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
    have h2 : ((u : ℝ) / (D : ℝ)) * ((u : ℝ) / (D : ℝ)) = ((u : ℝ) / (D : ℝ)) ^ 2 := (sq _).symm
    linarith
  have hDZ_sq : ((D : ℝ) / (Z : ℝ)) ^ 2 ≤ b ^ 2 := by
    have hden_pos : 0 < (r : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Z : ℝ) ^ 2 := by positivity
    have hstep : ((D : ℝ) / (Z : ℝ)) ^ 2 + ((u : ℝ) / (D : ℝ)) ^ 2 ≤ ((q : ℝ) / (r : ℝ)) ^ 2 := by
      rw [← sub_nonneg]
      have hrew : ((q : ℝ) / (r : ℝ)) ^ 2 - (((D : ℝ) / (Z : ℝ)) ^ 2 + ((u : ℝ) / (D : ℝ)) ^ 2) =
          ((q : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Z : ℝ) ^ 2 -
            ((r : ℝ) ^ 2 * (D : ℝ) ^ 4 + (r : ℝ) ^ 2 * (u : ℝ) ^ 2 * (Z : ℝ) ^ 2)) /
          ((r : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Z : ℝ) ^ 2) := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hD_pos, ne_of_gt hZ_pos]
      rw [hrew]
      exact div_nonneg (by linarith [hboundR]) (le_of_lt hden_pos)
    linarith [hb_sq, ha_sq]
  have hDZ_pos : 0 < (D : ℝ) / (Z : ℝ) := div_pos hD_pos hZ_pos
  have hDZ_le_b : (D : ℝ) / (Z : ℝ) ≤ |b| := by
    rw [← sq_abs b] at hDZ_sq
    exact (abs_le_of_sq_le_sq' hDZ_sq (abs_nonneg b)).2
  have hb_pos : 0 < |b| := lt_of_lt_of_le hDZ_pos hDZ_le_b
  refine ⟨abs_pos.mp hb_pos, ?_⟩
  have hdiv := div_le_div_of_nonneg_left zero_le_one hDZ_pos hDZ_le_b
  have hinv : 1 / ((D : ℝ) / (Z : ℝ)) = (Z : ℝ) / (D : ℝ) := one_div_div (D : ℝ) (Z : ℝ)
  linarith

private lemma volume_le_inv_abs_z_of_firstElbowM {K0 : Set Pt3} (hK0 : MeasurableSet K0)
    (hsub : K0 ⊆ EntryTubeX) {M : ℝ} {R : Mat3} {v : Pt3}
    (hmov : rigidMap R v '' K0 ⊆ FirstElbowM M) (hb : R 2 0 ≠ 0) :
    volume K0 ≤ ENNReal.ofReal (1 / |R 2 0|) := by
  refine volume_le_inv_abs_of_slab (b := R 2 1) (c := R 2 2) (d := v 2) hK0 hsub hb ?_
  intro p hp
  rcases hmov ⟨p, hp, rfl⟩ with hW1 | hW2
  · simpa [rigidMap, matVec3, add_assoc] using hW1.2.2.2
  · simpa [rigidMap, matVec3, add_assoc] using hW2.2.2.2.2

private lemma nat_sub_div_eq_max_zero {a b : ℕ} {d : ℝ} (hd : 0 < d) :
    ((a - b : ℕ) : ℝ) / d = max 0 ((a : ℝ) / d - (b : ℝ) / d) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, sub_div, max_eq_right]
    rw [← sub_div]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) (le_of_lt hd)
  · have hlt : a < b := lt_of_not_ge h
    rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), Nat.cast_zero, zero_div, max_eq_left]
    rw [← sub_div]
    have hltR : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hlt
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hd)

private lemma stairSum_cast_real (nSteps dsUp W2 h : ℕ) :
    ∀ m : ℕ, ((stairSum nSteps dsUp W2 h m : ℕ) : ℝ) =
      ∑ k ∈ Finset.range m,
        (((nSteps * dsUp - k * h : ℕ) : ℝ) + ((nSteps * W2 - k * h : ℕ) : ℝ))
  | 0 => by simp [stairSum]
  | m + 1 => by
    simp only [stairSum, Finset.sum_range_succ, Nat.cast_add]
    rw [stairSum_cast_real nSteps dsUp W2 h m]

private lemma inv_le_of_nat_mul_le {D u L : ℕ} (hD : 0 < D) (hu : 0 < u)
    (hL : D * D ≤ u * L) {a : ℝ} (ha : (u : ℝ) / (D : ℝ) ≤ a) :
    1 / a ≤ (L : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have huD_pos : 0 < (u : ℝ) / (D : ℝ) := div_pos hu_pos hD_pos
  have h1 : 1 / a ≤ 1 / ((u : ℝ) / (D : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one huD_pos ha
  have h2 : 1 / ((u : ℝ) / (D : ℝ)) = (D : ℝ) / (u : ℝ) := one_div_div (u : ℝ) (D : ℝ)
  have hLR : (D : ℝ) * (D : ℝ) ≤ (u : ℝ) * (L : ℝ) := by exact_mod_cast hL
  have h3 : (D : ℝ) / (u : ℝ) ≤ (L : ℝ) / (D : ℝ) := by
    rw [div_le_div_iff₀ hu_pos hD_pos]
    linarith
  linarith

private lemma checkCellPair_sound {D targetD p1 q1 r1 p2 q2 r2 nSteps invS1Up invS2Up dsUp : ℕ}
    (hD : 0 < D) (hp1 : 0 < p1) (hr1 : 0 < r1) (hp2 : 0 < p2) (hr2 : 0 < r2)
    (hnSteps : 0 < nSteps)
    (hpyth1 : p1 * p1 + q1 * q1 = r1 * r1)
    (hpyth2 : p2 * p2 + q2 * q2 = r2 * r2)
    (hinvS1 : r1 * D ≤ p1 * invS1Up)
    (hinvS2 : r2 * D ≤ p2 * invS2Up)
    (hds : r1 * D ≤ p1 * (invS2Up + dsUp))
    {b1 b2 : AxisBox}
    (hb1_ok : checkBox1 D p1 q1 r1 invS1Up invS2Up b1 = true)
    (hb2_ok : checkBox2 D q2 r2 b2 = true)
    (hcell_ok : checkCellPair targetD nSteps invS2Up dsUp b1 b2 = true)
    {K0 : Set Pt3} (hK0 : MeasurableSet K0) (hsub : K0 ⊆ EntryTubeX)
    {M : ℝ} {R1 R2 : Mat3} {v1 v2 : Pt3}
    (hO1 : IsRowOrtho3 R1)
    (hcol1 : (R1 0 0) ^ 2 + (R1 1 0) ^ 2 + (R1 2 0) ^ 2 = 1)
    (hcol2 : (R2 0 0) ^ 2 + (R2 1 0) ^ 2 + (R2 2 0) ^ 2 = 1)
    (hs1_eq : R1 1 0 = (p1 : ℝ) / (r1 : ℝ))
    (hs2_eq : R2 1 0 = (p2 : ℝ) / (r2 : ℝ))
    (hmov1 : rigidMap R1 v1 '' K0 ⊆ FirstElbowM M)
    (hmov2 : rigidMap R2 v2 '' K0 ⊆ FirstElbowM M)
    (ha1_lo : (b1.uLo : ℝ) / (D : ℝ) ≤ R1 0 0) (ha1_hi : R1 0 0 ≤ (b1.uHi : ℝ) / (D : ℝ))
    (ha2_lo : (b2.uLo : ℝ) / (D : ℝ) ≤ R2 0 0) (ha2_hi : R2 0 0 ≤ (b2.uHi : ℝ) / (D : ℝ)) :
    volume K0 ≤ ENNReal.ofReal ((targetD : ℝ) / (D : ℝ)) := by
  simp only [checkBox1, Bool.and_eq_true, decide_eq_true_iff] at hb1_ok
  rcases hb1_ok with ⟨⟨⟨⟨⟨⟨hu1_pos, hu1_le_hi⟩, hL1⟩, hC_s1_nat⟩, hgu_pos⟩, hgu_sq⟩, hZ1_if⟩
  simp only [checkBox2, Bool.and_eq_true, decide_eq_true_iff] at hb2_ok
  rcases hb2_ok with ⟨⟨⟨hu2_pos, _⟩, hL2⟩, hZ2_if⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hp1_pos : (0 : ℝ) < (p1 : ℝ) := Nat.cast_pos.mpr hp1
  have hr1_pos : (0 : ℝ) < (r1 : ℝ) := Nat.cast_pos.mpr hr1
  have hp2_pos : (0 : ℝ) < (p2 : ℝ) := Nat.cast_pos.mpr hp2
  have hr2_pos : (0 : ℝ) < (r2 : ℝ) := Nat.cast_pos.mpr hr2
  have hs1_pos : 0 < R1 1 0 := by rw [hs1_eq]; exact div_pos hp1_pos hr1_pos
  have hs2_pos : 0 < R2 1 0 := by rw [hs2_eq]; exact div_pos hp2_pos hr2_pos
  have ha1_pos : 0 < R1 0 0 :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hu1_pos) hD_pos) ha1_lo
  have ha2_pos : 0 < R2 0 0 :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hu2_pos) hD_pos) ha2_lo
  have h1_a1 : 1 / R1 0 0 ≤ (b1.invLoUp : ℝ) / (D : ℝ) := inv_le_of_nat_mul_le hD hu1_pos hL1 ha1_lo
  have h1_a2 : 1 / R2 0 0 ≤ (b2.invLoUp : ℝ) / (D : ℝ) := inv_le_of_nat_mul_le hD hu2_pos hL2 ha2_lo
  have h1_s1 : 1 / R1 1 0 ≤ (invS1Up : ℝ) / (D : ℝ) := by
    rw [hs1_eq, one_div_div, div_le_div_iff₀ hp1_pos hD_pos]
    have hc : (r1 : ℝ) * (D : ℝ) ≤ (p1 : ℝ) * (invS1Up : ℝ) := by exact_mod_cast hinvS1
    linarith
  have h1_s2 : 1 / R2 1 0 ≤ (invS2Up : ℝ) / (D : ℝ) := by
    rw [hs2_eq, one_div_div, div_le_div_iff₀ hp2_pos hD_pos]
    have hc : (r2 : ℝ) * (D : ℝ) ≤ (p2 : ℝ) * (invS2Up : ℝ) := by exact_mod_cast hinvS2
    linarith
  have h1_s1_ds : 1 / R1 1 0 ≤ ((invS2Up + dsUp : ℕ) : ℝ) / (D : ℝ) := by
    rw [hs1_eq, one_div_div, div_le_div_iff₀ hp1_pos hD_pos]
    have hc : (r1 : ℝ) * (D : ℝ) ≤ (p1 : ℝ) * ((invS2Up + dsUp : ℕ) : ℝ) := by exact_mod_cast hds
    linarith
  let Ci : ℕ := b1.invLoUp + invS2Up
  let Mc0 : ℕ := b2.invLoUp + invS2Up
  let Mc1 : ℕ := if 0 < b1.invZUp then min Mc0 b1.invZUp else Mc0
  let Mc  : ℕ := if 0 < b2.invZUp then min Mc1 b2.invZUp else Mc1
  let C : ℝ := (Ci : ℝ) / (D : ℝ)
  let Mcap : ℝ := (Mc : ℝ) / (D : ℝ)
  let ds : ℝ := (dsUp : ℝ) / (D : ℝ)
  let W2_nat : ℕ := b2.invLoUp - b1.invLoUp
  let W2 : ℝ := (W2_nat : ℝ) / (D : ℝ)
  let G : ℝ := (b1.gradLo : ℝ) / (D : ℝ)
  have hC1 : 1 / R1 0 0 + 1 / R2 1 0 ≤ C := by
    dsimp [C, Ci]; push_cast; rw [add_div]; linarith
  have hC_s1 : 1 / R1 1 0 ≤ C := by
    have hnatR : (invS1Up : ℝ) ≤ (Ci : ℝ) := Nat.cast_le.mpr hC_s1_nat
    have hdiv : (invS1Up : ℝ) / (D : ℝ) ≤ (Ci : ℝ) / (D : ℝ) :=
      div_le_div_of_nonneg_right hnatR (le_of_lt hD_pos)
    dsimp [C]; linarith
  have hC_ds : 1 / R1 0 0 + 1 / R1 1 0 ≤ C + ds := by
    have hsum : C + ds = ((b1.invLoUp : ℝ) + ((invS2Up + dsUp : ℕ) : ℝ)) / (D : ℝ) := by
      dsimp [C, Ci, ds]; push_cast; ring
    rw [hsum, add_div]; linarith
  have hC_W2 : 1 / R2 0 0 + 1 / R2 1 0 ≤ C + W2 := by
    have hle_nat : b2.invLoUp ≤ b1.invLoUp + W2_nat := by dsimp [W2_nat]; omega
    have hleR : (b2.invLoUp : ℝ) ≤ (b1.invLoUp : ℝ) + (W2_nat : ℝ) := by exact_mod_cast hle_nat
    have hdiv : (b2.invLoUp : ℝ) / (D : ℝ) + (invS2Up : ℝ) / (D : ℝ) ≤ C + W2 := by
      dsimp [C, Ci, W2]; push_cast
      have : ((b1.invLoUp : ℝ) + (invS2Up : ℝ)) / (D : ℝ) + (W2_nat : ℝ) / (D : ℝ) =
          ((b1.invLoUp : ℝ) + (W2_nat : ℝ) + (invS2Up : ℝ)) / (D : ℝ) := by ring
      rw [this, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos)
    linarith
  have hMc0_valid : 1 / R2 0 0 + 1 / R2 1 0 ≤ (Mc0 : ℝ) / (D : ℝ) := by
    dsimp [Mc0]; push_cast; rw [add_div]; linarith
  have hMc1_valid : 1 / R2 0 0 + 1 / R2 1 0 ≤ (Mc1 : ℝ) / (D : ℝ) ∨
      (R1 2 0 ≠ 0 ∧ 1 / |R1 2 0| ≤ (Mc1 : ℝ) / (D : ℝ)) := by
    dsimp [Mc1]
    split_ifs with hz1
    · simp only [hz1, ↓reduceIte, decide_eq_true_iff] at hZ1_if
      by_cases hmin : Mc0 ≤ b1.invZUp
      · rw [Nat.min_eq_left hmin]; exact Or.inl hMc0_valid
      · rw [Nat.min_eq_right (le_of_not_ge hmin)]
        have hcol1' : (R1 0 0) ^ 2 + ((p1 : ℝ) / (r1 : ℝ)) ^ 2 + (R1 2 0) ^ 2 = 1 := by
          rwa [← hs1_eq]
        have habs1 : |R1 0 0| ≤ (b1.uHi : ℝ) / (D : ℝ) := by
          rw [abs_of_pos ha1_pos]; exact ha1_hi
        exact Or.inr (inv_abs_z_le_of_pythag_bound hD hr1 hz1 hpyth1 hZ1_if hcol1' habs1)
    · exact Or.inl hMc0_valid
  have hMcap : 1 / R2 0 0 + 1 / R2 1 0 ≤ Mcap ∨
      (R1 2 0 ≠ 0 ∧ 1 / |R1 2 0| ≤ Mcap) ∨
      (R2 2 0 ≠ 0 ∧ 1 / |R2 2 0| ≤ Mcap) := by
    dsimp [Mcap, Mc]
    split_ifs with hz2
    · simp only [hz2, ↓reduceIte, decide_eq_true_iff] at hZ2_if
      by_cases hmin : Mc1 ≤ b2.invZUp
      · rw [Nat.min_eq_left hmin]
        rcases hMc1_valid with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · rw [Nat.min_eq_right (le_of_not_ge hmin)]
        have hcol2' : (R2 0 0) ^ 2 + ((p2 : ℝ) / (r2 : ℝ)) ^ 2 + (R2 2 0) ^ 2 = 1 := by
          rwa [← hs2_eq]
        have habs2 : |R2 0 0| ≤ (b2.uHi : ℝ) / (D : ℝ) := by
          rw [abs_of_pos ha2_pos]; exact ha2_hi
        exact Or.inr (Or.inr (inv_abs_z_le_of_pythag_bound hD hr2 hz2 hpyth2 hZ2_if hcol2' habs2))
    · rcases hMc1_valid with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
  have hG_pos : 0 < G := div_pos (Nat.cast_pos.mpr hgu_pos) hD_pos
  have hG_sq : 2 * G ^ 2 ≤ 1 / (R1 1 0) ^ 2 + 1 / (R1 0 0) ^ 2 := by
    have hu1hi_pos : 0 < (b1.uHi : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hu1_pos hu1_le_hi)
    have ha1_sq_le : (R1 0 0) ^ 2 ≤ ((b1.uHi : ℝ) / (D : ℝ)) ^ 2 := by
      have hm := mul_self_le_mul_self (le_of_lt ha1_pos) ha1_hi
      linarith [sq (R1 0 0), sq ((b1.uHi : ℝ) / (D : ℝ))]
    have h1_a1_sq : ((D : ℝ) / (b1.uHi : ℝ)) ^ 2 ≤ 1 / (R1 0 0) ^ 2 := by
      have hpos : 0 < (R1 0 0) ^ 2 := sq_pos_of_pos ha1_pos
      have hdiv := div_le_div_of_nonneg_left zero_le_one hpos ha1_sq_le
      have hrew : 1 / ((b1.uHi : ℝ) / (D : ℝ)) ^ 2 = ((D : ℝ) / (b1.uHi : ℝ)) ^ 2 := by
        field_simp [ne_of_gt hu1hi_pos, ne_of_gt hD_pos]
      linarith
    have hguR : 2 * (b1.gradLo : ℝ) ^ 2 * (p1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 ≤
        (r1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 * (D : ℝ) ^ 2 + (p1 : ℝ) ^ 2 * (D : ℝ) ^ 4 := by
      have hc := Nat.cast_le (α := ℝ).mpr hgu_sq
      push_cast at hc
      linarith [
        show 2 * (b1.gradLo : ℝ) * b1.gradLo * p1 * p1 * b1.uHi * b1.uHi =
          2 * (b1.gradLo : ℝ) ^ 2 * (p1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 by ring,
        show (r1 : ℝ) * r1 * b1.uHi * b1.uHi * D * D + (p1 : ℝ) * p1 * D * D * D * D =
          (r1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 * (D : ℝ) ^ 2 + (p1 : ℝ) ^ 2 * (D : ℝ) ^ 4 by ring]
    have hstep : 2 * G ^ 2 ≤ ((r1 : ℝ) / (p1 : ℝ)) ^ 2 + ((D : ℝ) / (b1.uHi : ℝ)) ^ 2 := by
      dsimp [G]
      rw [← sub_nonneg]
      have hrew : ((r1 : ℝ) / (p1 : ℝ)) ^ 2 + ((D : ℝ) / (b1.uHi : ℝ)) ^ 2 -
          2 * ((b1.gradLo : ℝ) / (D : ℝ)) ^ 2 =
          ((r1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 * (D : ℝ) ^ 2 + (p1 : ℝ) ^ 2 * (D : ℝ) ^ 4 -
            2 * (b1.gradLo : ℝ) ^ 2 * (p1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2) /
          ((p1 : ℝ) ^ 2 * (b1.uHi : ℝ) ^ 2 * (D : ℝ) ^ 2) := by
        field_simp [ne_of_gt hp1_pos, ne_of_gt hu1hi_pos, ne_of_gt hD_pos]
      rw [hrew]
      exact div_nonneg (by linarith [hguR]) (by positivity)
    have hs1_inv_sq : 1 / (R1 1 0) ^ 2 = ((r1 : ℝ) / (p1 : ℝ)) ^ 2 := by
      rw [hs1_eq]; field_simp [ne_of_gt hp1_pos, ne_of_gt hr1_pos]
    linarith
  have hmain := two_pose_positive_quadrant_volume_bound hK0 hsub hO1 hmov1 hmov2
    hs1_pos hs2_pos ha1_pos ha2_pos nSteps hnSteps hC1 hC_s1 hC_ds hC_W2 hMcap hG_pos hG_sq
  refine le_trans hmain (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [checkCellPair] at hcell_ok
  change (if Mc ≤ Ci then decide (Mc ≤ targetD) else
    decide (Ci ≤ targetD) &&
      decide ((Mc - Ci) * stairSum nSteps dsUp W2_nat (Mc - Ci) nSteps ≤
        (targetD - Ci) * nSteps * nSteps * b1.gradLo)) = true at hcell_ok
  by_cases hMc_le : Mc ≤ Ci
  · simp only [hMc_le, ↓reduceIte, decide_eq_true_iff] at hcell_ok
    have hMcap_le : Mcap ≤ C := div_le_div_of_nonneg_right (Nat.cast_le.mpr hMc_le) (le_of_lt hD_pos)
    simp only [hMcap_le, ↓reduceIte]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcell_ok) (le_of_lt hD_pos)
  · simp only [hMc_le, ↓reduceIte, Bool.and_eq_true, decide_eq_true_iff] at hcell_ok
    rcases hcell_ok with ⟨hCi_le, hstair_le⟩
    have hCi_lt : Ci < Mc := lt_of_not_ge hMc_le
    have hMcap_not_le : ¬ Mcap ≤ C := by
      intro hle
      have : (Mc : ℝ) ≤ (Ci : ℝ) := (div_le_div_iff_of_pos_right hD_pos).mp hle
      exact hMc_le (Nat.cast_le.mp this)
    simp only [hMcap_not_le, ↓reduceIte]
    let h_nat : ℕ := Mc - Ci
    have hh_sub : Mcap - C = (h_nat : ℝ) / (D : ℝ) := by
      dsimp [Mcap, C, h_nat]
      rw [← sub_div, Nat.cast_sub (le_of_lt hCi_lt)]
    have hN_pos : (0 : ℝ) < (nSteps : ℝ) := Nat.cast_pos.mpr hnSteps
    have hND_pos : (0 : ℝ) < (nSteps : ℝ) * (D : ℝ) := mul_pos hN_pos hD_pos
    have hsum_eq : ∑ k ∈ Finset.range nSteps, ((Mcap - C) / (nSteps : ℝ)) *
        (max 0 (ds - (k : ℝ) / (nSteps : ℝ) * (Mcap - C)) +
         max 0 (W2 - (k : ℝ) / (nSteps : ℝ) * (Mcap - C))) =
        ((h_nat : ℝ) * ((stairSum nSteps dsUp W2_nat h_nat nSteps : ℕ) : ℝ)) /
        ((nSteps : ℝ) ^ 2 * (D : ℝ) ^ 2) := by
      have hterm : ∀ k ∈ Finset.range nSteps,
          ((Mcap - C) / (nSteps : ℝ)) *
            (max 0 (ds - (k : ℝ) / (nSteps : ℝ) * (Mcap - C)) +
             max 0 (W2 - (k : ℝ) / (nSteps : ℝ) * (Mcap - C))) =
          ((h_nat : ℝ) / ((nSteps : ℝ) ^ 2 * (D : ℝ) ^ 2)) *
            (((nSteps * dsUp - k * h_nat : ℕ) : ℝ) + ((nSteps * W2_nat - k * h_nat : ℕ) : ℝ)) := by
        intro k _
        rw [hh_sub]
        have h1 : ds - (k : ℝ) / (nSteps : ℝ) * ((h_nat : ℝ) / (D : ℝ)) =
            ((nSteps * dsUp : ℕ) : ℝ) / ((nSteps : ℝ) * (D : ℝ)) -
            ((k * h_nat : ℕ) : ℝ) / ((nSteps : ℝ) * (D : ℝ)) := by
          dsimp [ds]; push_cast; field_simp [ne_of_gt hN_pos, ne_of_gt hD_pos]
        have h2 : W2 - (k : ℝ) / (nSteps : ℝ) * ((h_nat : ℝ) / (D : ℝ)) =
            ((nSteps * W2_nat : ℕ) : ℝ) / ((nSteps : ℝ) * (D : ℝ)) -
            ((k * h_nat : ℕ) : ℝ) / ((nSteps : ℝ) * (D : ℝ)) := by
          dsimp [W2]; push_cast; field_simp [ne_of_gt hN_pos, ne_of_gt hD_pos]
        rw [h1, ← nat_sub_div_eq_max_zero hND_pos, h2, ← nat_sub_div_eq_max_zero hND_pos]
        field_simp [ne_of_gt hN_pos, ne_of_gt hD_pos]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← stairSum_cast_real]
      ring
    rw [hsum_eq]
    have hgu_posR : (0 : ℝ) < (b1.gradLo : ℝ) := Nat.cast_pos.mpr hgu_pos
    have hprod_eq : (1 / G) * (((h_nat : ℝ) * ((stairSum nSteps dsUp W2_nat h_nat nSteps : ℕ) : ℝ)) /
        ((nSteps : ℝ) ^ 2 * (D : ℝ) ^ 2)) =
        ((h_nat : ℝ) * ((stairSum nSteps dsUp W2_nat h_nat nSteps : ℕ) : ℝ)) /
        ((nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) * (D : ℝ)) := by
      dsimp [G]; field_simp [ne_of_gt hN_pos, ne_of_gt hD_pos, ne_of_gt hgu_posR]
    rw [hprod_eq]
    have hstairR : (h_nat : ℝ) * ((stairSum nSteps dsUp W2_nat h_nat nSteps : ℕ) : ℝ) ≤
        ((targetD : ℝ) - (Ci : ℝ)) * (nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) := by
      have hc := Nat.cast_le (α := ℝ).mpr hstair_le
      push_cast at hc
      rw [Nat.cast_sub hCi_le] at hc
      linarith [show ((targetD : ℝ) - (Ci : ℝ)) * (nSteps : ℝ) * (nSteps : ℝ) * (b1.gradLo : ℝ) =
        ((targetD : ℝ) - (Ci : ℝ)) * (nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) by ring]
    have hden_pos : 0 < (nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) * (D : ℝ) := by positivity
    have hdiv_le : ((h_nat : ℝ) * ((stairSum nSteps dsUp W2_nat h_nat nSteps : ℕ) : ℝ)) /
        ((nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) * (D : ℝ)) ≤
        ((targetD : ℝ) - (Ci : ℝ)) / (D : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hstairR (le_of_lt hden_pos)
      have h2 : (((targetD : ℝ) - (Ci : ℝ)) * (nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ)) /
          ((nSteps : ℝ) ^ 2 * (b1.gradLo : ℝ) * (D : ℝ)) =
          ((targetD : ℝ) - (Ci : ℝ)) / (D : ℝ) := by
        field_simp [ne_of_gt hN_pos, ne_of_gt hgu_posR, ne_of_gt hD_pos]
      linarith
    dsimp [C]
    linarith [sub_div (targetD : ℝ) (Ci : ℝ) (D : ℝ)]

/-- Soundness theorem for `checkTwoPoseCert`: any valid pure-`Nat` certificate bounds `volume K0`
    above by `targetD / D` across all row-orthogonal poses `(R₁, v₁), (R₂, v₂)` in `FirstElbowM M`
    with unit column-0 norm and `R₁ 1 0 = p₁ / r₁`, `R₂ 1 0 = p₂ / r₂`. -/
theorem volume_le_of_twoPoseCert {c : TwoPoseCert} (hc : checkTwoPoseCert c = true)
    {K0 : Set Pt3} (hK0 : MeasurableSet K0) (hsub : K0 ⊆ EntryTubeX)
    {M : ℝ} {R1 R2 : Mat3} {v1 v2 : Pt3}
    (hO1 : IsRowOrtho3 R1) (_hO2 : IsRowOrtho3 R2)
    (hcol1 : (R1 0 0) ^ 2 + (R1 1 0) ^ 2 + (R1 2 0) ^ 2 = 1)
    (hcol2 : (R2 0 0) ^ 2 + (R2 1 0) ^ 2 + (R2 2 0) ^ 2 = 1)
    (hs1_eq : R1 1 0 = (c.p1 : ℝ) / (c.r1 : ℝ))
    (hs2_eq : R2 1 0 = (c.p2 : ℝ) / (c.r2 : ℝ))
    (hmov1 : rigidMap R1 v1 '' K0 ⊆ FirstElbowM M)
    (hmov2 : rigidMap R2 v2 '' K0 ⊆ FirstElbowM M) :
    volume K0 ≤ ENNReal.ofReal ((c.targetD : ℝ) / (c.D : ℝ)) := by
  simp only [checkTwoPoseCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, and_assoc] at hc
  rcases hc with ⟨hD, htargetD, hp1, _hq1, hr1, hp2, _hq2, hr2,
    hnSteps, hpyth1, hpyth2, _hs12, hinvS1, hinvS2, hds, hs1_tar, hs2_tar,
    hu1z_pos, hu2z_pos, hu1z_tar, hu2z_tar, hZ1_zero, hZ2_zero, hu1_max, hu2_max,
    hcov1, hcov2, hboxes1, hboxes2, hcells⟩
  have hD_pos : (0 : ℝ) < (c.D : ℝ) := Nat.cast_pos.mpr hD
  have hp1_pos : (0 : ℝ) < (c.p1 : ℝ) := Nat.cast_pos.mpr hp1
  have hr1_pos : (0 : ℝ) < (c.r1 : ℝ) := Nat.cast_pos.mpr hr1
  have hp2_pos : (0 : ℝ) < (c.p2 : ℝ) := Nat.cast_pos.mpr hp2
  have hr2_pos : (0 : ℝ) < (c.r2 : ℝ) := Nat.cast_pos.mpr hr2
  have hs1_pos : 0 < R1 1 0 := by rw [hs1_eq]; exact div_pos hp1_pos hr1_pos
  have hs2_pos : 0 < R2 1 0 := by rw [hs2_eq]; exact div_pos hp2_pos hr2_pos
  -- Case 1a: `|R1 0 0| ≤ u1Zero / D` → Z-slab bound on pose 1
  by_cases ha1_small : |R1 0 0| ≤ (c.u1Zero : ℝ) / (c.D : ℝ)
  · have hcol1' : (R1 0 0) ^ 2 + ((c.p1 : ℝ) / (c.r1 : ℝ)) ^ 2 + (R1 2 0) ^ 2 = 1 := by
      rwa [← hs1_eq]
    obtain ⟨hb1_ne, hb1_bound⟩ :=
      inv_abs_z_le_of_pythag_bound hD hr1 htargetD hpyth1 hZ1_zero hcol1' ha1_small
    exact le_trans (volume_le_inv_abs_z_of_firstElbowM hK0 hsub hmov1 hb1_ne)
      (ENNReal.ofReal_le_ofReal hb1_bound)
  -- Case 1b: `R1 0 0 < -u1Zero / D` → negative-slope bound on pose 1
  by_cases ha1_neg : R1 0 0 < 0
  · have ha1_gt : (c.u1Zero : ℝ) / (c.D : ℝ) < |R1 0 0| := lt_of_not_ge ha1_small
    refine le_trans (volume_le_of_neg_x_pos_y_slope hK0 hsub hmov1 hs1_pos ha1_neg)
      (ENNReal.ofReal_le_ofReal (max_le ?_ ?_))
    · rw [hs1_eq, one_div_div, div_le_div_iff₀ hp1_pos hD_pos]
      have hc : (c.r1 : ℝ) * (c.D : ℝ) ≤ (c.p1 : ℝ) * (c.targetD : ℝ) := by exact_mod_cast hs1_tar
      linarith
    · exact inv_le_of_nat_mul_le hD hu1z_pos hu1z_tar (le_of_lt ha1_gt)
  -- Now `R1 0 0 > u1Zero / D`
  have ha1_gt_zero : (c.u1Zero : ℝ) / (c.D : ℝ) < R1 0 0 := by
    have hnn : 0 ≤ R1 0 0 := le_of_not_gt ha1_neg
    have hgt := lt_of_not_ge ha1_small
    rwa [abs_of_nonneg hnn] at hgt
  -- Case 2a: `|R2 0 0| ≤ u2Zero / D` → Z-slab bound on pose 2
  by_cases ha2_small : |R2 0 0| ≤ (c.u2Zero : ℝ) / (c.D : ℝ)
  · have hcol2' : (R2 0 0) ^ 2 + ((c.p2 : ℝ) / (c.r2 : ℝ)) ^ 2 + (R2 2 0) ^ 2 = 1 := by
      rwa [← hs2_eq]
    obtain ⟨hb2_ne, hb2_bound⟩ :=
      inv_abs_z_le_of_pythag_bound hD hr2 htargetD hpyth2 hZ2_zero hcol2' ha2_small
    exact le_trans (volume_le_inv_abs_z_of_firstElbowM hK0 hsub hmov2 hb2_ne)
      (ENNReal.ofReal_le_ofReal hb2_bound)
  -- Case 2b: `R2 0 0 < -u2Zero / D` → negative-slope bound on pose 2
  by_cases ha2_neg : R2 0 0 < 0
  · have ha2_gt : (c.u2Zero : ℝ) / (c.D : ℝ) < |R2 0 0| := lt_of_not_ge ha2_small
    refine le_trans (volume_le_of_neg_x_pos_y_slope hK0 hsub hmov2 hs2_pos ha2_neg)
      (ENNReal.ofReal_le_ofReal (max_le ?_ ?_))
    · rw [hs2_eq, one_div_div, div_le_div_iff₀ hp2_pos hD_pos]
      have hc : (c.r2 : ℝ) * (c.D : ℝ) ≤ (c.p2 : ℝ) * (c.targetD : ℝ) := by exact_mod_cast hs2_tar
      linarith
    · exact inv_le_of_nat_mul_le hD hu2z_pos hu2z_tar (le_of_lt ha2_gt)
  -- Positive quadrant: `(R1 0 0, R2 0 0) ∈ (u1Zero/D, u1Max/D] × (u2Zero/D, u2Max/D]`
  have ha2_gt_zero : (c.u2Zero : ℝ) / (c.D : ℝ) < R2 0 0 := by
    have hnn : 0 ≤ R2 0 0 := le_of_not_gt ha2_neg
    have hgt := lt_of_not_ge ha2_small
    rwa [abs_of_nonneg hnn] at hgt
  have ha1_le_max : R1 0 0 * (c.D : ℝ) ≤ (c.u1Max : ℝ) := by
    have hcol1' : (R1 0 0) ^ 2 + ((c.p1 : ℝ) / (c.r1 : ℝ)) ^ 2 + (R1 2 0) ^ 2 = 1 := by
      rwa [← hs1_eq]
    have hqr : R1 0 0 ≤ (c.q1 : ℝ) / (c.r1 : ℝ) := axis_le_pythag_leg hr1 hpyth1 hcol1'
    have hmul : R1 0 0 * (c.D : ℝ) ≤ ((c.q1 : ℝ) / (c.r1 : ℝ)) * (c.D : ℝ) :=
      mul_le_mul_of_nonneg_right hqr (le_of_lt hD_pos)
    have hmaxR : ((c.q1 : ℝ) / (c.r1 : ℝ)) * (c.D : ℝ) ≤ (c.u1Max : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr1_pos]
      have hc : (c.q1 : ℝ) * (c.D : ℝ) ≤ (c.r1 : ℝ) * (c.u1Max : ℝ) := by exact_mod_cast hu1_max
      linarith
    linarith
  have ha2_le_max : R2 0 0 * (c.D : ℝ) ≤ (c.u2Max : ℝ) := by
    have hcol2' : (R2 0 0) ^ 2 + ((c.p2 : ℝ) / (c.r2 : ℝ)) ^ 2 + (R2 2 0) ^ 2 = 1 := by
      rwa [← hs2_eq]
    have hqr : R2 0 0 ≤ (c.q2 : ℝ) / (c.r2 : ℝ) := axis_le_pythag_leg hr2 hpyth2 hcol2'
    have hmul : R2 0 0 * (c.D : ℝ) ≤ ((c.q2 : ℝ) / (c.r2 : ℝ)) * (c.D : ℝ) :=
      mul_le_mul_of_nonneg_right hqr (le_of_lt hD_pos)
    have hmaxR : ((c.q2 : ℝ) / (c.r2 : ℝ)) * (c.D : ℝ) ≤ (c.u2Max : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr2_pos]
      have hc : (c.q2 : ℝ) * (c.D : ℝ) ≤ (c.r2 : ℝ) * (c.u2Max : ℝ) := by exact_mod_cast hu2_max
      linarith
    linarith
  obtain ⟨b1, hb1_mem, hb1_lo, hb1_hi⟩ :=
    exists_box_of_coversChain hcov1 ((div_lt_iff₀ hD_pos).mp ha1_gt_zero) ha1_le_max
  obtain ⟨b2, hb2_mem, hb2_lo, hb2_hi⟩ :=
    exists_box_of_coversChain hcov2 ((div_lt_iff₀ hD_pos).mp ha2_gt_zero) ha2_le_max
  exact checkCellPair_sound hD hp1 hr1 hp2 hr2 hnSteps hpyth1 hpyth2 hinvS1 hinvS2 hds
    (hboxes1 b1 hb1_mem) (hboxes2 b2 hb2_mem) (hcells b1 hb1_mem b2 hb2_mem)
    hK0 hsub hO1 hcol1 hcol2 hs1_eq hs2_eq hmov1 hmov2
    ((div_le_iff₀ hD_pos).mpr hb1_lo) ((le_div_iff₀ hD_pos).mpr hb1_hi)
    ((div_le_iff₀ hD_pos).mpr hb2_lo) ((le_div_iff₀ hD_pos).mpr hb2_hi)

/-- `14 / 5 < 2 √2`: numerical separation from Tomar's `2 √2 ≈ 2.828427` upper bound. -/
theorem fourteen_fifths_lt_two_mul_sqrt_two : (14 : ℝ) / 5 < 2 * Real.sqrt 2 := by
  have hs2_pos : 0 < 2 * Real.sqrt 2 := by positivity
  have hsq : ((14 : ℝ) / 5) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  by_contra hge
  have hle : 2 * Real.sqrt 2 ≤ 14 / 5 := le_of_not_gt hge
  have hm := mul_self_le_mul_self (le_of_lt hs2_pos) hle
  linarith [sq ((14 : ℝ) / 5), sq (2 * Real.sqrt 2)]

/-- Universal upper bound for all long 3D snaky corridors `CorridorKM M` (`M > 2 + √2`):
    any bounded connected subset `B ⊂ ℝ³` admitting a continuous `SO(3)` rigid transit from
    `ChamberSX` to `ChamberSZM M` inside `CorridorKM M` satisfies `volume B ≤ 14 / 5 = 2.80`. -/
theorem corridorKM_volume_le_fourteen_fifths {M : ℝ} (hM : 2 + Real.sqrt 2 < M)
    {B : Set Pt3} (hB_bdd : Bornology.IsBounded B) (hB_conn : IsConnected B)
    {R_traj : ℝ → Mat3} {t_traj : ℝ → Pt3}
    (hR_cont : ContinuousOn R_traj (Set.Icc 0 1))
    (ht_cont : ContinuousOn t_traj (Set.Icc 0 1))
    (hSO3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ))
    (hstart : rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX)
    (hend : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZM M)
    (hcorr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorKM M) :
    volume B ≤ ENNReal.ofReal (14 / 5) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hM_pos : 0 < M := by linarith
  have hs2_peak : (696 : ℝ) / 985 ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2_pos]
    have hsq : ((696 : ℝ) / 985 * Real.sqrt 2) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hpeak_bound : 1 / Real.sqrt 2 ≤ (7 : ℝ) / 9 := by
    rw [div_le_iff₀ hs2_pos]
    have hsq : (1 : ℝ) ^ 2 ≤ ((7 : ℝ) / 9 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rcases two_angle_passage_reduction (s1 := (33 : ℝ) / 65) (s2 := (696 : ℝ) / 985)
      (s_peak := 1 / Real.sqrt 2) hM_pos (by norm_num) (by norm_num) hs2_peak hpeak_bound
      (fun _ _ hR h1 h2 h3 h4 h5 => forced_tilt_general_M hM hR h1 h2 h3 h4 h5)
      hB_bdd hB_conn hR_cont ht_cont hSO3 hstart hend hcorr with
    hsubB | ⟨K0, R1, R2, v1, v2, hK0, htube, hvol, hO1, hO2, hcol1, hcol2, hs1, hs2, hm1, hm2⟩
  · exact le_trans hsubB (ENNReal.ofReal_le_ofReal (by norm_num))
  · have hcert := volume_le_of_twoPoseCert twoPoseCertLongCorridor_valid
      hK0 htube hO1 hO2 hcol1 hcol2
      (by simpa [twoPoseCertLongCorridor] using hs1)
      (by simpa [twoPoseCertLongCorridor] using hs2) hm1 hm2
    have hrat : ((twoPoseCertLongCorridor.targetD : ℝ) / (twoPoseCertLongCorridor.D : ℝ)) = 14 / 5 := by
      simp [twoPoseCertLongCorridor]; norm_num
    rw [hrat] at hcert
    exact le_trans hvol hcert

/-- Strict world-record inequality for all `M > 2 + √2`: `volume B < 2 √2`. -/
theorem corridorKM_volume_lt_two_mul_sqrt_two {M : ℝ} (hM : 2 + Real.sqrt 2 < M)
    {B : Set Pt3} (hB_bdd : Bornology.IsBounded B) (hB_conn : IsConnected B)
    {R_traj : ℝ → Mat3} {t_traj : ℝ → Pt3}
    (hR_cont : ContinuousOn R_traj (Set.Icc 0 1))
    (ht_cont : ContinuousOn t_traj (Set.Icc 0 1))
    (hSO3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ))
    (hstart : rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX)
    (hend : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZM M)
    (hcorr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorKM M) :
    volume B < ENNReal.ofReal (2 * Real.sqrt 2) := by
  refine lt_of_le_of_lt
    (corridorKM_volume_le_fourteen_fifths hM hB_bdd hB_conn hR_cont ht_cont hSO3 hstart hend hcorr) ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr fourteen_fifths_lt_two_mul_sqrt_two

/-- Sharpened Problem 6.64 upper bound for the `M = 4` snaky corridor `CorridorK4`:
    any bounded connected subset `B ⊂ ℝ³` admitting a continuous `SO(3)` rigid transit from
    `ChamberSX` to `ChamberSZ` inside `CorridorK4` satisfies `volume B ≤ 557 / 200 = 2.785`. -/
theorem corridorK4_volume_le_557_div_200
    {B : Set Pt3} (hB_bdd : Bornology.IsBounded B) (hB_conn : IsConnected B)
    {R_traj : ℝ → Mat3} {t_traj : ℝ → Pt3}
    (hR_cont : ContinuousOn R_traj (Set.Icc 0 1))
    (ht_cont : ContinuousOn t_traj (Set.Icc 0 1))
    (hSO3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ))
    (hstart : rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX)
    (hend : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZ)
    (hcorr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) :
    volume B ≤ ENNReal.ofReal (557 / 200) := by
  have hend4 : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZM 4 := by
    rwa [chamberSZM_four_eq_chamberSZ]
  have hcorr4 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorKM 4 := by
    intro τ hτ; rw [corridorKM_four_eq_corridorK4]; exact hcorr τ hτ
  rcases two_angle_passage_reduction (M := 4) (s1 := (60 : ℝ) / 109) (s2 := (420 : ℝ) / 541)
      (s_peak := (7 : ℝ) / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
      (fun _ _ hR h1 h2 h3 h4 h5 => forced_tilt_M_eq_four hR h1 h2 h3 h4 h5)
      hB_bdd hB_conn hR_cont ht_cont hSO3 hstart hend4 hcorr4 with
    hsubB | ⟨K0, R1, R2, v1, v2, hK0, htube, hvol, hO1, hO2, hcol1, hcol2, hs1, hs2, hm1, hm2⟩
  · exact le_trans hsubB (ENNReal.ofReal_le_ofReal (by norm_num))
  · have hcert := volume_le_of_twoPoseCert twoPoseCertCorridorK4_valid
      hK0 htube hO1 hO2 hcol1 hcol2
      (by simpa [twoPoseCertCorridorK4] using hs1)
      (by simpa [twoPoseCertCorridorK4] using hs2) hm1 hm2
    have hrat : ((twoPoseCertCorridorK4.targetD : ℝ) / (twoPoseCertCorridorK4.D : ℝ)) = 557 / 200 := by
      simp [twoPoseCertCorridorK4]; norm_num
    rw [hrat] at hcert
    exact le_trans hvol hcert

/-- Strict world-record inequality for `CorridorK4` (Problem 6.64): `volume B < 2 √2`. -/
theorem corridorK4_volume_lt_two_mul_sqrt_two
    {B : Set Pt3} (hB_bdd : Bornology.IsBounded B) (hB_conn : IsConnected B)
    {R_traj : ℝ → Mat3} {t_traj : ℝ → Pt3}
    (hR_cont : ContinuousOn R_traj (Set.Icc 0 1))
    (ht_cont : ContinuousOn t_traj (Set.Icc 0 1))
    (hSO3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, IsSO3 (R_traj τ))
    (hstart : rigidMap (R_traj 0) (t_traj 0) '' B ⊆ ChamberSX)
    (hend : rigidMap (R_traj 1) (t_traj 1) '' B ⊆ ChamberSZ)
    (hcorr : ∀ τ ∈ Set.Icc (0 : ℝ) 1, rigidMap (R_traj τ) (t_traj τ) '' B ⊆ CorridorK4) :
    volume B < ENNReal.ofReal (2 * Real.sqrt 2) := by
  have h557 : volume B ≤ ENNReal.ofReal (557 / 200) :=
    corridorK4_volume_le_557_div_200 hB_bdd hB_conn hR_cont ht_cont hSO3 hstart hend hcorr
  have hlt : (557 : ℝ) / 200 < 2 * Real.sqrt 2 :=
    lt_trans (by norm_num : (557 : ℝ) / 200 < 14 / 5) fourteen_fifths_lt_two_mul_sqrt_two
  exact lt_of_le_of_lt h557 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt)

end

end TruthMines.AmbidextrousMovingSofa3dCorridor
