import TruthMines.FanSubfieldObstruction.GlynnPencilBasis
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks
import TruthMines.FanSubfieldObstruction.NrcSecantChart
import TruthMines.FanSubfieldObstruction.NrcRationalLines
import TruthMines.FanSubfieldObstruction.NrcPencilBasisData

/-!
# Indexed `210 × 77` height pencil and transpose evaluation for rational normal quartic lifts
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnPacked GlynnBoundary GlynnSplitInputs TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The `210 × 77` mixed matrix over `GF(9)` for rational normal quartic heights. -/
def nrcMixed (h : Fin 10 → F9) : Matrix (Fin 210) (Fin 77) F9 :=
  fun s k => ∑ j : Fin 6, basisEntry (extn s j) k *
    lineResidual h (extn s j) (pivotLabel s)

/-- Packed `Row 77` representation of row `s` of `nrcMixed h`. -/
def nrcPackedMixed (h : Fin 10 → F9) (s : Fin 210) : Row 77 :=
  product (fun j : Fin 6 => lineResidual h (extn s j) (pivotLabel s))
    (fun j => packedBasis (extn s j))

private theorem read_packedBasis : ∀ (d : Fin 252) (k : Fin 77),
    read (packedBasis d) k = basisEntry d k := by
  check_rows

theorem read_nrcPackedMixed (h : Fin 10 → F9) (s : Fin 210) (k : Fin 77) :
    read (nrcPackedMixed h s) k = nrcMixed h s k := by
  simp only [nrcPackedMixed, read_product, read_packedBasis, nrcMixed, mul_comm]

def nrcPencilBasis (j : Fin 5) (s : Fin 210) : Row 77 :=
  unpackRow (nrcPencilBasisWord j.val s.val)

private theorem nrc_basis_checked : ∀ (j : Fin 5) (s : Fin 210),
    nrcPencilBasis j s = nrcPackedMixed (tailUnit j) s := by
  intro j
  fin_cases j <;> check_rows

/-- Evaluate `nrcMixed h` on the five free tail coordinates of a normalized height vector. -/
def nrcChartMixed (h : Fin 10 → F9) (s : Fin 210) : Row 77 :=
  product (fun j : Fin 5 => h (tailLabel j)) (fun j => nrcPencilBasis j s)

private theorem nrc_tail_sum (h : Fin 10 → F9) (hf : ∀ j : Fin 5, h (frameIndex j) = 0)
    (i : Fin 10) : (∑ j : Fin 5, h (tailLabel j) * tailUnit j i) = h i := by
  by_cases hi : i.val < 5
  · have hh := hf ⟨i.val, hi⟩
    have hz (j : Fin 5) : i ≠ tailLabel j := by
      intro he
      have he' := congrArg Fin.val he
      simp [tailLabel] at he'
      omega
    have eq : frameIndex ⟨i.val, hi⟩ = i := Fin.ext rfl
    rw [eq] at hh
    simp [tailUnit, hz, hh]
  · let j : Fin 5 := ⟨i.val - 5, by have := i.isLt; omega⟩
    have he : i = tailLabel j := Fin.ext (by dsimp [j, tailLabel]; omega)
    have inj : Function.Injective tailLabel := by
      intro a b hab
      apply Fin.ext
      have := congrArg Fin.val hab
      simpa [tailLabel] using this
    rw [sum_eq_single j]
    · rw [tailUnit, ite_eq_left he, mul_one, ← he]
    · intro b _ hb
      exact mul_eq_zero_of_right _ (ite_eq_right fun hb' => hb (inj (hb'.symm.trans he)))
    · simp

private theorem nrc_lineResidual_sum (h : Fin 10 → F9)
    (hf : ∀ j : Fin 5, h (frameIndex j) = 0) (d : Fin 252) (u : Fin 10) :
    (∑ j : Fin 5, h (tailLabel j) * lineResidual (tailUnit j) d u) = lineResidual h d u := by
  simp only [lineResidual, mul_sub, sum_sub_distrib, nrc_tail_sum h hf, mul_sum]
  refine congrArg (h u - ·) ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (h _) (weights _ _ _), ← mul_sum, nrc_tail_sum h hf]

theorem read_nrcChartMixed (h : Fin 10 → F9) (hf : ∀ j : Fin 5, h (frameIndex j) = 0)
    (s : Fin 210) (k : Fin 77) : read (nrcChartMixed h s) k = nrcMixed h s k := by
  simp only [nrcChartMixed, read_product, nrc_basis_checked, read_nrcPackedMixed, nrcMixed, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (h _) (basisEntry _ _), ← mul_sum, nrc_lineResidual_sum h hf]

def nrcUnpackRow210 (word : Nat) : Row 210 :=
  ((BitVec.ofNat 210 word, BitVec.ofNat 210 (word >>> 210)),
   (BitVec.ofNat 210 (word >>> 420), BitVec.ofNat 210 (word >>> 630)))

def nrcPencilTranspose (j : Fin 5) (r : Fin 77) : Row 210 :=
  nrcUnpackRow210 (nrcPencilTransposeWord j.val r.val)

private theorem read_nrcPencilTranspose : ∀ (j : Fin 5) (r : Fin 77) (s : Fin 210),
    read (nrcPencilTranspose j r) s = read (nrcPencilBasis j s) r := by
  intro j
  fin_cases j <;> check_rows

/-- Simultaneous `210`-row packed evaluation of `(nrcMixed h).mulVec w`. -/
def nrcMulVecPacked (h : Fin 10 → F9) (w : Fin 77 → F9) : Row 210 :=
  product (fun j : Fin 5 => h (tailLabel j))
    (fun j => product w (nrcPencilTranspose j))

theorem read_nrcMulVecPacked (h : Fin 10 → F9) (hf : ∀ j : Fin 5, h (frameIndex j) = 0)
    (w : Fin 77 → F9) (s : Fin 210) :
    read (nrcMulVecPacked h w) s = (nrcMixed h).mulVec w s := by
  change read (nrcMulVecPacked h w) s = ∑ r : Fin 77, nrcMixed h s r * w r
  have h1 : (∑ r : Fin 77, nrcMixed h s r * w r) =
      ∑ r : Fin 77, read (nrcChartMixed h s) r * w r :=
    sum_congr rfl fun r _ => by rw [read_nrcChartMixed h hf s r]
  rw [h1]
  simp only [nrcMulVecPacked, nrcChartMixed, read_product, read_nrcPencilTranspose,
    mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => by ring

private theorem chart_line_slope {K : Type*} [Field K] (line : NormalChartLine)
    (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) :
    detRow (normalLift φ (line.eval φ t)) p.succ (row d).val /
      detRow (normalLift φ (line.eval φ t)) 0 (row d).val =
      φ (lineResidual line.origin d p) + t * φ (lineResidual line.direction d p) := by
  rw [height_slope_eq]
  simp [NormalChartLine.eval, lineResidual, Fin.sum_univ_succ]
  ring

/-- Translate a degree-two Chowdhury left kernel vector on `normalLift φ (line.eval φ t)`
into the `77`-coordinate systematic unsigned-boundary basis of `nrcMixed`. -/
theorem chowdhury_to_nrcMixed {K : Type*} [Field K] (line : NormalChartLine)
    (φ : F9 →+* K) (t : K) (ha : IsArc (normalLift φ (line.eval φ t)))
    {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel (normalLift φ (line.eval φ t)) 2 y) :
    ∃ c : Fin 77 → K,
      (∀ d : Fin 252, puncturedWeight (normalLift φ (line.eval φ t)) 0 y (row d).val =
        ∑ k : Fin 77, φ (basisEntry d k) * c k) ∧
      (((nrcMixed line.origin).map φ + t • (nrcMixed line.direction).map φ).mulVec c = 0) ∧
      (c = 0 → ∀ C : Finset (Fin 11), C.card = 5 → y C = 0) := by
  classical
  let v := normalLift φ (line.eval φ t)
  let x := puncturedWeight v 0 y
  have hx : InHeightPencil v 0 NrcSecant.pivot x :=
    puncturedWeight_mem ha (by decide) 0 NrcSecant.pivot_ok hy
  obtain ⟨c, hc⟩ := glynn_incidence_span basis extract combine reconstruct φ x
    (fun S => (hx S.val S.property.1 S.property.2).1)
  have hcoord (d : Fin 252) : x (row d).val = ∑ k : Fin 77, φ (basisEntry d k) * c k := by
    simpa [glynnColumns, basis, (row d).property] using
      hc (row d).val (row d).property.1 (row d).property.2
  have hzero : ((nrcMixed line.origin).map φ + t • (nrcMixed line.direction).map φ).mulVec c = 0 := by
    funext s
    have hm := (hx (face s).val (face s).property.1 (face s).property.2).2
    change (∑ i ∈ glynnExtensions (face s), x (insert i (face s).val) *
      (detRow v (NrcSecant.pivot (face s).val) (insert i (face s).val) /
       detRow v 0 (insert i (face s).val))) = 0 at hm
    rw [NrcSecant.extension_sum s (fun C => x C *
      (detRow v (NrcSecant.pivot (face s).val) C / detRow v 0 C))] at hm
    dsimp only [v] at hm
    simp only [NrcSecant.pivot_face, chart_line_slope, hcoord] at hm
    change (∑ k : Fin 77, (φ (nrcMixed line.origin s k) + t * φ (nrcMixed line.direction s k)) * c k) = 0
    rw [← hm]
    simp only [nrcMixed, map_sum, map_mul, mul_sum, ← sum_add_distrib, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  refine ⟨c, hcoord, hzero, fun hc0 => ?_⟩
  apply puncturedWeight_detects ha (by decide) 0 hy
  intro C hC h0
  simpa [hc0] using hc C hC h0

end TruthMines.FanSubfieldObstruction.NrcSecant
