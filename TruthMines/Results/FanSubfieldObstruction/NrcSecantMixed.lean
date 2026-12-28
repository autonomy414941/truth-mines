module

public import TruthMines.Results.FanSubfieldObstruction.NrcSecantChart

/-! Coefficients of a polynomial null vector along the conjugate-pole secant. -/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant.MixedData

def coeff0 (i : Nat) : Nat :=
  let block : Nat := match i / 128 with
    | 0 => 0x21070165402573065082101524440687402610006045033300061087100251403500823600060470253080830052001530013406316682757850568512715275
    | 1 => 0x517837868070615037106268527257611661771322370127563327536227713222117215352867307667676551441135333243000740350356261726403
    | _ => 0
  (block >>> (4 * (i % 128))) % 16

def coeff1 (i : Nat) : Nat :=
  let block : Nat := match i / 128 with
    | 0 => 0x10881173636640818441062426032280343505634382278538303476678247245034418488886434207655877411613846664130558766364300750013625083
    | 1 => 0x6405270140670878350537553010363811601184808503360610408884304664027220423746604060732205308856000223700888644104100273355746
    | _ => 0
  (block >>> (4 * (i % 128))) % 16

def coeff2 (i : Nat) : Nat :=
  let block : Nat := match i / 128 with
    | 0 => 0x84183415061587154108364480403503011136233106676711233387332844727526082336231072857183076168263422336723743506758046655426726885
    | 1 => 0x1443577538233344177425850418607144754388664281367557680061660736818447445206058718573585048042466775876221002752755852085415
    | _ => 0
  (block >>> (4 * (i % 128))) % 16

end TruthMines.FanSubfieldObstruction.NrcSecant.MixedData


/-!
# A quadratic null vector on the conjugate-pole secant

Each of the 252 punctured row weights is a quadratic polynomial in the height
parameter. The constant boundary and the height-linear equations vanish
coefficient by coefficient over the 9-element field. Two rows have
coprime polynomials, so specialization gives a nonzero vector over every
extension, including at both reciprocal heights.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary TruthMines.ArcMatrixKernelRigidity

def c₀ (d : Fin 252) := fin9ToF9 (Fin.ofNat 9 (MixedData.coeff0 d.val))
def c₁ (d : Fin 252) := fin9ToF9 (Fin.ofNat 9 (MixedData.coeff1 d.val))
def c₂ (d : Fin 252) := fin9ToF9 (Fin.ofNat 9 (MixedData.coeff2 d.val))

def a (s : Fin 210) (j : Fin 6) := slope (extn s j) (pivotLabel s) false
private def b (s : Fin 210) (j : Fin 6) := slope (extn s j) (pivotLabel s) true

private def extnCode (s j : Nat) : Nat := GlynnIncidenceData.extensions (6 * s + j) % 252
private def pivotCode (s : Nat) : Nat := GlynnMinorData.pivot s % 10
private def aCode (s j : Nat) : Nat := Data.slopes (20 * extnCode s j + 2 * pivotCode s) % 9
private def bCode (s j : Nat) : Nat := Data.slopes (20 * extnCode s j + 2 * pivotCode s + 1) % 9

private theorem c0_eq (d : Fin 252) : c₀ d = f9OfNat (MixedData.coeff0 d.val % 9) := by
  simp only [c₀, fin9ToF9_eq_f9OfNat]; rfl
private theorem c1_eq (d : Fin 252) : c₁ d = f9OfNat (MixedData.coeff1 d.val % 9) := by
  simp only [c₁, fin9ToF9_eq_f9OfNat]; rfl
private theorem c2_eq (d : Fin 252) : c₂ d = f9OfNat (MixedData.coeff2 d.val % 9) := by
  simp only [c₂, fin9ToF9_eq_f9OfNat]; rfl
private theorem a_eq (s : Fin 210) (j : Fin 6) : a s j = f9OfNat (aCode s.val j.val) := by
  simp only [a, slope_eq_f9OfNat, extn, pivotLabel, Fin.val_ofNat, Bool.toNat_false, Nat.add_zero,
    aCode, extnCode, pivotCode]
private theorem b_eq (s : Fin 210) (j : Fin 6) : b s j = f9OfNat (bCode s.val j.val) := by
  simp only [b, slope_eq_f9OfNat, extn, pivotLabel, Fin.val_ofNat, Bool.toNat_true,
    bCode, extnCode, pivotCode]

private def checkSecantMixed : Bool :=
  allRange 0 210 fun s =>
    (f9SumAux (fun j => MixedData.coeff0 (extnCode s j) % 9) 6 == 0) &&
    (f9SumAux (fun j => MixedData.coeff1 (extnCode s j) % 9) 6 == 0) &&
    (f9SumAux (fun j => MixedData.coeff2 (extnCode s j) % 9) 6 == 0) &&
    (f9SumAux (fun j => f9Mul (MixedData.coeff0 (extnCode s j) % 9) (aCode s j)) 6 == 0) &&
    (f9SumAux (fun j => f9Add
      (f9Mul (MixedData.coeff0 (extnCode s j) % 9) (bCode s j))
      (f9Mul (MixedData.coeff1 (extnCode s j) % 9) (aCode s j))) 6 == 0) &&
    (f9SumAux (fun j => f9Add
      (f9Mul (MixedData.coeff1 (extnCode s j) % 9) (bCode s j))
      (f9Mul (MixedData.coeff2 (extnCode s j) % 9) (aCode s j))) 6 == 0) &&
    (f9SumAux (fun j => f9Mul (MixedData.coeff2 (extnCode s j) % 9) (bCode s j)) 6 == 0)

private theorem checkSecantMixed_ok : checkSecantMixed = true := rfl

private theorem boundary_coefficients : ∀ s : Fin 210,
    (∑ j, c₀ (extn s j)) = 0 ∧ (∑ j, c₁ (extn s j)) = 0 ∧
    (∑ j, c₂ (extn s j)) = 0 := by
  intro s
  have hs := allRange_sound checkSecantMixed_ok s.val s.isLt
  rw [Nat.zero_add] at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [f9OfNat_sum_fin _ (fun j => MixedData.coeff0 (extnCode s.val j) % 9)
      (fun j => by rw [c0_eq]; rfl), hs.1.1.1.1.1.1, f9OfNat_zero]
  · rw [f9OfNat_sum_fin _ (fun j => MixedData.coeff1 (extnCode s.val j) % 9)
      (fun j => by rw [c1_eq]; rfl), hs.1.1.1.1.1.2, f9OfNat_zero]
  · rw [f9OfNat_sum_fin _ (fun j => MixedData.coeff2 (extnCode s.val j) % 9)
      (fun j => by rw [c2_eq]; rfl), hs.1.1.1.1.2, f9OfNat_zero]

private theorem mixed_constant : ∀ s : Fin 210,
    (∑ j, c₀ (extn s j) * a s j) = 0 := by
  intro s
  have hs := allRange_sound checkSecantMixed_ok s.val s.isLt
  rw [Nat.zero_add] at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rw [f9OfNat_sum_fin _ (fun j => f9Mul (MixedData.coeff0 (extnCode s.val j) % 9) (aCode s.val j))
    (fun j => by rw [c0_eq, a_eq, f9OfNat_mul]; rfl), hs.1.1.1.2, f9OfNat_zero]

private theorem mixed_linear : ∀ s : Fin 210,
    (∑ j, (c₀ (extn s j) * b s j + c₁ (extn s j) * a s j)) = 0 := by
  intro s
  have hs := allRange_sound checkSecantMixed_ok s.val s.isLt
  rw [Nat.zero_add] at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rw [f9OfNat_sum_fin _ (fun j => f9Add
      (f9Mul (MixedData.coeff0 (extnCode s.val j) % 9) (bCode s.val j))
      (f9Mul (MixedData.coeff1 (extnCode s.val j) % 9) (aCode s.val j)))
    (fun j => by rw [c0_eq, c1_eq, a_eq, b_eq, f9OfNat_mul, f9OfNat_mul, f9OfNat_add]; rfl),
    hs.1.1.2, f9OfNat_zero]

private theorem mixed_quadratic : ∀ s : Fin 210,
    (∑ j, (c₁ (extn s j) * b s j + c₂ (extn s j) * a s j)) = 0 := by
  intro s
  have hs := allRange_sound checkSecantMixed_ok s.val s.isLt
  rw [Nat.zero_add] at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rw [f9OfNat_sum_fin _ (fun j => f9Add
      (f9Mul (MixedData.coeff1 (extnCode s.val j) % 9) (bCode s.val j))
      (f9Mul (MixedData.coeff2 (extnCode s.val j) % 9) (aCode s.val j)))
    (fun j => by rw [c1_eq, c2_eq, a_eq, b_eq, f9OfNat_mul, f9OfNat_mul, f9OfNat_add]; rfl),
    hs.1.2, f9OfNat_zero]

private theorem mixed_cubic : ∀ s : Fin 210,
    (∑ j, c₂ (extn s j) * b s j) = 0 := by
  intro s
  have hs := allRange_sound checkSecantMixed_ok s.val s.isLt
  rw [Nat.zero_add] at hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  rw [f9OfNat_sum_fin _ (fun j => f9Mul (MixedData.coeff2 (extnCode s.val j) % 9) (bCode s.val j))
    (fun j => by rw [c2_eq, b_eq, f9OfNat_mul]; rfl), hs.2, f9OfNat_zero]

variable {K : Type*} [Field K]

/-- The polynomial solution, evaluated at the given parameter in an extension. -/
def mixedWeight (φ : F9 →+* K) (t : K) (d : Fin 252) : K :=
  φ (c₀ d) + t * φ (c₁ d) + t ^ 2 * φ (c₂ d)

theorem mixedWeight_nonzero (φ : F9 →+* K) (t : K) :
    ∃ d, mixedWeight φ t d ≠ 0 := by
  have hc : c₂ 8 * c₀ 2 - c₂ 2 * c₀ 8 ≠ 0 := by decide
  have h1 : c₁ 2 = 0 ∧ c₁ 8 = 0 := by decide
  have he : φ (c₂ 8 * c₀ 2 - c₂ 2 * c₀ 8) =
      φ (c₂ 8) * mixedWeight φ t 2 - φ (c₂ 2) * mixedWeight φ t 8 := by
    simp only [mixedWeight, h1.1, h1.2, map_sub, map_mul, map_zero, mul_zero, add_zero]
    ring
  by_contra! hz
  exact ((map_ne_zero φ).mpr hc) (by simpa [hz] using he)

private theorem zero_boundary (φ : F9 →+* K) (t : K) (s : Fin 210) :
    (∑ j, mixedWeight φ t (extn s j)) = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := boundary_coefficients s
  simp only [mixedWeight, sum_add_distrib, ← mul_sum, ← map_sum, h₀, h₁, h₂,
    map_zero, mul_zero, add_zero]

private theorem zero_mixed (φ : F9 →+* K) (t : K) (s : Fin 210) :
    (∑ j, mixedWeight φ t (extn s j) * (φ (a s j) + t * φ (b s j))) = 0 := by
  calc
    _ = ∑ j, (φ (c₀ (extn s j) * a s j) +
          t * φ (c₀ (extn s j) * b s j + c₁ (extn s j) * a s j) +
          t ^ 2 * φ (c₁ (extn s j) * b s j + c₂ (extn s j) * a s j) +
          t ^ 3 * φ (c₂ (extn s j) * b s j)) := by
        apply sum_congr rfl
        intro j _
        simp only [mixedWeight, map_add, map_mul]
        ring
    _ = 0 := by
      have hl := mixed_linear s
      have hq := mixed_quadratic s
      simp only [sum_add_distrib] at hl hq
      simp only [sum_add_distrib, ← mul_sum, ← map_sum, mixed_constant, hl, hq,
        mixed_cubic, map_zero, mul_zero, add_zero]

/-- Five-set coordinates of the punctured vector, extended by zero on other subsets. -/
noncomputable def mixedVector (φ : F9 →+* K) (t : K) (C : Finset (Fin 11)) : K :=
  if h : C.card = 5 ∧ 0 ∉ C then mixedWeight φ t (row.symm ⟨C,h⟩) else 0

@[simp] theorem mixedVector_row (φ : F9 →+* K) (t : K) (d : Fin 252) :
    mixedVector φ t (row d).val = mixedWeight φ t d := by
  simp [mixedVector, (row d).property]

theorem mixedVector_mem (φ : F9 →+* K) (t : K) :
    InHeightPencil (lift φ t) 0 pivot (mixedVector φ t) := by
  classical
  intro S hs hz
  obtain ⟨s,he⟩ := face.surjective (⟨S,hs,hz⟩ : GlynnFace)
  have hS : (face s).val = S := congrArg Subtype.val he
  subst S
  constructor
  · change (∑ i ∈ glynnExtensions (face s), mixedVector φ t (insert i (face s).val)) = 0
    rw [extension_sum]
    simpa only [mixedVector_row] using zero_boundary φ t s
  · let g (C : Finset (Fin 11)) := mixedVector φ t C *
        (detRow (lift φ t) (pivot (face s).val) C / detRow (lift φ t) 0 C)
    change (∑ i ∈ glynnExtensions (face s), g (insert i (face s).val)) = 0
    rw [extension_sum]
    simpa only [g, mixedVector_row, pivot_face, slope_eq, a, b] using zero_mixed φ t s

/-- Every point of the secant has a nonzero solution of the actual determinant
height pencil, supported on five-sets away from the center. -/
theorem secant_mixed_kernel (φ : F9 →+* K) (t : K) :
    ∃ x : Finset (Fin 11) → K, InHeightPencil (lift φ t) 0 pivot x ∧
      ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0 := by
  obtain ⟨d,hd⟩ := mixedWeight_nonzero φ t
  exact ⟨mixedVector φ t, mixedVector_mem φ t, (row d).val,
    (row d).property.1, (row d).property.2, by simpa only [mixedVector_row] using hd⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
