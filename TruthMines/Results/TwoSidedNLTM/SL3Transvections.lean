/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Elementary Transvection Generation and Unbounded Growth of `SL₃(𝔽_p)`

Self-contained algebraic foundations for the 12-generator elementary transvection Cayley family on
`SL₃(𝔽_p)`:
* `TransvectionIdx`: the 12 signed off-diagonal elementary generators `I ± E_{i,j}` (`i ≠ j` in
  `Fin 3`) equipped with their syntactic inversion involution `TransvectionIdx.inv`;
* `elemSL3 R i j hij a`: arbitrary off-diagonal transvections `I + a E_{i,j} ∈ SL₃(R)` over any
  commutative ring `R`, together with additivity `elemSL3_add` and ring-homomorphism functoriality;
* `sl3_top_eq_closure_transvections`: over `ZMod p` for every prime `p`, the 12 elementary
  transvections `transvectionSL3 (ZMod p) s` generate the entire group `SL₃(ZMod p)`;
* `primeSeq` and `strictMono_card_sl3_primeSeq`: an infinite prime sequence with strictly
  increasing group cardinalities `|SL₃(𝔽_{p_0})| < |SL₃(𝔽_{p_1})| < ⋯`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TwoSidedNLTM

open Matrix

/-- Index type of the `6 × 2 = 12` signed elementary transvections `I ± E_{i,j}` (`i ≠ j` in
`Fin 3`), where `true` represents `+1` and `false` represents `-1`. -/
abbrev TransvectionIdx : Type :=
  { p : Fin 3 × Fin 3 // p.1 ≠ p.2 } × Bool

/-- Syntactic inverse involution `( (i, j), ±1 ) ↦ ( (i, j), ∓1 )` on `TransvectionIdx`. -/
def TransvectionIdx.inv (s : TransvectionIdx) : TransvectionIdx :=
  (s.1, !s.2)

@[simp]
theorem TransvectionIdx.inv_inv (s : TransvectionIdx) : s.inv.inv = s := by
  rcases s with ⟨p, b⟩
  cases b <;> rfl

/-- Off-diagonal elementary matrix `I + a E_{i,j}` (`i ≠ j`) in `Matrix (Fin 3) (Fin 3) R`. -/
def elemMat (R : Type*) [CommRing R] (i j : Fin 3) (a : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun r c =>
    (if r = c then (1 : R) else 0) + (if r = i ∧ c = j then a else 0)

@[simp]
theorem elemMat_apply (R : Type*) [CommRing R] (i j : Fin 3) (a : R) (r c : Fin 3) :
    elemMat R i j a r c =
      (if r = c then (1 : R) else 0) + (if r = i ∧ c = j then a else 0) :=
  rfl

theorem elemMat_zero (R : Type*) [CommRing R] (i j : Fin 3) :
    elemMat R i j 0 = 1 := by
  ext r c
  simp [elemMat, Matrix.one_apply]

theorem elemMat_add (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a b : R) :
    elemMat R i j a * elemMat R i j b = elemMat R i j (a + b) := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases r <;> fin_cases c <;>
    simp [elemMat] <;> ring

theorem det_elemMat (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a : R) :
    (elemMat R i j a).det = 1 := by
  rw [Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [elemMat]

/-- Off-diagonal transvection `I + a E_{i,j}` (`i ≠ j`) as an element of `SL₃(R)`. -/
def elemSL3 (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a : R) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨elemMat R i j a, det_elemMat R i j hij a⟩

@[simp]
theorem coe_elemSL3 (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a : R) :
    ((elemSL3 R i j hij a : Matrix.SpecialLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) =
      elemMat R i j a :=
  rfl

theorem elemSL3_zero (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) :
    elemSL3 R i j hij 0 = 1 := by
  ext r c
  change elemMat R i j 0 r c = (1 : Matrix (Fin 3) (Fin 3) R) r c
  rw [elemMat_zero]

theorem elemSL3_add (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a b : R) :
    elemSL3 R i j hij a * elemSL3 R i j hij b = elemSL3 R i j hij (a + b) := by
  ext r c
  change (elemMat R i j a * elemMat R i j b) r c = elemMat R i j (a + b) r c
  rw [elemMat_add R i j hij a b]

theorem elemSL3_inv (R : Type*) [CommRing R] (i j : Fin 3) (hij : i ≠ j) (a : R) :
    (elemSL3 R i j hij a)⁻¹ = elemSL3 R i j hij (-a) := by
  apply mul_left_cancel (a := elemSL3 R i j hij a)
  rw [mul_inv_cancel, elemSL3_add, add_neg_cancel, elemSL3_zero]

/-- Signed unit transvection `I ± E_{i,j} ∈ SL₃(R)` indexed by `s : TransvectionIdx`. -/
def transvectionSL3 (R : Type*) [CommRing R] (s : TransvectionIdx) :
    Matrix.SpecialLinearGroup (Fin 3) R :=
  elemSL3 R s.1.1.1 s.1.1.2 s.1.2 (if s.2 then 1 else -1)

theorem transvectionSL3_inv (R : Type*) [CommRing R] (s : TransvectionIdx) :
    transvectionSL3 R s.inv = (transvectionSL3 R s)⁻¹ := by
  rcases s with ⟨⟨⟨i, j⟩, hij⟩, b⟩
  cases b <;> simp [TransvectionIdx.inv, transvectionSL3, elemSL3_inv]

theorem map_intCast_transvectionSL3 (R : Type*) [CommRing R] (s : TransvectionIdx) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom R) (transvectionSL3 ℤ s) =
      transvectionSL3 R s := by
  rcases s with ⟨⟨⟨i, j⟩, hij⟩, b⟩
  ext r c
  change (((transvectionSL3 ℤ (⟨(i, j), hij⟩, b) : Matrix.SpecialLinearGroup (Fin 3) ℤ) :
      Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom R)) r c =
    ((transvectionSL3 R (⟨(i, j), hij⟩, b) : Matrix.SpecialLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) r c
  cases b <;> simp [transvectionSL3, elemSL3, elemMat]

/-! ## 2. Row/Column Elimination and Full Generation of `SL₃(F)` and `SL₃(𝔽_p)` -/

section FieldGeneration

/-- Subgroup of `SL₃(R)` generated by all off-diagonal scalar transvections `I + a E_{i,j}`. -/
def elemSubgroup (R : Type*) [CommRing R] : Subgroup (Matrix.SpecialLinearGroup (Fin 3) R) :=
  Subgroup.closure { g | ∃ (i j : Fin 3) (hij : i ≠ j) (a : R), g = elemSL3 R i j hij a }

theorem elemSL3_mem_elemSubgroup (R : Type*) [CommRing R]
    (i j : Fin 3) (hij : i ≠ j) (a : R) :
    elemSL3 R i j hij a ∈ elemSubgroup R :=
  Subgroup.subset_closure ⟨i, j, hij, a, rfl⟩

theorem elemMat_mul_apply {R : Type*} [CommRing R]
    (i j : Fin 3) (hij : i ≠ j) (a : R) (M : Matrix (Fin 3) (Fin 3) R) (r c : Fin 3) :
    (elemMat R i j a * M) r c = M r c + (if r = i then a * M j c else 0) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases r <;>
    simp [elemMat] <;> ring

theorem mul_elemMat_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) (hij : i ≠ j) (a : R) (r c : Fin 3) :
    (M * elemMat R i j a) r c = M r c + (if c = j then M r i * a else 0) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases c <;>
    simp [elemMat] <;> ring

theorem elemSL3_mul_apply {R : Type*} [CommRing R]
    (i j : Fin 3) (hij : i ≠ j) (a : R)
    (M : Matrix.SpecialLinearGroup (Fin 3) R) (r c : Fin 3) :
    ((elemSL3 R i j hij a * M : Matrix.SpecialLinearGroup (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) r c =
      (M : Matrix (Fin 3) (Fin 3) R) r c +
        (if r = i then a * (M : Matrix (Fin 3) (Fin 3) R) j c else 0) := by
  change (elemMat R i j a * (M : Matrix (Fin 3) (Fin 3) R)) r c = _
  exact elemMat_mul_apply i j hij a _ r c

theorem mul_elemSL3_apply {R : Type*} [CommRing R]
    (M : Matrix.SpecialLinearGroup (Fin 3) R)
    (i j : Fin 3) (hij : i ≠ j) (a : R) (r c : Fin 3) :
    ((M * elemSL3 R i j hij a : Matrix.SpecialLinearGroup (Fin 3) R) :
        Matrix (Fin 3) (Fin 3) R) r c =
      (M : Matrix (Fin 3) (Fin 3) R) r c +
        (if c = j then (M : Matrix (Fin 3) (Fin 3) R) r i * a else 0) := by
  change ((M : Matrix (Fin 3) (Fin 3) R) * elemMat R i j a) r c = _
  exact mul_elemMat_apply _ i j hij a r c

/-- Over any field `F`, every `A ∈ SL₃(F)` is a product of off-diagonal transvections `I + a E_{i,j}`. -/
theorem mem_elemSubgroup_of_field {F : Type*} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 3) F) :
    A ∈ elemSubgroup F := by
  suffices hred : ∃ L ∈ elemSubgroup F, ∃ R ∈ elemSubgroup F, L * A * R = 1 by
    rcases hred with ⟨L, hL, R, hR, hLAR⟩
    have hA : A = L⁻¹ * R⁻¹ := by
      calc
        A = L⁻¹ * (L * A * R) * R⁻¹ := by group
        _ = L⁻¹ * 1 * R⁻¹ := by rw [hLAR]
        _ = L⁻¹ * R⁻¹ := by group
    rw [hA]
    exact mul_mem (inv_mem hL) (inv_mem hR)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  -- Step 1: achieve `(L₁ * A) 0 0 = 1`.
  have hstep1 : ∃ L₁ ∈ elemSubgroup F, ((L₁ * A : Matrix.SpecialLinearGroup (Fin 3) F) :
      Matrix (Fin 3) (Fin 3) F) 0 0 = 1 := by
    by_cases hA10 : (A : Matrix (Fin 3) (Fin 3) F) 1 0 ≠ 0
    · refine ⟨elemSL3 F 0 1 h01 ((1 - (A : Matrix (Fin 3) (Fin 3) F) 0 0) *
          ((A : Matrix (Fin 3) (Fin 3) F) 1 0)⁻¹),
        elemSL3_mem_elemSubgroup F 0 1 h01 _, ?_⟩
      rw [elemSL3_mul_apply]
      simp [mul_assoc, inv_mul_cancel₀ hA10]
    · rw [not_ne_iff] at hA10
      by_cases hA20 : (A : Matrix (Fin 3) (Fin 3) F) 2 0 ≠ 0
      · refine ⟨elemSL3 F 0 2 h02 ((1 - (A : Matrix (Fin 3) (Fin 3) F) 0 0) *
            ((A : Matrix (Fin 3) (Fin 3) F) 2 0)⁻¹),
          elemSL3_mem_elemSubgroup F 0 2 h02 _, ?_⟩
        rw [elemSL3_mul_apply]
        simp [mul_assoc, inv_mul_cancel₀ hA20]
      · rw [not_ne_iff] at hA20
        have hA00 : (A : Matrix (Fin 3) (Fin 3) F) 0 0 ≠ 0 := by
          intro hzero
          have hdet := A.prop
          rw [Matrix.det_fin_three, hzero, hA10, hA20] at hdet
          norm_num at hdet
        let P₁ := elemSL3 F 1 0 h10 (((A : Matrix (Fin 3) (Fin 3) F) 0 0)⁻¹)
        let B₁ := P₁ * A
        have hB1_10 : (B₁ : Matrix (Fin 3) (Fin 3) F) 1 0 = 1 := by
          dsimp only [B₁, P₁]
          rw [elemSL3_mul_apply]
          simp [hA10, inv_mul_cancel₀ hA00]
        let P₂ := elemSL3 F 0 1 h01 (1 - (B₁ : Matrix (Fin 3) (Fin 3) F) 0 0)
        refine ⟨P₂ * P₁, mul_mem (elemSL3_mem_elemSubgroup F 0 1 h01 _)
          (elemSL3_mem_elemSubgroup F 1 0 h10 _), ?_⟩
        have hmul : P₂ * P₁ * A = P₂ * B₁ := mul_assoc P₂ P₁ A
        rw [hmul]
        dsimp only [P₂]
        rw [elemSL3_mul_apply]
        simp [hB1_10]
  rcases hstep1 with ⟨L₁, hL₁, hB00⟩
  let B := L₁ * A
  have hB00' : (B : Matrix (Fin 3) (Fin 3) F) 0 0 = 1 := hB00
  -- Step 2: clear column 0 and row 0 off-diagonals while preserving `(0, 0) = 1`.
  let L₂a := elemSL3 F 1 0 h10 (-(B : Matrix (Fin 3) (Fin 3) F) 1 0)
  let L₂b := elemSL3 F 2 0 h20 (-(B : Matrix (Fin 3) (Fin 3) F) 2 0)
  have hL₂ : L₂b * L₂a ∈ elemSubgroup F :=
    mul_mem (elemSL3_mem_elemSubgroup F 2 0 h20 _) (elemSL3_mem_elemSubgroup F 1 0 h10 _)
  let B' := L₂b * (L₂a * B)
  have hB'_00 : (B' : Matrix (Fin 3) (Fin 3) F) 0 0 = 1 := by
    dsimp only [B', L₂b, L₂a]
    repeat rw [elemSL3_mul_apply]
    simp [hB00']
  have hB'_10 : (B' : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 := by
    dsimp only [B', L₂b, L₂a]
    repeat rw [elemSL3_mul_apply]
    simp [hB00']
  have hB'_20 : (B' : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 := by
    dsimp only [B', L₂b, L₂a]
    repeat rw [elemSL3_mul_apply]
    simp [hB00']
  let R₁a := elemSL3 F 0 1 h01 (-(B' : Matrix (Fin 3) (Fin 3) F) 0 1)
  let R₁b := elemSL3 F 0 2 h02 (-(B' : Matrix (Fin 3) (Fin 3) F) 0 2)
  have hR₁ : R₁a * R₁b ∈ elemSubgroup F :=
    mul_mem (elemSL3_mem_elemSubgroup F 0 1 h01 _) (elemSL3_mem_elemSubgroup F 0 2 h02 _)
  let C := (B' * R₁a) * R₁b
  have hC_col0 : ∀ r : Fin 3, (C : Matrix (Fin 3) (Fin 3) F) r 0 = if r = 0 then 1 else 0 := by
    intro r
    dsimp only [C, R₁b, R₁a]
    repeat rw [mul_elemSL3_apply]
    fin_cases r <;> simp [hB'_00, hB'_10, hB'_20]
  have hC_row0 : ∀ c : Fin 3, (C : Matrix (Fin 3) (Fin 3) F) 0 c = if c = 0 then 1 else 0 := by
    intro c
    dsimp only [C, R₁b, R₁a]
    repeat rw [mul_elemSL3_apply]
    fin_cases c <;> simp [hB'_00]
  -- Step 3: achieve `(L₃ * C) 1 1 = 1` using only indices `{1, 2}` so row 0 and col 0 stay fixed.
  have hstep3 : ∃ L₃ ∈ elemSubgroup F,
      (∀ c : Fin 3, ((L₃ * C : Matrix.SpecialLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) 0 c = if c = 0 then 1 else 0) ∧
      (∀ r : Fin 3, ((L₃ * C : Matrix.SpecialLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F) r 0 = if r = 0 then 1 else 0) ∧
      ((L₃ * C : Matrix.SpecialLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) 1 1 = 1 := by
    by_cases hC21 : (C : Matrix (Fin 3) (Fin 3) F) 2 1 ≠ 0
    · let L₃ := elemSL3 F 1 2 h12 ((1 - (C : Matrix (Fin 3) (Fin 3) F) 1 1) *
        ((C : Matrix (Fin 3) (Fin 3) F) 2 1)⁻¹)
      refine ⟨L₃, elemSL3_mem_elemSubgroup F 1 2 h12 _, ?_, ?_, ?_⟩
      · intro c
        dsimp only [L₃]; rw [elemSL3_mul_apply]; simpa using hC_row0 c
      · intro r
        dsimp only [L₃]; rw [elemSL3_mul_apply]
        fin_cases r <;> simp [hC_col0]
      · dsimp only [L₃]; rw [elemSL3_mul_apply]
        simp [mul_assoc, inv_mul_cancel₀ hC21]
    · rw [not_ne_iff] at hC21
      have hC11 : (C : Matrix (Fin 3) (Fin 3) F) 1 1 ≠ 0 := by
        intro hzero
        have hdet := C.prop
        rw [Matrix.det_fin_three] at hdet
        have h00 : (C : Matrix (Fin 3) (Fin 3) F) 0 0 = 1 := by simpa using hC_row0 0
        have h01z : (C : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 := by simpa using hC_row0 1
        have h02z : (C : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by simpa using hC_row0 2
        rw [h00, h01z, h02z, hzero, hC21] at hdet
        norm_num at hdet
      let Q₁ := elemSL3 F 2 1 h21 (((C : Matrix (Fin 3) (Fin 3) F) 1 1)⁻¹)
      let C₁ := Q₁ * C
      have hC₁_21 : (C₁ : Matrix (Fin 3) (Fin 3) F) 2 1 = 1 := by
        dsimp only [C₁, Q₁]; rw [elemSL3_mul_apply]
        simp [hC21, inv_mul_cancel₀ hC11]
      let Q₂ := elemSL3 F 1 2 h12 (1 - (C₁ : Matrix (Fin 3) (Fin 3) F) 1 1)
      refine ⟨Q₂ * Q₁, mul_mem (elemSL3_mem_elemSubgroup F 1 2 h12 _)
        (elemSL3_mem_elemSubgroup F 2 1 h21 _), ?_, ?_, ?_⟩
      · intro c
        have hm : Q₂ * Q₁ * C = Q₂ * (Q₁ * C) := mul_assoc Q₂ Q₁ C
        rw [hm]; dsimp only [Q₂, Q₁]
        repeat rw [elemSL3_mul_apply]
        simpa using hC_row0 c
      · intro r
        have hm : Q₂ * Q₁ * C = Q₂ * (Q₁ * C) := mul_assoc Q₂ Q₁ C
        rw [hm]; dsimp only [Q₂, Q₁]
        repeat rw [elemSL3_mul_apply]
        fin_cases r <;> simp [hC_col0]
      · have hm : Q₂ * Q₁ * C = Q₂ * C₁ := mul_assoc Q₂ Q₁ C
        rw [hm]; dsimp only [Q₂]
        rw [elemSL3_mul_apply]
        simp [hC₁_21]
  rcases hstep3 with ⟨L₃, hL₃, hD_row0, hD_col0, hD11⟩
  let D := L₃ * C
  have hD_row0' : ∀ c : Fin 3, (D : Matrix (Fin 3) (Fin 3) F) 0 c = if c = 0 then 1 else 0 :=
    hD_row0
  have hD_col0' : ∀ r : Fin 3, (D : Matrix (Fin 3) (Fin 3) F) r 0 = if r = 0 then 1 else 0 :=
    hD_col0
  have hD11' : (D : Matrix (Fin 3) (Fin 3) F) 1 1 = 1 := hD11
  -- Step 4: clear `(2, 1)` and `(1, 2)` and conclude `E = 1` from `det E = 1`.
  let L₄ := elemSL3 F 2 1 h21 (-(D : Matrix (Fin 3) (Fin 3) F) 2 1)
  let R₂ := elemSL3 F 1 2 h12 (-(D : Matrix (Fin 3) (Fin 3) F) 1 2)
  let E := (L₄ * D) * R₂
  have hE_eq_one : E = 1 := by
    have hE00 : (E : Matrix (Fin 3) (Fin 3) F) 0 0 = 1 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simpa using hD_row0' 0
    have hE01 : (E : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simpa using hD_row0' 1
    have hE02 : (E : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      have h01z : (D : Matrix (Fin 3) (Fin 3) F) 0 1 = 0 := by simpa using hD_row0' 1
      have h02z : (D : Matrix (Fin 3) (Fin 3) F) 0 2 = 0 := by simpa using hD_row0' 2
      simp [h01z, h02z]
    have hE10 : (E : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simpa using hD_col0' 1
    have hE20 : (E : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      have h10z : (D : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 := by simpa using hD_col0' 1
      have h20z : (D : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 := by simpa using hD_col0' 2
      simp [h10z, h20z]
    have hE11 : (E : Matrix (Fin 3) (Fin 3) F) 1 1 = 1 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simpa using hD11'
    have hE21 : (E : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simp [hD11']
    have hE12 : (E : Matrix (Fin 3) (Fin 3) F) 1 2 = 0 := by
      dsimp only [E, L₄, R₂]
      repeat rw [mul_elemSL3_apply]
      repeat rw [elemSL3_mul_apply]
      simp [hD11']
    have hE22 : (E : Matrix (Fin 3) (Fin 3) F) 2 2 = 1 := by
      have hdet := E.prop
      rw [Matrix.det_fin_three, hE00, hE01, hE02, hE10, hE11, hE12, hE20, hE21] at hdet
      simpa using hdet
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [hE00, hE01, hE02, hE10, hE11, hE12, hE20, hE21, hE22]
  refine ⟨L₄ * L₃ * (L₂b * L₂a) * L₁,
    mul_mem (mul_mem (mul_mem (elemSL3_mem_elemSubgroup F 2 1 h21 _) hL₃) hL₂) hL₁,
    (R₁a * R₁b) * R₂, mul_mem hR₁ (elemSL3_mem_elemSubgroup F 1 2 h12 _), ?_⟩
  have hassoc : (L₄ * L₃ * (L₂b * L₂a) * L₁) * A * ((R₁a * R₁b) * R₂) = E := by
    dsimp [E, D, C, B', B]
    group
  rw [hassoc, hE_eq_one]

/-- Over `ZMod p` (`p` prime), the 12 unit transvections `transvectionSL3 (ZMod p) s` generate
`SL₃(ZMod p)`. -/
theorem sl3_top_eq_closure_transvections (p : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (transvectionSL3 (ZMod p))) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hsub : elemSubgroup (ZMod p) ≤ Subgroup.closure (Set.range (transvectionSL3 (ZMod p))) := by
    rw [elemSubgroup, Subgroup.closure_le]
    rintro g ⟨i, j, hij, a, rfl⟩
    have hnat : ∀ n : ℕ,
        elemSL3 (ZMod p) i j hij (n : ZMod p) ∈
          Subgroup.closure (Set.range (transvectionSL3 (ZMod p))) := by
      intro n
      induction n with
      | zero =>
        rw [Nat.cast_zero, elemSL3_zero]
        exact one_mem _
      | succ m ih =>
        rw [Nat.cast_succ, ← elemSL3_add]
        refine mul_mem ih ?_
        exact Subgroup.subset_closure ⟨(⟨(i, j), hij⟩, true), rfl⟩
    have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    rw [← ha]
    exact hnat a.val
  exact hsub (mem_elemSubgroup_of_field A)

end FieldGeneration

/-! ## 3. Unitriangular Injection and Strictly Increasing Prime-Indexed `SL₃(𝔽_p)` Family -/

/-- Upper unitriangular embedding `(Fin 3 → R) ↪ SL₃(R)` proving `|R|^3 ≤ |SL₃(R)|`. -/
def unitriangularEmb (R : Type*) [CommRing R] :
    (Fin 3 → R) ↪ Matrix.SpecialLinearGroup (Fin 3) R where
  toFun v :=
    (elemSL3 R 0 1 (by decide) (v 0) *
      elemSL3 R 1 2 (by decide) (v 1)) *
      elemSL3 R 0 2 (by decide) (v 2)
  inj' u v huv := by
    have h01 := congrFun (congrFun (congrArg Subtype.val huv) 0) 1
    have h12 := congrFun (congrFun (congrArg Subtype.val huv) 1) 2
    have h02 := congrFun (congrFun (congrArg Subtype.val huv) 0) 2
    simp only [mul_elemSL3_apply, coe_elemSL3, elemMat_apply] at h01 h12 h02
    norm_num at h01 h12 h02
    have h2 : u 2 = v 2 := by
      rw [h01, h12] at h02
      exact add_left_cancel h02
    ext k
    fin_cases k
    · exact h01
    · exact h12
    · exact h2

theorem pow_three_le_card_sl3 (p : ℕ) [NeZero p] :
    p ^ 3 ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) := by
  calc
    p ^ 3 = Fintype.card (Fin 3 → ZMod p) := by simp [ZMod.card]
    _ ≤ Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) :=
      Fintype.card_le_of_injective _ (unitriangularEmb (ZMod p)).injective

theorem card_sl3_le_pow_nine (p : ℕ) [NeZero p] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p)) ≤ p ^ 9 := by
  calc
    Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod p))
      ≤ Fintype.card (Matrix (Fin 3) (Fin 3) (ZMod p)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card (Fin 3 × Fin 3 → ZMod p) :=
        Fintype.card_congr (Equiv.curry (Fin 3) (Fin 3) (ZMod p)).symm
    _ = p ^ 9 := by simp [ZMod.card]

/-- Recursive sequence of primes `p_0 = 5 < p_1 < p_2 < ⋯` with `p_{j+1} ≥ p_j^9 + 2`,
guaranteeing `|SL₃(𝔽_{p_j})| ≤ p_j^9 < p_{j+1}^3 ≤ |SL₃(𝔽_{p_{j+1}})|`. -/
noncomputable def primeSeq : ℕ → ℕ
  | 0 => 5
  | j + 1 => Classical.choose (Nat.exists_infinite_primes ((primeSeq j) ^ 9 + 2))

theorem primeSeq_prime (j : ℕ) : (primeSeq j).Prime := by
  cases j with
  | zero => decide
  | succ k =>
    exact (Classical.choose_spec (Nat.exists_infinite_primes ((primeSeq k) ^ 9 + 2))).2

theorem five_le_primeSeq (j : ℕ) : 5 ≤ primeSeq j := by
  induction j with
  | zero => decide
  | succ k ih =>
    have hspec := (Classical.choose_spec (Nat.exists_infinite_primes ((primeSeq k) ^ 9 + 2))).1
    have hpow : 5 ≤ (primeSeq k) ^ 9 + 2 := by
      have h1 : 5 ^ 1 ≤ (primeSeq k) ^ 9 :=
        le_trans (by decide : 5 ^ 1 ≤ 5 ^ 9) (Nat.pow_le_pow_left ih 9)
      omega
    exact le_trans hpow hspec

instance instFactPrimeSeq (j : ℕ) : Fact (primeSeq j).Prime :=
  ⟨primeSeq_prime j⟩

theorem strictMono_card_sl3_primeSeq :
    StrictMono (fun j : ℕ =>
      Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod (primeSeq j)))) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have hupper : Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod (primeSeq j))) ≤
      (primeSeq j) ^ 9 :=
    card_sl3_le_pow_nine (primeSeq j)
  have hlower : (primeSeq (j + 1)) ^ 3 ≤
      Fintype.card (Matrix.SpecialLinearGroup (Fin 3) (ZMod (primeSeq (j + 1)))) :=
    pow_three_le_card_sl3 (primeSeq (j + 1))
  have hcub : primeSeq (j + 1) ≤ (primeSeq (j + 1)) ^ 3 := by
    simpa only [pow_one] using
      Nat.pow_le_pow_right (by have := five_le_primeSeq (j + 1); omega) (by decide : 1 ≤ 3)
  have hstep : (primeSeq j) ^ 9 < primeSeq (j + 1) := by
    have hspec := (Classical.choose_spec (Nat.exists_infinite_primes ((primeSeq j) ^ 9 + 2))).1
    change (primeSeq j) ^ 9 <
      Classical.choose (Nat.exists_infinite_primes ((primeSeq j) ^ 9 + 2))
    omega
  exact lt_of_le_of_lt hupper (lt_of_lt_of_le hstep (le_trans hcub hlower))

end TruthMines.Results.TwoSidedNLTM
