module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Core Definitions for the 12-Point Disconnected Realization Space

Rank-3 chirotopes, realization sets and quotient spaces (`RealizationSpace`,
`PosRealizationSpace`, `RelabelingQuotient`), explicit integer realizations `matX1`, `matX2`,
chirotope `chi12`, the 13 lines / 16 zero brackets, parameterized vectors `paramVec`, and the
`GL(3, ℝ)`-invariant parameter map `paramMap` and separating function `sepOnSpace`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace TruthMines.Results.DisconnectedRealizationSpace

/-- Rank-3 chirotope on `Fin n` valued in `ℤ` (taking values in `{-1, 0, 1}` for realizable
configurations). -/
abbrev Chirotope (n : ℕ) : Type := Fin n → Fin n → Fin n → ℤ

/-- The `j`-th column of a `3 × n` matrix. -/
def col {n : ℕ} {R : Type*} (X : Matrix (Fin 3) (Fin n) R) (j : Fin n) : Fin 3 → R :=
  fun r ↦ X r j

/-- Explicit `3 × 3` determinant of three vectors in `R^3`. -/
def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Standard cross product on `R^3`. -/
def cross3 {R : Type*} [CommRing R] (u v : Fin 3 → R) : Fin 3 → R
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Bracket `[i, j, k]_X = det(x_i, x_j, x_k)` defined directly through Mathlib's `Matrix.det`. -/
def bracket {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin n) : ℝ :=
  (X.submatrix id ![i, j, k]).det

/-- Sign of a real number valued in `{-1, 0, 1} ⊆ ℤ`. -/
noncomputable def realSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Computable sign of an integer valued in `{-1, 0, 1} ⊆ ℤ`. -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Chirotope of a real `3 × n` configuration matrix `X`. -/
noncomputable def matrixChirotope {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) : Chirotope n :=
  fun i j k ↦ realSign (bracket X i j k)

/-! ### Determinant and cross-product identities -/

lemma bracket_eq_det3 {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (i j k : Fin n) :
    bracket X i j k = det3 (col X i) (col X j) (col X k) := by
  unfold bracket det3 col
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma submatrix_mul_cols {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin n) ℝ)
    (idx : Fin 3 → Fin n) :
    (A * X).submatrix id idx = A * X.submatrix id idx := by
  ext r c
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

lemma bracket_mul_left {n : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin n) ℝ)
    (i j k : Fin n) :
    bracket (A * X) i j k = A.det * bracket X i j k := by
  unfold bracket
  rw [submatrix_mul_cols, Matrix.det_mul]

lemma bracket_submatrix_perm {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (π : Equiv.Perm (Fin n))
    (i j k : Fin n) :
    bracket (X.submatrix id π) i j k = bracket X (π i) (π j) (π k) := by
  unfold bracket
  congr 1
  ext r c
  fin_cases c <;> rfl

lemma det3_alternating_swap12 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 v u w = -det3 u v w := by
  unfold det3; ring

lemma det3_alternating_swap23 {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    det3 u w v = -det3 u v w := by
  unfold det3; ring

lemma det3_self_left {R : Type*} [CommRing R] (u w : Fin 3 → R) :
    det3 u u w = 0 := by
  unfold det3; ring

lemma det3_self_right {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v v = 0 := by
  unfold det3; ring

lemma det3_self_outer {R : Type*} [CommRing R] (u v : Fin 3 → R) :
    det3 u v u = 0 := by
  unfold det3; ring

lemma realSign_intCast (z : ℤ) : realSign (z : ℝ) = intSign z := by
  unfold realSign intSign
  by_cases hpos : 0 < z
  · have hposR : (0 : ℝ) < (z : ℝ) := Int.cast_pos.mpr hpos
    simp only [hpos, hposR, ↓reduceIte]
  · have hposR : ¬ (0 : ℝ) < (z : ℝ) := fun h ↦ hpos (Int.cast_pos.mp h)
    simp only [hpos, hposR, ↓reduceIte]
    by_cases hneg : z < 0
    · have hnegR : (z : ℝ) < 0 := Int.cast_lt_zero.mpr hneg
      simp only [hneg, hnegR, ↓reduceIte]
    · have hnegR : ¬ (z : ℝ) < 0 := fun h ↦ hneg (Int.cast_lt_zero.mp h)
      simp only [hneg, hnegR, ↓reduceIte]

lemma intSign_neg (z : ℤ) : intSign (-z) = -intSign z := by
  unfold intSign
  omega

lemma realSign_eq_zero_iff {x : ℝ} : realSign x = 0 ↔ x = 0 := by
  unfold realSign
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ by linarith⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩

lemma matrixChirotope_relabel {n : ℕ} (X : Matrix (Fin 3) (Fin n) ℝ) (π : Equiv.Perm (Fin n))
    (i j k : Fin n) :
    matrixChirotope (X.submatrix id π) i j k = matrixChirotope X (π i) (π j) (π k) := by
  unfold matrixChirotope
  rw [bracket_submatrix_perm]

/-! ### Realization sets, Tsukamoto's `GL(3, ℝ)` quotient space, and relabeling quotient -/

/-- Unquotiented realization set `{X ∈ ℝ^{3×n} : χ_X = ±χ}`. -/
def RealizationSet {n : ℕ} (χ : Chirotope n) : Set (Matrix (Fin 3) (Fin n) ℝ) :=
  {X | matrixChirotope X = χ ∨ matrixChirotope X = -χ}

/-- Unquotiented positive realization set `{X ∈ ℝ^{3×n} : χ_X = χ}`. -/
def PosRealizationSet {n : ℕ} (χ : Chirotope n) : Set (Matrix (Fin 3) (Fin n) ℝ) :=
  {X | matrixChirotope X = χ}

/-- `GL(3, ℝ)`-equivalence on `RealizationSet χ`. -/
def glSetoid {n : ℕ} (χ : Chirotope n) : Setoid (RealizationSet χ) where
  r X Y := ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧ A * X.1 = Y.1
  iseqv :=
    { refl := fun X ↦ ⟨1, by simp, Matrix.one_mul _⟩
      symm := by
        rintro X Y ⟨A, hA, hAX⟩
        have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
        have hinv_det : A⁻¹.det ≠ 0 := by
          intro h0
          have h1 : (A * A⁻¹).det = 1 := by rw [Matrix.mul_nonsing_inv A hu, Matrix.det_one]
          rw [Matrix.det_mul, h0, mul_zero] at h1
          exact zero_ne_one h1
        refine ⟨A⁻¹, hinv_det, ?_⟩
        rw [← hAX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
      trans := by
        rintro X Y Z ⟨A, hA, hAX⟩ ⟨B, hB, hBY⟩
        refine ⟨B * A, ?_, ?_⟩
        · rw [Matrix.det_mul]; exact mul_ne_zero hB hA
        · rw [Matrix.mul_assoc, hAX, hBY] }

/-- Tsukamoto's realization space `R(χ) = {X ∈ ℝ^{3×n} : χ_X = ±χ} / GL(3, ℝ)`, equipped with
Mathlib's canonical quotient topology. -/
abbrev RealizationSpace {n : ℕ} (χ : Chirotope n) : Type :=
  Quotient (glSetoid χ)

/-- `GL⁺(3, ℝ)`-equivalence on `PosRealizationSet χ`. -/
def glPosSetoid {n : ℕ} (χ : Chirotope n) : Setoid (PosRealizationSet χ) where
  r X Y := ∃ A : Matrix (Fin 3) (Fin 3) ℝ, 0 < A.det ∧ A * X.1 = Y.1
  iseqv :=
    { refl := fun X ↦ ⟨1, by simp, Matrix.one_mul _⟩
      symm := by
        rintro X Y ⟨A, hA, hAX⟩
        have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.ne'
        have hinv_det : 0 < A⁻¹.det := by
          have h1 : A.det * A⁻¹.det = 1 := by
            rw [← Matrix.det_mul, Matrix.mul_nonsing_inv A hu, Matrix.det_one]
          nlinarith
        refine ⟨A⁻¹, hinv_det, ?_⟩
        rw [← hAX, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.one_mul]
      trans := by
        rintro X Y Z ⟨A, hA, hAX⟩ ⟨B, hB, hBY⟩
        refine ⟨B * A, ?_, ?_⟩
        · rw [Matrix.det_mul]; exact mul_pos hB hA
        · rw [Matrix.mul_assoc, hAX, hBY] }

/-- Positive quotient realization space `R⁺(χ) = {X ∈ ℝ^{3×n} : χ_X = χ} / GL⁺(3, ℝ)`, equipped
with Mathlib's canonical quotient topology. -/
abbrev PosRealizationSpace {n : ℕ} (χ : Chirotope n) : Type :=
  Quotient (glPosSetoid χ)

/-- A signed automorphism `(π, ε)` of a rank-3 chirotope `χ` is a permutation `π` of `Fin n` and a
global sign `ε ∈ {1, -1}` satisfying `χ (π i) (π j) (π k) = ε * χ i j k` for all `i, j, k`. -/
def IsSignedAutomorphism {n : ℕ} (χ : Chirotope n) (π : Equiv.Perm (Fin n)) (ε : ℤ) : Prop :=
  (ε = 1 ∨ ε = -1) ∧ ∀ i j k : Fin n, χ (π i) (π j) (π k) = ε * χ i j k

lemma relabel_mem_realizationSet {n : ℕ} {χ : Chirotope n} {π : Equiv.Perm (Fin n)} {ε : ℤ}
    (haut : IsSignedAutomorphism χ π ε) {X : Matrix (Fin 3) (Fin n) ℝ}
    (hX : X ∈ RealizationSet χ) :
    X.submatrix id π ∈ RealizationSet χ := by
  rcases haut with ⟨hε, hpres⟩
  rcases hX with hpos | hneg
  · rcases hε with rfl | rfl
    · left; funext i j k
      rw [matrixChirotope_relabel, hpos, hpres, one_mul]
    · right; funext i j k
      rw [matrixChirotope_relabel, hpos, hpres]
      change (-1 : ℤ) * χ i j k = -(χ i j k); ring
  · rcases hε with rfl | rfl
    · right; funext i j k
      rw [matrixChirotope_relabel, hneg]
      change -(χ (π i) (π j) (π k)) = -(χ i j k)
      rw [hpres, one_mul]
    · left; funext i j k
      rw [matrixChirotope_relabel, hneg]
      change -(χ (π i) (π j) (π k)) = χ i j k
      rw [hpres]; ring

/-- Action of a signed automorphism `(π, ε)` on `RealizationSpace χ` by column permutation. -/
def relabelRealizationSpace {n : ℕ} {χ : Chirotope n} (π : Equiv.Perm (Fin n)) (ε : ℤ)
    (haut : IsSignedAutomorphism χ π ε) : RealizationSpace χ → RealizationSpace χ :=
  Quotient.lift
    (fun X ↦ Quotient.mk (glSetoid χ) ⟨X.1.submatrix id π, relabel_mem_realizationSet haut X.2⟩)
    (by
      intro X Y h
      rcases h with ⟨A, hA, hAX⟩
      apply Quotient.sound
      change ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.det ≠ 0 ∧ B * (X.1.submatrix id π) = Y.1.submatrix id π
      refine ⟨A, hA, ?_⟩
      ext r c
      have := congrFun (congrFun hAX r) (π c)
      simpa [Matrix.submatrix_apply, Matrix.mul_apply] using this)

lemma isSignedAutomorphism_one {n : ℕ} (χ : Chirotope n) :
    IsSignedAutomorphism χ (1 : Equiv.Perm (Fin n)) 1 :=
  ⟨Or.inl rfl, fun i j k ↦ by simp only [Equiv.Perm.coe_one, id_eq, one_mul]⟩

lemma isSignedAutomorphism_inv {n : ℕ} {χ : Chirotope n} {π : Equiv.Perm (Fin n)} {ε : ℤ}
    (haut : IsSignedAutomorphism χ π ε) :
    IsSignedAutomorphism χ π⁻¹ ε := by
  rcases haut with ⟨hε, hpres⟩
  refine ⟨hε, fun i j k ↦ ?_⟩
  have h := hpres (π⁻¹ i) (π⁻¹ j) (π⁻¹ k)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h ⊢
  rcases hε with rfl | rfl
  · linarith
  · linarith

lemma isSignedAutomorphism_mul {n : ℕ} {χ : Chirotope n}
    {π₁ π₂ : Equiv.Perm (Fin n)} {ε₁ ε₂ : ℤ}
    (h₁ : IsSignedAutomorphism χ π₁ ε₁) (h₂ : IsSignedAutomorphism χ π₂ ε₂) :
    IsSignedAutomorphism χ (π₁ * π₂) (ε₁ * ε₂) := by
  rcases h₁ with ⟨hε₁, hp₁⟩
  rcases h₂ with ⟨hε₂, hp₂⟩
  refine ⟨?_, fun i j k ↦ ?_⟩
  · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
  · change χ (π₁ (π₂ i)) (π₁ (π₂ j)) (π₁ (π₂ k)) = (ε₁ * ε₂) * χ i j k
    rw [hp₁, hp₂, mul_assoc]

/-- Relabeling equivalence on `RealizationSpace χ` identifying orbits under the signed automorphism
group of `χ`. -/
def relabelOrbitSetoid {n : ℕ} (χ : Chirotope n) : Setoid (RealizationSpace χ) where
  r x y := ∃ (π : Equiv.Perm (Fin n)) (ε : ℤ) (h : IsSignedAutomorphism χ π ε),
    relabelRealizationSpace π ε h x = y
  iseqv :=
    { refl := fun x ↦ by
        refine ⟨1, 1, isSignedAutomorphism_one χ, ?_⟩
        refine Quotient.inductionOn x fun X ↦ ?_
        apply Quotient.sound
        change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧ A * (X.1.submatrix id (1 : Equiv.Perm (Fin n))) = X.1
        exact ⟨1, by simp, by rw [Matrix.one_mul]; ext r c; simp [Matrix.submatrix_apply]⟩
      symm := by
        rintro x y ⟨π, ε, h, rfl⟩
        refine ⟨π⁻¹, ε, isSignedAutomorphism_inv h, ?_⟩
        refine Quotient.inductionOn x fun X ↦ ?_
        apply Quotient.sound
        change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
          A * ((X.1.submatrix id π).submatrix id (⇑(π⁻¹))) = X.1
        refine ⟨1, by simp, ?_⟩
        rw [Matrix.one_mul]
        ext r c
        simp [Matrix.submatrix_apply]
      trans := by
        rintro x y z ⟨π₁, ε₁, h₁, rfl⟩ ⟨π₂, ε₂, h₂, rfl⟩
        refine ⟨π₁ * π₂, ε₁ * ε₂, isSignedAutomorphism_mul h₁ h₂, ?_⟩
        refine Quotient.inductionOn x fun X ↦ ?_
        apply Quotient.sound
        change ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.det ≠ 0 ∧
          A * (X.1.submatrix id (π₁ * π₂)) = (X.1.submatrix id π₁).submatrix id π₂
        refine ⟨1, by simp, ?_⟩
        rw [Matrix.one_mul]
        ext r c
        simp [Matrix.submatrix_apply] }

/-- Quotient of `RealizationSpace χ` by the signed relabeling automorphism group of `χ`, equipped
with Mathlib's canonical quotient topology. -/
abbrev RelabelingQuotient {n : ℕ} (χ : Chirotope n) : Type :=
  Quotient (relabelOrbitSetoid χ)

/-- Integer columns of `X1` from `experiments/smallest-disconnected-realization-space/verify.py`. -/
def colX1Int : Fin 12 → Fin 3 → ℤ
  | ⟨0, _⟩  => ![1, 0, 0]
  | ⟨1, _⟩  => ![0, 1, 0]
  | ⟨2, _⟩  => ![0, 0, 1]
  | ⟨3, _⟩  => ![1, 1, 1]
  | ⟨4, _⟩  => ![1, -1, 0]
  | ⟨5, _⟩  => ![2, 3, 0]
  | ⟨6, _⟩  => ![1, 0, 1]
  | ⟨7, _⟩  => ![-1, 1, 1]
  | ⟨8, _⟩  => ![0, -1, -2]
  | ⟨9, _⟩  => ![-1, -1, -4]
  | ⟨10, _⟩ => ![3, 7, 5]
  | ⟨11, _⟩ => ![10, 13, 16]

/-- Integer columns of `X2` from `experiments/smallest-disconnected-realization-space/verify.py`. -/
def colX2Int : Fin 12 → Fin 3 → ℤ
  | ⟨0, _⟩  => ![1, 0, 0]
  | ⟨1, _⟩  => ![0, 1, 0]
  | ⟨2, _⟩  => ![0, 0, 1]
  | ⟨3, _⟩  => ![1, 1, 1]
  | ⟨4, _⟩  => ![1, -1, 0]
  | ⟨5, _⟩  => ![2, 5, 0]
  | ⟨6, _⟩  => ![1, 0, 1]
  | ⟨7, _⟩  => ![-1, 1, 1]
  | ⟨8, _⟩  => ![0, -1, -2]
  | ⟨9, _⟩  => ![-1, -1, -4]
  | ⟨10, _⟩ => ![3, 11, 7]
  | ⟨11, _⟩ => ![14, 23, 32]

/-- Real `3 × 12` realization matrix `X1`. -/
def matX1 : Matrix (Fin 3) (Fin 12) ℝ :=
  Matrix.of fun r c ↦ (colX1Int c r : ℝ)

/-- Real `3 × 12` realization matrix `X2`. -/
def matX2 : Matrix (Fin 3) (Fin 12) ℝ :=
  Matrix.of fun r c ↦ (colX2Int c r : ℝ)

/-- Computable 12-point rank-3 chirotope `chi12` defined directly from the integer brackets of `X1`. -/
def chi12 : Chirotope 12 :=
  fun i j k ↦ intSign (det3 (colX1Int i) (colX1Int j) (colX1Int k))

/-- Computable chirotope of `X2` over `ℤ`. -/
def chiX2Int : Chirotope 12 :=
  fun i j k ↦ intSign (det3 (colX2Int i) (colX2Int j) (colX2Int k))

/-! ### Exact bridge from `Matrix.det` brackets on `matX1`, `matX2` to `chi12` -/

private lemma det3_intCast (u v w : Fin 3 → ℤ) :
    det3 (fun r ↦ (u r : ℝ)) (fun r ↦ (v r : ℝ)) (fun r ↦ (w r : ℝ)) = ((det3 u v w : ℤ) : ℝ) := by
  unfold det3
  push_cast
  ring

lemma matrixChirotope_matX1 : matrixChirotope matX1 = chi12 := by
  funext i j k
  unfold matrixChirotope chi12
  rw [bracket_eq_det3]
  have hcol : ∀ c : Fin 12, col matX1 c = fun r ↦ (colX1Int c r : ℝ) := fun _ ↦ rfl
  rw [hcol, hcol, hcol, det3_intCast, realSign_intCast]

lemma matrixChirotope_matX2_eq_int : matrixChirotope matX2 = chiX2Int := by
  funext i j k
  unfold matrixChirotope chiX2Int
  rw [bracket_eq_det3]
  have hcol : ∀ c : Fin 12, col matX2 c = fun r ↦ (colX2Int c r : ℝ) := fun _ ↦ rfl
  rw [hcol, hcol, hcol, det3_intCast, realSign_intCast]

/-! ### Kernel verification of all 220 unordered (and all `12^3` ordered) brackets -/

private lemma chirotope_eq_of_strict_lt {f g : Fin 12 → Fin 3 → ℤ}
    (hlt : ∀ i j k : Fin 12, i < j → j < k →
      intSign (det3 (f i) (f j) (f k)) = intSign (det3 (g i) (g j) (g k))) :
    ∀ i j k : Fin 12,
      intSign (det3 (f i) (f j) (f k)) = intSign (det3 (g i) (g j) (g k)) := by
  -- Reduce any ordered triple `(i, j, k)` to either a duplicate (det = 0) or a strictly increasing triple.
  have hstep1 : ∀ a b c : Fin 12, a < b → a ≠ c → b ≠ c →
      intSign (det3 (f a) (f b) (f c)) = intSign (det3 (g a) (g b) (g c)) := by
    intro a b c hab hac hbc
    rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
    · exact hlt a b c hab hbc_lt
    · rw [det3_alternating_swap23 (f a) (f c) (f b), det3_alternating_swap23 (g a) (g c) (g b),
        intSign_neg, intSign_neg]
      congr 1
      rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · exact hlt a c b hac_lt hcb_lt
      · rw [det3_alternating_swap12 (f c) (f a) (f b), det3_alternating_swap12 (g c) (g a) (g b),
          intSign_neg, intSign_neg]
        congr 1
        exact hlt c a b hca_lt hab
  intro i j k
  by_cases hij : i = j
  · subst hij; rw [det3_self_left, det3_self_left]
  · by_cases hik : i = k
    · subst hik; rw [det3_self_outer, det3_self_outer]
    · by_cases hjk : j = k
      · subst hjk; rw [det3_self_right, det3_self_right]
      · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
        · exact hstep1 i j k hij_lt hik hjk
        · rw [det3_alternating_swap12 (f j) (f i) (f k), det3_alternating_swap12 (g j) (g i) (g k),
            intSign_neg, intSign_neg]
          congr 1
          exact hstep1 j i k hji_lt hjk hik

private lemma chiX2_eq_chi12_strict :
    ∀ i j k : Fin 12, i < j → j < k →
      intSign (det3 (colX2Int i) (colX2Int j) (colX2Int k)) =
      intSign (det3 (colX1Int i) (colX1Int j) (colX1Int k)) := by
  decide

/-- All `12^3` brackets of `matX2` and `matX1` have identical signs, so `matX2` realizes `chi12`. -/
lemma chiX2Int_eq_chi12 : chiX2Int = chi12 := by
  funext i j k
  exact chirotope_eq_of_strict_lt chiX2_eq_chi12_strict i j k

theorem matrixChirotope_matX2 : matrixChirotope matX2 = chi12 := by
  rw [matrixChirotope_matX2_eq_int, chiX2Int_eq_chi12]

lemma matX1_mem_posRealizationSet : matX1 ∈ PosRealizationSet chi12 :=
  matrixChirotope_matX1

lemma matX2_mem_posRealizationSet : matX2 ∈ PosRealizationSet chi12 :=
  matrixChirotope_matX2

lemma matX1_mem_realizationSet : matX1 ∈ RealizationSet chi12 :=
  Or.inl matrixChirotope_matX1

lemma matX2_mem_realizationSet : matX2 ∈ RealizationSet chi12 :=
  Or.inl matrixChirotope_matX2

/-! ### The 13 lines and exact 16 zero brackets of `chi12` -/

/-- The 13 lines of size `≥ 3` of `chi12` (0-indexed from `README.md` / `verify.py`). -/
def lines13 : Finset (Finset (Fin 12)) :=
  { {0, 1, 4, 5}, {0, 2, 6}, {0, 3, 7}, {1, 2, 8}, {1, 3, 6},
    {2, 3, 9}, {2, 4, 7}, {3, 4, 10}, {3, 8, 11}, {4, 8, 9},
    {5, 8, 10}, {5, 9, 11}, {6, 7, 8} }

/-- All 3-element subsets contained in one of the 13 lines. -/
def lineTriples : Finset (Finset (Fin 12)) :=
  lines13.biUnion (fun L ↦ L.powersetCard 3)

/-- Parametric vectors `P_1..P_12(s, t)` (0-indexed `0..11`) from `README.md` / `verify.py`. -/
def paramVec : Fin 12 → ℝ → ℝ → (Fin 3 → ℝ)
  | ⟨0, _⟩,  _, _ => ![1, 0, 0]
  | ⟨1, _⟩,  _, _ => ![0, 1, 0]
  | ⟨2, _⟩,  _, _ => ![0, 0, 1]
  | ⟨3, _⟩,  _, _ => ![1, 1, 1]
  | ⟨4, _⟩,  s, _ => ![1, s, 0]
  | ⟨5, _⟩,  _, t => ![1, t, 0]
  | ⟨6, _⟩,  _, _ => ![1, 0, 1]
  | ⟨7, _⟩,  s, _ => ![-1, -s, -s]
  | ⟨8, _⟩,  s, _ => ![0, s, s - 1]
  | ⟨9, _⟩,  s, _ => ![s, s, -(s - 1) ^ 2]
  | ⟨10, _⟩, s, t => ![s ^ 2 - s + 1, s ^ 2 * t + s ^ 2 - 2 * s * t + t, (s - 1) * (s - t)]
  | ⟨11, _⟩, s, t =>
      ![-s * (s - 1) * (s - t),
        -s * (s ^ 2 * t - 2 * s * t + 2 * t - 1),
        -(s - 1) ^ 2 * (s * t - t + 1)]

/-- The separating polynomial `g(s, t) = s * t - s + 1`. -/
def sepPoly (p : ℝ × ℝ) : ℝ := p.1 * p.2 - p.1 + 1

lemma bracket_ne_zero_of_chi12_ne_zero {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {i j k : Fin 12} (h : chi12 i j k ≠ 0) :
    bracket X i j k ≠ 0 := by
  intro h0
  have hs : realSign (bracket X i j k) = 0 := realSign_eq_zero_iff.mpr h0
  rcases hX with hpos | hneg
  · have hEq : realSign (bracket X i j k) = chi12 i j k := congrFun (congrFun (congrFun hpos i) j) k
    exact h (hEq.symm.trans hs)
  · have hEq : realSign (bracket X i j k) = -chi12 i j k := congrFun (congrFun (congrFun hneg i) j) k
    have : -chi12 i j k = 0 := hEq.symm.trans hs
    exact h (neg_eq_zero.mp this)

/-! ### Explicit projective frame normalization `normMatrix X` (`N_X`) -/

/-- Explicit projective frame-normalizing `3 × 3` matrix `N_X` sending `x_1, x_2, x_3` to positive
multiples of `e_1, e_2, e_3` and `x_4` to `(1, 1, 1)`. -/
noncomputable def normMatrix (X : Matrix (Fin 3) (Fin 12) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | ⟨0, _⟩ => (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) c
    | ⟨1, _⟩ => (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) c
    | ⟨2, _⟩ => (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) c

/-- Normalized configuration `N_X * X`. -/
noncomputable def normRealization (X : Matrix (Fin 3) (Fin 12) ℝ) : Matrix (Fin 3) (Fin 12) ℝ :=
  normMatrix X * X

lemma normRealization_row0 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 0 k = bracket X k 1 2 / bracket X 3 1 2 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 0 0 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 0 := rfl
  have h1 : normMatrix X 0 1 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 1 := rfl
  have h2 : normMatrix X 0 2 = (bracket X 3 1 2)⁻¹ * cross3 (col X 1) (col X 2) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X k 1 2]
  unfold cross3 det3 col
  ring

lemma normRealization_row1 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 1 k = bracket X 0 k 2 / bracket X 0 3 2 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 1 0 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 0 := rfl
  have h1 : normMatrix X 1 1 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 1 := rfl
  have h2 : normMatrix X 1 2 = (bracket X 0 3 2)⁻¹ * cross3 (col X 2) (col X 0) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X 0 k 2]
  unfold cross3 det3 col
  ring

lemma normRealization_row2 (X : Matrix (Fin 3) (Fin 12) ℝ) (k : Fin 12) :
    normRealization X 2 k = bracket X 0 1 k / bracket X 0 1 3 := by
  unfold normRealization
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have h0 : normMatrix X 2 0 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 0 := rfl
  have h1 : normMatrix X 2 1 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 1 := rfl
  have h2 : normMatrix X 2 2 = (bracket X 0 1 3)⁻¹ * cross3 (col X 0) (col X 1) 2 := rfl
  rw [h0, h1, h2, bracket_eq_det3 X 0 1 k]
  unfold cross3 det3 col
  ring

/-- `GL(3, ℝ)` invariance of `N_X * X`: `N_{AX} (A X) = N_X X` for all `A ∈ GL(3, ℝ)`. -/
lemma normRealization_mul_left {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    normRealization (A * X) = normRealization X := by
  have h312 : bracket X 3 1 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h032 : bracket X 0 3 2 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  have h013 : bracket X 0 1 3 ≠ 0 := bracket_ne_zero_of_chi12_ne_zero hX (by decide)
  ext r k
  fin_cases r
  · change normRealization (A * X) 0 k = normRealization X 0 k
    rw [normRealization_row0, normRealization_row0, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h312]
  · change normRealization (A * X) 1 k = normRealization X 1 k
    rw [normRealization_row1, normRealization_row1, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h032]
  · change normRealization (A * X) 2 k = normRealization X 2 k
    rw [normRealization_row2, normRealization_row2, bracket_mul_left, bracket_mul_left]
    field_simp [hA, h013]

/-- Parameter extraction `(s(X), t(X))` from columns `5` and `6` (0-indexed `4` and `5`) of
`normRealization X`. -/
noncomputable def paramOfMatrix (X : Matrix (Fin 3) (Fin 12) ℝ) : ℝ × ℝ :=
  (normRealization X 1 4 / normRealization X 0 4,
   normRealization X 1 5 / normRealization X 0 5)

lemma paramOfMatrix_mul_left {X : Matrix (Fin 3) (Fin 12) ℝ}
    (hX : X ∈ RealizationSet chi12) {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    paramOfMatrix (A * X) = paramOfMatrix X := by
  unfold paramOfMatrix
  rw [normRealization_mul_left hX hA]

/-- Continuous parameter map `σ : RealizationSpace chi12 → ℝ × ℝ` on Tsukamoto's quotient space. -/
noncomputable def paramMap : RealizationSpace chi12 → ℝ × ℝ :=
  Quotient.lift (fun X : RealizationSet chi12 ↦ paramOfMatrix X.1)
    (by
      intro X Y h
      rcases h with ⟨A, hA, hAX⟩
      rw [← hAX, paramOfMatrix_mul_left X.2 hA])

/-- The quotient class of `matX1` in `RealizationSpace chi12`. -/
def classX1 : RealizationSpace chi12 :=
  Quotient.mk (glSetoid chi12) ⟨matX1, matX1_mem_realizationSet⟩

/-- The quotient class of `matX2` in `RealizationSpace chi12`. -/
def classX2 : RealizationSpace chi12 :=
  Quotient.mk (glSetoid chi12) ⟨matX2, matX2_mem_realizationSet⟩

/-- The positive quotient class of `matX1` in `PosRealizationSpace chi12`. -/
def posClassX1 : PosRealizationSpace chi12 :=
  Quotient.mk (glPosSetoid chi12) ⟨matX1, matX1_mem_posRealizationSet⟩

/-- The positive quotient class of `matX2` in `PosRealizationSpace chi12`. -/
def posClassX2 : PosRealizationSpace chi12 :=
  Quotient.mk (glPosSetoid chi12) ⟨matX2, matX2_mem_posRealizationSet⟩

/-- Continuous real-valued separating function `g ∘ σ` on `RealizationSpace chi12`. -/
noncomputable def sepOnSpace : RealizationSpace chi12 → ℝ :=
  fun x ↦ sepPoly (paramMap x)

/-- Class of `matX1` in `RelabelingQuotient chi12`. -/
def relabelClassX1 : RelabelingQuotient chi12 :=
  Quotient.mk (relabelOrbitSetoid chi12) classX1

/-- Class of `matX2` in `RelabelingQuotient chi12`. -/
def relabelClassX2 : RelabelingQuotient chi12 :=
  Quotient.mk (relabelOrbitSetoid chi12) classX2

end TruthMines.Results.DisconnectedRealizationSpace
