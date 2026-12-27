/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Compactness.Compact
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.QuaternionicBochnerZ4

/-!
# Existence of Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian Stationary `SU(2)` Wilson Critical Points on Even Periodic 4-Tori `(ℤ / L ℤ)⁴`

Proves `Claim.evenTorusNonAbelianAlignedStationaryCriticalPointSU2` for every even `L ≥ 4` via
100% rational `Spin(4)`-equivariant minimization over the order-192 binary tetrahedral Hurwitz
spin group `Spin4Hurwitz ⊂ 2T × 2T`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap
open scoped BigOperators Matrix

/-! ## Section 1: Quaternion Matrix Subspace `ℍ_mat ⊂ M₂(ℂ)` and Scaled Integer Quaternions -/

/-- The 4D real quaternion matrix subspace `ℍ_mat ⊂ M₂(ℂ)` containing `SU(2) = SUN 2`. -/
def IsQuatMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1)

theorem isQuatMat_of_sun2 (U : SUN 2) : IsQuatMat U.1 :=
  ⟨YangMills4DStationaryGap.su2_entry_one_one U, YangMills4DStationaryGap.su2_entry_one_zero U⟩

theorem isQuatMat_zero : IsQuatMat (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [IsQuatMat]

theorem isQuatMat_one : IsQuatMat (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [IsQuatMat]

theorem isQuatMat_add {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) (hB : IsQuatMat B) :
    IsQuatMat (A + B) := by
  refine ⟨?_, ?_⟩
  · simp [hA.1, hB.1]
  · simp [hA.2, hB.2]; ring

theorem isQuatMat_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ i ∈ s, IsQuatMat (f i)) : IsQuatMat (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuatMat_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isQuatMat_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isQuatMat_real_smul (c : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat ((c : ℂ) • A) := by
  refine ⟨?_, ?_⟩ <;> simp [hA.1, hA.2, Complex.conj_ofReal]

theorem isQuatMat_conjTranspose {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) :
    IsQuatMat Aᴴ := by
  refine ⟨?_, ?_⟩
  · simp [Matrix.conjTranspose_apply, hA.1]
  · simp [Matrix.conjTranspose_apply, hA.2]

theorem isQuatMat_mul {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsQuatMat A) (hB : IsQuatMat B) :
    IsQuatMat (A * B) := by
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2,
      star_add, star_mul', star_neg, star_star]
    ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2,
      star_add, star_mul', star_star]
    ring

theorem quatMatNormSq_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    quatMatNormSq M =
      (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 0 1).re ^ 2 + (M 0 1).im ^ 2 := by
  rw [quatMatNormSq_eq_entries, hM.1, hM.2]
  simp
  ring

theorem mul_conjTranspose_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    M * Mᴴ = ((quatMatNormSq M : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [quatMatNormSq_of_isQuatMat hM]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hM.1, hM.2, pow_two] <;>
    ring

theorem conjTranspose_mul_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    Mᴴ * M = ((quatMatNormSq M : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa [quatMatNormSq_conjTranspose] using
    mul_conjTranspose_of_isQuatMat (isQuatMat_conjTranspose hM)

theorem det_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    M.det = ((quatMatNormSq M : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, quatMatNormSq_of_isQuatMat hM, hM.1, hM.2]
  apply Complex.ext <;> simp [pow_two] <;> ring

theorem mem_sun2_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsQuatMat M) (hnorm : quatMatNormSq M = 1) : M ∈ SUN 2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  refine ⟨?_, ?_⟩
  · rw [mul_conjTranspose_of_isQuatMat hM, hnorm]; simp
  · rw [det_of_isQuatMat hM, hnorm]; simp

/-- Radial projection from `{ M ∈ ℍ_mat : 0 < |M|_ℍ² }` onto `SUN 2`. -/
noncomputable def normalizeQuatMat (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : IsQuatMat M) (hpos : 0 < quatMatNormSq M) : SUN 2 :=
  ⟨(((quatMatNorm M)⁻¹ : ℝ) : ℂ) • M, by
    apply mem_sun2_of_isQuatMat (isQuatMat_real_smul _ hM)
    have hne : quatMatNorm M ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hsq : quatMatNorm M ^ 2 = quatMatNormSq M := Real.sq_sqrt (le_of_lt hpos)
    unfold quatMatNormSq
    rw [quatMatInner_eq_re, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_assoc, smul_eq_mul, ← Complex.ofReal_mul,
      quatMatRe_real_smul]
    change (quatMatNorm M)⁻¹ * (quatMatNorm M)⁻¹ * quatMatNormSq M = 1
    rw [← hsq]
    field_simp [hne]⟩

/-- Integer 4-tuples `(q₀, q₁, q₂, q₃) ∈ ℤ⁴` representing exact rational quaternions `s • q`. -/
abbrev QuatInt := ℤ × ℤ × ℤ × ℤ

def qMulZ (a b : QuatInt) : QuatInt :=
  (a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2,
   a.1 * b.2.1 + a.2.1 * b.1 + a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1,
   a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1,
   a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1)

def qConjZ (a : QuatInt) : QuatInt := (a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def qNegZ (a : QuatInt) : QuatInt := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def qAddZ (a b : QuatInt) : QuatInt :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def qScaleZ (c : ℤ) (a : QuatInt) : QuatInt :=
  (c * a.1, c * a.2.1, c * a.2.2.1, c * a.2.2.2)
def qNormSqZ (a : QuatInt) : ℤ :=
  a.1 ^ 2 + a.2.1 ^ 2 + a.2.2.1 ^ 2 + a.2.2.2 ^ 2
def qDiv2 (a : QuatInt) : QuatInt :=
  (a.1 / 2, a.2.1 / 2, a.2.2.1 / 2, a.2.2.2 / 2)

def axisQZ : Fin 4 → QuatInt
  | 0 => (1, 0, 0, 0)
  | 1 => (0, 1, 0, 0)
  | 2 => (0, 0, 1, 0)
  | 3 => (0, 0, 0, 1)

/-- Matrix realization `Φ(s, q) ∈ ℍ_mat ⊂ M₂(ℂ)` of scaled integer quaternion `s • q`. -/
noncomputable def quatIntMat (s : ℝ) (q : QuatInt) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((s * (q.1 : ℝ) : ℝ) : ℂ) + Complex.I * ((s * (q.2.1 : ℝ) : ℝ) : ℂ),
     ((s * (q.2.2.1 : ℝ) : ℝ) : ℂ) + Complex.I * ((s * (q.2.2.2 : ℝ) : ℝ) : ℂ);
     -((s * (q.2.2.1 : ℝ) : ℝ) : ℂ) + Complex.I * ((s * (q.2.2.2 : ℝ) : ℝ) : ℂ),
     ((s * (q.1 : ℝ) : ℝ) : ℂ) - Complex.I * ((s * (q.2.1 : ℝ) : ℝ) : ℂ)]

theorem isQuatMat_quatIntMat (s : ℝ) (q : QuatInt) : IsQuatMat (quatIntMat s q) := by
  refine ⟨?_, ?_⟩ <;> apply Complex.ext <;> simp [quatIntMat]

theorem quatIntMat_mul (s₁ s₂ : ℝ) (q₁ q₂ : QuatInt) :
    quatIntMat s₁ q₁ * quatIntMat s₂ q₂ = quatIntMat (s₁ * s₂) (qMulZ q₁ q₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatIntMat, qMulZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem quatIntMat_conjTranspose (s : ℝ) (q : QuatInt) :
    (quatIntMat s q)ᴴ = quatIntMat s (qConjZ q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatIntMat, qConjZ, Matrix.conjTranspose_apply]

theorem quatIntMat_scale (s : ℝ) (c : ℤ) (q : QuatInt) :
    quatIntMat s (qScaleZ c q) = quatIntMat (s * (c : ℝ)) q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatIntMat, qScaleZ] <;> ring

theorem quatMatRe_quatIntMat (s : ℝ) (q : QuatInt) :
    quatMatRe (quatIntMat s q) = s * (q.1 : ℝ) := by
  unfold quatMatRe quatIntMat
  rw [Matrix.trace_fin_two]
  simp

theorem quatMatNormSq_quatIntMat (s : ℝ) (q : QuatInt) :
    quatMatNormSq (quatIntMat s q) = s ^ 2 * (qNormSqZ q : ℝ) := by
  rw [quatMatNormSq_of_isQuatMat (isQuatMat_quatIntMat s q)]
  simp [quatIntMat, qNormSqZ]
  ring

theorem qNormSqZ_mul (q₁ q₂ : QuatInt) :
    qNormSqZ (qMulZ q₁ q₂) = qNormSqZ q₁ * qNormSqZ q₂ := by
  unfold qNormSqZ qMulZ; ring

theorem qNormSqZ_conj (q : QuatInt) :
    qNormSqZ (qConjZ q) = qNormSqZ q := by
  unfold qNormSqZ qConjZ; ring

/-- Exact `SUN 2` element attached to `q ∈ QuatInt` of squared integer norm `d²` (`d ≠ 0`). -/
noncomputable def mkSU2Z (d : ℤ) (hd : d ≠ 0) (q : QuatInt) (hq : qNormSqZ q = d ^ 2) : SUN 2 :=
  ⟨quatIntMat (d : ℝ)⁻¹ q, by
    apply mem_sun2_of_isQuatMat (isQuatMat_quatIntMat _ q)
    rw [quatMatNormSq_quatIntMat, hq]
    have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    push_cast
    field_simp [hdr]⟩

theorem mkSU2Z_one (d : ℤ) (hd : d ≠ 0) :
    mkSU2Z d hd (d, 0, 0, 0) (by simp [qNormSqZ]) = (1 : SUN 2) := by
  apply Subtype.ext
  have hdr : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkSU2Z, quatIntMat, hdr]

theorem mkSU2Z_mul (d₁ d₂ : ℤ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (q₁ q₂ : QuatInt) (hq₁ : qNormSqZ q₁ = d₁ ^ 2) (hq₂ : qNormSqZ q₂ = d₂ ^ 2) :
    mkSU2Z d₁ hd₁ q₁ hq₁ * mkSU2Z d₂ hd₂ q₂ hq₂ =
      mkSU2Z (d₁ * d₂) (mul_ne_zero hd₁ hd₂) (qMulZ q₁ q₂)
        (by rw [qNormSqZ_mul, hq₁, hq₂]; ring) := by
  apply Subtype.ext
  change quatIntMat (d₁ : ℝ)⁻¹ q₁ * quatIntMat (d₂ : ℝ)⁻¹ q₂ =
    quatIntMat ((d₁ * d₂ : ℤ) : ℝ)⁻¹ (qMulZ q₁ q₂)
  rw [quatIntMat_mul]
  congr 1
  push_cast
  ring

theorem mkSU2Z_inv (d : ℤ) (hd : d ≠ 0) (q : QuatInt) (hq : qNormSqZ q = d ^ 2) :
    (mkSU2Z d hd q hq)⁻¹ =
      mkSU2Z d hd (qConjZ q) (by rw [qNormSqZ_conj, hq]) := by
  apply Subtype.ext
  change (quatIntMat (d : ℝ)⁻¹ q)ᴴ = quatIntMat (d : ℝ)⁻¹ (qConjZ q)
  exact quatIntMat_conjTranspose _ _

theorem mkSU2Z_eq_of_scaled (d₁ d₂ : ℤ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (q₁ q₂ : QuatInt) (hq₁ : qNormSqZ q₁ = d₁ ^ 2) (hq₂ : qNormSqZ q₂ = d₂ ^ 2)
    (h : qScaleZ d₂ q₁ = qScaleZ d₁ q₂) :
    mkSU2Z d₁ hd₁ q₁ hq₁ = mkSU2Z d₂ hd₂ q₂ hq₂ := by
  have hr₁ : (d₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd₁
  have hr₂ : (d₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd₂
  apply Subtype.ext
  have h0 : (d₂ : ℝ) * (q₁.1 : ℝ) = (d₁ : ℝ) * (q₂.1 : ℝ) := by
    exact_mod_cast congrArg Prod.fst h
  have h1 : (d₂ : ℝ) * (q₁.2.1 : ℝ) = (d₁ : ℝ) * (q₂.2.1 : ℝ) := by
    exact_mod_cast congrArg (fun p : QuatInt => p.2.1) h
  have h2 : (d₂ : ℝ) * (q₁.2.2.1 : ℝ) = (d₁ : ℝ) * (q₂.2.2.1 : ℝ) := by
    exact_mod_cast congrArg (fun p : QuatInt => p.2.2.1) h
  have h3 : (d₂ : ℝ) * (q₁.2.2.2 : ℝ) = (d₁ : ℝ) * (q₂.2.2.2 : ℝ) := by
    exact_mod_cast congrArg (fun p : QuatInt => p.2.2.2) h
  have d0 : (d₁ : ℝ)⁻¹ * (q₁.1 : ℝ) = (d₂ : ℝ)⁻¹ * (q₂.1 : ℝ) := by
    field_simp [hr₁, hr₂]; linarith
  have d1 : (d₁ : ℝ)⁻¹ * (q₁.2.1 : ℝ) = (d₂ : ℝ)⁻¹ * (q₂.2.1 : ℝ) := by
    field_simp [hr₁, hr₂]; linarith
  have d2 : (d₁ : ℝ)⁻¹ * (q₁.2.2.1 : ℝ) = (d₂ : ℝ)⁻¹ * (q₂.2.2.1 : ℝ) := by
    field_simp [hr₁, hr₂]; linarith
  have d3 : (d₁ : ℝ)⁻¹ * (q₁.2.2.2 : ℝ) = (d₂ : ℝ)⁻¹ * (q₂.2.2.2 : ℝ) := by
    field_simp [hr₁, hr₂]; linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mkSU2Z, quatIntMat, d0, d1, d2, d3]

/-! ## Section 2: Order-192 Rational Hurwitz Spin Group `Spin4Hurwitz ⊂ 2T × 2T` -/

abbrev Perm4Data := Fin 4 × Fin 4 × Fin 4 × Fin 4
abbrev Sign4Data := Bool × Bool × Bool × Bool
abbrev SpinLiftData := QuatInt × QuatInt × Perm4Data × Perm4Data × Sign4Data

instance instDecidableEqQuatInt : DecidableEq QuatInt :=
  inferInstanceAs (DecidableEq (ℤ × ℤ × ℤ × ℤ))

instance instDecidableEqPerm4Data : DecidableEq Perm4Data :=
  inferInstanceAs (DecidableEq (Fin 4 × Fin 4 × Fin 4 × Fin 4))

instance instDecidableEqSign4Data : DecidableEq Sign4Data :=
  inferInstanceAs (DecidableEq (Bool × Bool × Bool × Bool))

instance instDecidableEqSpinLiftData : DecidableEq SpinLiftData :=
  fun x y =>
    if h1 : x.1 = y.1 then
      if h2 : x.2.1 = y.2.1 then
        if h3 : x.2.2.1 = y.2.2.1 then
          if h4 : x.2.2.2.1 = y.2.2.2.1 then
            if h5 : x.2.2.2.2 = y.2.2.2.2 then
              isTrue (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))))
            else isFalse fun h => h5 (congrArg (fun p => p.2.2.2.2) h)
          else isFalse fun h => h4 (congrArg (fun p => p.2.2.2.1) h)
        else isFalse fun h => h3 (congrArg (fun p => p.2.2.1) h)
      else isFalse fun h => h2 (congrArg (fun p => p.2.1) h)
    else isFalse fun h => h1 (congrArg Prod.fst h)

def getP4 (p : Perm4Data) : Fin 4 → Fin 4
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2

def mkP4 (f : Fin 4 → Fin 4) : Perm4Data := (f 0, f 1, f 2, f 3)

@[simp] theorem getP4_mkP4 (f : Fin 4 → Fin 4) (μ : Fin 4) :
    getP4 (mkP4 f) μ = f μ := by
  fin_cases μ <;> rfl

theorem perm4_ext {p₁ p₂ : Perm4Data} (h : ∀ μ : Fin 4, getP4 p₁ μ = getP4 p₂ μ) :
    p₁ = p₂ :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

def getS4 (s : Sign4Data) : Fin 4 → Bool
  | 0 => s.1
  | 1 => s.2.1
  | 2 => s.2.2.1
  | 3 => s.2.2.2

def mkS4 (f : Fin 4 → Bool) : Sign4Data := (f 0, f 1, f 2, f 3)

@[simp] theorem getS4_mkS4 (f : Fin 4 → Bool) (μ : Fin 4) :
    getS4 (mkS4 f) μ = f μ := by
  fin_cases μ <;> rfl

theorem sign4_ext {s₁ s₂ : Sign4Data} (h : ∀ μ : Fin 4, getS4 s₁ μ = getS4 s₂ μ) :
    s₁ = s₂ :=
  Prod.ext (h 0) (Prod.ext (h 1) (Prod.ext (h 2) (h 3)))

/-- The three `Q₈`-cosets of `2 · (2T) ⊂ ℤ⁴` (`8 + 8 + 8 = 24` integer quaternions of norm² `4`). -/
def hurwitzCoset0 : List QuatInt :=
  [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
   (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2)]

def hurwitzCoset1 : List QuatInt :=
  [(1, 1, 1, 1), (-1, -1, -1, -1), (-1, 1, 1, -1), (1, -1, -1, 1),
   (-1, -1, 1, 1), (1, 1, -1, -1), (-1, 1, -1, 1), (1, -1, 1, -1)]

def hurwitzCoset2 : List QuatInt :=
  [(-1, 1, 1, 1), (1, -1, -1, -1), (-1, -1, 1, -1), (1, 1, -1, 1),
   (-1, -1, -1, 1), (1, 1, 1, -1), (-1, 1, -1, -1), (1, -1, 1, 1)]

def hurwitz24 : List QuatInt :=
  hurwitzCoset0 ++ hurwitzCoset1 ++ hurwitzCoset2

def matchAxisZ4 (q : QuatInt) : Option (Fin 4 × Bool) :=
  if q == (4, 0, 0, 0) then some (0, true)
  else if q == (-4, 0, 0, 0) then some (0, false)
  else if q == (0, 4, 0, 0) then some (1, true)
  else if q == (0, -4, 0, 0) then some (1, false)
  else if q == (0, 0, 4, 0) then some (2, true)
  else if q == (0, 0, -4, 0) then some (2, false)
  else if q == (0, 0, 0, 4) then some (3, true)
  else if q == (0, 0, 0, -4) then some (3, false)
  else none

def invAxisPerm (σ : Perm4Data) : Perm4Data :=
  mkP4 fun ν =>
    if getP4 σ 0 == ν then 0
    else if getP4 σ 1 == ν then 1
    else if getP4 σ 2 == ν then 2
    else 3

def buildLift? (a b : QuatInt) : Option SpinLiftData :=
  match matchAxisZ4 (qMulZ (qMulZ a (axisQZ 0)) (qConjZ b)),
        matchAxisZ4 (qMulZ (qMulZ a (axisQZ 1)) (qConjZ b)),
        matchAxisZ4 (qMulZ (qMulZ a (axisQZ 2)) (qConjZ b)),
        matchAxisZ4 (qMulZ (qMulZ a (axisQZ 3)) (qConjZ b)) with
  | some (s0, e0), some (s1, e1), some (s2, e2), some (s3, e3) =>
      if s0 != s1 && s0 != s2 && s0 != s3 && s1 != s2 && s1 != s3 && s2 != s3 then
        let σ : Perm4Data := (s0, s1, s2, s3)
        some (a, b, σ, invAxisPerm σ, (e0, e1, e2, e3))
      else none
  | _, _, _, _ => none

def cosetLifts (c : List QuatInt) : List SpinLiftData :=
  c.flatMap fun a => c.filterMap fun b => buildLift? a b

/-- All 192 rational Hurwitz spin lifts `(a, b, σ, σ⁻¹, ε)` in `2T × 2T`. -/
def spin4LiftsList : List SpinLiftData :=
  cosetLifts hurwitzCoset0 ++ cosetLifts hurwitzCoset1 ++ cosetLifts hurwitzCoset2

def isValidSpinLift (g : SpinLiftData) : Bool :=
  let (a, b, σ, σInv, ε) := g
  (qNormSqZ a == 4) && (qNormSqZ b == 4) &&
  ([0, 1, 2, 3] : List (Fin 4)).all (fun μ =>
    (getP4 σInv (getP4 σ μ) == μ) &&
    (getP4 σ (getP4 σInv μ) == μ) &&
    (qMulZ (qMulZ a (axisQZ μ)) (qConjZ b) ==
      (if getS4 ε μ then qScaleZ 4 (axisQZ (getP4 σ μ))
       else qScaleZ (-4) (axisQZ (getP4 σ μ)))))

def mulLift (h g : SpinLiftData) : SpinLiftData :=
  let (ah, bh, sh, shInv, eh) := h
  let (ag, bg, sg, sgInv, eg) := g
  (qDiv2 (qMulZ ah ag),
   qDiv2 (qMulZ bh bg),
   mkP4 (fun μ => getP4 sh (getP4 sg μ)),
   mkP4 (fun ν => getP4 sgInv (getP4 shInv ν)),
   mkS4 (fun μ => getS4 eh (getP4 sg μ) == getS4 eg μ))

def invLift (g : SpinLiftData) : SpinLiftData :=
  let (a, b, σ, σInv, ε) := g
  (qConjZ a, qConjZ b, σInv, σ, mkS4 (fun ν => getS4 ε (getP4 σInv ν)))

def spinId : SpinLiftData :=
  ((2, 0, 0, 0), (2, 0, 0, 0), (0, 1, 2, 3), (0, 1, 2, 3), (true, true, true, true))

set_option maxRecDepth 2048 in
theorem spin4LiftsList_length : spin4LiftsList.length = 192 := by decide
theorem spinId_elem_spin4LiftsList : spin4LiftsList.elem spinId = true := by decide
theorem spinId_mem_spin4LiftsList : spinId ∈ spin4LiftsList :=
  List.mem_of_elem_eq_true spinId_elem_spin4LiftsList
theorem spin4LiftsList_all_valid : spin4LiftsList.all isValidSpinLift = true := by decide
theorem hurwitz24_normSq : hurwitz24.all (fun q => qNormSqZ q == 4) = true := by decide

theorem hurwitz24_qDiv2_mul_exact :
    hurwitz24.all (fun a => hurwitz24.all (fun b =>
      (hurwitz24.elem (qDiv2 (qMulZ a b))) &&
      (qScaleZ 2 (qDiv2 (qMulZ a b)) == qMulZ a b))) = true := by decide

set_option maxRecDepth 2048 in
theorem spin4LiftsList_mem_iff_ab :
    hurwitz24.all (fun a => hurwitz24.all (fun b =>
      match buildLift? a b with
      | some g => spin4LiftsList.elem g
      | none => true)) = true := by decide

theorem spin4LiftsList_ab_mem :
    spin4LiftsList.all (fun g => hurwitz24.elem g.1 && hurwitz24.elem g.2.1) = true := by decide

set_option maxRecDepth 2048 in
theorem spin4LiftsList_inv_closed :
    spin4LiftsList.all (fun g =>
      spin4LiftsList.elem (invLift g) && (invLift (invLift g) == g)) = true := by decide

/-- Deduplicated `Finset` of all elements of `Spin4Hurwitz`. -/
def spin4LiftsFinset : Finset SpinLiftData :=
  spin4LiftsList.toFinset

@[simp] theorem mem_spin4LiftsFinset_iff (g : SpinLiftData) :
    g ∈ spin4LiftsFinset ↔ g ∈ spin4LiftsList := by
  unfold spin4LiftsFinset
  exact List.mem_toFinset

theorem spin4LiftsFinset_nonempty : spin4LiftsFinset.Nonempty :=
  ⟨spinId, (mem_spin4LiftsFinset_iff spinId).mpr spinId_mem_spin4LiftsList⟩

theorem valid_of_mem_spin4Lifts {g : SpinLiftData} (hg : g ∈ spin4LiftsList) :
    isValidSpinLift g = true :=
  List.all_eq_true.mp spin4LiftsList_all_valid g hg

theorem normSq_a_of_valid {g : SpinLiftData} (hg : isValidSpinLift g = true) :
    qNormSqZ g.1 = 4 := by
  unfold isValidSpinLift at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  exact hg.1.1

theorem normSq_b_of_valid {g : SpinLiftData} (hg : isValidSpinLift g = true) :
    qNormSqZ g.2.1 = 4 := by
  unfold isValidSpinLift at hg
  simp only [Bool.and_eq_true, beq_iff_eq] at hg
  exact hg.1.2

theorem perm_left_inv_of_valid {g : SpinLiftData} (hg : isValidSpinLift g = true) (μ : Fin 4) :
    getP4 g.2.2.2.1 (getP4 g.2.2.1 μ) = μ := by
  unfold isValidSpinLift at hg
  simp only [Bool.and_eq_true] at hg
  have hall := List.all_eq_true.mp hg.2 μ (by fin_cases μ <;> decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  exact hall.1.1

theorem perm_right_inv_of_valid {g : SpinLiftData} (hg : isValidSpinLift g = true) (ν : Fin 4) :
    getP4 g.2.2.1 (getP4 g.2.2.2.1 ν) = ν := by
  unfold isValidSpinLift at hg
  simp only [Bool.and_eq_true] at hg
  have hall := List.all_eq_true.mp hg.2 ν (by fin_cases ν <;> decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  exact hall.1.2

theorem axis_conj_of_valid {g : SpinLiftData} (hg : isValidSpinLift g = true) (μ : Fin 4) :
    qMulZ (qMulZ g.1 (axisQZ μ)) (qConjZ g.2.1) =
      if getS4 g.2.2.2.2 μ then qScaleZ 4 (axisQZ (getP4 g.2.2.1 μ))
      else qScaleZ (-4) (axisQZ (getP4 g.2.2.1 μ)) := by
  unfold isValidSpinLift at hg
  simp only [Bool.and_eq_true] at hg
  have hall := List.all_eq_true.mp hg.2 μ (by fin_cases μ <;> decide)
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  exact hall.2

theorem invLift_mem_of_mem {g : SpinLiftData} (hg : g ∈ spin4LiftsList) :
    invLift g ∈ spin4LiftsList ∧ invLift (invLift g) = g := by
  have h := List.all_eq_true.mp spin4LiftsList_inv_closed g hg
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem qScaleZ_two_qDiv2_mul_of_mem {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList) :
    (qDiv2 (qMulZ h.1 g.1) ∈ hurwitz24 ∧ qScaleZ 2 (qDiv2 (qMulZ h.1 g.1)) = qMulZ h.1 g.1) ∧
    (qDiv2 (qMulZ h.2.1 g.2.1) ∈ hurwitz24 ∧
      qScaleZ 2 (qDiv2 (qMulZ h.2.1 g.2.1)) = qMulZ h.2.1 g.2.1) := by
  have h_ab := List.all_eq_true.mp spin4LiftsList_ab_mem h hh
  have g_ab := List.all_eq_true.mp spin4LiftsList_ab_mem g hg
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h_ab g_ab
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hurwitz24_qDiv2_mul_exact h.1 h_ab.1) g.1 g_ab.1
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hurwitz24_qDiv2_mul_exact h.2.1 h_ab.2) g.2.1 g_ab.2
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at ha hb
  exact ⟨ha, hb⟩

private theorem qMulZ_assoc (a b c : QuatInt) :
    qMulZ (qMulZ a b) c = qMulZ a (qMulZ b c) := by
  ext <;> simp [qMulZ] <;> ring

private theorem qConjZ_mul (a b : QuatInt) :
    qConjZ (qMulZ a b) = qMulZ (qConjZ b) (qConjZ a) := by
  ext <;> simp [qMulZ, qConjZ] <;> ring

private theorem qConjZ_qScaleZ (c : ℤ) (a : QuatInt) :
    qConjZ (qScaleZ c a) = qScaleZ c (qConjZ a) := by
  ext <;> simp [qConjZ, qScaleZ]

private theorem qMulZ_qScaleZ_left (c : ℤ) (a b : QuatInt) :
    qMulZ (qScaleZ c a) b = qScaleZ c (qMulZ a b) := by
  ext <;> simp [qMulZ, qScaleZ] <;> ring

private theorem qMulZ_qScaleZ_right (c : ℤ) (a b : QuatInt) :
    qMulZ a (qScaleZ c b) = qScaleZ c (qMulZ a b) := by
  ext <;> simp [qMulZ, qScaleZ] <;> ring

private theorem qScaleZ_qScaleZ (c₁ c₂ : ℤ) (a : QuatInt) :
    qScaleZ c₁ (qScaleZ c₂ a) = qScaleZ (c₁ * c₂) a := by
  ext <;> simp [qScaleZ] <;> ring

private theorem qScaleZ_inj {c : ℤ} (hc : c ≠ 0) {a b : QuatInt}
    (h : qScaleZ c a = qScaleZ c b) : a = b := by
  have h0 := mul_left_cancel₀ hc (congrArg Prod.fst h)
  have h1 := mul_left_cancel₀ hc (congrArg (fun p : QuatInt => p.2.1) h)
  have h2 := mul_left_cancel₀ hc (congrArg (fun p : QuatInt => p.2.2.1) h)
  have h3 := mul_left_cancel₀ hc (congrArg (fun p : QuatInt => p.2.2.2) h)
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

theorem isValidSpinLift_mulLift {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList) :
    isValidSpinLift (mulLift h g) = true := by
  have hvh := valid_of_mem_spin4Lifts hh
  have hvg := valid_of_mem_spin4Lifts hg
  obtain ⟨⟨ha_mem, ha_eq⟩, ⟨hb_mem, hb_eq⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hh hg
  have ha_norm : qNormSqZ (qDiv2 (qMulZ h.1 g.1)) = 4 := by
    simpa [beq_iff_eq] using List.all_eq_true.mp hurwitz24_normSq _ ha_mem
  have hb_norm : qNormSqZ (qDiv2 (qMulZ h.2.1 g.2.1)) = 4 := by
    simpa [beq_iff_eq] using List.all_eq_true.mp hurwitz24_normSq _ hb_mem
  rcases h with ⟨ah, bh, sh, shInv, eh⟩
  rcases g with ⟨ag, bg, sg, sgInv, eg⟩
  unfold mulLift isValidSpinLift
  dsimp only at ha_norm hb_norm ha_eq hb_eq ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨beq_iff_eq.mpr ha_norm, beq_iff_eq.mpr hb_norm⟩, List.all_eq_true.mpr fun μ _ => ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨beq_iff_eq.mpr ?_, beq_iff_eq.mpr ?_⟩, beq_iff_eq.mpr ?_⟩
  · simp only [getP4_mkP4]
    rw [perm_left_inv_of_valid hvh (getP4 sg μ), perm_left_inv_of_valid hvg μ]
  · simp only [getP4_mkP4]
    rw [perm_right_inv_of_valid hvg (getP4 shInv μ), perm_right_inv_of_valid hvh μ]
  · simp only [getP4_mkP4, getS4_mkS4]
    apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
    have h4 : qScaleZ 4 (qMulZ (qMulZ (qDiv2 (qMulZ ah ag)) (axisQZ μ))
        (qConjZ (qDiv2 (qMulZ bh bg)))) =
      qMulZ (qMulZ ah (qMulZ (qMulZ ag (axisQZ μ)) (qConjZ bg))) (qConjZ bh) := by
      calc qScaleZ 4 (qMulZ (qMulZ (qDiv2 (qMulZ ah ag)) (axisQZ μ))
              (qConjZ (qDiv2 (qMulZ bh bg))))
          = qMulZ (qMulZ (qScaleZ 2 (qDiv2 (qMulZ ah ag))) (axisQZ μ))
              (qConjZ (qScaleZ 2 (qDiv2 (qMulZ bh bg)))) := by
              rw [qConjZ_qScaleZ, qMulZ_qScaleZ_left, qMulZ_qScaleZ_left, qMulZ_qScaleZ_right,
                qScaleZ_qScaleZ]; norm_num
        _ = qMulZ (qMulZ (qMulZ ah ag) (axisQZ μ)) (qConjZ (qMulZ bh bg)) := by
              rw [ha_eq, hb_eq]
        _ = qMulZ (qMulZ ah (qMulZ (qMulZ ag (axisQZ μ)) (qConjZ bg))) (qConjZ bh) := by
              rw [qConjZ_mul]; simp only [qMulZ_assoc]
    rw [h4, axis_conj_of_valid hvg μ]
    cases hseg : getS4 eg μ <;> cases hseh : getS4 eh (getP4 sg μ) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_beq,
        Bool.false_beq, Bool.not_true, qMulZ_qScaleZ_right, qMulZ_qScaleZ_left,
        axis_conj_of_valid hvh (getP4 sg μ), hseh, qScaleZ_qScaleZ] <;>
      norm_num

theorem mulLift_mem_of_mem {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList) :
    mulLift h g ∈ spin4LiftsList := by
  have hv := isValidSpinLift_mulLift hh hg
  obtain ⟨⟨ha_mem, _⟩, ⟨hb_mem, _⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hh hg
  set m := mulLift h g
  have hbuild : buildLift? m.1 m.2.1 = some m := by
    rcases m with ⟨a, b, σ, σInv, ε⟩
    have hm : ∀ μ : Fin 4, matchAxisZ4 (qMulZ (qMulZ a (axisQZ μ)) (qConjZ b)) =
        some (getP4 σ μ, getS4 ε μ) := by
      intro μ
      have hc := axis_conj_of_valid hv μ
      dsimp only at hc
      rw [hc]
      generalize getP4 σ μ = ν
      generalize getS4 ε μ = s
      fin_cases ν <;> cases s <;> decide
    unfold buildLift?
    dsimp only at hm ⊢
    rw [hm 0, hm 1, hm 2, hm 3]
    have hinj : ∀ i j : Fin 4, i ≠ j → (getP4 σ i != getP4 σ j) = true := by
      intro i j hij
      rw [bne_iff_ne]
      intro heq
      have := congrArg (getP4 σInv) heq
      rw [perm_left_inv_of_valid hv i, perm_left_inv_of_valid hv j] at this
      exact hij this
    simp only [hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 0 3 (by decide),
      hinj 1 2 (by decide), hinj 1 3 (by decide), hinj 2 3 (by decide),
      Bool.and_self, ↓reduceIte, Option.some.injEq]
    have hσ : (getP4 σ 0, getP4 σ 1, getP4 σ 2, getP4 σ 3) = σ := perm4_ext fun _ => rfl
    rw [hσ]
    have hinv : invAxisPerm σ = σInv := by
      apply perm4_ext; intro ν
      unfold invAxisPerm
      rw [getP4_mkP4]
      have hsurj : getP4 σ (getP4 σInv ν) = ν := perm_right_inv_of_valid hv ν
      generalize hk : getP4 σInv ν = k
      rw [hk] at hsurj
      fin_cases k
      · dsimp at hsurj; simp [hsurj]
      · dsimp at hsurj
        have h0 : (getP4 σ 0 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 0 1 (by decide)))
        simp [h0, hsurj]
      · dsimp at hsurj
        have h0 : (getP4 σ 0 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 0 2 (by decide)))
        have h1 : (getP4 σ 1 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 1 2 (by decide)))
        simp [h0, h1, hsurj]
      · dsimp at hsurj
        have h0 : (getP4 σ 0 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 0 3 (by decide)))
        have h1 : (getP4 σ 1 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 1 3 (by decide)))
        have h2 : (getP4 σ 2 == ν) = false :=
          beq_false_of_ne (by rw [← hsurj]; exact bne_iff_ne.mp (hinj 2 3 (by decide)))
        simp [h0, h1, h2]
    rw [hinv]
    have hε : (getS4 ε 0, getS4 ε 1, getS4 ε 2, getS4 ε 3) = ε := sign4_ext fun _ => rfl
    rw [hε]
  have hmem := List.all_eq_true.mp (List.all_eq_true.mp spin4LiftsList_mem_iff_ab m.1 ha_mem)
    m.2.1 hb_mem
  rw [hbuild] at hmem
  exact List.mem_of_elem_eq_true hmem

private theorem qMulZ_conj_self_of_normSq4 {q : QuatInt} (hq : qNormSqZ q = 4) :
    qMulZ (qConjZ q) q = (4, 0, 0, 0) ∧ qMulZ q (qConjZ q) = (4, 0, 0, 0) := by
  unfold qNormSqZ at hq
  constructor <;> (refine Prod.ext (by simp [qMulZ, qConjZ]; linear_combination hq) (Prod.ext (by simp [qMulZ, qConjZ]; ring) (Prod.ext (by simp [qMulZ, qConjZ]; ring) (by simp [qMulZ, qConjZ]; ring))))

theorem mulLift_inv_cancel {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList) :
    mulLift (invLift h) (mulLift h g) = g ∧ mulLift h (mulLift (invLift h) g) = g := by
  have hinv_mem : invLift h ∈ spin4LiftsList := (invLift_mem_of_mem hh).1
  have hvh := valid_of_mem_spin4Lifts hh
  obtain ⟨⟨_, ha1⟩, ⟨_, hb1⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hh hg
  obtain ⟨⟨_, ha2⟩, ⟨_, hb2⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hinv_mem (mulLift_mem_of_mem hh hg)
  obtain ⟨⟨_, ha3⟩, ⟨_, hb3⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hinv_mem hg
  obtain ⟨⟨_, ha4⟩, ⟨_, hb4⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hh (mulLift_mem_of_mem hinv_mem hg)
  have hca := qMulZ_conj_self_of_normSq4 (normSq_a_of_valid hvh)
  have hcb := qMulZ_conj_self_of_normSq4 (normSq_b_of_valid hvh)
  have pL := perm_left_inv_of_valid hvh
  have pR := perm_right_inv_of_valid hvh
  rcases h with ⟨ah, bh, sh, shInv, eh⟩
  rcases g with ⟨ag, bg, sg, sgInv, eg⟩
  dsimp only [invLift, mulLift] at ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4 hca hcb pL pR ⊢
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
      calc qScaleZ 4 (qDiv2 (qMulZ (qConjZ ah) (qDiv2 (qMulZ ah ag))))
          = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ (qConjZ ah) (qDiv2 (qMulZ ah ag))))) := by
            rw [qScaleZ_qScaleZ]; norm_num
        _ = qMulZ (qConjZ ah) (qScaleZ 2 (qDiv2 (qMulZ ah ag))) := by
            rw [ha2, ← qMulZ_qScaleZ_right]
        _ = qMulZ (qMulZ (qConjZ ah) ah) ag := by rw [ha1, qMulZ_assoc]
        _ = qScaleZ 4 ag := by rw [hca.1]; ext <;> simp [qMulZ, qScaleZ]
    · apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
      calc qScaleZ 4 (qDiv2 (qMulZ (qConjZ bh) (qDiv2 (qMulZ bh bg))))
          = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ (qConjZ bh) (qDiv2 (qMulZ bh bg))))) := by
            rw [qScaleZ_qScaleZ]; norm_num
        _ = qMulZ (qConjZ bh) (qScaleZ 2 (qDiv2 (qMulZ bh bg))) := by
            rw [hb2, ← qMulZ_qScaleZ_right]
        _ = qMulZ (qMulZ (qConjZ bh) bh) bg := by rw [hb1, qMulZ_assoc]
        _ = qScaleZ 4 bg := by rw [hcb.1]; ext <;> simp [qMulZ, qScaleZ]
    · apply perm4_ext; intro μ; simp [pL]
    · apply perm4_ext; intro ν; simp [pL]
    · apply sign4_ext; intro μ
      simp only [getS4_mkS4, getP4_mkP4, pL]
      cases getS4 eh (getP4 sg μ) <;> cases getS4 eg μ <;> rfl
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
      calc qScaleZ 4 (qDiv2 (qMulZ ah (qDiv2 (qMulZ (qConjZ ah) ag))))
          = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ ah (qDiv2 (qMulZ (qConjZ ah) ag))))) := by
            rw [qScaleZ_qScaleZ]; norm_num
        _ = qMulZ ah (qScaleZ 2 (qDiv2 (qMulZ (qConjZ ah) ag))) := by
            rw [ha4, ← qMulZ_qScaleZ_right]
        _ = qMulZ (qMulZ ah (qConjZ ah)) ag := by rw [ha3, qMulZ_assoc]
        _ = qScaleZ 4 ag := by rw [hca.2]; ext <;> simp [qMulZ, qScaleZ]
    · apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
      calc qScaleZ 4 (qDiv2 (qMulZ bh (qDiv2 (qMulZ (qConjZ bh) bg))))
          = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ bh (qDiv2 (qMulZ (qConjZ bh) bg))))) := by
            rw [qScaleZ_qScaleZ]; norm_num
        _ = qMulZ bh (qScaleZ 2 (qDiv2 (qMulZ (qConjZ bh) bg))) := by
            rw [hb4, ← qMulZ_qScaleZ_right]
        _ = qMulZ (qMulZ bh (qConjZ bh)) bg := by rw [hb3, qMulZ_assoc]
        _ = qScaleZ 4 bg := by rw [hcb.2]; ext <;> simp [qMulZ, qScaleZ]
    · apply perm4_ext; intro μ; simp [pR]
    · apply perm4_ext; intro ν; simp [pR]
    · apply sign4_ext; intro μ
      simp only [getS4_mkS4, getP4_mkP4]
      cases getS4 eh (getP4 shInv (getP4 sg μ)) <;> cases getS4 eg μ <;> rfl

/-! ## Section 3: Lattice Torus Action `actConfig`, Wilson Action Invariance, and Compact Attainment -/

@[simp] theorem shiftSite_unShiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite (unShiftSite x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite, unShiftSite]
  · simp [shiftSite, unShiftSite, h]

@[simp] theorem unShiftSite_shiftSite {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) :
    unShiftSite (shiftSite x μ) μ = x := by
  ext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite, unShiftSite]
  · simp [shiftSite, unShiftSite, h]

theorem unShiftSite_comm {L : Fin 4 → ℕ} (x : Site4D L) (μ ν : Fin 4) :
    unShiftSite (unShiftSite x μ) ν = unShiftSite (unShiftSite x ν) μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · unfold unShiftSite
    rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
    exact Function.update_comm h _ _ x

theorem shiftSite_unShiftSite_comm {L : Fin 4 → ℕ} (x : Site4D L) {μ ν : Fin 4} (h : μ ≠ ν) :
    shiftSite (unShiftSite x μ) ν = unShiftSite (shiftSite x ν) μ := by
  unfold shiftSite unShiftSite
  rw [Function.update_of_ne h.symm, Function.update_of_ne h]
  exact Function.update_comm h _ _ x

/-- Left `SU(2)` spin factor `a / 2 ∈ SUN 2` of a valid lift `g`. -/
noncomputable def liftSU2A (g : SpinLiftData) (hg : isValidSpinLift g = true) : SUN 2 :=
  mkSU2Z 2 (by decide) g.1 (by rw [normSq_a_of_valid hg]; norm_num)

/-- Right `SU(2)` spin factor `b / 2 ∈ SUN 2` of a valid lift `g`. -/
noncomputable def liftSU2B (g : SpinLiftData) (hg : isValidSpinLift g = true) : SUN 2 :=
  mkSU2Z 2 (by decide) g.2.1 (by rw [normSq_b_of_valid hg]; norm_num)

/-- Local gauge transformation `g_site(x) = if x = 0 then a/2 else b/2` on `(ℤ / L ℤ)⁴`. -/
noncomputable def siteGauge {L : ℕ} (g : SpinLiftData) (hg : isValidSpinLift g = true)
    (x : Site4D (isoTorus4D L)) : SUN 2 :=
  if x = 0 then liftSU2A g hg else liftSU2B g hg

/-- Signed hypercubic rotation/reflection `R_g(x)` on `(ℤ / L ℤ)⁴`. -/
def actSite {L : ℕ} (g : SpinLiftData) (x : Site4D (isoTorus4D L)) : Site4D (isoTorus4D L) :=
  fun ν =>
    let μ := getP4 g.2.2.2.1 ν
    if getS4 g.2.2.2.2 μ then x μ else -x μ

@[simp] theorem actSite_zero {L : ℕ} (g : SpinLiftData) :
    actSite g (0 : Site4D (isoTorus4D L)) = 0 := by
  ext ν; simp [actSite]

theorem actSite_apply_perm {L : ℕ} {g : SpinLiftData} (hg : isValidSpinLift g = true)
    (x : Site4D (isoTorus4D L)) (μ : Fin 4) :
    actSite g x (getP4 g.2.2.1 μ) = if getS4 g.2.2.2.2 μ then x μ else -x μ := by
  unfold actSite
  dsimp only
  rw [perm_left_inv_of_valid hg μ]

theorem actSite_mul {L : ℕ} {h g : SpinLiftData}
    (_hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList) (x : Site4D (isoTorus4D L)) :
    actSite h (actSite g x) = actSite (mulLift h g) x := by
  have hvg := valid_of_mem_spin4Lifts hg
  have pR := perm_right_inv_of_valid hvg
  rcases h with ⟨ah, bh, sh, shInv, eh⟩
  rcases g with ⟨ag, bg, sg, sgInv, eg⟩
  ext ρ
  unfold actSite mulLift
  dsimp only at pR ⊢
  rw [getP4_mkP4, getS4_mkS4]
  set μ := getP4 sgInv (getP4 shInv ρ)
  rw [pR (getP4 shInv ρ)]
  cases getS4 eh (getP4 shInv ρ) <;> cases getS4 eg μ <;> simp

theorem actSite_id {L : ℕ} (x : Site4D (isoTorus4D L)) :
    actSite spinId x = x := by
  ext ν; fin_cases ν <;> rfl

theorem actSite_inv_cancel {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (x : Site4D (isoTorus4D L)) :
    actSite (invLift g) (actSite g x) = x ∧ actSite g (actSite (invLift g) x) = x := by
  have hvg := valid_of_mem_spin4Lifts hg
  constructor
  · ext μ
    unfold actSite invLift
    dsimp only
    rw [getS4_mkS4, perm_left_inv_of_valid hvg μ]
    cases getS4 g.2.2.2.2 μ <;> simp
  · ext ν
    unfold actSite invLift
    dsimp only
    have hR := perm_right_inv_of_valid hvg ν
    rw [getS4_mkS4, hR]
    cases getS4 g.2.2.2.2 (getP4 g.2.2.2.1 ν) <;> simp

theorem actSite_eq_zero_iff {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (x : Site4D (isoTorus4D L)) :
    actSite g x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := congrArg (actSite (invLift g)) h
    rw [(actSite_inv_cancel hg x).1, actSite_zero] at this
    exact this
  · intro h; subst h; exact actSite_zero g

theorem actSite_shiftSite {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (x : Site4D (isoTorus4D L)) (μ : Fin 4) :
    actSite g (shiftSite x μ) =
      if getS4 g.2.2.2.2 μ then shiftSite (actSite g x) (getP4 g.2.2.1 μ)
      else unShiftSite (actSite g x) (getP4 g.2.2.1 μ) := by
  have hvg := valid_of_mem_spin4Lifts hg
  ext ν
  by_cases hν : ν = getP4 g.2.2.1 μ
  · subst hν
    rw [actSite_apply_perm hvg]
    cases hs : getS4 g.2.2.2.2 μ
    · simp only [Bool.false_eq_true, ↓reduceIte, shiftSite, unShiftSite, Function.update_self,
        actSite_apply_perm hvg, hs]
      ring
    · simp only [↓reduceIte, shiftSite, Function.update_self, actSite_apply_perm hvg, hs]
  · have hμ : getP4 g.2.2.2.1 ν ≠ μ := by
      intro heq
      apply hν
      rw [← heq, perm_right_inv_of_valid hvg ν]
    cases getS4 g.2.2.2.2 μ <;>
      simp [actSite, shiftSite, unShiftSite, hν, hμ]

theorem actSite_unShiftSite {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (x : Site4D (isoTorus4D L)) (μ : Fin 4) :
    actSite g (unShiftSite x μ) =
      if getS4 g.2.2.2.2 μ then unShiftSite (actSite g x) (getP4 g.2.2.1 μ)
      else shiftSite (actSite g x) (getP4 g.2.2.1 μ) := by
  have h := actSite_shiftSite hg (unShiftSite x μ) μ
  rw [shiftSite_unShiftSite] at h
  cases hs : getS4 g.2.2.2.2 μ <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · have := congrArg (fun z => shiftSite z (getP4 g.2.2.1 μ)) h
    simpa only [shiftSite_unShiftSite] using this.symm
  · have := congrArg (fun z => unShiftSite z (getP4 g.2.2.1 μ)) h
    simpa only [unShiftSite_shiftSite] using this.symm

/-- Pure lattice rotation/reflection on link configurations (without local gauge factor). -/
def actGeom {L : ℕ} (g : SpinLiftData)
    (V : GaugeConfig 2 (isoTorus4D L)) : GaugeConfig 2 (isoTorus4D L) :=
  fun e =>
    let μ := getP4 g.2.2.2.1 e.2
    if getS4 g.2.2.2.2 μ then V (actSite (invLift g) e.1, μ)
    else (V (actSite (invLift g) (shiftSite e.1 e.2), μ))⁻¹

/-- Full `Spin4Hurwitz` action on `SU(2)` torus link configurations. -/
noncomputable def actConfig {L : ℕ} (g : SpinLiftData) (hg : isValidSpinLift g = true)
    (U : GaugeConfig 2 (isoTorus4D L)) : GaugeConfig 2 (isoTorus4D L) :=
  actGeom g (gaugeTransform (siteGauge g hg) U)

theorem actSite_inv_shiftSite {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (y : Site4D (isoTorus4D L)) (ν : Fin 4) :
    actSite (invLift g) (shiftSite y ν) =
      let μ := getP4 g.2.2.2.1 ν
      if getS4 g.2.2.2.2 μ then shiftSite (actSite (invLift g) y) μ
      else unShiftSite (actSite (invLift g) y) μ := by
  have hinv : invLift g ∈ spin4LiftsList := (invLift_mem_of_mem hg).1
  have h := actSite_shiftSite hinv y ν
  unfold invLift at h
  dsimp only at h
  rw [getS4_mkS4] at h
  exact h

theorem actGeom_gaugeTransform {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (φ : Site4D (isoTorus4D L) → SUN 2) (V : GaugeConfig 2 (isoTorus4D L)) :
    actGeom g (gaugeTransform φ V) =
      gaugeTransform (fun y => φ (actSite (invLift g) y)) (actGeom g V) := by
  funext ⟨y, ν⟩
  unfold actGeom gaugeTransform
  dsimp only
  set μ := getP4 g.2.2.2.1 ν
  have hsh : actSite (invLift g) (shiftSite y ν) =
      if getS4 g.2.2.2.2 μ then shiftSite (actSite (invLift g) y) μ
      else unShiftSite (actSite (invLift g) y) μ :=
    actSite_inv_shiftSite hg y ν
  cases hs : getS4 g.2.2.2.2 μ
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hsh ⊢
    rw [hsh, shiftSite_unShiftSite]
    group
  · simp only [hs, ↓reduceIte] at hsh ⊢
    rw [hsh]

theorem actGeom_mul {L : ℕ} {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList)
    (W : GaugeConfig 2 (isoTorus4D L)) :
    actGeom h (actGeom g W) = actGeom (mulLift h g) W := by
  have hvh := valid_of_mem_spin4Lifts hh
  have hvg := valid_of_mem_spin4Lifts hg
  have hinv_mul : ∀ z : Site4D (isoTorus4D L),
      actSite (invLift g) (actSite (invLift h) z) = actSite (invLift (mulLift h g)) z := by
    intro z
    have pLh := perm_left_inv_of_valid hvh
    have pLg := perm_left_inv_of_valid hvg
    rcases h with ⟨ah, bh, sh, shInv, eh⟩
    rcases g with ⟨ag, bg, sg, sgInv, eg⟩
    ext μ
    unfold actSite invLift mulLift
    dsimp only at pLh pLg ⊢
    rw [getP4_mkP4]
    simp only [getP4_mkP4, getS4_mkS4, pLg μ, pLh (getP4 sg μ)]
    cases getS4 eg μ <;> cases getS4 eh (getP4 sg μ) <;> simp
  funext ⟨z, ρ⟩
  unfold actGeom
  dsimp only
  set ν := getP4 h.2.2.2.1 ρ
  set μ := getP4 g.2.2.2.1 ν
  have hμ_eq : getP4 (mulLift h g).2.2.2.1 ρ = μ := by
    rcases h with ⟨ah, bh, sh, shInv, eh⟩
    rcases g with ⟨ag, bg, sg, sgInv, eg⟩
    simp [mulLift, ν, μ]
  have hε_eq : getS4 (mulLift h g).2.2.2.2 μ = (getS4 h.2.2.2.2 ν == getS4 g.2.2.2.2 μ) := by
    have pRg := perm_right_inv_of_valid hvg ν
    rcases h with ⟨ah, bh, sh, shInv, eh⟩
    rcases g with ⟨ag, bg, sg, sgInv, eg⟩
    dsimp only [ν, μ] at pRg ⊢
    simp only [mulLift, getS4_mkS4, pRg]
  rw [hμ_eq, hε_eq]
  have hsh_h : actSite (invLift h) (shiftSite z ρ) =
      if getS4 h.2.2.2.2 ν then shiftSite (actSite (invLift h) z) ν
      else unShiftSite (actSite (invLift h) z) ν :=
    actSite_inv_shiftSite hh z ρ
  cases hsh_s : getS4 h.2.2.2.2 ν <;> cases hsg_s : getS4 g.2.2.2.2 μ
  · simp only [hsh_s, Bool.false_eq_true, ↓reduceIte] at hsh_h
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    have hsh_g : actSite (invLift g) (shiftSite (actSite (invLift h) (shiftSite z ρ)) ν) =
        actSite (invLift (mulLift h g)) z := by
      rw [hsh_h, shiftSite_unShiftSite, hinv_mul]
    rw [hsh_g, inv_inv]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_beq, Bool.not_true]
    rw [hinv_mul]
  · simp only [hsh_s, ↓reduceIte] at hsh_h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_beq]
    have hsh_g : actSite (invLift g) (shiftSite (actSite (invLift h) z) ν) =
        actSite (invLift (mulLift h g)) (shiftSite z ρ) := by
      rw [← hsh_h, hinv_mul]
    rw [hsh_g]
  · simp only [↓reduceIte, beq_self_eq_true]
    rw [hinv_mul]

theorem siteGauge_cocycle {L : ℕ} {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList)
    (x : Site4D (isoTorus4D L)) :
    siteGauge h (valid_of_mem_spin4Lifts hh) (actSite g x) *
        siteGauge g (valid_of_mem_spin4Lifts hg) x =
      siteGauge (mulLift h g) (isValidSpinLift_mulLift hh hg) x := by
  obtain ⟨⟨_, ha_eq⟩, ⟨_, hb_eq⟩⟩ := qScaleZ_two_qDiv2_mul_of_mem hh hg
  unfold siteGauge liftSU2A liftSU2B
  simp only [actSite_eq_zero_iff hg x]
  split_ifs with hx
  · rw [mkSU2Z_mul]
    apply mkSU2Z_eq_of_scaled
    dsimp only [mulLift]
    calc qScaleZ 2 (qMulZ h.1 g.1)
        = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ h.1 g.1))) := by rw [ha_eq]
      _ = qScaleZ (2 * 2) (qDiv2 (qMulZ h.1 g.1)) := qScaleZ_qScaleZ 2 2 _
  · rw [mkSU2Z_mul]
    apply mkSU2Z_eq_of_scaled
    dsimp only [mulLift]
    calc qScaleZ 2 (qMulZ h.2.1 g.2.1)
        = qScaleZ 2 (qScaleZ 2 (qDiv2 (qMulZ h.2.1 g.2.1))) := by rw [hb_eq]
      _ = qScaleZ (2 * 2) (qDiv2 (qMulZ h.2.1 g.2.1)) := qScaleZ_qScaleZ 2 2 _

theorem gaugeTransform_comp {N : ℕ} {L : Fin 4 → ℕ}
    (φ ψ : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransform φ (gaugeTransform ψ U) = gaugeTransform (fun x => φ x * ψ x) U := by
  funext ⟨x, μ⟩
  unfold gaugeTransform
  dsimp only
  group

theorem actConfig_mul {L : ℕ} {h g : SpinLiftData}
    (hh : h ∈ spin4LiftsList) (hg : g ∈ spin4LiftsList)
    (U : GaugeConfig 2 (isoTorus4D L)) :
    actConfig h (valid_of_mem_spin4Lifts hh)
        (actConfig g (valid_of_mem_spin4Lifts hg) U) =
      actConfig (mulLift h g) (isValidSpinLift_mulLift hh hg) U := by
  unfold actConfig
  have hpush : gaugeTransform (siteGauge h (valid_of_mem_spin4Lifts hh))
      (actGeom g (gaugeTransform (siteGauge g (valid_of_mem_spin4Lifts hg)) U)) =
      actGeom g (gaugeTransform
        (fun x => siteGauge h (valid_of_mem_spin4Lifts hh) (actSite g x))
        (gaugeTransform (siteGauge g (valid_of_mem_spin4Lifts hg)) U)) := by
    symm
    rw [actGeom_gaugeTransform hg]
    apply congrArg (fun φ => gaugeTransform φ _)
    funext y
    rw [(actSite_inv_cancel hg y).2]
  rw [hpush, actGeom_mul hh hg, gaugeTransform_comp]
  apply congrArg (actGeom (mulLift h g))
  apply congrArg (fun φ => gaugeTransform φ U)
  funext x
  exact siteGauge_cocycle hh hg x

/-- Pullback of an elementary plaquette `p = (y, ν₁ < ν₂)` along `g ∈ Spin4Hurwitz`. -/
def pullbackPlaquette {L : ℕ} (g : SpinLiftData) (hg : isValidSpinLift g = true)
    (p : Plaquette4D (isoTorus4D L)) : Plaquette4D (isoTorus4D L) :=
  let μ₁ := getP4 g.2.2.2.1 p.1.2.1
  let μ₂ := getP4 g.2.2.2.1 p.1.2.2
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have := congrArg (getP4 g.2.2.1) heq
    rw [perm_right_inv_of_valid hg p.1.2.1, perm_right_inv_of_valid hg p.1.2.2] at this
    exact (ne_of_lt p.2) this
  let x₀ := actSite (invLift g) p.1.1
  let x₁ := if getS4 g.2.2.2.2 μ₁ then x₀ else unShiftSite x₀ μ₁
  let xb := if getS4 g.2.2.2.2 μ₂ then x₁ else unShiftSite x₁ μ₂
  unorderedPlaquette4D xb μ₁ μ₂ hne

theorem pullbackPlaquette_inv_cancel {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (p : Plaquette4D (isoTorus4D L)) :
    pullbackPlaquette (invLift g) (valid_of_mem_spin4Lifts (invLift_mem_of_mem hg).1)
      (pullbackPlaquette g (valid_of_mem_spin4Lifts hg) p) = p := by
  have hvg := valid_of_mem_spin4Lifts hg
  have hinv_eq : invLift (invLift g) = g := (invLift_mem_of_mem hg).2
  rcases p with ⟨⟨y, ν₁, ν₂⟩, hlt⟩
  set μ₁ := getP4 g.2.2.2.1 ν₁
  set μ₂ := getP4 g.2.2.2.1 ν₂
  set x₀ := actSite (invLift g) y
  set x₁ := if getS4 g.2.2.2.2 μ₁ then x₀ else unShiftSite x₀ μ₁
  set xb := if getS4 g.2.2.2.2 μ₂ then x₁ else unShiftSite x₁ μ₂
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have := congrArg (getP4 g.2.2.1) heq
    rw [perm_right_inv_of_valid hvg ν₁, perm_right_inv_of_valid hvg ν₂] at this
    exact (ne_of_lt hlt) this
  have hq : pullbackPlaquette g hvg ⟨(y, ν₁, ν₂), hlt⟩ = unorderedPlaquette4D xb μ₁ μ₂ hne := rfl
  rw [hq]
  have hstep1 : (if getS4 g.2.2.2.2 μ₁ then actSite g x₁
      else unShiftSite (actSite g x₁) ν₁) = y := by
    dsimp only [x₁]
    cases hs1 : getS4 g.2.2.2.2 μ₁
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [actSite_unShiftSite hg x₀ μ₁]
      simp only [hs1, Bool.false_eq_true, ↓reduceIte, μ₁, perm_right_inv_of_valid hvg ν₁,
        unShiftSite_shiftSite, x₀, (actSite_inv_cancel hg y).2]
    · simp only [↓reduceIte, x₀, (actSite_inv_cancel hg y).2]
  have hstep2 : (if getS4 g.2.2.2.2 μ₂ then
        (if getS4 g.2.2.2.2 μ₁ then actSite g xb else unShiftSite (actSite g xb) ν₁)
      else unShiftSite
        (if getS4 g.2.2.2.2 μ₁ then actSite g xb else unShiftSite (actSite g xb) ν₁) ν₂) = y := by
    have hxb_act : (if getS4 g.2.2.2.2 μ₂ then actSite g xb
        else unShiftSite (actSite g xb) ν₂) = actSite g x₁ := by
      dsimp only [xb]
      cases hs2 : getS4 g.2.2.2.2 μ₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [actSite_unShiftSite hg x₁ μ₂]
        simp only [hs2, Bool.false_eq_true, ↓reduceIte, μ₂, perm_right_inv_of_valid hvg ν₂,
          unShiftSite_shiftSite]
      · simp only [↓reduceIte]
    cases hs1 : getS4 g.2.2.2.2 μ₁ <;> cases hs2 : getS4 g.2.2.2.2 μ₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hstep1 hxb_act ⊢
    · rw [unShiftSite_comm, hxb_act, hstep1]
    · rw [hxb_act, hstep1]
    · rw [hxb_act, hstep1]
    · rw [hxb_act, hstep1]
  have hσ1 : getP4 (invLift g).2.2.2.1 μ₁ = ν₁ := by
    rcases g with ⟨a, b, σ, σInv, ε⟩; exact perm_right_inv_of_valid hvg ν₁
  have hσ2 : getP4 (invLift g).2.2.2.1 μ₂ = ν₂ := by
    rcases g with ⟨a, b, σ, σInv, ε⟩; exact perm_right_inv_of_valid hvg ν₂
  have hε1 : getS4 (invLift g).2.2.2.2 ν₁ = getS4 g.2.2.2.2 μ₁ := by
    rcases g with ⟨a, b, σ, σInv, ε⟩; simp [invLift, μ₁]
  have hε2 : getS4 (invLift g).2.2.2.2 ν₂ = getS4 g.2.2.2.2 μ₂ := by
    rcases g with ⟨a, b, σ, σInv, ε⟩; simp [invLift, μ₂]
  unfold unorderedPlaquette4D
  by_cases hm : μ₁ < μ₂
  · simp only [hm, ↓reduceDIte]
    unfold pullbackPlaquette unorderedPlaquette4D
    dsimp only
    simp only [hσ1, hσ2, hε1, hε2, hinv_eq, hlt, ↓reduceDIte]
    apply Subtype.ext; dsimp only; exact Prod.ext hstep2 rfl
  · simp only [hm, ↓reduceDIte]
    unfold pullbackPlaquette unorderedPlaquette4D
    dsimp only
    simp only [hσ1, hσ2, hε1, hε2, hinv_eq, not_lt.mpr (le_of_lt hlt), ↓reduceDIte]
    apply Subtype.ext; dsimp only
    refine Prod.ext ?_ rfl
    cases hs1 : getS4 g.2.2.2.2 μ₁ <;> cases hs2 : getS4 g.2.2.2.2 μ₂ <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hstep2 ⊢
    · simpa only [unShiftSite_comm] using hstep2
    · exact hstep2
    · exact hstep2
    · exact hstep2

private theorem quatMatRe_conj_sun2' (g P : SUN 2) :
    quatMatRe (g * P * g⁻¹).1 = quatMatRe P.1 := by
  change quatMatRe (g.1 * P.1 * (g⁻¹).1) = quatMatRe P.1
  rw [quatMatRe_mul_comm, ← Matrix.mul_assoc, sun2_inv_val, sun2_conjTranspose_mul, Matrix.one_mul]

theorem plaquetteDefectTorus4D_actGeom {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (V : GaugeConfig 2 (isoTorus4D L)) (p : Plaquette4D (isoTorus4D L)) :
    plaquetteDefectTorus4D (actGeom g V) p =
      plaquetteDefectTorus4D V (pullbackPlaquette g (valid_of_mem_spin4Lifts hg) p) := by
  have hvg := valid_of_mem_spin4Lifts hg
  rcases p with ⟨⟨y, ν₁, ν₂⟩, hlt⟩
  let μ₁ := getP4 g.2.2.2.1 ν₁
  let μ₂ := getP4 g.2.2.2.1 ν₂
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have := congrArg (getP4 g.2.2.1) heq
    rw [perm_right_inv_of_valid hvg ν₁, perm_right_inv_of_valid hvg ν₂] at this
    exact (ne_of_lt hlt) this
  let x₀ := actSite (invLift g) y
  let x₁ := if getS4 g.2.2.2.2 μ₁ then x₀ else unShiftSite x₀ μ₁
  let xb := if getS4 g.2.2.2.2 μ₂ then x₁ else unShiftSite x₁ μ₂
  have hpb : pullbackPlaquette g hvg ⟨(y, ν₁, ν₂), hlt⟩ = unorderedPlaquette4D xb μ₁ μ₂ hne := rfl
  rw [hpb]
  unfold plaquetteDefectTorus4D
  change 1 - quatMatRe (plaquetteHolonomy (actGeom g V) ⟨(y, ν₁, ν₂), hlt⟩).1 =
    1 - quatMatRe (plaquetteHolonomy V (unorderedPlaquette4D xb μ₁ μ₂ hne)).1
  congr 1
  let Pbase : SUN 2 :=
    V (xb, μ₁) * V (shiftSite xb μ₁, μ₂) *
      (V (shiftSite xb μ₂, μ₁))⁻¹ * (V (xb, μ₂))⁻¹
  have hPbase_re : quatMatRe (plaquetteHolonomy V (unorderedPlaquette4D xb μ₁ μ₂ hne)).1 =
      quatMatRe Pbase.1 := by
    unfold unorderedPlaquette4D
    by_cases hm : μ₁ < μ₂
    · simp only [hm, ↓reduceDIte]; rfl
    · simp only [hm, ↓reduceDIte]
      have hinv : plaquetteHolonomy V ⟨(xb, μ₂, μ₁), lt_of_le_of_ne (not_lt.mp hm) hne.symm⟩ =
          Pbase⁻¹ := by
        unfold plaquetteHolonomy; dsimp [Pbase]; group
      rw [hinv, sun2_inv_val, quatMatRe_conjTranspose]
  rw [hPbase_re]
  have hact1 : ∀ z : Site4D (isoTorus4D L),
      actGeom g V (z, ν₁) =
        if getS4 g.2.2.2.2 μ₁ then V (actSite (invLift g) z, μ₁)
        else (V (actSite (invLift g) (shiftSite z ν₁), μ₁))⁻¹ := fun _ => rfl
  have hact2 : ∀ z : Site4D (isoTorus4D L),
      actGeom g V (z, ν₂) =
        if getS4 g.2.2.2.2 μ₂ then V (actSite (invLift g) z, μ₂)
        else (V (actSite (invLift g) (shiftSite z ν₂), μ₂))⁻¹ := fun _ => rfl
  have hph : plaquetteHolonomy (actGeom g V) ⟨(y, ν₁, ν₂), hlt⟩ =
      actGeom g V (y, ν₁) * actGeom g V (shiftSite y ν₁, ν₂) *
        (actGeom g V (shiftSite y ν₂, ν₁))⁻¹ * (actGeom g V (y, ν₂))⁻¹ := by
    unfold plaquetteHolonomy; rfl
  rw [hph, hact1 y, hact2 (shiftSite y ν₁), hact1 (shiftSite y ν₂), hact2 y]
  change quatMatRe
      ((if getS4 g.2.2.2.2 μ₁ then V (x₀, μ₁) else (V (actSite (invLift g) (shiftSite y ν₁), μ₁))⁻¹) *
      (if getS4 g.2.2.2.2 μ₂ then V (actSite (invLift g) (shiftSite y ν₁), μ₂)
       else (V (actSite (invLift g) (shiftSite (shiftSite y ν₁) ν₂), μ₂))⁻¹) *
      (if getS4 g.2.2.2.2 μ₁ then V (actSite (invLift g) (shiftSite y ν₂), μ₁)
       else (V (actSite (invLift g) (shiftSite (shiftSite y ν₂) ν₁), μ₁))⁻¹)⁻¹ *
      (if getS4 g.2.2.2.2 μ₂ then V (x₀, μ₂)
       else (V (actSite (invLift g) (shiftSite y ν₂), μ₂))⁻¹)⁻¹).1 =
    quatMatRe Pbase.1
  have hsh1 : actSite (invLift g) (shiftSite y ν₁) =
      if getS4 g.2.2.2.2 μ₁ then shiftSite x₀ μ₁ else unShiftSite x₀ μ₁ :=
    actSite_inv_shiftSite hg y ν₁
  have hsh2 : actSite (invLift g) (shiftSite y ν₂) =
      if getS4 g.2.2.2.2 μ₂ then shiftSite x₀ μ₂ else unShiftSite x₀ μ₂ :=
    actSite_inv_shiftSite hg y ν₂
  have hsh12 : actSite (invLift g) (shiftSite (shiftSite y ν₁) ν₂) =
      if getS4 g.2.2.2.2 μ₂ then shiftSite (actSite (invLift g) (shiftSite y ν₁)) μ₂
      else unShiftSite (actSite (invLift g) (shiftSite y ν₁)) μ₂ :=
    actSite_inv_shiftSite hg (shiftSite y ν₁) ν₂
  have hsh21 : actSite (invLift g) (shiftSite (shiftSite y ν₂) ν₁) =
      if getS4 g.2.2.2.2 μ₁ then shiftSite (actSite (invLift g) (shiftSite y ν₂)) μ₁
      else unShiftSite (actSite (invLift g) (shiftSite y ν₂)) μ₁ :=
    actSite_inv_shiftSite hg (shiftSite y ν₂) ν₁
  cases hs1 : getS4 g.2.2.2.2 μ₁ <;> cases hs2 : getS4 g.2.2.2.2 μ₂
  · have hxb : xb = unShiftSite (unShiftSite x₀ μ₁) μ₂ := by simp [xb, x₁, hs1, hs2]
    have hx1 : unShiftSite x₀ μ₁ = shiftSite xb μ₂ := by rw [hxb, shiftSite_unShiftSite]
    have hx2 : unShiftSite x₀ μ₂ = shiftSite xb μ₁ := by
      rw [hxb, unShiftSite_comm x₀ μ₁ μ₂, shiftSite_unShiftSite]
    simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hsh1 hsh21
    simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hsh2 hsh12
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsh12, hsh21, hsh1, hsh2]
    have h12' : unShiftSite (unShiftSite x₀ μ₁) μ₂ = xb := hxb.symm
    have h21' : unShiftSite (unShiftSite x₀ μ₂) μ₁ = xb := by rw [unShiftSite_comm, hxb]
    rw [h12', h21', hx1, hx2, ← quatMatRe_conj_sun2' (V (xb, μ₁) * V (shiftSite xb μ₁, μ₂))]
    congr 1; apply congrArg Subtype.val; dsimp [Pbase]; group
  · have hxb : xb = unShiftSite x₀ μ₁ := by simp [xb, x₁, hs1, hs2]
    have hx0 : x₀ = shiftSite xb μ₁ := by rw [hxb, shiftSite_unShiftSite]
    simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hsh1 hsh21
    simp only [hs2, ↓reduceIte] at hsh2
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsh21, hsh1, hsh2]
    have h21' : unShiftSite (shiftSite x₀ μ₂) μ₁ = shiftSite xb μ₂ := by
      rw [hx0, shiftSite_comm xb μ₁ μ₂, unShiftSite_shiftSite]
    rw [h21', ← hxb, hx0, ← quatMatRe_conj_sun2' (V (xb, μ₁)), ← quatMatRe_conjTranspose,
      ← sun2_inv_val]
    congr 1; apply congrArg Subtype.val; dsimp [Pbase]; group
  · have hxb : xb = unShiftSite x₀ μ₂ := by simp [xb, x₁, hs1, hs2]
    have hx0 : x₀ = shiftSite xb μ₂ := by rw [hxb, shiftSite_unShiftSite]
    simp only [hs1, ↓reduceIte] at hsh1
    simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hsh2 hsh12
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsh12, hsh1, hsh2]
    have h12' : unShiftSite (shiftSite x₀ μ₁) μ₂ = shiftSite xb μ₁ := by
      rw [hx0, shiftSite_comm xb μ₂ μ₁, unShiftSite_shiftSite]
    rw [h12', ← hxb, hx0, ← quatMatRe_conj_sun2' (V (xb, μ₂)), ← quatMatRe_conjTranspose,
      ← sun2_inv_val]
    congr 1; apply congrArg Subtype.val; dsimp [Pbase]; group
  · have hxb : xb = x₀ := by simp [xb, x₁, hs1, hs2]
    simp only [hs1, ↓reduceIte] at hsh1
    simp only [hs2, ↓reduceIte] at hsh2
    simp only [↓reduceIte]
    rw [hsh1, hsh2, ← hxb]

theorem plaquetteDefectTorus4D_actConfig {L : ℕ} {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (U : GaugeConfig 2 (isoTorus4D L)) (p : Plaquette4D (isoTorus4D L)) :
    plaquetteDefectTorus4D (actConfig g (valid_of_mem_spin4Lifts hg) U) p =
      plaquetteDefectTorus4D U (pullbackPlaquette g (valid_of_mem_spin4Lifts hg) p) := by
  unfold actConfig
  rw [plaquetteDefectTorus4D_actGeom hg]
  unfold plaquetteDefectTorus4D
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem wilsonDefectActionTorus4D_actConfig {L : ℕ} [NeZero L]
    {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (U : GaugeConfig 2 (isoTorus4D L)) :
    wilsonDefectActionTorus4D (actConfig g (valid_of_mem_spin4Lifts hg) U) =
      wilsonDefectActionTorus4D U := by
  have hvg := valid_of_mem_spin4Lifts hg
  have hinv_mem := (invLift_mem_of_mem hg).1
  have hvgi := valid_of_mem_spin4Lifts hinv_mem
  let e : Plaquette4D (isoTorus4D L) ≃ Plaquette4D (isoTorus4D L) :=
    { toFun := pullbackPlaquette g hvg
      invFun := pullbackPlaquette (invLift g) hvgi
      left_inv := pullbackPlaquette_inv_cancel hg
      right_inv := fun q => by
        have h := pullbackPlaquette_inv_cancel hinv_mem q
        simpa only [(invLift_mem_of_mem hg).2] using h }
  unfold wilsonDefectActionTorus4D wilsonAction
  rw [one_mul, one_mul]
  change (∑ p : Plaquette4D (isoTorus4D L),
      plaquetteDefectTorus4D (actConfig g hvg U) p) =
    ∑ p : Plaquette4D (isoTorus4D L), plaquetteDefectTorus4D U p
  simp_rw [plaquetteDefectTorus4D_actConfig hg U]
  exact e.sum_comp (plaquetteDefectTorus4D U)

theorem continuous_actConfig {L : ℕ} (g : SpinLiftData) (hg : isValidSpinLift g = true) :
    Continuous (actConfig g hg : GaugeConfig 2 (isoTorus4D L) → GaugeConfig 2 (isoTorus4D L)) := by
  apply continuous_pi
  intro e
  unfold actConfig actGeom gaugeTransform
  dsimp only
  set μ := getP4 g.2.2.2.1 e.2
  cases getS4 g.2.2.2.2 μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (((continuous_const.mul (continuous_apply _)).mul continuous_const)).inv
  · simp only [↓reduceIte]
    exact (continuous_const.mul (continuous_apply _)).mul continuous_const

/-- The compact space of `Spin4Hurwitz`-equivariant `SU(2)` configurations on `(ℤ / L ℤ)⁴`. -/
def EquivConfigs (L : ℕ) : Set (GaugeConfig 2 (isoTorus4D L)) :=
  { U | ∀ (g : SpinLiftData) (hg : g ∈ spin4LiftsList),
      actConfig g (valid_of_mem_spin4Lifts hg) U = U }

theorem isClosed_equivConfigs (L : ℕ) : IsClosed (EquivConfigs L) := by
  have heq : EquivConfigs L =
      ⋂ g : { g : SpinLiftData // g ∈ spin4LiftsList },
        { U : GaugeConfig 2 (isoTorus4D L) |
          actConfig g.1 (valid_of_mem_spin4Lifts g.2) U = U } := by
    ext U
    simp [EquivConfigs]
  rw [heq]
  refine isClosed_iInter fun g => ?_
  exact isClosed_eq (continuous_actConfig g.1 _) continuous_id

theorem isCompact_equivConfigs (L : ℕ) : IsCompact (EquivConfigs L) :=
  (isClosed_equivConfigs L).isCompact

/-! ## Section 4: Rational 3-Shell Trial Configuration and Compact Equivariant Attainment -/

def qImZ (a : QuatInt) : QuatInt := (0, a.2.1, a.2.2.1, a.2.2.2)

def getQZ (a : QuatInt) : Fin 4 → ℤ
  | 0 => a.1
  | 1 => a.2.1
  | 2 => a.2.2.1
  | 3 => a.2.2.2

def mkQZ (f : Fin 4 → ℤ) : QuatInt := (f 0, f 1, f 2, f 3)

def actQuatZ (g : SpinLiftData) (x : QuatInt) : QuatInt :=
  mkQZ fun ν =>
    let μ := getP4 g.2.2.2.1 ν
    if getS4 g.2.2.2.2 μ then getQZ x μ else -getQZ x μ

private theorem actQuatZ_axisQZ_all :
    spin4LiftsList.all (fun g =>
      ([0, 1, 2, 3] : List (Fin 4)).all (fun μ =>
        qMulZ (qMulZ g.1 (axisQZ μ)) (qConjZ g.2.1) ==
          qScaleZ 4 (actQuatZ g (axisQZ μ)))) = true := by decide

private theorem qMulZ_qAddZ_left (a₁ a₂ b : QuatInt) :
    qMulZ (qAddZ a₁ a₂) b = qAddZ (qMulZ a₁ b) (qMulZ a₂ b) := by
  ext <;> simp [qMulZ, qAddZ] <;> ring

private theorem qMulZ_qAddZ_right (a b₁ b₂ : QuatInt) :
    qMulZ a (qAddZ b₁ b₂) = qAddZ (qMulZ a b₁) (qMulZ a b₂) := by
  ext <;> simp [qMulZ, qAddZ] <;> ring

private theorem qScaleZ_qAddZ (c : ℤ) (a b : QuatInt) :
    qScaleZ c (qAddZ a b) = qAddZ (qScaleZ c a) (qScaleZ c b) := by
  ext <;> simp [qScaleZ, qAddZ] <;> ring

private theorem actQuatZ_qAddZ (g : SpinLiftData) (a b : QuatInt) :
    actQuatZ g (qAddZ a b) = qAddZ (actQuatZ g a) (actQuatZ g b) := by
  have hc : ∀ μ : Fin 4,
      (if getS4 g.2.2.2.2 μ then getQZ (qAddZ a b) μ else -getQZ (qAddZ a b) μ) =
      (if getS4 g.2.2.2.2 μ then getQZ a μ else -getQZ a μ) +
      (if getS4 g.2.2.2.2 μ then getQZ b μ else -getQZ b μ) := by
    intro μ; fin_cases μ <;> cases getS4 g.2.2.2.2 _ <;> simp [getQZ, qAddZ] <;> ring
  unfold actQuatZ mkQZ qAddZ
  exact Prod.ext (hc _) (Prod.ext (hc _) (Prod.ext (hc _) (hc _)))

private theorem actQuatZ_qScaleZ (g : SpinLiftData) (c : ℤ) (a : QuatInt) :
    actQuatZ g (qScaleZ c a) = qScaleZ c (actQuatZ g a) := by
  have hc : ∀ μ : Fin 4,
      (if getS4 g.2.2.2.2 μ then getQZ (qScaleZ c a) μ else -getQZ (qScaleZ c a) μ) =
      c * (if getS4 g.2.2.2.2 μ then getQZ a μ else -getQZ a μ) := by
    intro μ; fin_cases μ <;> cases getS4 g.2.2.2.2 _ <;> simp [getQZ, qScaleZ]
  unfold actQuatZ mkQZ qScaleZ
  exact Prod.ext (hc _) (Prod.ext (hc _) (Prod.ext (hc _) (hc _)))

theorem qMulZ_conj_eq_actQuatZ {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x : QuatInt) :
    qMulZ (qMulZ g.1 x) (qConjZ g.2.1) = qScaleZ 4 (actQuatZ g x) := by
  have hax : ∀ μ : Fin 4,
      qMulZ (qMulZ g.1 (axisQZ μ)) (qConjZ g.2.1) = qScaleZ 4 (actQuatZ g (axisQZ μ)) := by
    intro μ
    have h1 := List.all_eq_true.mp actQuatZ_axisQZ_all g hg
    have h2 := List.all_eq_true.mp h1 μ (by fin_cases μ <;> decide)
    exact beq_iff_eq.mp h2
  have hx : x = qAddZ (qAddZ (qScaleZ x.1 (axisQZ 0)) (qScaleZ x.2.1 (axisQZ 1)))
      (qAddZ (qScaleZ x.2.2.1 (axisQZ 2)) (qScaleZ x.2.2.2 (axisQZ 3))) := by
    ext <;> simp [qAddZ, qScaleZ, axisQZ]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [qMulZ_qAddZ_right, qMulZ_qAddZ_left, qMulZ_qScaleZ_right, qMulZ_qScaleZ_left,
    hax 0, hax 1, hax 2, hax 3, actQuatZ_qAddZ, actQuatZ_qScaleZ, qScaleZ_qAddZ, qScaleZ_qScaleZ]
  refine Prod.ext (by simp [qAddZ, qScaleZ]; ring)
    (Prod.ext (by simp [qAddZ, qScaleZ]; ring)
      (Prod.ext (by simp [qAddZ, qScaleZ]; ring) (by simp [qAddZ, qScaleZ]; ring)))

theorem qNormSqZ_qScaleZ (c : ℤ) (a : QuatInt) :
    qNormSqZ (qScaleZ c a) = c ^ 2 * qNormSqZ a := by
  unfold qNormSqZ qScaleZ; ring

theorem qNormSqZ_actQuatZ {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x : QuatInt) :
    qNormSqZ (actQuatZ g x) = qNormSqZ x := by
  have hv := valid_of_mem_spin4Lifts hg
  have h := congrArg qNormSqZ (qMulZ_conj_eq_actQuatZ hg x)
  rw [qNormSqZ_mul, qNormSqZ_mul, qNormSqZ_conj, normSq_a_of_valid hv, normSq_b_of_valid hv,
    qNormSqZ_qScaleZ] at h
  linarith

theorem qNormSqZ_eq_zero_iff (x : QuatInt) :
    qNormSqZ x = 0 ↔ x = (0, 0, 0, 0) := by
  constructor
  · intro h
    unfold qNormSqZ at h
    exact Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (Prod.ext (by nlinarith) (by nlinarith)))
  · rintro rfl; rfl

theorem actQuatZ_eq_zero_iff {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x : QuatInt) :
    actQuatZ g x = (0, 0, 0, 0) ↔ x = (0, 0, 0, 0) := by
  rw [← qNormSqZ_eq_zero_iff, ← qNormSqZ_eq_zero_iff, qNormSqZ_actQuatZ hg]

theorem qMulZ_rel_actQuatZ {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x y : QuatInt) :
    qScaleZ 4 (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y)) =
      qMulZ (qMulZ g.2.1 (qMulZ (qConjZ x) y)) (qConjZ g.2.1) := by
  have hv := valid_of_mem_spin4Lifts hg
  have hca := (qMulZ_conj_self_of_normSq4 (normSq_a_of_valid hv)).1
  apply qScaleZ_inj (by decide : (4 : ℤ) ≠ 0)
  calc qScaleZ 4 (qScaleZ 4 (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y)))
      = qMulZ (qConjZ (qScaleZ 4 (actQuatZ g x))) (qScaleZ 4 (actQuatZ g y)) := by
          rw [qConjZ_qScaleZ, qMulZ_qScaleZ_left, qMulZ_qScaleZ_right, qScaleZ_qScaleZ]
    _ = qMulZ (qConjZ (qMulZ (qMulZ g.1 x) (qConjZ g.2.1)))
          (qMulZ (qMulZ g.1 y) (qConjZ g.2.1)) := by
          rw [← qMulZ_conj_eq_actQuatZ hg x, ← qMulZ_conj_eq_actQuatZ hg y]
    _ = qMulZ g.2.1 (qMulZ (qConjZ x) (qMulZ (qMulZ (qConjZ g.1) g.1) (qMulZ y (qConjZ g.2.1)))) := by
          have hcc : qConjZ (qConjZ g.2.1) = g.2.1 := by ext <;> simp [qConjZ]
          rw [qConjZ_mul, qConjZ_mul, hcc]
          simp only [qMulZ_assoc]
    _ = qScaleZ 4 (qMulZ (qMulZ g.2.1 (qMulZ (qConjZ x) y)) (qConjZ g.2.1)) := by
          rw [hca]
          refine Prod.ext (by simp [qMulZ, qScaleZ]; ring)
            (Prod.ext (by simp [qMulZ, qScaleZ]; ring)
              (Prod.ext (by simp [qMulZ, qScaleZ]; ring) (by simp [qMulZ, qScaleZ]; ring)))

theorem qImZ_actQuatZ_mul {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x y : QuatInt) :
    qScaleZ 4 (qImZ (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y))) =
      qMulZ (qMulZ g.2.1 (qImZ (qMulZ (qConjZ x) y))) (qConjZ g.2.1) := by
  have h := congrArg qImZ (qMulZ_rel_actQuatZ hg x y)
  have hl : qImZ (qScaleZ 4 (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y))) =
      qScaleZ 4 (qImZ (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y))) := by
    ext <;> simp [qImZ, qScaleZ]
  have hr : ∀ b w : QuatInt,
      qImZ (qMulZ (qMulZ b w) (qConjZ b)) = qMulZ (qMulZ b (qImZ w)) (qConjZ b) := by
    intro b w; ext <;> simp [qImZ, qMulZ, qConjZ] <;> ring
  rw [hl, hr] at h
  exact h

theorem qNormSqZ_qImZ_actQuatZ_mul {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x y : QuatInt) :
    qNormSqZ (qImZ (qMulZ (qConjZ (actQuatZ g x)) (actQuatZ g y))) =
      qNormSqZ (qImZ (qMulZ (qConjZ x) y)) := by
  have hv := valid_of_mem_spin4Lifts hg
  have h := congrArg qNormSqZ (qImZ_actQuatZ_mul hg x y)
  rw [qNormSqZ_qScaleZ, qNormSqZ_mul, qNormSqZ_mul, qNormSqZ_conj, normSq_b_of_valid hv] at h
  linarith


def dTrial : ℤ := 52065

def alphaTrial : ℤ → ℤ
  | 1 => 63 * 801
  | 2 => 799 * 65
  | _ => 52065

def betaTrial : ℤ → ℤ
  | 1 => 16 * 801
  | 2 => 40 * 65
  | _ => 0

def trialLinkBox (x y : QuatInt) : QuatInt :=
  if x = (0, 0, 0, 0) then
    if qNormSqZ y = 1 then qScaleZ dTrial y else (dTrial, 0, 0, 0)
  else if y = (0, 0, 0, 0) then
    if qNormSqZ x = 1 then qScaleZ dTrial (qConjZ x) else (dTrial, 0, 0, 0)
  else
    let im := qImZ (qMulZ (qConjZ x) y)
    let r2 := qNormSqZ im
    if r2 = 1 ∨ r2 = 2 then
      qAddZ (alphaTrial r2, 0, 0, 0) (qScaleZ (betaTrial r2) im)
    else
      (dTrial, 0, 0, 0)

theorem trialLinkBox_normSq (x y : QuatInt) :
    qNormSqZ (trialLinkBox x y) = dTrial ^ 2 := by
  unfold trialLinkBox
  dsimp only
  split_ifs with hx hy1 hy hx1 hr
  · rw [qNormSqZ_qScaleZ, hy1]; ring
  · simp [qNormSqZ]
  · rw [qNormSqZ_qScaleZ, qNormSqZ_conj, hx1]; ring
  · simp [qNormSqZ]
  · have him : ∀ a b : ℤ, ∀ w : QuatInt,
        qNormSqZ (qAddZ (a, 0, 0, 0) (qScaleZ b (qImZ w))) =
          a ^ 2 + b ^ 2 * qNormSqZ (qImZ w) := by
      intro a b w; simp [qNormSqZ, qAddZ, qScaleZ, qImZ]; ring
    rw [him]
    rcases hr with h1 | h2
    · rw [h1]; norm_num [alphaTrial, betaTrial, dTrial]
    · rw [h2]; norm_num [alphaTrial, betaTrial, dTrial]
  · simp [qNormSqZ]

theorem trialLinkBox_swap (x y : QuatInt) :
    trialLinkBox y x = qConjZ (trialLinkBox x y) := by
  have him_swap : qImZ (qMulZ (qConjZ y) x) = qConjZ (qImZ (qMulZ (qConjZ x) y)) := by
    ext <;> simp [qImZ, qMulZ, qConjZ] <;> ring
  by_cases hx : x = (0, 0, 0, 0)
  · by_cases hy : y = (0, 0, 0, 0)
    · subst hx hy; decide
    · subst hx
      unfold trialLinkBox
      simp only [hy, ↓reduceIte]
      split_ifs <;> ext <;> simp [qConjZ, qScaleZ]
  · by_cases hy : y = (0, 0, 0, 0)
    · subst hy
      unfold trialLinkBox
      simp only [hx, ↓reduceIte]
      split_ifs <;> ext <;> simp [qConjZ, qScaleZ]
    · unfold trialLinkBox
      simp only [hx, hy, ↓reduceIte]
      rw [him_swap, qNormSqZ_conj]
      split_ifs with hr
      · ext <;> simp [qAddZ, qScaleZ, qConjZ]
      · rfl

theorem trialLinkBox_actQuatZ {g : SpinLiftData} (hg : g ∈ spin4LiftsList) (x y : QuatInt)
    (hx0 : x = (0, 0, 0, 0) → qNormSqZ y = 1)
    (hy0 : y = (0, 0, 0, 0) → qNormSqZ x = 1) :
    qScaleZ 4 (trialLinkBox (actQuatZ g x) (actQuatZ g y)) =
      qMulZ (qMulZ (if x = (0, 0, 0, 0) then g.1 else g.2.1) (trialLinkBox x y))
        (qConjZ (if y = (0, 0, 0, 0) then g.1 else g.2.1)) := by
  have hv := valid_of_mem_spin4Lifts hg
  have hcb := (qMulZ_conj_self_of_normSq4 (normSq_b_of_valid hv)).2
  have hreal_b : ∀ c : ℤ, qMulZ (qMulZ g.2.1 (c, 0, 0, 0)) (qConjZ g.2.1) = (4 * c, 0, 0, 0) := by
    intro c
    have h1 : (c, (0 : ℤ), (0 : ℤ), (0 : ℤ)) = qScaleZ c (1, 0, 0, 0) := by simp [qScaleZ]
    have h2 : qMulZ g.2.1 (1, 0, 0, 0) = g.2.1 := by ext <;> simp [qMulZ]
    rw [h1, qMulZ_qScaleZ_right, qMulZ_qScaleZ_left, h2, hcb]
    simp [qScaleZ, mul_comm]
  have hax0 : actQuatZ g (0, 0, 0, 0) = (0, 0, 0, 0) := by
    have hc : ∀ μ : Fin 4, getQZ (0, 0, 0, 0) μ = 0 := by intro μ; fin_cases μ <;> rfl
    unfold actQuatZ mkQZ
    simp [hc]
  by_cases hx : x = (0, 0, 0, 0)
  · have hy1 : qNormSqZ y = 1 := hx0 hx
    have hy : y ≠ (0, 0, 0, 0) := by
      intro h0; rw [h0] at hy1; norm_num [qNormSqZ] at hy1
    have hay1 : qNormSqZ (actQuatZ g y) = 1 := by rw [qNormSqZ_actQuatZ hg y, hy1]
    unfold trialLinkBox
    simp only [hx, hy, hax0, hy1, hay1, ↓reduceIte]
    rw [qScaleZ_qScaleZ, mul_comm 4 dTrial, ← qScaleZ_qScaleZ, ← qMulZ_conj_eq_actQuatZ hg y,
      qMulZ_qScaleZ_right, qMulZ_qScaleZ_left]
  · by_cases hy : y = (0, 0, 0, 0)
    · have hx1 : qNormSqZ x = 1 := hy0 hy
      have hax : actQuatZ g x ≠ (0, 0, 0, 0) := mt (actQuatZ_eq_zero_iff hg x).mp hx
      have hax1 : qNormSqZ (actQuatZ g x) = 1 := by rw [qNormSqZ_actQuatZ hg x, hx1]
      unfold trialLinkBox
      simp only [hx, hy, hax, hax0, hx1, hax1, ↓reduceIte]
      have hcc : qConjZ (qMulZ (qMulZ g.1 x) (qConjZ g.2.1)) =
          qMulZ (qMulZ g.2.1 (qConjZ x)) (qConjZ g.1) := by
        have hbb : qConjZ (qConjZ g.2.1) = g.2.1 := by ext <;> simp [qConjZ]
        rw [qConjZ_mul, qConjZ_mul, hbb, qMulZ_assoc]
      rw [qScaleZ_qScaleZ, mul_comm 4 dTrial, ← qScaleZ_qScaleZ, ← qConjZ_qScaleZ,
        ← qMulZ_conj_eq_actQuatZ hg x, hcc, qMulZ_qScaleZ_right, qMulZ_qScaleZ_left]
    · have hax : actQuatZ g x ≠ (0, 0, 0, 0) := mt (actQuatZ_eq_zero_iff hg x).mp hx
      have hay : actQuatZ g y ≠ (0, 0, 0, 0) := mt (actQuatZ_eq_zero_iff hg y).mp hy
      unfold trialLinkBox
      simp only [hx, hy, hax, hay, ↓reduceIte]
      rw [qNormSqZ_qImZ_actQuatZ_mul hg x y]
      split_ifs with hr
      · rw [qScaleZ_qAddZ, qMulZ_qAddZ_right, qMulZ_qAddZ_left, hreal_b,
          qScaleZ_qScaleZ, mul_comm 4, ← qScaleZ_qScaleZ, qImZ_actQuatZ_mul hg x y,
          qMulZ_qScaleZ_right, qMulZ_qScaleZ_left]
        rfl
      · simpa [qScaleZ] using (hreal_b dTrial).symm


def decode3 {L : ℕ} (u : ZMod L) : Option ℤ :=
  if u = 0 then some 0
  else if u = 1 then some 1
  else if u = -1 then some (-1)
  else none

def decodeSite3 {L : ℕ} (x : Site4D (isoTorus4D L)) : Option QuatInt :=
  match decode3 (x 0), decode3 (x 1), decode3 (x 2), decode3 (x 3) with
  | some a0, some a1, some a2, some a3 => some (a0, a1, a2, a3)
  | _, _, _, _ => none

def trialQuatTorus {L : ℕ} (e : Link4D (isoTorus4D L)) : QuatInt :=
  match decodeSite3 e.1, decodeSite3 (shiftSite e.1 e.2) with
  | some x, some y => trialLinkBox x y
  | _, _ => (dTrial, 0, 0, 0)

theorem trialQuatTorus_normSq {L : ℕ} (e : Link4D (isoTorus4D L)) :
    qNormSqZ (trialQuatTorus e) = dTrial ^ 2 := by
  unfold trialQuatTorus
  cases decodeSite3 e.1 <;> cases decodeSite3 (shiftSite e.1 e.2)
  · rfl
  · rfl
  · rfl
  · exact trialLinkBox_normSq _ _

/-- Rational 3-shell `SU(2)` trial configuration on `(ℤ / L ℤ)⁴`. -/
noncomputable def trialConfig (L : ℕ) : GaugeConfig 2 (isoTorus4D L) :=
  fun e => mkSU2Z dTrial (by decide) (trialQuatTorus e) (trialQuatTorus_normSq e)

private theorem zmod_val_zero' {L : ℕ} (_hL : 4 ≤ L) : (0 : ZMod L).val = 0 := by
  have : NeZero L := ⟨by omega⟩
  exact ZMod.val_zero

private theorem zmod_val_one' {L : ℕ} (hL : 4 ≤ L) : (1 : ZMod L).val = 1 := by
  rw [← Nat.cast_one]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem zmod_val_two' {L : ℕ} (hL : 4 ≤ L) : (2 : ZMod L).val = 2 := by
  have h2 : (2 : ZMod L) = ((2 : ℕ) : ZMod L) := by norm_num
  rw [h2]
  exact ZMod.val_natCast_of_lt (by omega)

private theorem zmod_val_neg_one' {L : ℕ} (hL : 4 ≤ L) : (-1 : ZMod L).val = L - 1 := by
  have heq : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
    apply add_right_cancel (b := (1 : ZMod L))
    rw [neg_add_cancel]
    have h1 : ((L - 1 : ℕ) : ZMod L) + 1 = ((L - 1 + 1 : ℕ) : ZMod L) := by push_cast; rfl
    rw [h1, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  rw [heq, ZMod.val_natCast_of_lt (by omega)]

private theorem zmod_val_neg_two' {L : ℕ} (hL : 4 ≤ L) : (-2 : ZMod L).val = L - 2 := by
  have heq : (-2 : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by
    apply add_right_cancel (b := (2 : ZMod L))
    rw [neg_add_cancel]
    have h2 : ((L - 2 : ℕ) : ZMod L) + 2 = ((L - 2 + 2 : ℕ) : ZMod L) := by push_cast; rfl
    rw [h2, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  rw [heq, ZMod.val_natCast_of_lt (by omega)]

private theorem zmod_distinct_basic {L : ℕ} (hL : 4 ≤ L) :
    (1 : ZMod L) ≠ 0 ∧ (-1 : ZMod L) ≠ 0 ∧ (-1 : ZMod L) ≠ 1 ∧
    (2 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 1 ∧ (2 : ZMod L) ≠ -1 ∧
    (-2 : ZMod L) ≠ 0 ∧ (-2 : ZMod L) ≠ 1 ∧ (-2 : ZMod L) ≠ -1 := by
  have v0 := zmod_val_zero' hL
  have v1 := zmod_val_one' hL
  have v2 := zmod_val_two' hL
  have vm1 := zmod_val_neg_one' hL
  have vm2 := zmod_val_neg_two' hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; have hv := congrArg ZMod.val h; omega)

private theorem decode3_zero {L : ℕ} : decode3 (0 : ZMod L) = some 0 := by
  simp [decode3]

private theorem decode3_one {L : ℕ} (hL : 4 ≤ L) : decode3 (1 : ZMod L) = some 1 := by
  obtain ⟨h10, _⟩ := zmod_distinct_basic hL
  simp [decode3, h10]

private theorem decode3_neg_one {L : ℕ} (hL : 4 ≤ L) : decode3 (-1 : ZMod L) = some (-1) := by
  obtain ⟨_, hm10, hm11, _⟩ := zmod_distinct_basic hL
  simp [decode3, hm10, hm11]

private theorem decode3_neg {L : ℕ} (hL : 4 ≤ L) (u : ZMod L) :
    decode3 (-u) = (decode3 u).map Neg.neg := by
  obtain ⟨h10, hm10, hm11, _⟩ := zmod_distinct_basic hL
  by_cases h0 : u = 0
  · subst h0; simp [decode3]
  · by_cases h1 : u = 1
    · subst h1; simp [decode3, h10, hm10, hm11]
    · by_cases hm1 : u = -1
      · subst hm1; simp [decode3, h10, hm10, hm11]
      · have hn0 : -u ≠ 0 := by simpa using h0
        have hn1 : -u ≠ 1 := fun h => hm1 (by linear_combination -h)
        have hnm1 : -u ≠ -1 := fun h => h1 (by linear_combination -h)
        simp [decode3, h0, h1, hm1, hn0, hn1, hnm1]

private theorem decodeSite3_actSite_of_some {L : ℕ} (hL : 4 ≤ L) (g : SpinLiftData)
    {x : Site4D (isoTorus4D L)} {q : QuatInt} (hq : decodeSite3 x = some q) :
    decodeSite3 (actSite g x) = some (actQuatZ g q) := by
  unfold decodeSite3 at hq
  rcases h0 : decode3 (x 0) with _ | a0
  · simp [h0] at hq
  rcases h1 : decode3 (x 1) with _ | a1
  · simp [h0, h1] at hq
  rcases h2 : decode3 (x 2) with _ | a2
  · simp [h0, h1, h2] at hq
  rcases h3 : decode3 (x 3) with _ | a3
  · simp [h0, h1, h2, h3] at hq
  simp only [h0, h1, h2, h3, Option.some.injEq] at hq
  subst hq
  have hget : ∀ μ : Fin 4, decode3 (x μ) = some (getQZ (a0, a1, a2, a3) μ) := by
    intro μ; fin_cases μ <;> assumption
  have hcoord : ∀ ν : Fin 4,
      decode3 (actSite g x ν) =
        some (let μ := getP4 g.2.2.2.1 ν
              if getS4 g.2.2.2.2 μ then getQZ (a0, a1, a2, a3) μ
              else -getQZ (a0, a1, a2, a3) μ) := by
    intro ν
    unfold actSite
    dsimp only
    cases getS4 g.2.2.2.2 (getP4 g.2.2.2.1 ν)
    · simp only [Bool.false_eq_true, ↓reduceIte, decode3_neg hL, hget]; rfl
    · simp only [↓reduceIte, hget]
  unfold decodeSite3
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  rfl

private theorem decodeSite3_actSite {L : ℕ} (hL : 4 ≤ L) {g : SpinLiftData}
    (hg : g ∈ spin4LiftsList) (x : Site4D (isoTorus4D L)) :
    decodeSite3 (actSite g x) = (decodeSite3 x).map (actQuatZ g) := by
  cases hx : decodeSite3 x with
  | some q => exact decodeSite3_actSite_of_some hL g hx
  | none =>
      simp only [Option.map_none]
      cases hy : decodeSite3 (actSite g x) with
      | none => rfl
      | some q' =>
          have hback := decodeSite3_actSite_of_some hL (invLift g) hy
          rw [(actSite_inv_cancel hg x).1, hx] at hback
          cases hback

private theorem decode3_eq_some_zero_iff {L : ℕ} (u : ZMod L) :
    decode3 u = some 0 ↔ u = 0 := by
  constructor
  · intro h
    unfold decode3 at h
    split_ifs at h with h0 h1 hm1
    · exact h0
    · cases h
    · cases h
  · rintro rfl; exact decode3_zero

private theorem decodeSite3_zero {L : ℕ} :
    decodeSite3 (0 : Site4D (isoTorus4D L)) = some (0, 0, 0, 0) := by
  unfold decodeSite3
  have hz : ∀ μ : Fin 4, decode3 ((0 : Site4D (isoTorus4D L)) μ) = some 0 :=
    fun _ => decode3_zero
  rw [hz 0, hz 1, hz 2, hz 3]

private theorem decodeSite3_eq_zero_iff {L : ℕ} (x : Site4D (isoTorus4D L)) :
    decodeSite3 x = some (0, 0, 0, 0) ↔ x = 0 := by
  constructor
  · intro h
    unfold decodeSite3 at h
    rcases h0 : decode3 (x 0) with _ | a0
    · simp [h0] at h
    rcases h1 : decode3 (x 1) with _ | a1
    · simp [h0, h1] at h
    rcases h2 : decode3 (x 2) with _ | a2
    · simp [h0, h1, h2] at h
    rcases h3 : decode3 (x 3) with _ | a3
    · simp [h0, h1, h2, h3] at h
    simp only [h0, h1, h2, h3, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    ext μ
    fin_cases μ
    · exact (decode3_eq_some_zero_iff _).mp h0
    · exact (decode3_eq_some_zero_iff _).mp h1
    · exact (decode3_eq_some_zero_iff _).mp h2
    · exact (decode3_eq_some_zero_iff _).mp h3
  · rintro rfl; exact decodeSite3_zero

private theorem decodeSite3_shiftSite_zero {L : ℕ} (hL : 4 ≤ L) (μ : Fin 4) :
    decodeSite3 (shiftSite (0 : Site4D (isoTorus4D L)) μ) = some (axisQZ μ) := by
  fin_cases μ <;>
    simp [decodeSite3, shiftSite, Function.update, decode3_zero, decode3_one hL, axisQZ]

private theorem decodeSite3_unShiftSite_zero {L : ℕ} (hL : 4 ≤ L) (μ : Fin 4) :
    decodeSite3 (unShiftSite (0 : Site4D (isoTorus4D L)) μ) = some (qNegZ (axisQZ μ)) := by
  fin_cases μ <;>
    simp [decodeSite3, unShiftSite, Function.update, decode3_zero, decode3_neg_one hL,
      axisQZ, qNegZ]

private theorem link_decodeSite3_origin_props {L : ℕ} (hL : 4 ≤ L)
    (z : Site4D (isoTorus4D L)) (μ : Fin 4) :
    (z = 0 → ∃ qy, decodeSite3 (shiftSite z μ) = some qy ∧ qNormSqZ qy = 1) ∧
    (shiftSite z μ = 0 → ∃ qx, decodeSite3 z = some qx ∧ qNormSqZ qx = 1) := by
  constructor
  · rintro rfl
    refine ⟨axisQZ μ, decodeSite3_shiftSite_zero hL μ, ?_⟩
    fin_cases μ <;> decide
  · intro hsh
    have hz : z = unShiftSite (0 : Site4D (isoTorus4D L)) μ := by
      rw [← hsh, unShiftSite_shiftSite]
    rw [hz]
    refine ⟨qNegZ (axisQZ μ), decodeSite3_unShiftSite_zero hL μ, ?_⟩
    fin_cases μ <;> decide

theorem trialConfig_mem_equivConfigs {L : ℕ} (hL : 4 ≤ L) :
    trialConfig L ∈ EquivConfigs L := by
  intro g hg
  have hvg := valid_of_mem_spin4Lifts hg
  have hcb := (qMulZ_conj_self_of_normSq4 (normSq_b_of_valid hvg)).2
  have hreal_b : qMulZ (qMulZ g.2.1 (dTrial, 0, 0, 0)) (qConjZ g.2.1) = (4 * dTrial, 0, 0, 0) := by
    have h1 : (dTrial, (0 : ℤ), (0 : ℤ), (0 : ℤ)) = qScaleZ dTrial (1, 0, 0, 0) := by simp [qScaleZ]
    have h2 : qMulZ g.2.1 (1, 0, 0, 0) = g.2.1 := by ext <;> simp [qMulZ]
    rw [h1, qMulZ_qScaleZ_right, qMulZ_qScaleZ_left, h2, hcb]
    simp [qScaleZ, mul_comm]
  have hcc : ∀ A B C : QuatInt,
      qConjZ (qMulZ (qMulZ A B) (qConjZ C)) = qMulZ (qMulZ C (qConjZ B)) (qConjZ A) := by
    intro A B C
    have hcC : qConjZ (qConjZ C) = C := by ext <;> simp [qConjZ]
    rw [qConjZ_mul, qConjZ_mul, hcC, qMulZ_assoc]
  funext ⟨y, ν⟩
  unfold actConfig actGeom gaugeTransform
  dsimp only
  set μ := getP4 g.2.2.2.1 ν
  have hμ_perm : getP4 g.2.2.1 μ = ν := perm_right_inv_of_valid hvg ν
  cases hs : getS4 g.2.2.2.2 μ
  · -- Reversed link case: getS4 g.2.2.2.2 μ = false
    simp only [Bool.false_eq_true, ↓reduceIte]
    set z := actSite (invLift g) (shiftSite y ν)
    have hy_shift : shiftSite y ν = actSite g z := ((actSite_inv_cancel hg _).2).symm
    have hy_eq : y = actSite g (shiftSite z μ) := by
      have h1 : actSite g (shiftSite z μ) = unShiftSite (actSite g z) ν := by
        rw [actSite_shiftSite hg z μ]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hμ_perm]
      rw [h1, ← hy_shift, unShiftSite_shiftSite]
    obtain ⟨hz0_prop, hsz0_prop⟩ := link_decodeSite3_origin_props hL z μ
    have hdec_y : decodeSite3 y = (decodeSite3 (shiftSite z μ)).map (actQuatZ g) := by
      rw [hy_eq, decodeSite3_actSite hL hg]
    have hdec_sy : decodeSite3 (shiftSite y ν) = (decodeSite3 z).map (actQuatZ g) := by
      rw [hy_shift, decodeSite3_actSite hL hg]
    have hquat : qScaleZ 4 (trialQuatTorus (y, ν)) =
        qConjZ (qMulZ (qMulZ (if z = 0 then g.1 else g.2.1) (trialQuatTorus (z, μ)))
          (qConjZ (if shiftSite z μ = 0 then g.1 else g.2.1))) := by
      unfold trialQuatTorus
      dsimp only
      rw [hdec_y, hdec_sy]
      cases hdz : decodeSite3 z with
      | none =>
          have hz_ne : z ≠ 0 := fun h0 => by rw [h0, decodeSite3_zero] at hdz; cases hdz
          have hsz_ne : shiftSite z μ ≠ 0 := fun h0 => by
            obtain ⟨qx, hqx, _⟩ := hsz0_prop h0; rw [hqx] at hdz; cases hdz
          cases decodeSite3 (shiftSite z μ) <;>
            simp only [hz_ne, hsz_ne, ↓reduceIte, Option.map_none, Option.map_some, hreal_b] <;>
            simp [qScaleZ, qConjZ]
      | some qx =>
          cases hdsz : decodeSite3 (shiftSite z μ) with
          | none =>
              have hz_ne : z ≠ 0 := fun h0 => by
                obtain ⟨qy, hqy, _⟩ := hz0_prop h0; rw [hqy] at hdsz; cases hdsz
              have hsz_ne : shiftSite z μ ≠ 0 := fun h0 => by
                rw [h0, decodeSite3_zero] at hdsz; cases hdsz
              simp only [hz_ne, hsz_ne, ↓reduceIte, Option.map_none, Option.map_some, hreal_b]
              simp [qScaleZ, qConjZ]
          | some qy =>
              have hzx_iff : z = 0 ↔ qx = (0, 0, 0, 0) := by
                rw [← decodeSite3_eq_zero_iff, hdz, Option.some.injEq]
              have hszy_iff : shiftSite z μ = 0 ↔ qy = (0, 0, 0, 0) := by
                rw [← decodeSite3_eq_zero_iff, hdsz, Option.some.injEq]
              have hqy0 : qy = (0, 0, 0, 0) → qNormSqZ qx = 1 := fun h0 => by
                obtain ⟨qx', hqx', hn'⟩ := hsz0_prop (hszy_iff.mpr h0)
                rw [hdz] at hqx'; injection hqx' with hqx'; rwa [hqx']
              have hqx0 : qx = (0, 0, 0, 0) → qNormSqZ qy = 1 := fun h0 => by
                obtain ⟨qy', hqy', hn'⟩ := hz0_prop (hzx_iff.mpr h0)
                rw [hdsz] at hqy'; injection hqy' with hqy'; rwa [hqy']
              have hact := trialLinkBox_actQuatZ hg qy qx hqy0 hqx0
              rw [trialLinkBox_swap qx qy] at hact
              simp only [Option.map_some, hzx_iff, hszy_iff]
              rw [hcc, hact]
    have h2d2 : 2 * dTrial * 2 = dTrial * 4 := by ring
    unfold trialConfig siteGauge liftSU2A liftSU2B
    by_cases hsz0 : shiftSite z μ = 0 <;> by_cases hz0 : z = 0 <;>
      (simp only [hsz0, ↓reduceIte] at hquat ⊢
       simp only [hz0, ↓reduceIte] at hquat ⊢
       simp only [mkSU2Z_inv, mkSU2Z_mul]
       apply mkSU2Z_eq_of_scaled
       rw [h2d2, ← qScaleZ_qScaleZ, hquat])
  · -- Forward link case: getS4 g.2.2.2.2 μ = true
    simp only [↓reduceIte]
    set z := actSite (invLift g) y
    have hy_eq : y = actSite g z := ((actSite_inv_cancel hg _).2).symm
    have hy_shift : shiftSite y ν = actSite g (shiftSite z μ) := by
      rw [hy_eq, actSite_shiftSite hg z μ]
      simp only [hs, ↓reduceIte, hμ_perm]
    obtain ⟨hz0_prop, hsz0_prop⟩ := link_decodeSite3_origin_props hL z μ
    have hdec_y : decodeSite3 y = (decodeSite3 z).map (actQuatZ g) := by
      rw [hy_eq, decodeSite3_actSite hL hg]
    have hdec_sy : decodeSite3 (shiftSite y ν) = (decodeSite3 (shiftSite z μ)).map (actQuatZ g) := by
      rw [hy_shift, decodeSite3_actSite hL hg]
    have hquat : qScaleZ 4 (trialQuatTorus (y, ν)) =
        qMulZ (qMulZ (if z = 0 then g.1 else g.2.1) (trialQuatTorus (z, μ)))
          (qConjZ (if shiftSite z μ = 0 then g.1 else g.2.1)) := by
      unfold trialQuatTorus
      dsimp only
      rw [hdec_y, hdec_sy]
      cases hdz : decodeSite3 z with
      | none =>
          have hz_ne : z ≠ 0 := fun h0 => by rw [h0, decodeSite3_zero] at hdz; cases hdz
          have hsz_ne : shiftSite z μ ≠ 0 := fun h0 => by
            obtain ⟨qx, hqx, _⟩ := hsz0_prop h0; rw [hqx] at hdz; cases hdz
          cases decodeSite3 (shiftSite z μ) <;>
            simp only [hz_ne, hsz_ne, ↓reduceIte, Option.map_none, Option.map_some, hreal_b] <;>
            simp [qScaleZ]
      | some qx =>
          cases hdsz : decodeSite3 (shiftSite z μ) with
          | none =>
              have hz_ne : z ≠ 0 := fun h0 => by
                obtain ⟨qy, hqy, _⟩ := hz0_prop h0; rw [hqy] at hdsz; cases hdsz
              have hsz_ne : shiftSite z μ ≠ 0 := fun h0 => by
                rw [h0, decodeSite3_zero] at hdsz; cases hdsz
              simp only [hz_ne, hsz_ne, ↓reduceIte, Option.map_none, Option.map_some, hreal_b]
              simp [qScaleZ]
          | some qy =>
              have hzx_iff : z = 0 ↔ qx = (0, 0, 0, 0) := by
                rw [← decodeSite3_eq_zero_iff, hdz, Option.some.injEq]
              have hszy_iff : shiftSite z μ = 0 ↔ qy = (0, 0, 0, 0) := by
                rw [← decodeSite3_eq_zero_iff, hdsz, Option.some.injEq]
              have hqx0 : qx = (0, 0, 0, 0) → qNormSqZ qy = 1 := fun h0 => by
                obtain ⟨qy', hqy', hn'⟩ := hz0_prop (hzx_iff.mpr h0)
                rw [hdsz] at hqy'; injection hqy' with hqy'; rwa [hqy']
              have hqy0 : qy = (0, 0, 0, 0) → qNormSqZ qx = 1 := fun h0 => by
                obtain ⟨qx', hqx', hn'⟩ := hsz0_prop (hszy_iff.mpr h0)
                rw [hdz] at hqx'; injection hqx' with hqx'; rwa [hqx']
              have hact := trialLinkBox_actQuatZ hg qx qy hqx0 hqy0
              simp only [Option.map_some, hzx_iff, hszy_iff]
              exact hact
    have h2d2 : 2 * dTrial * 2 = dTrial * 4 := by ring
    unfold trialConfig siteGauge liftSU2A liftSU2B
    by_cases hsz0 : shiftSite z μ = 0 <;> by_cases hz0 : z = 0 <;>
      (simp only [hsz0, ↓reduceIte] at hquat ⊢
       simp only [hz0, ↓reduceIte] at hquat ⊢
       simp only [mkSU2Z_inv, mkSU2Z_mul]
       apply mkSU2Z_eq_of_scaled
       rw [h2d2, ← qScaleZ_qScaleZ, hquat])

def embB4 {L : ℕ} : Fin 4 → ZMod L
  | 0 => -2
  | 1 => -1
  | 2 => 0
  | 3 => 1

def decFin4 : Fin 4 → Option ℤ
  | 0 => none
  | 1 => some (-1)
  | 2 => some 0
  | 3 => some 1

def shiftFin4 : Fin 4 → Option ℤ
  | 0 => some (-1)
  | 1 => some 0
  | 2 => some 1
  | 3 => none

private theorem embB4_injective {L : ℕ} (hL : 4 ≤ L) :
    Function.Injective (embB4 (L := L)) := by
  have v0 := zmod_val_zero' hL
  have v1 := zmod_val_one' hL
  have vm1 := zmod_val_neg_one' hL
  have vm2 := zmod_val_neg_two' hL
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; have hv := congrArg ZMod.val hab; dsimp [embB4] at hv; omega)

private theorem decode3_embB4 {L : ℕ} (hL : 4 ≤ L) (a : Fin 4) :
    decode3 (embB4 (L := L) a) = decFin4 a := by
  obtain ⟨h10, hm10, hm11, _, _, _, hm20, hm21, hm2m1⟩ := zmod_distinct_basic hL
  fin_cases a <;> simp [embB4, decFin4, decode3, h10, hm10, hm11, hm20, hm21, hm2m1]

private theorem decode3_embB4_add_one {L : ℕ} (hL : 4 ≤ L) (a : Fin 4) :
    decode3 (embB4 (L := L) a + 1) = shiftFin4 a := by
  obtain ⟨h10, hm10, hm11, h20, h21, h2m1, _⟩ := zmod_distinct_basic hL
  fin_cases a
  · have h : (-2 : ZMod L) + 1 = -1 := by ring
    simp [embB4, shiftFin4, h, decode3, hm10, hm11]
  · have h : (-1 : ZMod L) + 1 = 0 := by ring
    simp [embB4, shiftFin4, h, decode3]
  · have h : (0 : ZMod L) + 1 = 1 := by ring
    simp [embB4, shiftFin4, h, decode3, h10]
  · have h : (1 : ZMod L) + 1 = 2 := by ring
    simp [embB4, shiftFin4, h, decode3, h20, h21, h2m1]

private theorem decode3_of_not_mem_embB4 {L : ℕ} (u : ZMod L)
    (hu : ∀ a : Fin 4, u ≠ embB4 a) :
    decode3 u = none ∧ decode3 (u + 1) = none := by
  have h0 : u ≠ 0 := hu 2
  have h1 : u ≠ 1 := hu 3
  have hm1 : u ≠ -1 := hu 1
  have hm2 : u ≠ -2 := hu 0
  have hs0 : u + 1 ≠ 0 := fun h => hm1 (by linear_combination h)
  have hs1 : u + 1 ≠ 1 := fun h => h0 (by linear_combination h)
  have hsm1 : u + 1 ≠ -1 := fun h => hm2 (by linear_combination h)
  exact ⟨by simp [decode3, h0, h1, hm1], by simp [decode3, hs0, hs1, hsm1]⟩

def optQuat4 (f : Fin 4 → Option ℤ) : Option QuatInt :=
  match f 0, f 1, f 2, f 3 with
  | some a0, some a1, some a2, some a3 => some (a0, a1, a2, a3)
  | _, _, _, _ => none

def optTrialLink (ox oy : Option QuatInt) : QuatInt :=
  match ox, oy with
  | some x, some y => trialLinkBox x y
  | _, _ => (dTrial, 0, 0, 0)

def siteOptB4 (a : Fin 4 → Fin 4) : Option QuatInt :=
  optQuat4 (fun ν => decFin4 (a ν))

def shiftOptB4 (a : Fin 4 → Fin 4) (μ : Fin 4) : Option QuatInt :=
  optQuat4 (fun ν => if ν = μ then shiftFin4 (a ν) else decFin4 (a ν))

def shift2OptB4 (a : Fin 4 → Fin 4) (μ₁ μ₂ : Fin 4) : Option QuatInt :=
  optQuat4 (fun ν => if ν = μ₂ then shiftFin4 (a ν) else if ν = μ₁ then shiftFin4 (a ν) else decFin4 (a ν))

def boxPlaqQuat (a : Fin 4 → Fin 4) (μ₁ μ₂ : Fin 4) : QuatInt :=
  let q1 := optTrialLink (siteOptB4 a) (shiftOptB4 a μ₁)
  let q2 := optTrialLink (shiftOptB4 a μ₁) (shift2OptB4 a μ₁ μ₂)
  let q3 := qConjZ (optTrialLink (shiftOptB4 a μ₂) (shift2OptB4 a μ₁ μ₂))
  let q4 := qConjZ (optTrialLink (siteOptB4 a) (shiftOptB4 a μ₂))
  qMulZ (qMulZ (qMulZ q1 q2) q3) q4

def fin4All : List (Fin 4) := [0, 1, 2, 3]
def planes6All : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def boxDefectNumSum : ℤ :=
  fin4All.foldl (fun acc0 a0 =>
    fin4All.foldl (fun acc1 a1 =>
      fin4All.foldl (fun acc2 a2 =>
        fin4All.foldl (fun acc3 a3 =>
          planes6All.foldl (fun accp pq =>
            accp + (dTrial ^ 4 - (boxPlaqQuat (getP4 (a0, a1, a2, a3)) pq.1 pq.2).1)) acc3) acc2) acc1) acc0) 0

set_option maxRecDepth 16384 in
private theorem box_defect_sum_lt : 20 * boxDefectNumSum < 371 * (dTrial ^ 4) := by decide

private theorem sum_fin4_list {R : Type*} [AddCommMonoid R] (init : R) (f : Fin 4 → R) :
    fin4All.foldl (fun acc i => acc + f i) init = init + ∑ i : Fin 4, f i := by
  rw [Fin.sum_univ_four]
  dsimp [fin4All]
  simp only [add_assoc]

private theorem sum_planePair4D_list (init : ℤ) (f : Fin 4 → Fin 4 → ℤ) :
    planes6All.foldl (fun acc pq => acc + f pq.1 pq.2) init =
      init + ∑ q : PlanePair4D, f q.1.1 q.1.2 := by
  have huniv : (Finset.univ : Finset PlanePair4D) =
      {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
       ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp [planes6All]
  omega

private theorem boxDefectNumSum_eq_sum :
    boxDefectNumSum =
      ∑ a : Fin 4 → Fin 4, ∑ q : PlanePair4D,
        (dTrial ^ 4 - (boxPlaqQuat a q.1.1 q.1.2).1) := by
  let e4 : Perm4Data ≃ (Fin 4 → Fin 4) :=
    { toFun := getP4
      invFun := mkP4
      left_inv := fun p => perm4_ext fun _ => getP4_mkP4 _ _
      right_inv := fun f => funext fun μ => getP4_mkP4 f μ }
  have hp : ∀ (init : ℤ) (a0 a1 a2 a3 : Fin 4),
      planes6All.foldl (fun accp pq =>
        accp + (dTrial ^ 4 - (boxPlaqQuat (getP4 (a0, a1, a2, a3)) pq.1 pq.2).1)) init =
      init + ∑ q : PlanePair4D,
        (dTrial ^ 4 - (boxPlaqQuat (getP4 (a0, a1, a2, a3)) q.1.1 q.1.2).1) :=
    fun init a0 a1 a2 a3 =>
      sum_planePair4D_list init (fun i j => dTrial ^ 4 - (boxPlaqQuat (getP4 (a0, a1, a2, a3)) i j).1)
  rw [← e4.sum_comp]
  unfold boxDefectNumSum
  simp only [hp, sum_fin4_list, zero_add]
  simp_rw [Fintype.sum_prod_type]
  rfl

private def embSiteB4 {L : ℕ} (a : Fin 4 → Fin 4) : Site4D (isoTorus4D L) :=
  fun ν => embB4 (a ν)

private theorem embSiteB4_injective {L : ℕ} (hL : 4 ≤ L) :
    Function.Injective (embSiteB4 (L := L)) := by
  intro a b hab
  funext ν
  exact embB4_injective hL (congrFun hab ν)

private theorem decodeSite3_eq_optQuat4 {L : ℕ} (x : Site4D (isoTorus4D L)) :
    decodeSite3 x = optQuat4 (fun ν => decode3 (x ν)) := rfl

private theorem trialQuatTorus_eq_optTrialLink {L : ℕ} (e : Link4D (isoTorus4D L)) :
    trialQuatTorus e = optTrialLink (decodeSite3 e.1) (decodeSite3 (shiftSite e.1 e.2)) := rfl

private theorem decodeSite3_embSiteB4 {L : ℕ} (hL : 4 ≤ L) (a : Fin 4 → Fin 4) :
    decodeSite3 (embSiteB4 (L := L) a) = siteOptB4 a := by
  rw [decodeSite3_eq_optQuat4]
  unfold siteOptB4 embSiteB4
  congr 1; funext ν; exact decode3_embB4 hL (a ν)

private theorem decodeSite3_shift_embSiteB4 {L : ℕ} (hL : 4 ≤ L) (a : Fin 4 → Fin 4) (μ : Fin 4) :
    decodeSite3 (shiftSite (embSiteB4 (L := L) a) μ) = shiftOptB4 a μ := by
  rw [decodeSite3_eq_optQuat4]
  unfold shiftOptB4 embSiteB4 shiftSite
  congr 1; funext ν
  by_cases h : ν = μ
  · subst h; simp [decode3_embB4_add_one hL]
  · simp [h, decode3_embB4 hL]

private theorem decodeSite3_shift2_embSiteB4 {L : ℕ} (hL : 4 ≤ L) (a : Fin 4 → Fin 4)
    {μ₁ μ₂ : Fin 4} (hne : μ₁ ≠ μ₂) :
    decodeSite3 (shiftSite (shiftSite (embSiteB4 (L := L) a) μ₁) μ₂) =
      shift2OptB4 a μ₁ μ₂ := by
  rw [decodeSite3_eq_optQuat4]
  unfold shift2OptB4 embSiteB4 shiftSite
  congr 1; funext ν
  by_cases h2 : ν = μ₂
  · subst h2; simp [hne.symm, decode3_embB4_add_one hL]
  · by_cases h1 : ν = μ₁
    · subst h1; simp [h2, decode3_embB4_add_one hL]
    · simp [h2, h1, decode3_embB4 hL]

private theorem plaquetteDefect_embSiteB4 {L : ℕ} (hL : 4 ≤ L) (a : Fin 4 → Fin 4)
    (q : PlanePair4D) :
    plaquetteDefectTorus4D (trialConfig L) ⟨(embSiteB4 a, q.1.1, q.1.2), q.2⟩ =
      (((dTrial ^ 4 - (boxPlaqQuat a q.1.1 q.1.2).1 : ℤ) : ℝ)) / ((dTrial : ℝ) ^ 4) := by
  rcases q with ⟨⟨μ₁, μ₂⟩, hlt⟩
  have hne : μ₁ ≠ μ₂ := ne_of_lt hlt
  have hcomm : shiftSite (shiftSite (embSiteB4 (L := L) a) μ₂) μ₁ =
      shiftSite (shiftSite (embSiteB4 (L := L) a) μ₁) μ₂ :=
    shiftSite_comm _ μ₂ μ₁
  have hq1 : trialQuatTorus (embSiteB4 (L := L) a, μ₁) =
      optTrialLink (siteOptB4 a) (shiftOptB4 a μ₁) := by
    rw [trialQuatTorus_eq_optTrialLink, decodeSite3_embSiteB4 hL, decodeSite3_shift_embSiteB4 hL]
  have hq2 : trialQuatTorus (shiftSite (embSiteB4 (L := L) a) μ₁, μ₂) =
      optTrialLink (shiftOptB4 a μ₁) (shift2OptB4 a μ₁ μ₂) := by
    rw [trialQuatTorus_eq_optTrialLink, decodeSite3_shift_embSiteB4 hL,
      decodeSite3_shift2_embSiteB4 hL a hne]
  have hq3 : trialQuatTorus (shiftSite (embSiteB4 (L := L) a) μ₂, μ₁) =
      optTrialLink (shiftOptB4 a μ₂) (shift2OptB4 a μ₁ μ₂) := by
    rw [trialQuatTorus_eq_optTrialLink, decodeSite3_shift_embSiteB4 hL, hcomm,
      decodeSite3_shift2_embSiteB4 hL a hne]
  have hq4 : trialQuatTorus (embSiteB4 (L := L) a, μ₂) =
      optTrialLink (siteOptB4 a) (shiftOptB4 a μ₂) := by
    rw [trialQuatTorus_eq_optTrialLink, decodeSite3_embSiteB4 hL, decodeSite3_shift_embSiteB4 hL]
  unfold plaquetteDefectTorus4D
  change 1 - quatMatRe (plaquetteHolonomy (trialConfig L) ⟨(embSiteB4 a, μ₁, μ₂), hlt⟩).1 = _
  have hhol : plaquetteHolonomy (trialConfig L) ⟨(embSiteB4 a, μ₁, μ₂), hlt⟩ =
      mkSU2Z (dTrial ^ 4) (by decide) (boxPlaqQuat a μ₁ μ₂) (by
        unfold boxPlaqQuat
        dsimp only
        rw [← hq1, ← hq2, ← hq3, ← hq4, qNormSqZ_mul, qNormSqZ_mul, qNormSqZ_mul,
          qNormSqZ_conj, qNormSqZ_conj, trialQuatTorus_normSq, trialQuatTorus_normSq,
          trialQuatTorus_normSq, trialQuatTorus_normSq]
        ring) := by
    unfold plaquetteHolonomy trialConfig
    dsimp only
    rw [mkSU2Z_inv, mkSU2Z_inv, mkSU2Z_mul, mkSU2Z_mul, mkSU2Z_mul]
    apply mkSU2Z_eq_of_scaled
    unfold boxPlaqQuat
    dsimp only
    rw [← hq1, ← hq2, ← hq3, ← hq4]
    have hd4 : dTrial * dTrial * dTrial * dTrial = dTrial ^ 4 := by ring
    rw [hd4]
  rw [hhol]
  unfold mkSU2Z
  rw [quatMatRe_quatIntMat]
  have hdr : (dTrial : ℝ) ^ 4 ≠ 0 := by norm_num [dTrial]
  push_cast
  rw [sub_div, div_self hdr]
  ring

private theorem decodeSite3_eq_none_of_coord {L : ℕ} (z : Site4D (isoTorus4D L))
    (ν : Fin 4) (h : decode3 (z ν) = none) :
    decodeSite3 z = none := by
  fin_cases ν <;> (dsimp at h; simp [decodeSite3, h])

private theorem plaquetteDefect_outside_embSiteB4 {L : ℕ} (x : Site4D (isoTorus4D L))
    (hx : x ∉ Finset.univ.image (embSiteB4 (L := L))) (q : PlanePair4D) :
    plaquetteDefectTorus4D (trialConfig L) ⟨(x, q.1.1, q.1.2), q.2⟩ = 0 := by
  have hex : ∃ ν₀ : Fin 4, ∀ a : Fin 4, x ν₀ ≠ embB4 a := by
    by_contra h
    push Not at h
    apply hx
    rw [Finset.mem_image]
    refine ⟨fun ν => Classical.choose (h ν), Finset.mem_univ _, ?_⟩
    ext ν
    exact (Classical.choose_spec (h ν)).symm
  obtain ⟨ν₀, hν₀⟩ := hex
  obtain ⟨hd0, hd1⟩ := decode3_of_not_mem_embB4 (x ν₀) hν₀
  rcases q with ⟨⟨μ₁, μ₂⟩, hlt⟩
  have hne : μ₁ ≠ μ₂ := ne_of_lt hlt
  have hnone : ∀ z : Site4D (isoTorus4D L),
      (z ν₀ = x ν₀ ∨ z ν₀ = x ν₀ + 1) → decodeSite3 z = none := by
    intro z hz
    apply decodeSite3_eq_none_of_coord z ν₀
    rcases hz with h | h <;> rw [h]
    · exact hd0
    · exact hd1
  have hc0 : decodeSite3 x = none := hnone x (Or.inl rfl)
  have hc1 : decodeSite3 (shiftSite x μ₁) = none := by
    apply hnone
    by_cases h : ν₀ = μ₁
    · rw [h]; exact Or.inr (by simp [shiftSite])
    · exact Or.inl (by simp [shiftSite, h])
  have hc2 : decodeSite3 (shiftSite x μ₂) = none := by
    apply hnone
    by_cases h : ν₀ = μ₂
    · rw [h]; exact Or.inr (by simp [shiftSite])
    · exact Or.inl (by simp [shiftSite, h])
  have hc12 : decodeSite3 (shiftSite (shiftSite x μ₁) μ₂) = none := by
    apply hnone
    by_cases h2 : ν₀ = μ₂
    · rw [h2]
      exact Or.inr (by simp [shiftSite, hne.symm])
    · by_cases h1 : ν₀ = μ₁
      · rw [h1] at h2 ⊢; exact Or.inr (by simp [shiftSite, h2])
      · exact Or.inl (by simp [shiftSite, h2, h1])
  have hc21 : decodeSite3 (shiftSite (shiftSite x μ₂) μ₁) = none := by
    rwa [shiftSite_comm]
  have hl1 : trialConfig L (x, μ₁) = 1 := by
    unfold trialConfig trialQuatTorus
    simp only [hc0, hc1]
    exact mkSU2Z_one dTrial (by decide)
  have hl2 : trialConfig L (shiftSite x μ₁, μ₂) = 1 := by
    unfold trialConfig trialQuatTorus
    simp only [hc1, hc12]
    exact mkSU2Z_one dTrial (by decide)
  have hl3 : trialConfig L (shiftSite x μ₂, μ₁) = 1 := by
    unfold trialConfig trialQuatTorus
    simp only [hc2, hc21]
    exact mkSU2Z_one dTrial (by decide)
  have hl4 : trialConfig L (x, μ₂) = 1 := by
    unfold trialConfig trialQuatTorus
    simp only [hc0, hc2]
    exact mkSU2Z_one dTrial (by decide)
  unfold plaquetteDefectTorus4D plaquetteHolonomy
  dsimp only
  rw [hl1, hl2, hl3, hl4]
  simp

theorem wilsonDefectActionTorus4D_trialConfig_lt {L : ℕ} [NeZero L] (hL : 4 ≤ L) :
    wilsonDefectActionTorus4D (trialConfig L) < 371 / 20 := by
  let ep : (Site4D (isoTorus4D L) × PlanePair4D) ≃ Plaquette4D (isoTorus4D L) :=
    { toFun := fun ⟨x, q⟩ => ⟨(x, q.1.1, q.1.2), q.2⟩
      invFun := fun p => (p.1.1, ⟨(p.1.2.1, p.1.2.2), p.2⟩)
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
  have hsum : wilsonDefectActionTorus4D (trialConfig L) =
      ((boxDefectNumSum : ℤ) : ℝ) / ((dTrial : ℝ) ^ 4) := by
    unfold wilsonDefectActionTorus4D wilsonAction
    rw [one_mul]
    change (∑ p : Plaquette4D (isoTorus4D L), plaquetteDefectTorus4D (trialConfig L) p) = _
    rw [← ep.sum_comp, Fintype.sum_prod_type]
    simp only [ep, Equiv.coe_fn_mk]
    have hsub : (∑ x : Site4D (isoTorus4D L), ∑ q : PlanePair4D,
        plaquetteDefectTorus4D (trialConfig L) ⟨(x, q.1.1, q.1.2), q.2⟩) =
      ∑ x ∈ Finset.univ.image (embSiteB4 (L := L)), ∑ q : PlanePair4D,
        plaquetteDefectTorus4D (trialConfig L) ⟨(x, q.1.1, q.1.2), q.2⟩ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      exact Finset.sum_eq_zero fun q _ => plaquetteDefect_outside_embSiteB4 x hx q
    rw [hsub, Finset.sum_image (fun a _ b _ hab => embSiteB4_injective hL hab)]
    simp_rw [plaquetteDefect_embSiteB4 hL, ← Finset.sum_div]
    rw [boxDefectNumSum_eq_sum]
    push_cast
    rfl
  rw [hsum]
  have hlt_r : (20 : ℝ) * (boxDefectNumSum : ℝ) < 371 * ((dTrial : ℝ) ^ 4) := by
    exact_mod_cast box_defect_sum_lt
  have hd_pos : (0 : ℝ) < (dTrial : ℝ) ^ 4 := by norm_num [dTrial]
  rw [div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 20)]
  linarith

theorem exists_min_equivConfig {L : ℕ} [NeZero L] (hL : 4 ≤ L) :
    ∃ U ∈ EquivConfigs L,
      (∀ V ∈ EquivConfigs L, wilsonDefectActionTorus4D U ≤ wilsonDefectActionTorus4D V) ∧
      wilsonDefectActionTorus4D U < 371 / 20 := by
  have hne : (EquivConfigs L).Nonempty := ⟨trialConfig L, trialConfig_mem_equivConfigs hL⟩
  have hcont : ContinuousOn (wilsonDefectActionTorus4D (N := 2) (L := isoTorus4D L))
      (EquivConfigs L) :=
    (continuous_wilsonAction 1).continuousOn
  obtain ⟨U, hU_mem, hU_min⟩ := (isCompact_equivConfigs L).exists_isMinOn hne hcont
  refine ⟨U, hU_mem, fun V hV => isMinOn_iff.mp hU_min V hV, ?_⟩
  exact lt_of_le_of_lt (isMinOn_iff.mp hU_min (trialConfig L) (trialConfig_mem_equivConfigs hL))
    (wilsonDefectActionTorus4D_trialConfig_lt hL)

/-! ## Section 5: Palais Symmetric Criticality (`IsStationaryWilsonTorus4D`) -/

private theorem quatMatNormSq_sun2' (M : SUN 2) : quatMatNormSq M.1 = 1 := by
  unfold quatMatNormSq quatMatInner
  rw [sun2_mul_conjTranspose]
  simp

noncomputable def plaqDerivMatTorus {L : Fin 4 → ℕ} (U : GaugeConfig 2 L)
    (A : Link4D L → Matrix (Fin 2) (Fin 2) ℂ) (p : Plaquette4D L) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let e₁ : Link4D L := (p.1.1, p.1.2.1)
  let e₂ : Link4D L := (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  let e₃ : Link4D L := (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  let e₄ : Link4D L := (p.1.1, p.1.2.2)
  A e₁ * (U e₂).1 * ((U e₃).1)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * A e₂ * ((U e₃).1)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * (U e₂).1 * (A e₃)ᴴ * ((U e₄).1)ᴴ +
    (U e₁).1 * (U e₂).1 * ((U e₃).1)ᴴ * (A e₄)ᴴ

noncomputable def wilsonActionTorusDeriv {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (A : Link4D L → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ p : Plaquette4D L, (-(plaqDerivMatTorus U A p).trace.re / 2)

private theorem hasDerivAt_mat2_mul' {M N : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {M' N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) 0)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (M t * N t) i j) ((M' * N 0 + M 0 * N') i j) 0 := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul (hN k j)

private theorem hasDerivAt_mat2_conjTranspose' {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {M' : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (M t)ᴴ i j) ((M')ᴴ i j) 0 := by
  intro i j
  simp only [Matrix.conjTranspose_apply]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hM j i)

private theorem hasDerivAt_wilsonDefectActionTorus4D {L : ℕ} [NeZero L]
    (U : GaugeConfig 2 (isoTorus4D L))
    {γ : ℝ → GaugeConfig 2 (isoTorus4D L)} (hγ0 : γ 0 = U)
    {A : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => (γ t e).1 i j) (A e i j) 0) :
    HasDerivAt (fun t : ℝ => wilsonDefectActionTorus4D (γ t))
      (wilsonActionTorusDeriv U A) 0 := by
  have hp : ∀ p : Plaquette4D (isoTorus4D L),
      HasDerivAt (fun t : ℝ => plaquetteDefectTorus4D (γ t) p)
        (-(plaqDerivMatTorus U A p).trace.re / 2) 0 := by
    intro p
    let e₁ : Link4D (isoTorus4D L) := (p.1.1, p.1.2.1)
    let e₂ : Link4D (isoTorus4D L) := (shiftSite p.1.1 p.1.2.1, p.1.2.2)
    let e₃ : Link4D (isoTorus4D L) := (shiftSite p.1.1 p.1.2.2, p.1.2.1)
    let e₄ : Link4D (isoTorus4D L) := (p.1.1, p.1.2.2)
    have hd12 := hasDerivAt_mat2_mul' (hA e₁) (hA e₂)
    have hd123 := hasDerivAt_mat2_mul' hd12 (hasDerivAt_mat2_conjTranspose' (hA e₃))
    have hd1234 := hasDerivAt_mat2_mul' hd123 (hasDerivAt_mat2_conjTranspose' (hA e₄))
    have hhol_eq : ∀ t : ℝ, (plaquetteHolonomy (γ t) p).1 =
        ((γ t e₁).1 * (γ t e₂).1) * ((γ t e₃).1)ᴴ * ((γ t e₄).1)ᴴ := fun t => by
      unfold plaquetteHolonomy
      simp only [Submonoid.coe_mul, sun2_inv_val, e₁, e₂, e₃, e₄]
    have hderiv_mat : ((((A e₁ * (γ 0 e₂).1 + (γ 0 e₁).1 * A e₂) * ((γ 0 e₃).1)ᴴ +
          ((γ 0 e₁).1 * (γ 0 e₂).1) * (A e₃)ᴴ) * ((γ 0 e₄).1)ᴴ +
        (((γ 0 e₁).1 * (γ 0 e₂).1) * ((γ 0 e₃).1)ᴴ) * (A e₄)ᴴ)) =
        plaqDerivMatTorus U A p := by
      rw [hγ0]
      unfold plaqDerivMatTorus
      dsimp only [e₁, e₂, e₃, e₄]
      noncomm_ring
    have hd00 := hd1234 0 0
    have hd11 := hd1234 1 1
    rw [hderiv_mat] at hd00 hd11
    have htr_c : HasDerivAt (fun t : ℝ => (plaquetteHolonomy (γ t) p).1.trace)
        (plaqDerivMatTorus U A p).trace 0 := by
      have h00' : HasDerivAt (fun t : ℝ => (plaquetteHolonomy (γ t) p).1 0 0)
          (plaqDerivMatTorus U A p 0 0) 0 := by
        simpa only [← hhol_eq] using hd00
      have h11' : HasDerivAt (fun t : ℝ => (plaquetteHolonomy (γ t) p).1 1 1)
          (plaqDerivMatTorus U A p 1 1) 0 := by
        simpa only [← hhol_eq] using hd11
      convert h00'.add h11' using 1
      · funext t; exact Matrix.trace_fin_two _
      · exact Matrix.trace_fin_two _
    have htr_re : HasDerivAt (fun t : ℝ => (plaquetteHolonomy (γ t) p).1.trace.re)
        (plaqDerivMatTorus U A p).trace.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 htr_c
    have hdiv := htr_re.div_const (2 : ℝ)
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hdiv
    convert hsub using 1
    · funext t; unfold plaquetteDefectTorus4D; norm_num
    · ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun p _ => hp p
  convert hsum using 1
  · funext t
    unfold wilsonDefectActionTorus4D wilsonAction plaquetteDefectTorus4D
    rw [one_mul]
  · rfl

private theorem wilsonActionTorusDeriv_sum_smul {L : ℕ} [NeZero L] {ι : Type*}
    (U : GaugeConfig 2 (isoTorus4D L)) (c : ℝ) (s : Finset ι)
    (F : ι → Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ) :
    wilsonActionTorusDeriv U (fun e => (c : ℂ) • ∑ k ∈ s, F k e) =
      c * ∑ k ∈ s, wilsonActionTorusDeriv U (F k) := by
  have hp : ∀ p : Plaquette4D (isoTorus4D L),
      plaqDerivMatTorus U (fun e => (c : ℂ) • ∑ k ∈ s, F k e) p =
        (c : ℂ) • ∑ k ∈ s, plaqDerivMatTorus U (F k) p := by
    intro p
    unfold plaqDerivMatTorus
    dsimp only
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
      Matrix.mul_sum]
    rw [← smul_add, ← smul_add, ← smul_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold wilsonActionTorusDeriv
  simp_rw [hp, Matrix.trace_smul, Matrix.trace_sum]
  have hre : ∀ z : ℂ, ((c : ℂ) • z).re = c * z.re := fun z => by
    simp [Complex.mul_re]
  simp_rw [hre, Complex.re_sum]
  have hterm : ∀ p : Plaquette4D (isoTorus4D L),
      -(c * ∑ i ∈ s, (plaqDerivMatTorus U (F i) p).trace.re) / 2 =
        ∑ i ∈ s, c * (-(plaqDerivMatTorus U (F i) p).trace.re / 2) := by
    intro p
    have h1 : -(c * ∑ i ∈ s, (plaqDerivMatTorus U (F i) p).trace.re) / 2 =
        (-c / 2) * ∑ i ∈ s, (plaqDerivMatTorus U (F i) p).trace.re := by ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm, Finset.mul_sum]
  exact Finset.sum_comm


noncomputable def actConfigMat {L : ℕ} (g : SpinLiftData) (hg : isValidSpinLift g = true)
    (M : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ) :
    Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ :=
  fun e =>
    let μ := getP4 g.2.2.2.1 e.2
    if getS4 g.2.2.2.2 μ then
      let x := actSite (invLift g) e.1
      (siteGauge g hg x).1 * M (x, μ) * ((siteGauge g hg (shiftSite x μ))⁻¹).1
    else
      let x := actSite (invLift g) (shiftSite e.1 e.2)
      ((siteGauge g hg x).1 * M (x, μ) * ((siteGauge g hg (shiftSite x μ))⁻¹).1)ᴴ

private theorem actConfig_coe_eq_actConfigMat {L : ℕ} (g : SpinLiftData)
    (hg : isValidSpinLift g = true) (W : GaugeConfig 2 (isoTorus4D L)) :
    (fun e => (actConfig g hg W e).1) = actConfigMat g hg (fun e => (W e).1) := by
  funext e
  unfold actConfig actGeom gaugeTransform actConfigMat
  dsimp only
  split_ifs
  · rfl
  · rfl

private theorem hasDerivAt_actConfigMat {L : ℕ} (g : SpinLiftData)
    (hg : isValidSpinLift g = true)
    {M : ℝ → Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ}
    {M' : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t => M t e i j) (M' e i j) 0) :
    ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t => actConfigMat g hg (M t) e i j) (actConfigMat g hg M' e i j) 0 := by
  intro e
  unfold actConfigMat
  dsimp only
  set μ := getP4 g.2.2.2.1 e.2
  have hsand : ∀ x : Site4D (isoTorus4D L), ∀ i j : Fin 2,
      HasDerivAt
        (fun t => ((siteGauge g hg x).1 * M t (x, μ) * ((siteGauge g hg (shiftSite x μ))⁻¹).1) i j)
        (((siteGauge g hg x).1 * M' (x, μ) * ((siteGauge g hg (shiftSite x μ))⁻¹).1) i j) 0 := by
    intro x
    have hcL : ∀ i j : Fin 2,
        HasDerivAt (fun _ : ℝ => (siteGauge g hg x).1 i j)
          ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 :=
      fun i j => hasDerivAt_const 0 _
    have hcR : ∀ i j : Fin 2,
        HasDerivAt (fun _ : ℝ => ((siteGauge g hg (shiftSite x μ))⁻¹).1 i j)
          ((0 : Matrix (Fin 2) (Fin 2) ℂ) i j) 0 :=
      fun i j => hasDerivAt_const 0 _
    have h1 := hasDerivAt_mat2_mul' hcL (hM (x, μ))
    have h2 := hasDerivAt_mat2_mul' h1 hcR
    intro i j
    simpa only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using h2 i j
  split_ifs
  · exact hsand (actSite (invLift g) e.1)
  · exact hasDerivAt_mat2_conjTranspose' (hsand (actSite (invLift g) (shiftSite e.1 e.2)))

private noncomputable def quatMatNormSqDeriv (B C : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (B 0 0).re * (C 0 0).re + (B 0 0).im * (C 0 0).im +
  (B 0 1).re * (C 0 1).re + (B 0 1).im * (C 0 1).im +
  (B 1 0).re * (C 1 0).re + (B 1 0).im * (C 1 0).im +
  (B 1 1).re * (C 1 1).re + (B 1 1).im * (C 1 1).im

private theorem hasDerivAt_quatMatNormSq {N : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {N' : Matrix (Fin 2) (Fin 2) ℂ}
    (hN : ∀ i j : Fin 2, HasDerivAt (fun t => N t i j) (N' i j) 0) :
    HasDerivAt (fun t => quatMatNormSq (N t)) (quatMatNormSqDeriv (N 0) N') 0 := by
  have hre : ∀ i j : Fin 2,
      HasDerivAt (fun t => (N t i j).re ^ 2) (2 * (N 0 i j).re * (N' i j).re) 0 := by
    intro i j
    have hr : HasDerivAt (fun t => (N t i j).re) (N' i j).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hN i j)
    convert hr.mul hr using 1
    · funext t; dsimp; ring
    · ring
  have him : ∀ i j : Fin 2,
      HasDerivAt (fun t => (N t i j).im ^ 2) (2 * (N 0 i j).im * (N' i j).im) 0 := by
    intro i j
    have hi : HasDerivAt (fun t => (N t i j).im) (N' i j).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hN i j)
    convert hi.mul hi using 1
    · funext t; dsimp; ring
    · ring
  have hsum := (((((((hre 0 0).add (him 0 0)).add (hre 0 1)).add (him 0 1)).add
    (hre 1 0)).add (him 1 0)).add (hre 1 1)).add (him 1 1)
  have hdiv := hsum.div_const (2 : ℝ)
  convert hdiv using 1
  · funext t; exact quatMatNormSq_eq_entries (N t)
  · unfold quatMatNormSqDeriv; ring

private theorem quatMatNormSqDeriv_sum_smul {ι : Type*}
    (B : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (s : Finset ι)
    (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    quatMatNormSqDeriv B ((c : ℂ) • ∑ k ∈ s, F k) =
      c * ∑ k ∈ s, quatMatNormSqDeriv B (F k) := by
  have hre : ∀ i j : Fin 2, (((c : ℂ) • ∑ k ∈ s, F k) i j).re = c * ∑ k ∈ s, (F k i j).re := by
    intro i j; simp [Matrix.sum_apply, Complex.mul_re, Complex.re_sum]
  have him : ∀ i j : Fin 2, (((c : ℂ) • ∑ k ∈ s, F k) i j).im = c * ∑ k ∈ s, (F k i j).im := by
    intro i j; simp [Matrix.sum_apply, Complex.mul_im, Complex.im_sum]
  unfold quatMatNormSqDeriv
  rw [hre 0 0, him 0 0, hre 0 1, him 0 1, hre 1 0, him 1 0, hre 1 1, him 1 1]
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← mul_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]

private theorem actConfigMat_sum_smul {L : ℕ} {ι : Type*}
    (g : SpinLiftData) (hg : isValidSpinLift g = true) (c : ℝ) (s : Finset ι)
    (F : ι → Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ) :
    actConfigMat g hg (fun e => (c : ℂ) • ∑ k ∈ s, F k e) =
      fun e => (c : ℂ) • ∑ k ∈ s, actConfigMat g hg (F k) e := by
  funext e
  unfold actConfigMat
  dsimp only
  split_ifs
  · simp [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  · simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, Finset.smul_sum]

private theorem normalizeQuatMat_equiv_of_actConfigMat_eq {L : ℕ}
    (N : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ e, IsQuatMat (N e))
    (hpos : ∀ e, 0 < quatMatNormSq (N e))
    (heq : ∀ (h : SpinLiftData) (hh : h ∈ spin4LiftsList),
      actConfigMat h (valid_of_mem_spin4Lifts hh) N = N) :
    (fun e => normalizeQuatMat (N e) (hQ e) (hpos e)) ∈ EquivConfigs L := by
  intro h hh
  have hvh := valid_of_mem_spin4Lifts hh
  funext e
  apply Subtype.ext
  have hcoe := congrFun (actConfig_coe_eq_actConfigMat h hvh
    (fun d => normalizeQuatMat (N d) (hQ d) (hpos d))) e
  rw [hcoe]
  have hN_e := congrFun (heq h hh) e
  unfold actConfigMat at hN_e ⊢
  dsimp only at hN_e ⊢
  set μ := getP4 h.2.2.2.1 e.2
  split_ifs at hN_e ⊢ with hs
  · set x := actSite (invLift h) e.1
    have hnorm : quatMatNorm (N e) = quatMatNorm (N (x, μ)) := by
      unfold quatMatNorm
      rw [← hN_e, quatMatNormSq_mul_sun2_right, quatMatNormSq_mul_sun2_left]
    unfold normalizeQuatMat
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, hN_e, hnorm]
  · set x := actSite (invLift h) (shiftSite e.1 e.2)
    have hnorm : quatMatNorm (N e) = quatMatNorm (N (x, μ)) := by
      unfold quatMatNorm
      rw [← hN_e, quatMatNormSq_conjTranspose, quatMatNormSq_mul_sun2_right,
        quatMatNormSq_mul_sun2_left]
    unfold normalizeQuatMat
    dsimp only
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, hN_e, hnorm]

theorem isStationaryWilsonTorus4D_of_min_equivConfigs {L : ℕ} [NeZero L]
    {U : GaugeConfig 2 (isoTorus4D L)}
    (hU_mem : U ∈ EquivConfigs L)
    (hU_min : ∀ V ∈ EquivConfigs L, wilsonDefectActionTorus4D U ≤ wilsonDefectActionTorus4D V) :
    IsStationaryWilsonTorus4D U := by
  intro γ hγ0 hdiff
  let A : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun e => Matrix.of fun i j => deriv (fun t : ℝ => (γ t e).1 i j) 0
  have hA : ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => (γ t e).1 i j) (A e i j) 0 :=
    fun e i j => (hdiff e i j).hasDerivAt
  have hS_deriv : HasDerivAt (fun t : ℝ => wilsonDefectActionTorus4D (γ t))
      (wilsonActionTorusDeriv U A) 0 :=
    hasDerivAt_wilsonDefectActionTorus4D U hγ0 hA
  suffices hzero : wilsonActionTorusDeriv U A = 0 by
    rwa [hzero] at hS_deriv
  let G := { g : SpinLiftData // g ∈ spin4LiftsFinset }
  have hcard_pos : 0 < spin4LiftsFinset.card :=
    Finset.card_pos.mpr spin4LiftsFinset_nonempty
  have hcard_ne : (spin4LiftsFinset.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt hcard_pos)
  let cAvg : ℝ := (spin4LiftsFinset.card : ℝ)⁻¹
  have hg_mem : ∀ g : G, g.1 ∈ spin4LiftsList :=
    fun g => (mem_spin4LiftsFinset_iff g.1).mp g.2
  let γG : G → ℝ → GaugeConfig 2 (isoTorus4D L) :=
    fun g t => actConfig g.1 (valid_of_mem_spin4Lifts (hg_mem g)) (γ t)
  let AG : G → Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun g => actConfigMat g.1 (valid_of_mem_spin4Lifts (hg_mem g)) A
  have hγG0 : ∀ g : G, γG g 0 = U := fun g => by
    dsimp only [γG]; rw [hγ0]; exact hU_mem g.1 (hg_mem g)
  have hAG : ∀ (g : G) (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => (γG g t e).1 i j) (AG g e i j) 0 := by
    intro g e i j
    have h1 := hasDerivAt_actConfigMat g.1 (valid_of_mem_spin4Lifts (hg_mem g)) hA e i j
    have hcoe : ∀ t : ℝ, (γG g t e).1 =
        actConfigMat g.1 (valid_of_mem_spin4Lifts (hg_mem g)) (fun d => (γ t d).1) e :=
      fun t => congrFun (actConfig_coe_eq_actConfigMat _ _ (γ t)) e
    simpa only [← hcoe] using h1
  have hSG_eq : ∀ g : G, wilsonActionTorusDeriv U (AG g) = wilsonActionTorusDeriv U A := by
    intro g
    have hdG := hasDerivAt_wilsonDefectActionTorus4D U (hγG0 g) (hAG g)
    have hinv_t : (fun t : ℝ => wilsonDefectActionTorus4D (γG g t)) =
        (fun t : ℝ => wilsonDefectActionTorus4D (γ t)) := by
      funext t; exact wilsonDefectActionTorus4D_actConfig (hg_mem g) (γ t)
    rw [hinv_t] at hdG
    exact hdG.unique hS_deriv
  let M_avg : ℝ → Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t e => (cAvg : ℂ) • ∑ g : G, (γG g t e).1
  let A_avg : Link4D (isoTorus4D L) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun e => (cAvg : ℂ) • ∑ g : G, AG g e
  have hM_avg0 : ∀ e : Link4D (isoTorus4D L), M_avg 0 e = (U e).1 := by
    intro e
    dsimp only [M_avg]
    simp_rw [hγG0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
    have hcc : ((cAvg : ℂ) * (spin4LiftsFinset.card : ℂ)) = 1 := by
      have : cAvg * (spin4LiftsFinset.card : ℝ) = 1 := inv_mul_cancel₀ hcard_ne
      exact_mod_cast this
    rw [hcc, one_smul]
  have hM_avg_quat : ∀ (t : ℝ) (e : Link4D (isoTorus4D L)), IsQuatMat (M_avg t e) :=
    fun t e => isQuatMat_real_smul cAvg
      (isQuatMat_sum Finset.univ fun g _ => isQuatMat_of_sun2 (γG g t e))
  have hM_avg_deriv : ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => M_avg t e i j) (A_avg e i j) 0 := by
    intro e i j
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset G)) fun g _ => hAG g e i j
    have hmul := (hasDerivAt_const (0 : ℝ) (cAvg : ℂ)).mul hsum
    convert hmul using 1
    · funext t; simp [M_avg, Matrix.sum_apply]
    · simp [A_avg, Matrix.sum_apply]
  have hnorm_deriv0 : ∀ e : Link4D (isoTorus4D L),
      HasDerivAt (fun t : ℝ => quatMatNormSq (M_avg t e)) 0 0 := by
    intro e
    have hd := hasDerivAt_quatMatNormSq (hM_avg_deriv e)
    rw [hM_avg0 e] at hd
    have hg0 : ∀ g : G, quatMatNormSqDeriv (U e).1 (AG g e) = 0 := by
      intro g
      have hdg := hasDerivAt_quatMatNormSq (hAG g e)
      rw [hγG0 g] at hdg
      have hconst : (fun t : ℝ => quatMatNormSq (γG g t e).1) = fun _ => (1 : ℝ) := by
        funext t; exact quatMatNormSq_sun2' (γG g t e)
      rw [hconst] at hdg
      exact hdg.unique (hasDerivAt_const 0 (1 : ℝ))
    have havg0 : quatMatNormSqDeriv (U e).1 (A_avg e) = 0 := by
      dsimp only [A_avg]
      rw [quatMatNormSqDeriv_sum_smul (U e).1 cAvg Finset.univ (fun g => AG g e)]
      simp [hg0]
    rwa [havg0] at hd
  have hM_avg_equiv : ∀ (t : ℝ) (h : SpinLiftData) (hh : h ∈ spin4LiftsList),
      actConfigMat h (valid_of_mem_spin4Lifts hh) (M_avg t) = M_avg t := by
    intro t h hh
    dsimp only [M_avg]
    rw [actConfigMat_sum_smul h (valid_of_mem_spin4Lifts hh) cAvg Finset.univ
      (fun g d => (γG g t d).1)]
    funext e
    apply congrArg ((cAvg : ℂ) • ·)
    let eG : G ≃ G :=
      { toFun := fun g => ⟨mulLift h g.1,
          (mem_spin4LiftsFinset_iff _).mpr (mulLift_mem_of_mem hh (hg_mem g))⟩
        invFun := fun g => ⟨mulLift (invLift h) g.1,
          (mem_spin4LiftsFinset_iff _).mpr
            (mulLift_mem_of_mem (invLift_mem_of_mem hh).1 (hg_mem g))⟩
        left_inv := fun g => Subtype.ext (mulLift_inv_cancel hh (hg_mem g)).1
        right_inv := fun g => Subtype.ext (mulLift_inv_cancel hh (hg_mem g)).2 }
    conv_rhs => rw [← eG.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hcoe1 := congrFun
      (actConfig_coe_eq_actConfigMat h (valid_of_mem_spin4Lifts hh) (γG g t)) e
    dsimp only [γG] at hcoe1 ⊢
    rw [← hcoe1, actConfig_mul hh (hg_mem g) (γ t)]
    have heG : mulLift h g.1 = (eG g).1 := rfl
    have hprf : HEq (isValidSpinLift_mulLift hh (hg_mem g))
        (valid_of_mem_spin4Lifts (hg_mem (eG g))) := by
      refine proof_irrel_heq _ _
    congr 2
  let γ_eq : ℝ → GaugeConfig 2 (isoTorus4D L) := fun t =>
    if hpos : ∀ e : Link4D (isoTorus4D L), 0 < quatMatNormSq (M_avg t e) then
      fun e => normalizeQuatMat (M_avg t e) (hM_avg_quat t e) (hpos e)
    else U
  have hγ_eq_mem : ∀ t : ℝ, γ_eq t ∈ EquivConfigs L := by
    intro t
    dsimp only [γ_eq]
    split_ifs with hpos
    · exact normalizeQuatMat_equiv_of_actConfigMat_eq (M_avg t) (hM_avg_quat t) hpos
        (hM_avg_equiv t)
    · exact hU_mem
  have hpos0 : ∀ e : Link4D (isoTorus4D L), 0 < quatMatNormSq (M_avg 0 e) := by
    intro e; rw [hM_avg0 e, quatMatNormSq_sun2']; norm_num
  have hγ_eq0 : γ_eq 0 = U := by
    dsimp only [γ_eq]
    split_ifs
    funext e
    apply Subtype.ext
    change (((quatMatNorm (M_avg 0 e))⁻¹ : ℝ) : ℂ) • M_avg 0 e = (U e).1
    rw [hM_avg0 e]
    unfold quatMatNorm
    rw [quatMatNormSq_sun2']
    simp
  have hev_pos : ∀ᶠ t : ℝ in nhds 0,
      ∀ e : Link4D (isoTorus4D L), 0 < quatMatNormSq (M_avg t e) := by
    rw [Filter.eventually_all]
    intro e
    exact (hnorm_deriv0 e).continuousAt.tendsto.eventually (lt_mem_nhds (hpos0 e))
  have hγ_eq_deriv : ∀ (e : Link4D (isoTorus4D L)) (i j : Fin 2),
      HasDerivAt (fun t : ℝ => (γ_eq t e).1 i j) (A_avg e i j) 0 := by
    intro e i j
    have hns0 : quatMatNormSq (M_avg 0 e) = 1 := by rw [hM_avg0 e, quatMatNormSq_sun2']
    have hsqrt : HasDerivAt (fun t : ℝ => quatMatNorm (M_avg t e)) 0 0 := by
      have hs := (hnorm_deriv0 e).sqrt (by rw [hns0]; norm_num)
      unfold quatMatNorm
      convert hs using 1
      simp
    have hnn0 : quatMatNorm (M_avg 0 e) = 1 := by simp [quatMatNorm, hns0]
    have hinv : HasDerivAt (fun t : ℝ => (quatMatNorm (M_avg t e))⁻¹) 0 0 := by
      have hi := hsqrt.inv (by rw [hnn0]; norm_num)
      convert hi using 1
      simp
    have hinv_c : HasDerivAt (fun t : ℝ => (((quatMatNorm (M_avg t e))⁻¹ : ℝ) : ℂ)) 0 0 := by
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hinv
      convert hc using 1
      · funext t; rfl
      · simp
    have hprod := hinv_c.mul (hM_avg_deriv e i j)
    have hprod' : HasDerivAt
        (fun t : ℝ => (((quatMatNorm (M_avg t e))⁻¹ : ℝ) : ℂ) * M_avg t e i j)
        (A_avg e i j) 0 := by
      convert hprod using 1
      simp [hnn0]
    refine hprod'.congr_of_eventuallyEq ?_
    filter_upwards [hev_pos] with t ht
    dsimp only [γ_eq]
    split_ifs
    simp [normalizeQuatMat]
  have hSeq_deriv := hasDerivAt_wilsonDefectActionTorus4D U hγ_eq0 hγ_eq_deriv
  have hloc : IsLocalMin (fun t : ℝ => wilsonDefectActionTorus4D (γ_eq t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [hγ_eq0]
    exact hU_min (γ_eq t) (hγ_eq_mem t)
  have hA_avg_zero : wilsonActionTorusDeriv U A_avg = 0 :=
    hloc.hasDerivAt_eq_zero hSeq_deriv
  have hA_avg_eq : wilsonActionTorusDeriv U A_avg = wilsonActionTorusDeriv U A := by
    dsimp only [A_avg]
    rw [wilsonActionTorusDeriv_sum_smul U cAvg Finset.univ AG]
    simp_rw [hSG_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have : cAvg * (spin4LiftsFinset.card : ℝ) = 1 := inv_mul_cancel₀ hcard_ne
    rw [← mul_assoc, this, one_mul]
  rwa [← hA_avg_eq]

/-! ## Section 6: Central-Inversion Axis-Loop Obstruction and 24-Plaquette Orbit Bounds -/

def liftCentralInv : SpinLiftData :=
  ((-2, 0, 0, 0), (2, 0, 0, 0), (0, 1, 2, 3), (0, 1, 2, 3), (false, false, false, false))

def liftDiagI : SpinLiftData :=
  ((0, 2, 0, 0), (0, 2, 0, 0), (0, 1, 2, 3), (0, 1, 2, 3), (true, true, false, false))

def liftDiagJ : SpinLiftData :=
  ((0, 0, 2, 0), (0, 0, 2, 0), (0, 1, 2, 3), (0, 1, 2, 3), (true, false, true, false))

def liftDiagW : SpinLiftData :=
  ((1, 1, 1, 1), (1, 1, 1, 1), (0, 2, 3, 1), (0, 3, 1, 2), (true, true, true, true))

private theorem special_lifts_elem :
    spin4LiftsList.elem liftCentralInv = true ∧
    spin4LiftsList.elem liftDiagI = true ∧
    spin4LiftsList.elem liftDiagJ = true ∧
    spin4LiftsList.elem liftDiagW = true := by decide

theorem liftCentralInv_mem : liftCentralInv ∈ spin4LiftsList :=
  List.mem_of_elem_eq_true special_lifts_elem.1

theorem liftDiagI_mem : liftDiagI ∈ spin4LiftsList :=
  List.mem_of_elem_eq_true special_lifts_elem.2.1

theorem liftDiagJ_mem : liftDiagJ ∈ spin4LiftsList :=
  List.mem_of_elem_eq_true special_lifts_elem.2.2.1

theorem liftDiagW_mem : liftDiagW ∈ spin4LiftsList :=
  List.mem_of_elem_eq_true special_lifts_elem.2.2.2

theorem plaquetteDefectTorus4D_nonneg {L : Fin 4 → ℕ}
    (U : GaugeConfig 2 L) (p : Plaquette4D L) :
    0 ≤ plaquetteDefectTorus4D U p := by
  have hQ := isQuatMat_of_sun2 (plaquetteHolonomy U p)
  have hnorm := quatMatNormSq_sun2' (plaquetteHolonomy U p)
  rw [quatMatNormSq_of_isQuatMat hQ] at hnorm
  have hre : quatMatRe (plaquetteHolonomy U p).1 = ((plaquetteHolonomy U p).1 0 0).re := by
    unfold quatMatRe
    rw [Matrix.trace_fin_two, hQ.1]
    simp
  unfold plaquetteDefectTorus4D
  change 0 ≤ 1 - quatMatRe (plaquetteHolonomy U p).1
  rw [hre]
  nlinarith [sq_nonneg (((plaquetteHolonomy U p).1 0 0).re - 1),
    sq_nonneg (((plaquetteHolonomy U p).1 0 0).im),
    sq_nonneg (((plaquetteHolonomy U p).1 0 1).re),
    sq_nonneg (((plaquetteHolonomy U p).1 0 1).im)]

theorem plaquetteHolonomy_eq_one_of_defect_eq_zero {L : Fin 4 → ℕ}
    (U : GaugeConfig 2 L) (p : Plaquette4D L)
    (hd : plaquetteDefectTorus4D U p = 0) :
    plaquetteHolonomy U p = 1 := by
  set P := plaquetteHolonomy U p
  have hQ := isQuatMat_of_sun2 P
  have hnorm := quatMatNormSq_sun2' P
  rw [quatMatNormSq_of_isQuatMat hQ] at hnorm
  have hre : (P.1 0 0).re = 1 := by
    have hr : quatMatRe P.1 = (P.1 0 0).re := by
      unfold quatMatRe; rw [Matrix.trace_fin_two, hQ.1]; simp
    unfold plaquetteDefectTorus4D at hd
    change 1 - quatMatRe P.1 = 0 at hd
    linarith
  rw [hre] at hnorm
  have him00 : (P.1 0 0).im = 0 := by
    nlinarith [sq_nonneg (P.1 0 1).re, sq_nonneg (P.1 0 1).im]
  have hre01 : (P.1 0 1).re = 0 := by
    nlinarith [sq_nonneg (P.1 0 0).im, sq_nonneg (P.1 0 1).im]
  have him01 : (P.1 0 1).im = 0 := by
    nlinarith [sq_nonneg (P.1 0 0).im, sq_nonneg (P.1 0 1).re]
  have h00 : P.1 0 0 = 1 := Complex.ext hre him00
  have h01 : P.1 0 1 = 0 := Complex.ext hre01 him01
  have h11 : P.1 1 1 = 1 := by rw [hQ.1, h00]; simp
  have h10 : P.1 1 0 = 0 := by rw [hQ.2, h01]; simp
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

def lineSite01 {L : ℕ} (t y₁ : ZMod L) : Site4D (isoTorus4D L)
  | 0 => t
  | 1 => y₁
  | _ => 0

private theorem shiftSite_lineSite01_zero {L : ℕ} (t y₁ : ZMod L) :
    shiftSite (lineSite01 t y₁) 0 = lineSite01 (t + 1) y₁ := by
  ext ν; fin_cases ν <;> rfl

private theorem shiftSite_lineSite01_one {L : ℕ} (t y₁ : ZMod L) :
    shiftSite (lineSite01 t y₁) 1 = lineSite01 t (y₁ + 1) := by
  ext ν; fin_cases ν <;> rfl

def axisPath0 {L : ℕ} (U : GaugeConfig 2 (isoTorus4D L)) (y₁ : ZMod L) : ℕ → SUN 2
  | 0 => 1
  | n + 1 => axisPath0 U y₁ n * U (lineSite01 (n : ZMod L) y₁, 0)

private theorem axisPath0_pureGauge {L : ℕ} (φ : Site4D (isoTorus4D L) → SUN 2)
    (y₁ : ZMod L) (n : ℕ) :
    axisPath0 (gaugeTransform φ (fun _ => 1)) y₁ n =
      φ (lineSite01 0 y₁) * (φ (lineSite01 (n : ZMod L) y₁))⁻¹ := by
  induction n with
  | zero => simp [axisPath0]
  | succ n ih =>
      simp only [axisPath0, ih, gaugeTransform, shiftSite_lineSite01_zero, Nat.cast_add,
        Nat.cast_one]
      group

private theorem axisPath0_flat_parallel {L : ℕ} (U : GaugeConfig 2 (isoTorus4D L))
    (hflat : ∀ p : Plaquette4D (isoTorus4D L), plaquetteHolonomy U p = 1)
    (y₁ : ZMod L) (n : ℕ) :
    axisPath0 U y₁ n * U (lineSite01 (n : ZMod L) y₁, 1) =
      U (lineSite01 0 y₁, 1) * axisPath0 U (y₁ + 1) n := by
  induction n with
  | zero => simp [axisPath0]
  | succ n ih =>
      have h01_lt : (0 : Fin 4) < 1 := by decide
      have hp := hflat ⟨(lineSite01 (n : ZMod L) y₁, 0, 1), h01_lt⟩
      unfold plaquetteHolonomy at hp
      dsimp only at hp
      rw [shiftSite_lineSite01_zero, shiftSite_lineSite01_one] at hp
      have hsq : U (lineSite01 (n : ZMod L) y₁, 0) *
            U (lineSite01 ((n : ZMod L) + 1) y₁, 1) =
          U (lineSite01 (n : ZMod L) y₁, 1) *
            U (lineSite01 (n : ZMod L) (y₁ + 1), 0) := by
        have h1 : U (lineSite01 (n : ZMod L) y₁, 0) *
            U (lineSite01 ((n : ZMod L) + 1) y₁, 1) *
            (U (lineSite01 (n : ZMod L) (y₁ + 1), 0))⁻¹ *
            (U (lineSite01 (n : ZMod L) y₁, 1))⁻¹ = 1 := hp
        calc U (lineSite01 (n : ZMod L) y₁, 0) * U (lineSite01 ((n : ZMod L) + 1) y₁, 1)
            = (U (lineSite01 (n : ZMod L) y₁, 0) * U (lineSite01 ((n : ZMod L) + 1) y₁, 1) *
                (U (lineSite01 (n : ZMod L) (y₁ + 1), 0))⁻¹ *
                (U (lineSite01 (n : ZMod L) y₁, 1))⁻¹) *
              (U (lineSite01 (n : ZMod L) y₁, 1) *
                U (lineSite01 (n : ZMod L) (y₁ + 1), 0)) := by group
          _ = U (lineSite01 (n : ZMod L) y₁, 1) * U (lineSite01 (n : ZMod L) (y₁ + 1), 0) := by
              rw [h1, one_mul]
      simp only [axisPath0, Nat.cast_add, Nat.cast_one]
      rw [mul_assoc, hsq, ← mul_assoc, ih, mul_assoc]

private theorem siteGauge_const_of_ab_eq {L : ℕ} {g : SpinLiftData}
    (hg : isValidSpinLift g = true) (hab : g.1 = g.2.1) (x : Site4D (isoTorus4D L)) :
    siteGauge g hg x = liftSU2B g hg := by
  unfold siteGauge liftSU2A liftSU2B
  split_ifs with hx
  · apply mkSU2Z_eq_of_scaled; rw [hab]
  · rfl

private theorem central_of_comm_diagIJ {M : SUN 2}
    (hI : liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem) * M *
      (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem))⁻¹ = M)
    (hJ : liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem) * M *
      (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem))⁻¹ = M) :
    M.1 = ((quatMatRe M.1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    quatMatRe M.1 ^ 2 = 1 := by
  set qI := liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem)
  set qJ := liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem)
  have hIm : (qI * M).1 = (M * qI).1 := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp hI)
  have hJm : (qJ * M).1 = (M * qJ).1 := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp hJ)
  have hQ := isQuatMat_of_sun2 M
  have h01_re : (M.1 0 1).re = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hIm 0) 1)
    dsimp [qI, liftSU2B, liftDiagI, mkSU2Z, quatIntMat] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have h01_im : (M.1 0 1).im = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun hIm 0) 1)
    dsimp [qI, liftSU2B, liftDiagI, mkSU2Z, quatIntMat] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  have h00_im : (M.1 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hJm 0) 1)
    dsimp [qJ, liftSU2B, liftDiagJ, mkSU2Z, quatIntMat] at h
    simp [Matrix.mul_apply, Fin.sum_univ_two, hQ.1] at h
    linarith
  have h01 : M.1 0 1 = 0 := Complex.ext h01_re h01_im
  have h10 : M.1 1 0 = 0 := by rw [hQ.2, h01]; simp
  have hre : quatMatRe M.1 = (M.1 0 0).re := by
    unfold quatMatRe; rw [Matrix.trace_fin_two, hQ.1]; simp
  have h00 : M.1 0 0 = ((quatMatRe M.1 : ℝ) : ℂ) := by
    apply Complex.ext (by simp [hre]) (by simp [h00_im])
  have h11 : M.1 1 1 = ((quatMatRe M.1 : ℝ) : ℂ) := by
    rw [hQ.1, h00]; simp [Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · have hn := quatMatNormSq_sun2' M
    rw [quatMatNormSq_of_isQuatMat hQ, ← hre, h00_im, h01_re, h01_im] at hn
    linarith

private theorem line_link_central_of_equiv {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) {y₁ : ZMod L} (hy₁ : -y₁ = y₁) (t : ZMod L) :
    (U (lineSite01 t y₁, 0)).1 =
      ((quatMatRe (U (lineSite01 t y₁, 0)).1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    quatMatRe (U (lineSite01 t y₁, 0)).1 ^ 2 = 1 := by
  have hsiteI : actSite (invLift liftDiagI) (lineSite01 t y₁) = lineSite01 t y₁ := by
    ext ν; fin_cases ν <;> simp [actSite, invLift, liftDiagI, lineSite01, getP4, getS4, mkS4]
  have hsiteJ : actSite (invLift liftDiagJ) (lineSite01 t y₁) = lineSite01 t y₁ := by
    ext ν; fin_cases ν <;>
      simp [actSite, invLift, liftDiagJ, lineSite01, getP4, getS4, mkS4, hy₁]
  have hvI := valid_of_mem_spin4Lifts liftDiagI_mem
  have hvJ := valid_of_mem_spin4Lifts liftDiagJ_mem
  have hI : liftSU2B liftDiagI hvI * U (lineSite01 t y₁, 0) * (liftSU2B liftDiagI hvI)⁻¹ =
      U (lineSite01 t y₁, 0) := by
    have h := congrFun (hU liftDiagI liftDiagI_mem) (lineSite01 t y₁, 0)
    have hdef : actConfig liftDiagI hvI U (lineSite01 t y₁, 0) =
        siteGauge liftDiagI hvI (actSite (invLift liftDiagI) (lineSite01 t y₁)) *
          U (actSite (invLift liftDiagI) (lineSite01 t y₁), 0) *
          (siteGauge liftDiagI hvI
            (shiftSite (actSite (invLift liftDiagI) (lineSite01 t y₁)) 0))⁻¹ := rfl
    rw [hdef, hsiteI, siteGauge_const_of_ab_eq hvI rfl, siteGauge_const_of_ab_eq hvI rfl] at h
    exact h
  have hJ : liftSU2B liftDiagJ hvJ * U (lineSite01 t y₁, 0) * (liftSU2B liftDiagJ hvJ)⁻¹ =
      U (lineSite01 t y₁, 0) := by
    have h := congrFun (hU liftDiagJ liftDiagJ_mem) (lineSite01 t y₁, 0)
    have hdef : actConfig liftDiagJ hvJ U (lineSite01 t y₁, 0) =
        siteGauge liftDiagJ hvJ (actSite (invLift liftDiagJ) (lineSite01 t y₁)) *
          U (actSite (invLift liftDiagJ) (lineSite01 t y₁), 0) *
          (siteGauge liftDiagJ hvJ
            (shiftSite (actSite (invLift liftDiagJ) (lineSite01 t y₁)) 0))⁻¹ := rfl
    rw [hdef, hsiteJ, siteGauge_const_of_ab_eq hvJ rfl, siteGauge_const_of_ab_eq hvJ rfl] at h
    exact h
  exact central_of_comm_diagIJ hI hJ

private theorem quatMatRe_axisPath0_eq_prod {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) {y₁ : ZMod L} (hy₁ : -y₁ = y₁) (n : ℕ) :
    quatMatRe (axisPath0 U y₁ n).1 =
      ∏ k ∈ Finset.range n, quatMatRe (U (lineSite01 (k : ZMod L) y₁, 0)).1 := by
  induction n with
  | zero =>
      simp [axisPath0, quatMatRe, Matrix.trace_fin_two]
  | succ n ih =>
      obtain ⟨hscalar, _⟩ := line_link_central_of_equiv hU hy₁ (n : ZMod L)
      have hstep : quatMatRe (axisPath0 U y₁ (n + 1)).1 =
          quatMatRe (axisPath0 U y₁ n).1 * quatMatRe (U (lineSite01 (n : ZMod L) y₁, 0)).1 := by
        change quatMatRe ((axisPath0 U y₁ n).1 * (U (lineSite01 (n : ZMod L) y₁, 0)).1) = _
        conv_lhs => arg 1; arg 2; rw [hscalar]
        rw [Matrix.mul_smul, Matrix.mul_one, quatMatRe_real_smul, mul_comm]
      rw [hstep, ih, Finset.prod_range_succ]

private theorem prod_range_two_mul_pair {R : Type*} [CommMonoid R] (m : ℕ) (f : ℕ → R) :
    (∏ k ∈ Finset.range (2 * m), f k) =
      ∏ k ∈ Finset.range m, (f k * f (2 * m - 1 - k)) := by
  have h2m : 2 * m = m + m := two_mul m
  conv_lhs => rw [h2m]
  rw [Finset.prod_range_add, ← Finset.prod_range_reflect (fun k => f (m + k)) m,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have hidx : m + (m - 1 - k) = 2 * m - 1 - k := by omega
  rw [hidx]

private theorem centralInv_link_rel {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) {y₁ : ZMod L} (hy₁ : -y₁ = y₁) (t : ZMod L) :
    U (lineSite01 (-t - 1) y₁, 0) =
      (siteGauge liftCentralInv (valid_of_mem_spin4Lifts liftCentralInv_mem) (lineSite01 t y₁) *
        U (lineSite01 t y₁, 0) *
        (siteGauge liftCentralInv (valid_of_mem_spin4Lifts liftCentralInv_mem)
          (lineSite01 (t + 1) y₁))⁻¹)⁻¹ := by
  have hvC := valid_of_mem_spin4Lifts liftCentralInv_mem
  have h := congrFun (hU liftCentralInv liftCentralInv_mem) (lineSite01 (-t - 1) y₁, 0)
  have hdef : actConfig liftCentralInv hvC U (lineSite01 (-t - 1) y₁, 0) =
      (siteGauge liftCentralInv hvC
          (actSite (invLift liftCentralInv) (shiftSite (lineSite01 (-t - 1) y₁) 0)) *
        U (actSite (invLift liftCentralInv) (shiftSite (lineSite01 (-t - 1) y₁) 0), 0) *
        (siteGauge liftCentralInv hvC
          (shiftSite (actSite (invLift liftCentralInv)
            (shiftSite (lineSite01 (-t - 1) y₁) 0)) 0))⁻¹)⁻¹ := rfl
  rw [hdef, shiftSite_lineSite01_zero] at h
  have hact : actSite (invLift liftCentralInv) (lineSite01 (-t - 1 + 1) y₁) = lineSite01 t y₁ := by
    have ht : -t - 1 + 1 = -t := by ring
    rw [ht]
    ext ν; fin_cases ν <;>
      simp [actSite, invLift, liftCentralInv, lineSite01, getP4, getS4, mkS4, hy₁]
  rw [hact, shiftSite_lineSite01_zero] at h
  exact h.symm

private theorem liftSU2B_centralInv :
    liftSU2B liftCentralInv (valid_of_mem_spin4Lifts liftCentralInv_mem) = 1 :=
  mkSU2Z_one 2 (by decide)

private theorem liftSU2A_centralInv_coe :
    (liftSU2A liftCentralInv (valid_of_mem_spin4Lifts liftCentralInv_mem)).1 =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [liftSU2A, liftCentralInv, mkSU2Z, quatIntMat]

private theorem quatMatRe_axisPath0_half_eq_one {L m : ℕ} (hLm : L = 2 * m) (hm : 2 ≤ m)
    {U : GaugeConfig 2 (isoTorus4D L)} (hU : U ∈ EquivConfigs L) :
    quatMatRe (axisPath0 U (m : ZMod L) L).1 = 1 := by
  have hL4 : 4 ≤ L := by omega
  have hy₁ : -(m : ZMod L) = (m : ZMod L) := by
    apply add_left_cancel (a := (m : ZMod L))
    rw [add_neg_cancel]
    have h2 : (m : ZMod L) + (m : ZMod L) = ((2 * m : ℕ) : ZMod L) := by push_cast; ring
    rw [h2, ← hLm, ZMod.natCast_self]
  have hm_ne : (m : ZMod L) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), zmod_val_zero' hL4] at hv
    omega
  rw [quatMatRe_axisPath0_eq_prod hU hy₁]
  have hrange : Finset.range L = Finset.range (2 * m) := congrArg Finset.range hLm
  rw [hrange, prod_range_two_mul_pair]
  refine Finset.prod_eq_one fun k hk => ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have hk_cast : ((2 * m - 1 - k : ℕ) : ZMod L) = -(k : ZMod L) - 1 := by
    apply add_right_cancel (b := (k : ZMod L) + 1)
    have h1 : ((2 * m - 1 - k : ℕ) : ZMod L) + ((k : ZMod L) + 1) =
        ((2 * m - 1 - k + k + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [h1]
    have h2 : 2 * m - 1 - k + k + 1 = L := by omega
    rw [h2, ZMod.natCast_self]
    ring
  rw [hk_cast, centralInv_link_rel hU hy₁ (k : ZMod L)]
  have hs1 : lineSite01 (k : ZMod L) (m : ZMod L) ≠ 0 := fun h =>
    hm_ne (congrFun h 1)
  have hs2 : lineSite01 ((k : ZMod L) + 1) (m : ZMod L) ≠ 0 := fun h =>
    hm_ne (congrFun h 1)
  unfold siteGauge
  simp only [hs1, hs2, ↓reduceIte, liftSU2B_centralInv, one_mul, inv_one, mul_one,
    sun2_inv_val, quatMatRe_conjTranspose]
  simpa only [pow_two] using (line_link_central_of_equiv hU hy₁ (k : ZMod L)).2

private theorem quatMatRe_axisPath0_zero_eq_neg_one {L m : ℕ} (hLm : L = 2 * m) (hm : 2 ≤ m)
    {U : GaugeConfig 2 (isoTorus4D L)} (hU : U ∈ EquivConfigs L) :
    quatMatRe (axisPath0 U 0 L).1 = -1 := by
  have hL4 : 4 ≤ L := by omega
  have hy₁ : -(0 : ZMod L) = (0 : ZMod L) := neg_zero
  rw [quatMatRe_axisPath0_eq_prod hU hy₁]
  have hrange : Finset.range L = Finset.range (2 * m) := congrArg Finset.range hLm
  rw [hrange, prod_range_two_mul_pair]
  have hm_succ : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hm_succ, Finset.prod_range_succ']
  have hpair_cast : ∀ k : ℕ, k < m →
      ((2 * ((m - 1) + 1) - 1 - k : ℕ) : ZMod L) = -(k : ZMod L) - 1 := by
    intro k hkm
    apply add_right_cancel (b := (k : ZMod L) + 1)
    have h1 : ((2 * ((m - 1) + 1) - 1 - k : ℕ) : ZMod L) + ((k : ZMod L) + 1) =
        ((2 * ((m - 1) + 1) - 1 - k + k + 1 : ℕ) : ZMod L) := by push_cast; ring
    rw [h1]
    have h2 : 2 * ((m - 1) + 1) - 1 - k + k + 1 = L := by omega
    rw [h2, ZMod.natCast_self]
    ring
  have htail : (∏ k ∈ Finset.range (m - 1),
      (quatMatRe (U (lineSite01 ((k + 1 : ℕ) : ZMod L) 0, 0)).1 *
       quatMatRe (U (lineSite01 (((2 * ((m - 1) + 1) - 1 - (k + 1) : ℕ) : ZMod L)) 0, 0)).1)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk1_lt : k + 1 < m := by have := Finset.mem_range.mp hk; omega
    rw [hpair_cast (k + 1) hk1_lt, centralInv_link_rel hU hy₁ ((k + 1 : ℕ) : ZMod L)]
    have hs1 : lineSite01 ((k + 1 : ℕ) : ZMod L) 0 ≠ 0 := by
      intro h0
      have h00 : ((k + 1 : ℕ) : ZMod L) = 0 := congrFun h0 0
      have hv := congrArg ZMod.val h00
      rw [ZMod.val_natCast_of_lt (by omega), zmod_val_zero' hL4] at hv
      omega
    have hs2 : lineSite01 (((k + 1 : ℕ) : ZMod L) + 1) 0 ≠ 0 := by
      intro h0
      have hc : ((k + 1 : ℕ) : ZMod L) + 1 = ((k + 2 : ℕ) : ZMod L) := by push_cast; ring
      have h00 : ((k + 1 : ℕ) : ZMod L) + 1 = 0 := congrFun h0 0
      rw [hc] at h00
      have hv := congrArg ZMod.val h00
      rw [ZMod.val_natCast_of_lt (by omega), zmod_val_zero' hL4] at hv
      omega
    unfold siteGauge
    simp only [hs1, hs2, ↓reduceIte, liftSU2B_centralInv, one_mul, inv_one, mul_one,
      sun2_inv_val, quatMatRe_conjTranspose]
    simpa only [pow_two] using (line_link_central_of_equiv hU hy₁ ((k + 1 : ℕ) : ZMod L)).2
  have hhead :
      quatMatRe (U (lineSite01 ((0 : ℕ) : ZMod L) 0, 0)).1 *
      quatMatRe (U (lineSite01 (((2 * ((m - 1) + 1) - 1 - 0 : ℕ) : ZMod L)) 0, 0)).1 = -1 := by
    rw [hpair_cast 0 (by omega), Nat.cast_zero, centralInv_link_rel hU hy₁ 0, zero_add]
    have hs0 : lineSite01 (0 : ZMod L) 0 = 0 := by ext ν; fin_cases ν <;> rfl
    have hs1 : lineSite01 (1 : ZMod L) 0 ≠ 0 := by
      intro h0
      exact (zmod_distinct_basic hL4).1 (congrFun h0 0)
    unfold siteGauge
    simp only [hs0, hs1, ↓reduceIte, liftSU2B_centralInv, inv_one, mul_one, sun2_inv_val,
      Submonoid.coe_mul, liftSU2A_centralInv_coe, Matrix.neg_mul, Matrix.one_mul,
      Matrix.conjTranspose_neg, quatMatRe_neg, quatMatRe_conjTranspose]
    have hsq := (line_link_central_of_equiv hU hy₁ 0).2
    rw [hs0] at hsq
    nlinarith
  rw [htail, hhead, one_mul]

theorem not_isPureGaugeTorus4D_of_equiv {L : ℕ} [NeZero L]
    (hL : 4 ≤ L) (heven : Even L) {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) :
    ¬ IsPureGaugeTorus4D U := by
  obtain ⟨m, hm_eq⟩ := heven
  have hLm : L = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hneg1 := quatMatRe_axisPath0_zero_eq_neg_one hLm hm2 hU
  rintro ⟨φ, rfl⟩
  have hpg := axisPath0_pureGauge φ 0 L
  rw [ZMod.natCast_self, mul_inv_cancel] at hpg
  rw [hpg] at hneg1
  norm_num [quatMatRe, Matrix.trace_fin_two] at hneg1

theorem wilsonDefectActionTorus4D_pos_of_equiv {L : ℕ} [NeZero L]
    (hL : 4 ≤ L) (heven : Even L) {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) :
    0 < wilsonDefectActionTorus4D U := by
  obtain ⟨m, hm_eq⟩ := heven
  have hLm : L = 2 * m := by omega
  have hm2 : 2 ≤ m := by omega
  have hnonneg : 0 ≤ wilsonDefectActionTorus4D U := by
    unfold wilsonDefectActionTorus4D wilsonAction
    rw [one_mul]
    exact Finset.sum_nonneg fun p _ => plaquetteDefectTorus4D_nonneg U p
  rcases lt_or_eq_of_le hnonneg with hpos | hzero
  · exact hpos
  · exfalso
    have hsum0 : (∑ p : Plaquette4D (isoTorus4D L), plaquetteDefectTorus4D U p) = 0 := by
      unfold wilsonDefectActionTorus4D wilsonAction at hzero
      rw [one_mul] at hzero
      exact hzero.symm
    have hflat : ∀ p : Plaquette4D (isoTorus4D L), plaquetteHolonomy U p = 1 := by
      intro p
      apply plaquetteHolonomy_eq_one_of_defect_eq_zero
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
        plaquetteDefectTorus4D_nonneg U q).mp hsum0 p (Finset.mem_univ p)
    have hstep : ∀ y₁ : ZMod L,
        quatMatRe (axisPath0 U (y₁ + 1) L).1 = quatMatRe (axisPath0 U y₁ L).1 := by
      intro y₁
      have hp := axisPath0_flat_parallel U hflat y₁ L
      rw [ZMod.natCast_self] at hp
      have hconj : axisPath0 U (y₁ + 1) L =
          (U (lineSite01 0 y₁, 1))⁻¹ * axisPath0 U y₁ L * ((U (lineSite01 0 y₁, 1))⁻¹)⁻¹ := by
        rw [inv_inv]
        calc axisPath0 U (y₁ + 1) L
            = (U (lineSite01 0 y₁, 1))⁻¹ * (U (lineSite01 0 y₁, 1) * axisPath0 U (y₁ + 1) L) := by
                group
          _ = (U (lineSite01 0 y₁, 1))⁻¹ * axisPath0 U y₁ L * U (lineSite01 0 y₁, 1) := by
                rw [← hp, mul_assoc]
      rw [hconj]
      exact quatMatRe_conj_sun2' (U (lineSite01 0 y₁, 1))⁻¹ (axisPath0 U y₁ L)
    have hind : ∀ r : ℕ,
        quatMatRe (axisPath0 U (r : ZMod L) L).1 = quatMatRe (axisPath0 U 0 L).1 := by
      intro r
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.cast_add, Nat.cast_one, hstep, ih]
    have h1 := quatMatRe_axisPath0_half_eq_one hLm hm2 hU
    have hm1 := quatMatRe_axisPath0_zero_eq_neg_one hLm hm2 hU
    have heq := hind m
    linarith


def findOrbitWitness (ν₁ ν₂ μ₁ μ₂ : Fin 4) (b₁ b₂ : Bool) : SpinLiftData :=
  (spin4LiftsList.find? fun g =>
    (getP4 g.2.2.2.1 ν₁ == μ₁) && (getP4 g.2.2.2.1 ν₂ == μ₂) &&
    (getS4 g.2.2.2.2 μ₁ == b₁) && (getS4 g.2.2.2.2 μ₂ == b₂)).getD spinId

private theorem findOrbitWitness_ok :
    planes6All.all (fun p =>
      planes6All.all (fun q =>
        ([false, true] : List Bool).all (fun b₁ =>
          ([false, true] : List Bool).all (fun b₂ =>
            let g := findOrbitWitness p.1 p.2 q.1 q.2 b₁ b₂
            spin4LiftsList.elem g &&
            (getP4 g.2.2.2.1 p.1 == q.1) &&
            (getP4 g.2.2.2.1 p.2 == q.2) &&
            (getS4 g.2.2.2.2 q.1 == b₁) &&
            (getS4 g.2.2.2.2 q.2 == b₂))))) = true := by decide

private theorem planePair_mem_planes6All (p : PlanePair4D) :
    p.1 ∈ planes6All := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  dsimp only
  revert hij
  fin_cases i <;> fin_cases j <;> decide

private theorem findOrbitWitness_spec (p q : PlanePair4D) (b₁ b₂ : Bool) :
    let g := findOrbitWitness p.1.1 p.1.2 q.1.1 q.1.2 b₁ b₂
    g ∈ spin4LiftsList ∧
    getP4 g.2.2.2.1 p.1.1 = q.1.1 ∧
    getP4 g.2.2.2.1 p.1.2 = q.1.2 ∧
    getS4 g.2.2.2.2 q.1.1 = b₁ ∧
    getS4 g.2.2.2.2 q.1.2 = b₂ := by
  have h1 := List.all_eq_true.mp findOrbitWitness_ok p.1 (planePair_mem_planes6All p)
  have h2 := List.all_eq_true.mp h1 q.1 (planePair_mem_planes6All q)
  have h3 := List.all_eq_true.mp h2 b₁ (by cases b₁ <;> decide)
  have h4 := List.all_eq_true.mp h3 b₂ (by cases b₂ <;> decide)
  dsimp only at h4
  simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq, beq_iff_eq] at h4
  exact ⟨h4.1.1.1.1, h4.1.1.1.2, h4.1.1.2, h4.1.2, h4.2⟩

private theorem zmod_ne_neg_sub_one_of_even {L : ℕ} (heven : Even L) (u : ZMod L) :
    u ≠ -u - 1 := by
  obtain ⟨m, hm⟩ := heven
  have hdiv : 2 ∣ L := ⟨m, by omega⟩
  let φ : ZMod L →+* ZMod 2 := ZMod.castHom hdiv (ZMod 2)
  intro h
  have h2 : φ u = -φ u - 1 := by
    have := congrArg φ h
    simpa only [map_sub, map_neg, map_one] using this
  have hno : ∀ x : ZMod 2, x ≠ -x - 1 := by decide
  exact hno (φ u) h2

theorem plaquetteDefectTorus4D_le_div_24_of_equiv {L : ℕ} [NeZero L]
    (heven : Even L) {U : GaugeConfig 2 (isoTorus4D L)} (hU : U ∈ EquivConfigs L)
    (p : Plaquette4D (isoTorus4D L)) :
    plaquetteDefectTorus4D U p ≤ wilsonDefectActionTorus4D U / 24 := by
  let pPlane : PlanePair4D := ⟨(p.1.2.1, p.1.2.2), p.2⟩
  let W := PlanePair4D × Bool × Bool
  let orb : W → Plaquette4D (isoTorus4D L) := fun w =>
    let g := findOrbitWitness pPlane.1.1 pPlane.1.2 w.1.1.1 w.1.1.2 w.2.1 w.2.2
    pullbackPlaquette g (valid_of_mem_spin4Lifts (findOrbitWitness_spec pPlane w.1 w.2.1 w.2.2).1) p
  have horb_coord : ∀ w : W,
      (orb w).1.2 = w.1.1 ∧
      (orb w).1.1 w.1.1.1 = (if w.2.1 then p.1.1 p.1.2.1 else -p.1.1 p.1.2.1 - 1) ∧
      (orb w).1.1 w.1.1.2 = (if w.2.2 then p.1.1 p.1.2.2 else -p.1.1 p.1.2.2 - 1) := by
    rintro ⟨q, b₁, b₂⟩
    obtain ⟨hg_mem, hσ1, hσ2, hε1, hε2⟩ := findOrbitWitness_spec pPlane q b₁ b₂
    have hvg := valid_of_mem_spin4Lifts hg_mem
    set g := findOrbitWitness pPlane.1.1 pPlane.1.2 q.1.1 q.1.2 b₁ b₂
    have hne12 : q.1.1 ≠ q.1.2 := ne_of_lt q.2
    have hp1 : getP4 g.2.2.1 q.1.1 = p.1.2.1 := by
      rw [← hσ1]; exact perm_right_inv_of_valid hvg p.1.2.1
    have hp2 : getP4 g.2.2.1 q.1.2 = p.1.2.2 := by
      rw [← hσ2]; exact perm_right_inv_of_valid hvg p.1.2.2
    have hinv_fields : (invLift g).2.2.2.1 = g.2.2.1 ∧
        ∀ ν : Fin 4, getS4 (invLift g).2.2.2.2 ν = getS4 g.2.2.2.2 (getP4 g.2.2.2.1 ν) := by
      rcases g with ⟨_, _, _, _, _⟩; exact ⟨rfl, fun _ => getS4_mkS4 _ _⟩
    have hx0_1 : actSite (invLift g) p.1.1 q.1.1 =
        if b₁ then p.1.1 p.1.2.1 else -p.1.1 p.1.2.1 := by
      unfold actSite
      dsimp only
      rw [hinv_fields.1, hinv_fields.2, hp1]
      dsimp only [pPlane] at hσ1
      rw [hσ1, hε1]
    have hx0_2 : actSite (invLift g) p.1.1 q.1.2 =
        if b₂ then p.1.1 p.1.2.2 else -p.1.1 p.1.2.2 := by
      unfold actSite
      dsimp only
      rw [hinv_fields.1, hinv_fields.2, hp2]
      dsimp only [pPlane] at hσ2
      rw [hσ2, hε2]
    have hup : ∀ (x : Site4D (isoTorus4D L)) (μ₁ μ₂ : Fin 4) (hne : μ₁ ≠ μ₂),
        μ₁ = q.1.1 → μ₂ = q.1.2 →
        unorderedPlaquette4D x μ₁ μ₂ hne = ⟨(x, q.1.1, q.1.2), q.2⟩ := by
      rintro x _ _ hne rfl rfl
      unfold unorderedPlaquette4D
      split_ifs with h'
      · rfl
      · exact absurd q.2 h'
    have horb_eq : orb (q, b₁, b₂) = pullbackPlaquette g hvg p := rfl
    rw [horb_eq]
    dsimp only [pPlane] at hσ1 hσ2
    unfold pullbackPlaquette
    dsimp only
    rw [hup _ _ _ _ hσ1 hσ2]
    dsimp only
    rw [hσ1, hσ2, hε1, hε2]
    refine ⟨rfl, ?_, ?_⟩
    · cases b₁ <;> cases b₂ <;> simp [unShiftSite, hne12, hx0_1]
    · cases b₁ <;> cases b₂ <;> simp [unShiftSite, hne12.symm, hx0_2]
  have horb_inj : Function.Injective orb := by
    rintro ⟨q, b₁, b₂⟩ ⟨q', b₁', b₂'⟩ heq
    obtain ⟨hpl, hc1, hc2⟩ := horb_coord (q, b₁, b₂)
    obtain ⟨hpl', hc1', hc2'⟩ := horb_coord (q', b₁', b₂')
    have hq_eq : q = q' := Subtype.ext (by rw [← hpl, ← hpl', heq])
    subst hq_eq
    have hsite_eq : (orb (q, b₁, b₂)).1.1 = (orb (q, b₁', b₂')).1.1 :=
      congrArg Prod.fst (congrArg Subtype.val heq)
    have hb1 : b₁ = b₁' := by
      have hv1 : (if b₁ then p.1.1 p.1.2.1 else -p.1.1 p.1.2.1 - 1) =
          (if b₁' then p.1.1 p.1.2.1 else -p.1.1 p.1.2.1 - 1) := by
        rw [← hc1, ← hc1', hsite_eq]
      have hne := zmod_ne_neg_sub_one_of_even heven (p.1.1 p.1.2.1)
      cases b₁ <;> cases b₁'
      · rfl
      · exfalso; exact hne hv1.symm
      · exfalso; exact hne hv1
      · rfl
    have hb2 : b₂ = b₂' := by
      have hv2 : (if b₂ then p.1.1 p.1.2.2 else -p.1.1 p.1.2.2 - 1) =
          (if b₂' then p.1.1 p.1.2.2 else -p.1.1 p.1.2.2 - 1) := by
        rw [← hc2, ← hc2', hsite_eq]
      have hne := zmod_ne_neg_sub_one_of_even heven (p.1.1 p.1.2.2)
      cases b₂ <;> cases b₂'
      · rfl
      · exfalso; exact hne hv2.symm
      · exfalso; exact hne hv2
      · rfl
    subst hb1 hb2; rfl
  have horb_def : ∀ w : W, plaquetteDefectTorus4D U (orb w) = plaquetteDefectTorus4D U p := by
    intro w
    dsimp only [orb]
    set g := findOrbitWitness pPlane.1.1 pPlane.1.2 w.1.1.1 w.1.1.2 w.2.1 w.2.2
    have hg_mem := (findOrbitWitness_spec pPlane w.1 w.2.1 w.2.2).1
    rw [← plaquetteDefectTorus4D_actConfig hg_mem U p, hU g hg_mem]
  have hcardW : Fintype.card W = 24 := by decide
  have h24 : 24 * plaquetteDefectTorus4D U p ≤ wilsonDefectActionTorus4D U := by
    calc 24 * plaquetteDefectTorus4D U p
        = ∑ w : W, plaquetteDefectTorus4D U (orb w) := by
            simp_rw [horb_def]
            rw [Finset.sum_const, Finset.card_univ, hcardW, nsmul_eq_mul]
            norm_num
      _ = ∑ q ∈ Finset.univ.image orb, plaquetteDefectTorus4D U q :=
            (Finset.sum_image fun x _ y _ hxy => horb_inj hxy).symm
      _ ≤ ∑ q : Plaquette4D (isoTorus4D L), plaquetteDefectTorus4D U q :=
            Finset.sum_le_univ_sum_of_nonneg fun q => plaquetteDefectTorus4D_nonneg U q
      _ = wilsonDefectActionTorus4D U := by
            unfold wilsonDefectActionTorus4D wilsonAction plaquetteDefectTorus4D
            rw [one_mul]
  linarith

theorem linkDefectSumTorus4D_le_div_4_of_equiv {L : ℕ} [NeZero L]
    (heven : Even L) {U : GaugeConfig 2 (isoTorus4D L)} (hU : U ∈ EquivConfigs L)
    (e : Link4D (isoTorus4D L)) :
    linkDefectSumTorus4D U e ≤ wilsonDefectActionTorus4D U / 4 := by
  have hcard3 : ∀ μ : Fin 4, Fintype.card { ν : Fin 4 // μ ≠ ν } = 3 := by decide
  unfold linkDefectSumTorus4D
  calc (∑ ν : { ν : Fin 4 // e.2 ≠ ν },
          (plaquetteDefectTorus4D U (unorderedPlaquette4D e.1 e.2 ν.1 ν.2) +
            plaquetteDefectTorus4D U (unorderedPlaquette4D (unShiftSite e.1 ν.1) e.2 ν.1 ν.2)))
      ≤ ∑ _ν : { ν : Fin 4 // e.2 ≠ ν },
          (wilsonDefectActionTorus4D U / 24 + wilsonDefectActionTorus4D U / 24) := by
        refine Finset.sum_le_sum fun ν _ => add_le_add
          (plaquetteDefectTorus4D_le_div_24_of_equiv heven hU _)
          (plaquetteDefectTorus4D_le_div_24_of_equiv heven hU _)
    _ = wilsonDefectActionTorus4D U / 4 := by
        rw [Finset.sum_const, Finset.card_univ, hcard3 e.2, nsmul_eq_mul]
        push_cast
        ring

/-! ## Section 7: Lasso Parallel Transport, `{i, j, ω}` Stabilizer Non-Abelianity, and Main Theorem -/

/-- Based lattice path parallel transport on `(ℤ / L ℤ)⁴` starting at the origin `0`. -/
inductive PathFromZero {L : ℕ} (U : GaugeConfig 2 (isoTorus4D L)) :
    Site4D (isoTorus4D L) → SUN 2 → Prop
  | nil : PathFromZero U 0 1
  | stepPos {x : Site4D (isoTorus4D L)} {W : SUN 2} (μ : Fin 4) :
      PathFromZero U x W → PathFromZero U (shiftSite x μ) (W * U (x, μ))
  | stepNeg {x : Site4D (isoTorus4D L)} {W : SUN 2} (μ : Fin 4) :
      PathFromZero U x W → PathFromZero U (unShiftSite x μ) (W * (U (unShiftSite x μ, μ))⁻¹)

private theorem pathFromZero_lasso {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    {x : Site4D (isoTorus4D L)} {W : SUN 2} (hW : PathFromZero U x W) :
    ∀ {P : SUN 2}, (∀ Z : SUN 2, PathFromZero U x Z → PathFromZero U x (Z * P)) →
      PathFromZero U 0 (W * P * W⁻¹) := by
  induction hW with
  | nil =>
      intro P hP
      simpa using hP 1 PathFromZero.nil
  | @stepPos y V μ hV ih =>
      intro P hP
      let P' : SUN 2 := U (y, μ) * P * (U (y, μ))⁻¹
      have hP' : ∀ Z : SUN 2, PathFromZero U y Z → PathFromZero U y (Z * P') := by
        intro Z hZ
        have h1 := PathFromZero.stepPos μ hZ
        have h2 := hP _ h1
        have h3 := PathFromZero.stepNeg μ h2
        rw [unShiftSite_shiftSite] at h3
        have heq : Z * U (y, μ) * P * (U (y, μ))⁻¹ = Z * P' := by dsimp only [P']; group
        rwa [heq] at h3
      have h0 := ih hP'
      have heq0 : V * P' * V⁻¹ = (V * U (y, μ)) * P * (V * U (y, μ))⁻¹ := by
        dsimp only [P']; group
      rwa [heq0] at h0
  | @stepNeg y V μ hV ih =>
      intro P hP
      let P' : SUN 2 := (U (unShiftSite y μ, μ))⁻¹ * P * U (unShiftSite y μ, μ)
      have hP' : ∀ Z : SUN 2, PathFromZero U y Z → PathFromZero U y (Z * P') := by
        intro Z hZ
        have h1 := PathFromZero.stepNeg μ hZ
        have h2 := hP _ h1
        have h3 := PathFromZero.stepPos μ h2
        rw [shiftSite_unShiftSite] at h3
        have heq : Z * (U (unShiftSite y μ, μ))⁻¹ * P * U (unShiftSite y μ, μ) = Z * P' := by
          dsimp only [P']; group
        rwa [heq] at h3
      have h0 := ih hP'
      have heq0 : V * P' * V⁻¹ =
          (V * (U (unShiftSite y μ, μ))⁻¹) * P * (V * (U (unShiftSite y μ, μ))⁻¹)⁻¹ := by
        dsimp only [P']; group
      rwa [heq0] at h0

private theorem pathFromZero_plaquette {L : ℕ} (U : GaugeConfig 2 (isoTorus4D L))
    (p : Plaquette4D (isoTorus4D L)) {Z : SUN 2} (hZ : PathFromZero U p.1.1 Z) :
    PathFromZero U p.1.1 (Z * plaquetteHolonomy U p) := by
  set x := p.1.1
  set μ := p.1.2.1
  set ν := p.1.2.2
  have h1 := PathFromZero.stepPos μ hZ
  have h2 := PathFromZero.stepPos ν h1
  have hcomm : shiftSite (shiftSite x μ) ν = shiftSite (shiftSite x ν) μ :=
    shiftSite_comm x μ ν
  rw [hcomm] at h2
  have h3 := PathFromZero.stepNeg μ h2
  rw [unShiftSite_shiftSite] at h3
  have h4 := PathFromZero.stepNeg ν h3
  rw [unShiftSite_shiftSite] at h4
  have heq :
      Z * U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹ =
        Z * plaquetteHolonomy U p := by
    unfold plaquetteHolonomy; dsimp only [x, μ, ν]; group
  rwa [heq] at h4

private theorem exists_pathFromZero_add_nat {L : ℕ} (U : GaugeConfig 2 (isoTorus4D L))
    (μ : Fin 4) :
    ∀ (n : ℕ) {y : Site4D (isoTorus4D L)} {W : SUN 2},
      PathFromZero U y W →
      ∃ W' : SUN 2, PathFromZero U (Function.update y μ (y μ + (n : ZMod L))) W'
  | 0, y, W, h => ⟨W, by simpa using h⟩
  | n + 1, y, W, h => by
      obtain ⟨W₁, h₁⟩ := exists_pathFromZero_add_nat U μ n h
      refine ⟨W₁ * U (Function.update y μ (y μ + (n : ZMod L)), μ), ?_⟩
      have h2 := PathFromZero.stepPos μ h₁
      have hsite : shiftSite (Function.update y μ (y μ + (n : ZMod L))) μ =
          Function.update y μ (y μ + ((n + 1 : ℕ) : ZMod L)) := by
        ext ρ
        by_cases hρ : ρ = μ
        · subst hρ; simp [shiftSite]; ring
        · simp [shiftSite, hρ]
      rwa [hsite] at h2

private theorem exists_pathFromZero {L : ℕ} [NeZero L]
    (U : GaugeConfig 2 (isoTorus4D L)) (x : Site4D (isoTorus4D L)) :
    ∃ W : SUN 2, PathFromZero U x W := by
  have hcast : ∀ z : ZMod L, ((z.val : ℕ) : ZMod L) = z := ZMod.natCast_zmod_val
  obtain ⟨W₀, h₀⟩ := exists_pathFromZero_add_nat U 0 (x 0).val (PathFromZero.nil (U := U))
  obtain ⟨W₁, h₁⟩ := exists_pathFromZero_add_nat U 1 (x 1).val h₀
  obtain ⟨W₂, h₂⟩ := exists_pathFromZero_add_nat U 2 (x 2).val h₁
  obtain ⟨W₃, h₃⟩ := exists_pathFromZero_add_nat U 3 (x 3).val h₂
  refine ⟨W₃, ?_⟩
  have hsite :
      Function.update
        (Function.update
          (Function.update
            (Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L)))
            1
            ((Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L))) 1 + ((x 1).val : ZMod L)))
          2
          ((Function.update
            (Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L)))
            1
            ((Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L))) 1 + ((x 1).val : ZMod L))) 2 +
            ((x 2).val : ZMod L)))
        3
        ((Function.update
          (Function.update
            (Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L)))
            1
            ((Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L))) 1 + ((x 1).val : ZMod L)))
          2
          ((Function.update
            (Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L)))
            1
            ((Function.update (0 : Site4D (isoTorus4D L)) 0
              ((0 : Site4D (isoTorus4D L)) 0 + ((x 0).val : ZMod L))) 1 + ((x 1).val : ZMod L))) 2 +
            ((x 2).val : ZMod L))) 3 + ((x 3).val : ZMod L)) = x := by
    ext ν
    fin_cases ν <;> simp [hcast]
  rwa [hsite] at h₃

private theorem pathFromZero_gaugeTransform {L : ℕ} (φ : Site4D (isoTorus4D L) → SUN 2)
    {U : GaugeConfig 2 (isoTorus4D L)} {x : Site4D (isoTorus4D L)} {W : SUN 2}
    (h : PathFromZero U x W) :
    PathFromZero (gaugeTransform φ U) x (φ 0 * W * (φ x)⁻¹) := by
  induction h with
  | nil =>
      simpa using (PathFromZero.nil (U := gaugeTransform φ U))
  | @stepPos y V μ hV ih =>
      have h1 := PathFromZero.stepPos μ ih
      have heq : (φ 0 * V * (φ y)⁻¹) * gaugeTransform φ U (y, μ) =
          φ 0 * (V * U (y, μ)) * (φ (shiftSite y μ))⁻¹ := by
        unfold gaugeTransform; group
      rwa [heq] at h1
  | @stepNeg y V μ hV ih =>
      have h1 := PathFromZero.stepNeg μ ih
      have heq : (φ 0 * V * (φ y)⁻¹) * (gaugeTransform φ U (unShiftSite y μ, μ))⁻¹ =
          φ 0 * (V * (U (unShiftSite y μ, μ))⁻¹) * (φ (unShiftSite y μ))⁻¹ := by
        unfold gaugeTransform; rw [shiftSite_unShiftSite]; group
      rwa [heq] at h1

private theorem group_comm_inv_right {G : Type*} [Group G] {a b : G}
    (h : a * b = b * a) : a * b⁻¹ = b⁻¹ * a := by
  apply mul_left_cancel (a := b)
  calc b * (a * b⁻¹) = (b * a) * b⁻¹ := by group
    _ = (a * b) * b⁻¹ := by rw [h]
    _ = b * (b⁻¹ * a) := by group

private theorem group_comm_mul_left {G : Type*} [Group G] {a b c : G}
    (ha : a * c = c * a) (hb : b * c = c * b) : (a * b) * c = c * (a * b) := by
  calc (a * b) * c = a * (b * c) := by group
    _ = a * (c * b) := by rw [hb]
    _ = (a * c) * b := by group
    _ = (c * a) * b := by rw [ha]
    _ = c * (a * b) := by group

private theorem pathFromZero_comm_of_pairwise {L : ℕ} {V : GaugeConfig 2 (isoTorus4D L)}
    (hcomm : ∀ e₁ e₂ : Link4D (isoTorus4D L), V e₁ * V e₂ = V e₂ * V e₁)
    {x₁ x₂ : Site4D (isoTorus4D L)} {H₁ H₂ : SUN 2}
    (h₁ : PathFromZero V x₁ H₁) (h₂ : PathFromZero V x₂ H₂) :
    H₁ * H₂ = H₂ * H₁ := by
  have hlink : ∀ e : Link4D (isoTorus4D L), V e * H₂ = H₂ * V e := by
    intro e
    induction h₂ with
    | nil => simp
    | @stepPos y W μ _ ih =>
        exact (group_comm_mul_left ih.symm (hcomm _ e)).symm
    | @stepNeg y W μ _ ih =>
        exact (group_comm_mul_left ih.symm (group_comm_inv_right (hcomm e _)).symm).symm
  induction h₁ with
  | nil => simp
  | @stepPos y W μ _ ih =>
      exact group_comm_mul_left ih (hlink _)
  | @stepNeg y W μ _ ih =>
      exact group_comm_mul_left ih (group_comm_inv_right (hlink _).symm).symm

private theorem pathFromZero_comm_of_isAbelian {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hab : IsAbelianGaugeReducibleTorus4D U) {H₁ H₂ : SUN 2}
    (h₁ : PathFromZero U 0 H₁) (h₂ : PathFromZero U 0 H₂) :
    H₁ * H₂ = H₂ * H₁ := by
  obtain ⟨φ, hφ⟩ := hab
  have hc := pathFromZero_comm_of_pairwise hφ
    (pathFromZero_gaugeTransform φ h₁) (pathFromZero_gaugeTransform φ h₂)
  calc H₁ * H₂
      = (φ 0)⁻¹ * ((φ 0 * H₁ * (φ 0)⁻¹) * (φ 0 * H₂ * (φ 0)⁻¹)) * φ 0 := by group
    _ = (φ 0)⁻¹ * ((φ 0 * H₂ * (φ 0)⁻¹) * (φ 0 * H₁ * (φ 0)⁻¹)) * φ 0 := by rw [hc]
    _ = H₂ * H₁ := by group

private theorem equiv_link_constGauge {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (hab : g.1 = g.2.1) (y : Site4D (isoTorus4D L)) (μ : Fin 4) :
    let hvg := valid_of_mem_spin4Lifts hg
    let q := liftSU2B g hvg
    let ν := getP4 g.2.2.1 μ
    if getS4 g.2.2.2.2 μ then
      actSite g (shiftSite y μ) = shiftSite (actSite g y) ν ∧
      U (actSite g y, ν) = q * U (y, μ) * q⁻¹
    else
      actSite g (shiftSite y μ) = unShiftSite (actSite g y) ν ∧
      (U (unShiftSite (actSite g y) ν, ν))⁻¹ = q * U (y, μ) * q⁻¹ := by
  have hvg := valid_of_mem_spin4Lifts hg
  set q := liftSU2B g hvg
  set ν := getP4 g.2.2.1 μ
  have hL : getP4 g.2.2.2.1 ν = μ := perm_left_inv_of_valid hvg μ
  have hsh := actSite_shiftSite hg y μ
  cases hs : getS4 g.2.2.2.2 μ
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hsh ⊢
    refine ⟨hsh, ?_⟩
    have hev := congrFun (hU g hg) (unShiftSite (actSite g y) ν, ν)
    unfold actConfig actGeom gaugeTransform at hev
    dsimp only at hev
    simp only [hL, hs, Bool.false_eq_true, ↓reduceIte, shiftSite_unShiftSite,
      (actSite_inv_cancel hg y).1, siteGauge_const_of_ab_eq hvg hab] at hev
    rw [← hev, inv_inv]
  · simp only [hs, ↓reduceIte] at hsh ⊢
    refine ⟨hsh, ?_⟩
    have hev := congrFun (hU g hg) (actSite g y, ν)
    unfold actConfig actGeom gaugeTransform at hev
    dsimp only at hev
    simp only [hL, hs, ↓reduceIte, (actSite_inv_cancel hg y).1,
      siteGauge_const_of_ab_eq hvg hab] at hev
    exact hev.symm

private theorem pathFromZero_act_constGauge {L : ℕ} {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L) {g : SpinLiftData} (hg : g ∈ spin4LiftsList)
    (hab : g.1 = g.2.1) {x : Site4D (isoTorus4D L)} {W : SUN 2}
    (h : PathFromZero U x W) :
    PathFromZero U (actSite g x)
      (liftSU2B g (valid_of_mem_spin4Lifts hg) * W *
        (liftSU2B g (valid_of_mem_spin4Lifts hg))⁻¹) := by
  set q := liftSU2B g (valid_of_mem_spin4Lifts hg)
  induction h with
  | nil =>
      rw [actSite_zero]
      have h1 : q * 1 * q⁻¹ = 1 := by group
      rw [h1]
      exact PathFromZero.nil
  | @stepPos y V μ _ ih =>
      have hrel := equiv_link_constGauge hU hg hab y μ
      dsimp only at hrel
      set ν := getP4 g.2.2.1 μ
      cases hs : getS4 g.2.2.2.2 μ
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrel
        have hstep := PathFromZero.stepNeg ν ih
        rw [hrel.2, ← hrel.1] at hstep
        have heq : (q * V * q⁻¹) * (q * U (y, μ) * q⁻¹) = q * (V * U (y, μ)) * q⁻¹ := by group
        rwa [heq] at hstep
      · simp only [hs, ↓reduceIte] at hrel
        have hstep := PathFromZero.stepPos ν ih
        rw [hrel.2, ← hrel.1] at hstep
        have heq : (q * V * q⁻¹) * (q * U (y, μ) * q⁻¹) = q * (V * U (y, μ)) * q⁻¹ := by group
        rwa [heq] at hstep
  | @stepNeg y V μ _ ih =>
      set y' := unShiftSite y μ
      have hy : shiftSite y' μ = y := shiftSite_unShiftSite y μ
      have hrel := equiv_link_constGauge hU hg hab y' μ
      dsimp only at hrel
      rw [hy] at hrel
      set ν := getP4 g.2.2.1 μ
      cases hs : getS4 g.2.2.2.2 μ
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrel
        have hsite : shiftSite (actSite g y) ν = actSite g y' := by
          rw [hrel.1, shiftSite_unShiftSite]
        have hU_eq : U (actSite g y, ν) = q * (U (y', μ))⁻¹ * q⁻¹ := by
          have h1 : (U (unShiftSite (actSite g y') ν, ν))⁻¹ = q * U (y', μ) * q⁻¹ := hrel.2
          rw [← hrel.1] at h1
          calc U (actSite g y, ν) = ((U (actSite g y, ν))⁻¹)⁻¹ := (inv_inv _).symm
            _ = (liftSU2B g (valid_of_mem_spin4Lifts hg) * U (y', μ) *
                  (liftSU2B g (valid_of_mem_spin4Lifts hg))⁻¹)⁻¹ := by rw [h1]
            _ = q * (U (y', μ))⁻¹ * q⁻¹ := by dsimp only [q]; group
        have hstep := PathFromZero.stepPos ν ih
        rw [hsite, hU_eq] at hstep
        have heq : (q * V * q⁻¹) * (q * (U (y', μ))⁻¹ * q⁻¹) =
            q * (V * (U (y', μ))⁻¹) * q⁻¹ := by group
        rwa [heq] at hstep
      · simp only [hs, ↓reduceIte] at hrel
        have hsite : unShiftSite (actSite g y) ν = actSite g y' := by
          rw [hrel.1, unShiftSite_shiftSite]
        have hU_eq : (U (unShiftSite (actSite g y) ν, ν))⁻¹ = q * (U (y', μ))⁻¹ * q⁻¹ := by
          rw [hsite, hrel.2]
          dsimp only [q]
          group
        have hstep := PathFromZero.stepNeg ν ih
        rw [hU_eq, hsite] at hstep
        have heq : (q * V * q⁻¹) * (q * (U (y', μ))⁻¹ * q⁻¹) =
            q * (V * (U (y', μ))⁻¹) * q⁻¹ := by group
        rwa [heq] at hstep

private noncomputable def quatBuild (x₀ x₁ x₂ x₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x₀ : ℂ) + Complex.I * (x₁ : ℂ), (x₂ : ℂ) + Complex.I * (x₃ : ℂ);
     -(x₂ : ℂ) + Complex.I * (x₃ : ℂ), (x₀ : ℂ) - Complex.I * (x₁ : ℂ)]

private theorem eq_quatBuild_of_isQuatMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsQuatMat M) :
    M = quatBuild (M 0 0).re (M 0 0).im (M 0 1).re (M 0 1).im := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatBuild, hM.1, hM.2]

private theorem quatBuild_conjTranspose (x₀ x₁ x₂ x₃ : ℝ) :
    (quatBuild x₀ x₁ x₂ x₃)ᴴ = quatBuild x₀ (-x₁) (-x₂) (-x₃) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatBuild, Matrix.conjTranspose_apply]

private theorem quatBuild_mul (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    quatBuild a₀ a₁ a₂ a₃ * quatBuild b₀ b₁ b₂ b₃ =
      quatBuild
        (a₀ * b₀ - a₁ * b₁ - a₂ * b₂ - a₃ * b₃)
        (a₀ * b₁ + a₁ * b₀ + a₂ * b₃ - a₃ * b₂)
        (a₀ * b₂ - a₁ * b₃ + a₂ * b₀ + a₃ * b₁)
        (a₀ * b₃ + a₁ * b₂ - a₂ * b₁ + a₃ * b₀) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatBuild, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem quatIntMat_eq_quatBuild (s : ℝ) (q : QuatInt) :
    quatIntMat s q =
      quatBuild (s * (q.1 : ℝ)) (s * (q.2.1 : ℝ)) (s * (q.2.2.1 : ℝ)) (s * (q.2.2.2 : ℝ)) :=
  rfl

private theorem quatBuild_im_inj {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    (h : quatBuild a₀ a₁ a₂ a₃ = quatBuild b₀ b₁ b₂ b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
  have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  simp [quatBuild] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

private theorem central_of_comm_diagIJW {H : SUN 2}
    (hI : H * (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem) * H *
        (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem))⁻¹) =
      (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem) * H *
        (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem))⁻¹) * H)
    (hJ : H * (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem) * H *
        (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem))⁻¹) =
      (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem) * H *
        (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem))⁻¹) * H)
    (hW : H * (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem) * H *
        (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem))⁻¹) =
      (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem) * H *
        (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem))⁻¹) * H) :
    quatMatRe H.1 ^ 2 = 1 := by
  have hQ := isQuatMat_of_sun2 H
  set h₀ := (H.1 0 0).re
  set h₁ := (H.1 0 0).im
  set h₂ := (H.1 0 1).re
  set h₃ := (H.1 0 1).im
  have hH : H.1 = quatBuild h₀ h₁ h₂ h₃ := eq_quatBuild_of_isQuatMat hQ
  have hQI : (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem)).1 =
      quatBuild 0 1 0 0 := by
    change quatIntMat (2 : ℝ)⁻¹ (0, 2, 0, 0) = _
    rw [quatIntMat_eq_quatBuild]; norm_num
  have hQJ : (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem)).1 =
      quatBuild 0 0 1 0 := by
    change quatIntMat (2 : ℝ)⁻¹ (0, 0, 2, 0) = _
    rw [quatIntMat_eq_quatBuild]; norm_num
  have hQW : (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem)).1 =
      quatBuild (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
    change quatIntMat (2 : ℝ)⁻¹ (1, 1, 1, 1) = _
    rw [quatIntMat_eq_quatBuild]; norm_num
  have hIm := congrArg Subtype.val hI
  simp only [Submonoid.coe_mul, sun2_inv_val, hH, hQI, quatBuild_conjTranspose,
    quatBuild_mul] at hIm
  have hJm := congrArg Subtype.val hJ
  simp only [Submonoid.coe_mul, sun2_inv_val, hH, hQJ, quatBuild_conjTranspose,
    quatBuild_mul] at hJm
  have hWm := congrArg Subtype.val hW
  simp only [Submonoid.coe_mul, sun2_inv_val, hH, hQW, quatBuild_conjTranspose,
    quatBuild_mul] at hWm
  obtain ⟨_, cI_2, cI_3⟩ := quatBuild_im_inj hIm
  obtain ⟨cJ_1, _, _⟩ := quatBuild_im_inj hJm
  obtain ⟨cW_1, cW_2, cW_3⟩ := quatBuild_im_inj hWm
  ring_nf at cI_2 cI_3 cJ_1 cW_1 cW_2 cW_3
  have h13 : h₁ * h₃ = 0 := by linarith
  have h12 : h₁ * h₂ = 0 := by linarith
  have h23 : h₂ * h₃ = 0 := by linarith
  have h1_sq : h₁ ^ 2 = 0 := by linarith
  have h2_sq : h₂ ^ 2 = 0 := by linarith
  have h3_sq : h₃ ^ 2 = 0 := by linarith
  have hre : quatMatRe H.1 = h₀ := by
    unfold quatMatRe; rw [Matrix.trace_fin_two, hQ.1]; simp [h₀]
  have hn := quatMatNormSq_sun2' H
  rw [quatMatNormSq_of_isQuatMat hQ] at hn
  change h₀ ^ 2 + h₁ ^ 2 + h₂ ^ 2 + h₃ ^ 2 = 1 at hn
  rw [hre]
  linarith

theorem not_isAbelianGaugeReducibleTorus4D_of_equiv {L : ℕ} [NeZero L]
    (heven : Even L) {U : GaugeConfig 2 (isoTorus4D L)}
    (hU : U ∈ EquivConfigs L)
    (hpos : 0 < wilsonDefectActionTorus4D U)
    (hlt : wilsonDefectActionTorus4D U < 371 / 20) :
    ¬ IsAbelianGaugeReducibleTorus4D U := by
  intro hab
  have hex : ∃ p : Plaquette4D (isoTorus4D L), 0 < plaquetteDefectTorus4D U p := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hle0 : wilsonDefectActionTorus4D U ≤ 0 := by
      unfold wilsonDefectActionTorus4D wilsonAction
      rw [one_mul]
      exact Finset.sum_nonpos fun p _ => hno p
    linarith
  obtain ⟨p₀, hp₀_pos⟩ := hex
  have hp₀_le := plaquetteDefectTorus4D_le_div_24_of_equiv heven hU p₀
  have hp₀_lt1 : plaquetteDefectTorus4D U p₀ < 1 := by linarith
  have hre_def : plaquetteDefectTorus4D U p₀ = 1 - quatMatRe (plaquetteHolonomy U p₀).1 := rfl
  rw [hre_def] at hp₀_pos hp₀_lt1
  obtain ⟨W, hW⟩ := exists_pathFromZero U p₀.1.1
  let H : SUN 2 := W * plaquetteHolonomy U p₀ * W⁻¹
  have hH_path : PathFromZero U 0 H :=
    pathFromZero_lasso hW (fun Z hZ => pathFromZero_plaquette U p₀ hZ)
  have hHI : PathFromZero U 0
      (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem) * H *
        (liftSU2B liftDiagI (valid_of_mem_spin4Lifts liftDiagI_mem))⁻¹) := by
    simpa only [actSite_zero] using pathFromZero_act_constGauge hU liftDiagI_mem rfl hH_path
  have hHJ : PathFromZero U 0
      (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem) * H *
        (liftSU2B liftDiagJ (valid_of_mem_spin4Lifts liftDiagJ_mem))⁻¹) := by
    simpa only [actSite_zero] using pathFromZero_act_constGauge hU liftDiagJ_mem rfl hH_path
  have hHW : PathFromZero U 0
      (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem) * H *
        (liftSU2B liftDiagW (valid_of_mem_spin4Lifts liftDiagW_mem))⁻¹) := by
    simpa only [actSite_zero] using pathFromZero_act_constGauge hU liftDiagW_mem rfl hH_path
  have hsq1 : quatMatRe H.1 ^ 2 = 1 :=
    central_of_comm_diagIJW
      (pathFromZero_comm_of_isAbelian hab hH_path hHI)
      (pathFromZero_comm_of_isAbelian hab hH_path hHJ)
      (pathFromZero_comm_of_isAbelian hab hH_path hHW)
  have hH_re : quatMatRe H.1 = quatMatRe (plaquetteHolonomy U p₀).1 :=
    quatMatRe_conj_sun2' W (plaquetteHolonomy U p₀)
  rw [hH_re] at hsq1
  nlinarith

/-- **Claim 1 (Even-Torus Strictly Aligned, Cut-Locus-Free, Genuinely Non-Abelian Stationary
`SU(2)` Critical Point)**:
For every even side length `L ≥ 4`, the untwisted periodic 4-torus `(ℤ / L ℤ)⁴` admits an exact
stationary, non-pure-gauge, genuinely non-Abelian `SU(2)` Wilson gauge configuration `U` with
`0 < S_def(U) < 371 / 20`, `∀ e, D_e(U) ≤ S_def(U) / 4`, and `∀ p, d_p(U) ≤ S_def(U) / 24`. -/
public theorem evenTorusNonAbelianAlignedStationaryCriticalPointSU2 :
    Claim.evenTorusNonAbelianAlignedStationaryCriticalPointSU2 := by
  intro L hNeZero hL heven
  obtain ⟨U, hU_mem, hU_min, hU_lt⟩ := exists_min_equivConfig (L := L) hL
  have hpos : 0 < wilsonDefectActionTorus4D U :=
    wilsonDefectActionTorus4D_pos_of_equiv hL heven hU_mem
  refine ⟨U,
    isStationaryWilsonTorus4D_of_min_equivConfigs hU_mem hU_min,
    not_isPureGaugeTorus4D_of_equiv hL heven hU_mem,
    not_isAbelianGaugeReducibleTorus4D_of_equiv heven hU_mem hpos hU_lt,
    hpos,
    hU_lt,
    linkDefectSumTorus4D_le_div_4_of_equiv heven hU_mem,
    plaquetteDefectTorus4D_le_div_24_of_equiv heven hU_mem⟩

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
