import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Projective Conic Rigidity and All-Dimension Cremona Vanishing

Over any field `K` with `(2 : K) ≠ 0`, this module proves a coordinate-free projective
characterization of 6-arcs lying on a conic in `PG(2, K)`:

  A 6-arc `w : Fin 6 → Fin 3 → K` lies on a nonzero conic if and only if the projective
  incidence system `c_i + c_j ∈ span_K {w_i, w_j}` (`i ≠ j`) admits a nontrivial solution
  (one not of the form `c_i ∈ K • w_i` for all `i`).

We also establish the general-dimension (`d ≥ 2`) Cremona linear vanishing law showing that
the simplex-face equations of the higher-dimensional system `∑_{i ∈ I} c_i ∈ span_K {w_i : i ∈ I}`
force the Cremona images `(x_m)⁻¹` of all non-simplex points to satisfy a system of 3-term linear
equations.
-/

namespace TruthMines.FanSystemConicRigidity

open Finset Matrix

section Det3AndConics

variable {K : Type*} [CommRing K]

/-- Explicit `3 × 3` determinant of three vectors in `K³`. -/
def det3 (a b c : Fin 3 → K) : K :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

theorem det3_eq_matrix_det (a b c : Fin 3 → K) :
    det3 a b c = (Matrix.of ![a, b, c]).det := by
  rw [Matrix.det_fin_three]
  simp [det3]
  ring

theorem det3_swap12 (a b c : Fin 3 → K) : det3 a c b = -det3 a b c := by
  simp [det3]; ring

theorem det3_swap01 (a b c : Fin 3 → K) : det3 b a c = -det3 a b c := by
  simp [det3]; ring

theorem det3_swap02 (a b c : Fin 3 → K) : det3 c b a = -det3 a b c := by
  simp [det3]; ring

theorem det3_self_mid_right (a b : Fin 3 → K) : det3 a b b = 0 := by
  simp [det3]; ring

theorem det3_self_left_mid (a b : Fin 3 → K) : det3 a a b = 0 := by
  simp [det3]; ring

theorem det3_self_left_right (a b : Fin 3 → K) : det3 a b a = 0 := by
  simp [det3]; ring

theorem det3_smul_left (s : K) (a b c : Fin 3 → K) :
    det3 (s • a) b c = s * det3 a b c := by
  simp [det3, Pi.smul_apply]; ring

theorem det3_smul_mid (s : K) (a b c : Fin 3 → K) :
    det3 a (s • b) c = s * det3 a b c := by
  simp [det3, Pi.smul_apply]; ring

theorem det3_smul_right (s : K) (a b c : Fin 3 → K) :
    det3 a b (s • c) = s * det3 a b c := by
  simp [det3, Pi.smul_apply]; ring

theorem det3_add_right (a b c₁ c₂ : Fin 3 → K) :
    det3 a b (c₁ + c₂) = det3 a b c₁ + det3 a b c₂ := by
  simp [det3, Pi.add_apply]; ring

theorem det3_mulVec (P : Matrix (Fin 3) (Fin 3) K) (a b c : Fin 3 → K) :
    det3 (P.mulVec a) (P.mulVec b) (P.mulVec c) = P.det * det3 a b c := by
  rw [Matrix.det_fin_three]
  simp [det3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- A 6-arc in `PG(2, K)`: any three distinct vectors are linearly independent. -/
def IsArc6 (v : Fin 6 → Fin 3 → K) : Prop :=
  ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k → det3 (v i) (v j) (v k) ≠ 0

theorem isArc6_transform {F : Type*} [Field F] {v : Fin 6 → Fin 3 → F}
    {P : Matrix (Fin 3) (Fin 3) F} {s : Fin 6 → F}
    (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) (hv : IsArc6 v) :
    IsArc6 (fun i => s i • P.mulVec (v i)) := by
  intro i j k hij hik hjk
  rw [det3_smul_left, det3_smul_mid, det3_smul_right, det3_mulVec]
  exact mul_ne_zero (hs i) (mul_ne_zero (hs j) (mul_ne_zero (hs k)
    (mul_ne_zero hP (hv i j k hij hik hjk))))

/-- A homogeneous degree-2 polynomial (ternary quadratic form) in three coordinates. -/
structure QuadForm3 (R : Type*) where
  q00 : R
  q11 : R
  q22 : R
  q01 : R
  q02 : R
  q12 : R

/-- Evaluation of a ternary quadratic form at a vector `u : Fin 3 → R`. -/
def QuadForm3.eval (Q : QuadForm3 K) (u : Fin 3 → K) : K :=
  Q.q00 * u 0 ^ 2 + Q.q11 * u 1 ^ 2 + Q.q22 * u 2 ^ 2 +
    Q.q01 * u 0 * u 1 + Q.q02 * u 0 * u 2 + Q.q12 * u 1 * u 2

/-- A ternary quadratic form is nonzero when at least one coefficient is nonzero. -/
def QuadForm3.Nonzero (Q : QuadForm3 K) : Prop :=
  Q.q00 ≠ 0 ∨ Q.q11 ≠ 0 ∨ Q.q22 ≠ 0 ∨ Q.q01 ≠ 0 ∨ Q.q02 ≠ 0 ∨ Q.q12 ≠ 0

theorem QuadForm3.eval_smul (Q : QuadForm3 K) (s : K) (u : Fin 3 → K) :
    Q.eval (s • u) = s ^ 2 * Q.eval u := by
  simp [QuadForm3.eval, Pi.smul_apply]; ring

theorem QuadForm3.nonzero_iff_exists_eval_ne_zero (Q : QuadForm3 K) :
    Q.Nonzero ↔ ∃ u : Fin 3 → K, Q.eval u ≠ 0 := by
  constructor
  · intro hQ
    by_contra h
    push Not at h
    have h00 : Q.q00 = 0 := by
      have := h ![1, 0, 0]; simp [QuadForm3.eval] at this; exact this
    have h11 : Q.q11 = 0 := by
      have := h ![0, 1, 0]; simp [QuadForm3.eval] at this; exact this
    have h22 : Q.q22 = 0 := by
      have := h ![0, 0, 1]; simp [QuadForm3.eval] at this; exact this
    have h01 : Q.q01 = 0 := by
      have := h ![1, 1, 0]; simp [QuadForm3.eval, h00, h11] at this; exact this
    have h02 : Q.q02 = 0 := by
      have := h ![1, 0, 1]; simp [QuadForm3.eval, h00, h22] at this; exact this
    have h12 : Q.q12 = 0 := by
      have := h ![0, 1, 1]; simp [QuadForm3.eval, h11, h22] at this; exact this
    rcases hQ with h' | h' | h' | h' | h' | h'
    · exact h' h00
    · exact h' h11
    · exact h' h22
    · exact h' h01
    · exact h' h02
    · exact h' h12
  · rintro ⟨u, hu⟩
    by_contra hQ
    simp only [QuadForm3.Nonzero, not_or, not_not] at hQ
    rcases hQ with ⟨h00, h11, h22, h01, h02, h12⟩
    apply hu
    simp [QuadForm3.eval, h00, h11, h22, h01, h02, h12]

/-- Pullback of a ternary quadratic form along a `3 × 3` matrix `P`. -/
def QuadForm3.pullback (P : Matrix (Fin 3) (Fin 3) K) (Q : QuadForm3 K) : QuadForm3 K where
  q00 := Q.eval (P.mulVec ![1, 0, 0])
  q11 := Q.eval (P.mulVec ![0, 1, 0])
  q22 := Q.eval (P.mulVec ![0, 0, 1])
  q01 := Q.eval (P.mulVec ![1, 1, 0]) - Q.eval (P.mulVec ![1, 0, 0]) - Q.eval (P.mulVec ![0, 1, 0])
  q02 := Q.eval (P.mulVec ![1, 0, 1]) - Q.eval (P.mulVec ![1, 0, 0]) - Q.eval (P.mulVec ![0, 0, 1])
  q12 := Q.eval (P.mulVec ![0, 1, 1]) - Q.eval (P.mulVec ![0, 1, 0]) - Q.eval (P.mulVec ![0, 0, 1])

theorem QuadForm3.eval_pullback (P : Matrix (Fin 3) (Fin 3) K) (Q : QuadForm3 K) (u : Fin 3 → K) :
    (Q.pullback P).eval u = Q.eval (P.mulVec u) := by
  simp [QuadForm3.pullback, QuadForm3.eval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Six points in `PG(2, K)` lie on a conic if some nonzero ternary quadratic form vanishes on
all six of them. -/
def LiesOnConic (v : Fin 6 → Fin 3 → K) : Prop :=
  ∃ Q : QuadForm3 K, Q.Nonzero ∧ ∀ i : Fin 6, Q.eval (v i) = 0

/-- The projective sum-in-span system `c_i + c_j ∈ span_K {w_i, w_j}` (`i ≠ j`) admits a
nontrivial solution (not of the form `c_i = s_i • w_i` for all `i`). -/
def HasNontrivialSumInSpan (w : Fin 6 → Fin 3 → K) : Prop :=
  ∃ c : Fin 6 → Fin 3 → K,
    (∀ i j : Fin 6, i ≠ j → det3 (w i) (w j) (c i + c j) = 0) ∧
    ¬ (∀ i : Fin 6, ∃ s : K, c i = s • w i)

end Det3AndConics

section FieldInvarianceAndFrame

variable {K : Type*} [Field K]

/-- For linearly independent `u, v ∈ K³`, vanishing of `det3 u v w` is equivalent to membership
in `span_K {u, v}`. -/
theorem det3_eq_zero_iff_mem_span {u v z w : Fin 3 → K} (huvz : det3 u v z ≠ 0) :
    det3 u v w = 0 ↔ ∃ α β : K, w = α • u + β • v := by
  constructor
  · intro h0
    let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![u, v, z]).transpose
    have hMdet : M.det ≠ 0 := by
      rw [Matrix.det_transpose, ← det3_eq_matrix_det]
      exact huvz
    let y : Fin 3 → K := M⁻¹.mulVec w
    have hMy : M.mulVec y = w := by
      simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet)]
    have hw : w = y 0 • u + y 1 • v + y 2 • z := by
      funext k
      have hk := congr_fun hMy k
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
        mul_comm] using hk.symm
    have hy2 : y 2 = 0 := by
      have hdet : det3 u v w = y 2 * det3 u v z := by
        rw [hw, det3_add_right, det3_add_right, det3_smul_right, det3_smul_right,
          det3_smul_right, det3_self_left_right, det3_self_mid_right]
        ring
      rw [h0] at hdet
      exact (mul_eq_zero.mp hdet.symm).resolve_right huvz
    refine ⟨y 0, y 1, ?_⟩
    rw [hw, hy2, zero_smul, add_zero]
  · rintro ⟨α, β, rfl⟩
    rw [det3_add_right, det3_smul_right, det3_smul_right, det3_self_left_right,
      det3_self_mid_right]
    ring

theorem liesOnConic_transform {v : Fin 6 → Fin 3 → K} {P : Matrix (Fin 3) (Fin 3) K}
    {s : Fin 6 → K} (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    LiesOnConic (fun i => s i • P.mulVec (v i)) ↔ LiesOnConic v := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  constructor
  · rintro ⟨Q, hQ, hval⟩
    refine ⟨Q.pullback P, ?_, ?_⟩
    · rw [QuadForm3.nonzero_iff_exists_eval_ne_zero] at hQ ⊢
      rcases hQ with ⟨u, hu⟩
      refine ⟨P⁻¹.mulVec u, ?_⟩
      rw [QuadForm3.eval_pullback, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPu,
        Matrix.one_mulVec]
      exact hu
    · intro i
      have hi := hval i
      rw [QuadForm3.eval_smul] at hi
      rw [QuadForm3.eval_pullback]
      exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero 2 (hs i))
  · rintro ⟨Q, hQ, hval⟩
    refine ⟨Q.pullback P⁻¹, ?_, ?_⟩
    · rw [QuadForm3.nonzero_iff_exists_eval_ne_zero] at hQ ⊢
      rcases hQ with ⟨u, hu⟩
      refine ⟨P.mulVec u, ?_⟩
      rw [QuadForm3.eval_pullback, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu,
        Matrix.one_mulVec]
      exact hu
    · intro i
      rw [QuadForm3.eval_smul, QuadForm3.eval_pullback, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P hPu, Matrix.one_mulVec, hval i, mul_zero]

theorem hasNontrivialSumInSpan_transform {w : Fin 6 → Fin 3 → K} {P : Matrix (Fin 3) (Fin 3) K}
    {s : Fin 6 → K} (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    HasNontrivialSumInSpan (fun i => s i • P.mulVec (w i)) ↔ HasNontrivialSumInSpan w := by
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  constructor
  · rintro ⟨c, hinc, hnt⟩
    refine ⟨fun i => P⁻¹.mulVec (c i), ?_, ?_⟩
    · intro i j hij
      have h1 := hinc i j hij
      rw [det3_smul_left, det3_smul_mid] at h1
      have h2 : det3 (P.mulVec (w i)) (P.mulVec (w j)) (c i + c j) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (hs i))).resolve_left (hs j)
      have h3 : det3 (P.mulVec (w i)) (P.mulVec (w j))
          (P.mulVec (P⁻¹.mulVec (c i) + P⁻¹.mulVec (c j))) = 0 := by
        simpa [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPu] using h2
      rw [det3_mulVec] at h3
      exact (mul_eq_zero.mp h3).resolve_left hP
    · intro htriv
      apply hnt
      intro i
      rcases htriv i with ⟨t, ht⟩
      refine ⟨t * (s i)⁻¹, ?_⟩
      have h1 := congr_arg P.mulVec ht
      simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hPu, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      rw [h1, smul_smul, mul_assoc, inv_mul_cancel₀ (hs i), mul_one]
  · rintro ⟨c, hinc, hnt⟩
    refine ⟨fun i => P.mulVec (c i), ?_, ?_⟩
    · intro i j hij
      rw [det3_smul_left, det3_smul_mid, ← Matrix.mulVec_add, det3_mulVec, hinc i j hij]
      ring
    · intro htriv
      apply hnt
      intro i
      rcases htriv i with ⟨t, ht⟩
      refine ⟨t * s i, ?_⟩
      have h1 := congr_arg P⁻¹.mulVec ht
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu, Matrix.one_mulVec,
        Matrix.mulVec_smul] at h1
      rw [h1, smul_smul]

/-- Standard projective frame for a 6-arc in `PG(2, K)`:
`e₀, e₁, e₂, (1, 1, 1), (1, a, b), (1, c, d)`. -/
def framed6 (a b c d : K) : Fin 6 → Fin 3 → K :=
  ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1], ![1, a, b], ![1, c, d] ]

/-- Any 6-arc in `PG(2, K)` is projectively equivalent (via `P ∈ GL₃(K)` and nonzero column
scalings) to `framed6 a b c d`. -/
theorem exists_frame_transform {v : Fin 6 → Fin 3 → K} (hv : IsArc6 v) :
    ∃ (P : Matrix (Fin 3) (Fin 3) K) (s : Fin 6 → K) (a b c d : K),
      P.det ≠ 0 ∧ (∀ i, s i ≠ 0) ∧ (∀ i, s i • P.mulVec (v i) = framed6 a b c d i) := by
  let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![v 0, v 1, v 2]).transpose
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose, ← det3_eq_matrix_det]
    exact hv 0 1 2 (by decide) (by decide) (by decide)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hMdet
  have hM_col0 : M.mulVec ![1, 0, 0] = v 0 := by
    funext m; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM_col1 : M.mulVec ![0, 1, 0] = v 1 := by
    funext m; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM_col2 : M.mulVec ![0, 0, 1] = v 2 := by
    funext m; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMinv_v0 : M⁻¹.mulVec (v 0) = ![1, 0, 0] := by
    rw [← hM_col0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec]
  have hMinv_v1 : M⁻¹.mulVec (v 1) = ![0, 1, 0] := by
    rw [← hM_col1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec]
  have hMinv_v2 : M⁻¹.mulVec (v 2) = ![0, 0, 1] := by
    rw [← hM_col2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec]
  let r : Fin 3 → K := M⁻¹.mulVec (v 3)
  have hr0 : r 0 ≠ 0 := by
    have h := det3_mulVec M⁻¹ (v 1) (v 2) (v 3)
    have hne : det3 (M⁻¹.mulVec (v 1)) (M⁻¹.mulVec (v 2)) r ≠ 0 := by
      rw [h]; exact mul_ne_zero hMinv_det (hv 1 2 3 (by decide) (by decide) (by decide))
    rw [hMinv_v1, hMinv_v2] at hne
    simpa [det3] using hne
  have hr1 : r 1 ≠ 0 := by
    have h := det3_mulVec M⁻¹ (v 0) (v 2) (v 3)
    have hne : det3 (M⁻¹.mulVec (v 0)) (M⁻¹.mulVec (v 2)) r ≠ 0 := by
      rw [h]; exact mul_ne_zero hMinv_det (hv 0 2 3 (by decide) (by decide) (by decide))
    rw [hMinv_v0, hMinv_v2] at hne
    simpa [det3] using hne
  have hr2 : r 2 ≠ 0 := by
    have h := det3_mulVec M⁻¹ (v 0) (v 1) (v 3)
    have hne : det3 (M⁻¹.mulVec (v 0)) (M⁻¹.mulVec (v 1)) r ≠ 0 := by
      rw [h]; exact mul_ne_zero hMinv_det (hv 0 1 3 (by decide) (by decide) (by decide))
    rw [hMinv_v0, hMinv_v1] at hne
    simpa [det3] using hne
  let D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![ (r 0)⁻¹, (r 1)⁻¹, (r 2)⁻¹ ]
  have hDdet : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hr0) (inv_ne_zero hr1)) (inv_ne_zero hr2)
  let P : Matrix (Fin 3) (Fin 3) K := D * M⁻¹
  have hPdet : P.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hDdet hMinv_det
  have hPv0 : P.mulVec (v 0) = ![(r 0)⁻¹, 0, 0] := by
    funext k
    simp only [P, ← Matrix.mulVec_mulVec, hMinv_v0, D, Matrix.mulVec_diagonal]
    fin_cases k <;> simp
  have hPv1 : P.mulVec (v 1) = ![0, (r 1)⁻¹, 0] := by
    funext k
    simp only [P, ← Matrix.mulVec_mulVec, hMinv_v1, D, Matrix.mulVec_diagonal]
    fin_cases k <;> simp
  have hPv2 : P.mulVec (v 2) = ![0, 0, (r 2)⁻¹] := by
    funext k
    simp only [P, ← Matrix.mulVec_mulVec, hMinv_v2, D, Matrix.mulVec_diagonal]
    fin_cases k <;> simp
  have hPv3 : P.mulVec (v 3) = ![1, 1, 1] := by
    funext k
    simp only [P, ← Matrix.mulVec_mulVec, D, Matrix.mulVec_diagonal]
    fin_cases k
    · simp [r, inv_mul_cancel₀ hr0]
    · simp [r, inv_mul_cancel₀ hr1]
    · simp [r, inv_mul_cancel₀ hr2]
  let u4 : Fin 3 → K := P.mulVec (v 4)
  let u5 : Fin 3 → K := P.mulVec (v 5)
  have hu4_0 : u4 0 ≠ 0 := by
    have h := det3_mulVec P (v 1) (v 2) (v 4)
    have hne : det3 (P.mulVec (v 1)) (P.mulVec (v 2)) u4 ≠ 0 := by
      rw [h]; exact mul_ne_zero hPdet (hv 1 2 4 (by decide) (by decide) (by decide))
    rw [hPv1, hPv2] at hne
    have hdet : det3 ![0, (r 1)⁻¹, 0] ![0, 0, (r 2)⁻¹] u4 = (r 1)⁻¹ * (r 2)⁻¹ * u4 0 := by
      simp [det3]; ring
    rw [hdet] at hne
    exact right_ne_zero_of_mul hne
  have hu5_0 : u5 0 ≠ 0 := by
    have h := det3_mulVec P (v 1) (v 2) (v 5)
    have hne : det3 (P.mulVec (v 1)) (P.mulVec (v 2)) u5 ≠ 0 := by
      rw [h]; exact mul_ne_zero hPdet (hv 1 2 5 (by decide) (by decide) (by decide))
    rw [hPv1, hPv2] at hne
    have hdet : det3 ![0, (r 1)⁻¹, 0] ![0, 0, (r 2)⁻¹] u5 = (r 1)⁻¹ * (r 2)⁻¹ * u5 0 := by
      simp [det3]; ring
    rw [hdet] at hne
    exact right_ne_zero_of_mul hne
  let s : Fin 6 → K := ![r 0, r 1, r 2, 1, (u4 0)⁻¹, (u5 0)⁻¹]
  refine ⟨P, s, (u4 0)⁻¹ * u4 1, (u4 0)⁻¹ * u4 2, (u5 0)⁻¹ * u5 1, (u5 0)⁻¹ * u5 2,
    hPdet, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
    · exact one_ne_zero
    · exact inv_ne_zero hu4_0
    · exact inv_ne_zero hu5_0
  · intro i
    fin_cases i
    · funext k; simp [s, framed6, hPv0]; fin_cases k <;> simp [mul_inv_cancel₀ hr0]
    · funext k; simp [s, framed6, hPv1]; fin_cases k <;> simp [mul_inv_cancel₀ hr1]
    · funext k; simp [s, framed6, hPv2]; fin_cases k <;> simp [mul_inv_cancel₀ hr2]
    · funext k; simp [s, framed6, hPv3]
    · funext k
      fin_cases k <;> simp [s, framed6, u4, inv_mul_cancel₀ hu4_0]
    · funext k
      fin_cases k <;> simp [s, framed6, u5, inv_mul_cancel₀ hu5_0]

/-- Conic determinant polynomial of `framed6 a b c d`:
vanishes iff the six framed points lie on a nonzero conic. -/
def framedConicDet (a b c d : K) : K :=
  a * d * (b - 1) * (c - 1) - b * c * (a - 1) * (d - 1)

theorem framed6_liesOnConic_iff_det_eq_zero {a b c d : K}
    (harc : IsArc6 (framed6 a b c d)) :
    LiesOnConic (framed6 a b c d) ↔ framedConicDet a b c d = 0 := by
  constructor
  · rintro ⟨Q, hQ, hval⟩
    have h00 : Q.q00 = 0 := by simpa [framed6, QuadForm3.eval] using hval 0
    have h11 : Q.q11 = 0 := by simpa [framed6, QuadForm3.eval] using hval 1
    have h22 : Q.q22 = 0 := by simpa [framed6, QuadForm3.eval] using hval 2
    have h3 : Q.q01 + Q.q02 + Q.q12 = 0 := by
      have := hval 3; simp [framed6, QuadForm3.eval, h00, h11, h22] at this; exact this
    have h4 : a * Q.q01 + b * Q.q02 + a * b * Q.q12 = 0 := by
      have := hval 4; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
      linear_combination this
    have h5 : c * Q.q01 + d * Q.q02 + c * d * Q.q12 = 0 := by
      have := hval 5; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
      linear_combination this
    have hq12_ne : Q.q12 ≠ 0 ∨ Q.q02 ≠ 0 ∨ Q.q01 ≠ 0 := by
      rcases hQ with h | h | h | h | h | h
      · exact absurd h00 h
      · exact absurd h11 h
      · exact absurd h22 h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    have hba : b - a ≠ 0 := by
      have h := harc 0 3 4 (by decide) (by decide) (by decide)
      simpa [framed6, det3] using h
    have h1 : (b - a) * Q.q02 + a * (b - 1) * Q.q12 = 0 := by
      linear_combination h4 - a * h3
    have h2 : (b - a) * Q.q01 - b * (a - 1) * Q.q12 = 0 := by
      linear_combination b * h3 - h4
    have hq12_zero_imp : Q.q12 = 0 → False := by
      intro hq12
      rw [hq12, mul_zero, add_zero] at h1
      rw [hq12, mul_zero, sub_zero] at h2
      have hq02 : Q.q02 = 0 := (mul_eq_zero.mp h1).resolve_left hba
      have hq01 : Q.q01 = 0 := (mul_eq_zero.mp h2).resolve_left hba
      rcases hq12_ne with h | h | h
      · exact h hq12
      · exact h hq02
      · exact h hq01
    have hq12 : Q.q12 ≠ 0 := hq12_zero_imp
    have hcomb : framedConicDet a b c d * Q.q12 = 0 := by
      have hmul : (b - a) * (c * Q.q01 + d * Q.q02 + c * d * Q.q12) -
          c * ((b - a) * Q.q01 - b * (a - 1) * Q.q12) -
          d * ((b - a) * Q.q02 + a * (b - 1) * Q.q12) =
          framedConicDet a b c d * Q.q12 := by
        simp [framedConicDet]; ring
      linear_combination -hmul + (b - a) * h5 - c * h2 - d * h1
    exact (mul_eq_zero.mp hcomb).resolve_right hq12
  · intro hdet
    have hba : b - a ≠ 0 := by
      have h := harc 0 3 4 (by decide) (by decide) (by decide)
      simpa [framed6, det3] using h
    refine ⟨⟨0, 0, 0, b * (a - 1), a * (1 - b), b - a⟩, ?_, ?_⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hba))))
    · intro i
      fin_cases i
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]; ring
      · simp [framed6, QuadForm3.eval]; ring
      · simp [framed6, QuadForm3.eval]
        simp only [framedConicDet] at hdet
        linear_combination hdet

/-- Framed version of projective conic rigidity over any field `K` with `(2 : K) ≠ 0`. -/
theorem framed6_sumInSpan_iff_liesOnConic (h2 : (2 : K) ≠ 0) {a b c d : K} :
    HasNontrivialSumInSpan (framed6 a b c d) ↔ LiesOnConic (framed6 a b c d) := by
  let w := framed6 a b c d
  constructor
  · rintro ⟨f, hinc, hnt⟩
    -- Subtract scalar multiples of w_i to normalize each f_i to have one zero coordinate.
    let g : Fin 6 → Fin 3 → K := ![
      f 0 - (f 0 0) • w 0,
      f 1 - (f 1 1) • w 1,
      f 2 - (f 2 2) • w 2,
      f 3 - (f 3 0) • w 3,
      f 4 - (f 4 0) • w 4,
      f 5 - (f 5 0) • w 5
    ]
    have hg_inc : ∀ i j : Fin 6, i ≠ j → det3 (w i) (w j) (g i + g j) = 0 := by
      intro i j hij
      have hscalar : ∀ k : Fin 6, ∃ t : K, g k = f k - t • w k := by
        intro k; fin_cases k <;> exact ⟨_, rfl⟩
      rcases hscalar i with ⟨ti, hti⟩
      rcases hscalar j with ⟨tj, htj⟩
      have heq : g i + g j = (f i + f j) + ((-ti) • w i + (-tj) • w j) := by
        rw [hti, htj]; ext m; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [heq, det3_add_right, det3_add_right (w i) (w j) ((-ti) • w i) ((-tj) • w j),
        det3_smul_right, det3_smul_right, det3_self_left_right, det3_self_mid_right, hinc i j hij]
      ring
    have hg_nt : ¬ (∀ i : Fin 6, g i = 0) := by
      intro hzero
      apply hnt
      intro i
      have hi := hzero i
      fin_cases i <;>
        exact ⟨_, sub_eq_zero.mp (by simpa [g] using hi)⟩
    have hg0_0 : g 0 0 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hg1_1 : g 1 1 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hg2_2 : g 2 2 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hg3_0 : g 3 0 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hg4_0 : g 4 0 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hg5_0 : g 5 0 = 0 := by
      simp only [g, w, framed6, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    set u : K := g 1 0
    set v : K := g 0 1
    set z : K := g 0 2
    -- Relations from {0, 1}, {0, 2}, {1, 2}.
    have h01 : g 1 2 = -z := by
      have h := hg_inc 0 1 (by decide)
      simp [w, framed6, det3, hg0_0, hg1_1] at h
      linear_combination h
    have h02 : g 2 1 = -v := by
      have h := hg_inc 0 2 (by decide)
      simp [w, framed6, det3, hg0_0, hg2_2] at h
      linear_combination -h
    have h12 : g 2 0 = -u := by
      have h := hg_inc 1 2 (by decide)
      simp [w, framed6, det3, hg1_1, hg2_2] at h
      linear_combination h
    -- Relations for w_3 = (1, 1, 1).
    have h13 : g 3 2 = u + z := by
      have h := hg_inc 1 3 (by decide)
      simp [w, framed6, det3, hg1_1, hg3_0, h01] at h
      linear_combination -h
    have h23 : g 3 1 = v - u := by
      have h := hg_inc 2 3 (by decide)
      simp [w, framed6, det3, hg2_2, hg3_0, h02, h12] at h
      linear_combination h
    have h03 : u - v + z = 0 := by
      have h := hg_inc 0 3 (by decide)
      simp [w, framed6, det3, hg0_0, hg3_0, h13, h23] at h
      have h2eq : (2 : K) * (u - v + z) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2eq).resolve_left h2
    -- Relations for w_4 = (1, a, b).
    have h14 : g 4 2 = b * u + z := by
      have h := hg_inc 1 4 (by decide)
      simp [w, framed6, det3, hg1_1, hg4_0, h01] at h
      linear_combination -h
    have h24 : g 4 1 = v - a * u := by
      have h := hg_inc 2 4 (by decide)
      simp [w, framed6, det3, hg2_2, hg4_0, h02, h12] at h
      linear_combination h
    have h04 : a * b * u - b * v + a * z = 0 := by
      have h := hg_inc 0 4 (by decide)
      simp [w, framed6, det3, hg0_0, hg4_0, h14, h24] at h
      have h2eq : (2 : K) * (a * b * u - b * v + a * z) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2eq).resolve_left h2
    -- Relations for w_5 = (1, c, d).
    have h15 : g 5 2 = d * u + z := by
      have h := hg_inc 1 5 (by decide)
      simp [w, framed6, det3, hg1_1, hg5_0, h01] at h
      linear_combination -h
    have h25 : g 5 1 = v - c * u := by
      have h := hg_inc 2 5 (by decide)
      simp [w, framed6, det3, hg2_2, hg5_0, h02, h12] at h
      linear_combination h
    have h05 : c * d * u - d * v + c * z = 0 := by
      have h := hg_inc 0 5 (by decide)
      simp [w, framed6, det3, hg0_0, hg5_0, h15, h25] at h
      have h2eq : (2 : K) * (c * d * u - d * v + c * z) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2eq).resolve_left h2
    -- Nontriviality forces (u, v, z) ≠ (0, 0, 0).
    have huvz : z ≠ 0 ∨ -v ≠ 0 ∨ u ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨hz0, hnv0, hu0⟩
      have hv0 : v = 0 := neg_eq_zero.mp hnv0
      apply hg_nt
      intro i
      fin_cases i
      · funext k; fin_cases k <;> simp [hg0_0, v, z, hv0, hz0]
      · funext k; fin_cases k <;> simp [u, hg1_1, h01, hu0, hz0]
      · funext k; fin_cases k <;> simp [h12, h02, hg2_2, hu0, hv0]
      · funext k; fin_cases k <;> simp [hg3_0, h23, h13, hu0, hv0, hz0]
      · funext k; fin_cases k <;> simp [hg4_0, h24, h14, hu0, hv0, hz0]
      · funext k; fin_cases k <;> simp [hg5_0, h25, h15, hu0, hv0, hz0]
    refine ⟨⟨0, 0, 0, z, -v, u⟩, ?_, ?_⟩
    · rcases huvz with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · intro i
      fin_cases i
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]
      · simp [framed6, QuadForm3.eval]; linear_combination h03
      · simp [framed6, QuadForm3.eval]; linear_combination h04
      · simp [framed6, QuadForm3.eval]; linear_combination h05
  · rintro ⟨Q, hQ, hval⟩
    have h00 : Q.q00 = 0 := by simpa [framed6, QuadForm3.eval] using hval 0
    have h11 : Q.q11 = 0 := by simpa [framed6, QuadForm3.eval] using hval 1
    have h22 : Q.q22 = 0 := by simpa [framed6, QuadForm3.eval] using hval 2
    set u : K := Q.q12
    set v : K := -Q.q02
    set z : K := Q.q01
    have h03 : u - v + z = 0 := by
      have := hval 3; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
      linear_combination this
    have h04 : a * b * u - b * v + a * z = 0 := by
      have := hval 4; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
      linear_combination this
    have h05 : c * d * u - d * v + c * z = 0 := by
      have := hval 5; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
      linear_combination this
    let sol : Fin 6 → Fin 3 → K := ![
      ![0, v, z],
      ![u, 0, -z],
      ![-u, -v, 0],
      ![0, v - u, u + z],
      ![0, v - a * u, b * u + z],
      ![0, v - c * u, d * u + z]
    ]
    have h0p : ∀ x y : K, x * y * u - y * v + x * z = 0 →
        det3 ![1, 0, 0] ![1, x, y] (![0, v, z] + ![0, v - x * u, y * u + z]) = 0 := by
      intro x y hxy; simp only [det3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linear_combination 2 * hxy
    have h1p : ∀ x y : K,
        det3 ![0, 1, 0] ![1, x, y] (![u, 0, -z] + ![0, v - x * u, y * u + z]) = 0 := by
      intro x y; simp only [det3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have h2p : ∀ x y : K,
        det3 ![0, 0, 1] ![1, x, y] (![-u, -v, 0] + ![0, v - x * u, y * u + z]) = 0 := by
      intro x y; simp only [det3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hpp : ∀ x₁ y₁ x₂ y₂ : K,
        x₁ * y₁ * u - y₁ * v + x₁ * z = 0 → x₂ * y₂ * u - y₂ * v + x₂ * z = 0 →
        det3 ![1, x₁, y₁] ![1, x₂, y₂]
          (![0, v - x₁ * u, y₁ * u + z] + ![0, v - x₂ * u, y₂ * u + z]) = 0 := by
      intro x₁ y₁ x₂ y₂ h₁ h₂
      simp only [det3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linear_combination 2 * h₂ - 2 * h₁
    have hlt_ok : ∀ i j : Fin 6, i < j → det3 (w i) (w j) (sol i + sol j) = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · simp [w, framed6, sol, det3]
      · simp [w, framed6, sol, det3]
      · simpa [w, framed6, sol] using h0p 1 1 (by linear_combination h03)
      · simpa [w, framed6, sol] using h0p a b h04
      · simpa [w, framed6, sol] using h0p c d h05
      · simp [w, framed6, sol, det3]
      · simpa [w, framed6, sol] using h1p 1 1
      · simpa [w, framed6, sol] using h1p a b
      · simpa [w, framed6, sol] using h1p c d
      · simpa [w, framed6, sol] using h2p 1 1
      · simpa [w, framed6, sol] using h2p a b
      · simpa [w, framed6, sol] using h2p c d
      · simpa [w, framed6, sol] using hpp 1 1 a b (by linear_combination h03) h04
      · simpa [w, framed6, sol] using hpp 1 1 c d (by linear_combination h03) h05
      · simpa [w, framed6, sol] using hpp a b c d h04 h05
    refine ⟨sol, ?_, ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hlt_ok i j hlt
      · rw [det3_swap01, add_comm, hlt_ok j i hgt, neg_zero]
    · intro htriv
      rcases htriv 0 with ⟨s0, hs0⟩
      rcases htriv 1 with ⟨s1, hs1⟩
      have hv0 : v = 0 := by simpa [sol, w, framed6] using congr_fun hs0 1
      have hz0 : z = 0 := by simpa [sol, w, framed6] using congr_fun hs0 2
      have hu0 : u = 0 := by simpa [sol, w, framed6] using congr_fun hs1 0
      have hq02 : Q.q02 = 0 := by linear_combination -hv0
      rcases hQ with h | h | h | h | h | h
      · exact h h00
      · exact h h11
      · exact h h22
      · exact h hz0
      · exact h hq02
      · exact h hu0

/-- **Coordinate-free Projective Conic Rigidity Theorem.**
Over any field `K` with `(2 : K) ≠ 0`, a 6-arc `w : Fin 6 → Fin 3 → K` in `PG(2, K)` lies on a
nonzero conic if and only if the projective sum-in-span system `c_i + c_j ∈ span_K {w_i, w_j}`
(`i ≠ j`) admits a nontrivial solution. -/
theorem sumInSpan_iff_liesOnConic (h2 : (2 : K) ≠ 0) {w : Fin 6 → Fin 3 → K} (hw : IsArc6 w) :
    HasNontrivialSumInSpan w ↔ LiesOnConic w := by
  rcases exists_frame_transform hw with ⟨P, s, a, b, c, d, hP, hs, hfr⟩
  have hfn : (fun i => s i • P.mulVec (w i)) = framed6 a b c d := funext hfr
  rw [← hasNontrivialSumInSpan_transform hP hs, ← liesOnConic_transform hP hs, hfn]
  exact framed6_sumInSpan_iff_liesOnConic h2

end FieldInvarianceAndFrame

section AllDimCremonaVanishing

variable {K : Type*} [Field K]

/-- **All-dimension Cremona linear vanishing law (`d ≥ 2`).**
Let `a : Fin (d + 1) → Fin (d + 1) → K` represent normalized tangent vectors `c_i` at the standard
coordinate simplex `e_0, ..., e_d` (`a i i = 0`, satisfying the simplex-face sum-in-span relations
`∑_i a i m = 0` for every coordinate `m`). Suppose a non-simplex point `x : Fin (d + 1) → K`
(`x 0 = 1`, `∀ m, x m ≠ 0`) and its normalized vector `cr : Fin (d + 1) → K` (`cr 0 = 0`) satisfy
the sum-in-span equations on all `d`-subsets containing `d - 1` simplex vertices and `x`.
Then the Cremona image `Y m = (x m)⁻¹` satisfies the 3-term linear equation

    (a k 0 - a j 0) * Y 0 + (a 0 j - a k j) * Y j - (a 0 k - a j k) * Y k = 0

for every pair of distinct nonzero coordinates `j, k`. -/
theorem cremona_linear_vanishing_of_sumInSpan {d : ℕ}
    (a : Fin (d + 1) → Fin (d + 1) → K)
    (hdiag : ∀ i, a i i = 0)
    (hface : ∀ m, ∑ i : Fin (d + 1), a i m = 0)
    (x cr : Fin (d + 1) → K)
    (hx0 : x 0 = 1) (hxne : ∀ m, x m ≠ 0)
    (h0j : ∀ j : Fin (d + 1), j ≠ 0 →
      (∑ i ∈ (Finset.univ.erase 0).erase j, a i j) + cr j -
        x j * (∑ i ∈ (Finset.univ.erase 0).erase j, a i 0) = 0)
    (hjk : ∀ j k : Fin (d + 1), j ≠ 0 → k ≠ 0 → j ≠ k →
      x k * ((∑ i ∈ (Finset.univ.erase j).erase k, a i j) + cr j) -
        x j * ((∑ i ∈ (Finset.univ.erase j).erase k, a i k) + cr k) = 0)
    {j k : Fin (d + 1)} (hj0 : j ≠ 0) (hk0 : k ≠ 0) (hjk_ne : j ≠ k) :
    (a k 0 - a j 0) * (x 0)⁻¹ + (a 0 j - a k j) * (x j)⁻¹ -
      (a 0 k - a j k) * (x k)⁻¹ = 0 := by
  have sum_erase2 : ∀ (p q m : Fin (d + 1)), p ≠ q →
      ∑ i ∈ (Finset.univ.erase p).erase q, a i m = -(a p m + a q m) := by
    intro p q m hpq
    have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase p) (fun i => a i m) hq_mem
    have h2 := Finset.add_sum_erase Finset.univ (fun i => a i m) (Finset.mem_univ p)
    rw [hface m] at h2
    linear_combination h2 + h1
  have hcr : ∀ m : Fin (d + 1), m ≠ 0 → cr m = a 0 m - a m 0 * x m := by
    intro m hm0
    have hm := h0j m hm0
    rw [sum_erase2 0 m m hm0.symm, sum_erase2 0 m 0 hm0.symm, hdiag m, hdiag 0] at hm
    linear_combination hm
  have hcrj := hcr j hj0
  have hcrk := hcr k hk0
  have heq := hjk j k hj0 hk0 hjk_ne
  rw [sum_erase2 j k j hjk_ne, sum_erase2 j k k hjk_ne, hdiag j, hdiag k, hcrj, hcrk] at heq
  have hxj : x j ≠ 0 := hxne j
  have hxk : x k ≠ 0 := hxne k
  rw [hx0, inv_one, mul_one]
  field_simp [hxj, hxk]
  linear_combination heq

end AllDimCremonaVanishing

end TruthMines.FanSystemConicRigidity
