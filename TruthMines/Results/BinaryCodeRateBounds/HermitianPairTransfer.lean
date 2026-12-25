module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.IntervalCases
public import TruthMines.Results.BinaryCodeRateBounds.OrthostochasticProjection

/-!
# Real realization of the three-dimensional Horn data with overlap

For PSD square roots A,B the spectra of A²,B² fix their pure moments.
The spectrum of A²+B² then costs only two more real measurements of the
relative eigenbasis, leaving a third measurement for tr(AB).
-/

public section

set_option autoImplicit false

namespace TruthMines.Results.BinaryCodeRateBounds.HermitianPair

open Matrix
open scoped ComplexOrder ComplexConjugate

private abbrev Mat (r : ℕ) := Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
private abbrev RealMat (r : ℕ) := Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ
private abbrev Values (r : ℕ) := Fin (r + 1) → ℝ

variable {r : ℕ}

-- Newton's identities at order three, evaluated at an arbitrary point.
set_option maxHeartbeats 800000 in
private theorem cubic (M : Mat 2) (z : ℂ) :
    6 * M.charpoly.eval z =
      6 * z ^ 3 - 6 * M.trace * z ^ 2 + 3 * (M.trace ^ 2 - (M * M).trace) * z -
      (M.trace ^ 3 - 3 * M.trace * (M * M).trace + 2 * (M * M * M).trace) := by
  simp [eval_charpoly, det_fin_three, scalar_apply, trace, diag,
    mul_apply, Fin.sum_univ_three]
  ring

private theorem quadratic (M : Mat 1) (z : ℂ) :
    2 * M.charpoly.eval z =
      2 * z ^ 2 - 2 * M.trace * z + M.trace ^ 2 - (M * M).trace := by
  simp [eval_charpoly, det_fin_two, scalar_apply, trace, diag, mul_apply, Fin.sum_univ_two]
  ring

private theorem charpoly_of_moments (hr : r ≤ 2) (M N : Mat r) (h₁ : M.trace = N.trace)
    (h₂ : (M * M).trace = (N * N).trace)
    (h₃ : (M * M * M).trace = (N * N * N).trace) : M.charpoly = N.charpoly := by
  apply Polynomial.funext
  intro z
  interval_cases r
  · simp [eval_charpoly, scalar_apply, trace, diag] at h₁ ⊢
    rw [h₁]
  · apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [quadratic, quadratic, h₁, h₂]
  · apply mul_left_cancel₀ (show (6 : ℂ) ≠ 0 by norm_num)
    rw [cubic, cubic, h₁, h₂, h₃]

private theorem secondMoment (A B : Mat r) :
    ((A + B) * (A + B)).trace = (A * A).trace + (B * B).trace + 2 * (A * B).trace := by
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, trace_mul_comm B A]
  ring

private theorem thirdMoment (A B : Mat r) :
    ((A + B) * (A + B) * (A + B)).trace =
      (A * A * A).trace + (B * B * B).trace +
        3 * ((A * A * B).trace + (A * (B * B)).trace) := by
  have h₁ : (B * A * A).trace = (A * A * B).trace :=
    (trace_mul_cycle A A B).symm
  have h₂ : (A * B * A).trace = (A * A * B).trace := trace_mul_cycle A B A
  have h₃ : (B * B * A).trace = (A * (B * B)).trace := trace_mul_comm _ _
  have h₄ : (B * A * B).trace = (A * (B * B)).trace := (trace_mul_cycle B A B).trans h₃
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, h₁, h₂, h₃, h₄]
  rw [Matrix.mul_assoc A B B]
  ring

private noncomputable def form (a b : Values r) : RealMat r →ₗ[ℝ] ℝ where
  toFun P := ∑ i, ∑ j, (a i * b j) * P i j
  map_add' P Q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t P := by
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private noncomputable def rotate (U : Mat r) (a : Values r) : Mat r :=
  U * diagonal (fun i => (a i : ℂ)) * Uᴴ

private noncomputable def square (a : Values r) : Values r := fun i => a i * a i

private noncomputable def weights (U : Mat r) : RealMat r := Matrix.of fun i j => ‖U i j‖ ^ 2

private theorem rotate_mul {U : Mat r} (hU : Uᴴ * U = 1) (a b : Values r) :
    rotate U a * rotate U b = rotate U (fun i => a i * b i) := by
  unfold rotate
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc U, diagonal_mul_diagonal]
  simp

private theorem rotate_sq {U : Mat r} (hU : Uᴴ * U = 1) (a : Values r) :
    rotate U a * rotate U a = rotate U (square a) := rotate_mul hU a a

private theorem rotate_trace {U : Mat r} (hU : Uᴴ * U = 1) (a : Values r) :
    (rotate U a).trace = ∑ i, (a i : ℂ) := by
  rw [rotate, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]

private theorem rotate_charpoly {U : Mat r} (hU : Uᴴ * U = 1) (a : Values r) :
    (rotate U a).charpoly = (diagonal (fun i => (a i : ℂ))).charpoly := by
  rw [rotate, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private theorem mixed (U V : Mat r) (a b : Values r) :
    (rotate U a * rotate V b).trace = (form a b (weights (Uᴴ * V)) : ℂ) := by
  let W := Uᴴ * V
  have h : (rotate U a * rotate V b).trace =
      (diagonal (fun i => (a i : ℂ)) * W * diagonal (fun i => (b i : ℂ)) * Wᴴ).trace := by
    simp only [W, rotate, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [h]
  change _ = ((∑ i, ∑ j, a i * b j * ‖W i j‖ ^ 2 : ℝ) : ℂ)
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Complex.mul_conj']
  ring

private noncomputable def tests (a b : Values r) : RealMat r →ₗ[ℝ] ℝ × ℝ × ℝ :=
  (form a b).prod <| (form (square a) (square b)).prod
    (form (square (square a)) (square b) + form (square a) (square (square b)))

private theorem sum_charpoly (hr : r ≤ 2) {U V X Y : Mat r} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (a b : Values r)
    (h : tests a b (weights (Uᴴ * V)) = tests a b (weights (Xᴴ * Y))) :
    (rotate U (square a) + rotate V (square b)).charpoly =
    (rotate X (square a) + rotate Y (square b)).charpoly := by
  have h₂ : form (square a) (square b) (weights (Uᴴ * V)) =
      form (square a) (square b) (weights (Xᴴ * Y)) := congrArg (fun x => x.2.1) h
  have h₃ : form (square (square a)) (square b) (weights (Uᴴ * V)) +
      form (square a) (square (square b)) (weights (Uᴴ * V)) =
      form (square (square a)) (square b) (weights (Xᴴ * Y)) +
      form (square a) (square (square b)) (weights (Xᴴ * Y)) :=
    congrArg (fun x => x.2.2) h
  apply charpoly_of_moments hr
  · rw [trace_add, trace_add, rotate_trace hU, rotate_trace hV, rotate_trace hX, rotate_trace hY]
  · simp only [secondMoment, rotate_sq hU, rotate_sq hV, rotate_sq hX, rotate_sq hY,
      rotate_trace hU, rotate_trace hV, rotate_trace hX, rotate_trace hY, mixed, h₂]
  · simp only [thirdMoment, rotate_sq hU, rotate_sq hV, rotate_sq hX, rotate_sq hY,
      rotate_mul hU, rotate_mul hV, rotate_mul hX, rotate_mul hY,
      rotate_trace hU, rotate_trace hV, rotate_trace hX, rotate_trace hY, mixed]
    rw [← Complex.ofReal_add, h₃, Complex.ofReal_add]

private theorem spectral {A : Mat r} (h : A.PosSemidef) :
    ∃ (U : Mat r) (a : Values r), Uᴴ * U = 1 ∧ (∀ i, 0 ≤ a i) ∧ A = rotate U a := by
  refine ⟨h.isHermitian.eigenvectorUnitary, h.isHermitian.eigenvalues,
    Unitary.coe_star_mul_self _, h.eigenvalues_nonneg, ?_⟩
  have hs := h.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact hs

private theorem real_basis {O : RealMat r} (hO : Oᵀ * O = 1) (a : Values r) :
    let U := O.map Complex.ofRealHom
    Uᴴ * U = 1 ∧ weights U = Matrix.of (fun i j => O i j * O i j) ∧
      (O * diagonal a * Oᵀ).map Complex.ofRealHom = rotate U a := by
  have hc : (O.map Complex.ofRealHom)ᴴ = Oᵀ.map Complex.ofRealHom := by ext; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, ← Matrix.map_mul, hO]
    simp
  · ext i j
    simp [weights, sq]
  · rw [rotate, hc, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]
    rfl

/-- All three spectra and the overlap of a complex PSD pair have a simultaneous
real realization. The inputs and outputs are the square roots of the two
Horn matrices. No simplicity of the spectra or invertibility is assumed. -/
theorem real_realization (hrank : r ≤ 2) {A B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ∃ R S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ, R.PosSemidef ∧ S.PosSemidef ∧
      let X := R.map Complex.ofRealHom
      let Y := S.map Complex.ofRealHom
      (A * A).charpoly = (X * X).charpoly ∧
      (B * B).charpoly = (Y * Y).charpoly ∧
      (A * A + B * B).charpoly = (X * X + Y * Y).charpoly ∧
      (A * B).trace = (X * Y).trace := by
  obtain ⟨U, a, hU, ha, rfl⟩ := spectral hA
  obtain ⟨V, b, hV, hb, rfl⟩ := spectral hB
  have hUV : (Uᴴ * V)ᴴ * (Uᴴ * V) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, mul_eq_one_comm.mp hU, Matrix.one_mul, hV]
  obtain ⟨O, ho, he⟩ := Orthostochastic.tests_of_level_le_two hrank hUV (tests a b)
  obtain ⟨hY, hw, hs⟩ := real_basis ho b
  let Y := O.map Complex.ofRealHom
  have hr : (diagonal a).map Complex.ofRealHom = rotate 1 a := by
    rw [diagonal_map (map_zero _), rotate, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  have hI : (1 : Mat r)ᴴ * 1 = 1 := by simp
  have h : tests a b (weights (Uᴴ * V)) = tests a b (weights ((1 : Mat r)ᴴ * Y)) := by
    rw [conjTranspose_one, Matrix.one_mul, hw]
    exact he.symm
  have hps : (O * diagonal b * Oᵀ).PosSemidef := by
    simpa using (PosSemidef.diagonal hb).mul_mul_conjTranspose_same O
  refine ⟨diagonal a, O * diagonal b * Oᵀ, PosSemidef.diagonal ha, hps, ?_⟩
  dsimp only
  rw [hr, hs, rotate_sq hU, rotate_sq hV, rotate_sq hI, rotate_sq hY]
  refine ⟨(rotate_charpoly hU _).trans (rotate_charpoly hI _).symm,
    (rotate_charpoly hV _).trans (rotate_charpoly hY _).symm,
    sum_charpoly hrank hU hV hI hY a b h, ?_⟩
  rw [mixed, mixed]
  exact congrArg Complex.ofReal (congrArg Prod.fst h)

end TruthMines.Results.BinaryCodeRateBounds.HermitianPair
