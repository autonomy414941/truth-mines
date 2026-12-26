module

public import TruthMines.Results.BookRamsey.Profiles
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp

/-!
# A trace obstruction and the regular case

Put t = √(N+16). Replacing the eigenvalue 4 on the all-ones vector by
−t leaves just the eigenvalues ±t. The trace of the projection onto the
positive eigenspace forces t to be integral and to divide 68.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey.System
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem trace_rank (P : Matrix V V ℝ) (h : P * P = P) :
    ∃ r : ℕ, P.trace = r := by
  have hh : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, h]
  exact ⟨_, P.trace_toLin'_eq.symm.trans ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hh).trace⟩

private theorem trace_involution (A : Matrix V V ℝ) (t : ℝ) (ht : t ≠ 0)
    (sq : A * A = t^2 • (1 : Matrix V V ℝ)) :
    ∃ r : ℕ, A.trace = (2*r - (Fintype.card V : ℝ))*t := by
  let P := (2 : ℝ)⁻¹ • (1 + t⁻¹ • A)
  have idp : P * P = P := by
    unfold P
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, sq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp
    ring
  obtain ⟨r,h⟩ := trace_rank P idp
  refine ⟨r, ?_⟩
  simp only [P, trace_smul, trace_add, trace_one, smul_eq_mul] at h
  field_simp at h
  linarith

set_option maxHeartbeats 600000 in
theorem multiplicity (A : V → V → ℤ) (v : V → ℤ) (w : ℤ) (hn : 3 < Fintype.card V)
    (sym : ∀ i j, A i j = A j i) (unit : ∀ i, v i * v i = 1)
    (eig : ∀ i, ∑ j, A i j * v j = w * v i)
    (dot : ∀ i j, ∑ k, A i k * A j k =
      (if j = i then (Fintype.card V : ℤ) + w^2 else 0) - v i * v j)
    (t : ℝ) (ht : 0 < t) (ts : t^2 = (Fintype.card V : ℝ) + (w : ℝ)^2) :
    ∃ r : ℕ, (2*r - (Fintype.card V : ℝ) + 1)*t =
      (↑(∑ i, A i i) : ℝ) - w := by
  let M : Matrix V V ℝ := Matrix.of fun i j => A i j
  let J : Matrix V V ℝ := Matrix.of fun i j => ↑(v i * v j)
  let n : ℝ := Fintype.card V
  have np : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card V by omega)
  let c := (w+t)/n
  have cn : c*n = w+t := div_mul_cancel₀ _ np.ne'
  have coeff : -1 - 2*w*c + c^2*n = 0 := by
    have e : t^2 = n + (w : ℝ)^2 := ts
    apply mul_right_cancel₀ np.ne'
    linear_combination (n*c-w+t) * cn + e
  have mj : M*J = (w : ℝ) • J := by
    ext i j
    simp only [M, J, Matrix.mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
      ← Int.cast_mul, ← Int.cast_sum, ← mul_assoc, ← sum_mul, eig]
  have jm : J*M = (w : ℝ) • J := by
    have jm : Jᵀ = J := by ext i j; simp [J, mul_comm]
    have mm : Mᵀ = M := by ext i j; simp [M, sym i j]
    rw [← jm, ← mm, ← transpose_mul, mj, transpose_smul]
  have jj : J*J = n • J := by
    ext i j
    have u (k : V) : v i * v k * (v k * v j) = v i * v j := by
      rw [← mul_assoc, mul_assoc (v i), unit, mul_one]
    simp only [J, Matrix.mul_apply, of_apply, ← Int.cast_mul, u, sum_const, card_univ,
      nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, n]
  have mm : M*M = t^2 • (1 : Matrix V V ℝ) - J := by
    ext i j
    simp only [M, J, Matrix.mul_apply, of_apply, ← sym j, ← Int.cast_mul, ← Int.cast_sum,
      dot, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, ts, eq_comm (a := j) (b := i)]
    split <;> push_cast <;> ring
  have sq : (M - c • J) * (M - c • J) = t^2 • (1 : Matrix V V ℝ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, mm, mj, jm, jj]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination J i j * coeff
  have tm : M.trace = (↑(∑ i, A i i) : ℝ) := by simp [M, Matrix.trace]
  have tj : J.trace = n := by simp [J, Matrix.trace, unit, n, -Int.cast_mul]
  obtain ⟨r,h⟩ := trace_involution _ t ht.ne' sq
  rw [trace_sub, trace_smul, smul_eq_mul, tm, tj, cn] at h
  exact ⟨r, by linarith⟩

private theorem integral_root (n r : ℕ) (hn : 3 < n)
    (e : (2*r - (n : ℝ) + 1)*√(↑(n+16 : ℕ)) = 4*((n : ℝ)-1)) :
    IsSquare (n+16) := by
  by_contra h
  have ne : 2*r - (n : ℝ) + 1 ≠ 0 := by
    intro z
    rw [z, zero_mul] at e
    have q : (3 : ℝ) < n := by exact_mod_cast hn
    linarith
  apply irrational_sqrt_natCast_iff.mpr h
  refine ⟨4*((n : ℚ)-1)/(2*r - (n : ℚ) + 1), ?_⟩
  push_cast at e ⊢
  exact (div_eq_iff ne).mpr (by rw [mul_comm _ (2*r - (n : ℝ) + 1)]; exact e.symm)

theorem regular_order (s : System V) {a : ℕ} (size : Fintype.card V = 4*a+9)
    (reg : ∀ i, s.y i = 1 ∧ s.d i = 0) : a = 66 := by
  have hn : 3 < Fintype.card V := by omega
  have pos : 0 < (↑(Fintype.card V+16 : ℕ) : ℝ) := by positivity
  have y (i : V) := (reg i).1
  obtain ⟨r,h⟩ := multiplicity s.M (fun _ => 1) 4 hn s.sym (by simp)
    (by intro i; simp [s.row, y])
    (by intro i j; rw [s.gram, s.clean (reg i).2, y]; norm_num)
    _ (Real.sqrt_pos_of_pos pos) (by rw [Real.sq_sqrt pos.le]; norm_num)
  have he : (↑(∑ i, s.M i i) : ℝ) - ↑(4 : ℤ) = 4*((Fintype.card V : ℝ)-1) := by
    simp [s.diag, y]; ring
  rw [he] at h
  obtain ⟨t,ht⟩ := integral_root _ r hn h
  rw [ht, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)] at h
  have e : (2*r - (Fintype.card V : ℤ) + 1)*t = 4*((Fintype.card V : ℤ)-1) := by
    exact_mod_cast h
  have sq : (Fintype.card V : ℤ) + 16 = t * (t : ℤ) := by exact_mod_cast ht
  have d : (t : ℤ) ∣ 68 := by
    refine ⟨4*t - (2*r - (Fintype.card V : ℤ) + 1), ?_⟩
    linear_combination 4*sq + e
  have dz : (t : ℤ) ∣ 17 := by
    have s' : (Fintype.card V : ℤ) = 4*(a : ℤ)+9 := by exact_mod_cast size
    have he : (17 : ℤ) = t*(17*(t : ℤ)) - 68*(a+6) := by
      linear_combination 17 * sq - 17 * s'
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left d _)
  have dn : t ∣ 17 := by exact_mod_cast dz
  rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp dn with z|z <;>
    subst t <;> omega

end TruthMines.Results.BookRamsey.System
