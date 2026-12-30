module

public import TruthMines.Results.FractionalSpectrum.Rounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first moment on input sites. A schedule controls the
contribution from equal site words, then the signed pentagon
matrix extends the estimate to all words. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b : ℕ}

def tilt (u : ℝ) (x y : Word Site n) : ℝ :=
  ∏ i, if x i = y i then 1 else u

theorem tilt_pos {u : ℝ} (hu : 0 < u) (x y : Word Site n) : 0 < tilt u x y :=
  prod_pos fun _ _ => by split <;> positivity

theorem tilt_mul (u v : ℝ) (x y : Word Site n) :
    tilt (u*v) x y = tilt u x y * tilt v x y := by
  unfold tilt
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by split <;> simp

theorem tilt_pow (u : ℝ) (j : ℕ) (x y : Word Site n) :
    tilt (u^j) x y = tilt u x y ^ j := by
  unfold tilt
  rw [← prod_pow]
  exact prod_congr rfl fun _ _ => by split <;> simp

theorem tilt_one (x y : Word Site n) : tilt 1 x y = 1 := by simp [tilt]

def coincident (f : Input d a n → Output d b n) : Mat (Input d a n) :=
  sample f beta ⊙ (IdK _).submatrix outer outer

private theorem schedule_diagonal {f : Input d a n → Output d b n} (hf : Reflects f) :
    coincident f ⊙ (tensor (schedule d) n).submatrix inner inner =
      (width d : ℝ)^n • IdK _ := by
  ext x y
  have h : coincident f x y = if outer x = outer y then sample f beta x y else 0 := by
    simp [coincident, IdK, Matrix.one_apply, mul_ite]
  rw [hadamard_apply, h, submatrix_apply]
  by_cases e : x = y
  · subst y
    have r : ∀ i, schedule d (inner x i) (inner x i) = width d := by
      intro i
      simp [schedule_apply (.self _),IdK]
    simp [sample_diag, tensor_apply, r, IdK]
  rw [Matrix.smul_apply, smul_eq_mul, show IdK _ x y = 0 by simp [IdK,e], mul_zero]
  split
  next he =>
    by_cases hz : sample f beta x y = 0
    · rw [hz, zero_mul]
    have hc := sample_support hz
    have hn : inner x ≠ inner y := by
      intro hi
      apply e
      exact Prod.ext (hf x y hc).1 (funext fun i =>
        Prod.ext (congrFun he i) (congrFun hi i))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have h0 : schedule d (inner x i) (inner y i) = 0 := by
      rw [schedule_apply (hf.same hc (congrFun he i))]
      simp [IdK,hi]
    rw [tensor_apply, prod_eq_zero (mem_univ i) h0, mul_zero]
  next => rw [zero_mul]

theorem coincident_bound (hd : 0 < d) {f : Input d a n → Output d b n} (hf : Reflects f) :
    total (coincident f) ≤ vol d a n * (width d : ℝ)^n := by
  have h := tensor_le (flat_psd (by norm_num : (0 : ℝ) ≤ 1)) (schedule_lower hd) n
  rw [tensor_flat, one_pow] at h
  have hp : (coincident f).PosSemidef :=
    (sample_psd hd f).hadamard ((IdK_psd _).submatrix _)
  have he := weighted_le (A := flat _ 1) (B := (tensor (schedule d) n).submatrix inner inner)
    (h.submatrix inner) hp
  rw [schedule_diagonal hf] at he
  simpa [flat_apply, IdK, Matrix.one_apply, total, vol, mul_ite] using he

def inputTerm (f : Input d a n → Output d b n) (u : ℝ) : Mat (Input d a n) :=
  of fun x y => sample f beta x y * tilt u (outer x) (outer y)

theorem inputTerm_eq {f : Input d a n → Output d b n} (hf : Reflects f) (u : ℝ) :
    inputTerm f u = sample f beta ⊙ (tensor (signed u) n).submatrix outer outer := by
  ext x y
  simp only [inputTerm, of_apply, hadamard_apply, submatrix_apply, tensor_apply, tilt]
  by_cases hz : sample f beta x y = 0
  · simp [hz]
  congr 1
  apply prod_congr rfl
  intro i _
  split
  next he => rw [he,signed_same]
  next hn =>
    have h := ((hf x y (sample_support hz)).2 i).resolve_left fun e => hn e.1
    exact (signed_near u h).symm

theorem input_bound (hd : 0 < d) {f : Input d a n → Output d b n} (hf : Reflects f)
    {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    total (inputTerm f u) ≤ vol d a n * (width d * rowWeight (beta*u))^n := by
  have h := ((signed_bound hu hu').power n).pull (outer (d := d) (a := a))
  rw [inputTerm_eq hf]
  refine (weighted_le h.1 (sample_psd hd f)).trans ?_
  rw [tensor_smul,tensor_IdK]
  have e : sample f beta ⊙ ((rowWeight (beta*u))^n • IdK _).submatrix outer outer =
      (rowWeight (beta*u))^n • coincident f := by
    ext
    simp [coincident]
    ring
  rw [e]
  have hr := rowWeight_pos (mul_nonneg beta_pos.le (show 0 ≤ u by linarith))
  have p := mul_le_mul_of_nonneg_left (coincident_bound hd hf) (pow_nonneg hr.le n)
  refine le_trans (le_of_eq ?_) (p.trans (le_of_eq ?_))
  · simp [total, mul_sum]
  · rw [mul_pow]; ring

end TruthMines.Results.FractionalSpectrum
