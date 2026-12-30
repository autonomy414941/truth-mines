module

public import TruthMines.Results.FractionalSpectrum.Kernel
public import TruthMines.Results.FractionalSpectrum.Conversions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pull back the output kernel, including the copy index.
The constant component gives a lower bound independent of the map. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b : ℕ} {I : Type}

def blocked (b : ℕ) (M : Mat I) : Mat (Fin b × I) :=
  (IdK (Fin b)).submatrix Prod.fst Prod.fst ⊙ M.submatrix Prod.snd Prod.snd

theorem blocked_apply (b : ℕ) (M : Mat I) (x y : Fin b × I) :
    blocked b M x y = if x.1 = y.1 then M x.2 y.2 else 0 := by
  simp [blocked, IdK, Matrix.one_apply, ite_mul]

theorem blocked_psd {M : Mat I} (h : M.PosSemidef) (b : ℕ) :
    (blocked b M).PosSemidef :=
  ((IdK_psd _).submatrix Prod.fst).hadamard (h.submatrix Prod.snd)

theorem blocked_sub {M N : Mat I} (h : (M-N).PosSemidef) (b : ℕ) :
    (blocked b M - blocked b N).PosSemidef := by
  convert blocked_psd h b using 1
  ext
  simp only [Matrix.sub_apply, blocked_apply]
  split <;> simp

theorem blocked_smul (b : ℕ) (M : Mat I) (c : ℝ) :
    blocked b (c • M) = c • blocked b M := by
  ext
  simp [blocked_apply, mul_ite]

theorem blocked_lower (hb : 0 < b) {r : ℝ} (hr : 0 ≤ r) {M : Mat I}
    (h : (M - flat _ r).PosSemidef) :
    (blocked b M - flat _ (r/b)).PosSemidef := by
  let : NeZero b := ⟨hb.ne'⟩
  have p := ((variance (Fin b)).submatrix (@Prod.fst (Fin b) I)).smul hr
  convert (blocked_sub h b).add p using 1
  ext
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    submatrix_apply, flat_apply, IdK, Matrix.one_apply, blocked_apply, Fintype.card_fin]
  split <;> ring

def sample (f : Input d a n → Output d b n) (z : ℝ) : Mat (Input d a n) :=
  (blocked b (tensor (kernel d z) n)).submatrix f f

theorem sample_apply (f : Input d a n → Output d b n) (z : ℝ) (x y : Input d a n) :
    sample f z x y = if (f x).1 = (f y).1 then
      ∏ i, kernel d z ((f x).2 i) ((f y).2 i) else 0 := by
  simp only [sample,submatrix_apply,blocked_apply,tensor_apply]

theorem sample_psd (hd : 0 < d) (f : Input d a n → Output d b n) :
    (sample f beta).PosSemidef :=
  (blocked_psd (tensor_psd (kernel_psd hd) _) b).submatrix f

theorem sample_nonneg {z : ℝ} (hz : 0 ≤ z)
    (f : Input d a n → Output d b n) (x y : Input d a n) : 0 ≤ sample f z x y := by
  rw [sample_apply]
  split
  · exact prod_nonneg fun _ _ => kernel_nonneg hz _ _
  · exact le_rfl

theorem sample_support {f : Input d a n → Output d b n} {x y : Input d a n} {z : ℝ}
    (h : sample f z x y ≠ 0) : Compatible (f x) (f y) := by
  rw [sample_apply] at h
  split at h
  next he =>
    exact ⟨he, fun i => kernel_support (fun hi => h (prod_eq_zero (mem_univ i) hi))⟩
  next => contradiction

theorem sample_diag (f : Input d a n → Output d b n) (z : ℝ) (x : Input d a n) :
    sample f z x x = 1 := by simp [sample_apply, kernel_diag]

def vol (d a n : ℕ) : ℝ := Fintype.card (Input d a n)

theorem vol_eq (d a n : ℕ) : vol d a n = a * (5*d*(width d : ℝ))^n := by
  rw [vol,card_input]
  push_cast
  rfl

theorem vol_pos (hd : 0 < d) (ha : 0 < a) (n : ℕ) : 0 < vol d a n := by
  rw [vol_eq]
  have := width_pos hd
  positivity

theorem sample_lower (hd : 0 < d) (hb : 0 < b) (f : Input d a n → Output d b n) :
    (a / (b : ℝ)) * vol d a n * (width d * rowWeight beta)^n ≤ total (sample f beta) := by
  have hr := rowWeight_pos beta_pos.le
  have hs : 0 ≤ rowWeight beta / (5*d) := by positivity
  have h := tensor_le (flat_psd hs) (kernel_lower hd) n
  rw [tensor_flat] at h
  have p := blocked_lower hb (pow_nonneg hs n) h
  refine le_trans (le_of_eq ?_) (total_le ((p.submatrix f) :
    (sample f beta - flat _ ((rowWeight beta / (5*d))^n / b)).PosSemidef))
  simp only [total, flat_apply, sum_const, card_univ, nsmul_eq_mul]
  change _ = vol d a n * (vol d a n * _)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [vol_eq, div_pow]
  field_simp
  ring

theorem sample_order (hd : 0 < d) (f : Input d a n → Output d b n) {z : ℝ}
    (hz : 1/2 ≤ z) (hz' : z ≤ beta) :
    2^n * total (sample f z) ≤ rowWeight z ^ n * total (sample f (1/2)) := by
  have h := blocked_sub (tensor_order hd hz hz' n) b
  rw [blocked_smul, blocked_smul] at h
  have p := total_le (A := (2 : ℝ)^n • sample f z) (B := rowWeight z ^ n • sample f (1/2))
    (h.submatrix f)
  simpa only [total,Matrix.smul_apply,smul_eq_mul,mul_sum] using p

end TruthMines.Results.FractionalSpectrum
