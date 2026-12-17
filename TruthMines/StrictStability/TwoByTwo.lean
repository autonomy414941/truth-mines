module

public import TruthMines.StrictStability.Contraction
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Du's two complex matrices, evaluated at z = 2u. We use open products
and their ordinary traces.
-/

@[expose] public noncomputable section

namespace TruthMines.StrictStability

open Matrix

def wordProd {A R : Type} [Monoid R] (m : A → R) (w : List A) : R :=
  (w.map m).prod

@[simp] theorem wordProd_nil {A R : Type} [Monoid R] (m : A → R) : wordProd m [] = 1 := rfl
@[simp] theorem wordProd_cons {A R : Type} [Monoid R] (m : A → R) (a : A) (w : List A) :
    wordProd m (a::w) = m a * wordProd m w := rfl
@[simp] theorem wordProd_append {A R : Type} [Monoid R] (m : A → R) (v w : List A) :
    wordProd m (v++w) = wordProd m v * wordProd m w := by simp [wordProd]

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

def diagP (K : ℤ) (u : ℂ) := (squareP K u).sqrt
def diagQ (K : ℤ) (u : ℂ) := (2-K : ℂ) * u / diagP K u
def skewA (K : ℤ) (u : ℂ) := ((K:ℂ) * u).sqrt

def stepM (K : ℤ) (u : ℂ) (a : Bool) : Mat₂ :=
  !![diagP K u, -(spin a:ℂ) * skewA K u; (spin a:ℂ) * skewA K u, diagQ K u]

def runM (K : ℤ) (u : ℂ) := wordProd (stepM K u)
def topM (K : ℤ) (u : ℂ) (w : Word) := runM K u w 0 0

@[simp] theorem run_nil (K : ℤ) (u : ℂ) : runM K u [] = 1 := rfl
theorem run_cons (K : ℤ) (u : ℂ) (a : Bool) (w : Word) :
    runM K u (a::w) = stepM K u a * runM K u w := rfl
theorem run_append (K : ℤ) (u : ℂ) (v w : Word) :
    runM K u (v++w) = runM K u v * runM K u w := wordProd_append _ _ _

@[simp] theorem p_sq (K : ℤ) (u : ℂ) : diagP K u ^ 2 = squareP K u := sqrt_squared _
@[simp] theorem a_sq (K : ℤ) (u : ℂ) : skewA K u ^ 2 = K * u := sqrt_squared _

def signedT (M : Mat₂) : Mat₂ := !![M 0 0,-M 1 0;-M 0 1,M 1 1]

theorem signedT_mul (A B : Mat₂) : signedT (A * B) = signedT B * signedT A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedT,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem signedT_step (K : ℤ) (u : ℂ) (a : Bool) :
    signedT (stepM K u a) = stepM K u a := by
  simp [stepM,signedT]

theorem run_rev (K : ℤ) (u : ℂ) (w : Word) :
    runM K u w.reverse = signedT (runM K u w) := by
  induction w with
  | nil =>
    rw [List.reverse_nil,run_nil]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [signedT]
  | cons a w ih =>
    rw [List.reverse_cons,run_append,ih,run_cons,run_nil,mul_one,run_cons,signedT_mul,signedT_step]

namespace Small

variable {K : ℤ} {u : ℂ} (h : Small K u)
include h

theorem pnz : diagP K u ≠ 0 := by
  intro he
  apply h.neP
  rw [←p_sq,he]
  norm_num

theorem pq : diagP K u * diagQ K u = (2-K : ℂ) * u := by
  unfold diagQ
  exact mul_div_cancel₀ _ h.pnz

theorem pq_sq : diagP K u ^ 2 + diagQ K u ^ 2 = baseX K u := by
  rw [p_sq]
  unfold diagQ
  field_simp [h.pnz]
  rw [p_sq]
  linear_combination squareP_eq K u

theorem step_det (a : Bool) : (stepM K u a).det = 2*u := by
  simp only [stepM,det_fin_two,Matrix.of_apply,cons_val_zero,cons_val_one,h.pq]
  linear_combination (spin a:ℂ)^2 * a_sq K u + ((K:ℂ)*u) * spin_sq a

theorem run_det (w : Word) : (runM K u w).det = (2*u)^w.length := by
  induction w with
  | nil => simp
  | cons a w ih => rw [run_cons,det_mul,h.step_det,ih,List.length_cons,pow_succ']

theorem col (w : Word) :
    runM K u w 1 0 = skewA K u / diagP K u * slopeR K u w * topM K u w := by
  induction w with
  | nil => simp [slopeR]
  | cons a w ih =>
    unfold topM at *
    rw [run_cons,slopeR]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,stepM,Matrix.of_apply,cons_val_zero,cons_val_one,ih]
    have hn := h.neD a (h.slope_le w)
    have h₀ : diagP K u * runM K u w 0 0 +
        -(spin a:ℂ) * skewA K u * (skewA K u / diagP K u * slopeR K u w * runM K u w 0 0) =
        denom K u a (slopeR K u w) / diagP K u * runM K u w 0 0 := by
      unfold denom
      field_simp [h.pnz]
      linear_combination runM K u w 0 0 * p_sq K u -
        (spin a:ℂ) * slopeR K u w * runM K u w 0 0 * a_sq K u
    rw [h₀]
    unfold turn diagQ
    field_simp [h.pnz,hn]
    unfold denom
    linear_combination (spin a:ℂ) * skewA K u * runM K u w 0 0 * p_sq K u +
      (K:ℂ)*u*skewA K u*slopeR K u w*runM K u w 0 0 * spin_sq a

theorem row (w : Word) :
    runM K u w 0 1 = -(skewA K u / diagP K u * slopeR K u w.reverse * topM K u w) := by
  have he := h.col w.reverse
  unfold topM at *
  rw [run_rev] at he
  simpa [signedT,neg_eq_iff_eq_neg] using he

theorem top_cons (a : Bool) (w : Word) : topM K u (a::w) =
    denom K u a (slopeR K u w) / diagP K u * topM K u w := by
  unfold topM
  rw [run_cons]
  simp only [Matrix.mul_apply,Fin.sum_univ_two,stepM,Matrix.of_apply,cons_val_zero,cons_val_one,h.col]
  unfold topM denom
  field_simp [h.pnz]
  linear_combination runM K u w 0 0 * p_sq K u -
    (spin a:ℂ) * slopeR K u w * runM K u w 0 0 * a_sq K u

end Small

end TruthMines.StrictStability
