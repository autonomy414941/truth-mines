module

public import TruthMines.Results.WeylBlackLens.Flatness
public import TruthMines.Results.WeylBlackLens.Statement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal Gram fields in a static exterior
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

set_option backward.isDefEq.respectTransparency false

namespace Tangherlini

def tri (a b c : ℝ) : Mat := diagonal ![a,b,c]

theorem tri_sum (a b c x y z : ℝ) :
    tri a b c + tri x y z = tri (a+x) (b+y) (c+z) := by
  rw [tri,tri,tri,diagonal_add]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem tri_mul (a b c x y z : ℝ) :
    tri a b c * tri x y z = tri (a*x) (b*y) (c*z) := by
  rw [tri,tri,tri,diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> rfl

theorem tri_smul (t a b c : ℝ) :
    t • tri a b c = tri (t*a) (t*b) (t*c) := by
  rw [tri,tri,← diagonal_smul]
  congr 1
  ext i
  fin_cases i <;> rfl

@[simp] theorem tri_tr (a b c : ℝ) : (tri a b c)ᵀ = tri a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem tri_zero : tri 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem tri_coords (a b c : ℝ) :
    tri a b c = a • tri 1 0 0 + b • tri 0 1 0 + c • tri 0 0 1 := by
  simp [tri_smul,tri_sum]

theorem tri_limit {ι : Type*} {l : Filter ι} {a b c : ι → ℝ} {x y z : ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (hc : Tendsto c l (𝓝 z)) :
    Tendsto (fun i => tri (a i) (b i) (c i)) l (𝓝 (tri x y z)) := by
  simpa only [tri_smul,tri_sum,mul_zero,mul_one,add_zero,zero_add] using!
    (((ha.smul_const (tri 1 0 0)).add (hb.smul_const (tri 0 1 0))).add
      (hc.smul_const (tri 0 0 1)))

theorem tri_bound {x y z : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2) :
    ‖tri x y z‖ ≤ 4 := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
  refine ⟨by norm_num,?_⟩
  simp [tri,Fin.sum_univ_succ,Real.norm_eq_abs]
  rw [abs_le] at hx hy hz
  nlinarith

end Tangherlini

/-! ## Two real partials in the Weyl plane -/

def partials (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem partials_apply (a b : ℝ) (v : Plane) : partials a b v = a*v.1 + b*v.2 := rfl

def Diff (f : Plane → ℝ) (p : Plane) (a b : ℝ) := HasFDerivAt f (partials a b) p

namespace Diff

variable {p : Plane} {f g : Plane → ℝ} {a b c d : ℝ}

theorem fst (p : Plane) : Diff Prod.fst p 1 0 := by
  simpa [Diff,partials] using (hasFDerivAt_fst (𝕜 := ℝ) (p := p))

theorem shifted (p : Plane) (i : ℝ) : Diff (fun p => p.2-i) p 0 1 := by
  simpa [Diff,partials] using (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const i

theorem add (hf : Diff f p a b) (hg : Diff g p c d) :
    Diff (fun p => f p + g p) p (a+c) (b+d) := by
  unfold Diff at *
  convert hf.add hg using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,partials_apply]
  ring

theorem sub (hf : Diff f p a b) (hg : Diff g p c d) :
    Diff (fun p => f p - g p) p (a-c) (b-d) := by
  unfold Diff at *
  convert hf.sub hg using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.sub_apply,partials_apply]
  ring

theorem neg (hf : Diff f p a b) : Diff (fun p => -f p) p (-a) (-b) := by
  unfold Diff at *
  convert hf.neg using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.neg_apply,partials_apply]
  ring

theorem const_add (hf : Diff f p a b) (c : ℝ) :
    Diff (fun p => c + f p) p a b := HasFDerivAt.const_add c hf

theorem const_sub (hf : Diff f p a b) (c : ℝ) :
    Diff (fun p => c - f p) p (-a) (-b) := by
  simpa only [sub_eq_add_neg] using hf.neg.const_add c

theorem mul (hf : Diff f p a b) (hg : Diff g p c d) :
    Diff (fun p => f p * g p) p (a*g p+f p*c) (b*g p+f p*d) := by
  unfold Diff at *
  convert hf.mul hg using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,_root_.smul_apply,partials_apply,
    smul_eq_mul]
  ring

theorem div (hf : Diff f p a b) (hg : Diff g p c d) (hn : g p ≠ 0) :
    Diff (fun p => f p / g p) p ((a*g p-f p*c)/g p^2) ((b*g p-f p*d)/g p^2) := by
  unfold Diff at *
  have he := hf.mul ((hasDerivAt_inv hn).comp_hasFDerivAt p hg)
  simp only [div_eq_mul_inv]
  convert he using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,_root_.smul_apply,partials_apply,
    smul_eq_mul,Function.comp_apply]
  field_simp
  ring

theorem half (hf : Diff f p a b) : Diff (fun p => f p/2) p (a/2) (b/2) := by
  unfold Diff at *
  simp only [div_eq_mul_inv]
  convert hf.mul_const ((2:ℝ)⁻¹) using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.smul_apply,partials_apply,smul_eq_mul]
  ring

theorem square (hf : Diff f p a b) :
    Diff (fun p => f p^2) p (2*f p*a) (2*f p*b) := by
  unfold Diff at *
  convert hf.pow 2 using 1
  apply ContinuousLinearMap.ext
  intro v
  simp [partials_apply]
  ring

theorem sqrt (hf : Diff f p a b) (hn : f p ≠ 0) :
    Diff (fun p => Real.sqrt (f p)) p (a/(2*Real.sqrt (f p))) (b/(2*Real.sqrt (f p))) := by
  unfold Diff at *
  convert hf.sqrt hn using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.smul_apply,partials_apply,smul_eq_mul,div_eq_mul_inv]
  ring

end Diff

namespace Tangherlini

theorem tri_rate {f g k : Plane → ℝ} {a b c d e l : ℝ} {p : Plane}
    (hf : Diff f p a b) (hg : Diff g p c d) (hk : Diff k p e l) :
    HasFDerivAt (fun q => tri (f q) (g q) (k q)) (jet (tri a c e) (tri b d l)) p := by
  unfold Diff at *
  have ht := ((hf.smul_const (tri 1 0 0)).add (hg.smul_const (tri 0 1 0))).add
    (hk.smul_const (tri 0 0 1))
  convert ht using 1 <;> try rfl
  · exact funext fun x => tri_coords (f x) (g x) (k x)
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,ContinuousLinearMap.smulRight_apply,partials_apply,jet_apply,
    tri_smul,tri_sum,mul_zero,mul_one,add_zero,zero_add]
  congr 1 <;> ring

end Tangherlini

end

end TruthMines.Results.WeylBlackLens
