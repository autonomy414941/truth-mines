module

public import TruthMines.Results.AdderRate.Binary
public import TruthMines.Results.AdderRate.Tangent
public import TruthMines.Results.AdderRate.Controls

/-!
# Logarithmic scores constructed from biased fair-coin pairs
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder TruthMines.Core.InformationTheory

private def score (y : ℝ) (j : Output 0) : ℝ :=
  2*angle y*skew j + log 2*center j - (2*log 2+2*log (cosh (angle y)))

private theorem normalize (y : ℝ) : ∑ j, exp (score y j) = 1 := by
  have two (x : ℝ) : exp (2*x) = exp x ^ 2 := by rw [two_mul,exp_add,sq]
  change ∑ j : Fin 3, exp (score y j) = 1
  rw [Fin.sum_univ_three]
  norm_num [score, skew, point, center, IntegerAdder.lo, IntegerAdder.hi, mid, Fin.ext_iff]
  simp only [exp_sub, exp_add, two, exp_log (by norm_num : (0:ℝ) < 2), exp_log (cosh_pos _),
    exp_neg]
  rw [cosh_eq, exp_neg]
  field_simp
  ring

private theorem complete (r b d C : ℝ) (hc : 0 < C) :
    r*(2*b*d-b^2) ≤ C*d^2+(r^2/C-r)*b^2 := by
  field_simp
  nlinarith [sq_nonneg (C*d-r*b)]

section

variable {I A B : Type} [Fintype A] [Fintype B]
  (X : A → I → Letter 0) (Y : B → I → Letter 0) (p : Law (A × B))

private theorem letter (hind : Independent p.w) (i : I) (b r R l u : ℝ) (hr : 0 ≤ R)
    (hl : l ≤ log 2) (hu : log 2 ≤ u) :
    p.mean (fun z ↦ r*field b (X z.1 i) (Y z.2 i) - (2*tangent R-l)*disagreement X Y i z) ≤
      p.mean (fun z ↦ score (p.mean (imbalance X Y i)) (output X Y z i) +
        (2*u-tangent R+intercept R+(r^2/tangent R-r)*b^2)) := by
  let y := p.mean (imbalance X Y i)
  let d := p.mean (change X Y i)
  let g := p.mean (disagreement X Y i)
  have hg : 0 ≤ g := p.mean_nonneg fun _ ↦ center_nonneg _
  have hid : y^2 = 1-2*g+d^2 := mean_identity X Y p hind i
  have ht := tangent_bound R hr y
  rw [hid] at ht
  simp only [field, score, p.add, p.sub, p.mul, p.const]
  change r*(2*b*d-b^2)-(2*tangent R-l)*g ≤
    2*angle y*y+log 2*g-(2*log 2+2*log (cosh (angle y)))+
      (2*u-tangent R+intercept R+(r^2/tangent R-r)*b^2)
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hl hg,
    complete r b d (tangent R) (by unfold tangent; positivity)]

end

private theorem score_line (r R l u : ℝ) (hr : 0 ≤ R) (hl : l ≤ log 2) (hu : log 2 ≤ u) :
    Line (2*u-tangent R+intercept R) (2*tangent R-l) (tangent R) r := by
  intro I A B _ _ _ X Y hd b p hind
  let cost (i : I) := 2*u-tangent R+intercept R+(r^2/tangent R-r)*(b i)^2
  let test (i : I) (j : Output 0) := score (p.mean (imbalance X Y i)) j + cost i
  refine ⟨fun z ↦ ∑ i, test i (output X Y z i), ?_, ?_⟩
  · simp only [fields, centers, mul_sum, ← sum_sub_distrib, p.sum_mean]
    exact sum_le_sum fun i _ ↦ letter X Y p hind i (b i) r R l u hr hl hu
  simp only [exp_sum]
  refine pack _ hd.inj (fun i j ↦ exp (test i j)) (fun _ _ ↦ (exp_pos _).le) (fun i ↦ exp (cost i)) ?_
  intro i
  simp only [test, exp_add, ← sum_mul, normalize, one_mul]
  exact le_rfl

open Data Poly

private theorem val_c (R : Poly) (x : ℝ) : (c R).val x = tangent (R.val x) := by
  norm_num [c, tangent, val_add, val_mul, val_nat, val_frac, val_pow]
  ring

private theorem val_tail (R : Poly) (x : ℝ) : (tail R).val x = intercept (R.val x) := by
  norm_num [tail, intercept, val_add, val_mul, val_nat, val_frac, val_pow]
  ring

theorem biased_line {x : ℝ} (h : Bounds biased x) :
    Line (biased.B.val x) (biased.slope.val x) (biased.C.val x) (biased.tax.val x) := by
  change Line ((2*upper - c rHigh + tail rHigh).val x)
    ((2*c rHigh - lower).val x) ((c rHigh).val x) _
  norm_num only [val_add, val_sub, val_mul, val_nat, Nat.cast_ofNat, val_c, val_tail]
  exact score_line (biased.tax.val x) (biased.R.val x) _ _ h.r0 (lower_log x) (upper_log x)

end TruthMines.Results.AdderRate
