module

public import TruthMines.Results.SidonEntropy.Exponents
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Two equally distributed binary inputs

Use the signed power (1−a)x^a so that the quantity to maximize
is concave for orders on either side of one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonEntropy

open Finset Function Real
open scoped Classical

def score (a x : ℝ) := (1-a) * x^a

theorem score_concave {a : ℝ} (ha : 0 < a) : ConcaveOn ℝ (Set.Ici 0) (score a) := by
  rcases le_total a 1 with h|h
  · exact (Real.concaveOn_rpow ha.le h).smul (sub_nonneg.mpr h)
  · have hh := (convexOn_rpow h).neg.smul (sub_nonneg.mpr h)
    convert hh using 1
    ext x
    simp only [score,smul_eq_mul,Pi.neg_apply]
    ring

theorem score_continuous {a : ℝ} (ha : 0 < a) : Continuous (score a) :=
  continuous_const.mul (Real.continuous_rpow_const ha.le)

theorem score_mul (a : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    score a (x*y) = x^a * score a y := by
  rw [score,score,mul_rpow hx hy]
  ring

def binary (a t : ℝ) :=
  score a ((1+t)^2) + score a ((1-t)^2) + score a (2*((1+t)*(1-t)))

def change (a u v : ℝ) :=
  u * (u^2)^(a-1) - v * (v^2)^(a-1) - (u-v) * (2*(u*v))^(a-1)

theorem rewrite_change (a : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    change a u v = v * (u*v)^(a-1) * (gap (u/v) a - (2 : ℝ)^a / 2 * (u/v-1)) := by
  have ha : u * (u^2)^(a-1) = v * (u*v)^(a-1) * (u/v)^a := by
    rw [sq,mul_rpow hu.le hu.le,mul_rpow hu.le hv.le,div_rpow hu.le hv.le,
      rpow_sub_one hu.ne',rpow_sub_one hv.ne']
    have hv' : 0 < v^a := by positivity
    field_simp
  have hb : v * (v^2)^(a-1) = v * (u*v)^(a-1) * (u/v)^(1-a) := by
    rw [sq,mul_rpow hv.le hv.le,mul_rpow hu.le hv.le,show 1-a = -(a-1) by ring,
      rpow_neg (div_pos hu hv).le,div_rpow hu.le hv.le]
    have hu' : 0 < u^(a-1) := by positivity
    have hv' : 0 < v^(a-1) := by positivity
    field_simp
  rw [change,ha,hb,mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (mul_pos hu hv).le,
    rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0),gap]
  field_simp

theorem binary_deriv (a : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (binary a) ((1-a) * (2*a) * change a (1+t) (1-t)) t := by
  have h₁ := (hasDerivAt_id' t).const_add 1
  have h₂ := (hasDerivAt_id' t).const_sub 1
  have hu : 0 < 1+t := by linarith
  have hv : 0 < 1-t := by linarith
  have hd {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d t) (hf : 0 < f t) :
      HasDerivAt (fun x ↦ score a (f x)) ((1-a) * (d*a*(f t)^(a-1))) t :=
    (h.rpow_const (Or.inl hf.ne')).const_mul _
  have h₃ := hd (h₁.pow 2) (by dsimp; positivity)
  have h₄ := hd (h₂.pow 2) (by dsimp; positivity)
  have h₅ := hd ((h₁.mul h₂).const_mul 2) (by dsimp; positivity)
  convert (h₃.add h₄).add h₅ using 1
  · rfl
  · unfold change
    norm_num
    ring

theorem binary_le {a t : ℝ} (ha : Allowed a) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    binary a t ≤ binary a 0 := by
  have hc := score_continuous ha.1
  have hm : AntitoneOn (binary a) (Set.Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ (1-a) * (2*a) * change a (1+t) (1-t)) (convex_Icc ..)
    · unfold binary
      fun_prop
    · rw [interior_Icc]
      exact fun _ h ↦ (binary_deriv a h.1 h.2).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have hu : 0 < 1+x := by linarith [hx.1]
      have hv : 0 < 1-x := by linarith [hx.2]
      rw [rewrite_change a hu hv]
      have hh := odds ha ((one_le_div hv).mpr (show 1-x ≤ 1+x by linarith [hx.1]))
      have hp := ha.1
      linear_combination (2*a*((1-x) * ((1+x)*(1-x))^(a-1))) * hh
  exact hm ⟨le_rfl,zero_le_one⟩ ⟨ht,ht'⟩ ht

end TruthMines.Results.SidonEntropy
