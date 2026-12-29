module

public import TruthMines.Results.OpenErnstMap.Source
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # A polynomial primitive for the first inhomogeneity -/

open scoped ComplexConjugate

def mon (a b : ℂ) (k : ℕ) (w : Plane) := b * lin a w ^ (k+1)

def cross (a b : ℂ) (k j : ℕ) (w : Plane) :=
  mon a b k w * conj (mon a 1 j w)

def correction (a b : ℂ) (k : ℕ) (d : ℝ) (w : Plane) :=
  cross a (d * b) k 0 w - cross a (d * conj b / (k+1:ℂ)) 0 k w

def multiplier (a : ℂ) (k : ℕ) (l : ℝ) := -l / (4 * a.im * (k+2:ℝ))

variable {a b : ℂ} {w : Plane} {k j : ℕ}

lemma mon_smooth (a b : ℂ) (k : ℕ) : ContDiff ℝ ∞ (mon a b k) :=
  contDiff_const.mul ((lin_smooth _).pow _)

lemma bar_smooth (a : ℂ) (j : ℕ) :
    ContDiff ℝ ∞ (fun w => conj (mon a 1 j w)) :=
  Complex.conjCLE.contDiff.comp (mon_smooth _ _ _)

lemma cross_smooth (a b : ℂ) (k j : ℕ) : ContDiff ℝ ∞ (cross a b k j) :=
  (mon_smooth _ _ _).mul (bar_smooth _ _)

lemma correction_smooth (a b : ℂ) (k : ℕ) (d : ℝ) : ContDiff ℝ ∞ (correction a b k d) :=
  (cross_smooth _ _ _ _).sub (cross_smooth _ _ _ _)

lemma cr_mul {F G : Plane → ℂ} (hs : DifferentiableAt ℝ F w)
    (ht : DifferentiableAt ℝ G w) :
    cr a (fun x => F x * G x) w = cr a F w * G w + F w * cr a G w := by
  have he (v) : along v (fun x => F x * G x) w =
      F w * along v G w + G w * along v F w := by
    change fderiv ℝ (F * G) w v = _
    rw [(hs.hasFDerivAt.mul ht.hasFDerivAt).fderiv]
    rfl
  rw [cr,he,he,cr,cr]
  ring

lemma bar_deriv (v : Plane) :
    along v (fun w => conj (mon a 1 j w)) w =
      (j+1:ℂ) * conj (lin a w)^j * conj (lin a v) := by
  have hd := (mon_smooth a 1 j).differentiable (by simp) w
  change fderiv ℝ (Complex.conjCLE ∘ mon a 1 j) w v = _
  rw [(Complex.conjCLE.hasFDerivAt.comp w hd.hasFDerivAt).fderiv]
  change conj (along v (mon a 1 j) w) = _
  unfold mon
  rw [lin_power]
  simp

lemma cross_cr (a b : ℂ) (k j : ℕ) (w : Plane) :
    cr a (cross a b k j) w =
      b * lin a w^(k+1) * ((j+1:ℂ) * conj (lin a w)^j * (a - conj a)) := by
  unfold cross
  rw [cr_mul ((mon_smooth _ _ _).differentiable (by simp) _)
    ((bar_smooth _ _).differentiable (by simp) _)]
  rw [show cr a (mon a b k) w = 0 from cr_power _ _ _ _, cr, bar_deriv, bar_deriv]
  simp only [mon,show lin a ex = -a by simp [lin],show lin a ey = 1 by simp [lin],
    map_neg,map_one]
  ring

lemma minus_conj (z : ℂ) : z - conj z = 2 * z.im * Complex.I := by
  apply Complex.ext <;> simp
  ring

lemma correction_cr (ha : 0 < a.im) (b : ℂ) (k : ℕ) (l : ℝ) (w : Plane) :
    cr a (correction a b k (multiplier a k l)) w = primitive a b k l w := by
  set d := multiplier a k l
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : k+1 ≠ 0)
  have ht : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (by omega : k+2 ≠ 0)
  have hi : (a.im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hd : (d:ℂ) = -l / (4 * a.im * (k+2:ℂ)) := by simp [d,multiplier]
  unfold correction
  rw [cr_sub ((cross_smooth _ _ _ _).differentiable (by simp) _)
    ((cross_smooth _ _ _ _).differentiable (by simp) _),cross_cr,cross_cr]
  calc
    _ = (d:ℂ) * lin a w * (a - conj a) * (b * lin a w ^ k - conj (b * lin a w ^ k)) := by
      rw [map_mul,map_pow,pow_succ]
      field_simp
      ring
    _ = _ := by
      rw [minus_conj a,minus_conj (b * _),hd,primitive,moment]
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring

lemma cross_order (a b : ℂ) (k j : ℕ) :
    Order (k+j+2) (cross a b k j) := by
  have hl : Order 1 (lin a) :=
    one_of_zero (Eventually.of_forall fun _ => (lin_smooth a).contDiffAt) (by simp [lin])
  obtain ⟨C,hc,hg⟩ := order_bound_iff.mp hl
  refine order_bound_iff.mpr ⟨‖b‖ * C^(k+j+2),by positivity,?_⟩
  filter_upwards [hg] with w hw
  rw [pow_one] at hw
  simp only [cross,mon,one_mul,norm_mul,Complex.norm_conj,norm_pow]
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hw (k+j+2)) (norm_nonneg b)
  rw [mul_pow] at he
  rw [mul_assoc,← pow_add,show k+1+(j+1) = k+j+2 by omega, mul_assoc]
  exact he

lemma correction_order (a b : ℂ) (k : ℕ) (d : ℝ) :
    Order (k+2) (correction a b k d) := by
  unfold correction
  apply (cross_order _ _ k 0).sub
  simpa only [zero_add] using cross_order a (d * conj b / (k+1:ℂ)) 0 k

end TruthMines.Results.OpenErnstMap
end
