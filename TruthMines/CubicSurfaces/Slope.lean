import TruthMines.CubicSurfaces.CurveBound
import TruthMines.CubicSurfaces.Iteration

/-! # A height-controlled separating projection -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

def slope (X K : ℕ) : ℤ := (X : ℤ)^(2*K+1)

def label (F : Form) (X K : ℕ) (x : Point) : Label :=
  ⟨x 0 + slope X K * x 1, x 3, part F 2 x⟩

def cross (x y : Point) (i : Fin 4) := x i * y 3 - y i * x 3

def labelCost (K : ℕ) (F : Form) := max (K+cost K (pderiv 2 F)) (4*K+3)

variable {F : Form} {X K : ℕ} {x y : Point}

lemma det_expand (F : Form) (X K : ℕ) (x y : Point) :
    (label F X K x).det (label F X K y) = cross x y 0 + slope X K * cross x y 1 := by
  simp only [label,Label.det,cross]
  ring

lemma cross_bound (hx : Small (X^K) x) (hy : Small (X^K) y) (i : Fin 4) :
    (cross x y i).natAbs ≤ 2*X^(2*K) := by
  rw [cross,two_mul K,pow_add,two_mul]
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hx _) (hy _)) (Nat.mul_le_mul (hy _) (hx _))

lemma det_ne (hX : 3 ≤ X) (hx : Chart F (X^K) x) (hy : Chart F (X^K) y)
    (hne : proj x ≠ proj y) : (label F X K x).det (label F X K y) ≠ 0 := by
  intro he
  rw [det_expand,add_eq_zero_iff_eq_neg] at he
  have ha : cross x y 1 = 0 := by
    by_contra hn
    have hl := cross_bound hx.small hy.small 0
    rw [he,Int.natAbs_neg,Int.natAbs_mul,slope,Int.natAbs_pow,Int.natAbs_natCast,pow_succ'] at hl
    have hpos : 0 < X := by omega
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)).trans hl))
      (Nat.mul_lt_mul_of_pos_right hX (by positivity))
  rw [ha,mul_zero,neg_zero] at he
  have hw : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hx.last
  have hw' : (y 3 : ℚ) ≠ 0 := by exact_mod_cast hy.last
  have hh (i : Fin 4) (h : cross x y i = 0) : frame x ℚ i = frame y ℚ i :=
    (div_eq_div_iff hw hw').mpr (by exact_mod_cast (sub_eq_zero.mp h))
  exact hne (by unfold proj; rw [hh 0 he,hh 1 ha])

lemma label_good (hX : 3 ≤ X) {s : Finset Point}
    (hs : ∀ x ∈ s, Chart F (X^K) x) (hi : Set.InjOn proj s) :
    Good X (labelCost K F) (label F X K) s := by
  have hpos : 0 < X := by omega
  constructor
  · intro x hx
    refine ⟨mul_ne_zero (hs x hx).last (hs x hx).regular,?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_left _ _))
    rw [pow_add,Label.guard,Int.natAbs_mul]
    exact Nat.mul_le_mul ((hs x hx).small _) (eval_bound (by omega) (hs x hx).small _)
  · intro x hx y hy hn
    refine ⟨det_ne hX (hs x hx) (hs y hy) (fun e => hn (hi hx hy e)),?_⟩
    refine le_trans ?_ (Nat.pow_le_pow_right hpos (le_max_right _ _))
    rw [det_expand]
    have hb (i) := cross_bound (hs x hx).small (hs y hy).small i
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,slope,Int.natAbs_pow,Int.natAbs_natCast]
    have he (i) : (cross x y i).natAbs ≤ X^(2*K+1) := by
      rw [pow_succ']
      exact (hb i).trans (Nat.mul_le_mul_right _ (by omega))
    have ht (i) : (cross x y i).natAbs ≤ X^(4*K+2) :=
      (he i).trans (Nat.pow_le_pow_right hpos (by omega))
    rw [pow_succ' X (4*K+2)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ (show 2 ≤ X by omega))
    rw [two_mul (X^(4*K+2))]
    refine Nat.add_le_add (ht 0) ?_
    refine (Nat.mul_le_mul_left _ (he 1)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right hpos (by omega)

end CubicSurfaces
