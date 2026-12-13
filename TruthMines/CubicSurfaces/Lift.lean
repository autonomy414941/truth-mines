import TruthMines.CubicSurfaces.Growth
import TruthMines.CubicSurfaces.Elimination
import TruthMines.CubicSurfaces.Derivative

/-! # A bounded replacement for an arbitrary plane relation -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

def liftCost (K d : ℕ) := coeffBound ((d+1)^2) (K*d)

lemma support_deg {p : Curve} {m : Power} (hm : m ∈ p.support) :
    m 0 + m 1 ≤ p.totalDegree := by
  rw [← degree_two]
  exact le_totalDegree hm

lemma lift_relation {p : Curve} (hp : p ≠ 0) {X K d : ℕ} (hX : 2 ≤ X)
    (hx : (d+1)^2 ≤ X) (hd : p.totalDegree ≤ d)
    {s : Finset Point} (hs : ∀ x ∈ s, Small (X^K) x ∧ x 3 ≠ 0 ∧ eval (proj x) p = 0) :
    ∃ v : Power → ℤ, (∃ m ∈ p.support, v m ≠ 0) ∧
      (∀ m ∈ p.support, (v m).natAbs ≤ X^liftCost K d) ∧
      ∀ x ∈ s, eval x (cone p.totalDegree p.support v) = 0 := by
  let M (x : Point) (m : Power) := eval x (coneTerm p.totalDegree m)
  have hc := support_size hd
  have hb (x) (hx : x ∈ s) (m) (hm : m ∈ p.support) : (M x m).natAbs ≤ X^(K*d) :=
    (coneTerm_bound (hs x hx).1 (support_deg hm)).trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left K hd))
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  have he (x) (hx : x ∈ s) : ∑ m ∈ p.support, p.coeff m * (M x m : ℚ) = 0 := by
    obtain ⟨_,hw,hp⟩ := hs x hx
    calc
      _ = (x 3 : ℚ)^p.totalDegree * eval (proj x) p := by
        conv_rhs => arg 2; rw [p.as_sum,map_sum]
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        rw [show (M x i : ℚ) = _ from coneTerm_value x hw (support_deg hi),
          monomial_two,map_mul,eval_C,map_mul,map_pow,map_pow,eval_X,eval_X]
        ring
      _ = 0 := by rw [hp,mul_zero]
  obtain ⟨v,hv,hv',hz⟩ := small_relation _ hc hX (hc.trans hx) s M hb
    p.coeff ⟨m,hm,mem_support_iff.mp hm⟩ he
  refine ⟨v,hv,hv',fun x h => ?_⟩
  simpa only [cone,map_sum,map_mul,eval_C,M] using hz x h

def shadow (n : ℕ) (s : Finset Power) (v : Power → ℤ) := slice (0 : ℚ) (cone n s v)

lemma shadow_value {p : Curve} {v : Power → ℤ} {x : Point} (hw : x 3 ≠ 0)
    (he : eval x (cone p.totalDegree p.support v) = 0) :
    eval (proj x) (shadow p.totalDegree p.support v) = 0 := by
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  have h := slice_value x (cone p.totalDegree p.support v) hx
  rw [cast_scale (cone_homogeneous (fun _ hm => support_deg hm)),he,Int.cast_zero,mul_zero,
    planeImage_rat] at h
  simpa [shadow,cone_slice] using h

end CubicSurfaces
