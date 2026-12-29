module

public import TruthMines.Results.SquarefulTriples.Approximation
public import TruthMines.Results.SquarefulTriples.Reflection

/-!
# A small integral point on every soluble diagonal conic

A simultaneous approximation to a least solution gives an integral vector
in which to reflect. The new last coordinate is positive and strictly
smaller unless the approximation was exact, in which case the approximating
vector itself already gives a smaller point.
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form} {p q : Coord}

lemma height_drop {H : ℕ} (hH : f.a + f.b < H^2)
    (hp : f.value p = 0) (hz : 0 < p.z)
    (hx : |(H : ℤ) * (q.z*p.x-q.x*p.z)| < p.z)
    (hy : |(H : ℤ) * (q.z*p.y-q.y*p.z)| < p.z) :
    (f.reflect p q).z < p.z := by
  have h₁ := sq_lt_sq.mpr (hx.trans_le (le_abs_self _))
  have h₂ := sq_lt_sq.mpr (hy.trans_le (le_abs_self _))
  rw [mul_pow] at h₁ h₂
  have ha : (0 : ℤ) < f.a := by exact_mod_cast f.ha
  have hb : (0 : ℤ) < f.b := by exact_mod_cast f.hb
  have he : (f.a : ℤ) + f.b < (H : ℤ)^2 := by exact_mod_cast hH
  have h₀ : (0 : ℤ) < H^2 := by omega
  apply lt_of_mul_lt_mul_right _ hz.le
  apply lt_of_mul_lt_mul_left _ h₀.le
  rw [f.reflect_height hp]
  linarith [mul_lt_mul_of_pos_left h₁ ha,mul_lt_mul_of_pos_left h₂ hb,
    mul_lt_mul_of_pos_right he (sq_pos_of_pos hz)]

lemma smaller (hp : f.value p = 0) (hz : 0 < p.z)
    (hb : 4*((f.a : ℤ)+f.b) < p.z) :
    ∃ q : Coord, f.value q = 0 ∧ 0 < q.z ∧ q.z < p.z := by
  let H := (f.a+f.b).sqrt.succ
  have hH : f.a + f.b < H^2 := Nat.lt_succ_sqrt' _
  have h' : (H : ℤ)^2 ≤ 4*((f.a : ℤ)+f.b) := by
    have ha := f.ha
    have h : H^2 ≤ 4*(f.a+f.b) := by
      unfold H
      rw [Nat.succ_eq_add_one]
      nlinarith [Nat.sqrt_le' (f.a+f.b)]
    exact_mod_cast h
  obtain ⟨k,u,v,hk,hk',hx,hy⟩ := simultaneous (Nat.succ_pos (f.a+f.b).sqrt) hz p.x p.y
  let q : Coord := ⟨u,v,k⟩
  have hq : q.z < p.z := hk'.trans_lt (h'.trans_lt hb)
  by_cases he : q.z*p.x-q.x*p.z = 0 ∧ q.z*p.y-q.y*p.z = 0
  · have h₁ := sub_eq_zero.mp he.1
    have h₂ := sub_eq_zero.mp he.2
    refine ⟨q,?_,hk,hq⟩
    apply mul_right_cancel₀ (sq_pos_of_pos hz).ne'
    rw [zero_mul]
    unfold value at hp ⊢
    linear_combination q.z^2 * hp - (f.a : ℤ) * (q.z*p.x+q.x*p.z) * h₁ -
      (f.b : ℤ) * (q.z*p.y+q.y*p.z) * h₂
  · refine ⟨f.reflect p q,f.reflect_value hp _,?_,height_drop hH hp hz hx hy⟩
    apply pos_of_mul_pos_left _ hz.le
    rw [f.reflect_height hp]
    exact f.quad_positive he

structure Seed (f : Form) where
  p : Coord
  isotropic : f.value p = 0
  pos : 0 < p.z
  small : p.z ≤ 4*((f.a : ℤ)+f.b)

theorem small_seed (hp : f.value p = 0) (hz : 0 < p.z) : Nonempty (Seed f) := by
  classical
  have h : ∃ n : ℕ, ∃ q : Coord, f.value q = 0 ∧ 0 < q.z ∧ q.z.toNat = n :=
    ⟨_,p,hp,hz,rfl⟩
  obtain ⟨q,hq,hz',h'⟩ := Nat.find_spec h
  refine ⟨q,hq,hz',le_of_not_gt (fun he => ?_)⟩
  obtain ⟨w,hw,h₁,h₂⟩ := smaller hq hz' he
  have hmin := Nat.find_min' h (m := w.z.toNat) ⟨w,hw,h₁,rfl⟩
  omega

end SquarefulTriples.Form
