module

public import TruthMines.Results.MetricVoting.ThreeTypes.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing three uniforms

For side lengths b+c, a+c, a+b, average on the three sides of
a triangle in the plane with weights ac, ab, bc. This includes
boundary cases, where one opposite traversal alone suffices.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes.Mix

variable {F G H : Axis} {m t x y z a b c A B C : ℝ}

private theorem split_sum (F : Axis) (x b c : ℝ) :
    c * mean F.f x (x+c) + b * mean F.f (x+c) (x+(b+c)) =
      (b+c) * mean F.f x (x+(b+c)) := by
  linarith only [mean_split F.cont x (x+c) (x+(b+c))]

private theorem sides (bound : Bound F G H m t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ux : x+(b+c) ≤ F.bound) (uy : y+(a+c) ≤ G.bound) (uz : z+(a+b) ≤ H.bound)
    (eq : x+y+z+(a+b+c)=m) :
    mean F.f x (x+(b+c)) + mean G.f y (y+(a+c)) + mean H.f z (z+(a+b)) ≤ t := by
  have P : OnPlane F G H m x (y+(a+c)) (z+b) := by
    unfold OnPlane Inside
    refine ⟨⟨hx,?_⟩,⟨?_,uy⟩,⟨?_,?_⟩,?_⟩ <;> linarith
  have Q : OnPlane F G H m (x+c) y (z+(a+b)) := by
    unfold OnPlane Inside
    refine ⟨⟨?_,?_⟩,⟨hy,?_⟩,⟨?_,uz⟩,?_⟩ <;> linarith
  have R : OnPlane F G H m (x+(b+c)) (y+a) z := by
    unfold OnPlane Inside
    refine ⟨⟨?_,ux⟩,⟨?_,?_⟩,⟨hz,?_⟩,?_⟩ <;> linarith
  have pq := bound.line P Q
  have qr := bound.line Q R
  have rp := bound.line R P
  rw [mean_swap G.f (y+(a+c)) y] at pq
  rw [mean_swap H.f (z+(a+b)) z] at qr
  rw [mean_swap F.f (x+(b+c)) x] at rp
  rcases ha.eq_or_lt with he|ha
  · simpa only [← he,add_zero,zero_add] using rp
  rcases hb.eq_or_lt with he|hb
  · simpa only [← he,add_zero,zero_add] using pq
  have pos : 0 < a*c+a*b+b*c := by positivity
  apply le_of_mul_le_mul_left _ pos
  have fy := split_sum G y c a
  rw [add_comm c a] at fy
  linarith only [mul_le_mul_of_nonneg_left pq (mul_nonneg ha.le hc),
    mul_le_mul_of_nonneg_left qr (mul_nonneg ha.le hb.le),
    mul_le_mul_of_nonneg_left rp (mul_nonneg hb.le hc),
    congrArg (fun u : ℝ => u*a) (split_sum F x b c),
    congrArg (fun u : ℝ => u*b) fy,
    congrArg (fun u : ℝ => u*c) (split_sum H z a b)]

theorem Bound.uniform (bound : Bound F G H m t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ux : x+A ≤ F.bound) (uy : y+B ≤ G.bound) (uz : z+C ≤ H.bound)
    (eq : 2*(x+y+z)+A+B+C=2*m)
    (a : A ≤ m-(x+y+z)) (b : B ≤ m-(x+y+z)) (c : C ≤ m-(x+y+z)) :
    mean F.f x (x+A) + mean G.f y (y+B) + mean H.f z (z+C) ≤ t := by
  let T := m-(x+y+z)
  have ex : T-B+(T-C)=A := by unfold T; linarith only [eq]
  have ey : T-A+(T-C)=B := by unfold T; linarith only [eq]
  have ez : T-A+(T-B)=C := by unfold T; linarith only [eq]
  simpa only [ex,ey,ez] using sides (a:=T-A) (b:=T-B) (c:=T-C)
    bound hx hy hz (sub_nonneg.mpr a) (sub_nonneg.mpr b) (sub_nonneg.mpr c)
    (by rwa [ex]) (by rwa [ey]) (by rwa [ez]) (by unfold T; linarith only [eq])

theorem Bound.plain (bound : Bound F G H m t)
    (fa : A ≤ F.bound) (gb : B ≤ G.bound) (hc : C ≤ H.bound)
    (eq : A+B+C=2*m) (a : A ≤ m) (b : B ≤ m) (c : C ≤ m) :
    F.pre A + G.pre B + H.pre C ≤ t := by
  simpa only [Axis.pre,zero_add] using bound.uniform (x:=0) (y:=0) (z:=0)
    (A:=A) (B:=B) (C:=C) le_rfl le_rfl le_rfl (by simpa) (by simpa) (by simpa)
    (by simpa) (by simpa) (by simpa) (by simpa)

end TruthMines.MetricVoting.ThreeTypes.Mix
