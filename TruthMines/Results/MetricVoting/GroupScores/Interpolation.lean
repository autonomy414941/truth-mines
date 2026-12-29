module

public import TruthMines.Results.MetricVoting.GroupScores.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation between knots

Use independent copies of the rounding variable for products of different
affine factors. A quadratic primitive has an explicit symmetric polar form.
For the partition test we also give a one-sided interpolation argument using
only adjacent grid values and differences of the derivative.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores.Mesh

variable (m : Mesh)


variable {m} {E : Mean} {x : ℝ} {a : Shift → ℝ} {F X U : ℝ → ℝ}

theorem Rounded.edge (ha : m.Rounded E x a) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (u v : Shift) : m.Edge (a u) (a v) :=
  ⟨(ha.atShift u).lower m.zero h0, (ha.atShift u).upper m.one h1, (ha.atShift u).1,
   (ha.atShift v).lower m.zero h0, (ha.atShift v).upper m.one h1, (ha.atShift v).1,
   (ha.atShift u).adj (ha.atShift v), (ha.atShift v).adj (ha.atShift u)⟩

theorem Rounded.linear (ha : m.Rounded E x a) (hF : m.LinearOn F) :
    E.avg (fun u => F (a u)) = F x := by
  obtain ⟨d,hd⟩ := hF x
  rw [E.congr (fun t => hd _ (ha.atShift t)), E.add, E.const, E.mulLeft, E.sub, E.const,
    ha.mean, sub_self, mul_zero, add_zero]

theorem Rounded.polar (ha : m.Rounded E x a) (hF : m.Primitive F X) :
    E.avg (fun u => E.avg (fun v => Mesh.polar F X (a u) (a v))) = F x := by
  have he (u v : Shift) : Mesh.polar F X (a u) (a v) = F x +
      (a u-x)*(X (a v)+X x)/4 + (a v-x)*(X (a u)+X x)/4 := by
    rw [Mesh.polar, hF _ _ (ha.atShift u), hF _ _ (ha.atShift v)]
    ring
  simp only [he, E.add, E.sub, E.div, E.const, E.mulLeft, E.mulRight, ha.mean,
    sub_self, zero_mul, zero_div, add_zero]

theorem Primitive.neg (h : m.Primitive F X) :
    m.Primitive (fun a => -F a) (fun a => -X a) := by
  intro a b hab
  dsimp only
  rw [h a b hab]
  ring

theorem Primitive.add_mul {G Y : ℝ → ℝ} (h : m.Primitive F X) (k : ℝ)
    (hg : m.Primitive G Y) :
    m.Primitive (fun a => F a + k * G a) (fun a => X a + k * Y a) := by
  intro a b hab
  dsimp only
  rw [h a b hab, hg a b hab]
  ring

theorem Rounded.convex (ha : m.Rounded E x a) (hF : m.Primitive F X) (hm : Monotone X) :
    F x ≤ E.avg (fun u => F (a u)) := by
  have he (u : Shift) : F x + (a u - x)*X x ≤ F (a u) := by
    rw [hF _ _ (ha.atShift u)]
    rcases le_total x (a u) with hu|hu
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hm hu))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hm hu))]
  have hi := E.mono he
  rw [E.add, E.const, E.mulRight, E.sub, E.const, ha.mean, sub_self, zero_mul, add_zero] at hi
  exact hi

theorem Rounded.lift (ha : m.Rounded E x a) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hF : m.Primitive F X) (hu : m.Lift F X U) :
    F x ≤ E.avg (fun u => U (a u)) := by
  let D (t : Shift) := 8*(U (a t)-F (a t))/m.step
  have hd (t u v : Shift) : X (a u) - X (a v) ≤ D t := by
    unfold D
    rw [le_div_iff₀' m.pos]
    exact hu _ _ _ (ha.edge h0 h1 t u) (ha.edge h0 h1 t v) (ha.edge h0 h1 u v)
  have hc := E.gruss a (fun u => X (a u)) D m.step
    (fun u v => (ha.atShift u).adj (ha.atShift v)) hd
  have hD : m.step * E.avg D =
      8*(E.avg (fun u => U (a u)) - E.avg (fun u => F (a u))) := by
    unfold D
    rw [E.div, E.mulLeft, E.sub, mul_div_cancel₀ _ m.pos.ne']
  have hi := E.congr (f := fun u => F (a u))
    (g := fun u => F x + (a u * X (a u) - x*X (a u) + (a u - x)*X x)/2)
    (fun u => by rw [hF _ _ (ha.atShift u)]; ring)
  simp only [E.add, E.div, E.sub, E.const, E.mulLeft, E.mulRight, ha.mean] at hi
  rw [ha.mean, hD] at hc
  linarith only [hi,hc]

end TruthMines.MetricVoting.GroupScores.Mesh
