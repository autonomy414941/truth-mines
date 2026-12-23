module

public import TruthMines.OddTrace.Match
public import TruthMines.OddTrace.Incidence

/-!
# Recovering the target coordinates from the lift

Both coordinates are rational expressions in the source coordinates
and the common quadratic root. The denominators are nonzero on
the specified open.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Cover

variable {M L : Type*} [Field M] [Field L] [CharZero L]
  {g j l r : L} {a a' : Surface g j} {b b' : Surface g l} {u v : M →+* L}

theorem reconstruct (hj : j^2 = 1) (hl : l^2 = 1) (hr : r^5 = 1) (hn : r ≠ r⁻¹)
    (h : Incident r a b) :
    let z := root r a.x b.x
    b.x = z*(r-r⁻¹)+r⁻¹*a.x ∧ b.y = a.y*(r*z+l)/(r^3*(z+j)) := by
  intro z
  have h₁ : z+j ≠ 0 := by
    unfold z
    obtain ⟨t,rfl,rfl⟩ := (incident_iff hj hl hr hn a b).mp h
    change root _ (coord t.z) (coord (r*t.z)) + _ ≠ 0
    rw [root_eq (fifth_ne hr) hn t.nz]
    exact plus_ne t.unramified hj
  constructor
  · exact sub_eq_iff_eq_add.mp ((div_eq_iff (sub_ne_zero.mpr hn)).mp
      (show (b.x-r⁻¹*a.x)/(r-r⁻¹) = z from rfl))
  · apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ (fifth_ne hr)) h₁)).mpr
    rw [← show r^3*b.y*(z+j) = a.y*(r*z+l) from h.2]
    ring

theorem match_target (hj : j^2 = 1) (hl : l^2 = 1) (hr : r^5 = 1) (hn : r ≠ r⁻¹)
    (h : Incident r a b) (h' : Incident r a' b')
    (mj : Match u v j j) (ml : Match u v l l) (mr : Match u v r r)
    (mi : Match u v r⁻¹ r⁻¹) (mx : Match u v a.x a'.x) (my : Match u v a.y a'.y)
    (mz : Match u v (root r a.x b.x) (root r a'.x b'.x)) :
    Match u v b.x b'.x ∧ Match u v b.y b'.y := by
  obtain ⟨hx,hy⟩ := reconstruct hj hl hr hn h
  obtain ⟨hx',hy'⟩ := reconstruct hj hl hr hn h'
  constructor
  · rw [hx,hx']
    exact (mz.mul (mr.sub mi)).add (mi.mul mx)
  · rw [hy,hy']
    exact (my.mul ((mr.mul mz).add ml)).div ((mr.pow 3).mul (mz.add mj))

end Graph

end Twist

end

end TruthMines.OddTrace
