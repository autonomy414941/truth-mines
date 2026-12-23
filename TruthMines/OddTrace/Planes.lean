module

public import TruthMines.OddTrace.Cover

/-!
# Two rational quotients of the affine surfaces

The hyperelliptic quotient keeps x. A second quotient has the rational
coordinate y/((x+2σ)(x²−σx−1)). Its fibers are precisely the images
of an orbit of the five rotations on the common cover.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k] [CharZero k] {g σ r : k}

open Cover

def factor (σ x : k) := (x+2*σ)*(x^2-σ*x-1)
def plane (x : Surface g σ) := x.y / factor σ x.x

theorem factor_sq (hs : σ^2 = 1) (x : k) :
    factor σ x ^ 2 = (x+2*σ)*(dickson x + 2*σ) := by
  have h : (x+2*σ)*(x^2-σ*x-1)^2 = dickson x + 2*σ := by
    unfold dickson
    grind
  rw [factor, mul_pow, ← h, ← mul_assoc, sq (x+2*σ)]

omit [CharZero k] in
theorem dickson_ne (hs : σ^2 = 1) (x : Surface g σ) : dickson x.x + 2*σ ≠ 0 := by
  intro h
  apply x.regular
  rw [show dickson x.x = -(2*σ) by linear_combination h,neg_sq,mul_pow,hs]
  norm_num

omit [CharZero k] in
theorem offset_ne (x : Surface g σ) : x.x + 2*σ ≠ 0 := by
  intro h
  have e := x.eqn
  rw [h,zero_mul] at e
  exact pow_ne_zero 2 x.nz e

theorem factor_ne (hs : σ^2 = 1) (x : Surface g σ) : factor σ x.x ≠ 0 := by
  have h : factor σ x.x ^ 2 ≠ 0 := by
    rw [factor_sq hs]
    exact mul_ne_zero (offset_ne x) (dickson_ne hs x)
  exact fun e => h (by rw [e]; simp)

theorem plane_eqn (hs : σ^2 = 1) (x : Surface g σ) :
    plane x ^ 2 * (dickson x.x + 2*σ) = dickson x.x + g := by
  rw [plane,div_pow,x.eqn,factor_sq hs]
  field_simp [offset_ne x,dickson_ne hs x]

theorem plane_ne (hs : σ^2 = 1) (hg : g ≠ 2*σ) (x : Surface g σ) :
    plane x ^ 2 ≠ 1 := by
  intro h
  have e := plane_eqn hs x
  rw [h,one_mul] at e
  exact hg (add_left_cancel e.symm)

theorem plane_dickson (hs : σ^2 = 1) (hg : g ≠ 2*σ) (x : Surface g σ) :
    dickson x.x = (g - 2*σ*plane x^2)/(plane x^2 - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr (plane_ne hs hg x))]
  linear_combination plane_eqn hs x

theorem same_plane (hs : σ^2 = 1) (x y : Surface g σ) (hx : x.x = y.x)
    (he : plane x = plane y) : x = y := by
  rw [plane, plane, hx] at he
  exact Surface.ext hx ((div_left_inj' (factor_ne hs y)).mp he)

omit [CharZero k] in
theorem first_fiber (x y : Surface g σ) :
    x.x = y.x ↔ x = y ∨ x = y.reverse := by
  constructor
  · intro h
    have he : (x.y - y.y)*(x.y + y.y) = 0 := by
      rw [mul_comm, ← sq_sub_sq, x.eqn, y.eqn, h, sub_self]
    rcases mul_eq_zero.mp he with e | e
    · exact Or.inl (Surface.ext h (sub_eq_zero.mp e))
    · exact Or.inr (Surface.ext h (eq_neg_of_add_eq_zero_left e))
  · rintro (rfl | rfl) <;> rfl

theorem factor_coord (hs : σ^2 = 1) {z : k} (hz : z ≠ 0) :
    factor σ (coord z) = (z+σ)*(z^5+σ)/z^3 := by
  unfold coord factor
  field_simp
  grind

theorem plane_project (hs : σ^2 = 1) (a : Cover g) :
    plane (project hs a) = a.w/(a.z^5+σ) := by
  have hr : a.z^5+σ ≠ 0 := by
    intro he
    exact a.unramified (by rw [show a.z^5 = -σ by linear_combination he, neg_sq,hs])
  change ordinate σ a.z a.w / factor σ (coord a.z) = _
  rw [ordinate,factor_coord hs a.nz]
  field_simp [a.nz, plus_ne a.unramified hs]

theorem plane_turn (hs : σ^2 = 1) (hr : r^5 = 1) (a : Cover g) :
    plane (project hs (turn hr a)) = plane (project hs a) := by
  rw [plane_project,plane_project]
  simp [turn,mul_pow,hr]

theorem orbit_injective (hs : σ^2 = 1) (a : Cover g) {r t : k}
    (hr : r^5 = 1) (ht : t^5 = 1) (e : project hs (turn hr a) = project hs (turn ht a)) :
    r = t := by
  rcases (fiber _ _ _).mp e with h | h
  · exact mul_right_cancel₀ a.nz (congrArg Cover.z h)
  · have he : r*a.z = (t*a.z)⁻¹ := congrArg Cover.z h
    have he' := congrArg (fun x : k => x^5) he
    rw [mul_pow,inv_pow,mul_pow,hr,ht,one_mul] at he'
    exact False.elim (a.unramified (by
      rw [sq]
      exact (congrArg (fun x => x * a.z^5) he').trans (inv_mul_cancel₀ (pow_ne_zero 5 a.nz))))

theorem second_fiber [IsAlgClosed k] (hs : σ^2 = 1) (hg : g ≠ 2*σ)
    (x : Surface g σ) (a : Cover g) : plane x = plane (project hs a) ↔
      ∃ (r : k) (hr : r^5 = 1), x = project hs (turn hr a) := by
  constructor
  · intro e
    obtain ⟨b,rfl⟩ := project_surjective hs x
    have he : dickson (coord b.z) = dickson (coord a.z) :=
      (plane_dickson hs hg (project hs b)).trans
        (by rw [e, ← plane_dickson hs hg]; rfl)
    rw [dickson_coord b.nz,dickson_coord a.nz,coord_eq (pow_ne_zero _ b.nz)
      (pow_ne_zero _ a.nz)] at he
    obtain ⟨u,hu,he'⟩ : ∃ u : Cover g, project hs b = project hs u ∧ u.z^5 = a.z^5 := by
      rcases he with first | last
      · exact ⟨b,rfl,first⟩
      · exact ⟨deck hs b,(project_deck hs b).symm,by
          change (b.z⁻¹)^5 = _
          rw [inv_pow,last,inv_inv]⟩
    have hr : (u.z/a.z)^5 = 1 := by rw [div_pow, he', div_self (pow_ne_zero _ a.nz)]
    refine ⟨_,hr,same_plane hs _ _ ?_ (e.trans (plane_turn hs hr a).symm)⟩
    rw [hu]
    change coord u.z = coord (u.z / a.z * a.z)
    rw [div_mul_cancel₀ _ a.nz]
  · rintro ⟨r,h,rfl⟩
    exact plane_turn hs h a

end Twist

end

end TruthMines.OddTrace
