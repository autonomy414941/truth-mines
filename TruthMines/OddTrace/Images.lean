module

public import TruthMines.OddTrace.Planes

/-!
# Images of the quotient maps and separability

Both images are explicit nonempty opens of rational lines over the
base parameter. The equations defining the fibers of the first and
second maps have no multiple roots there.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

variable {k : Type*} [Field k] [CharZero k] {g σ : k}

def firstOpen (g x : k) : Prop :=
  dickson x ^ 2 ≠ 4 ∧ dickson x + g ≠ 0

def target (g σ t : k) := (g - 2*σ*t^2)/(t^2 - 1)

def secondOpen (g σ t : k) : Prop :=
  t ≠ 0 ∧ t^2 ≠ 1 ∧ target g σ t ^ 2 ≠ 4

omit [CharZero k] in
theorem discriminant (x : k) :
    dickson x ^ 2 - 4 = (x^2-4)*(x^4-3*x^2+1)^2 := by
  unfold dickson
  ring

theorem unramified (x : Surface g σ) :
    2*x.y ≠ 0 ∧ 5*x.x^4 - 15*x.x^2 + 5 ≠ 0 := by
  refine ⟨mul_ne_zero two_ne_zero x.nz,?_⟩
  intro e
  apply x.regular
  apply sub_eq_zero.mp
  rw [discriminant,show x.x^4-3*x.x^2+1 = 0 by linear_combination e / 5]
  ring

theorem regular_offset (hs : σ^2 = 1) {x : k}
    (h : dickson x ^ 2 ≠ 4) : x + 2*σ ≠ 0 := by
  intro he
  apply h
  rw [show x = -2*σ by linear_combination he]
  unfold dickson
  grind

variable [IsAlgClosed k]

theorem dickson_onto (d : k) : ∃ x : k, dickson x = d := by
  obtain ⟨w,hw,e⟩ := coord_onto d
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 5 by decide)
  have hn : z ≠ 0 := fun he => hw (by rw [← hz,he]; norm_num)
  exact ⟨coord z,by rw [dickson_coord hn,hz,e]⟩

theorem first_image (hs : σ^2 = 1) (x : k) :
    (∃ a : Surface g σ, a.x = x) ↔ firstOpen g x := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.regular,fun e => pow_ne_zero 2 a.nz (by rw [a.eqn,e,mul_zero])⟩
  · rintro ⟨he,hn⟩
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((x+2*σ)*(dickson x+g)) two_pos
    have hm := mul_ne_zero (regular_offset hs he) hn
    have hz : y ≠ 0 := fun e => hm (by rw [← hy,e]; norm_num)
    exact ⟨⟨x,y,he,hz,hy⟩,rfl⟩

theorem inhabited_surface (hs : σ^2 = 1) (g : k) : Nonempty (Surface g σ) := by
  by_cases h : g = 0
  · obtain ⟨a,_⟩ := (first_image (g := g) hs 1).mpr (by norm_num [firstOpen,dickson,h])
    exact ⟨a⟩
  · obtain ⟨a,_⟩ := (first_image (g := g) hs 0).mpr (by norm_num [firstOpen,dickson,h])
    exact ⟨a⟩

theorem second_image (hs : σ^2 = 1) (hg : g ≠ 2*σ) (t : k) :
    (∃ a : Surface g σ, plane a = t) ↔ secondOpen g σ t := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨div_ne_zero a.nz (factor_ne hs a),plane_ne hs hg a,?_⟩
    rw [target,← plane_dickson hs hg]
    exact a.regular
  · rintro ⟨ht,he,hr⟩
    obtain ⟨x,hx⟩ := dickson_onto (target g σ t)
    have hn : dickson x ^ 2 ≠ 4 := by rwa [hx]
    have hf : factor σ x ≠ 0 := by
      intro e
      have h := factor_sq hs x
      rw [e,zero_pow (by decide : 2 ≠ 0)] at h
      have hu := (mul_eq_zero.mp h.symm).resolve_left (regular_offset hs hn)
      exact hn (by rw [show dickson x = -(2*σ) by linear_combination hu,neg_sq,mul_pow,hs]
                   norm_num)
    have hrel : t^2*(dickson x+2*σ) = dickson x+g := by
      have hh := (eq_div_iff (sub_ne_zero.mpr he)).mp hx
      linear_combination hh
    have hy : (t*factor σ x)^2 = (x+2*σ)*(dickson x+g) := by
      rw [mul_pow,factor_sq hs,← hrel,mul_left_comm]
    refine ⟨⟨x,t*factor σ x,hn,mul_ne_zero ht hf,hy⟩,?_⟩
    exact mul_div_cancel_right₀ _ hf

end Twist

end

end TruthMines.OddTrace
