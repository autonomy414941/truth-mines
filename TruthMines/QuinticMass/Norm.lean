module

public import TruthMines.QuinticMass.Orbit
public import TruthMines.QuinticMass.Factor

/-!
# The primitive orbit test for the integral mixed coefficient
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks
variable (s : Blocks V) (θ : V → V → ℝ)

/-- Pfaffian on the ordered orbit. In cyclotomic coordinates this is
the binary quadratic norm in the maximal real subfield. -/
def disc (x : V) : ℝ :=
  let r := θ x (s.T x)
  let t := θ x (s.T (s.T x))
  r^2 - t^2 - r*t

/-- Primitivity on cyclotomic lines means that their Pfaffians generate
the unit ideal, with no requirement that a single vector realize one. -/
def Primitive (L : Submodule ℤ V) : Prop :=
  (1 : ℝ) ∈ Submodule.span ℤ (s.disc θ '' (L : Set V))

variable {s θ} {L : Submodule ℤ V}

theorem primitive_of_one {x : V} (hx : x ∈ L) (he : s.disc θ x = 1) :
    s.Primitive θ L :=
  Submodule.subset_span ⟨x,hx,he⟩

namespace Polarized
variable (h : s.Polarized L θ)
include h

theorem diag_zero (x : V) : θ x x = 0 := by
  linear_combination h.form.skew x x / 2

theorem shift {x : V} {a : ℝ} (hx : Rotation s.T a x) :
    θ x (s.T (s.T x)) = a * θ x (s.T x) := by
  rw [show s.T (s.T x) = a • s.T x - x from hx,sub_eq_add_neg,
    h.form.right_add,h.form.right_smul,← neg_one_smul ℝ x,h.form.right_smul,
    h.diag_zero,mul_zero,add_zero]

theorem disc_eval (x : V) :
    s.disc θ x = 5 * θ (s.P x) (s.P (s.T x)) * θ (s.Q x) (s.Q (s.T x)) := by
  unfold disc
  dsimp only
  rw [h.decomp x (s.T x),h.decomp x (s.T (s.T x))]
  simp only [s.PT,s.QT]
  rw [h.shift (s.rotP x),h.shift (s.rotQ x)]
  let A := θ (s.P x) (s.T (s.P x))
  let B := θ (s.Q x) (s.T (s.Q x))
  change (A+B)^2 - (s.a*A+s.b*B)^2 - (A+B)*(s.a*A+s.b*B) = 5*A*B
  linear_combination - A^2 * s.eq_a - B^2 * s.eq_b - A*B * s.trace_add - 2*A*B * s.trace_mul

end Polarized

namespace Units
variable (u : s.Units θ)

def coeff (w : Cov V) : ℝ := val4 w (s.P u.x) (s.P u.y) (s.Q u.z) (s.Q u.t)

end Units

namespace Data
variable [DiscreteTopology L] [IsZLattice ℝ L] {w : Cov V} (h : s.Data L θ w)
  (u : s.Units θ)
include h

theorem orbit_eval (x : V) :
    val4 w x (s.T x) (s.T (s.T x)) (s.T (s.T (s.T x))) = u.coeff w * s.disc θ x := by
  rw [s.orbit,h.factor u,h.pol.disc_eval,Units.coeff]
  ring

theorem coeff_whole (prim : s.Primitive θ L) : Whole (u.coeff w) := by
  have aux : ∀ r ∈ Submodule.span ℤ (s.disc θ '' (L : Set V)), Whole (u.coeff w * r) := by
    intro r hr
    refine Submodule.span_induction (p := fun v _ => Whole (u.coeff w * v)) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨x,hx,rfl⟩
      rw [← h.orbit_eval u]
      exact h.integral x hx _ (h.pol.stable _ hx) _ (h.pol.stable _ (h.pol.stable _ hx))
        _ (h.pol.stable _ (h.pol.stable _ (h.pol.stable _ hx)))
    · exact ⟨0,by simp⟩
    · intro x y _ _ hx hy
      rw [mul_add]
      exact hx.plus hy
    · intro k x _ hx
      rw [zsmul_eq_mul,mul_left_comm]
      exact (show Whole (k : ℝ) from ⟨k,rfl⟩).times hx
  simpa only [mul_one] using aux 1 prim

end Data
end Blocks

end

end TruthMines.QuinticMass
