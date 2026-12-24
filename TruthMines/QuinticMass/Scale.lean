module

public import TruthMines.QuinticMass.Volume

/-!
# Integral rescaling under a change of polarization
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks

variable {s : Blocks V} {L : Submodule ℤ V} {θ δ : V → V → ℝ}

/-- The two real multipliers in a change of polarization. -/
def Scaling (s : Blocks V) (θ δ : V → V → ℝ) (p q : ℝ) : Prop :=
  ∀ x y, δ x y = p * θ (s.P x) (s.P y) + q * θ (s.Q x) (s.Q y)

namespace Scaling
variable {p q : ℝ} (e : s.Scaling θ δ p q) (h : s.Polarized L θ)
include e h

theorem pol (g : Form11 L δ) : s.Polarized L δ where
  form := g
  stable := h.stable
  fixed := by
    intro x y
    rw [e _ _,e x y,s.PT,s.PT,s.QT,s.QT,h.fixed,h.fixed]

theorem left (x y : V) : δ (s.P x) (s.P y) = p * θ (s.P x) (s.P y) := by
  rw [e _ _,s.idem,s.idem,s.QP,s.QP,h.form.left_zero,mul_zero,add_zero]

theorem right (x y : V) : δ (s.Q x) (s.Q y) = q * θ (s.Q x) (s.Q y) := by
  rw [e _ _,s.PQ,s.PQ,s.QQ,s.QQ,h.form.left_zero,mul_zero,zero_add]

theorem disc (g : Form11 L δ) (x : V) :
    s.disc δ x = p*q * s.disc θ x := by
  rw [(e.pol h g).disc_eval,h.disc_eval,e.left h,e.right h]
  ring

theorem product_integral (prim : s.Primitive θ L) (g : Form11 L δ) :
    Whole (p*q) := by
  have aux : ∀ r ∈ Submodule.span ℤ (s.disc θ '' (L : Set V)), Whole (p*q*r) := by
    intro r hr
    refine Submodule.span_induction (p := fun v _ => Whole (p*q*v)) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨x,hx,rfl⟩
      rw [← e.disc h g]
      have h1 := g.periods x hx _ (h.stable _ hx)
      have h2 := g.periods x hx _ (h.stable _ (h.stable _ hx))
      unfold Blocks.disc
      simp only [pow_two]
      exact ((h1.times h1).minus (h2.times h2)).minus (h1.times h2)
    · exact ⟨0,by simp⟩
    · intro x y _ _ hx hy
      rw [mul_add]
      exact hx.plus hy
    · intro k x _ hx
      rw [zsmul_eq_mul,mul_left_comm]
      exact (show Whole (k : ℝ) from ⟨k,rfl⟩).times hx
  simpa only [mul_one] using aux 1 prim

end Scaling
end Blocks

end

end TruthMines.QuinticMass
