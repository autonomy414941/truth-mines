module

public import TruthMines.QuinticMass.Riemann

/-!
# Rank two and the two conjugate real divisor classes
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

namespace Blocks
variable (s : Blocks V)

/-- The lattice automorphism preserves the given alternating form. -/
structure Polarized (L : Submodule ℤ V) (θ : V → V → ℝ) : Prop where
  form : Form11 L θ
  stable : ∀ x ∈ L, s.T x ∈ L
  fixed : ∀ x y, θ (s.T x) (s.T y) = θ x y

/-- Two oriented unit areas, one at each archimedean place. -/
structure Units (θ : V → V → ℝ) where
  x : V
  y : V
  z : V
  t : V
  left : θ (s.P x) (s.P y) = 1
  right : θ (s.Q z) (s.Q t) = 1

namespace Polarized
variable {s} {θ : V → V → ℝ} {L : Submodule ℤ V} (h : s.Polarized L θ)
include h

theorem off (x y : V) : θ (s.P x) (s.Q y) = 0 :=
  orthogonal h.form.bilinear h.fixed (sub_ne_zero.mp s.d_ne) (s.rotP x) (s.rotQ y)

theorem restrict_P (x y : V) : θ (s.P x) y = θ (s.P x) (s.P y) := by
  conv_lhs => rhs; rw [← s.split y]
  rw [h.form.right_add,h.off,add_zero]

theorem restrict_Q (x y : V) : θ (s.Q x) y = θ (s.Q x) (s.Q y) := by
  conv_lhs => rhs; rw [← s.split y]
  rw [h.form.right_add,h.form.skew (s.P y) (s.Q x),h.off,neg_zero,zero_add]

theorem decomp (x y : V) :
    θ x y = θ (s.P x) (s.P y) + θ (s.Q x) (s.Q y) := by
  rw [← h.restrict_P,← h.restrict_Q,← h.form.add,s.split]

theorem diff (x y : V) :
    θ (s.D x) y = s.d * θ (s.P x) (s.P y) - s.d * θ (s.Q x) (s.Q y) := by
  rw [h.decomp (s.D x),s.PD,s.QD,h.form.smul,h.form.smul,neg_mul,sub_eq_add_neg]

theorem twist : Form11 L (fun x y => θ (s.D x) y) where
  add := by
    intro x y u
    simp only [h.diff,map_add,h.form.add]
    ring
  smul := by
    intro c x y
    simp only [h.diff,map_smul,h.form.smul]
    ring
  skew := by
    intro x y
    rw [h.diff,h.diff,h.form.skew (s.P x) (s.P y),h.form.skew (s.Q x) (s.Q y)]
    ring
  J := by
    intro x y
    rw [h.diff,h.diff,s.PJ,s.PJ,s.QJ,s.QJ,h.form.J,h.form.J]
  periods := fun _ hx _ hy => h.form.periods _ (s.D_mem h.stable hx) _ hy

theorem span (u : s.Units θ) (ρ : PicardLeTwo L) {f : V → V → ℝ}
    (hf : Form11 L f) : ∃ p q : ℝ, ∀ x y,
      f x y = p * θ (s.P x) (s.P y) + q * θ (s.Q x) (s.Q y) := by
  obtain ⟨r,a,b,hne,e⟩ := ρ f θ _ hf h.form h.twist
  have hr : r ≠ 0 := by
    intro hr
    have e1 := e (s.P u.x) (s.P u.y)
    have e2 := e (s.Q u.z) (s.Q u.t)
    rw [h.diff,s.idem,s.idem,s.QP,s.QP,h.form.left_zero,u.left,hr] at e1
    rw [h.diff,s.QQ,s.QQ,s.PQ,s.PQ,h.form.left_zero,u.right,hr] at e2
    have ha : a = 0 := by linear_combination (e1 + e2) / 2
    have hb : b*s.d = 0 := by linear_combination (e1 - e2) / 2
    exact hne.elim (· hr) (fun H => H.elim (· ha) (· ((mul_eq_zero.mp hb).resolve_right s.d_ne)))
  refine ⟨-(a+b*s.d)/r, -(a-b*s.d)/r, ?_⟩
  intro x y
  have uxy := e x y
  rw [h.diff,h.decomp x y] at uxy
  field_simp
  linear_combination uxy

end Polarized
end Blocks

end

end TruthMines.QuinticMass
