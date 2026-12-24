module

public import TruthMines.QuinticMass.Periods
public import TruthMines.QuinticMass.ComplexPair

/-!
# The integral degree-two classes controlling the mixed period
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- Integral alternating forms of type (1,1) on the lattice.
Alternation gives linearity in the second variable as well. -/
structure Form11 (L : Submodule ℤ V) (f : V → V → ℝ) : Prop where
  add : ∀ x y z, f (x+y) z = f x z + f y z
  smul : ∀ (c : ℝ) x y, f (c • x) y = c * f x y
  skew : ∀ x y, f y x = -f x y
  J : ∀ x y, f (Complex.I • x) (Complex.I • y) = f x y
  periods : ∀ x ∈ L, ∀ y ∈ L, Whole (f x y)

/-- The rank bound on the group of integral (1,1)-forms. -/
def PicardLeTwo (L : Submodule ℤ V) : Prop :=
  ∀ f g h : V → V → ℝ, Form11 L f → Form11 L g → Form11 L h →
    ∃ r u v : ℝ, (r ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧ ∀ x y, r*f x y + u*g x y + v*h x y = 0

namespace Form11
variable {L : Submodule ℤ V} {f : V → V → ℝ} (hf : Form11 L f)
include hf

theorem left_zero (x : V) : f 0 x = 0 := by
  simpa only [zero_smul,zero_mul] using hf.smul 0 0 x

theorem right_zero (x : V) : f x 0 = 0 := by rw [hf.skew,hf.left_zero,neg_zero]

theorem right_add (x y z : V) : f x (y+z) = f x y + f x z := by
  rw [hf.skew,hf.add,neg_add,hf.skew x y,hf.skew x z,neg_neg,neg_neg]

theorem right_smul (c : ℝ) (x y : V) : f x (c • y) = c * f x y := by
  rw [hf.skew,hf.smul,hf.skew x y,mul_neg,neg_neg]

def bilinear : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := f x
    map_add' := hf.right_add x
    map_smul' := fun c y => hf.right_smul c x y }
  map_add' := by intro x y; ext z; exact hf.add x y z
  map_smul' := by intro c x; ext y; exact hf.smul c x y

end Form11

namespace Blocks
variable (s : Blocks V) {L : Submodule ℤ V} {w : Cov V}

theorem mixed_form (stable : ∀ x ∈ L, s.T x ∈ L) (hw : Integral L w)
    (hT : Fixed w s.T) (hp : Pure w) {z t : V} (hz : z ∈ L) (ht : t ∈ L) :
    Form11 L (fun x y => 1000 * s.mixed w x y z t) where
  add := by
    intro x y u
    simp only [mixed,map_add,val4_add₁]
    ring
  smul := by
    intro c x y
    simp only [mixed,map_smul,val4_smul₁]
    ring
  skew := by
    intro x y
    unfold mixed
    rw [val4_flip w (s.P x) (s.P y),val4_flip w (s.Q x) (s.Q y)]
    ring
  J := by
    intro x y
    unfold mixed
    rw [s.J_P hT hp,val4_pairs w (s.P z) (s.P t) _ _,
      val4_pairs w (s.P z) (s.P t) _ _,s.J_Q hT]
  periods := fun x hx y hy => s.mixed_whole stable hw x hx y hy z hz t ht

end Blocks

end

end TruthMines.QuinticMass
