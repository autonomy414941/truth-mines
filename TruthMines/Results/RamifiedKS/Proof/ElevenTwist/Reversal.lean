module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Two

/-!
# Reversing the comparison at the same period

The two positive rescalings are inverse because a positive ray has
only one unit representative.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct
open Module

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {q r : QuadraticForm ℚ V} {D C : Module.End ℚ V} {d : ℚ}
  {x y : ℝ ⊗[ℚ] V} {t : ℝ}

variable {v w : V} {B : Module.End ℚ V}


theorem scaled_unit (h : UnitPlane q x y) {c : ℝ} (hc : 0 < c)
    (hp : UnitPlane q (c • x) (c • y)) : c = 1 := by
  have e := hp.first
  rw [QuadraticMap.map_smul,smul_eq_mul,h.first,mul_one] at e
  nlinarith

/-- Two totally positive inverse multipliers in the same real quadratic algebra. -/
structure Twists (q r : QuadraticForm ℚ V) (D C B : End ℚ V) (d : ℚ) : Prop where
  forward : Change q r D C d
  backward : Change r q D B d
  left (z : V) : B (C z) = z
  right (z : V) : C (B z) = z
  pos : ∃ a b : ℚ, (∀ z, C z = a • z + b • D z) ∧
      ∀ t : ℝ, t^2 = (d : ℝ) → 0 < (a : ℝ) + (b : ℝ)*t
  rev : ∃ a b : ℚ, (∀ z, B z = a • z + b • D z) ∧
      ∀ t : ℝ, t^2 = (d : ℝ) → 0 < (a : ℝ) + (b : ℝ)*t

theorem Twists.flip (h : Twists q r D C B d) : Twists r q D B C d :=
  ⟨h.backward,h.forward,h.right,h.left,h.rev,h.pos⟩

theorem Twists.maps (h : Twists q r D C B d) (hv : q v ≠ 0) (hw : r w ≠ 0)
    (ht : t^2 = (d : ℝ)) (hx : D.baseChange ℝ x = t • x)
    (hy : D.baseChange ℝ y = t • y) (hxy : UnitPlane q x y) :
    ∃ c : ℝ, 0 < c ∧ UnitPlane r (c • x) (c • y) ∧
    ∃ (p₁ p₂ : H r →ₗ[ℚ] H q) (q₁ q₂ : H q →ₗ[ℚ] H r),
      Compatible (rotation r (c • x) (c • y)) (rotation q x y) p₁ ∧
      Compatible (rotation r (c • x) (c • y)) (rotation q x y) p₂ ∧
      Compatible (rotation q x y) (rotation r (c • x) (c • y)) q₁ ∧
      Compatible (rotation q x y) (rotation r (c • x) (c • y)) q₂ ∧
      ∀ z : V, κ q v z =
        p₁ ∘ₗ κ r w z ∘ₗ q₁ + p₂ ∘ₗ κ r w z ∘ₗ q₂ :=
  two_maps h.forward.tgt hw (h.forward.compares h.backward h.left h.right h.pos hv hw)
    h.forward.expansion ht hx hy hxy

end

end TruthMines.ElevenTwist
