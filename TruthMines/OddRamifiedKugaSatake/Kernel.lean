module

public import TruthMines.OddRamifiedKugaSatake.Coordinates
public import TruthMines.OddRamifiedKugaSatake.EvenMap

/-!
# The actual local even algebras and the anisotropic kernel

The source is the transfer of the ternary form over the quadratic
algebra. Its underlying four-dimensional summand becomes a quaternion
norm form locally. We also descend anisotropy to the rational space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

variable {p : ℕ} [Fact p.Prime]

/-- Both simple factors of the even algebra of the actual transfer. -/
theorem local_factors (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]} (hu : ‖u‖ = (p : ℝ)) :
    Nonempty (CliffordAlgebra.even (transfer u) ≃ₐ[ℚ_[p]]
      Spin.Block (2 * (1 + u)) × Spin.Block (2 * (1 + u))) ∧
    (∀ x : Spin.D (2 * (1 + u)), x ≠ 0 → IsUnit x) := by
  obtain ⟨⟨e⟩, hd⟩ := Spin.ramification hp hu
  have h₁ := right_ne_zero_of_mul (Spin.splitting_parameter hp hu).1
  exact ⟨⟨(Spin.evenEquiv (diagonalize u h₁)).trans e⟩, hd⟩

/-- The four-dimensional summand complementary to the first hyperbolic plane. -/
def residual {K : Type*} [Field K] (u x y z w : K) :=
  x ^ 2 - 2 * y ^ 2 - 2 * (1 + u) * z ^ 2 + (-2 * Spin.disc u / (1 + u)) * w ^ 2

theorem local_anisotropic (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]}
    (hu : ‖u‖ = (p : ℝ)) (x y z w : ℚ_[p]) (h : residual u x y z w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨_, t, ht, eq⟩ := Spin.splitting_parameter hp hu
  rw [residual, ← eq] at h
  obtain ⟨hx, hy, hz, hw⟩ := Local.anisotropic hp (Local.norm_parameter hp hu)
    x y z (t * w) (by linear_combination h)
  exact ⟨hx, hy, hz, (mul_eq_zero.mp hw).resolve_left ht⟩

theorem rat_anisotropic (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ}
    (hu : ‖(u : ℚ_[p])‖ = (p : ℝ)) (x y z w : ℚ) (h : residual u x y z w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have he : residual (u : ℚ_[p]) x y z w = 0 := by
    unfold residual Spin.disc at h ⊢
    exact_mod_cast h
  simpa using local_anisotropic hp hu x y z w he

theorem isotropic_coordinates (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ}
    (hu : ‖(u : ℚ_[p])‖ = (p : ℝ)) (v : Fin 3 → E ℚ) (h : transfer u v = 0)
    (h₀ : (v 0).re * (v 0).im = 0) : v 1 = 0 ∧ v 2 = 0 := by
  have hn : 1 + u ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (Spin.splitting_parameter hp hu).1
  rw [← (diagonalize u hn).map_app] at h
  change Spin.source u (basisChange u v) = 0 at h
  rw [Spin.source, Spin.six_apply] at h
  simp [basisChange] at h
  have he : residual u (2 * (v 1).im) ((v 1).re - 2 * (v 1).im)
      ((v 2).re + (1 + 2 * u) / (1 + u) * (v 2).im) (v 2).im = 0 := by
    unfold residual
    linear_combination h - 8 * h₀
  obtain ⟨ha, hb, hc, hd⟩ := rat_anisotropic hp hu _ _ _ _ he
  have ha' := (mul_eq_zero.mp ha).resolve_left (by norm_num)
  rw [ha', mul_zero, sub_zero] at hb
  rw [hd, mul_zero, add_zero] at hc
  exact ⟨QuadraticAlgebra.ext hb ha', QuadraticAlgebra.ext hc hd⟩

end RM

end TruthMines.OddRamifiedKugaSatake
