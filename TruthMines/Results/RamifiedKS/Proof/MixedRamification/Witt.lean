module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Ramification

/-!
# The Witt index at the two obstructing primes

Two independent isotropic directions in the kernel of four linear
functionals would have to form the two lines of a single hyperbolic
plane. They cannot be mutually orthogonal.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Witt

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem diagonal_apply (b c : ℤ) (x : Fin 6 → K) :
    form K (normal b c) x =
      x 0 ^ 2 + x 1 ^ 2 - 2*x 2 ^ 2 - (b:K)*x 3 ^ 2 + (c:K)*x 4 ^ 2 - x 5 ^ 2 := by
  rw [normal, form_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

omit [CharZero K] in
theorem find_vector (f : (Fin 6 → K) →ₗ[K] (Fin 4 → K)) (a : K) :
    ∃ x, x ≠ 0 ∧ f x = 0 ∧ x 5 = a * x 0 := by
  let g : (Fin 6 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := fun x => ![f x 0, f x 1, f x 2, f x 3, x 5 - a * x 0]
      map_add' := by intro x y; funext i; fin_cases i <;> simp; ring
      map_smul' := by intro r x; funext i; fin_cases i <;> simp; ring }
  have hk : g.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_pi, Fintype.card_fin]
    decide)
  rw [Ne, LinearMap.ker_eq_bot'] at hk
  push Not at hk
  obtain ⟨x,hx,hne⟩ := hk
  refine ⟨x, hne, ?_, sub_eq_zero.mp (congrFun hx 4)⟩
  funext i
  fin_cases i
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hx 2
  · exact congrFun hx 3

variable {b c : ℤ}

def AnisotropicMiddle (K : Type) [Field K] (b c : ℤ) : Prop :=
  ∀ x y z w : K, x^2 - 2*y^2 - (b:K)*z^2 + (c:K)*w^2 = 0 →
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0

theorem middle {p : ℕ} [Fact p.Prime] (h₂ : ¬ IsSquare (2 : ZMod p))
    (hb : ‖(b : ℚ_[p])‖ = (p : ℝ)⁻¹) {t : ℚ_[p]} (ht : t ≠ 0)
    (e : 2 * (b : ℚ_[p]) * t^2 = (c : ℚ_[p])) : AnisotropicMiddle ℚ_[p] b c := by
  intro x y z w h
  have he : x^2 - 2*y^2 = (b:ℚ_[p])*(z^2 - 2*(t*w)^2) := by
    linear_combination h + w^2 * e
  obtain ⟨hx,hy,hz,hw⟩ := Local.anisotropic h₂ hb _ _ _ _ he
  exact ⟨hx, hy, hz, (mul_eq_zero.mp hw).resolve_left ht⟩

theorem middle_source : AnisotropicMiddle ℚ_[3] 6 (-60) := by
  obtain ⟨t,e⟩ := Local.minus_five
  have ht : t ≠ 0 := by intro h; rw [h] at e; norm_num at e
  refine middle Local.residue_three (by simpa using Local.norm_six) ht ?_
  rw [e]
  norm_num

theorem middle_twist : AnisotropicMiddle ℚ_[5] 5 (-10) := by
  obtain ⟨t,e⟩ := Local.minus_one
  have ht : t ≠ 0 := by intro h; rw [h] at e; norm_num at e
  refine middle Local.residue_five (by simpa using Local.norm_five) ht ?_
  rw [e]
  norm_num

omit [CharZero K] in
theorem force_line (ha : AnisotropicMiddle K b c) {x : Fin 6 → K} (hx : x ≠ 0)
    (h : form K (normal b c) x = 0) (h' : x 0 ^ 2 = x 5 ^ 2) :
    x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
  rw [diagonal_apply] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ha (x 1) (x 2) (x 3) (x 4) (by linear_combination h - h')
  refine ⟨fun h₀ => hx ?_, h₁, h₂, h₃, h₄⟩
  have h₅ : x 5 = 0 := by simpa [h₀] using h'.symm
  funext i
  fin_cases i <;> assumption

/-- The kernel of four linear forms cannot be totally isotropic. -/
theorem no_plane (ha : AnisotropicMiddle K b c) (f : (Fin 6 → K) →ₗ[K] (Fin 4 → K))
    (hz : ∀ x, f x = 0 → form K (normal b c) x = 0) : False := by
  obtain ⟨x,hx,px,ex⟩ := find_vector f 1
  obtain ⟨y,hy,py,ey⟩ := find_vector f (-1)
  obtain ⟨x₀,x₁,x₂,x₃,x₄⟩ := force_line ha hx (hz x px) (by rw [ex]; ring)
  obtain ⟨y₀,y₁,y₂,y₃,y₄⟩ := force_line ha hy (hz y py) (by rw [ey]; ring)
  have hh := hz (x+y) (by rw [map_add, px, py, add_zero])
  rw [diagonal_apply] at hh
  simp only [Pi.add_apply, x₁,x₂,x₃,x₄,y₁,y₂,y₃,y₄,ex,ey] at hh
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) x₀) y₀
  linear_combination hh

end Witt

end

end TruthMines.MixedRamification
