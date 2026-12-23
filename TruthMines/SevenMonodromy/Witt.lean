module

public import TruthMines.SevenMonodromy.Partner
public import TruthMines.SevenMonodromy.LocalTwists

/-!
# The rational embedding condition distinguishes the two sides

In the twisted normal form, the four middle coordinates are anisotropic
at seven. Each of the two isotropic directions in the outside coordinates
would then have to map into the same totally isotropic three-space in the
partner lattice. This is impossible even after rescaling.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


namespace Witt

variable {K : Type} [Field K] [CharZero K]

theorem anisotropic (φ : K →+* ℚ_[7]) (x y z w : K)
    (h : x^2 - 3*y^2 - 7*z^2 - 7*w^2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨t, ht, e⟩ := Spin.parameter
  have hh := congrArg φ h
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at hh
  have norm : (φ x)^2 - 3*(φ y)^2 = 7*((φ z)^2 - 3*(t * φ w)^2) := by
    linear_combination hh + (φ w)^2 * e
  obtain ⟨hx,hy,hz,hw⟩ := Local.anisotropic Spin.nonresidue
    (by simpa using Spin.norm_seven : ‖(7 : ℚ_[7])‖ = (7 : ℝ)⁻¹) _ _ _ _ norm
  exact ⟨(map_eq_zero_iff φ φ.injective).mp hx, (map_eq_zero_iff φ φ.injective).mp hy,
    (map_eq_zero_iff φ φ.injective).mp hz,
    (map_eq_zero_iff φ φ.injective).mp ((mul_eq_zero.mp hw).resolve_left ht)⟩

omit [CharZero K] in
theorem diagonal_apply (x : Fin 6 → K) :
    form K splitDiag x = x 0 ^ 2 + x 1 ^ 2 - 3*x 2 ^ 2 - 7*x 3 ^ 2 - 7*x 4 ^ 2 - x 5 ^ 2 := by
  rw [splitDiag, form_diagonal]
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

theorem force_line (φ : K →+* ℚ_[7]) {x : Fin 6 → K} (hx : x ≠ 0)
    (h : form K splitDiag x = 0) (h' : x 0 ^ 2 = x 5 ^ 2) :
    x 0 ≠ 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 := by
  rw [diagonal_apply] at h
  obtain ⟨ha,hb,hc,hd⟩ := anisotropic φ (x 1) (x 2) (x 3) (x 4) (by linear_combination h - h')
  refine ⟨fun h₀ => hx ?_, ha, hb, hc, hd⟩
  have h₅ : x 5 = 0 := by simpa [h₀] using h'.symm
  funext i
  fin_cases i <;> assumption

/-- The kernel of four linear forms cannot be totally isotropic. -/
theorem no_plane (φ : K →+* ℚ_[7]) (f : (Fin 6 → K) →ₗ[K] (Fin 4 → K))
    (hz : ∀ x, f x = 0 → form K splitDiag x = 0) : False := by
  obtain ⟨x,hx,px,ex⟩ := find_vector f 1
  obtain ⟨y,hy,py,ey⟩ := find_vector f (-1)
  obtain ⟨x₀,x₁,x₂,x₃,x₄⟩ := force_line φ hx (hz x px) (by rw [ex]; ring)
  obtain ⟨y₀,y₁,y₂,y₃,y₄⟩ := force_line φ hy (hz y py) (by rw [ey]; ring)
  have hh := hz (x+y) (by rw [map_add, px, py, add_zero])
  rw [diagonal_apply] at hh
  simp only [Pi.add_apply, x₁,x₂,x₃,x₄,y₁,y₂,y₃,y₄,ex,ey] at hh
  apply mul_ne_zero (mul_ne_zero (by norm_num : (4 : K) ≠ 0) x₀) y₀
  linear_combination hh

/-- There is no map scaling the form by a nonzero factor. Injectivity
is not needed in the hypothesis. -/
theorem no_map (φ : K →+* ℚ_[7]) (f : (Fin 6 → K) →ₗ[K] (Fin 7 → K)) (c : K) (hc : c ≠ 0)
    (h : ∀ x, form K small (f x) = c * form K splitDiag x) : False := by
  let g : (Fin 7 → K) →ₗ[K] (Fin 4 → K) :=
    { toFun := fun x => ![x 0, x 2, x 4, x 6]
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro r x; funext i; fin_cases i <;> rfl }
  apply no_plane φ (g.comp f)
  intro x hx
  have h₀ : f x 0 = 0 := congrFun hx 0
  have h₂ : f x 2 = 0 := congrFun hx 1
  have h₄ : f x 4 = 0 := congrFun hx 2
  have h₆ : f x 6 = 0 := congrFun hx 3
  have he : form K small (f x) = 0 := by simp [small_apply,h₀,h₂,h₄,h₆]
  exact (mul_eq_zero.mp ((h x).symm.trans he)).resolve_left hc

theorem obstruction {q : Sq 6} (φ : K →+* ℚ_[7])
    (e : Nonempty ((form K splitDiag).IsometryEquiv (form K q))) :
    ¬ ∃ (f : (Fin 6 → K) →ₗ[K] (Fin 7 → K)) (c : K), c ≠ 0 ∧
      ∀ x, form K small (f x) = c * form K q x := by
  obtain ⟨i⟩ := e
  rintro ⟨f,c,hc,h⟩
  apply no_map φ (f.comp i.toLinearEquiv.toLinearMap) c hc
  intro x
  change form K small (f (i x)) = _
  rw [h, i.map_app]

end Witt

end TruthMines.SevenMonodromy
