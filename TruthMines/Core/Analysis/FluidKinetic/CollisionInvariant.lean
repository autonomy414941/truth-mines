module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TruthMines.Core.Analysis.FluidKinetic.CollisionMap

/-!
# Collision invariants

A collision invariant is a function `φ` of the velocity whose sum over the two particles is unchanged
by every elastic collision. In dimension at least two the continuous collision invariants are exactly
the combinations of mass, momentum and energy:

`φ v = a + ⟨b, v⟩ + c ‖v‖²`.

The proof first shows that `φ - φ 0` is additive on orthogonal pairs. Its even part then depends only
on the norm, through an additive function of `‖v‖²`, and its odd part is additive.

## References

* T. H. Gronwall, *A functional equation in the kinetic theory of gases*, Ann. of Math. 17 (1915).
* C. Cercignani, *The Boltzmann Equation and Its Applications*, Section II.6.
* J. Rätz, *On orthogonally additive mappings*, Aequationes Math. 28 (1985).
-/

@[expose] public section

noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Core.Analysis.FluidKinetic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function of the velocity whose sum over both particles is preserved by every collision. -/
def IsCollisionInvariant (φ : E → ℝ) : Prop :=
  ∀ ω : E, ‖ω‖ = 1 → ∀ p : E × E,
    φ (collide ω p).1 + φ (collide ω p).2 = φ p.1 + φ p.2

/-- Mass, momentum and energy are collision invariants. -/
theorem isCollisionInvariant_affine_add_norm_sq (a : ℝ) (b : E) (c : ℝ) :
    IsCollisionInvariant fun v : E => a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := by
  intro ω hω p
  have h1 := congrArg (fun z => ⟪b, z⟫) (collide_fst_add_snd ω p)
  have h2 := norm_sq_collide hω p
  simp only [inner_add_right] at h1
  linear_combination h1 + c * h2

/-- A continuous function on the line that is additive on nonnegative reals is linear there. -/
theorem eq_mul_of_add_of_nonneg {h : ℝ → ℝ} (hc : Continuous h)
    (hadd : ∀ s t, 0 ≤ s → 0 ≤ t → h (s + t) = h s + h t) {s : ℝ} (hs : 0 ≤ s) :
    h s = s * h 1 := by
  have h0 : h 0 = 0 := by simpa using hadd 0 0 le_rfl le_rfl
  let H : ℝ →+ ℝ :=
    { toFun := fun s => h (max s 0) - h (max (-s) 0)
      map_zero' := by simp
      map_add' := fun s t => by
        have key : max (s + t) 0 + (max (-s) 0 + max (-t) 0) =
            max (-(s + t)) 0 + (max s 0 + max t 0) := by
          have e : ∀ r : ℝ, max r 0 = max (-r) 0 + r := fun r => by
            rcases le_total 0 r with hr | hr
            · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
            · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
          rw [e (s + t), e s, e t]
          ring
        have hk := congrArg h key
        rw [hadd _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
          hadd _ _ (le_max_right _ _) (le_max_right _ _),
          hadd _ _ (le_max_right _ _) (add_nonneg (le_max_right _ _) (le_max_right _ _)),
          hadd _ _ (le_max_right _ _) (le_max_right _ _)] at hk
        linarith }
  have hH : Continuous H := by
    change Continuous fun s => h (max s 0) - h (max (-s) 0)
    fun_prop
  have hval : ∀ r : ℝ, 0 ≤ r → H r = h r := fun r hr => by
    change h (max r 0) - h (max (-r) 0) = h r
    rw [max_eq_left hr, max_eq_right (by linarith), h0, sub_zero]
  have := map_real_smul H hH s 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, hval s hs, hval 1 zero_le_one] at this
  exact this

/-- In dimension at least two every vector has a unit vector orthogonal to it. -/
theorem exists_unit_inner_eq_zero [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E) (x : E) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪x, w⟫ = 0 := by
  have h1 : finrank ℝ (ℝ ∙ x) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({x} : Set E)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  have : Nontrivial (ℝ ∙ x)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ x)ᗮ)
  have hw' : (w : E) ≠ 0 := fun h => hw (Subtype.ext h)
  refine ⟨‖(w : E)‖⁻¹ • (w : E), norm_smul_inv_norm hw', ?_⟩
  rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2, mul_zero]

/-! ### Orthogonally additive functions -/

section Orthogonal

variable [FiniteDimensional ℝ E] {ψ : E → ℝ}

/-- A continuous even orthogonally additive function is a multiple of the squared norm. -/
theorem exists_eq_mul_norm_sq_of_even (hd : 2 ≤ finrank ℝ E) (hc : Continuous ψ)
    (hadd : ∀ x y : E, ⟪x, y⟫ = 0 → ψ (x + y) = ψ x + ψ y) (heven : ∀ x, ψ (-x) = ψ x) :
    ∃ c : ℝ, ∀ x, ψ x = c * ‖x‖ ^ 2 := by
  have hnorm : ∀ x y : E, ‖x‖ = ‖y‖ → ψ x = ψ y := by
    intro x y hxy
    have horth : ⟪(1 / 2 : ℝ) • (x + y), (1 / 2 : ℝ) • (x - y)⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right,
        (real_inner_add_sub_eq_zero_iff x y).2 hxy]
      ring
    have h1 := hadd _ _ horth
    have h2 := hadd ((1 / 2 : ℝ) • (x + y)) (-((1 / 2 : ℝ) • (x - y)))
      (by rw [inner_neg_right, horth, neg_zero])
    rw [heven] at h2
    have e1 : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by module
    have e2 : (1 / 2 : ℝ) • (x + y) + -((1 / 2 : ℝ) • (x - y)) = y := by module
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
  obtain ⟨u, hu, -⟩ := exists_unit_inner_eq_zero hd 0
  obtain ⟨w, hw, huw⟩ := exists_unit_inner_eq_zero hd u
  have hlin := fun s (hs : 0 ≤ s) => eq_mul_of_add_of_nonneg (h := fun s => ψ (√s • u))
    (by fun_prop) (fun s t hs ht => by
      have h1 := hadd (√s • u) (√t • w)
        (by rw [real_inner_smul_left, real_inner_smul_right, huw]; ring)
      have h2 : ψ (√t • w) = ψ (√t • u) := hnorm _ _ (by rw [norm_smul, norm_smul, hu, hw])
      have h3 : ψ (√(s + t) • u) = ψ (√s • u + √t • w) := by
        refine hnorm _ _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
        rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, hu, hw, real_inner_smul_left,
          real_inner_smul_right, huw]
        simp [Real.sq_sqrt, hs, ht, add_nonneg hs ht]
      simp only [h3, h1, h2]) hs
  refine ⟨ψ (√1 • u), fun x => ?_⟩
  have hx := hlin (‖x‖ ^ 2) (sq_nonneg _)
  rw [mul_comm, ← hx]
  exact hnorm _ _ (by rw [norm_smul, hu, Real.sqrt_sq (norm_nonneg _)]; simp)

/-- A continuous odd orthogonally additive function is a linear functional. -/
theorem exists_eq_inner_of_odd (hd : 2 ≤ finrank ℝ E) (hc : Continuous ψ)
    (hadd : ∀ x y : E, ⟪x, y⟫ = 0 → ψ (x + y) = ψ x + ψ y) (hodd : ∀ x, ψ (-x) = -ψ x) :
    ∃ b : E, ∀ x, ψ x = ⟪b, x⟫ := by
  have hray : ∀ (x : E) (s t : ℝ), 0 ≤ s → 0 ≤ t → ψ ((s + t) • x) = ψ (s • x) + ψ (t • x) := by
    intro x s t hs ht
    obtain ⟨w, hw, hxw⟩ := exists_unit_inner_eq_zero hd x
    set u : E := (√(s * t) * ‖x‖) • w with hu
    have hxu : ⟪x, u⟫ = 0 := by rw [hu, real_inner_smul_right, hxw, mul_zero]
    have hux : ⟪u, x⟫ = 0 := by rw [real_inner_comm, hxu]
    have huu : ⟪u, u⟫ = s * t * ‖x‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hu, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs,
        mul_pow, Real.sq_sqrt (mul_nonneg hs ht)]
    have h1 := hadd (s • x + u) (t • x + -u) (by
      simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left,
        real_inner_smul_right, hxu, hux, huu, real_inner_self_eq_norm_sq]
      ring)
    have h2 := hadd (s • x) u (by rw [real_inner_smul_left, hxu, mul_zero])
    have h3 := hadd (t • x) (-u) (by
      rw [real_inner_smul_left, inner_neg_right, hxu, neg_zero, mul_zero])
    have e : s • x + u + (t • x + -u) = (s + t) • x := by module
    rw [e, h2, h3, hodd] at h1
    linarith
  have hsmul : ∀ (s : ℝ) (x : E), ψ (s • x) = s * ψ x := by
    intro s x
    have hnn : ∀ r : ℝ, 0 ≤ r → ψ (r • x) = r * ψ x := fun r hr => by
      simpa using eq_mul_of_add_of_nonneg (h := fun r => ψ (r • x)) (by fun_prop)
        (fun a b ha hb => hray x a b ha hb) hr
    rcases le_total 0 s with hs | hs
    · exact hnn s hs
    · have h := hnn (-s) (by linarith)
      rw [neg_smul, hodd] at h
      linarith
  have hall : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · have h0 : ψ 0 = 0 := by simpa using hsmul 0 0
      simp [h0]
    have hxx : ⟪x, x⟫ ≠ 0 := inner_self_ne_zero.2 hx
    set α : ℝ := ⟪x, y⟫ / ⟪x, x⟫ with hα
    have horth : ⟪x, y - α • x⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hα, div_mul_cancel₀ _ hxx, sub_self]
    have h1 := hadd ((1 + α) • x) (y - α • x) (by rw [real_inner_smul_left, horth, mul_zero])
    have h2 := hadd (α • x) (y - α • x) (by rw [real_inner_smul_left, horth, mul_zero])
    have e1 : (1 + α) • x + (y - α • x) = x + y := by module
    have e2 : α • x + (y - α • x) = y := by module
    rw [e1, hsmul] at h1
    rw [e2, hsmul] at h2
    rw [h1, h2]
    ring
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := ψ
      map_add' := hall
      map_smul' := fun s x => by simp [hsmul] }
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap L), fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

end Orthogonal

/-- A collision invariant is additive on orthogonal pairs, up to its value at zero: a particle at
rest hit by one with velocity `x + y` can leave with velocity `y`. -/
theorem IsCollisionInvariant.add_of_inner_eq_zero {φ : E → ℝ} (hφ : IsCollisionInvariant φ)
    {x y : E} (hxy : ⟪x, y⟫ = 0) : φ (x + y) + φ 0 = φ x + φ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hin : ⟪x + y - 0, ‖y‖⁻¹ • y⟫ • (‖y‖⁻¹ • y) = y := by
    rw [sub_zero, real_inner_smul_right, inner_add_left, hxy, zero_add,
      real_inner_self_eq_norm_sq, smul_smul]
    have : ‖y‖⁻¹ * ‖y‖ ^ 2 * ‖y‖⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  have h := hφ (‖y‖⁻¹ • y) (norm_smul_inv_norm hy) (x + y, 0)
  simp only [collide_fst, collide_snd, hin, add_sub_cancel_right, zero_add] at h
  exact h.symm

/-- **Boltzmann–Gronwall theorem.** In dimension at least two, the continuous collision invariants
are exactly the combinations of mass, momentum and kinetic energy. -/
theorem isCollisionInvariant_iff [FiniteDimensional ℝ E] (hd : 2 ≤ finrank ℝ E) {φ : E → ℝ} (hc : Continuous φ) :
    IsCollisionInvariant φ ↔
      ∃ (a : ℝ) (b : E) (c : ℝ), ∀ v, φ v = a + ⟪b, v⟫ + c * ‖v‖ ^ 2 := by
  constructor
  · intro hφ
    have hadd : ∀ x y : E, ⟪x, y⟫ = 0 → φ (x + y) = φ x + φ y - φ 0 := fun x y hxy => by
      linarith [hφ.add_of_inner_eq_zero hxy]
    have hneg : ∀ x y : E, ⟪x, y⟫ = 0 → φ (-(x + y)) = φ (-x) + φ (-y) - φ 0 := fun x y hxy => by
      rw [neg_add]
      exact hadd _ _ (by rw [inner_neg_left, inner_neg_right, hxy, neg_zero, neg_zero])
    obtain ⟨c, hcφ⟩ := exists_eq_mul_norm_sq_of_even (ψ := fun x => (φ x + φ (-x)) / 2 - φ 0) hd
      (by fun_prop) (fun x y hxy => by simp only [hadd x y hxy, hneg x y hxy]; ring)
      (fun x => by simp only [neg_neg]; ring)
    obtain ⟨b, hbφ⟩ := exists_eq_inner_of_odd (ψ := fun x => (φ x - φ (-x)) / 2) hd
      (by fun_prop) (fun x y hxy => by simp only [hadd x y hxy, hneg x y hxy]; ring)
      (fun x => by simp only [neg_neg]; ring)
    refine ⟨φ 0, b, c, fun v => ?_⟩
    rw [← hcφ v, ← hbφ v]
    ring
  · rintro ⟨a, b, c, h⟩
    rw [funext h]
    exact isCollisionInvariant_affine_add_norm_sq a b c

end TruthMines.Core.Analysis.FluidKinetic
