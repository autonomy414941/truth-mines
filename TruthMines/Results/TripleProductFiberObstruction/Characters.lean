/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.TatePhase

/-!
# The Tate multipliers on a product fiber of the ordered inducing torus

Even the wildest base character is trivial on the selected fifth root
in the extension after pullback by the norm. Thus the ramified Tate
calculation applies to every test. The powers from the two planes combine
to a power of the product, in both orientations.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness

public theorem ramified (D : InducingData) (dual : Bool) (χ : BaseChar) :
    (twisted D dual χ).IsRamified := by
  have hu : D.unit ∈ teichmullerSubgroup D.E := ⟨5,by decide,D.unit_fifth⟩
  refine ⟨D.unit,norm_mem_teichmullerSubgroup D.E hu,?_⟩
  let h : ground ≤ D.E := bot_le
  change (if dual then D.θ⁻¹ else D.θ).toHom D.unit *
    (χ.normPullback h).toHom D.unit ≠ 1
  rw [SmoothChar.normPullback_toHom_apply, norm_unit, map_one, mul_one]
  have hn : D.θ.toHom D.unit ≠ 1 := by
    intro h1
    exact D.primitive.ne_one (by decide) (congrArg Units.val h1)
  cases dual with
  | false => exact hn
  | true => exact inv_ne_one.mpr hn

public lemma gamma_prod (D : InducingData) (dual : Bool) (χ : BaseChar) (s : ℂ) :
    ∃ (n : ℕ) (C : ℂ), ∀ z : Twists, gamma D z dual χ s =
      C * (↑((if dual then (z 0 * z 1)⁻¹ else z 0 * z 1)^2) : ℂ)^n := by
  let h : ground ≤ D.E := bot_le
  let ψ := traceAddChar h D.ψ
  have hψ := isLevelOneChar_traceAddChar h (is_tame D) D.level
  obtain ⟨n,hn⟩ := tate_phase D.E hψ (ramified D dual χ)
  refine ⟨n,(tameLanglandsLambda h D.ψ * tateGamma D.E ψ s (twisted D dual χ))^2,?_⟩
  intro z
  unfold gamma planeGamma inducingLine
  dsimp only
  rw [norm_twist D, norm_twist D, hn, hn]
  unfold ψ
  cases dual <;> simp only [Bool.false_eq_true, ↓reduceIte, Circle.coe_pow, Circle.coe_inv,
    Circle.coe_mul, mul_pow, mul_inv_rev] <;> ring

public theorem gamma_fiber (D : InducingData) {z w : Twists}
    (h : z 0 * z 1 = w 0 * w 1) (dual : Bool) (χ : BaseChar) (s : ℂ) :
    gamma D z dual χ s = gamma D w dual χ s := by
  obtain ⟨n,C,hγ⟩ := gamma_prod D dual χ s
  rw [hγ, hγ, h]

public theorem hankel_fiber (D : InducingData) {z w : Twists}
    (h : z 0 * z 1 = w 0 * w 1) (ν₁ ν₂ ξ : BaseChar) :
    hankelMultiplier D z ν₁ ν₂ ξ = hankelMultiplier D w ν₁ ν₂ ξ := by
  unfold hankelMultiplier
  rw [gamma_fiber D h, gamma_fiber D h, gamma_fiber D h]

private lemma det_plane (ζ : Fifth) (x : Circle) (g : Tame) :
    LinearMap.det (plane ζ x g) =
      ((x : ℂ) ^ degree g)^2 * LinearMap.det (dihedral ζ g.val.1) := by
  change LinearMap.det ((x : ℂ) ^ degree g • dihedral ζ g.val.1) = _
  have hd : Module.finrank ℂ Plane = 2 := by
    unfold Plane
    rw [Module.finrank_prod, Module.finrank_self]
  rw [LinearMap.det_smul, hd]

private lemma det_first (ζ : Fifth) (z : Twists) (g : Tame) :
    LinearMap.det ((first ζ z).ρ g) =
      (((z 0 * z 1 : Circle) : ℂ) ^ degree g)^2 *
        LinearMap.det (dihedral ζ g.val.1)^2 := by
  have h := LinearMap.det_pi (fun i : Fin 2 => plane ζ (z i) g)
  rw [Fin.prod_univ_two, det_plane, det_plane] at h
  rw [Circle.coe_mul, mul_zpow]
  exact h.trans (by ring)

public theorem determinant_fiber (ζ : Fifth) {z w : Twists}
    (h : z 0 * z 1 = w 0 * w 1) :
    (fun g => LinearMap.det ((first ζ z).ρ g)) =
      fun g => LinearMap.det ((first ζ w).ρ g) := by
  funext g
  rw [det_first, det_first, h]

public theorem inducing_mul (x r : Circle) : inducing x r 0 * inducing x r 1 = r := by
  change x * (r / x) = r
  rw [mul_div_cancel]

end TruthMines.Results.TripleProductFiberObstruction
