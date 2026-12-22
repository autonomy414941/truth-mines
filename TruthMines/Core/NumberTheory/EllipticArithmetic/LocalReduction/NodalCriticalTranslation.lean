module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import TruthMines.Core.NumberTheory.Arith.Local.Adic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lifting the critical point of nodal Weierstrass reduction

An integral translation of a nodal reduction to the origin lifts to an
exact critical-point translation; the curve need not have a rational
point at that critical point. The translation has unit scale and works
in every residue characteristic.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open IsLocalRing Polynomial WeierstrassCurve
open TruthMines.Core.NumberTheory.Arith.Local

variable {R : Type*} [CommRing R] [HenselianLocalRing R]

private theorem exists_quadratic_root_mem_maximal {a b c : R}
    (hb : IsUnit b) (hc : residue R c = 0) :
    ∃ x : R, residue R x = 0 ∧ a * x ^ 2 + b * x + c = 0 := by
  let f : R[X] := X ^ 2 + (C (-b) * X + C (a * c))
  have hm : f.Monic := by
    dsimp only [f]
    apply monic_X_pow_add
    compute_degree!
  have hr : aeval (residue R b) f = 0 := by
    change f.eval₂ (residue R) (residue R b) = 0
    simp [f, hc, pow_two]
  have hd : f.derivative.eval₂ (residue R) (residue R b) = residue R b := by
    simp [f, derivative_pow, map_ofNat]
    ring
  have hb' : residue R b ≠ 0 := (residue_ne_zero_iff_isUnit b).mpr hb
  have hder : aeval (residue R b) f.derivative ≠ 0 := by
    change f.derivative.eval₂ (residue R) (residue R b) ≠ 0
    rwa [hd]
  obtain ⟨z, hz, hzr⟩ := exists_simple_lift hm (residue R b) hr hder
  obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit z).mp (hzr.trans_ne hb')
  let x : R := -(c * (↑u⁻¹ : R))
  have hx : x * (u : R) = -c := by simp [x, mul_assoc]
  have he : (u : R)^2 - b * (u : R) + a * c = 0 := by
    rw [hu]
    simpa [f, neg_mul, sub_eq_add_neg, add_assoc] using hz
  have hprod : (u : R) * ((u : R) - b - a * x) = 0 := by
    linear_combination he - a * hx
  have hlinear := u.mul_right_eq_zero.mp hprod
  refine ⟨x, by simp [x, hc], ?_⟩
  linear_combination hx - x * hlinear

omit [HenselianLocalRing R] in
private theorem critical_translation_eq_zero (W : WeierstrassCurve R) {r t : R}
    (hY : 2 * t + W.a₁ * r + W.a₃ = 0)
    (hX : 3 * r ^ 2 + 2 * W.a₂ * r + W.a₄ - W.a₁ * t = 0) :
    let T : VariableChange R := ⟨1, r, 0, t⟩
    (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 := by
  dsimp only
  constructor
  · simp only [variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul]
    linear_combination hY
  · simp only [variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul,
      zero_mul, mul_zero, sub_zero, add_zero]
    linear_combination hX

/- If the origin of the reduction is a node and its derivatives vanish,
a translation reducing to the identity moves an actual critical point
to the origin: both linear coefficients of the shifted equation vanish.
No restriction on the residue characteristic is needed. -/
private theorem exists_nodalCriticalTranslation (W : WeierstrassCurve R)
    (h₃ : residue R W.a₃ = 0) (h₄ : residue R W.a₄ = 0) (hb₂ : IsUnit W.b₂) :
    ∃ r t : R, residue R r = 0 ∧ residue R t = 0 ∧
      let T : VariableChange R := ⟨1, r, 0, t⟩
      (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 := by
  by_cases htwo : IsUnit (2 : R)
  · have hb₄ : residue R W.b₄ = 0 := by simp [WeierstrassCurve.b₄, h₃, h₄]
    obtain ⟨r, hrr, hr⟩ := exists_quadratic_root_mem_maximal (a := 6) hb₂ hb₄
    obtain ⟨u, hu⟩ := htwo
    let t : R := -((W.a₁ * r + W.a₃) * (↑u⁻¹ : R))
    have ht : t * (2 : R) = -(W.a₁ * r + W.a₃) := by
      rw [← hu]
      simp [t, mul_assoc]
    have hY : 2 * t + W.a₁ * r + W.a₃ = 0 := by linear_combination ht
    have hX2 : 2 * (3 * r ^ 2 + 2 * W.a₂ * r + W.a₄ - W.a₁ * t) = 0 := by
      unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ at hr
      linear_combination hr - W.a₁ * hY
    have hX := ((show IsUnit (2 : R) from ⟨u, hu⟩).mul_right_eq_zero).mp hX2
    exact ⟨r, t, hrr, by simp [t, hrr, h₃], critical_translation_eq_zero W hY hX⟩
  · have h2res : residue R (2 : R) = 0 := by
      by_contra h
      exact htwo ((residue_ne_zero_iff_isUnit (2 : R)).mp h)
    have h4res : residue R (4 : R) = 0 := by
      rw [show (4 : R) = 2 * 2 by ring, map_mul, h2res, zero_mul]
    have ha₁ : IsUnit W.a₁ := by
      apply (residue_ne_zero_iff_isUnit W.a₁).mp
      intro ha
      have hb := (residue_ne_zero_iff_isUnit W.b₂).mpr hb₂
      apply hb
      simp only [WeierstrassCurve.b₂, map_add, map_pow, map_mul, ha, h4res,
        zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
    let b := 12 * W.a₃ - W.a₁ * W.b₂
    let c := 3 * W.a₃ ^ 2 - 2 * W.a₂ * W.a₁ * W.a₃ + W.a₄ * W.a₁ ^ 2
    have hb : IsUnit b := by
      apply (residue_ne_zero_iff_isUnit b).mp
      simp [b, h₃, (residue_ne_zero_iff_isUnit W.a₁).mpr ha₁,
        (residue_ne_zero_iff_isUnit W.b₂).mpr hb₂]
    have hc : residue R c = 0 := by simp [c, h₃, h₄]
    obtain ⟨t, htr, ht⟩ := exists_quadratic_root_mem_maximal (a := 12) hb hc
    obtain ⟨u, hu⟩ := ha₁
    let r : R := -((2 * t + W.a₃) * (↑u⁻¹ : R))
    have hr : W.a₁ * r = -(2 * t + W.a₃) := by
      rw [← hu, mul_comm]
      simp [r, mul_assoc]
    have hY : 2 * t + W.a₁ * r + W.a₃ = 0 := by linear_combination hr
    have hX2 : W.a₁ ^ 2 * (3 * r ^ 2 + 2 * W.a₂ * r + W.a₄ - W.a₁ * t) = 0 := by
      calc
        _ = 3 * (W.a₁ * r) ^ 2 + 2 * W.a₂ * W.a₁ * (W.a₁ * r) +
            W.a₄ * W.a₁ ^ 2 - W.a₁ ^ 3 * t := by ring
        _ = 0 := by
          rw [hr]
          dsimp [b, c, WeierstrassCurve.b₂] at ht
          linear_combination ht
    have ha₁' : IsUnit W.a₁ := ⟨u, hu⟩
    have hX := ((ha₁'.pow 2).mul_right_eq_zero).mp hX2
    exact ⟨r, t, by simp [r, htr, h₃], htr, critical_translation_eq_zero W hY hX⟩

private theorem translate_at_singular_origin (W : WeierstrassCurve R) (x y : R)
    (he : (W.map (residue R)).toAffine.Equation (residue R x) (residue R y))
    (hs : ¬ (W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y))
    (hc : IsUnit W.c₄) :
    let T : VariableChange R := ⟨1,x,0,y⟩
    residue R (T • W).a₃ = 0 ∧ residue R (T • W).a₄ = 0 ∧
      residue R (T • W).a₆ = 0 ∧ IsUnit (T • W).b₂ := by
  let T : VariableChange R := ⟨1,x,0,y⟩
  let A := T • W
  let ρ := residue R
  have hMap : A.map ρ = (VariableChange.mk 1 (ρ x) 0 (ρ y)) • W.map ρ := by
    rw [show A = T • W from rfl, ← map_variableChange]
    simp [T, VariableChange.map]
  have h6 : (A.map ρ).a₆ = 0 := by
    rw [hMap]
    exact Affine.equation_zero.mp ((Affine.equation_iff_variableChange _ _).mp he)
  have hsing : ¬ (A.map ρ).toAffine.Nonsingular 0 0 := by
    rw [hMap, ← Affine.nonsingular_iff_variableChange]
    exact hs
  have hp : (A.map ρ).a₃ = 0 ∧ (A.map ρ).a₄ = 0 := by
    simpa only [Affine.nonsingular_zero, h6, true_and, not_or, not_ne_iff] using hsing
  have h3 : ρ A.a₃ = 0 := hp.1
  have h4 : ρ A.a₄ = 0 := hp.2
  have hC4 : A.c₄ = W.c₄ := by simp [A,T,variableChange_c₄]
  have hUnit : IsUnit A.b₂ := by
    apply (residue_ne_zero_iff_isUnit A.b₂).mp
    intro h
    have hcA := (residue_ne_zero_iff_isUnit A.c₄).mpr (hC4.symm ▸ hc)
    apply hcA
    change (residue R) A.a₃ = 0 at h3
    change (residue R) A.a₄ = 0 at h4
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₄, map_sub, map_pow, map_mul,
      map_add, h, h3, h4, mul_zero, add_zero, sub_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0)]
  exact ⟨h3,h4,h6,hUnit⟩

/-- An integral nonsmooth point on the reduction with unit c₄ can be
centered by an actual unit-scale translation over the Henselian base.
In the new coordinates a₃ and a₄ vanish, a₆ reduces to zero, and the
translation agrees with the specified residue point. -/
theorem exists_translation_centering_nodalReduction (W : WeierstrassCurve R) (x y : R)
    (he : (W.map (residue R)).toAffine.Equation (residue R x) (residue R y))
    (hs : ¬ (W.map (residue R)).toAffine.Nonsingular (residue R x) (residue R y))
    (hc : IsUnit W.c₄) :
    ∃ r t : R, residue R r = residue R x ∧ residue R t = residue R y ∧
      let T : VariableChange R := ⟨1,r,0,t⟩
      (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 ∧ residue R (T • W).a₆ = 0 := by
  let T₀ : VariableChange R := ⟨1,x,0,y⟩
  let A := T₀ • W
  obtain ⟨h3,h4,h6,hUnit⟩ := translate_at_singular_origin W x y he hs hc
  change residue R A.a₃ = 0 at h3
  change residue R A.a₄ = 0 at h4
  change residue R A.a₆ = 0 at h6
  change IsUnit A.b₂ at hUnit
  obtain ⟨r,t,hr,ht,h3',h4'⟩ := exists_nodalCriticalTranslation A h3 h4 hUnit
  let T₁ : VariableChange R := ⟨1,r,0,t⟩
  let T : VariableChange R := ⟨1,x+r,0,y+t⟩
  have hT : T = T₁ * T₀ := by ext <;> simp [T,T₁,T₀,VariableChange.mul_def,add_comm]
  have hW : T • W = T₁ • A := by rw [hT,mul_smul]
  change (T₁ • A).a₃ = 0 at h3'
  change (T₁ • A).a₄ = 0 at h4'
  have hr6 : residue R (T₁ • A).a₆ = 0 := by
    have hh : (T₁.map (residue R)) = 1 := by
      ext <;> simp [T₁,VariableChange.map,VariableChange.one_def,hr,ht]
    change ((T₁ • A).map (residue R)).a₆ = 0
    rw [← map_variableChange,hh,one_smul]
    exact h6
  refine ⟨x+r,y+t,by simp [hr],by simp [ht],?_⟩
  change (T • W).a₃ = 0 ∧ (T • W).a₄ = 0 ∧ residue R (T • W).a₆ = 0
  rw [hW]
  exact ⟨h3',h4',hr6⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
