/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.InductionCharacter
public import TruthMines.Results.TripleProductFiberObstruction.CosetEvaluation
import TruthMines.Results.TripleProductFiberObstruction.Invariants

/-!
# Matching the two planes with their inducing lines

Keep the independent quasicharacter and the full unramified circle
in both identifications. In particular no choice of a square root
of a Satake coordinate enters the result.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open Relative

private lemma direct_translate (ζ : Fifth) (z : Circle) (v : Plane) :
    (plane ζ z frob v).1 = (z : ℂ) * v.2 := by
  rw [plane_apply, degree_frob, zpow_one]
  change (z : ℂ) * (phase ζ (-0) * v.2) = _
  simp [phase]

private lemma dual_translate (ζ : Fifth) (z : Circle) (v : Module.Dual ℂ Plane) :
    evaluate ((plane ζ z).dual frob v) = (z : ℂ)⁻¹ * v (0,1) := by
  have he : plane ζ z frob⁻¹ (1,0) = (z : ℂ)⁻¹ • ((0,1) : Plane) := by
    rw [plane_apply, degree_inv, degree_frob, zpow_neg, zpow_one]
    change (z : ℂ)⁻¹ • (phase ζ (-0) * 0,phase ζ 0 * 1) = _
    simp [phase]
  change v (plane ζ z frob⁻¹ (1,0)) = _
  rw [he, map_smul, smul_eq_mul]

private lemma direct_basis (ζ : Fifth) (z : Circle) :
    Function.Bijective (fun v : Plane => (v.1,(plane ζ z frob v).1)) := by
  constructor
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    rw [direct_translate,direct_translate] at h2
    exact Prod.ext h1 (mul_left_cancel₀ z.coe_ne_zero h2)
  · rintro ⟨a,b⟩
    refine ⟨(a,b / (z : ℂ)),?_⟩
    simp only [direct_translate,mul_div_cancel₀ _ z.coe_ne_zero]

private lemma dual_basis (ζ : Fifth) (z : Circle) : Function.Bijective
    (fun v : Module.Dual ℂ Plane => (evaluate v, evaluate ((plane ζ z).dual frob v))) := by
  constructor
  · intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    rw [dual_translate,dual_translate] at h2
    have h3 := mul_left_cancel₀ (inv_ne_zero z.coe_ne_zero) h2
    change x (1,0) = y (1,0) at h1
    apply LinearMap.ext
    rintro ⟨a,b⟩
    have he : ((a,b) : Plane) = a • ((1,0) : Plane) + b • ((0,1) : Plane) := by
      ext <;> simp
    rw [he,map_add,map_add,map_smul,map_smul,map_smul,map_smul,h1,h3]
  · rintro ⟨a,b⟩
    let v : Module.Dual ℂ Plane :=
      a • LinearMap.fst ℂ ℂ ℂ + ((z : ℂ)*b) • LinearMap.snd ℂ ℂ ℂ
    refine ⟨v,?_⟩
    dsimp only
    rw [dual_translate]
    change (v (1,0),(z : ℂ)⁻¹ * v (0,1)) = _
    simp [v]

public theorem induction_model (D : InducingData) : InductionModel D := by
  obtain ⟨c⟩ := has_weil_group D
  obtain ⟨N,hF,hN⟩ := has_transfer c
  refine ⟨c,quotient c,N,quotient_surjective c,quotient_frob c,quotient_unit c,
    quotient_inertia c,hF,hN,?_⟩
  intro z χ
  exact ⟨induce_of_coordinate _ _ _ _ _ (LinearMap.fst ℂ ℂ ℂ) (quotient_frob c)
      (direct_coordinate c z χ N hN) (direct_basis D.root z),
    induce_of_coordinate _ _ _ _ _ evaluate (quotient_frob c)
      (dual_coordinate c z χ N hN) (dual_basis D.root z)⟩

end TruthMines.Results.TripleProductFiberObstruction
