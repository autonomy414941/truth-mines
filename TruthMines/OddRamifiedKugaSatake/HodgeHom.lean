module

public import TruthMines.OddRamifiedKugaSatake.Frame
public import TruthMines.OddRamifiedKugaSatake.Expansion
public import Mathlib.Algebra.Module.Rat

/-!
# Rational morphisms of the weight-one Hodge structures

Keep both the rational linear map and the linear map over the reals,
require equality on the included rational points, and impose commutation
with the two real complex structures.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W} {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Rational morphism checked against the Kuga–Satake complex structures. -/
structure HodgeHom (P : Frame (realForm q)) (T : Frame (realForm r)) where
  rational : even q →ₗ[ℚ] even r
  realMap : even (realForm q) →ₗ[ℝ] even (realForm r)
  agrees : ∀ c : even q, realMap (realize q c) = realize r (rational c)
  intertwines : ∀ c, realMap (P.J c) = T.J (realMap c)

namespace HodgeHom

/-- A real intertwiner taking rational points to rational points descends. -/
def descend (P : Frame (realForm q)) (T : Frame (realForm r))
    (f : even (realForm q) →ₗ[ℝ] even (realForm r))
    (h : ∀ c : even q, ∃ d : even r, f (realize q c) = realize r d)
    (hj : ∀ c, f (P.J c) = T.J (f c)) : HodgeHom P T where
  rational := {
    toFun c := (h c).choose
    map_add' x y := by
      apply realize_injective r
      rw [← (h _).choose_spec, map_add, map_add, map_add, ← (h x).choose_spec,
        ← (h y).choose_spec]
    map_smul' t x := by
      apply realize_injective r
      rw [RingHom.id_apply, ← (h _).choose_spec, map_smul (realize q),
        map_smul (realize r), ← (h x).choose_spec, ← Rat.cast_smul_eq_qsmul ℝ,
        map_smul, Rat.cast_smul_eq_qsmul] }
  realMap := f
  agrees c := (h c).choose_spec
  intertwines := hj

/-- Right multiplications are rational Hodge endomorphisms. -/
def right (P : Frame (realForm q)) (d : even q) : HodgeHom P P where
  rational := LinearMap.mulRight ℚ d
  realMap := LinearMap.mulRight ℝ (realize q d)
  agrees c := (map_mul (realize q) c d).symm
  intertwines c := (P.J_right c _).symm

/-- Rational constant and irrational coefficients of two conjugate
real intertwiners, with their exact values on every rational input. -/
theorem extract (P : Frame (realForm q)) (T : Frame (realForm r))
    (f g : even (realForm q) →ₗ[ℝ] even (realForm r))
    (hf : ∀ c, f (P.J c) = T.J (f c))
    (hg : ∀ c, g (P.J c) = T.J (g c))
    (h : ∀ c : even q, Expansion r (f (realize q c)) (g (realize q c))) :
    ∃ F H : HodgeHom P T, ∀ c : even q,
      f (realize q c) = realize r (F.rational c) + s • realize r (H.rational c) ∧
      g (realize q c) = realize r (F.rational c) - s • realize r (H.rational c) := by
  let f₀ := (1 / 2 : ℝ) • (f + g)
  let f₁ := (1 / (2 * s)) • (f - g)
  let F := descend P T f₀ (fun c => (h c).first) (by
    intro c
    simp only [f₀, LinearMap.smul_apply, LinearMap.add_apply, hf, hg, map_smul, map_add])
  let H := descend P T f₁ (fun c => (h c).second) (by
    intro c
    simp only [f₁, LinearMap.smul_apply, LinearMap.sub_apply, hf, hg, map_smul, map_sub])
  refine ⟨F, H, fun c => ?_⟩
  rw [← F.agrees, ← H.agrees]
  let t := realize q c
  change f t = f₀ t + s • f₁ t ∧ g t = f₀ t - s • f₁ t
  simp only [f₀, f₁, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply]
  rw [smul_smul s, show s * (1 / (2 * s)) = 1 / 2 by have := s_ne; field_simp]
  constructor <;> module

end HodgeHom

end KS

end TruthMines.OddRamifiedKugaSatake
