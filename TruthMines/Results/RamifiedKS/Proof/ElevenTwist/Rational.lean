module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Dual
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Polarizable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Rationality of the map from the dual period space

The alternating form is given on the real dual. We descend it
by evaluation on rational cycles, without choosing a compatible
lattice on the cohomology side.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct

open Module

variable {X : Type} [AddCommGroup X] [Module ℚ X]
  [FiniteDimensional ℚ X] {J : Module.End ℝ (ℝ ⊗[ℚ] X)}


def rationalPoint (X : Type) [AddCommGroup X] [Module ℚ X] [FiniteDimensional ℚ X] :
    Dual ℚ X →ₗ[ℚ] Tangent X :=
  ((dualReal X).toLinearMap.restrictScalars ℚ) ∘ₗ (TensorProduct.mk ℚ ℝ (Dual ℚ X) 1)

theorem rationalPoint_eval (v : Dual ℚ X) (x : X) :
    rationalPoint X v (1 ⊗ₜ[ℚ] x) = (v x : ℝ) := by
  change dualReal X (1 ⊗ₜ[ℚ] v) (1 ⊗ₜ[ℚ] x) = _
  exact ((realify X).toDualBaseChange_tmul 1 v x).trans (one_mul _)

theorem rationalPoint_cycle (v : Dual ℚ X) : RatCycle (rationalPoint X v) :=
  fun x => ⟨v x,rationalPoint_eval v x⟩

theorem rationalPoint_inj : Function.Injective (rationalPoint X) := by
  intro u v e
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun e (1 ⊗ₜ[ℚ] x)
  rw [rationalPoint_eval, rationalPoint_eval] at h
  exact_mod_cast h

theorem rational_alternating {E : Pairing X} (he : Rational E) :
    ∃ p : Dual ℚ X →ₗ[ℚ] X, ∀ u v, (v (p u) : ℝ) = E (rationalPoint X u) (rationalPoint X v) := by
  choose t ht using fun u v : Dual ℚ X =>
    he _ _ (rationalPoint_cycle u) (rationalPoint_cycle v)
  have add (u v w : Dual ℚ X) : t (u+v) w = t u w + t v w := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add,← ht,← ht,← ht,map_add,map_add,LinearMap.add_apply]
  have add' (u v w : Dual ℚ X) : t u (v+w) = t u v + t u w := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add,← ht,← ht,← ht,map_add,map_add]
  let T := (AddMonoidHom.mk' (fun u => (AddMonoidHom.mk' (t u) (add' u)).toRatLinearMap)
    (fun u v => LinearMap.ext (add u v))).toRatLinearMap
  let p := (evalEquiv ℚ X).symm.toLinearMap ∘ₗ T
  refine ⟨p, fun u v => ?_⟩
  have h : v (p u) = t u v :=
    LinearMap.congr_fun ((evalEquiv ℚ X).apply_symm_apply (T u)) v
  rw [h,ht]

theorem extend_pairing {E : Pairing X} {p : Dual ℚ X →ₗ[ℚ] X}
    (hp : ∀ u v, (v (p u) : ℝ) = E (rationalPoint X u) (rationalPoint X v))
    (u v : ℝ ⊗[ℚ] Dual ℚ X) :
    dualReal X v (p.baseChange ℝ u) = E (dualReal X u) (dualReal X v) := by
  induction u using (realify (Dual ℚ X)).inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,LinearMap.add_apply]
  | smul a x hx => rw [map_smul,map_smul,hx,map_smul,map_smul,LinearMap.smul_apply]
  | tmul u =>
    induction v using (realify (Dual ℚ X)).inductionOn with
    | add x y hx hy => rw [map_add,LinearMap.add_apply,hx,hy,map_add]
    | smul a x hx => rw [map_smul,LinearMap.smul_apply,hx,map_smul]
    | tmul v =>
      change rationalPoint X v (p.baseChange ℝ (1 ⊗ₜ[ℚ] u)) =
        E (rationalPoint X u) (rationalPoint X v)
      rw [LinearMap.baseChange_tmul,rationalPoint_eval,hp]

end

end TruthMines.ElevenTwist
