module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Tangent
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The rational degree-one class of a marked period vector

A vector in the weight-one module gives the constant covector
on the real dual and hence an actual closed one-form on the torus.
Pullback multiplies this class by the same integer used to clear
the denominators of the rational homomorphism.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.Core.Geometry.Hodge
open Filter IsManifold
open scoped ContDiff Manifold Topology
open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open TruthMines.MixedRamification.Graph
open scoped TensorProduct

variable {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable {J : Module.End ℝ (ℝ ⊗[ℚ] X)} {K : Module.End ℝ (ℝ ⊗[ℚ] Y)}
variable (F : Frame X J) (G : Frame Y K)


attribute [local instance] torusChartedSpace torus_isRealManifold

open Semiregularity.Torus

def coefficient (v : X) : Chart F.dim [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp (F.form (1 ⊗ₜ[ℚ] v)).toContinuousLinearMap)

theorem coefficient_apply (v : X) (z : Fin 1 → Chart F.dim) :
    coefficient F v z = (F.form (1 ⊗ₜ[ℚ] v) (z 0) : ℂ) := rfl

theorem coefficient_add (v w : X) :
    coefficient F (v+w) = coefficient F v + coefficient F w := by
  apply ContinuousAlternatingMap.ext
  intro z
  simp only [coefficient_apply, ContinuousAlternatingMap.add_apply, Frame.form_apply,
    TensorProduct.tmul_add, map_add, Complex.ofReal_add]

def basic (v : X) : ClosedForm (Chart F.dim) F.Torus 1 :=
  constantClosed F.lattice (coefficient F v)

theorem basic_add (v w : X) :
    basic F (v+w) = basic F v + basic F w := by
  apply Subtype.ext
  apply SmoothForm.ext
  funext y
  change (invariant F.lattice (coefficient F (v+w))).field y =
    (invariant F.lattice (coefficient F v)).field y + (invariant F.lattice (coefficient F w)).field y
  rw [invariant_field,invariant_field,invariant_field,coefficient_add]
  rfl

def oneClass : X →ₗ[ℚ] DR (Chart F.dim) F.Torus 1 :=
  (AddMonoidHom.mk' (fun x => deRhamClass (basic F x)) (by
    intro v w
    rw [basic_add,deRhamClass_add])).toRatLinearMap

theorem oneClass_apply (v : X) :
    oneClass F v = deRhamClass (basic F v) := rfl

theorem coefficient_map (f : X →ₗ[ℚ] Y) (d : ℕ) (u : Chart G.dim →L[ℂ] Chart F.dim)
    (e : ∀ v z, F.form v (u z) = (d : ℝ) * G.form (f.baseChange ℝ v) z) (x : X) :
    (coefficient F x).compContinuousLinearMap (u.restrictScalars ℝ) =
      coefficient G (d • f x) := by
  apply ContinuousAlternatingMap.ext
  intro z
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, coefficient_apply, coefficient_apply]
  change (F.form (1 ⊗ₜ[ℚ] x) (u (z 0)) : ℂ) = _
  rw [e,LinearMap.baseChange_tmul]
  have hd : (1 : ℝ) ⊗ₜ[ℚ] (d • f x) = d • ((1 : ℝ) ⊗ₜ[ℚ] f x) :=
    map_nsmul (TensorProduct.mk ℚ ℝ Y 1) d (f x)
  rw [hd, Frame.form_apply, Frame.form_apply, map_nsmul, nsmul_eq_mul]

theorem oneClass_map (f : X →ₗ[ℚ] Y) (d : ℕ)
    (g : G.Torus → F.Torus) (h : ContMDiff 𝓘(ℝ, Chart G.dim) 𝓘(ℝ, Chart F.dim) ∞ g)
    (u : Chart G.dim →L[ℂ] Chart F.dim)
    (he : ∀ z, g (G.quotient z) = F.quotient (u z))
    (e : ∀ v z, F.form v (u z) = (d : ℝ) * G.form (f.baseChange ℝ v) z) (x : X) :
    drPull h 1 (oneClass F x) = oneClass G ((d : ℚ) • f x) := by
  rw [oneClass_apply, drPull_class, oneClass_apply, Nat.cast_smul_eq_nsmul]
  unfold basic
  rw [pull_constant h (u.restrictScalars ℝ) he,coefficient_map F G f d u e]

end

end TruthMines.ElevenTwist
