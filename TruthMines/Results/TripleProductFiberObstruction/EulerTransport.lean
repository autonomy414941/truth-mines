/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Invariants
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Transporting both Euler polynomials

It suffices to intertwine the two actual generators of the tame group.
Transport the Frobenius actions on inertia fixed vectors and repeat on
the duals, where the same equivalence acts in the other direction.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory Module

variable {A B : Artin ℂ Tame}

private lemma on_generators (e : A.V ≃ₗ[ℂ] B.V)
    (hi : ∀ v, e (A.ρ tau v) = B.ρ tau (e v))
    (hf : ∀ v, e (A.ρ frob v) = B.ρ frob (e v)) :
    ∀ (g : Tame) v, e (A.ρ g v) = B.ρ g (e v) := by
  rintro ⟨g,hg⟩
  change g ∈ Subgroup.closure ({i₀,f₀} : Set Ambient) at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hi
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact hf
  | one =>
    change ∀ v, e (A.ρ 1 v) = B.ρ 1 (e v)
    simp only [map_one, End.one_apply, implies_true]
  | mul x y hx hy h k =>
    let a : Tame := ⟨x,hx⟩
    let b : Tame := ⟨y,hy⟩
    intro v
    change e (A.ρ (a*b) v) = B.ρ (a*b) (e v)
    rw [map_mul,map_mul,End.mul_apply,End.mul_apply,h,k]
  | inv x hx h =>
    let a : Tame := ⟨x,hx⟩
    intro v
    change e (A.ρ a⁻¹ v) = B.ρ a⁻¹ (e v)
    have h' : e (A.ρ a (A.ρ a⁻¹ v)) = B.ρ a (e (A.ρ a⁻¹ v)) := h _
    rw [← End.mul_apply, ← map_mul,mul_inv_cancel,map_one,End.one_apply] at h'
    rw [h',← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply]

private lemma transport (e : A.V ≃ₗ[ℂ] B.V)
    (he : ∀ (g : Tame) v, e (A.ρ g v) = B.ρ g (e v)) : euler A = euler B := by
  have h : Submodule.map e.toLinearMap (A.invariants inertia) = B.invariants inertia := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      apply (Artin.mem_invariants B inertia).mpr
      intro g hg
      change B.ρ g (e u) = e u
      rw [← he,(Artin.mem_invariants A inertia).mp hu g hg]
    · intro hv
      obtain ⟨u,rfl⟩ := e.surjective v
      refine ⟨u,(Artin.mem_invariants A inertia).mpr ?_,rfl⟩
      intro g hg
      exact e.injective ((he g u).trans ((Artin.mem_invariants B inertia).mp hv g hg))
  let d := e.ofSubmodules _ _ h
  let F := A.onInvariants inertia frob frob_normalizes
  let G := B.onInvariants inertia frob frob_normalizes
  have hd : d.conj F = G := by
    apply LinearMap.ext
    intro w
    obtain ⟨u,rfl⟩ := d.surjective w
    rw [LinearEquiv.conj_apply_apply,d.symm_apply_apply]
    exact Subtype.ext (he frob u.val)
  change F.charpoly.reverse = G.charpoly.reverse
  rw [← hd, LinearEquiv.charpoly_conj]

public theorem transport_both (e : A.V ≃ₗ[ℂ] B.V)
    (hi : ∀ v, e (A.ρ tau v) = B.ρ tau (e v))
    (hf : ∀ v, e (A.ρ frob v) = B.ρ frob (e v)) :
    euler A = euler B ∧ euler A.dual = euler B.dual := by
  have h := on_generators (A := A) (B := B) e hi hf
  refine ⟨transport e h, (transport (A := B.dual) (B := A.dual) e.dualMap ?_).symm⟩
  intro g f
  change Module.Dual ℂ B.V at f
  apply LinearMap.ext
  intro v
  change f (B.ρ g⁻¹ (e v)) = f (e (A.ρ g⁻¹ v))
  rw [h]

end TruthMines.Results.TripleProductFiberObstruction
