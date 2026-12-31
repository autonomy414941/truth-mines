module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Obstruction
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Passing through a quotient of coefficient rings

Here q can be any surjective K-algebra homomorphism. We lift inputs
as degree-one cochains. No multiplicative section is needed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct

variable {K B C R : Type*} [Field K] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Ring R] [Algebra K R] {m : Ideal C}

namespace coefficients

theorem map_left {J : Ideal B} {L : Ideal C} (p : B →ₗ[K] C)
    (hp : ∀ b ∈ J, p b ∈ L) {V : Submodule K R}
    {x : B ⊗[K] R} (hx : x ∈ coefficients J V) : p.rTensor R x ∈ coefficients L V := by
  apply coefficients.induction hx
  · intro b hb z hz
    rw [LinearMap.rTensor_tmul]
    exact coefficients.tmul (hp b hb) hz
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem vanishes (q : B →ₐ[K] C) {V : Submodule K R}
    {x : B ⊗[K] R} (hx : x ∈ coefficients (RingHom.ker q) V) :
    q.toLinearMap.rTensor R x = 0 := by
  apply coefficients.induction hx
  · intro b hb z _
    rw [LinearMap.rTensor_tmul, show q.toLinearMap b = 0 from hb, zero_tmul]
  · intro x y hx hy
    rw [map_add,hx,hy,add_zero]

theorem preimage (q : B →ₐ[K] C) (hq : Function.Surjective q)
    {V : Submodule K R} {x : B ⊗[K] R}
    (hx : q.toLinearMap.rTensor R x ∈ coefficients (⊤ : Ideal C) V) :
    x ∈ coefficients (⊤ : Ideal B) V ⊔ coefficients (RingHom.ker q) (⊤ : Submodule K R) := by
  obtain ⟨p,hp⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  have hr (z : C) : q (p z) = z := LinearMap.congr_fun hp z
  let g := p.rTensor R
  refine Submodule.mem_sup.mpr ⟨_,map_left (L := ⊤) p (fun _ _ => Submodule.mem_top) hx,
    x - g (q.toLinearMap.rTensor R x),?_,add_sub_cancel _ _⟩
  clear hx
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    unfold g
    rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,← sub_tmul]
    apply coefficients.tmul _ Submodule.mem_top
    change q (a - p (q a)) = 0
    rw [map_sub,hr,sub_self]
  | add x y hx hy =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy

theorem lift (q : B →ₐ[K] C) (hq : Function.Surjective q)
    {V : Submodule K R} {y : C ⊗[K] R}
    (hy : y ∈ coefficients m V) :
    ∃ x ∈ coefficients (m.comap q) V, q.toLinearMap.rTensor R x = y := by
  apply coefficients.induction hy
  · intro c hc z hz
    obtain ⟨b,rfl⟩ := hq c
    exact ⟨b ⊗ₜ[K] z, coefficients.tmul hc hz, rfl⟩
  · intro x y hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact ⟨_, Submodule.add_mem _ hu hv, map_add _ _ _⟩

end coefficients

namespace Pair

variable (P : Pair K R)

theorem defect_map (q : B →ₐ[K] C) (x : B ⊗[K] R) :
    q.toLinearMap.rTensor R (P.defect x) = P.defect (q.toLinearMap.rTensor R x) := by
  have e : q.toLinearMap.rTensor R (P.D.lTensor B x) =
      P.D.lTensor C (q.toLinearMap.rTensor R x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  rw [defect,defect,map_add,e]
  exact congrArg (_ + ·) (map_mul (Algebra.TensorProduct.map q (AlgHom.id K R)) x x)

theorem lift_of_reduction (q : B →ₐ[K] C) (hq : Function.Surjective q)
    (h : Small (m.comap q) (RingHom.ker q)) {x : B ⊗[K] R}
    (hx : x ∈ coefficients (m.comap q) (P.degree 1))
    (hy : P.MaurerCartan m (q.toLinearMap.rTensor R x)) :
    P.Lift (m.comap q) (RingHom.ker q) x := by
  refine ⟨h,hx,coefficients.preimage q hq ?_⟩
  rw [P.defect_map]
  exact hy.2

end Pair
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
