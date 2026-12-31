module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Canonicity
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Reduction

/-!
# Semiregularity for all small extensions

Take a surjection of coefficient rings whose kernel J is killed by
the parameter ideal. For any Maurer–Cartan representative on the
smaller ring, there is a well-defined class in J ⊗ H². Its vanishing
is equivalent to existence of a lift, and every semiregularity map
kills it. In particular joint injectivity implies unobstructedness.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B C R : Type*} [Field K] [CharZero K] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C] [Ring R] [Algebra K R]
  {P : Pair K R} {m : Ideal C} {q : B →ₐ[K] C} {y : C ⊗[K] R}

/-- Representatives of the same element of the quotient DG Lie algebra
over C give the same obstruction over B. -/
theorem Lift.tensor_eq_of_reduction (hq : Function.Surjective q) {x x' : B ⊗[K] R}
    (h : P.Lift (m.comap q) (RingHom.ker q) x)
    (h' : P.Lift (m.comap q) (RingHom.ker q) x')
    (e : q.toLinearMap.rTensor R x - q.toLinearMap.rTensor R x' ∈
      coefficients (⊤ : Ideal C) P.I) : h.obstructionTensor = h'.obstructionTensor := by
  apply h.tensor_eq_of_congr h'
  apply coefficients.preimage q hq
  rwa [map_sub]

/-- **Generalized semiregularity theorem.** The obstruction assigned to a
Maurer–Cartan element downstairs is independent of the cochain lift and
of the representative modulo the Lie ideal. It vanishes precisely when
the specified representative lifts, and lies in the joint kernel of
all the semiregularity maps. -/
theorem small_extension (hq : Function.Surjective q)
    (h : Small (m.comap q) (RingHom.ker q)) (hy : P.MaurerCartan m y) :
    ∃ o : ((RingHom.ker q).restrictScalars K) ⊗[K] P.lieQuotient.H 2,
      (∀ {x : B ⊗[K] R} (a : P.Lift (m.comap q) (RingHom.ker q) x),
        q.toLinearMap.rTensor R x - y ∈ coefficients (⊤ : Ideal C) P.I →
        a.obstructionTensor = o) ∧
      (o = 0 ↔ ∃ x : B ⊗[K] R, P.MaurerCartan (m.comap q) x ∧ q.toLinearMap.rTensor R x = y) ∧
      ∀ k, (P.sigma k).lTensor ((RingHom.ker q).restrictScalars K) o = 0 := by
  obtain ⟨x,hx,rfl⟩ := coefficients.lift q hq hy.1
  have a := P.lift_of_reduction q hq h hx hy
  refine ⟨a.obstructionTensor,fun {_} b => b.tensor_eq_of_reduction hq a,
    ⟨?_,?_⟩,a.sigma_tensor⟩
  · intro hz
    obtain ⟨u,hu,hm⟩ := a.tensor_eq_zero_iff.mp hz
    have e := coefficients.vanishes q hu
    rw [map_sub,sub_eq_zero] at e
    exact ⟨u,hm,e.symm⟩
  · rintro ⟨u,hu,he⟩
    have b : P.Lift (m.comap q) (RingHom.ker q) u :=
      ⟨h,hu.1,Submodule.mem_sup_left hu.2⟩
    have e := a.tensor_eq_of_reduction hq b (by rw [he,sub_self]; exact Submodule.zero_mem _)
    exact e.trans (b.tensor_eq_zero_of_solution hu)

/-- If the generalized semiregularity maps are jointly injective, every
Maurer–Cartan representative lifts through every small extension. -/
theorem lift_of_semiregular (hq : Function.Surjective q)
    (h : Small (m.comap q) (RingHom.ker q)) (hy : P.MaurerCartan m y)
    (hinj : Function.Injective (fun a : P.lieQuotient.H 2 => fun k => P.sigma k a)) :
    ∃ x : B ⊗[K] R, P.MaurerCartan (m.comap q) x ∧ q.toLinearMap.rTensor R x = y := by
  obtain ⟨o,_,he,ho⟩ := small_extension hq h hy
  apply he.mp
  apply tensor_ext
  intro l
  rw [map_zero]
  apply hinj
  funext k
  change P.sigma k (extract _ l o) = P.sigma k 0
  rw [← extract_lTensor,ho,map_zero,map_zero]

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
