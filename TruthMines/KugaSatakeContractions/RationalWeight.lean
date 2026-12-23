module

public import TruthMines.KugaSatakeContractions.TwoWeights

/-!
# The common rational equivalence

The two weighted sums on the real even algebras are inverse to one
another. Descent needs only rationality in the forward direction.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {A : Module.End ℚ V}

namespace Quadratic

theorem realize_inj (r : QuadraticForm ℚ V) : Function.Injective (realize r) := by
  intro x y e
  apply inc_injective
  apply (scalarEquiv r).injective
  rwa [scalar_inc, scalar_inc]

theorem rational_part (L : even (realForm q) →ₗ[ℝ] even (realForm r))
    (h : ∀ c, ∃ d, L (realize q c) = realize r d) :
    ∃ f : even q →ₗ[ℚ] even r, ∀ c, L (realize q c) = realize r (f c) := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, hf⟩
  · intro x y
    apply realize_inj r
    rw [← hf, map_add, map_add, map_add, ← hf, ← hf]
  · intro t x
    change f (t • x) = t • f x
    apply realize_inj r
    rw [← hf, map_smul (realize q), map_smul (realize r), ← hf,
      ← Rat.cast_smul_eq_qsmul ℝ, map_smul, Rat.cast_smul_eq_qsmul]

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem rational_equiv :
    ∃ U : even q ≃ₗ[ℚ] even r,
      (∀ c, D.direct hp h (realize q c) = realize r (U c)) ∧
      (∀ c, D.reverse hp h (realize r c) = realize q (U.symm c)) := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  let : FiniteDimensional ℚ (even r) := even_finite r
  let : FiniteDimensional ℝ (even (realForm q)) :=
    Module.Finite.equiv (scalarEquiv q).toLinearEquiv
  let : FiniteDimensional ℝ (even (realForm r)) :=
    Module.Finite.equiv (scalarEquiv r).toLinearEquiv
  let G := (Spin.evenEquiv (D.iso hp h D.delta_sq)).toLinearEquiv
  have hi : Function.Injective (D.direct hp h) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank G.finrank_eq).mpr
      (fun c => ⟨_, D.right_inverse hp h c⟩)
  obtain ⟨f, hf⟩ := rational_part (D.direct hp h) (D.on_rationals hp h)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply realize_inj q
    apply hi
    rw [hf, hf, hxy]
  have hd : Module.finrank ℚ (even q) = Module.finrank ℚ (even r) := by
    let E := (scalarEquiv q).toLinearEquiv.trans (G.trans (scalarEquiv r).symm.toLinearEquiv)
    simpa only [Module.finrank_baseChange] using E.finrank_eq
  let U := LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩
  refine ⟨U, hf, fun c => hi ?_⟩
  rw [right_inverse, hf]
  exact congrArg (realize r) (U.apply_symm_apply c).symm

theorem direct_intertwines {P' : Frame (realForm q)} (B : P'.Aligned T)
    (ht : T.NegativeComplement) (c : even (realForm q)) :
    D.direct hp h (P'.J c) = T.J (D.direct hp h c) := by
  let G := Spin.evenEquiv (D.iso hp h D.delta_sq)
  let H := Spin.evenEquiv (D.iso hp h D.neg_sq)
  change D.coeff D.delta • G (P'.J c) + D.coeff (-D.delta) • H (P'.J c) =
    T.J (D.coeff D.delta • G c + D.coeff (-D.delta) • H c)
  unfold G H
  rw [D.intertwines hp h D.delta_sq B ht, D.intertwines hp h D.neg_sq B ht,
    map_add, map_smul, map_smul]

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
