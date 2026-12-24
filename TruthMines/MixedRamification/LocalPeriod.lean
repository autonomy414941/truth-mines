module

public import TruthMines.MixedRamification.Automorphy
public import TruthMines.MixedRamification.Centres
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Realization of the three local half-turns

The period line transforms by the negative inverse derivative. At the
unique centre the period plane is fixed pointwise, also before passage
to the projectivization.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem separate {x y : RV} (h : ∀ f : RV →ₗ[ℝ] ℝ, f x = f y) : x = y := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun f => by rw [map_sub, h, sub_self]

def LocalPeriod (a : Sq 6) (u : space) : Prop :=
  0 < discriminant u ∧
    (∀ z : ℂ, 0 < z.im → 0 < (half u z).im ∧ half u (half u z) = z ∧
      ∀ f : RV →ₗ[ℝ] ℝ, deriv (half u) z * periodLine z (f.comp (realAction a)) =
        -periodLine (half u z) f) ∧
    ∃ z : ℂ, 0 < z.im ∧ half u z = z ∧ deriv (half u) z = -1 ∧
      UnitPlane Q (first z) (second z) ∧
      realAction a (first z) = first z ∧ realAction a (second z) = second z

theorem Reflects.local_period {a : Sq 6} {v : Six} (h : Reflects a v) :
    ∃ u, frame u = project v ∧ LocalPeriod a u := by
  obtain ⟨u,e⟩ := project_mem v
  have hp := h.positive e
  refine ⟨u,e,hp,fun z hz => ⟨to_upper hp hz, twice hp hz, equivariant h e hz⟩,?_⟩
  obtain ⟨z,hz,he,hd⟩ := centre hp
  have d : deriv (half u) z = -1 := by
    rw [(automorphy hp hz).deriv, hd, div_neg, div_self (by exact_mod_cast hp.ne')]
  have fixed (f : RV →ₗ[ℝ] ℝ) :
      periodLine z (f.comp (realAction a)) = periodLine z f := by
    have hh := equivariant h e hz f
    rw [he,d,neg_one_mul,neg_inj] at hh
    exact hh
  refine ⟨z,hz,he,d,conic_plane hz,?_,?_⟩
  · apply separate
    intro f
    have hh := congrArg Complex.re (fixed f)
    rw [period_re, period_re, LinearMap.comp_apply] at hh
    rw [first, map_smul, map_smul, map_smul, hh]
  · apply separate
    intro f
    have hh := congrArg Complex.im (fixed f)
    rw [period_im, period_im, LinearMap.comp_apply] at hh
    rw [second, map_smul, map_smul, map_smul, hh]

theorem three_turns :
    (∃ u, frame u = project axis ∧ LocalPeriod local1 u) ∧
    (∃ u, frame u = project centreTwo ∧ LocalPeriod local2 u) ∧
    (∃ u, frame u = project centreThree ∧ LocalPeriod local3 u) :=
  ⟨generator1.local_period,generator2.local_period,generator3.local_period⟩

end Family

end

end TruthMines.MixedRamification
