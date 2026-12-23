module

public import TruthMines.KugaSatakeContractions.SharedMaps
public import TruthMines.KugaSatakeContractions.SignSwitch

/-!
# A single rational equivalence of the weight-one spaces

Take the coefficient of 1 plus half the rational trace parameter
times the coefficient of √n. The same-sign products of the forward
and inverse weights add to one. The opposite-sign products cancel.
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

def coeff (D : Quadratic A) (a : ℝ) : ℝ := (D.t + 2 * a) / (4 * a)

def back (D : Quadratic A) (a : ℝ) : ℝ := (D.t + 2 * a) / (2 * D.t)

theorem weights (D : Quadratic A) :
    D.coeff D.delta * D.back D.delta + D.coeff (-D.delta) * D.back (-D.delta) = 1 ∧
    D.coeff D.delta * D.back (-D.delta) + D.coeff (-D.delta) * D.back D.delta = 0 := by
  have ht : (D.t : ℝ) ≠ 0 := by exact_mod_cast D.trace_pos.ne'
  have hs := D.delta_pos.ne'
  unfold coeff back
  constructor <;> field_simp <;> ring

theorem descend_twin (D : Quadratic A) {u v : even (realForm r)}
    (h : Twin D.delta r u v) :
    ∃ d : even r, D.coeff D.delta • u + D.coeff (-D.delta) • v = realize r d := by
  obtain ⟨x, y, rfl, rfl⟩ := h
  refine ⟨x + (D.t / 2) • y, ?_⟩
  have hs := D.delta_pos.ne'
  have ha : D.coeff D.delta + D.coeff (-D.delta) = 1 := by
    unfold coeff
    field_simp
    ring
  have hb : D.coeff D.delta * D.delta - D.coeff (-D.delta) * D.delta = (D.t : ℝ) / 2 := by
    unfold coeff
    field_simp
    ring
  rw [map_add, map_smul (realize r), ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_div,
    Rat.cast_ofNat, ← hb]
  conv_rhs => rw [← one_smul ℝ (realize r x), ← ha]
  module

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

/-- The forward map in real coordinates. -/
def direct : even (realForm q) →ₗ[ℝ] even (realForm r) :=
  D.coeff D.delta • (Spin.evenEquiv (D.iso hp h D.delta_sq)).toLinearMap +
    D.coeff (-D.delta) • (Spin.evenEquiv (D.iso hp h D.neg_sq)).toLinearMap

/-- The inverse map in real coordinates. -/
def reverse : even (realForm r) →ₗ[ℝ] even (realForm q) :=
  D.back D.delta • (Spin.evenEquiv (D.iso hp h D.delta_sq)).symm.toLinearMap +
    D.back (-D.delta) • (Spin.evenEquiv (D.iso hp h D.neg_sq)).symm.toLinearMap

theorem spin_exchange (c : even (realForm q)) :
    Spin.evenEquiv (D.switch hp h) (Spin.evenEquiv (D.iso hp h D.delta_sq) c) =
      Spin.evenEquiv (D.iso hp h D.neg_sq) c := by
  have e : (Spin.evenEquiv (D.switch hp h)).toAlgHom.comp
      (Spin.evenEquiv (D.iso hp h D.delta_sq)).toAlgHom =
      (Spin.evenEquiv (D.iso hp h D.neg_sq)).toAlgHom := by
    refine even.algHom_ext _ (EvenHom.ext (LinearMap.ext₂ ?_))
    intro x y
    change Spin.evenEquiv (D.switch hp h) (Spin.evenEquiv (D.iso hp h D.delta_sq)
      ((even.ι _).bilin x y)) =
      Spin.evenEquiv (D.iso hp h D.neg_sq) ((even.ι _).bilin x y)
    rw [Spin.evenEquiv_ι, Spin.evenEquiv_ι, Spin.evenEquiv_ι, switch_apply, switch_apply]
  exact DFunLike.congr_fun e c

theorem spin_square (c : even (realForm r)) :
    Spin.evenEquiv (D.switch hp h) (Spin.evenEquiv (D.switch hp h) c) = c := by
  let S := Spin.evenEquiv (D.switch hp h)
  have e : S.toAlgHom.comp S.toAlgHom = AlgHom.id ℝ _ := by
    refine even.algHom_ext _ (EvenHom.ext (LinearMap.ext₂ ?_))
    intro x y
    change Spin.evenEquiv (D.switch hp h)
      (Spin.evenEquiv (D.switch hp h) ((even.ι _).bilin x y)) = (even.ι _).bilin x y
    rw [Spin.evenEquiv_ι, Spin.evenEquiv_ι, switch_twice, switch_twice]
  exact DFunLike.congr_fun e c

theorem first_cross (c : even (realForm r)) :
    Spin.evenEquiv (D.iso hp h D.delta_sq)
      ((Spin.evenEquiv (D.iso hp h D.neg_sq)).symm c) =
        Spin.evenEquiv (D.switch hp h) c := by
  apply (Spin.evenEquiv (D.switch hp h)).injective
  rw [spin_exchange, AlgEquiv.apply_symm_apply, spin_square]

theorem second_cross (c : even (realForm r)) :
    Spin.evenEquiv (D.iso hp h D.neg_sq)
      ((Spin.evenEquiv (D.iso hp h D.delta_sq)).symm c) =
        Spin.evenEquiv (D.switch hp h) c := by
  rw [← spin_exchange, AlgEquiv.apply_symm_apply]

theorem right_inverse (c : even (realForm r)) : D.direct hp h (D.reverse hp h c) = c := by
  let S := Spin.evenEquiv (D.switch hp h)
  let G := Spin.evenEquiv (D.iso hp h D.delta_sq)
  let H := Spin.evenEquiv (D.iso hp h D.neg_sq)
  let d := D.back D.delta • G.symm c + D.back (-D.delta) • H.symm c
  change D.coeff D.delta • G d + D.coeff (-D.delta) • H d = _
  have h₁ : G (H.symm c) = S c := D.first_cross hp h c
  have h₂ : H (G.symm c) = S c := D.second_cross hp h c
  unfold d
  simp only [map_add, map_smul, AlgEquiv.apply_symm_apply, h₁, h₂]
  calc
    _ = (D.coeff D.delta * D.back D.delta +
          D.coeff (-D.delta) * D.back (-D.delta)) • c +
        (D.coeff D.delta * D.back (-D.delta) +
          D.coeff (-D.delta) * D.back D.delta) • S c := by module
    _ = c := by rw [D.weights.1, D.weights.2, one_smul, zero_smul, add_zero]

theorem on_rationals (c : even q) :
    ∃ d : even r, D.direct hp h (realize q c) = realize r d :=
  D.descend_twin (Twin.extend D.delta_sq _ _ (D.pair_twin hp h) c)

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
