module

public import TruthMines.KugaSatakeContractions.MixedTrace
public import TruthMines.KugaSatakeContractions.RationalWeight
public import TruthMines.KugaSatakeContractions.TraceChange

/-!
# Expansion into the two diagonal traces

Of the four pairings in the conjugation by the rational equivalence,
only the two using the same sign twice survive.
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

def kernel (e d x y : Space V) :
    (even (realForm q) →ₗ[ℝ] even (realForm r)) →ₗ[ℝ]
      (even (realForm r) →ₗ[ℝ] even (realForm q)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun L R => realTrace L R e d x y)
    (by intros; rw [realTrace, realTrace, realTrace, LinearMap.add_comp,
      LinearMap.add_comp, add_mul, map_add])
    (by intros; rw [realTrace, realTrace, LinearMap.smul_comp, LinearMap.smul_comp,
      smul_mul_assoc, map_smul])
    (by intros; rw [realTrace, realTrace, realTrace, LinearMap.comp_add, add_mul, map_add])
    (by intros; rw [realTrace, realTrace, LinearMap.comp_smul, smul_mul_assoc, map_smul])

theorem kappa_natural (g : (realForm q).IsometryEquiv (realForm r)) (e x : Space V)
    (c : even (realForm q)) :
    Spin.evenEquiv g (Spin.kappa (realForm q) e x c) =
      Spin.kappa (realForm r) (g e) (g x) (Spin.evenEquiv g c) := by
  rw [← Spin.natural g e x c, Spin.evenEquiv_symm, AlgEquiv.apply_symm_apply]

theorem cross_zero {S : (realForm r).IsometryEquiv (realForm r)}
    (E : Switch.Axes S) (ht : T.NegativeComplement)
    (g k : (realForm q).IsometryEquiv (realForm r))
    (hc : ∀ c, Spin.evenEquiv g ((Spin.evenEquiv k).symm c) = Spin.evenEquiv S c)
    (e d x y : Space V) :
    kernel e d x y (Spin.evenEquiv g).toLinearMap (Spin.evenEquiv k).symm.toLinearMap = 0 := by
  have he : ((Spin.evenEquiv g).toLinearMap.comp (Spin.kappa (realForm q) e x)).comp
      (Spin.evenEquiv k).symm.toLinearMap =
      Spin.kappa (realForm r) (g e) (g x) * (Spin.evenEquiv S).toLinearMap := by
    refine LinearMap.ext fun c => ?_
    change Spin.evenEquiv g (Spin.kappa (realForm q) e x ((Spin.evenEquiv k).symm c)) =
      Spin.kappa (realForm r) (g e) (g x) (Spin.evenEquiv S c)
    rw [kappa_natural, hc]
  change realTrace (Spin.evenEquiv g).toLinearMap (Spin.evenEquiv k).symm.toLinearMap
    e d x y = _
  rw [realTrace, he, E.cross_trace ht]

theorem same_sign [FiniteDimensional ℝ (even (realForm r))]
    {S : (realForm r).IsometryEquiv (realForm r)} (E : Switch.Axes S)
    (ht : T.NegativeComplement) (g : (realForm q).IsometryEquiv (realForm r))
    (e d x y : Space V) :
    kernel e d x y (Spin.evenEquiv g).toLinearMap (Spin.evenEquiv g).symm.toLinearMap =
      Module.finrank ℝ (even (realForm r)) / (4 : ℝ) *
        QuadraticMap.polar (realForm r) (g x) y *
        QuadraticMap.polar (realForm r) (g e) d := by
  have he : ((Spin.evenEquiv g).toLinearMap.comp (Spin.kappa (realForm q) e x)).comp
      (Spin.evenEquiv g).symm.toLinearMap = Spin.kappa (realForm r) (g e) (g x) := by
    refine LinearMap.ext fun c => ?_
    change Spin.evenEquiv g (Spin.kappa (realForm q) e x ((Spin.evenEquiv g).symm c)) =
      Spin.kappa (realForm r) (g e) (g x) c
    rw [kappa_natural, AlgEquiv.apply_symm_apply]
  change realTrace (Spin.evenEquiv g).toLinearMap (Spin.evenEquiv g).symm.toLinearMap
    e d x y = _
  rw [realTrace, he, E.main_trace ht]

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem expansion [FiniteDimensional ℝ (even (realForm r))]
    (ht : T.NegativeComplement) (hd : 6 ≤ Module.finrank ℚ V) (e d x y : Space V) :
    realTrace (D.direct hp h) (D.reverse hp h) e d x y =
      D.coeff D.delta * D.back D.delta *
        (Module.finrank ℝ (even (realForm r)) / (4 : ℝ) *
          QuadraticMap.polar (realForm r) (D.iso hp h D.delta_sq x) y *
          QuadraticMap.polar (realForm r) (D.iso hp h D.delta_sq e) d) +
      D.coeff (-D.delta) * D.back (-D.delta) *
        (Module.finrank ℝ (even (realForm r)) / (4 : ℝ) *
          QuadraticMap.polar (realForm r) (D.iso hp h D.neg_sq x) y *
          QuadraticMap.polar (realForm r) (D.iso hp h D.neg_sq e) d) := by
  have hd' : 6 ≤ Module.finrank ℝ (Space V) := by
    simpa only [Space, Module.finrank_baseChange] using hd
  obtain ⟨E⟩ := Switch.axes (D.switch hp h) (D.switch_twice hp h) (D.trace_zero hp h) hd'
  change kernel e d x y (D.direct hp h) (D.reverse hp h) = _
  simp only [direct, reverse, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_zero E ht _ _ (D.first_cross hp h), cross_zero E ht _ _ (D.second_cross hp h),
    same_sign E ht, smul_eq_mul]
  ring

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions
