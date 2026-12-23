module

public import TruthMines.OddRamifiedKugaSatake.Turn
public import TruthMines.OddRamifiedKugaSatake.SimpleMaps
public import TruthMines.OddRamifiedKugaSatake.LiftIsometry

/-!
# Aligning a general isomorphism of K3-type Hodge structures

Pull back the second polarization and compose the target orthonormal
basis with a rotation. Its volume is unchanged. This reduces a general
Hodge isomorphism to aligned frames on the same vector space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

section Real

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

namespace Frame


variable {q' : QuadraticForm ℝ U} {P : Frame q} {T : Frame r}

theorem align_isometry (g : q'.IsometryEquiv r) (h : P.Morphism T g.toLinearEquiv.toLinearMap)
    (ht : T.NegativeComplement) :
    ∃ B : Frame q', Nonempty (P.Aligned B) ∧ B.NegativeComplement ∧
      Spin.evenEquiv g B.volume = T.volume := by
  have gi : Function.Injective g := g.injective
  obtain ⟨a, b, hx, hy⟩ := h.1
  change g P.x = a • T.x + b • T.y at hx
  change g P.y = (-b) • T.x + a • T.y at hy
  have hn : 0 < a ^ 2 + b ^ 2 := by
    by_contra! he
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    have hz : P.x = 0 := by
      apply gi
      rw [hx, ha, hb, zero_smul, zero_smul, add_zero, map_zero]
    have := P.first
    rw [hz, map_zero] at this
    exact zero_ne_one this
  let s := (Real.sqrt (a ^ 2 + b ^ 2))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hn)
  have hu : (s * a) ^ 2 + (s * b) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add]
    unfold s
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  let R := T.turn (s * a) (s * b) hu
  refine ⟨R.push g.symm, ⟨⟨s, hs, ?_, ?_, ?_⟩⟩, push_index (turn_index ht hu) g.symm, ?_⟩
  · change g.symm ((s * a) • T.x + (s * b) • T.y) = _
    apply gi
    rw [g.apply_symm_apply, map_smul, hx, smul_add, smul_smul, smul_smul]
  · change g.symm ((-(s * b)) • T.x + (s * a) • T.y) = _
    apply gi
    rw [g.apply_symm_apply, map_smul, hy, smul_add, smul_smul, smul_smul, mul_neg]
  · intro z ex ey
    obtain ⟨e₁, e₂⟩ := h.2 z ex ey
    change QuadraticMap.polar q' (g.symm R.x) z = 0 ∧ QuadraticMap.polar q' (g.symm R.y) z = 0
    rw [push_polar, push_polar]
    exact T.turn_perp hu (g z) e₁ e₂
  · rw [← volume_push, Spin.evenEquiv_symm, AlgEquiv.apply_symm_apply]
    exact T.turn_volume hu

end Frame

end Real


open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}


theorem align_pull (f : V ≃ₗ[ℚ] W) (h : HodgeMap P T f.toLinearMap)
    (ht : T.NegativeComplement) :
    ∃ B : Frame (realForm (r.comp f.toLinearMap)), Nonempty (P.Aligned B) ∧ B.NegativeComplement ∧
      Spin.evenEquiv (realLift (pull r f)) B.volume = T.volume :=
  Frame.align_isometry (P := P) (realLift (pull r f)) h ht
end Descent

end KS

end TruthMines.OddRamifiedKugaSatake
