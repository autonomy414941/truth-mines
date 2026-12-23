module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingTrace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Semiregularity for a moving filtration

With a fixed differentiable model and a moving filtered ideal,
the horizontal Hodge condition on the curvature power is equivalent
to annihilation of the corresponding obstruction component. The
strictness hypothesis is an equality of subspaces on the coefficient
kernel.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B R V : Type*} [Field K] [CommRing B] [Algebra K B]
  [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]
  {P : Pair K R} {m J : Ideal B} {x z : B ⊗[K] R}

namespace MovingIdeal

/-- A subspace of the full de Rham complex over B containing exact
cochains and the (k+1)-st power traces of filtered curvature terms.
Strictness is a base-change identity for a linear subspace, in the
single relevant degree. -/
structure PeriodSpace (M : P.MovingIdeal J) (T : P.Trace V) (k : ℕ)
    (Q : QuotientData T.degree T.d) where
  sub : Submodule K (B ⊗[K] V)
  exact_mem : ∀ u, T.d.lTensor B u ∈ sub
  power_mem : ∀ r ∈ M.sub, r ∈ coefficients (⊤ : Ideal B) (P.degree 2) →
    T.tr.lTensor B (r^(k+1)) ∈ sub
  strict : sub ⊓ coefficients J (T.degree (2*(k:ℤ)+2)) =
    coefficients J (T.degree (2*(k:ℤ)+2) ⊓ Q.coboundaries (2*(k:ℤ)+2))

variable {M : P.MovingIdeal J} {T : P.Trace V} {k : ℕ}
  {Q : QuotientData T.degree T.d}

namespace Error

variable (h : M.Error m x z) (W : M.PeriodSpace T k Q)

include h in
theorem trace_degree :
    T.tr.lTensor B (P.curvatureB B^k * z) ∈ coefficients J (T.degree (2*(k:ℤ)+2)) := by
  refine coefficients.induction (p := fun w => T.tr.lTensor B w ∈
    coefficients J (T.degree (2*(k:ℤ)+2))) (h.inserted_degree k) ?_ ?_
  · intro b hb r hr
    rw [LinearMap.lTensor_tmul]
    exact coefficients.tmul hb (T.homogeneous _ _ hr)
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

variable [CharZero K]

include h in
/-- The linearized identity modulo the moving period space. -/
theorem discrepancy :
    T.tr.lTensor B (P.curvatureB B^(k+1)) -
      (k+1) • T.tr.lTensor B (P.curvatureB B^k * z) ∈ W.sub := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  let l := φ.comp W.sub.mkQ
  have hl (y) (hy : y ∈ W.sub) : l y = 0 := by
    rw [show l y = φ (W.sub.mkQ y) from rfl, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]
  change l (_ - _) = 0
  rw [map_sub,map_nsmul,sub_eq_zero]
  exact h.variation T k l (fun y => hl _ (W.exact_mem y))
    (fun r hr he => hl _ (W.power_mem r hr he))

include h in
theorem period_iff :
    T.tr.lTensor B (P.curvatureB B^(k+1)) ∈ W.sub ↔
      ∀ l : B →ₗ[K] K, T.tr (P.F^k * extract B l z) ∈ Q.coboundaries (2*(k:ℤ)+2) := by
  have e := h.discrepancy W
  have c : T.tr.lTensor B (P.curvatureB B^(k+1)) ∈ W.sub ↔
      (k+1) • T.tr.lTensor B (P.curvatureB B^k * z) ∈ W.sub := by
    constructor
    · intro hc
      simpa only [sub_sub_cancel] using W.sub.sub_mem hc e
    · intro hc
      simpa only [sub_add_cancel] using W.sub.add_mem e hc
  rw [c, ← Nat.cast_smul_eq_nsmul K, W.sub.smul_mem_iff
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
  have hz := h.trace_degree (T := T) (k := k)
  constructor
  · intro hs l
    have h' : T.tr.lTensor B (P.curvatureB B^k * z) ∈
        coefficients J (T.degree (2*(k:ℤ)+2) ⊓ Q.coboundaries (2*(k:ℤ)+2)) :=
      W.strict ▸ (show _ ∈ W.sub ⊓ coefficients J (T.degree (2*(k:ℤ)+2)) from ⟨hs,hz⟩)
    rw [P.extract_curve_mul B, ← extract_lTensor]
    exact (coefficients.extract_mem l h').2
  · intro hs
    have h' : T.tr.lTensor B (P.curvatureB B^k * z) ∈
        coefficients J (T.degree (2*(k:ℤ)+2) ⊓ Q.coboundaries (2*(k:ℤ)+2)) := by
      apply coefficients.of_extract (coefficients.mono le_rfl le_top hz)
      intro l
      refine ⟨coefficients.extract_mem l hz,?_⟩
      rw [extract_lTensor,← P.extract_curve_mul B]
      exact hs l
    rw [← W.strict] at h'
    exact h'.1

/-- The Hodge condition on the (k+1)-st power trace is equivalent to
annihilation of the error by the k-th central semiregularity map. -/
theorem hodge_iff (le : (T.target k).N ≤ Q.N) :
    T.tr.lTensor B (P.curvatureB B^(k+1)) ∈ W.sub ↔
      ∀ l, T.sigmaTo k Q le (h.obstruction l) = 0 := by
  rw [h.period_iff W]
  apply forall_congr'
  intro l
  rw [obstruction,T.sigmaTo_apply,smul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))),
    QuotientData.toH, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

include h in
/-- Under joint injectivity, the full set of Hodge period conditions
suffices for a lift across the small extension. -/
theorem lift_iff_hodge (Q : ℕ → QuotientData T.degree T.d)
    (W : ∀ k, M.PeriodSpace T k (Q k)) (le : ∀ k, (T.target k).N ≤ (Q k).N)
    (hinj : Function.Injective (fun a : P.lieQuotient.H 2 =>
      fun k => T.sigmaTo k (Q k) (le k) a)) :
    (∃ y ∈ coefficients J (P.degree 1), curvature P (x-y) ∈ M.sub) ↔
      ∀ k, T.tr.lTensor B (P.curvatureB B^(k+1)) ∈ (W k).sub := by
  rw [h.lift_iff]
  constructor
  · intro hu k
    apply (h.hodge_iff (W k) (le k)).mpr
    intro l
    rw [hu,map_zero]
  · intro he l
    apply hinj
    funext k
    exact ((h.hodge_iff (W k) (le k)).mp (he k) l).trans (map_zero _).symm

end Error
end MovingIdeal
end TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
