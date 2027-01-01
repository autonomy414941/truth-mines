module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TraceDetection
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Obstruction
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TraceDifference

/-!
# Semiregularity annihilates the obstruction class

This is the obstruction assertion following Corollary 2.10 of
Bandiera–Lepri–Manetti, *L∞ liftings of semiregularity maps via
Chern–Simons classes*. The proof here goes directly through power
traces. It works for all small extensions, including non-principal
kernels, and for an arbitrary curved Lie ideal.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {P : Pair K R} {m J : Ideal B} {x : B ⊗[K] R} {k : ℕ} {τ : R →ₗ[K] K}

private theorem Test.power_zero (T : P.Test k τ) {v : B ⊗[K] R}
    (hv : v ∈ coefficients (⊤ : Ideal B) P.I) :
    extendedTrace B τ (v^(k+1)) = 0 := by
  have h : P.I^(k+1) ≤ P.I^(k+1)*⊤ := by
    intro z hz
    simpa only [mul_one] using Submodule.mul_mem_mul hz
      (show (1 : R) ∈ (⊤ : Submodule K R) from Submodule.mem_top)
  exact coefficients.trace_zero _ (fun _ hz => T.kills _ (h hz))
    (coefficients.pow hv (k+1))

private theorem Test.ideal_zero (T : P.Test k τ) {v : B ⊗[K] R}
    (hv : v ∈ coefficients (⊤ : Ideal B) P.I) :
    extendedTrace B τ (P.curvatureB B ^ k * v) = 0 := by
  have h := coefficients.mul (W := P.I^k * P.I)
    (coefficients.pow (P.curvature_mem B) k) hv (fun _ ha _ hb => Submodule.mul_mem_mul ha hb)
  rw [← pow_succ] at h
  apply coefficients.trace_zero _ _ h
  intro z hz
  apply T.kills
  simpa only [mul_one] using Submodule.mul_mem_mul hz
    (show (1 : R) ∈ (⊤ : Submodule K R) from Submodule.mem_top)

variable [CharZero K]

private theorem unique_div (K B : Type*) [Field K] [CharZero K] [CommRing B] [Algebra K B] :
    HasUniqueDiv B where
  nsmul_right_injective := by
    intro n hn a b e
    have h : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
    have h' : IsUnit (n : B) := by simpa using h.map (algebraMap K B)
    change n • a = n • b at e
    rw [nsmul_eq_mul, nsmul_eq_mul] at e
    exact h'.mul_left_cancel e

namespace Lift

/-- Every scalar trace sends the lifted defect, multiplied by the
k-th power of the curvature, to zero over B itself. -/
theorem trace_zero (h : P.Lift m J x) (T : P.Test k τ) :
    extendedTrace B τ (P.curvatureB B ^ k * P.defect x) = 0 := by
  let _ := unique_div K B
  obtain ⟨v,hv,z,hz,he⟩ := Submodule.mem_sup.mp h.equation
  let r := P.curvatureB B
  let a := r + P.defect x
  let b := r + v
  have ha : a - r ∈ coefficients m (⊤ : Submodule K R) := by
    rw [show a = r + P.defect x from rfl, add_sub_cancel_left]
    exact coefficients.mono le_rfl le_top (P.defect_degree h.point)
  have hab : a - b = z := by
    unfold a b
    rw [← he, add_sub_add_left_eq_sub, add_sub_cancel_left]
  have hb : b - r ∈ coefficients m (⊤ : Submodule K R) := by
    have e := Submodule.sub_mem _ ha
      (show a - b ∈ coefficients m (⊤ : Submodule K R) from
        hab.symm ▸ coefficients.mono h.small.le le_rfl hz)
    rwa [sub_sub_sub_cancel_left] at e
  have ht := P.traceB B T.trace
  have ht' := (P.curvedB B).trace_twist_pow ht (a := x) (P.oddB h.point) (k+1)
  rw [P.twist_defect] at ht'
  have h₁ : extendedTrace B τ (a^(k+1)) = 0 := ht'.trans (T.power_zero (P.curvature_mem B))
  have h₂ : extendedTrace B τ (b^(k+1)) = 0 :=
    T.power_zero (Submodule.add_mem _ (P.curvature_mem B) hv)
  have e := trace_power_difference ht (P.curvedB B).even h.small.annihilated ha hb
    (hab.symm ▸ hz) k
  change extendedTrace B τ (a^(k+1)) - extendedTrace B τ (b^(k+1)) =
    (k+1) • extendedTrace B τ (r^k * (a-b)) at e
  rw [h₁, h₂, sub_zero, hab] at e
  rw [← he, mul_add, map_add, T.ideal_zero hv, zero_add]
  exact (unique_div K B).nsmul_right_injective (Nat.succ_ne_zero k)
    (e.symm.trans (smul_zero _).symm)

/-- **Annihilation of all small-extension obstructions.** The k-th
generalized semiregularity map kills every component of the actual
obstruction in H² of the quotient DG Lie algebra. -/
theorem sigma_obstruction (h : P.Lift m J x) (k : ℕ) (l : B →ₗ[K] K) :
    P.sigma k (h.obstruction l) = 0 := by
  refine P.sigma_eq_zero k (h.cycle l) ?_
  intro τ T
  change τ (P.F ^ k * extract B l (P.defect x)) = 0
  rw [P.extract_curve_mul B, extract_trace, h.trace_zero T, map_zero]

end Lift
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
