module

public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reverse Schwarz in the genuine Lorentzian cone

The index-one positivity of the timelike perpendicular complement gives
the reverse Cauchy--Schwarz inequality and its exact equality case for
nonzero future causal vectors, including null directions. These are the
pointwise inequalities used in the local proper-time maximization theorem.
-/

@[expose] public noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {x : M}
local notation "V" => TangentSpace I x

private theorem scaled_perpendicular (G : LorentzianMetric I M) (u v : V) :
    let A := G.form x u u
    let K := G.form x u v
    let w := A • v-K • u
    G.form x u w = 0 ∧
      G.form x w w = A*(A*G.form x v v-K^2) := by
  dsimp
  constructor
  · simp only [map_sub,map_smul,smul_eq_mul]
    ring
  · simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,G.symmetric x v u]
    ring

omit [IsManifold I ∞ M] in
private theorem proportional_of_scaled {u v : V} {a b : ℝ} (ha : a ≠ 0)
    (h : a • v-b • u = 0) : v = (b/a) • u := by
  calc
    v = a⁻¹ • (a • v) := by rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    _ = a⁻¹ • (b • u) := congrArg (fun z : V => a⁻¹ • z) (sub_eq_zero.mp h)
    _ = (b/a) • u := by rw [smul_smul,div_eq_mul_inv,mul_comm]

/-- Squared reverse Schwarz when the first vector is causal. The second
vector need not be causal, and the degenerate null case is included. -/
theorem reverse_schwarz_square (G : LorentzianMetric I M) {u v : V}
    (hu : G.form x u u ≤ 0) :
    G.form x u u * G.form x v v ≤ (G.form x u v)^2 := by
  by_cases h : G.form x u u < 0
  · let A := G.form x u u
    let K := G.form x u v
    let w := A • v-K • u
    have orth := (G.scaled_perpendicular u v).1
    have formula := (G.scaled_perpendicular u v).2
    have nonneg : 0 ≤ G.form x w w := by
      by_cases hw : w = 0
      · simp [hw]
      exact (ObserverFrame.positive_perpendicular G h hw orth).le
    change G.form x w w = A*(A*G.form x v v-K^2) at formula
    change A*G.form x v v ≤ K^2
    by_contra! bad
    have neg := mul_neg_of_neg_of_pos h (sub_pos.mpr bad)
    rw [formula] at nonneg
    exact neg.not_ge nonneg
  · have hz := le_antisymm hu (le_of_not_gt h)
    rw [hz,zero_mul]
    exact sq_nonneg _

/-- The native Lorentzian reverse Cauchy--Schwarz inequality. -/
theorem reverse_schwarz (G : LorentzianMetric I M) {t u v : V}
    (ht : G.form x t t < 0) (hu : G.FutureCausalAt t u) (hv : G.FutureCausalAt t v) :
    Real.sqrt (-G.form x u u)*Real.sqrt (-G.form x v v) ≤ -G.form x u v := by
  let L := Real.sqrt (-G.form x u u)*Real.sqrt (-G.form x v v)
  let R := -G.form x u v
  have Ln : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have Rn : 0 ≤ R := neg_nonneg.mpr (G.future_pair_nonpos ht hu hv)
  have e : L^2 = G.form x u u*G.form x v v := by
    dsimp [L]
    rw [mul_pow,Real.sq_sqrt (neg_nonneg.mpr hu.1),Real.sq_sqrt (neg_nonneg.mpr hv.1)]
    ring
  have sq : L^2 ≤ R^2 := by
    rw [e]
    simpa [R] using G.reverse_schwarz_square hu.1
  change L ≤ R
  by_contra! h
  have plus : 0 < L+R := by linarith
  nlinarith [mul_pos (sub_pos.mpr h) plus]

/-- Equality in reverse Schwarz for nonzero future causal vectors is
equivalent to positive proportionality, including when they are null. -/
theorem reverse_schwarz_eq_iff (G : LorentzianMetric I M) {t u v : V}
    (ht : G.form x t t < 0) (hu : G.FutureCausalAt t u) (hv : G.FutureCausalAt t v)
    (un : u ≠ 0) (vn : v ≠ 0) :
    (Real.sqrt (-G.form x u u)*Real.sqrt (-G.form x v v) = -G.form x u v) ↔
      ∃ a : ℝ, 0 < a ∧ v = a • u := by
  constructor
  · intro equal
    have H := congrArg (fun s : ℝ => s^2) equal
    rw [mul_pow,Real.sq_sqrt (neg_nonneg.mpr hu.1),Real.sq_sqrt (neg_nonneg.mpr hv.1)] at H
    have eq : G.form x u u*G.form x v v = (G.form x u v)^2 := by nlinarith [H]
    by_cases timelike : G.form x u u < 0
    · let A := G.form x u u
      let K := G.form x u v
      let w := A • v-K • u
      have orth := (G.scaled_perpendicular u v).1
      have formula := (G.scaled_perpendicular u v).2
      have w0 : w = 0 := by
        by_contra! nw
        have pos := ObserverFrame.positive_perpendicular G timelike nw orth
        change G.form x w w = A*(A*G.form x v v-K^2) at formula
        change A*G.form x v v = K^2 at eq
        rw [formula,eq,sub_self,mul_zero] at pos
        exact (lt_irrefl 0) pos
      have orient := G.pair_neg_of_future ht ht ht hu un
      have mix := G.pair_neg_of_future ht timelike orient hv vn
      exact ⟨K/A,div_pos_of_neg_of_neg mix timelike,proportional_of_scaled timelike.ne w0⟩
    · have zero := le_antisymm hu.1 (le_of_not_gt timelike)
      rw [zero,zero_mul] at eq
      have mix : G.form x u v = 0 := by nlinarith [eq]
      let a := -G.form x t u
      let b := -G.form x t v
      have ap : 0 < a := neg_pos.mpr (G.pair_neg_of_future ht ht ht hu un)
      have bp : 0 < b := neg_pos.mpr (G.pair_neg_of_future ht ht ht hv vn)
      let w := a • v-b • u
      have orth : G.form x t w = 0 := by
        simp only [w,map_sub,map_smul,smul_eq_mul,a,b]
        ring
      have sq : G.form x w w = a^2*G.form x v v := by
        simp only [w,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,G.symmetric x v u,mix,zero]
        ring
      have w0 : w = 0 := by
        by_contra! nw
        have pos := ObserverFrame.positive_perpendicular G ht nw orth
        rw [sq] at pos
        exact pos.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hv.1)
      exact ⟨b/a,div_pos bp ap,proportional_of_scaled ap.ne' w0⟩
  · rintro ⟨a,ap,rfl⟩
    have h : -(a*(a*G.form x u u)) = a^2*(-G.form x u u) := by ring
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [h,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq_eq_abs,abs_of_pos ap]
    calc
      _ = a*(Real.sqrt (-G.form x u u))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (neg_nonneg.mpr hu.1)]; ring

end TruthMines.Core.Geometry.Lorentzian.LorentzianMetric
