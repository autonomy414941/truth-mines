module

public import TruthMines.Results.PairedPartitions.Averages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

variable {V : Type}

/-- The two elementary cycles and their central commutator. -/
structure Heis (X Y Z : Cycle V) : Prop where
  swap : ∀ a b v, Y.act b (X.act a v) = X.act a (Z.act (-(a*b)) (Y.act b v))
  other : ∀ b c v, Y.act b (Z.act c v) = Z.act c (Y.act b v)
  central : ∀ a c v, Z.act c (X.act a v) = X.act a (Z.act c v)

namespace Heis

variable {X Y Z : Cycle V} (h : Heis X Y Z)
include h

lemma middle {u : V → ℝ} (hu : X.av u = u) (a b : P) (v : V) :
    u (Y.act b (X.act a v)) = u (Z.act (-(a*b)) (Y.act b v)) := by
  rw [h.swap]
  exact hu ▸ X.av_shift u a _

lemma common {u : V → ℝ} (hu : X.av u = u) :
    X.av (Y.av (Z.av u)) = Y.av (Z.av u) := by
  have hx : X.av (Z.av u) = Z.av u := by
    apply X.av_fixed
    intro a v
    rw [Cycle.av_apply, Cycle.av_apply]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [h.central]
    conv_lhs => rw [← hu, X.av_shift, hu]
  apply X.av_fixed
  intro a v
  rw [Cycle.av_apply, Cycle.av_apply]
  congr 1
  exact sum_congr rfl fun b _ => (h.middle hx a b v).trans (Z.av_shift _ _ _)

lemma slice {u : V → ℝ} (hu : X.av u = u) (b : P) (v : V) :
    (∑ a, u (Y.act b (X.act a v))) =
      5 * Z.av u (Y.act b v) + if b = 0 then 5 * (u v - Z.av u v) else 0 := by
  by_cases hb : b = 0
  · subst b
    simp only [ite_true, Y.zero]
    have hi := congrFun hu v
    rw [Cycle.av_apply] at hi
    linarith only [hi]
  · rw [ite_eq_right hb, add_zero, Cycle.av_apply, mul_div_cancel₀ _ (by norm_num : (5:ℝ) ≠ 0)]
    refine Fintype.sum_equiv (Equiv.mulRight₀ (-b) (neg_ne_zero.mpr hb)) _ _ ?_
    intro a
    change _ = u (Z.act (a * -b) (Y.act b v))
    rw [mul_neg, h.middle hu]

/-- A five-element calculation. In a nonzero middle slice the central
parameter runs over the whole field. -/
lemma sandwich {u : V → ℝ} (hu : X.av u = u) :
    X.av (Y.av u) = Y.av (Z.av u) + (1/5 : ℝ) • (u - Z.av u) := by
  funext v
  rw [Cycle.av_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simp only [Y.av_apply, ← sum_div]
  rw [sum_comm, sum_congr rfl (fun b _ => h.slice hu b v), sum_add_distrib,
    ← mul_sum, Fintype.sum_ite_eq']
  ring

lemma center_fixed (u : V → ℝ) : Z.av (Y.av (Z.av u)) = Y.av (Z.av u) := by
  apply Z.av_fixed
  intro a v
  rw [Cycle.av_apply, Cycle.av_apply]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [h.other, Z.av_shift]

variable [Fintype V]

lemma short {u : V → ℝ} (hu : X.av u = u) (hz : Y.av (Z.av u) = 0) :
    5 * ip (Y.av u) (Y.av u) ≤ ip u u := by
  have hn := ip_nonneg (Z.av u)
  rw [Z.av_norm] at hn
  rw [Y.av_norm, show ip u (Y.av u) = ip u (X.av (Y.av u)) by rw [← X.av_symm, hu],
    h.sandwich hu, hz, zero_add, ip_smulR, ip_subR]
  linarith only [hn]

lemma angle {u v : V → ℝ} (hu : X.av u = u) (hv : Y.av v = v)
    (hz : Y.av (Z.av u) = 0) :
    2 * ip u v ≤ (9/20) * (ip u u + ip v v) := by
  have ha := ip_square (Y.av u) v (9/20)
  rw [Y.av_symm u v, hv] at ha
  linarith only [ha, h.short hu hz, ip_nonneg u]

lemma pair_sum {f : V → ℝ} (hz : Y.av (Z.av (X.av f)) = 0) :
    ip f (X.av f + Y.av f) ≤ 29/20 * ip f f := by
  have ha := h.angle (X.av_av f) (Y.av_av f) hz
  have hb := ip_square (X.av f + Y.av f) f (29/20)
  rw [ip_addL, ip_addR, ip_addR, ip_addL, X.av_norm, Y.av_norm,
    ip_comm (Y.av f) (X.av f), ip_comm (X.av f) f, ip_comm (Y.av f) f] at hb
  rw [X.av_norm, Y.av_norm] at ha
  rw [ip_addR]
  linarith only [ha, hb]

lemma residual {f : V → ℝ} (hz : Y.av (Z.av (X.av f)) = 0) :
    11/20 * ip f (X.err f + Y.err f) ≤
      ip (X.err f + Y.err f) (X.err f + Y.err f) := by
  have ha := h.pair_sum hz
  rw [ip_addR] at ha
  have hb := ip_square (X.err f + Y.err f) f (11/20)
  rw [ip_comm (X.err f + Y.err f) f] at hb
  have hc : ip f (X.err f + Y.err f) = 2 * ip f f - (ip f (X.av f) + ip f (Y.av f)) := by
    rw [ip_addR, X.err_apply, Y.err_apply, ip_subR, ip_subR]
    ring
  linarith only [ha, hb, hc]

/-- A pair of complementary projections has gap 11/20, even if they
have a large common kernel. -/
lemma pair (f : V → ℝ) :
    11/20 * ip f (X.err f + Y.err f) ≤
      ip (X.err f + Y.err f) (X.err f + Y.err f) := by
  let u := Y.av (Z.av (X.av f))
  have hx : X.av u = u := h.common (X.av_av f)
  have hy : Y.av u = u := Y.av_av _
  have hz : Z.av u = u := h.center_fixed _
  have he : X.err u = 0 := sub_eq_zero.mpr hx.symm
  have hf : Y.err u = 0 := sub_eq_zero.mpr hy.symm
  have hg : Y.av (Z.av (X.av (f - u))) = 0 := by
    rw [map_sub, hx, map_sub, hz, map_sub, hy]
    exact sub_self _
  have hr := h.residual hg
  rw [map_sub, map_sub, he, hf, sub_zero, sub_zero, ip_subL,
    ip_addR u, ← X.err_symm, ← Y.err_symm, he, hf, ip_zeroL, add_zero, sub_zero] at hr
  exact hr

end Heis

end TruthMines.Results.PairedPartitions
