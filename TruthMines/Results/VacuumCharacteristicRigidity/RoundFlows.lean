module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two logarithmic flows and the transverse rays -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity
namespace Round
open ConeExample AtlasConnection
local notation "I₄" => 𝓘(ℝ, V)
local notation "∂₀" => AtlasConnection.chosenFlat (E := V) (M := V)
local notation "T" => axes 0
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ V

theorem path_rate {f g : ℝ → ℝ} {t u v : ℝ} (n : V)
    (df : HasDerivAt f u t) (dg : HasDerivAt g v t)
    (X : V) (h : -u • (T-n) + -v • (T+n) = X) :
    Moves (fun y => pt n (f y) (g y)) t X := by
  have e := (df.neg.smul_const (T-n)).add (dg.neg.smul_const (T+n))
  rw [h] at e
  exact hasMFDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_iff_hasFDerivAt.mp e)

theorem z_val {x : V} (hx : x ∈ tube) {b : ℝ} (bp : 0 < b) (h : q x = b^4) :
    z x = b := by
  have e := (fourth hx.1).trans h
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) bp.le e.le)
    (le_of_pow_le_pow_left₀ (by decide) (zpos hx.1).le e.ge)

variable {x : V}

def fall (x : V) (t : ℝ) := Real.exp (-t)*r x

theorem fall_rate (x : V) (t : ℝ) : HasDerivAt (fall x) (-fall x t) t := by
  have h := ((hasDerivAt_id' t).neg.exp).mul_const (r x)
  simp only [Pi.neg_apply,mul_neg,mul_one,neg_mul] at h
  exact h

theorem fall_bounds (hx : x ∈ tube) {t : ℝ} (ht : 0 ≤ t) :
    0 < fall x t ∧ fall x t ≤ 1/32 := by
  refine ⟨mul_pos (Real.exp_pos _) (rpos hx.1),?_⟩
  exact (mul_le_of_le_one_left (rpos hx.1).le (Real.exp_le_one_iff.mpr (by linarith))).trans hx.2.1

theorem cyl_flow (hx : x ∈ tube) (he : A.z x = width) (b : ℝ) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ∀ t ∈ Icc 0 b,
      γ t ∈ tube ∧ A.z (γ t) = width ∧ Moves γ t (A.cyl (γ t)) := by
  let g (t : ℝ) := width^4 * fall x t
  let γ (t : ℝ) := pt (outward x) (fall x t) (g t)
  have e : -w x = width^4 * r x := (div_eq_iff (rpos hx.1).ne').mp
    ((fourth hx.1).symm.trans (congrArg (fun y : ℝ => y^4) he))
  refine ⟨γ,?_,?_⟩
  · simp only [γ,g,fall,neg_zero,Real.exp_zero,one_mul,← e,unroll hx.1]
  intro t ht
  obtain ⟨hp,hb⟩ := fall_bounds hx ht.1
  have wp4 := pow_pos wp 4
  have k : Polar (γ t) (outward x) (fall x t) (g t) :=
    polar (time_zero _) (unit_out hx.1) hp hb (mul_pos wp4 hp) le_rfl
  have zt : A.z (γ t) = width :=
    z_val k.mem wp (k.qval.trans (mul_div_cancel_right₀ _ hp.ne'))
  refine ⟨k.mem,zt,path_rate _ (fall_rate x t) ((fall_rate x t).const_mul (width^4)) _ ?_⟩
  change (_ : V) = (r (γ t) • (T - outward (γ t)) : V) +
    ((A.z (γ t)^4 - 0) • (r (γ t) • (T + outward (γ t)) : V) : V)
  rw [zt,k.rn,k.direction]
  module

theorem inc_flow (hx : x ∈ tube) (b : ℝ) :
    ∃ (s : ℝ) (γ : ℝ → V), 0 ≤ s ∧ γ 0 = x ∧
      (∀ t ∈ Icc 0 s, γ t ∈ tube ∧ Moves γ t (A.inc (γ t))) ∧
      (A.z (γ s) = width ∨ b ≤ s) := by
  let γ (t : ℝ) := pt (outward x) (fall x t) (-w x)
  let s := Real.log (width^4/q x)
  have q0 := qpos hx.1
  have hp : 1 ≤ width^4/q x := (one_le_div q0).mpr hx.2.2
  have hs : 0 ≤ s := Real.log_nonneg hp
  have he : -w x = width^4 * fall x s := by
    rw [fall,Real.exp_neg,show Real.exp s = width^4/q x from
      Real.exp_log (zero_lt_one.trans_le hp),inv_div]
    have hw := wp.ne'
    have hr := (rpos hx.1).ne'
    rw [q]
    field_simp
  have k (t) (ht : t ∈ Icc 0 s) : Polar (γ t) (outward x) (fall x t) (-w x) := by
    obtain ⟨tp,tb⟩ := fall_bounds hx ht.1
    refine polar (time_zero _) (unit_out hx.1) tp tb
      (neg_pos.mpr (coord_bounds hx.1.1).2.1) ?_
    rw [he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg ht.2)) (rpos hx.1).le) (pow_pos wp 4).le
  refine ⟨s,γ,hs,?_,?_,Or.inl ?_⟩
  · simp only [γ,fall,neg_zero,Real.exp_zero,one_mul,unroll hx.1]
  · intro t ht
    refine ⟨(k t ht).mem,path_rate _ (fall_rate x t) (hasDerivAt_const t (-w x)) _ ?_⟩
    change _ = r (γ t) • (T - outward (γ t))
    rw [(k t ht).rn,(k t ht).direction,neg_neg,neg_zero,zero_smul,add_zero]
  · have e := k s ⟨hs,le_rfl⟩
    exact z_val e.mem wp (e.qval.trans ((div_eq_iff (fall_bounds hx hs).1.ne').mpr he))

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
