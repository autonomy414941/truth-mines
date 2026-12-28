module
public import TruthMines.Results.VacuumCharacteristicRigidity.RoundGrid
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Angular Taylor estimates for the transported round coordinates -/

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


variable {x : V} {Z t s n : ℝ}

theorem factor_bounds (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4))
    (hs : s ∈ Icc 0 (2*z x^2)) (hn : n ∈ Icc 0 (z x^2)) :
    factor Z t s n ∈ Icc (1/2:ℝ) 2 := by
  have h := (pow_le_pow_left₀ (zpos hx.1).le (zbound hx) 2).trans
    (show width^2 ≤ 1/4 by norm_num [width,small])
  have h₁ : s^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hs.1 (by linarith [hs.2]) 2
  have h₂ : n^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hn.1 (by linarith [hn.2]) 2
  have hw : weight s n ≤ 3/2 := by unfold weight;linarith only [h₁,h₂]
  have hq := ht.2.trans (show width^4 ≤ 1/4 by norm_num [width,small])
  exact ⟨(le_div_iff₀ (weight_pos s n)).mpr (by linarith only [hw,hq]),
    (div_le_iff₀ (weight_pos s n)).mpr (by linarith only [weight_lower s n,ht.1])⟩

private theorem zero_first (Z t s : ℝ) : deriv (factor Z t s) 0 = 0 := by
  have h := (hasDerivAt_const (0:ℝ) (1-(Z^4-t))).div
    (weight_second s 0) (weight_pos s 0).ne'
  simpa using! h.deriv

private theorem round_error (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s : ℝ) :
    Grid.error (factor Z t s) 0 (z x^2) ≤ small*z x^3 := by
  rw [Grid.error,zero_first,zero_add,mul_zero,sub_zero]
  have h₁ := weight_pos s (z x^2)
  have h₀ := weight_pos s 0
  have he : factor Z t s (z x^2) - factor Z t s 0 =
      -((1-(Z^4-t))*(z x)^4/4/(weight s (z x^2)*weight s 0)) := by
    unfold factor
    field_simp
    unfold weight
    ring
  have zp := zpos hx.1
  have hw := one_le_mul_of_one_le_of_one_le (weight_lower s (z x^2)) (weight_lower s 0)
  have ha : 0 < 1-(Z^4-t) := sub_pos.mpr (ht.2.trans_lt wq)
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) hw).trans ?_
  have hb := (zbound hx).trans (show width ≤ small by norm_num [width,small])
  linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ z x^3 by positivity),
    mul_nonneg ht.1.le (show 0 ≤ z x^4 by positivity),show 0 ≤ z x^4 by positivity]

namespace Pole

variable (a : Pole)

theorem bend (hx : x ∈ tube) (ht : Z^4-t ∈ Ioc 0 (width^4)) (s : ℝ) :
    (a.grid x Z).Bend small (z x) t s := by
  have h := a.in_grid hx ht s 0
  have hz : ((a.grid x Z).val t s 0).w₂ = 0 := by
    change ratio _ * a.coeff a.j ((a.grid x Z).point t s 0) = 0
    rw [coeff,h.direction,a.proj_h₂,zero_div,mul_zero]
  have ep := sp
  have zp := zpos hx.1
  constructor
  · rw [hz,mul_zero]
    change deriv (fun _ => (0:ℝ)) s - deriv (factor Z t s) 0 = 0
    rw [zero_first,deriv_const,sub_zero]
  · rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero];exact ep.le
  · change Grid.error (fun _ => (0:ℝ)) s (z x^2) ≤ _
    simp [Grid.error]
    positivity
  · exact round_error hx ht s

theorem box (hx : x ∈ tube) (he : a.n = outward x)
    (hl : z x ≤ Z) (hu : Z ≤ width) :
    (a.grid x Z).Box flat ∂₀ observer A tube small (z x) Z x := by
  have zp := zpos hx.1
  have range (t : ℝ) (ht : t ∈ Icc 0 (Z^4-z x^4)) : Z^4-t ∈ Ioc 0 (width^4) :=
    ⟨by linarith only [ht.2,show 0 < z x^4 by positivity],
      (sub_le_self _ ht.1).trans (pow_le_pow_left₀ (zp.le.trans hl) hu 4)⟩
  refine ⟨?_,rfl,⟨rfl,le_refl _⟩,?_,fun _ ht s _ => a.bend hx (range _ ht) s,?_,?_,?_⟩
  · change pt (a.proj 0 0) (r x) ((Z^4-(Z^4-z x^4))*r x) = x
    rw [a.proj_center,he,sub_sub_cancel,fourth hx.1,q,div_mul_cancel₀ _ (rpos hx.1).ne',
      unroll hx.1]
  · intro t ht s hs n hn
    have et := range t ht
    have h := a.in_grid hx et s n
    have f := factor_bounds hx et hs hn
    exact ⟨h.mem,(fourth h.mem.1).trans (a.q_grid hx et s n),f,f,
      by simp [grid],a.adapted hx et s n⟩
  · change ContinuousOn (fun v : ℝ × ℝ => deriv (fun _ : ℝ => (0:ℝ)) v.1) _
    simp only [deriv_const]
    exact continuousOn_const
  · simp [Grid.error,A]
    have e := sp
    positivity
  · simp [Grid.error,A]
    have e := sp
    positivity

end Pole

theorem boxes (hx : x ∈ tube) :
    ∃ R : Grid V, R.Box flat ∂₀ observer A tube small (A.z x) (min (2*A.z x) width) x := by
  obtain ⟨a,h⟩ := pole_at _ (time_zero x) (unit_out hx.1)
  exact ⟨_,a.box hx h (le_min (by change z x ≤ 2*z x;linarith only [zpos hx.1]) (zbound hx)) (min_le_right _ _)⟩

end Round

end TruthMines.Results.VacuumCharacteristicRigidity
