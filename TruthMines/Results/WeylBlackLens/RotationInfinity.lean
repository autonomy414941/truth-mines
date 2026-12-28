module

public import TruthMines.Results.WeylBlackLens.FlatSectors
public import TruthMines.Results.WeylBlackLens.Rotating
public import TruthMines.Results.WeylBlackLens.StaticExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rescaling the bounded angular coefficients at spatial infinity
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace ExtremeMP

open Weyl.Asymptotic

variable {ι : Type*} {l : Filter ι} {R r t : ι → ℝ} {v : ℝ}

theorem Angular.cont (A : Angular) : Continuous A.val := by unfold val; fun_prop
theorem Angular.slope_cont (A : Angular) : Continuous A.slope := by unfold slope; fun_prop

theorem scale_add (a : ℝ) (M N : Mat) :
    currentScale a (M+N) = currentScale a M + currentScale a N := by
  ext i j
  simp only [currentScale,Matrix.add_apply]
  split <;> ring

theorem scale_smul (a d : ℝ) (M : Mat) :
    currentScale a (d • M) = d • currentScale a M := by
  ext i j
  simp only [currentScale,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

theorem scale_fixed (a t : ℝ) :
    currentScale a D = D ∧ currentScale a (E - t • D) = E - t • D ∧
    currentScale a (column.val t) = column.val t := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [currentScale,D,E,column,Angular.val]

theorem error_limit {f : ι → ℝ} {g : ι → Mat} {L : Mat}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 L))
    (h : Tendsto (fun q => R q * f q) l (𝓝 0)) :
    Tendsto (fun q => currentScale (R q) (f q • g q)) l (𝓝 0) := by
  apply of_entries
  intro i j
  simp only [currentScale,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  split
  · simpa only [zero_mul,mul_assoc] using! h.mul (entries hg i j)
  simpa only [zero_mul] using! hf.mul (entries hg i j)

theorem clock_limit (hr : Tendsto r l atTop) (hR : Tendsto R l atTop) (ht : Tendsto t l (𝓝 v))
    (h : Tendsto (fun q => r q / R q) l (𝓝 1)) :
    Tendsto (fun q => metricScale (R q) (G (r q) (t q))) l
      (𝓝 (diagonal ![-1,(1-v)/2,(1+v)/2])) := by
  have ha : Tendsto (fun q => (r q+2)/R q) l (𝓝 1) := by
    simpa only [add_div,add_zero] using! h.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hR)
  have he : Tendsto (fun q => H (r q) • spin.val (t q)) l (𝓝 0) := by
    have hb := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right l 2 hr)
    simpa only [zero_smul] using! hb.smul ((spin.cont.tendsto v).comp ht)
  have hc : Tendsto (fun q => metricScale (R q) (H (r q) • spin.val (t q))) l (𝓝 0) := by
    apply of_entries
    intro i j
    have h₁ := entries he i j
    simp only [metricScale,Matrix.zero_apply] at h₁ ⊢
    split
    · exact h₁.div_atTop hR
    exact h₁
  have ht' := ((ha.div_const 2).smul ((ht.smul_const E).const_add D)).const_add clock
  have hm : clock + (1/2:ℝ) • (D + v • E) + 0 =
      diagonal ![-1,(1-v)/2,(1+v)/2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [clock,D,E] <;> ring
  rw [← hm]
  apply (ht'.add hc).congr
  intro z
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricScale,G,clock,D,E] <;> ring

end ExtremeMP

/-! ## Asymptotic limits of both equal-spin currents -/

namespace ExtremeMP

variable {ι : Type*} {l : Filter ι} {R r t : ι → ℝ} {v : ℝ}

theorem scaled_current (hr : Tendsto r l atTop) (hR : Tendsto R l atTop) (ht : Tendsto t l (𝓝 v))
    (h : Tendsto (fun q => r q / R q) l (𝓝 1)) :
    Tendsto (fun q => currentScale (R q) ((r q)⁻¹ • P (r q) (t q))) l (𝓝 D) ∧
    Tendsto (fun q => currentScale (R q) (Q (r q) (t q))) l (𝓝 (E - v • D)) := by
  have ha : Tendsto (fun q => (r q+2)/R q) l (𝓝 1) := by
    simpa only [add_div,add_zero] using! h.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hR)
  have hb : Tendsto (fun q => R q * H (r q)) l (𝓝 1) := by
    simpa only [H,one_div,← div_eq_mul_inv,inv_div,inv_one] using! ha.inv₀ one_ne_zero
  have hd : Tendsto (fun q => H (r q)) l (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right l 2 hr)
  constructor
  · have hk : Tendsto (fun q => (r q)⁻¹*(r q-2)) l (𝓝 1) := by
      have hx := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hr).const_sub 1
      rw [sub_zero] at hx
      apply hx.congr'
      filter_upwards [hr.eventually (eventually_gt_atTop 0)] with q hq
      field_simp
    have hz := hr.inv_tendsto_atTop.mul hd
    rw [zero_mul] at hz
    have he := error_limit (R := R) hz
      ((drag.slope_cont.tendsto v).comp ht)
    have hf : Tendsto (fun q => R q*((r q)⁻¹*H (r q))) l (𝓝 0) := by
      simpa only [Pi.inv_apply,zero_mul,one_mul,mul_zero,mul_assoc,mul_left_comm,mul_comm] using!
        hb.mul hr.inv_tendsto_atTop
    have hu := (hk.smul_const D).add
      (hr.inv_tendsto_atTop.smul ((column.cont.tendsto v).comp ht))
    have h₁ := he (by simpa using! hf)
    rw [one_smul,zero_smul,add_zero] at hu
    have hc := hu.add h₁
    rw [add_zero] at hc
    apply hc.congr
    intro z
    simp only [P,smul_add,smul_smul,scale_add,scale_smul,(scale_fixed _ (t z)).1,
      (scale_fixed _ _).2.2,Pi.inv_apply,Function.comp_apply]
  have hz := hd.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hz
  have he := error_limit (R := R) hz ((drag.cont.tendsto v).comp ht)
  have hf : Tendsto (fun q => R q*H (r q)^2) l (𝓝 0) := by
    simpa only [sq,mul_assoc,mul_zero] using! hb.mul hd
  have h₁ := he (by simpa using! hf)
  have hc := ((ht.smul_const D).const_sub E).add h₁
  rw [add_zero] at hc
  apply hc.congr
  intro z
  rw [Q,scale_add,(scale_fixed _ _).2.1]
  rfl

theorem asymptotic : field.Asymptotic := by
  intro u v _ hs
  have hR : Tendsto Prod.fst (sector u v) atTop := tendsto_fst
  obtain ⟨hy,hx⟩ := Tangherlini.sector_limits u v
  have ha := Tangherlini.distance_ratio 0 hR hy hx hs
  obtain ⟨ht,hl⟩ := Tangherlini.focus_limits 0 hR hy hx hs
  have hr : Tendsto (fun q => rad 0 (location q)) (sector u v) atTop := by
    apply (ha.pos_mul_atTop zero_lt_one hR).congr'
    filter_upwards [hR.eventually (eventually_gt_atTop 0)] with q hq
    exact div_mul_cancel₀ _ hq.ne'
  obtain ⟨hp,hq⟩ := scaled_current hr hR ht ha
  refine ⟨clock_limit hr hR ht ha,?_,?_⟩
  · have lim := ((hl.pow 2).smul hp).sub (ht.smul hq)
    have he : u^2 • D - v • (E - v • D) = diagonal ![(0:ℝ),1+v,1-v] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D,E] <;> linarith
    rw [he] at lim
    apply lim.congr
    intro z
    simp only [field,radial,U,sub_eq_add_neg,← neg_smul,scale_add,scale_smul,
      div_eq_mul_inv,← mul_smul]
  have lim := ((hl.mul ht).smul hp).add (hl.smul hq)
  have he : (u*v) • D + u • (E - v • D) = diagonal ![(0:ℝ),-u,u] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,E] <;> ring
  rw [he] at lim
  apply lim.congr
  intro z
  simp only [field,axial,V,scale_add,scale_smul,div_eq_mul_inv,← mul_smul]

end ExtremeMP

end

end TruthMines.Results.WeylBlackLens
