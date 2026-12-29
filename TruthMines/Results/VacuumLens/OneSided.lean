module

public import TruthMines.Results.VacuumLens.ExcludeExterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The single occupied side cannot contain a second corner
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
variable {e : Exterior}

private theorem singleShift (hb : e.B.sites = {e.h}) (t : ℝ) :
    e.B.shifted e.h t = e.B.energy/t := by
  simp [Chain.shifted,Chain.energy,hb,add_div]

/-- The lapse on the second corner bounds the entire opposite time moment.
The inequality is strict also for zero spin. -/
theorem Cut.energy_lt (p : e.Cut) (hb : e.B.sites = {e.h})
    {t : ℝ} (hi : t ∈ e.A.corners e.h) :
    e.B.energy < (t/e.A.lapse t)^2 := by
  have ht := p.length.trans_lt (p.left.corner_lt hi)
  have hr := p.left.positive _ hi
  have h₁ := p.left.shifted_upper hi
  rw [singleShift hb] at h₁
  refine lt_of_lt_of_le ((div_lt_iff₀ ht).mp h₁) ?_
  field_simp
  linarith only [p.length]

theorem Cut.one_side_theta (p : e.Cut) (hb : e.B.sites = {e.h}) :
    e.A.u/e.A.r ≤ 1-e.θ := by
  have hz : e.opposite = 0 := by simp [opposite,Chain.corners,hb]
  have hc := p.time_cost
  rw [hz,sub_zero,mul_one] at hc
  have := p.left.pos
  unfold θ Chain.u
  field_simp
  linarith only [hc]

theorem Cut.one_side_scale (p : e.Cut) (hb : e.B.sites = {e.h}) :
    (e.A.tip/e.A.r)*((1/e.A.r-1)*e.width) ≤ 1-(1/e.A.r-1)*e.A.u := by
  have hu := p.left.u_nonneg
  have hr := p.left.pos
  have hr' := p.left.lapse_lt p.far p.length
  have ht := p.length.trans_lt p.left.separated
  have hv : (1/e.A.r-1)*e.width ≤ 1-e.A.r := by
    unfold width
    rw [← mul_div_assoc,div_le_iff₀ p.left.one_u,sub_mul,one_div,inv_mul_cancel₀ hr.ne']
    linarith only [mul_nonneg hu (sub_nonneg.mpr hr'.le), one_mul e.A.r]
  have h₁ : 1-e.A.r ≤ 1-e.A.r^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left (hv.trans h₁) (div_pos ht hr).le
  have h₃ := p.one_side_theta hb
  unfold θ at h₃
  have hm : (1/e.A.r-1)*e.A.u = e.A.u/e.A.r-e.A.u := by ring
  rw [hm]
  linarith only [h₂,h₃,hu]

theorem Cut.one_side_spin (p : e.Cut) (hb : e.B.sites = {e.h}) :
    e.B.spin^2 ≤ (e.A.tip/e.A.r)*e.B.energy := by
  have hy : e.B.tip=e.h := mem_singleton.mp (hb ▸ p.far.tip_mem)
  have hu := p.left.u_nonneg
  have hr := p.left.pos
  have ht := p.length.trans_lt p.left.separated
  have he := p.far.energy_nonneg p.length
  have h₁ : e.θ ≤ 1 := by
    linarith only [div_nonneg hu hr.le,p.one_side_theta hb]
  have h₂ : (e.A.tip-e.h)*(1/e.A.r^2-1) = 1+e.B.energy/e.A.tip := by
    rw [← singleShift hb]
    exact p.left.lapse_eq _ p.left.tip_corner
  have h₃ : e.B.energy+e.h = (e.A.tip-e.h)*(e.θ/e.A.r-1) := by
    unfold θ
    field_simp at h₂ ⊢
    linarith only [h₂]
  have h₄ : e.B.energy+e.h ≤ e.A.tip/e.A.r := by
    rw [h₃]
    have hx := sub_pos.mpr p.left.separated
    linarith only [hx,mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hr.le) hx.le,
      div_nonneg p.length hr.le,sub_div e.A.tip e.h e.A.r,div_eq_mul_one_div (e.A.tip-e.h) e.A.r]
  have hc := p.far.spin_ceiling p.left p.length
  rw [hy] at hc
  linarith only [hc,mul_le_mul_of_nonneg_right h₄ he,
    mul_nonneg hr.le (mul_nonneg he (add_nonneg he p.length))]

theorem Cut.only_one (p : e.Cut) (hb : e.B.sites = {e.h}) :
    e.A.inside = {e.h} := by
  have hs : e.A.inside.Nonempty := ⟨e.h,p.left.horizon_inside⟩
  let t := e.A.inside.max' hs
  have hm : t ∈ e.A.inside := max'_mem _ hs
  have ht : ∀ i ∈ e.A.inside, i ≤ t := fun i hi => le_max' _ i hi
  rcases (ht _ p.left.horizon_inside).eq_or_lt with h|h
  · ext i
    rw [mem_singleton]
    exact ⟨fun hi => le_antisymm ((ht i hi).trans h.ge)
      (p.left.bounds _ (mem_erase.mp hi).2).1, fun hi => hi ▸ p.left.horizon_inside⟩
  have hi : t ∈ e.A.corners e.h := mem_erase.mpr ⟨h.ne',(mem_erase.mp hm).2⟩
  have ht' := p.length.trans_lt h
  have hr := p.left.pos
  have hd := div_pos (p.length.trans_lt p.left.separated) hr
  have hN : 0 < 1/e.A.r-1 := sub_pos.mpr ((lt_div_iff₀ hr).mpr
    (by simpa using p.left.lapse_lt p.far p.length))
  have hNs : (∑ i ∈ e.A.inside, e.k i^2)-e.k' e.h^2 ≤ e.A.α/e.A.r-1 := by
    have h₁ := p.derivatives.1
    simp only [slope11,Chain.corners,hb,erase_singleton,sum_empty] at h₁
    linarith only [h₁]
  obtain ⟨hn,hu,hl,hp⟩ := p.projections hm ht h hNs
  have scale := coneScale hr (p.left.lapse_lt p.far p.length).le e.A.α_pos e.A.α_le
    hN hn p.left.u_nonneg (P := e.A.p^2) rfl
    (by rw [sub_mul,one_div,inv_mul_cancel₀ hr.ne',one_mul]; linarith)
    (by rw [div_eq_mul_one_div e.A.α]; linarith) (p.one_side_scale hb)
  have low := lowerCone hn p.coneWidth_pos ht' p.inner_nonneg
    (div_pos ht' (p.left.positive _ hi)) hd e.A.α_pos scale hu hl hp
  exfalso
  exact (not_lt_of_ge (low.trans (p.one_side_spin hb)))
    (mul_lt_mul_of_pos_left (p.energy_lt hb hi) hd)

end Exterior

end TruthMines.Results.VacuumLens
