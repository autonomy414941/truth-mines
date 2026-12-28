module

public import TruthMines.Results.VacuumLens.Budgets
public import TruthMines.Results.VacuumLens.Second
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incompatibility of two outer corners for a single horizon
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Exterior
variable {e : Exterior}

theorem Regular.positive (p : e.Regular)
    {t : ℝ} (ht : ∀ i ∈ e.A.inside, i ≤ t) :
    0 < e.coneNorm ∧ 0 < e.innerEnergy := by
  have h₀ := p.length.trans (ht _ p.left.horizon_inside)
  have h₁ := (sq_nonneg _).trans_lt p.spin_sq_gt
  have h₂ := h₁.trans_le (p.inner_bound ht)
  have h₃ := p.inner_nonneg
  have h₄ := p.coneWidth_pos
  have h₅ := pos_of_mul_pos_left h₂ (by positivity)
  exact ⟨h₅,pos_of_mul_pos_left (pos_of_mul_pos_right h₂ h₅.le) (by positivity)⟩

private theorem adjacent (p : e.Regular)
    (ht : ∀ i ∈ e.A.inside, i ≤ e.h) : False := by
  obtain ⟨hN,hE⟩ := p.positive ht
  have hr := p.left.pos
  have hr' := p.left.lapse_lt p.far p.length
  have hu := p.left.u_pos p.right
  have hT := p.energy_pos
  have h₁ : e.coneNorm*e.A.r ≤ 1-e.A.r := by
    have h₂ : e.coneNorm*e.A.r = e.A.α-e.A.r-e.A.r*(e.B.r*e.slope^2) := by
      unfold coneNorm
      field_simp
    rw [h₂]
    linarith only [e.A.α_le,mul_nonneg hr.le (mul_nonneg p.right.pos.le (sq_nonneg e.slope))]
  have h₂ : e.h ≤ e.A.r*e.B.energy := by
    linarith only [p.right.separated,(div_le_iff₀ p.right.pos).mp p.tip_le,
      mul_le_mul_of_nonneg_right p.orientation hT.le]
  refine closeAdjacent hE hr' hT ?_ (p.adjacent_small ht) p.spin_le_sq (p.inner_bound ht) ?_ ?_
  · linarith only [p.budget,p.inner_nonneg,p.scale_bounds.2.2.2]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hN.le,mul_le_mul_of_nonneg_right h₁ hT.le]
  · refine (mul_le_mul_of_nonneg_left p.width_bound hN.le).trans ?_
    unfold width
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [h₁,mul_pos (sub_pos.mpr hr') hu]

/-- Two projections at the same coordinate. N can be the full norm or
the sharper norm after removing the other extreme corner. -/
theorem Cut.projections (p : e.Cut) {t N : ℝ} (hm : t ∈ e.A.inside)
    (ht : ∀ i ∈ e.A.inside, i ≤ t) (hx : e.h < t)
    (hNs : (∑ i ∈ e.A.inside, e.k i^2) - e.k' e.h^2 ≤ N) :
    0 < N ∧ t ≤ e.A.u*(t/e.A.lapse t) ∧
    e.A.α*(t/e.A.lapse t) ≤ N*(t+e.coneWidth*e.innerEnergy) ∧
    (e.A.α*(t/e.A.lapse t)-N*t)*(t+e.coneWidth*e.innerEnergy) ≤ e.coneWidth*e.B.spin^2 := by
  have hi : t ∈ e.A.corners e.h := mem_erase.mpr ⟨hx.ne',(mem_erase.mp hm).2⟩
  have hr := p.left.positive _ hi
  have ht' := p.length.trans_lt hx
  have hw := p.coneWidth_pos
  obtain ⟨h₁,h₂⟩ := p.next hm ht hx
  have h₃ : e.A.α*(t/e.A.lapse t) ≤ t*e.k t^2 :=
    (show e.A.α*(t/e.A.lapse t) = t*(e.A.α/e.A.lapse t) by ring).trans_le
      (mul_le_mul_of_nonneg_left h₁ ht'.le)
  have h₄ := signedCoordinate e.A.inside e.A.time e.k e.B.jump (e.k' e.h)
    e.coneWidth hw p.inner_time p.inner_orthogonal hm
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right hNs (by positivity))
  have hN := pos_of_mul_pos_left (((div_pos e.A.α_pos hr).trans_le h₁).trans_le h₅) (by positivity)
  refine ⟨hN,?_,?_,?_⟩
  · rw [← mul_div_assoc, le_div_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_right h₂ ht'.le]
  · have h₆ : t*e.A.time t^2 ≤ e.innerEnergy :=
      (single_le_sum (f := fun i => i*e.A.time i^2) (fun _ hj =>
        mul_nonneg (p.length.trans (p.left.bounds _ (mem_erase.mp hj).2).1)
          (sq_nonneg _)) hm).trans (le_add_of_nonneg_right (sq_nonneg _))
    linarith only [h₃,mul_le_mul_of_nonneg_left h₅ ht'.le,
      mul_le_mul_of_nonneg_left h₆ (mul_pos hN hw).le]
  · have hE := p.inner_nonneg
    have hl : e.A.α*(t/e.A.lapse t)-N*t ≤ (e.k t^2-N)*t := by linarith only [h₃]
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    exact transverseEntry hw p.inner_time p.inner_orthogonal hm ht'
      (by simp [Chain.timed,hx.ne']) p.inner_nonneg
      (p.left.timed_time p.left.horizon_inside) p.inner_moment
      (p.left.timed_bound p.length p.left.horizon_inside (erase_subset _ _) ht) hNs hN

private theorem second (p : e.Regular) {t : ℝ} (hm : t ∈ e.A.inside)
    (ht : ∀ i ∈ e.A.inside, i ≤ t) (hx : e.h < t) : False := by
  obtain ⟨hN,hE⟩ := p.positive ht
  have hi : t ∈ e.A.corners e.h := mem_erase.mpr ⟨hx.ne',(mem_erase.mp hm).2⟩
  have hr := p.left.positive _ hi
  have ht' := p.length.trans_lt hx
  obtain ⟨_,hu,hl,hproj⟩ := p.projections hm ht hx p.inner_norm
  have hc : 0 < e.capacity :=
    pos_of_mul_pos_right ((add_pos_of_pos_of_nonneg hN (sub_nonneg.mpr e.A.α_le)).trans_le
      p.norm_loss) e.A.α_pos.le
  have h₀ : e.capacity*e.A.r ≤ 1 := by
    have h₁ := p.left.pos
    have h₂ := p.right.pos
    unfold capacity
    rw [sub_mul,sub_mul,one_div,inv_mul_cancel₀ h₁.ne',one_mul]
    linarith only [h₁,mul_nonneg (mul_nonneg h₂.le (sq_nonneg e.slope)) h₁.le]
  have scale := coneScale p.left.pos (p.left.lapse_lt p.far p.length).le
    e.A.α_pos e.A.α_le hc hN p.left.u_nonneg (P := e.A.p^2) rfl h₀ p.norm_loss (p.c_eq hc).le
  exact closeSecond hN p.coneWidth_pos ht' hE (sub_pos.mpr p.right.separated) p.d_pos
    p.energy_pos (div_pos ht' hr) (p.c_lower hc) p.scale_bounds.2.1 p.budget
    p.scale_bounds.2.2.1 e.A.α_pos e.A.α_le scale hu hl (p.inner_bound ht) hproj p.spin_le_sq
    (p.lapse_next hi) (p.lapse_inner ht)

/-- No finite exterior pole system with a corner on each side is regular. -/
theorem noRegular (e : Exterior) : ¬e.Regular := by
  intro p
  have hs : e.A.inside.Nonempty := ⟨e.h,p.left.horizon_inside⟩
  let t := e.A.inside.max' hs
  have hm : t ∈ e.A.inside := max'_mem _ hs
  have ht : ∀ i ∈ e.A.inside, i ≤ t := fun i hi => le_max' _ i hi
  rcases (ht _ p.left.horizon_inside).eq_or_lt with h|h
  · exact adjacent p (h.symm ▸ ht)
  · exact second p hm ht h

end Exterior

end TruthMines.Results.VacuumLens
