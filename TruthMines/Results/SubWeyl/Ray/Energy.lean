module

public import TruthMines.Results.SubWeyl.Ray.Poisson

/-!
# Residue energy on a translated rectangle

Every pair in one residue class has difference on the principal
sublattice. Its frame has volume divided by the index. The sum of the
squared coefficients over the whole rectangle costs volume plus index.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Finset

attribute [local instance] finiteRing

variable {B : Frame} {r s : ℝ}

def allowance (q : NonzeroIdeal) (B : Frame) (r s : ℝ) :=
  (4*(2*r)*(2*s)*(reduce q B).vol + 2)*Q q

theorem allowance_nn (q : NonzeroIdeal) (B : Frame) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ allowance q B r s := by
  have := (reduce q B).nonneg
  have := Q_pos q
  unfold allowance
  positivity

theorem fiber_bound (q : NonzeroIdeal) (hb : 0 < B.vol)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (T : Finset Points)
    (hw : ∀ z ∈ T, ∀ w ∈ T, z-w ∈ B.box fieldAngle (2*r) (2*s))
    (h : ∀ z ∈ T, ∀ w ∈ T, residue q z = residue q w) :
    (T.card:ℝ) ≤ 4*(2*r)*(2*s)*(reduce q B).vol + 2 := by
  classical
  by_cases ht : T.Nonempty
  · obtain ⟨w,hw'⟩ := ht
    have he : ∀ z ∈ T, ∃ y : Points, z-w = lat q y := by
      intro z hz
      obtain ⟨y,hy⟩ := (mk_eq q (point.symm z) (point.symm w)).mp (h z hz w hw')
      refine ⟨point y,?_⟩
      change _ = point (gen q * point.symm (point y))
      rw [point.symm_apply_apply,← hy,map_sub,point.apply_symm_apply,point.apply_symm_apply]
    choose! d hd using he
    have hi : Set.InjOn d T := by
      intro x hx y hy hh
      exact sub_left_inj.mp (by rw [hd x hx,hd y hy,hh])
    rw [← card_image_of_injOn hi]
    apply Frame.count (A := fieldAngle) (reduce_pos q hb) (by positivity) (by positivity)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hx' := hw x hx w hw'
    rw [hd x hx] at hx'
    exact ⟨by rw [← lat_left]; exact hx'.1,by rw [← lat_right]; exact hx'.2⟩
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
    have := (reduce q B).nonneg
    positivity

theorem mass_bound (c : Coeff) (hb : 0 < B.vol) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (T : Finset Points)
    (hw : ∀ z ∈ T, ∀ w ∈ T, z-w ∈ B.box fieldAngle (2*r) (2*s)) :
    (∑ z ∈ T, ‖c.val z‖^2) ≤ allowance c.modl B r s := by
  classical
  have hn := (reduce c.modl B).nonneg
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := residue c.modl) (fun z _ => mem_univ _)]
  unfold allowance
  refine le_trans ?_ (mul_le_mul_of_nonneg_left c.energy (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  let hT := T.filter (fun z => residue c.modl z = a)
  have hb' := fiber_bound c.modl hb hr hs hT
    (fun z hz w hw' => hw z (mem_filter.mp hz).1 w (mem_filter.mp hw').1)
    (fun z hz w hw' => (mem_filter.mp hz).2.trans (mem_filter.mp hw').2.symm)
  have he : ∀ z ∈ hT, ‖c.val z‖^2 = ‖c.a a‖^2 := by
    intro z hz
    rw [Coeff.val,(mem_filter.mp hz).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb' (sq_nonneg _)

theorem rectangle_diff {z w : Points} (hz : z ∈ B.box fieldAngle r s)
    (hw : w ∈ B.box fieldAngle r s) : z-w ∈ B.box fieldAngle (2*r) (2*s) := by
  constructor
  · rw [map_sub]
    exact (abs_sub _ _).trans (by linarith [hz.1,hw.1])
  · rw [map_sub]
    exact (abs_sub _ _).trans (by linarith [hz.2,hw.2])

theorem inside (c : Coeff) (hb : 0 < B.vol)
    {f g : ℝ → ℂ} (hf : Short f r) (hg : Short g s) :
    ‖∑' z, weighted c B f g z‖^2 ≤ allowance c.modl B r s *
      ((4*r*s*B.vol + 2)*(r*s)^2) := by
  let T := (Frame.finite fieldAngle hb r s).toFinset
  have hm (z : Points) : z ∈ T ↔ z ∈ B.box fieldAngle r s := Set.Finite.mem_toFinset _
  have he : ∀ z ∉ T, weighted c B f g z = 0 := by
    intro z hz
    by_contra hn
    exact hz ((hm z).mpr (weight_box hf hg (right_ne_zero_of_mul hn)))
  have hr := zero_le_one.trans hf.1
  have hs := zero_le_one.trans hg.1
  have hc := Frame.count hb hr hs (U := T) (A := fieldAngle) (fun z => (hm z).mp)
  rw [tsum_eq_sum he]
  refine (basicCS T c.val (weight fieldAngle B f g)).trans ?_
  refine mul_le_mul (mass_bound c hb hr hs T
    (fun z hz w hw => rectangle_diff ((hm z).mp hz) ((hm w).mp hw))) ?_
    (sum_nonneg fun _ _ => sq_nonneg _) (allowance_nn _ _ hr hs)
  refine (sum_le_sum (fun z _ => pow_le_pow_left₀ (norm_nonneg _)
    (weight_norm (A := fieldAngle) (B := B) hf hg z) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end TruthMines.Results.SubWeyl.Ray
