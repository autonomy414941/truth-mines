module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionNormers
public import TruthMines.Results.FewDistances.ThreeDistance64.PaletteCells

/-! # Signed centers with different group translations stay separated -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def finiteMean (G : Finset E) : E :=
  ((G.card:ℝ)⁻¹) • ∑ y∈G,y

theorem sub_finiteMean_eq_mean_sub (G : Finset E) (hG : G.Nonempty) (x : E) :
    x-finiteMean G=((G.card:ℝ)⁻¹) • (∑ y∈G,(x-y)) := by
  have hcard : (G.card:ℝ)≠0 := by exact_mod_cast hG.card_ne_zero
  have hs : (∑ y∈G,(x-y))=(∑ _y∈G,x)-(∑ y∈G,y) := Finset.sum_sub_distrib (fun _ => x) id
  rw [finiteMean,hs,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,
    inv_mul_cancel₀ hcard,one_smul]

theorem norm_sub_finiteMean_le {G : Finset E} (hG : G.Nonempty) (x : E) :
    ‖x-finiteMean G‖≤(1/G.card:ℝ)*(∑ y∈G,‖x-y‖) := by
  rw [sub_finiteMean_eq_mean_sub G hG,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div]
  exact mul_le_mul_of_nonneg_left (norm_sum_le G (fun y => x-y)) (by positivity)

theorem eval_sub_mean_nonnegative {G : Finset E} (hG : G.Nonempty) (f : StrongDual ℝ E)
    {x : E} (hx : ∀ y∈G,f y≤f x) : 0≤f (x-finiteMean G) := by
  rw [sub_finiteMean_eq_mean_sub G hG,map_smul,map_sum,smul_eq_mul]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun y hy => by rw [map_sub]; exact sub_nonneg.mpr (hx y hy)))

theorem eval_sub_mean_nonpositive {G : Finset E} (hG : G.Nonempty) (f : StrongDual ℝ E)
    {x : E} (hx : ∀ y∈G,f x≤f y) : f (x-finiteMean G)≤0 := by
  rw [sub_finiteMean_eq_mean_sub G hG,map_smul,map_sum,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (Finset.sum_nonpos (fun y hy => by rw [map_sub]; exact sub_nonpos.mpr (hx y hy)))

/-- The translated signed center for a site in a full outer group. -/
noncomputable def twoScaleCenter (G : Finset E) (r t : ℝ) (x y : E) :=
  x+((1-t)/t) • (x-finiteMean G)+((1-r/t)/(2*r)) • (x-y)

theorem twoScaleCenter_eq_signed_plus_group_shift (G : Finset E) {r t : ℝ}
    (hr : r≠0) (ht : t≠0) (x y : E) :
    twoScaleCenter G r t x y=
      signedCenter (r/t) (r⁻¹ • x) (r⁻¹ • y)-((1-t)/t) • finiteMean G := by
  have h₀ : 1+(1-t)/t=1/t := by field_simp [ht]; ring
  have h₁ : r/t*r⁻¹=1/t := by field_simp [hr,ht]
  have h₂ : ((1-r/t)/2)*r⁻¹=(1-r/t)/(2*r) := by field_simp [hr,ht] <;> ring
  calc
    _ = (1/t) • x+((1-r/t)/(2*r)) • (x-y)-((1-t)/t) • finiteMean G := by
      unfold twoScaleCenter
      rw [← h₀]
      module
    _ = _ := by
      rw [signedCenter,← smul_sub,smul_smul,smul_smul,h₁,h₂]

/-- Center translation is constant within a group, so the metric-cell
separation at the middle distance remains valid for two different sites. -/
theorem twoScaleCenter_same_group_separated (G : Finset E) {r t : ℝ}
    (hr : 0<r) (hrt : r≤t) {x y u v : E}
    (hxu : ‖x-u‖=t) (hyu : ‖y-u‖=t) (hxv : ‖x-v‖=t) :
    1≤‖twoScaleCenter G r t x y-twoScaleCenter G r t u v‖ := by
  have ht := hr.trans_le hrt
  rw [twoScaleCenter_eq_signed_plus_group_shift G hr.ne' ht.ne',
    twoScaleCenter_eq_signed_plus_group_shift G hr.ne' ht.ne']
  rw [show ∀ a b c : E,a-c-(b-c)=a-b from fun _ _ _ => by abel]
  have h₁ : 1≤t/r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hrt)
  have h₂ (A B : E) (h : ‖A-B‖=t) : ‖r⁻¹ • A-r⁻¹ • B‖=t/r := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le),h,div_eq_inv_mul]
  have hrho : (1+(0:ℝ))/(t/r+0)=r/t := by field_simp [hr.ne',ht.ne'] <;> ring
  rw [← hrho]
  exact signedCenter_pair_separation h₁ (by norm_num)
    ((h₂ x u hxu).ge) (by rw [h₂ y u hyu,h₂ x u hxu,add_zero])
    (by rw [h₂ x v hxv,h₂ x u hxu,add_zero])

/-- A normer for a diameter pair sees the entire displacement on
each endpoint's own side. Thus all such centers, even with
different group translations, preserve the unit separation. -/
theorem twoScaleCenter_cross_group_separated {S : Set E} {G H : Finset E}
    (hG : G.Nonempty) (hH : H.Nonempty) (hGS : ∀ y∈G,y∈S) (hHS : ∀ y∈H,y∈S)
    (hDiam : ∀ y∈S,∀ z∈S,‖y-z‖≤1) {r t : ℝ} (hr : 0<r) (hrt : r≤t) (ht : t≤1)
    {x y u v : E} (hx : x∈G) (hy : y∈G) (hu : u∈H) (hv : v∈H) (hxu : ‖x-u‖=1) :
    1≤‖twoScaleCenter G r t x y-twoScaleCenter H r t u v‖ := by
  let a := (1-t)/t
  let b := (1-r/t)/(2*r)
  have htp := hr.trans_le hrt
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr ht) htp.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr ((div_le_one htp).mpr hrt)) (by positivity)
  obtain ⟨f,hf,hfN⟩ := exists_dual_vector'' ℝ (x-u)
  have hf1 : f (x-u)=1 := by
    change f (x-u)=‖x-u‖ at hfN
    exact hfN.trans hxu
  have hX (z : E) (hz : z∈S) : f z≤f x := by
    have h := (dual_eval_le f hf (z-u)).trans (hDiam z hz u (hHS u hu))
    rw [map_sub] at h
    rw [map_sub] at hf1
    linarith only [h,hf1]
  have hU (z : E) (hz : z∈S) : f u≤f z := by
    have h := (dual_eval_le f hf (x-z)).trans (hDiam x (hGS x hx) z hz)
    rw [map_sub] at h
    rw [map_sub] at hf1
    linarith only [h,hf1]
  have hG' := eval_sub_mean_nonnegative hG f (fun z hz => hX z (hGS z hz))
  have hH' := eval_sub_mean_nonpositive hH f (fun z hz => hU z (hHS z hz))
  have hY : 0≤f (x-y) := by rw [map_sub]; exact sub_nonneg.mpr (hX y (hGS y hy))
  have hV : f (u-v)≤0 := by rw [map_sub]; exact sub_nonpos.mpr (hU v (hHS v hv))
  have hEval : f (twoScaleCenter G r t x y-twoScaleCenter H r t u v)=
      f (x-u)+a*f (x-finiteMean G)+b*f (x-y)-a*f (u-finiteMean H)-b*f (u-v) := by
    simp only [twoScaleCenter,map_sub,map_add,map_smul,smul_eq_mul,a,b]
    ring
  have hL : 1≤f (twoScaleCenter G r t x y-twoScaleCenter H r t u v) := by
    linarith only [hEval,hf1,mul_nonneg ha hG',mul_nonneg hb hY,mul_nonpos_of_nonneg_of_nonpos ha hH',
      mul_nonpos_of_nonneg_of_nonpos hb hV]
  exact hL.trans (dual_eval_le f hf _)

/-- The displacement of a center is at most one if its two-scale
balanced mean estimate holds and t is at least one third. -/
theorem twoScaleCenter_displacement_le_one {G : Finset E} {r t : ℝ} {x y : E}
    (hr : 0<r) (hrt : r≤t) (ht : t≤1) (hT : 1/3≤t)
    (hM : ‖x-finiteMean G‖≤(12*t+3*r)/16) (hxy : ‖x-y‖≤r) :
    ‖twoScaleCenter G r t x y-x‖≤1 := by
  have htp := hr.trans_le hrt
  let a := (1-t)/t
  let b := (1-r/t)/(2*r)
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr ht) htp.le
  have hb : 0≤b := div_nonneg (sub_nonneg.mpr ((div_le_one htp).mpr hrt)) (by positivity)
  have hEq : twoScaleCenter G r t x y-x=a • (x-finiteMean G)+b • (x-y) := by
    change x+a • (x-finiteMean G)+b • (x-y)-x=_
    abel
  have hnum : a*((12*t+3*r)/16)+b*r=1+(4*(1-3*t)-(r/t)*(5+3*t))/16 := by
    unfold a b
    field_simp [hr.ne',htp.ne'] <;> ring
  rw [hEq]
  calc
    _ ≤ ‖a • (x-finiteMean G)‖+‖b • (x-y)‖ := norm_add_le _ _
    _ = a*‖x-finiteMean G‖+b*‖x-y‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*((12*t+3*r)/16)+b*r := add_le_add (mul_le_mul_of_nonneg_left hM ha) (mul_le_mul_of_nonneg_left hxy hb)
    _ ≤ 1 := by
      rw [hnum]
      have hp := mul_nonneg (div_nonneg hr.le htp.le) (by linarith only [hT] : 0≤5+3*t)
      linarith only [hp,hT]

end TruthMines.FewDistances.ThreeDistance64
