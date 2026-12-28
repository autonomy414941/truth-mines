module

public import TruthMines.Results.FewDistances.LargeRatio.NearCubeNorm

@[expose] public section

open scoped BigOperators
open Finset Filter Topology Matrix

namespace TruthMines.FewDistances.LargeRatio
namespace SWShortSeven
open SWNearCubeNorm
theorem positive_value_implies_unweighted_bound {L γ x : ℝ}
    (hL : 0<L) (hγ0 : 0≤γ) (hγ1 : γ≤1) (h : L≤γ*x) :
    L≤x := by
  have hx : 0<x := by
    by_contra! H
    have hh := mul_nonpos_of_nonneg_of_nonpos hγ0 H
    linarith
  exact h.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hγ1 hx.le)

theorem seven_class_mixed_sign_impossible
    {x y z lam L a₀ a₁ b₀ b₁ c₀ c₁ : ℝ}
    (hx : x≤0) (hx' : -1≤x) (hy : 0≤y) (hL : 1/2<L)
    (hb₀ : b₀≤0) (hb₁ : b₁≤0) (hc₀ : -1≤c₀ ∧ c₀≤0) (hc₁ : 0≤c₁ ∧ c₁≤1)
    (ha₀ : lam*c₀≤a₀) (ha₁ : (lam-1)*c₁≤a₁)
    (h₀ : L≤a₀*x+b₀*y+c₀*z) (h₁ : L≤a₁*x+b₁*y+c₁*z) :
    False := by
  have h0 : L≤(-c₀)*(lam*(-x)-z) := by
    have H₁ := mul_le_mul_of_nonpos_right ha₀ hx
    have H₂ := mul_nonpos_of_nonpos_of_nonneg hb₀ hy
    nlinarith only [H₁,H₂,h₀]
  have h1 : L≤c₁*((1-lam)*(-x)+z) := by
    have H₁ := mul_le_mul_of_nonpos_right ha₁ hx
    have H₂ := mul_nonpos_of_nonpos_of_nonneg hb₁ hy
    nlinarith only [H₁,H₂,h₁]
  have e₀ := positive_value_implies_unweighted_bound (by linarith : 0<L)
    (by linarith : 0≤-c₀) (by linarith : -c₀≤1) h0
  have e₁ := positive_value_implies_unweighted_bound (by linarith : 0<L) hc₁.1 hc₁.2 h1
  nlinarith only [e₀,e₁,hx',hL]

theorem seven_class_far_signs_cannot_coexist
    {L lam z₁ z₂ x₁ x₂ y₁ y₂ : ℝ}
    (hL : 1/2<L) (hlam0 : 0≤lam) (hlam1 : lam≤1)
    (hx₁ : L≤x₁) (hx₂ : L≤x₂) (hy₁ : L≤y₁) (hy₂ : L≤y₂)
    (hz₁ : L+(1-lam)*(x₁+y₁)≤z₁) (hz₂ : z₂≤ -L-lam*(x₂+y₂))
    (hz₁' : z₁≤1) (hz₂' : -1≤z₂) : False := by
  have hpos := mul_le_mul_of_nonneg_left (add_le_add hx₁ hy₁) (sub_nonneg.mpr hlam1)
  have hneg := mul_le_mul_of_nonneg_left (add_le_add hx₂ hy₂) hlam0
  nlinarith only [hpos,hneg,hz₁,hz₂,hz₁',hz₂',hL]



def sevenPoints (lam : ℝ) : Set Point3 :=
  {p | p=(0,0,lam) ∨ p=(1,0,0) ∨ p=(1,0,1) ∨ p=(0,1,0) ∨
    p=(0,1,1) ∨ p=(1,1,0) ∨ p=(1,1,1)}

def eval3 (a b c : ℝ) (p : Point3) : ℝ :=
  a*p.1 + b*p.2.1 + c*p.2.2

def SevenLinearData (lam x y z L : ℝ) : Prop :=
  ∀ P∈sevenPoints lam, ∃ a b c : ℝ,
    |a|≤1 ∧ |b|≤1 ∧ |c|≤1 ∧ L≤eval3 a b c (x,y,z) ∧
    ∀ Q∈sevenPoints lam, eval3 a b c Q≤eval3 a b c P

theorem seven_point_supports_100 {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L) :
    ∃ a b c : ℝ, |a|≤1 ∧ b≤0 ∧ (-1≤c ∧ c≤0) ∧
      lam*c≤a ∧ L≤a*x+b*y+c*z := by
  obtain ⟨a,b,c,ha,_,hc,ht,hmax⟩ := hs (1,0,0) (by simp [sevenPoints])
  have hb := hmax (1,1,0) (by simp [sevenPoints])
  have hc' := hmax (1,0,1) (by simp [sevenPoints])
  have hlam := hmax (0,0,lam) (by simp [sevenPoints])
  norm_num [eval3] at hb hc' hlam ht
  exact ⟨a,b,c,ha,by linarith,⟨(abs_le.mp hc).1,by linarith⟩,
    by linarith,ht⟩

theorem seven_point_supports_101 {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L) :
    ∃ a b c : ℝ, |a|≤1 ∧ b≤0 ∧ (0≤c ∧ c≤1) ∧
      (lam-1)*c≤a ∧ L≤a*x+b*y+c*z := by
  obtain ⟨a,b,c,ha,_,hc,ht,hmax⟩ := hs (1,0,1) (by simp [sevenPoints])
  have hb := hmax (1,1,1) (by simp [sevenPoints])
  have hc' := hmax (1,0,0) (by simp [sevenPoints])
  have hlam := hmax (0,0,lam) (by simp [sevenPoints])
  norm_num [eval3] at hb hc' hlam ht
  exact ⟨a,b,c,ha,by linarith,⟨by linarith,(abs_le.mp hc).2⟩,
    by linarith,ht⟩

theorem seven_points_eliminate_mixed_sign {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L)
    (hx : x≤0) (hx' : -1≤x) (hy : 0≤y) (hL : 1/2<L) : False := by
  obtain ⟨a₀,b₀,c₀,_,hb₀,hc₀,ha₀,h₀⟩ := seven_point_supports_100 hs
  obtain ⟨a₁,b₁,c₁,_,hb₁,hc₁,ha₁,h₁⟩ := seven_point_supports_101 hs
  exact seven_class_mixed_sign_impossible hx hx' hy hL hb₀ hb₁ hc₀ hc₁ ha₀ ha₁ h₀ h₁


theorem seven_points_positive_x_bound {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L) (hx : 0≤x) (hy : 0≤y) : L≤x := by
  rcases le_total 0 z with hz|hz
  · obtain ⟨a,b,c,ha,hb,hc,_,H⟩ := seven_point_supports_100 hs
    have hax := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hx
    have hby := mul_nonpos_of_nonpos_of_nonneg hb hy
    have hcz := mul_nonpos_of_nonpos_of_nonneg hc.2 hz
    nlinarith only [H,hax,hby,hcz]
  · obtain ⟨a,b,c,ha,hb,hc,_,H⟩ := seven_point_supports_101 hs
    have hax := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hx
    have hby := mul_nonpos_of_nonpos_of_nonneg hb hy
    have hcz := mul_nonpos_of_nonneg_of_nonpos hc.1 hz
    nlinarith only [H,hax,hby,hcz]


def swapXY (p : Point3) : Point3 := (p.2.1,p.1,p.2.2)

theorem swapXY_seven {lam : ℝ} {p : Point3} (hp : p∈sevenPoints lam) :
    swapXY p∈sevenPoints lam := by
  rcases hp with h|h|h|h|h|h|h <;> rw [h] <;> simp [swapXY,sevenPoints]

theorem seven_data_swap {lam x y z L : ℝ} (hs : SevenLinearData lam x y z L) :
    SevenLinearData lam y x z L := by
  intro P hP
  obtain ⟨a,b,c,ha,hb,hc,ht,hm⟩ := hs (swapXY P) (swapXY_seven hP)
  refine ⟨b,a,c,hb,ha,hc,?_,?_⟩
  · simp only [eval3] at ht ⊢
    linarith
  · intro Q hQ
    have H := hm (swapXY Q) (swapXY_seven hQ)
    simp only [eval3,swapXY] at H ⊢
    linarith

theorem seven_points_eliminate_both_nonpositive {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L) (hx : x≤0) (hy : y≤0)
    (hL : 0<L) : False := by
  rcases le_total 0 z with hz|hz
  · obtain ⟨a,b,c,_,_,_,ht,hm⟩ := hs (1,1,0) (by simp [sevenPoints])
    have ha := hm (0,1,0) (by simp [sevenPoints])
    have hb := hm (1,0,0) (by simp [sevenPoints])
    have hc := hm (1,1,1) (by simp [sevenPoints])
    norm_num [eval3] at ht ha hb hc
    have Ha := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤a) hx
    have Hb := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤b) hy
    have Hc := mul_nonpos_of_nonpos_of_nonneg (by linarith : c≤0) hz
    linarith
  · obtain ⟨a,b,c,_,_,_,ht,hm⟩ := hs (1,1,1) (by simp [sevenPoints])
    have ha := hm (0,1,1) (by simp [sevenPoints])
    have hb := hm (1,0,1) (by simp [sevenPoints])
    have hc := hm (1,1,0) (by simp [sevenPoints])
    norm_num [eval3] at ht ha hb hc
    have Ha := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤a) hx
    have Hb := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤b) hy
    have Hc := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤c) hz
    linarith

theorem seven_xy_bounds {lam x y z L : ℝ} (hs : SevenLinearData lam x y z L)
    (hx : -1≤x) (hy : -1≤y) (hL : 1/2<L) : L≤x ∧ L≤y := by
  have h₁ : 0≤x := by
    by_contra! H
    rcases le_total 0 y with hY|hY
    · exact seven_points_eliminate_mixed_sign hs H.le hx hY hL
    · exact seven_points_eliminate_both_nonpositive hs H.le hY (by linarith)
  have h₂ : 0≤y := by
    by_contra! H
    exact seven_points_eliminate_mixed_sign (seven_data_swap hs) H.le hy h₁ hL
  exact ⟨seven_points_positive_x_bound hs h₁ h₂,
    seven_points_positive_x_bound (seven_data_swap hs) h₂ h₁⟩


theorem seven_z_branches {lam x y z L : ℝ}
    (hs : SevenLinearData lam x y z L)
    (hx : -1≤x) (hy : -1≤y) (hL : 1/2<L) :
    L+(1-lam)*(x+y)≤z ∨ z≤ -L-lam*(x+y) := by
  have ⟨hxl,hyl⟩ := seven_xy_bounds hs hx hy hL
  have hx0 : 0≤x := by linarith
  have hy0 : 0≤y := by linarith
  obtain ⟨a,b,c,_,_,hc,ht,hm⟩ := hs (0,0,lam) (by simp [sevenPoints])
  rcases le_total 0 c with hc0|hc0
  · left
    have ha := hm (1,0,1) (by simp [sevenPoints])
    have hb := hm (0,1,1) (by simp [sevenPoints])
    norm_num [eval3] at ha hb ht
    have hax := mul_le_mul_of_nonneg_right ha hx0
    have hby := mul_le_mul_of_nonneg_right hb hy0
    have H : L≤c*(z-(1-lam)*(x+y)) := by nlinarith only [hax,hby,ht]
    have H' := positive_value_implies_unweighted_bound (by linarith : 0<L)
      hc0 (abs_le.mp hc).2 H
    linarith
  · right
    have ha := hm (1,0,0) (by simp [sevenPoints])
    have hb := hm (0,1,0) (by simp [sevenPoints])
    norm_num [eval3] at ha hb ht
    have hax := mul_le_mul_of_nonneg_right ha hx0
    have hby := mul_le_mul_of_nonneg_right hb hy0
    have H : L≤(-c)*(-z-lam*(x+y)) := by nlinarith only [hax,hby,ht]
    have H' := positive_value_implies_unweighted_bound (by linarith : 0<L)
      (neg_nonneg.mpr hc0) (by linarith [(abs_le.mp hc).1]) H
    linarith


theorem seven_two_far_directions_are_close
    {lam L x₁ y₁ z₁ x₂ y₂ z₂ : ℝ}
    (hlam : 0≤lam ∧ lam≤1) (hL : 1/2<L)
    (H₁ : SevenLinearData lam x₁ y₁ z₁ L) (H₂ : SevenLinearData lam x₂ y₂ z₂ L)
    (hx₁ : -1≤x₁ ∧ x₁≤1) (hy₁ : -1≤y₁ ∧ y₁≤1) (hz₁ : -1≤z₁ ∧ z₁≤1)
    (hx₂ : -1≤x₂ ∧ x₂≤1) (hy₂ : -1≤y₂ ∧ y₂≤1) (hz₂ : -1≤z₂ ∧ z₂≤1) :
    |x₁-x₂|≤1-L ∧ |y₁-y₂|≤1-L ∧ |z₁-z₂|≤1-L := by
  have ⟨ax,ay⟩ := seven_xy_bounds H₁ hx₁.1 hy₁.1 hL
  have ⟨bx,by'⟩ := seven_xy_bounds H₂ hx₂.1 hy₂.1 hL
  refine ⟨abs_le.mpr ⟨by linarith [hx₁.2,hx₂.2],by linarith [hx₁.2,hx₂.2]⟩,
    abs_le.mpr ⟨by linarith [hy₁.2,hy₂.2],by linarith [hy₁.2,hy₂.2]⟩,?_⟩
  have Hs₁ : 0≤x₁+y₁ := by linarith
  have Hs₂ : 0≤x₂+y₂ := by linarith
  rcases seven_z_branches H₁ hx₁.1 hy₁.1 hL with p|n <;>
    rcases seven_z_branches H₂ hx₂.1 hy₂.1 hL with p'|n'
  · have h₁ := mul_nonneg (sub_nonneg.mpr hlam.2) Hs₁
    have h₂ := mul_nonneg (sub_nonneg.mpr hlam.2) Hs₂
    exact abs_le.mpr ⟨by linarith [hz₁.2,hz₂.2],by linarith [hz₁.2,hz₂.2]⟩
  · exact (seven_class_far_signs_cannot_coexist hL hlam.1 hlam.2
      ax bx ay by' p n' hz₁.2 hz₂.1).elim
  · exact (seven_class_far_signs_cannot_coexist hL hlam.1 hlam.2
      bx ax by' ay p' n hz₂.2 hz₁.1).elim
  · have h₁ := mul_nonneg hlam.1 Hs₁
    have h₂ := mul_nonneg hlam.1 Hs₂
    exact abs_le.mpr ⟨by linarith [hz₁.1,hz₂.1],by linarith [hz₁.1,hz₂.1]⟩


theorem seven_no_two_far_representatives
    {lam L x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} (N : Point3 → ℝ)
    (hlam : 0≤lam ∧ lam≤1) (hL : 1/2<L)
    (H₁ : SevenLinearData lam x₁ y₁ z₁ L) (H₂ : SevenLinearData lam x₂ y₂ z₂ L)
    (hx₁ : -1≤x₁ ∧ x₁≤1) (hy₁ : -1≤y₁ ∧ y₁≤1) (hz₁ : -1≤z₁ ∧ z₁≤1)
    (hx₂ : -1≤x₂ ∧ x₂≤1) (hy₂ : -1≤y₂ ∧ y₂≤1) (hz₂ : -1≤z₂ ∧ z₂≤1)
    (hhom : ∀ c x y z, N (c*x,c*y,c*z)= |c| * N (x,y,z))
    (hcube : ∀ x y z, |x|≤1/2 → |y|≤1/2 → |z|≤1/2 → N (x,y,z)≤1)
    (hsep : N (x₁-x₂,y₁-y₂,z₁-z₂)=1) : False := by
  have ⟨hx,hy,hz⟩ := seven_two_far_directions_are_close hlam hL H₁ H₂ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
  let c := 1-L+1/2
  have hc₀ : 0<c := by
    dsimp [c]
    linarith [abs_nonneg (x₁-x₂)]
  have hc₁ : c<1 := by dsimp [c]; linarith
  have bound {v : ℝ} (hv : |v|≤1-L) : |v/c|≤1/2 := by
    rw [abs_div,abs_of_pos hc₀]
    apply (div_le_iff₀ hc₀).mpr
    dsimp [c]
    linarith
  have H := hcube ((x₁-x₂)/c) ((y₁-y₂)/c) ((z₁-z₂)/c)
    (bound hx) (bound hy) (bound hz)
  have E := hhom c ((x₁-x₂)/c) ((y₁-y₂)/c) ((z₁-z₂)/c)
  have hc : ∀ x : ℝ, c*(x/c)=x := by
    intro x
    field_simp
  rw [hc,hc,hc,abs_of_pos hc₀,hsep] at E
  have HH := mul_le_mul_of_nonneg_left H hc₀.le
  linarith

theorem seven_data_from_far_supports
    {lam Rx Ry Rz bx by' bz ax ay az R : ℝ} (hR : 0<R)
    (hdir : (Rx,Ry,Rz)=((ax-bx)/R,(ay-by')/R,(az-bz)/R))
    (h : ∀ P∈sevenPoints lam, ∃ a b c : ℝ,
      |a|≤1 ∧ |b|≤1 ∧ |c|≤1 ∧
      eval3 a b c (P.1-bx,P.2.1-by',P.2.2-bz)=R ∧
      |eval3 a b c (P.1-ax,P.2.1-ay,P.2.2-az)|≤1 ∧
      ∀ Q∈sevenPoints lam, eval3 a b c (Q.1-bx,Q.2.1-by',Q.2.2-bz)≤R) :
    SevenLinearData lam Rx Ry Rz (1-1/R) := by
  rcases Prod.mk.inj hdir with ⟨rfl,H⟩
  rcases Prod.mk.inj H with ⟨rfl,rfl⟩
  intro P hP
  obtain ⟨a,b,c,ha,hb,hc,hp,hs,hm⟩ := h P hP
  refine ⟨a,b,c,ha,hb,hc,?_,?_⟩
  · have hUpper := (abs_le.mp hs).2
    simp only [eval3] at hp hUpper ⊢
    have ht : a*((ax-bx)/R)+b*((ay-by')/R)+c*((az-bz)/R) =
        (a*(ax-bx)+b*(ay-by')+c*(az-bz))/R := by ring
    rw [ht]
    apply (le_div_iff₀ hR).2
    have HH : (1-1/R)*R=R-1 := by
      rw [sub_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt hR)]
    rw [HH]
    linarith
  · intro Q hQ
    have HQ := hm Q hQ
    simp only [eval3] at hp HQ ⊢
    linarith


theorem eval3_of_linear (f : Point3 →ₗ[ℝ] ℝ) (v : Point3) :
    eval3 (f (1,0,0)) (f (0,1,0)) (f (0,0,1)) v = f v := by
  have h : v=v.1 • (1,0,0)+v.2.1 • (0,1,0)+v.2.2 • (0,0,1) := by
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  calc
    _ = f (v.1 • (1,0,0)+v.2.1 • (0,1,0)+v.2.2 • (0,0,1)) := by
      simp only [eval3,map_smul,map_add,smul_eq_mul]
      ring
    _ = f v := congrArg f h.symm

theorem seven_data_from_normed_configuration
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (A B : Point3) {lam R : ℝ} (hR : 0<R)
    (hax : ‖T (1,0,0)‖≤1) (hay : ‖T (0,1,0)‖≤1) (haz : ‖T (0,0,1)‖≤1)
    (hshort : ∀ P∈sevenPoints lam, ‖T (P-A)‖≤1)
    (hlong : ∀ P∈sevenPoints lam, ‖T (P-B)‖=R) :
    SevenLinearData lam ((A.1-B.1)/R) ((A.2.1-B.2.1)/R) ((A.2.2-B.2.2)/R) (1-1/R) := by
  apply seven_data_from_far_supports hR rfl
  intro P hP
  obtain ⟨g,hg,hgp⟩ := exists_dual_vector'' ℝ (T (P-B))
  let f := g.toLinearMap.comp T
  have hbound (v : Point3) : |f v|≤‖T v‖ := by
    change |g (T v)|≤‖T v‖
    rw [← Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_right hg (norm_nonneg (T v))
    rw [one_mul] at hh
    exact (g.le_opNorm _).trans hh
  refine ⟨f (1,0,0), f (0,1,0), f (0,0,1),
    (hbound _).trans hax,(hbound _).trans hay,(hbound _).trans haz, ?_, ?_, ?_⟩
  · change eval3 _ _ _ (P-B)=R
    rw [eval3_of_linear]
    exact hgp.trans (hlong P hP)
  · change |eval3 _ _ _ (P-A)|≤1
    rw [eval3_of_linear]
    exact (hbound _).trans (hshort P hP)
  · intro Q hQ
    change eval3 _ _ _ (Q-B)≤R
    rw [eval3_of_linear]
    exact (le_abs_self _).trans ((hbound _).trans_eq (hlong Q hQ))


theorem seven_point_normed_configuration_excludes_two_representatives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (A B C : Point3) {lam R : ℝ}
    (hlam : 0≤lam ∧ lam≤1) (hR : 2<R) (hA : A∈sevenPoints lam)
    (hax : ‖T (1,0,0)‖≤1) (hay : ‖T (0,1,0)‖≤1) (haz : ‖T (0,0,1)‖≤1)
    (hout : ∀ v : Point3, |v.1|≤‖T v‖ ∧ |v.2.1|≤‖T v‖ ∧ |v.2.2|≤‖T v‖)
    (hin : ∀ x y z, |x|≤1/2 → |y|≤1/2 → |z|≤1/2 → ‖T (x,y,z)‖≤1)
    (hs : ∀ P∈sevenPoints lam, ‖T (P-A)‖≤1)
    (hB : ∀ P∈sevenPoints lam, ‖T (P-B)‖=R)
    (hC : ∀ P∈sevenPoints lam, ‖T (P-C)‖=R)
    (hBC : ‖T (C-B)‖=R) : False := by
  have hR0 : 0<R := by linarith
  have hL : 1/2<1-1/R := by
    have h := (div_lt_iff₀ hR0).2 (show (1:ℝ)<(1/2)*R by linarith)
    linarith
  let D (U V : Point3) : Point3 :=
    ((U.1-V.1)/R,(U.2.1-V.2.1)/R,(U.2.2-V.2.2)/R)
  have eD (U V : Point3) : D U V=R⁻¹ • (U-V) := by
    ext <;> simp [D,Prod.smul_mk,Prod.sub_def,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have unit (U V : Point3) (hh : ‖T (U-V)‖=R) : ‖T (D U V)‖=1 := by
    rw [eD,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hR0.le),
      hh,inv_mul_cancel₀ (ne_of_gt hR0)]
  have hBdir := seven_data_from_normed_configuration T A B hR0 hax hay haz hs hB
  have hCdir := seven_data_from_normed_configuration T A C hR0 hax hay haz hs hC
  obtain ⟨b₁,b₂,b₃⟩ := hout (D A B)
  obtain ⟨c₁,c₂,c₃⟩ := hout (D A C)
  rw [unit A B (hB A hA)] at b₁ b₂ b₃
  rw [unit A C (hC A hA)] at c₁ c₂ c₃
  have hhom (c x y z : ℝ) : ‖T (c*x,c*y,c*z)‖=|c| * ‖T (x,y,z)‖ := by
    change ‖T (c • (x,y,z))‖=_
    rw [map_smul,norm_smul,Real.norm_eq_abs]
  have he : D A B-D A C=D C B := by
    ext <;> simp [D,Prod.sub_def,div_eq_mul_inv] <;> ring
  have hsep : ‖T (D A B-D A C)‖=1 := by
    rw [he]
    exact unit C B hBC
  exact seven_no_two_far_representatives (fun p => ‖T p‖) hlam hL hBdir hCdir
    (abs_le.mp b₁) (abs_le.mp b₂) (abs_le.mp b₃)
    (abs_le.mp c₁) (abs_le.mp c₂) (abs_le.mp c₃) hhom hin hsep


/-- An actual seven-point near-cube class admits at most one other short
class when the normalized long length exceeds two. -/
theorem seven_short_class_from_near_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (Ti : Function.Injective T) (Ts : Function.Surjective T)
    (o : E) (P : Fin 7 → E) (t R : ℝ) (ht : 0≤t ∧ t≤1) (hR : 2<R)
    (shape : Set.range P=(fun x : Point3=>o+T x) '' sevenCorners t)
    (U : ∀ i j,i≠j → ‖P i-P j‖=1)
    (B C : E) (PB : ∀ i,‖P i-B‖=R) (PC : ∀ i,‖P i-C‖=R)
    (BC : ‖C-B‖=R) : False := by
  classical
  obtain ⟨B',B'E⟩ := Ts (B-o)
  obtain ⟨C',C'E⟩ := Ts (C-o)
  have idx (p : Point3) (hp : p∈sevenCorners t) : ∃ i,P i=o+T p := by
    have H : o+T p∈Set.range P := by rw [shape];exact ⟨p,hp,rfl⟩
    exact H
  have unit (p) (hp : p∈sevenCorners t) (q) (hq : q∈sevenCorners t) (ne : p≠q) :
      ‖T (p-q)‖=1 := by
    obtain ⟨i,I⟩ := idx p hp
    obtain ⟨j,J⟩ := idx q hq
    have ij : i≠j := by
      intro E
      apply ne
      apply Ti
      exact add_left_cancel (I.symm.trans ((congrArg P E).trans J))
    have H := U i j ij
    rw [I,J] at H
    convert H using 2
    rw [map_sub]
    abel
  have ⟨ax,ay,az,outer,inner⟩ := seven_near_cube_axes_and_box T ht unit
  have M : sevenPoints t=sevenCorners t := rfl
  let A : Point3 := (1,0,0)
  have a : A∈sevenPoints t := by simp [A,sevenPoints]
  refine seven_point_normed_configuration_excludes_two_representatives T A B' C' ht hR a
    ax.le ay.le az.le outer inner ?_ ?_ ?_ ?_
  · intro p hp
    rw [M] at hp
    by_cases N : p=A
    · simp [N]
    exact (unit _ hp _ (M ▸ a) N).le
  · intro p hp
    rw [M] at hp
    obtain ⟨i,I⟩ := idx p hp
    rw [map_sub,B'E]
    convert PB i using 2
    rw [I]
    abel
  · intro p hp
    rw [M] at hp
    obtain ⟨i,I⟩ := idx p hp
    rw [map_sub,C'E]
    convert PC i using 2
    rw [I]
    abel
  · rw [map_sub,B'E,C'E]
    convert BC using 2 <;> abel

end SWShortSeven
end TruthMines.FewDistances.LargeRatio
