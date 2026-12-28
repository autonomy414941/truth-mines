module

public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidTilt
public import TruthMines.Results.FewDistances.ThreeDistance64.DirectionArithmetic

/-! # Norm witnesses and the horizontal upper bound for a source pentad -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The five source marks, with apex and base labels still separate. -/
def bipyramidMarks (P : Fin 3 → E) (U D : E) : Set E :=
  Set.range P ∪ {U,D}

/-- A common source scale is not required to be the ambient diameter. -/
structure EquilateralBipyramid (P : Fin 3 → E) (U D : E) (r : ℝ) : Prop where
  pos : 0<r
  base_dist : ∀ i j,i≠j → ‖P i-P j‖=r
  base_upper : ∀ i,‖P i-U‖=r
  base_lower : ∀ i,‖P i-D‖=r
  apex_dist : ‖U-D‖=r

theorem EquilateralBipyramid.diameter {P : Fin 3 → E} {U D : E} {r : ℝ}
    (M : EquilateralBipyramid P U D r) :
    ∀ x∈bipyramidMarks P U D,∀ y∈bipyramidMarks P U D,‖x-y‖≤r := by
  intro x hx y hy
  simp only [bipyramidMarks,Set.mem_union,Set.mem_range,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with ⟨i,rfl⟩ | rfl | rfl <;> rcases hy with ⟨j,rfl⟩ | rfl | rfl
  · by_cases he : i=j
    · rw [he,sub_self,norm_zero]
      exact M.pos.le
    · exact (M.base_dist i j he).le
  · exact (M.base_upper i).le
  · exact (M.base_lower i).le
  · rw [norm_sub_rev]
    exact (M.base_upper j).le
  · rw [sub_self,norm_zero]
    exact M.pos.le
  · exact M.apex_dist.le
  · rw [norm_sub_rev]
    exact (M.base_lower j).le
  · rw [norm_sub_rev]
    exact M.apex_dist.le
  · rw [sub_self,norm_zero]
    exact M.pos.le

/-- A diameter normer normalized to have source values in the unit interval. -/
theorem unit_eval_on_frame {S : Set E} {a b : E} {r : ℝ}
    (hr : 0<r) (ha : a∈S) (hb : b∈S) (he : ‖a-b‖=r)
    (hdiam : ∀ x∈S,∀ y∈S,‖x-y‖≤r) :
    ∃ f : E →ₗ[ℝ] ℝ, f (a-b)=1 ∧ (∀ x,f x≤‖x‖/r) ∧
      ∀ x∈S,0≤f (x-b) ∧ f (x-b)≤1 := by
  obtain ⟨g,hg,hge⟩ := exists_dual_vector'' ℝ (a-b)
  let f : E →ₗ[ℝ] ℝ := r⁻¹ • g.toLinearMap
  have hf (x : E) : f x=g x/r := by simp [f,smul_eq_mul,div_eq_inv_mul]
  have hn (x : E) : f x≤‖x‖/r := by
    rw [hf]
    exact div_le_div_of_nonneg_right (dual_eval_le g hg x) hr.le
  have h1 : f (a-b)=1 := by
    change g (a-b) = ‖a-b‖ at hge
    rw [hf,hge,he,div_self hr.ne']
  refine ⟨f,h1,hn,?_⟩
  intro x hx
  have h1' : f (a-x)≤1 := (hn _).trans ((div_le_one hr).mpr (hdiam a ha x hx))
  have h2' : f (x-b)≤1 := (hn _).trans ((div_le_one hr).mpr (hdiam x hx b hb))
  have hfg : f (a-x)+f (x-b)=1 := by
    rw [← map_add,show (a-x)+(x-b)=a-b by abel,h1]
  exact ⟨by linarith only [h1',hfg],h2'⟩

/-- The two physical witnesses give the universal half-radius lower
bound in a standard orientation of the coefficient array. -/
theorem EquilateralBipyramid.norm_half_le_standard_direction
    {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {s z : ℝ} (hs : 1/2≤s) (hs' : s≤1) (hz : 0≤z) :
    r/2≤‖(P 0-P 1)-(1-s) • (P 2-P 1)+z • (U-D)‖ := by
  let e := (P 0-P 1)-(1-s) • (P 2-P 1)+z • (U-D)
  let F := bipyramidMarks P U D
  have hP (i : Fin 3) : P i∈F := Or.inl (Set.mem_range_self i)
  have hU : U∈F := Or.inr (by simp)
  have hD : D∈F := Or.inr (by simp)
  obtain ⟨f,hf,hfn,hfr⟩ := unit_eval_on_frame M.pos (hP 0) (hP 1)
    (M.base_dist 0 1 (by decide)) M.diameter
  have hfv : -1≤f (U-D) := by
    have hi := hfn (D-U)
    rw [norm_sub_rev D U,M.apex_dist,div_self M.pos.ne',
      show D-U=-(U-D) by abel,map_neg] at hi
    linarith only [hi]
  have hFirst : s-z≤‖e‖/r := by
    have he : f e=1-(1-s)*f (P 2-P 1)+z*f (U-D) := by
      simp only [e,map_add,map_sub,map_smul,smul_eq_mul]
      rw [← map_sub f (P 0) (P 1),← map_sub f (P 2) (P 1),← map_sub f U D,hf]
    have h1 := mul_le_mul_of_nonneg_left (hfr _ (hP 2)).2 (sub_nonneg.mpr hs')
    have h2 := mul_le_mul_of_nonneg_left hfv hz
    linarith only [h1,h2,he,hfn e]
  obtain ⟨g,hg,hgn,hgr⟩ := unit_eval_on_frame M.pos (hP 0) hD (M.base_lower 0) M.diameter
  let q := g (P 1-D)
  let p := g (P 2-D)
  let u := g (U-D)
  have hu := hgr U hU
  have hq := hgr _ (hP 1)
  have hp := hgr _ (hP 2)
  have hbal : β*u=lam 0+lam 1*q+lam 2*p := by
    have hh := B.lower_tilt_identity (fun _ => 0) (by simp)
    have hg' := congrArg (fun x : E => g x) hh
    simpa only [tiltAxis,zero_smul,Finset.sum_const_zero,add_zero,mul_zero,map_smul,
      smul_eq_mul,map_sum,Fin.sum_univ_three,map_add,hg,mul_one,q,p,u] using hg'
  have hsum := B.base_sum
  rw [Fin.sum_univ_three] at hsum
  have hmin : β≤lam 0+min (lam 1) (lam 2) := by
    rcases le_total (lam 1) (lam 2) with hh|hh
    · rw [min_eq_left hh]
      linarith only [B.apex_sum,hsum,B.base_le_up 2]
    · rw [min_eq_right hh]
      linarith only [B.apex_sum,hsum,B.base_le_up 1]
  have H := (base_pair_eval_le_apex_eval (lt_min (B.base_pos 1) (B.base_pos 2))
    hmin (B.base_le_down 1) hq.1 hp.1 hu.2 B.down_pos.le hbal).2
  have hSecond : 1+(z-s)*u≤‖e‖/r := by
    have h01 : g (P 0-P 1)=1-q := by
      rw [show P 0-P 1=(P 0-D)-(P 1-D) by abel,map_sub,hg]
    have h21 : g (P 2-P 1)=p-q := by
      rw [show P 2-P 1=(P 2-D)-(P 1-D) by abel,map_sub]
    have hEq : g e=(1-q)-(1-s)*(p-q)+z*u := by
      change g ((P 0-P 1)-(1-s) • (P 2-P 1)+z • (U-D))=_
      rw [map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h01,h21]
    have h1 := mul_le_mul_of_nonneg_left H (by linarith only [hs] : 0≤s)
    have h2 := mul_nonneg hp.1 (by linarith only [hs] : 0≤2*s-1)
    linarith only [h1,h2,hEq,hgn e]
  have hres := half_le_of_direction_witnesses hu.1 hu.2 hFirst hSecond
  have hout := (le_div_iff₀ M.pos).mp hres
  change r/2≤‖e‖
  linarith only [hout]

private theorem norm_horizontal_of_two_nonneg
    {a b c : ℝ} {A B C : E} {r : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hzero : a+b+c=0) (hAC : ‖A-C‖≤r) (hBC : ‖B-C‖≤r) :
    ‖a • A+b • B+c • C‖≤|c| * r := by
  have hc : c=-(a+b) := by linarith only [hzero]
  rw [hc,show a • A+b • B+(-(a+b)) • C=a • (A-C)+b • (B-C) by module]
  calc
    _ ≤ ‖a • (A-C)‖+‖b • (B-C)‖ := norm_add_le _ _
    _ = a*‖A-C‖+b*‖B-C‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*r+b*r := add_le_add (mul_le_mul_of_nonneg_left hAC ha) (mul_le_mul_of_nonneg_left hBC hb)
    _ = |-(a+b)| * r := by rw [abs_neg,abs_of_nonneg (add_nonneg ha hb),add_mul]

/-- The mass of a zero-sum triple is its largest absolute coefficient. -/
theorem norm_horizontal_le_max_coordinate
    {a b c : ℝ} {A B C : E} {r : ℝ} (hr : 0≤r) (hzero : a+b+c=0)
    (hAB : ‖A-B‖≤r) (hAC : ‖A-C‖≤r) (hBC : ‖B-C‖≤r) :
    ‖a • A+b • B+c • C‖≤max |a| (max |b| |c|)*r := by
  have haM : |a|≤max |a| (max |b| |c|) := le_max_left _ _
  have hbM : |b|≤max |a| (max |b| |c|) := (le_max_left _ _).trans (le_max_right _ _)
  have hcM : |c|≤max |a| (max |b| |c|) := (le_max_right _ _).trans (le_max_right _ _)
  have hBA : ‖B-A‖≤r := by rwa [norm_sub_rev]
  have hCA : ‖C-A‖≤r := by rwa [norm_sub_rev]
  have hCB : ‖C-B‖≤r := by rwa [norm_sub_rev]
  have aux {s t u : ℝ} {X Y Z : E} (hs : s≤0) (ht : t≤0) (h : s+t+u=0)
      (hx : ‖X-Z‖≤r) (hy : ‖Y-Z‖≤r) :
      ‖s • X+t • Y+u • Z‖≤|u| * r := by
    have hh := norm_horizontal_of_two_nonneg (neg_nonneg.mpr hs) (neg_nonneg.mpr ht)
      (show -s + -t + -u=0 by linarith only [h]) hx hy
    simpa only [neg_smul,← neg_add, norm_neg,abs_neg] using hh
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · exact (norm_horizontal_of_two_nonneg ha hb hzero hAC hBC).trans
      (mul_le_mul_of_nonneg_right hcM hr)
  · rcases le_total 0 c with hc|hc
    · rw [show a • A+b • B+c • C=a • A+c • C+b • B by abel]
      exact (norm_horizontal_of_two_nonneg ha hc (by linarith only [hzero]) hAB hCB).trans
        (mul_le_mul_of_nonneg_right hbM hr)
    · rw [show a • A+b • B+c • C=b • B+c • C+a • A by abel]
      exact (aux hb hc (by linarith only [hzero]) hBA hCA).trans
        (mul_le_mul_of_nonneg_right haM hr)
  · rcases le_total 0 c with hc|hc
    · rw [show a • A+b • B+c • C=b • B+c • C+a • A by abel]
      exact (norm_horizontal_of_two_nonneg hb hc (by linarith only [hzero]) hBA hCA).trans
        (mul_le_mul_of_nonneg_right haM hr)
    · rw [show a • A+b • B+c • C=a • A+c • C+b • B by abel]
      exact (aux ha hc (by linarith only [hzero]) hAB hCB).trans
        (mul_le_mul_of_nonneg_right hbM hr)
  · exact (aux ha hb hzero hAC hBC).trans (mul_le_mul_of_nonneg_right hcM hr)

end TruthMines.FewDistances.ThreeDistance64
