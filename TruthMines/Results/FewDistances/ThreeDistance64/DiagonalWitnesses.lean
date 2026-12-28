module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitSourceNorms

/-! # Signed diagonal support witnesses of the source bipyramid -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

theorem abs_eval_le_of_radius_bound {f : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hf : ∀ x,f x≤‖x‖/r) (x : E) : |f x|≤‖x‖/r := by
  apply abs_le.mpr
  have h := hf (-x)
  rw [map_neg,norm_neg] at h
  exact ⟨by linarith only [h],hf x⟩

theorem BipyramidBalance.eval_affine_shift (B : BipyramidBalance P U D lam α β)
    (f : E →ₗ[ℝ] ℝ) (x : E) :
    β*f (U-x)+α*f (D-x)=∑ i,lam i*f (P i-x) := by
  have h := congrArg (fun y : E => f y) B.balance
  simp only [map_add,map_smul,map_sum,smul_eq_mul] at h
  simp only [map_sub,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,B.base_sum,one_mul]
  have H := congrArg (fun t : ℝ => t*f x) B.apex_sum
  linarith only [h,H]

/-- In the reference sign choice, one of the two source normers has
small combined loss along the base-edge and axial directions. -/
theorem EquilateralBipyramid.exists_diagonal_witness
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ x,f x≤‖x‖/r) ∧
      (1-f (P 1-P 2))+(1-f (U-D))≤lam 0/(1-lam 0) := by
  let S := bipyramidMarks P U D
  let h := P 1-P 2
  let v := U-D
  have hP (i : Fin 3) : P i∈S := Or.inl (Set.mem_range_self i)
  have hU : U∈S := Or.inr (by simp)
  have hD : D∈S := Or.inr (by simp)
  obtain ⟨f,hf0,hfn,hf⟩ := unit_eval_on_frame M.pos hU (hP 2)
    ((norm_sub_rev U (P 2)).trans (M.base_upper 2)) M.diameter
  obtain ⟨g,hg0,hgn,hg⟩ := unit_eval_on_frame M.pos (hP 1) hD (M.base_lower 1) M.diameter
  have hfV : 0≤1-f v := by
    have h := hfn v
    change f v≤‖U-D‖/r at h
    rw [M.apex_dist,div_self M.pos.ne'] at h
    linarith only [h]
  have hgV : 0≤1-g v := by
    have h := hgn v
    change g v≤‖U-D‖/r at h
    rw [M.apex_dist,div_self M.pos.ne'] at h
    linarith only [h]
  have hfLoss : lam 1*(1-f h)+α*(1-f v)≤α-lam 2 := by
    have hp := mul_le_mul_of_nonneg_left (hf _ (hP 0)).2 (B.base_pos 0).le
    have he := B.eval_affine_shift f (P 2)
    rw [Fin.sum_univ_three,hf0,show D-P 2=(U-P 2)-(U-D) by abel,map_sub,hf0,
      sub_self (P 2),map_zero,mul_zero,add_zero] at he
    have hsum := B.base_sum
    rw [Fin.sum_univ_three] at hsum
    change β*1+α*(1-f v)=lam 0*f (P 0-P 2)+lam 1*f h at he
    linarith only [hp,he,hsum,B.apex_sum]
  have hgLoss : lam 2*(1-g h)+β*(1-g v)≤β-lam 1 := by
    have hp := mul_nonneg (B.base_pos 0).le (hg _ (hP 0)).1
    have he := B.eval_affine_shift g D
    rw [Fin.sum_univ_three,sub_self D,map_zero,mul_zero,add_zero,hg0,
      show P 2-D=(P 1-D)-(P 1-P 2) by abel,map_sub g (P 1-D) (P 1-P 2),hg0,mul_one] at he
    change β*g v=lam 0*g (P 0-D)+lam 1+lam 2*(1-g h) at he
    linarith only [hp,he]
  have hsum := B.base_sum
  rw [Fin.sum_univ_three] at hsum
  rcases diagonal_loss_alternative (B.base_pos 1) (B.base_pos 2) (B.base_le_up 1)
    (B.base_le_down 2) B.apex_sum hsum hfV hgV hfLoss hgLoss with h|h
  · exact ⟨f,hfn,h⟩
  · exact ⟨g,hgn,h⟩

/-- Both base sides meeting the median constrain any radius-bounded
form much more tightly than the triangle estimate alone. -/
theorem EquilateralBipyramid.abs_eval_median_le
    (M : EquilateralBipyramid P U D r) (f : E →ₗ[ℝ] ℝ) (hf : ∀ x,f x≤‖x‖/r) :
    |f (P 0-(1/2 : ℝ) • (P 1+P 2))|≤1-|f (P 1-P 2)|/2 := by
  let w := P 0-(1/2 : ℝ) • (P 1+P 2)
  let h := P 1-P 2
  let a := f w
  let b := f h
  have hp0 := abs_eval_le_of_radius_bound hf (P 0-P 2)
  have hp1 := abs_eval_le_of_radius_bound hf (P 0-P 1)
  rw [M.base_dist 0 2 (by decide),div_self M.pos.ne',
    show P 0-P 2=w+(1/2 : ℝ) • h by unfold w h; module,map_add,map_smul,smul_eq_mul] at hp0
  rw [M.base_dist 0 1 (by decide),div_self M.pos.ne',
    show P 0-P 1=w-(1/2 : ℝ) • h by unfold w h; module,map_sub,map_smul,smul_eq_mul] at hp1
  change |a+(1/2:ℝ)*b|≤1 at hp0
  change |a-(1/2:ℝ)*b|≤1 at hp1
  have hf0 := abs_le.mp hp0
  have hf1 := abs_le.mp hp1
  change |a|≤1-|b|/2
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · rw [abs_of_nonneg ha,abs_of_nonneg hb]
    linarith only [hf0.2]
  · rw [abs_of_nonneg ha,abs_of_nonpos hb]
    linarith only [hf1.2]
  · rw [abs_of_nonpos ha,abs_of_nonneg hb]
    linarith only [hf1.1]
  · rw [abs_of_nonpos ha,abs_of_nonpos hb]
    linarith only [hf0.1]

end TruthMines.FewDistances.ThreeDistance64
