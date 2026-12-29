module

public import TruthMines.Results.FewDistances.ThreeDistance64.TailDirections
public import TruthMines.Results.FewDistances.ThreeDistance64.SmallCentralNorm
public import TruthMines.Results.FewDistances.ThreeDistance64.TailCounting

/-! # A geometric tail run has at most four vertices -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

theorem LocalSilhouette.tail_slope_bound
    (B : BipyramidBalance P U D lam α β) (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    {η τ s : ℝ} (hη : η=1 ∨ η= -1) (hτ : |τ|≤3/16)
    (L : LocalSilhouette P U D (tailDirection P U D η τ s))
    (hU : Submodule.span ℝ (Set.range (fun i => P i-U))=⊤)
    (hD : Submodule.span ℝ (Set.range (fun i => P i-D))=⊤) :
    |s|≤(33/23)*(35/32) := by
  let t : Fin 3 → ℝ := ![τ,η-τ/2,-η-τ/2]
  have hsum : ∑ i,t i=0 := by
    rw [Fin.sum_univ_three]
    change τ+(η-τ/2)+(-η-τ/2)=0
    ring
  have hη' : |η|=1 := by rcases hη with rfl|rfl <;> norm_num
  have hM (i : Fin 3) : |t i|≤35/32 := by
    fin_cases i
    · exact hτ.trans (by norm_num)
    · change |η-τ/2|≤(35/32:ℝ)
      rw [sub_eq_add_neg]
      have H := abs_add_le η (-(τ/2))
      rw [abs_neg,abs_div,hη',abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
      linarith only [H,hτ]
    · change |-η-τ/2|≤(35/32:ℝ)
      rw [sub_eq_add_neg]
      have H := abs_add_le (-η) (-(τ/2))
      rw [abs_neg,abs_neg,abs_div,hη',abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
      linarith only [H,hτ]
  have hE : s • (U-D)+∑ i,t i • P i=tailDirection P U D η τ s := by
    rw [Fin.sum_univ_three]
    change s • (U-D)+(τ • P 0+(η-τ/2) • P 1+(-η-τ/2) • P 2)=_
    unfold tailDirection
    module
  have hLoc : LocalSilhouette P U D (s • (U-D)+∑ i,t i • P i) := by rwa [hE]
  have h := hLoc.height_le_of_all_coordinates B t hsum s (35/32) hM h12 hU hD
  have hA : 0<max α β := B.up_pos.trans_le (le_max_left _ _)
  have hh := (le_div_iff₀ hA).mp (B.small_epsilon_tilt_ratio h12 hε)
  have h₂ : max α β/lam 1≤33/23 := (div_le_iff₀ (B.base_pos 1)).mpr (by linarith only [hh])
  calc
    _ ≤ (max α β/lam 1)*(35/32) := by
      convert h using 1 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by norm_num)

noncomputable def radiusEval (r : ℝ) (f : StrongDual ℝ E) : E →ₗ[ℝ] ℝ :=
  r⁻¹ • f.toLinearMap

private theorem radiusEval_apply (r : ℝ) (f : StrongDual ℝ E) (x : E) :
    radiusEval r f x=f x/r := by simp [radiusEval,smul_eq_mul,div_eq_inv_mul]

private theorem radiusEval_bound {r : ℝ} (hr : 0≤r) {f : StrongDual ℝ E} (hf : ‖f‖≤1) (x : E) :
    radiusEval r f x≤‖x‖/r := by
  rw [radiusEval_apply]
  exact div_le_div_of_nonneg_right (dual_eval_le f hf x) hr

noncomputable def tailChordialColor (r : ℝ) (f : StrongDual ℝ E) (v : E) (s : ℝ) : Bool :=
  decide (0≤radiusEval r f v+(3/20)*signPlus s)

private theorem eval_tailDirection (f : E →ₗ[ℝ] ℝ) (η τ s : ℝ) :
    f (tailDirection P U D η τ s)=f (η • (P 1-P 2))+
      τ*f (P 0-(1/2 : ℝ) • (P 1+P 2))+s*f (U-D) := by
  simp only [tailDirection,map_add,map_smul,smul_eq_mul]

/-- Equal colors force a physical normer to evaluate the other
normalized tail chord positively. -/
theorem EquilateralBipyramid.tail_positive_on_equal_color
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β) (hε : lam 0≤5/33)
    {η τ τ' s s' : ℝ} (hη : η=1 ∨ η= -1) (hτ : |τ|≤3/16) (hτ' : |τ'|≤3/16)
    {F G : StrongDual ℝ E} (hF : ‖F‖≤1) (hG : ‖G‖≤1)
    (hFN : F (tailDirection P U D η τ s)=‖tailDirection P U D η τ s‖)
    (hGN : G (tailDirection P U D η τ' s')=‖tailDirection P U D η τ' s'‖)
    (hS : |s|≤(33/23)*(35/32) ∨ |s|≤(2/3)*(‖tailDirection P U D η τ s‖/r))
    (hS' : |s'|≤(33/23)*(35/32) ∨ |s'|≤(2/3)*(‖tailDirection P U D η τ' s'‖/r))
    (hcol : tailChordialColor r F (U-D) s=tailChordialColor r G (U-D) s') :
    0<F (tailDirection P U D η τ' s') := by
  let v := U-D
  let h := η • (P 1-P 2)
  let w := P 0-(1/2 : ℝ) • (P 1+P 2)
  let f := radiusEval r F
  let g := radiusEval r G
  let n := ‖tailDirection P U D η τ s‖/r
  let n' := ‖tailDirection P U D η τ' s'‖/r
  have ff : ∀ x,f x≤‖x‖/r := radiusEval_bound M.pos.le hF
  have gg : ∀ x,g x≤‖x‖/r := radiusEval_bound M.pos.le hG
  have fNorm : n=f h+τ*f w+s*f v := by
    have H := eval_tailDirection (P := P) (U := U) (D := D) f η τ s
    change f (tailDirection P U D η τ s)=_ at H
    rw [show f (tailDirection P U D η τ s)=n by unfold f n; rw [radiusEval_apply,hFN]] at H
    exact H
  have gNorm : n'=g h+τ'*g w+s'*g v := by
    have H := eval_tailDirection (P := P) (U := U) (D := D) g η τ' s'
    change g (tailDirection P U D η τ' s')=_ at H
    rw [show g (tailDirection P U D η τ' s')=n' by unfold g n'; rw [radiusEval_apply,hGN]] at H
    exact H
  have hN := M.tail_direction_diag_lower B hε hη hτ (s := s)
  have hN' := M.tail_direction_diag_lower B hε hη hτ' (s := s')
  obtain ⟨hfN,_⟩ := small_tail_norm_and_slope_bounds hN (M.tail_direction_norm_upper hη hτ) hS
  obtain ⟨hgN,hgs⟩ := small_tail_norm_and_slope_bounds hN' (M.tail_direction_norm_upper hη hτ') hS'
  have hη' : |η|=1 := by rcases hη with rfl|rfl <;> norm_num
  have hh : ‖h‖=r := by
    unfold h
    rw [norm_smul,Real.norm_eq_abs,hη',one_mul,M.base_dist 1 2 (by decide)]
  have hfH : |f h|≤1 := by simpa only [hh,div_self M.pos.ne'] using abs_eval_le_of_radius_bound ff h
  have hgH : |g h|≤1 := by simpa only [hh,div_self M.pos.ne'] using abs_eval_le_of_radius_bound gg h
  have hfV : |f v|≤1 := by simpa only [show ‖v‖=r from M.apex_dist,div_self M.pos.ne']
    using abs_eval_le_of_radius_bound ff v
  have hW (e : E →ₗ[ℝ] ℝ) (he : ∀ x,e x≤‖x‖/r) : |e w|≤1-|e h|/2 := by
    have hm : |e h|=|e (P 1-P 2)| := by unfold h; rw [map_smul,smul_eq_mul,abs_mul,hη',one_mul]
    rw [hm]
    exact M.abs_eval_median_le e he
  have hp := small_tail_normer_horizontal_lower hfN fNorm hτ hτ' hfH hfV (hW f ff)
  have hgOpp := small_tail_normer_opposite_sign hgN gNorm hτ' hgH (hW g gg) hN'
  have hSame : (0≤f v+(3/20)*signPlus s) ↔ (0≤g v+(3/20)*signPlus s') := by
    change decide (0≤f v+(3/20)*signPlus s)=decide (0≤g v+(3/20)*signPlus s') at hcol
    have h₁ : (0≤f v+(3/20)*signPlus s) ↔ decide (0≤f v+(3/20)*signPlus s)=true := by simp
    have h₂ : (0≤g v+(3/20)*signPlus s') ↔ decide (0≤g v+(3/20)*signPlus s')=true := by simp
    exact h₁.trans ((congrArg (fun b : Bool => b=true) hcol).to_iff.trans h₂.symm)
  have hFin := tail_eval_pos_of_same_color hp hfV hgs hgOpp hSame
  have hEval := eval_tailDirection (P := P) (U := U) (D := D) f η τ' s'
  change f (tailDirection P U D η τ' s')=f h+τ'*f w+s'*f v at hEval
  have h' : 0<f (tailDirection P U D η τ' s') := by linarith only [hEval,hFin]
  change 0<radiusEval r F (tailDirection P U D η τ' s') at h'
  rw [radiusEval_apply] at h'
  simpa only [zero_mul] using (lt_div_iff₀ M.pos).mp h'

end TruthMines.FewDistances.ThreeDistance64
