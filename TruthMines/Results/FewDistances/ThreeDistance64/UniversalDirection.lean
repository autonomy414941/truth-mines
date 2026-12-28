module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitSourceNorms

/-! # The universal half-gauge norm bound for arbitrary directions -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

/-- The hex gauge of a horizontal zero-sum triple. -/
noncomputable def triangleGauge (t : Fin 3 → ℝ) : ℝ :=
  max |t 0| (max |t 1| |t 2|)

theorem abs_le_triangleGauge (t : Fin 3 → ℝ) (i : Fin 3) : |t i|≤triangleGauge t := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- A nonzero zero-sum triple has one standard normalized orientation. -/
theorem exists_standardized_triangle_coefficients (t : Fin 3 → ℝ)
    (ht : ∑ i,t i=0) (hm : 0<triangleGauge t) :
    ∃ (σ : Equiv.Perm (Fin 3)) (ε s : ℝ), |ε|=1 ∧ 1/2≤s ∧ s≤1 ∧
      (ε*t (σ 0))/triangleGauge t=1 ∧ (ε*t (σ 1))/triangleGauge t= -s ∧
      (ε*t (σ 2))/triangleGauge t= -(1-s) := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun j => |t j|) Finset.univ_nonempty
  let m := triangleGauge t
  have hh : |t i|=m := le_antisymm (abs_le_triangleGauge t i) (max_le
    (hi 0 (Finset.mem_univ _)) (max_le (hi 1 (Finset.mem_univ _)) (hi 2 (Finset.mem_univ _))))
  let ε : ℝ := if 0≤t i then 1 else -1
  let u (j : Fin 3) := ε*t j/m
  have hε : |ε|=1 := by unfold ε; split_ifs <;> norm_num
  have hui : u i=1 := by
    have he : ε*t i=|t i| := by
      unfold ε
      split_ifs with h
      · rw [one_mul,abs_of_nonneg h]
      · rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
    change ε*t i/m=1
    rw [he,hh,div_self hm.ne']
  have hu (j : Fin 3) : |u j|≤1 := by
    change |ε*t j/m|≤1
    rw [abs_div,abs_mul,hε,one_mul,abs_of_pos hm]
    exact (div_le_one hm).mpr (abs_le_triangleGauge t j)
  have hUs : ∑ j,u j=0 := by
    simp only [u,← Finset.sum_div,← Finset.mul_sum,ht,mul_zero,zero_div]
  let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsw : sw 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  let σ := if u (s₀ 1)≤u (s₀ 2) then s₀ else sw.trans s₀
  have hσ0 : σ 0=i := by
    unfold σ
    split_ifs
    · exact Equiv.swap_apply_left _ _
    · rw [Equiv.trans_apply,hsw]
      exact Equiv.swap_apply_left _ _
  have hσ : u (σ 1)≤u (σ 2) := by
    unfold σ
    split_ifs with h
    · exact h
    · rw [Equiv.trans_apply,Equiv.trans_apply]
      change u (s₀ (Equiv.swap (1:Fin 3) 2 1))≤u (s₀ (Equiv.swap (1:Fin 3) 2 2))
      rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact le_of_not_ge h
  have hsum : ∑ j,u (σ j)=0 := (Equiv.sum_comp σ u).trans hUs
  rw [Fin.sum_univ_three,hσ0,hui] at hsum
  let s := -u (σ 1)
  have hs : 1/2≤s := by unfold s; linarith only [hσ,hsum]
  have hs' : s≤1 := by unfold s; linarith only [(abs_le.mp (hu (σ 1))).1]
  exact ⟨σ,ε,s,hε,hs,hs',by change u (σ 0)=1; rw [hσ0,hui],
    by change u (σ 1)= -s; simp [s],by change u (σ 2)= -(1-s); unfold s; linarith only [hsum]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {r α β : ℝ} {lam : Fin 3 → ℝ}

private theorem EquilateralBipyramid.relabel (M : EquilateralBipyramid P U D r)
    (σ : Equiv.Perm (Fin 3)) : EquilateralBipyramid (P ∘ σ) U D r :=
  ⟨M.pos,(fun i j h => M.base_dist (σ i) (σ j) (fun he => h (σ.injective he))),
     (fun i => M.base_upper (σ i)),(fun i => M.base_lower (σ i)),M.apex_dist⟩

private theorem BipyramidBalance.relabel (B : BipyramidBalance P U D lam α β)
    (σ : Equiv.Perm (Fin 3)) : BipyramidBalance (P ∘ σ) U D (lam ∘ σ) α β := by
  refine ⟨fun i => B.base_pos (σ i),B.up_pos,B.down_pos,?_,B.apex_sum,?_,
    fun i => B.base_le_up (σ i),fun i => B.base_le_down (σ i)⟩
  · exact (Equiv.sum_comp σ lam).trans B.base_sum
  · exact B.balance.trans (Equiv.sum_comp σ (fun i => lam i • P i)).symm

private theorem EquilateralBipyramid.norm_half_le_standard_any_height
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {s z : ℝ} (hs : 1/2≤s) (hs' : s≤1) :
    r/2≤‖(P 0-P 1)-(1-s) • (P 2-P 1)+z • (U-D)‖ := by
  by_cases h : 0≤z
  · exact M.norm_half_le_standard_direction B hs hs' h
  · have Ms : EquilateralBipyramid P D U r :=
      ⟨M.pos,M.base_dist,M.base_lower,M.base_upper,(norm_sub_rev D U).trans M.apex_dist⟩
    have Bs : BipyramidBalance P D U lam β α := ⟨B.base_pos,B.down_pos,B.up_pos,B.base_sum,
      (add_comm β α).trans B.apex_sum,(add_comm _ _).trans B.balance,B.base_le_down,B.base_le_up⟩
    have hb := Ms.norm_half_le_standard_direction Bs hs hs' (neg_nonneg.mpr (le_of_not_ge h))
    rwa [show (-z) • (D-U)=z • (U-D) by module] at hb

/-- In every direction the norm dominates half the horizontal
hex gauge at the common scale of the five source points. -/
theorem EquilateralBipyramid.half_gauge_le_norm
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (t : Fin 3 → ℝ) (ht : ∑ i,t i=0) (z : ℝ) :
    triangleGauge t*(r/2)≤‖z • (U-D)+∑ i,t i • P i‖ := by
  let m := triangleGauge t
  have hm : 0≤m := (abs_nonneg (t 0)).trans (abs_le_triangleGauge t 0)
  rcases eq_or_lt_of_le hm with hz|hp
  · change m*(r/2)≤‖z • (U-D)+∑ i,t i • P i‖
    rw [← hz,zero_mul]
    exact norm_nonneg _
  obtain ⟨σ,ε,s,hε,hs,hs',h0,h1,h2⟩ :=
    exists_standardized_triangle_coefficients t ht hp
  let Q := P ∘ σ
  let A := z • (U-D)+∑ i,t i • P i
  let k := ε/m
  have hk : |k|=1/m := by change |ε/m|=1/m; rw [abs_div,hε,abs_of_pos hp]
  have hE : k • A=(Q 0-Q 1)-(1-s) • (Q 2-Q 1)+(k*z) • (U-D) := by
    unfold A
    rw [smul_add,smul_smul,Finset.smul_sum,← Equiv.sum_comp σ (fun i => k • (t i • P i))]
    simp only [smul_smul,Fin.sum_univ_three]
    have hK (i : Fin 3) : k*t (σ i)=ε*t (σ i)/m := by
      unfold k
      field_simp [hp.ne']
    rw [hK,hK,hK,h0,h1,h2,one_smul]
    change (k*z) • (U-D)+(Q 0+(-s) • Q 1+(-(1-s)) • Q 2)=_
    module
  have hn := (M.relabel σ).norm_half_le_standard_any_height (B.relabel σ) hs hs' (z := k*z)
  change r/2≤‖(Q 0-Q 1)-(1-s) • (Q 2-Q 1)+(k*z) • (U-D)‖ at hn
  rw [← hE,norm_smul,Real.norm_eq_abs,hk,one_div,← div_eq_inv_mul] at hn
  have hres := (le_div_iff₀ hp).mp hn
  change m*(r/2)≤‖A‖
  exact (mul_comm _ _).trans_le hres

end TruthMines.FewDistances.ThreeDistance64
