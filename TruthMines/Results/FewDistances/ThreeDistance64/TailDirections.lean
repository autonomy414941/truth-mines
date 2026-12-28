module

public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidRelabel
public import TruthMines.Results.FewDistances.ThreeDistance64.DiagonalWitnesses
public import TruthMines.Results.FewDistances.ThreeDistance64.TailNormEnvelope

/-! # Actual tail directions satisfy the verified rational norm envelope -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {α β r : ℝ} {lam : Fin 3 → ℝ}

private theorem exists_diagonal_witness_signed_axial
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {ζ : ℝ} (hζ : ζ=1 ∨ ζ= -1) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ x,f x≤‖x‖/r) ∧
      (1-f (P 1-P 2))+(1-f (ζ • (U-D)))≤lam 0/(1-lam 0) := by
  rcases hζ with rfl|rfl
  · simpa only [one_smul] using M.exists_diagonal_witness B
  · rw [show (-1:ℝ) • (U-D)=D-U by module]
    exact M.swap_apices.exists_diagonal_witness B.swap_apices

theorem EquilateralBipyramid.exists_diagonal_witness_signed
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    {η ζ : ℝ} (hη : η=1 ∨ η= -1) (hζ : ζ=1 ∨ ζ= -1) :
    ∃ f : E →ₗ[ℝ] ℝ, (∀ x,f x≤‖x‖/r) ∧
      (1-f (η • (P 1-P 2)))+(1-f (ζ • (U-D)))≤lam 0/(1-lam 0) := by
  rcases hη with rfl|rfl
  · simpa only [one_smul] using exists_diagonal_witness_signed_axial M B hζ
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have h0 : σ 0=0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have h1 : σ 1=2 := Equiv.swap_apply_left _ _
    have h2 : σ 2=1 := Equiv.swap_apply_right _ _
    have h := exists_diagonal_witness_signed_axial (M.permute_base σ) (B.permute_base σ) hζ
    rw [show (-1:ℝ) • (P 1-P 2)=P 2-P 1 by module]
    simpa only [Function.comp_apply,h0,h1,h2] using h

/-- An oriented tail direction, normalized by the absolute base-edge
coefficient. Both signs of the axial slope are retained. -/
noncomputable def tailDirection (P : Fin 3 → E) (U D : E) (η τ s : ℝ) : E :=
  η • (P 1-P 2)+τ • (P 0-(1/2 : ℝ) • (P 1+P 2))+s • (U-D)

private theorem signPlus_eq_one_or_neg_one (s : ℝ) : signPlus s=1 ∨ signPlus s= -1 := by
  unfold signPlus
  split <;> simp

private theorem abs_mul_signPlus (s : ℝ) : |s| * signPlus s=s := by
  unfold signPlus
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h),mul_neg_one,neg_neg]

theorem EquilateralBipyramid.tail_direction_diag_lower
    (M : EquilateralBipyramid P U D r) (B : BipyramidBalance P U D lam α β)
    (hε : lam 0≤5/33) {η τ s : ℝ} (hη : η=1 ∨ η= -1) (hτ : |τ|≤3/16) :
    1-3/32+|s|-(5/28)*max (35/32) |s|≤‖tailDirection P U D η τ s‖/r := by
  let ζ := signPlus s
  let h := P 1-P 2
  let w := P 0-(1/2 : ℝ) • (P 1+P 2)
  let v := U-D
  let X := tailDirection P U D η τ s
  obtain ⟨f,hf,hL⟩ := M.exists_diagonal_witness_signed B hη (signPlus_eq_one_or_neg_one s)
  let a := f (η • h)
  let b := f (ζ • v)
  let c := f w
  have hη' : |η|=1 := by rcases hη with rfl|rfl <;> norm_num
  have hζ' : |ζ|=1 := by rcases signPlus_eq_one_or_neg_one s with h|h <;> simp [ζ,h]
  have ha : a≤1 := by
    have n := hf (η • h)
    rw [norm_smul,Real.norm_eq_abs,hη',one_mul] at n
    change a≤‖P 1-P 2‖/r at n
    rwa [M.base_dist 1 2 (by decide),div_self M.pos.ne'] at n
  have hb : b≤1 := by
    have n := hf (ζ • v)
    rw [norm_smul,Real.norm_eq_abs,hζ',one_mul] at n
    change b≤‖U-D‖/r at n
    rwa [M.apex_dist,div_self M.pos.ne'] at n
  have hε' : lam 0/(1-lam 0)≤(5/28:ℝ) :=
    (div_le_iff₀ (by linarith only [hε])).2 (by linarith only [hε])
  have hLoss : (1-a)+(1-b)≤(5/28:ℝ) := hL.trans hε'
  have hMed := M.abs_eval_median_le f hf
  have hac : |a|=|f h| := by
    change |f (η • h)|=|f h|
    rw [map_smul,smul_eq_mul,abs_mul,hη',one_mul]
  have hc : |c|≤1-|a|/2 := hac.symm ▸ hMed
  have hτc := mul_le_mul hτ hc (abs_nonneg c) (by norm_num : (0:ℝ)≤3/16)
  have hNeg : -(3/16)*(1-a/2)≤τ*c := by
    have hh := neg_abs_le (τ*c)
    rw [abs_mul] at hh
    linarith only [hh,hτc,le_abs_self a]
  have hEval : f X=a+τ*c+|s| * b := by
    have hsV : s • v=|s| • (ζ • v) := by
      rw [smul_smul,abs_mul_signPlus]
    change f (η • h+τ • w+s • v)=_
    rw [hsV,map_add,map_add,map_smul f τ w,map_smul f (|s|) (ζ • v),smul_eq_mul,smul_eq_mul]
  have hL₁ := mul_le_mul_of_nonneg_right (le_max_left (35/32:ℝ) |s|) (sub_nonneg.mpr ha)
  have hL₂ := mul_le_mul_of_nonneg_right (le_max_right (35/32:ℝ) |s|) (sub_nonneg.mpr hb)
  have hZ : (0:ℝ)≤max (35/32) |s| := (by norm_num : (0:ℝ)≤35/32).trans (le_max_left _ _)
  have hL₃ := mul_le_mul_of_nonneg_left hLoss hZ
  linarith only [hL₁,hL₂,hL₃,hf X,hEval,hNeg]

theorem EquilateralBipyramid.tail_direction_norm_upper
    (M : EquilateralBipyramid P U D r) {η τ s : ℝ} (hη : η=1 ∨ η= -1) (hτ : |τ|≤3/16) :
    ‖tailDirection P U D η τ s‖/r≤35/32+|s| := by
  let a := τ
  let b := η-τ/2
  let c := -η-τ/2
  let Y := a • P 0+b • P 1+c • P 2
  have hη' : |η|=1 := by rcases hη with rfl|rfl <;> norm_num
  have ha : |a|≤(35/32:ℝ) := hτ.trans (by norm_num)
  have hb : |b|≤(35/32:ℝ) := by
    unfold b
    rw [sub_eq_add_neg]
    have H := abs_add_le η (-(τ/2))
    rw [abs_neg,abs_div,hη',abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    linarith only [H,hτ]
  have hc : |c|≤(35/32:ℝ) := by
    unfold c
    rw [sub_eq_add_neg]
    have H := abs_add_le (-η) (-(τ/2))
    rw [abs_neg,abs_neg,abs_div,hη',abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at H
    linarith only [H,hτ]
  have hY : ‖Y‖≤(35/32)*r := by
    have H := norm_horizontal_le_max_coordinate M.pos.le
      (show a+b+c=0 by unfold a b c; ring)
      (M.base_dist 0 1 (by decide)).le (M.base_dist 0 2 (by decide)).le (M.base_dist 1 2 (by decide)).le
    exact H.trans (mul_le_mul_of_nonneg_right (max_le ha (max_le hb hc)) M.pos.le)
  have hX : tailDirection P U D η τ s=Y+s • (U-D) := by
    unfold tailDirection Y a b c
    module
  apply (div_le_iff₀ M.pos).2
  rw [hX]
  have H := norm_add_le Y (s • (U-D))
  rw [norm_smul,Real.norm_eq_abs,M.apex_dist] at H
  linarith only [H,hY]

end TruthMines.FewDistances.ThreeDistance64
