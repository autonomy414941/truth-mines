/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces.RadialLiftSup

/-! # Uniform estimates for the full Hölder Taylor remainder at an axis -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped NNReal ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces

open TruthMines.Core.Analysis.HolderSpaces

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- On a scaled ball the Hölder remainder has size exactly of order
r^(n+α). All constants are independent of the actual axis point. -/
theorem exists_radial_remainder_patch_bound (n : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {f : ℝ × P → ℝ}, ContDiff ℝ n f →
      ∀ (a : P) {H : ℝ}, 0 ≤ H →
      (∀ j ≤ n, iteratedFDeriv ℝ j f (0,a) = 0) →
      (∀ v w, ‖iteratedFDeriv ℝ n f v-iteratedFDeriv ℝ n f w‖ ≤ H*dist v w^(α:ℝ)) →
      ∀ {r : ℝ}, 0 ≤ r →
      HolderJetBoundsOn n α (D*H*r^n*r^(α:ℝ))
        ((scaledAt ((0:ℝ),a) r f) ∘ (radialPatch : X × P → ℝ × P)) univ := by
  obtain ⟨R,K,hR,hK,hcomp⟩ := exists_radialPatch_comp_bound (X := X) (P := P) n α hα
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let D := K*(2*R^n*R^(α:ℝ))
  refine ⟨D,by positivity,?_⟩
  intro f hf a H hH hzero hholder r hr
  have hb : ∀ x ∈ closedBall ((0:ℝ),a) (r*R), ‖iteratedFDeriv ℝ n f x‖ ≤ H*(r*R)^(α:ℝ) := by
    intro x hx
    have h := hholder x ((0:ℝ),a)
    rw [hzero n le_rfl,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx α.coe_nonneg) hH)
  have hscaled := scaledAt_zero_jet_bounds hf hα ((0:ℝ),a) hr hR
    (B := H*(r*R)^(α:ℝ)) (H := H) (by positivity) hH
    (fun j hj => hzero j hj.le) hb (fun x _ y _ => hholder x y)
  let C := 2*R^n*R^(α:ℝ)*H*r^n*r^(α:ℝ)
  have hC : 0 ≤ C := by positivity
  have hCeq : max (2*(r^n*(H*(r*R)^(α:ℝ)))*R^n) (r^n*H*r^(α:ℝ)) = C := by
    rw [Real.mul_rpow hr hR0,max_eq_left]
    · dsimp [C]; ring
    · have hOne : 1 ≤ 2*R^n*R^(α:ℝ) := by
        have h₁ : 1 ≤ R^n := one_le_pow₀ hR
        have h₂ : 1 ≤ R^(α:ℝ) := Real.one_le_rpow hR α.coe_nonneg
        nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
      calc
        _ ≤ (2*R^n*R^(α:ℝ))*(r^n*H*r^(α:ℝ)) := le_mul_of_one_le_left (by positivity) hOne
        _ = _ := by ring
  rw [hCeq] at hscaled
  have h := hcomp hC hscaled
  convert h using 1
  dsimp [D,C]
  ring

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
private theorem normalized_near (x y : X) (hx : x ≠ 0) (hd : dist x y < ‖x‖/4) :
    let z : X × P := (‖x‖⁻¹ • y,0)
    (3:ℝ)/4 < ‖z.1‖ ∧ ‖z.1‖ < 5/4 ∧ ‖z.2‖ < 1 ∧
      ‖x‖ • z+((0:X),(0:P)) = (y,0) := by
  dsimp only
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖x‖ ≤ ‖y‖+dist x y := by
    rw [dist_eq_norm]
    exact (norm_le_norm_sub_add x y).trans_eq (add_comm _ _)
  have h2 : ‖y‖ ≤ ‖x‖+dist x y := by
    rw [dist_comm,dist_eq_norm]
    exact (norm_le_norm_sub_add y x).trans_eq (add_comm _ _)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  refine ⟨?_,?_,by simp,?_⟩
  · rw [mul_comm,← div_eq_mul_inv,lt_div_iff₀ hr]
    linarith
  · rw [mul_comm,← div_eq_mul_inv,div_lt_iff₀ hr]
    linarith
  · simp only [Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

/-- Both near-point and point-to-axis estimates for genuine radialized
Taylor remainders, with a single scale-independent constant. -/
theorem exists_radial_remainder_bound (n : ℕ) (α : ℝ≥0) (_hα : 0 < α) (hα₁ : α ≤ 1)
    [Nontrivial X] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {f : ℝ × P → ℝ}, ContDiff ℝ n f →
      ContDiff ℝ n (radialExtend f : X × P → ℝ) →
      ∀ (a : P) {H : ℝ}, 0 ≤ H →
      (∀ j ≤ n, iteratedFDeriv ℝ j f (0,a) = 0) →
      (∀ v w, ‖iteratedFDeriv ℝ n f v-iteratedFDeriv ℝ n f w‖ ≤ H*dist v w^(α:ℝ)) →
      (∀ x : X, ‖iteratedFDeriv ℝ n (radialExtend f) (x,a)‖ ≤ D*H*‖x‖^(α:ℝ)) ∧
      (∀ x y : X, x ≠ 0 → dist x y < ‖x‖/4 →
        ‖iteratedFDeriv ℝ n (radialExtend f) (x,a) -
          iteratedFDeriv ℝ n (radialExtend f) (y,a)‖ ≤ D*H*dist x y^(α:ℝ)) := by
  obtain ⟨D,hD,hpatch⟩ := exists_radial_remainder_patch_bound (X := X) (P := P) n α hα₁
  refine ⟨D,hD,?_⟩
  intro f hf hF a H hH hzero hholder
  have hlocal (x : X) (hx : x ≠ 0) :
      ‖iteratedFDeriv ℝ n (radialExtend f) (x,a)‖ ≤ D*H*‖x‖^(α:ℝ) := by
    let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    let z : X × P := (r⁻¹ • x,0)
    obtain ⟨hz₁,hz₂,hz⟩ := radialPoint_normalized hx a
    change ‖z.1‖ = 1 at hz₁
    change ‖z.2‖ = 0 at hz₂
    change r • z+((0:X),a) = (x,a) at hz
    have h := (hpatch hf a hH hzero hholder hr.le).norm_le n le_rfl z (mem_univ _)
    rw [radialPatch_jet_transport hF a hr.le z (by rw [hz₁]; norm_num)
      (by rw [hz₁]; norm_num) (by rw [hz₂]; norm_num),hz,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hr.le _)] at h
    apply le_of_mul_le_mul_left (a := r^n) _ (by positivity)
    convert h using 1
    ring
  refine ⟨?_,?_⟩
  · have hc₁ : Continuous (fun x : X => ‖iteratedFDeriv ℝ n (radialExtend f) (x,a)‖) :=
      (hF.continuous_iteratedFDeriv'.comp (continuous_id.prodMk continuous_const)).norm
    have hc₂ : Continuous (fun x : X => D*H*‖x‖^(α:ℝ)) :=
      continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr α.coe_nonneg))
    have hclosed := isClosed_le hc₁ hc₂
    have he : ({(0:X)}ᶜ : Set X) ⊆ {x | ‖iteratedFDeriv ℝ n (radialExtend f) (x,a)‖ ≤ D*H*‖x‖^(α:ℝ)} := by
      intro x hx
      exact hlocal x (by simpa using hx)
    have hcl := closure_minimal he hclosed
    rw [(dense_compl_singleton (0:X)).closure_eq] at hcl
    exact fun x => hcl (mem_univ x)
  · intro x y hx hxy
    let r := ‖x‖
    have hr : 0 < r := norm_pos_iff.mpr hx
    let z : X × P := (r⁻¹ • x,0)
    let w : X × P := (r⁻¹ • y,0)
    obtain ⟨hz₁,hz₂,hz⟩ := radialPoint_normalized hx a
    obtain ⟨hw₁,hw₂,hw₃,hw⟩ := normalized_near (P := P) x y hx hxy
    change ‖z.1‖ = 1 at hz₁
    change ‖z.2‖ = 0 at hz₂
    change r • z+((0:X),a) = (x,a) at hz
    change (3:ℝ)/4 < ‖w.1‖ at hw₁
    change ‖w.1‖ < 5/4 at hw₂
    change ‖w.2‖ < 1 at hw₃
    have hw' : r • w+((0:X),a) = (y,a) := by
      calc
        _ = (r • w+((0:X),(0:P)))+((0:X),a) := by simp
        _ = _ := by rw [hw]; simp
    have hdist : dist z w = r⁻¹ * dist x y := by
      dsimp [z,w]
      rw [dist_eq_norm,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,max_eq_left (norm_nonneg _),
        ← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),← dist_eq_norm]
    have h := (hpatch hf a hH hzero hholder hr.le).norm_sub_le n le_rfl z (mem_univ _) w (mem_univ _)
    rw [radialPatch_jet_transport hF a hr.le z (by rw [hz₁]; norm_num)
      (by rw [hz₁]; norm_num) (by rw [hz₂]; norm_num),
      radialPatch_jet_transport hF a hr.le w hw₁ hw₂ hw₃,hz,hw',← smul_sub,norm_smul,
      Real.norm_of_nonneg (pow_nonneg hr.le _),hdist,Real.mul_rpow (inv_nonneg.mpr hr.le) dist_nonneg,
      Real.inv_rpow hr.le] at h
    apply le_of_mul_le_mul_left (a := r^n) _ (by positivity)
    have he : D*H*r^n*r^(α:ℝ)*((r^(α:ℝ))⁻¹*dist x y^(α:ℝ)) =
        r^n*(D*H*dist x y^(α:ℝ)) := by
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hr (α:ℝ))]
    rwa [he] at h

end TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
end
