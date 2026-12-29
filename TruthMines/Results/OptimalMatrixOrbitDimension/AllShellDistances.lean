module

public import TruthMines.Results.OptimalMatrixOrbitDimension.RowPlaneTest

/-! # Squared-distance stability for all pairs on a real or complex rank-one shell -/

@[expose] public section

open Real
open scoped InnerProductSpace ComplexConjugate

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {F : RowSpace 𝕜 n → Coordinates m}

private theorem phase_align (z : 𝕜) : ∃ a : 𝕜, ‖a‖=1 ∧ a*z=(‖z‖ : 𝕜) := by
  by_cases hz : z=0
  · exact ⟨1, norm_one, by simp [hz]⟩
  · have hn := norm_ne_zero_iff.mpr hz
    refine ⟨conj z / (‖z‖ : 𝕜), ?_, ?_⟩
    · simp [norm_div, hn]
    · rw [div_mul_eq_mul_div, RCLike.conj_mul]
      field_simp

private theorem aligned_sub_sq (x y : RowSpace 𝕜 n) {c : ℝ}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hc : 0≤c) (hxy : ⟪x,y⟫_𝕜 = (c:𝕜)) :
    ‖y-(c:𝕜) • x‖^2 = 1-c^2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜 := 𝕜),norm_smul,RCLike.norm_ofReal,abs_of_nonneg hc,
    inner_smul_left,hxy,hx,hy,RCLike.conj_ofReal,← RCLike.ofReal_mul,RCLike.ofReal_re]
  ring

private theorem aligned_circle {x y : RowSpace 𝕜 n} {c : ℝ} (hc : 0≤c) (hc' : c<1)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hxy : ⟪x,y⟫_𝕜 = (c:𝕜)) :
    ∃ (v : RowSpace 𝕜 n) (d : ℝ), ‖v‖=1 ∧ ⟪x,v⟫_𝕜 = 0 ∧
      0 ≤ d ∧ d ≤ π/2 ∧ cos d = c ∧ circleRow x v d = y := by
  let d := arccos c
  let k := sin d
  have hcos : cos d = c := cos_arccos (by linarith) hc'.le
  have hd0 : 0≤d := arccos_nonneg c
  have hd1 : d≤π/2 := arccos_le_pi_div_two.mpr hc
  have hk0 : 0≤k := sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith [pi_pos])
  have hk2 : k^2=1-c^2 := by
    have h := sin_sq_add_cos_sq d; rw [hcos] at h; dsimp [k]; linarith
  have hk : 0<k := by
    nlinarith [mul_pos (sub_pos.mpr hc') (show 0 < 1+c by linarith)]
  let v := ((k:𝕜)⁻¹) • (y-(c:𝕜) • x)
  have he : ‖y-(c:𝕜) • x‖ = k :=
    (sq_eq_sq₀ (norm_nonneg _) hk.le).mp ((aligned_sub_sq _ _ hx hy hc hxy).trans hk2.symm)
  refine ⟨v,d,?_,?_,hd0,hd1,hcos,?_⟩
  · simp only [v,norm_smul,norm_inv,RCLike.norm_ofReal,abs_of_pos hk,he]
    field_simp
  · simp only [v,inner_smul_right,inner_sub_right,inner_self_eq_norm_sq_to_K,hxy,hx,
      RCLike.ofReal_one,one_pow,mul_one,sub_self,mul_zero]
  · dsimp only [circleRow,v]
    rw [hcos,← smul_assoc]
    change (c:𝕜) • x + ((k:𝕜)*(k:𝕜)⁻¹) • (y-(c:𝕜) • x) = y
    rw [mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hk.ne'),one_smul]; abel

theorem RowBounds.shell_distance {a : ℝ} (h : RowBounds F (a^3)) (ha : 0<a) (ha' : a≤1/16)
    (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |‖F x-F y‖^2 - (1-‖⟪x,y⟫_𝕜‖^2)| ≤ 128*a := by
  let c := ‖⟪x,y⟫_𝕜‖
  have hc : 0≤c := norm_nonneg _
  have hc' : c≤1 := by simpa [hx,hy,c] using norm_inner_le_norm (𝕜 := 𝕜) x y
  obtain ⟨b,hb,hb'⟩ := phase_align ⟪x,y⟫_𝕜
  let y' := b • y
  have hy' : ‖y'‖=1 := by simp [y',norm_smul,hb,hy]
  have hxy : ⟪x,y'⟫_𝕜=(c:𝕜) := by simpa only [y',c,inner_smul_right] using hb'
  have hi : F y' = F y := h.phase b hb y
  change |‖F x-F y‖^2 - (1-c^2)| ≤ 128*a
  rw [← hi]
  rcases hc'.eq_or_lt with h1|h1
  · have hh := aligned_sub_sq x y' hx hy' hc hxy
    rw [h1] at hh
    simp at hh
    rw [show y'=x by exact sub_eq_zero.mp hh,h1]; simp; positivity
  · obtain ⟨v,d,hv,ho,hd,hd',hc0,he⟩ := aligned_circle hc h1 hx hy' hxy
    have hp := h.plane (by positivity) x v hx hv ho
    have hh := hp.chord_sq_error ha ha' 0 d hd hd'
    have hsin : sin d^2=1-c^2 := by have hh' := sin_sq_add_cos_sq d; rw [hc0] at hh'; linarith
    have at0 : circleRow x v 0 = x := by simp [circleRow]
    simpa only [Function.comp_apply,zero_add,he,hsin,at0] using hh

end TruthMines.Results.OptimalMatrixOrbitDimension
