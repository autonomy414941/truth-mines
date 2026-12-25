module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Window
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.GammaFactor

/-!
# Functional equation for local principal parts and ordinary logarithmic derivatives

Reflection bijects the actual strict height windows with multiplicity, so the pole sums change
sign exactly. The conductor and both archimedean logarithmic derivatives remain visible.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Set Topology

private theorem strip_zero_reflect_iff {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    LFunction χ (1-z) = 0 ↔ LFunction χ⁻¹ z = 0 := by
  have hr : (1-z).re < 1 := by simp; linarith
  rw [← poleFree_eq_zero_iff_strip χ hr, ← poleFree_eq_zero_iff_strip χ⁻¹ h1,
    ← ((differentiable_poleFreeLFunction χ).analyticAt (1-z)).analyticOrderAt_ne_zero,
    ← ((differentiable_poleFreeLFunction χ⁻¹).analyticAt z).analyticOrderAt_ne_zero,
    dirichlet_zeroOrder_reflection hχ h0 h1]

/-- No symmetry about the real axis of a single complex character is imposed.
Reflection sends the ordinate window to the inverse character at the opposite height. -/
theorem dirichletLocalPoleSum_reflect {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (s : ℂ) :
    dirichletLocalPoleSum χ (1-s) = -dirichletLocalPoleSum χ⁻¹ s := by
  classical
  let e (z : ℂ) := 1-z
  have hee (z : ℂ) : e (e z) = z := by dsimp [e]; ring
  have hin : Function.Injective e := fun _ _ h => by simpa only [hee] using congrArg e h
  have hmem (z : ℂ) : e z ∈ dirichletZeroWindow χ (1-s).im ↔ z ∈ dirichletZeroWindow χ⁻¹ s.im := by
    rw [mem_dirichletZeroWindow,mem_dirichletZeroWindow]
    have him : |(e z).im - (1-s).im| = |z.im-s.im| := by
      simp only [e,sub_im,one_im,zero_sub]
      rw [show -z.im - (-s.im) = -(z.im-s.im) by ring, abs_neg]
    rw [him]; change 0 < 1-z.re ∧ 1-z.re < 1 ∧ _ ∧ _ ↔ _
    constructor
    · rintro ⟨h0,h1,ht,hz⟩
      exact ⟨by linarith,by linarith,ht,(strip_zero_reflect_iff hχ (by linarith) (by linarith)).mp hz⟩
    · rintro ⟨h0,h1,ht,hz⟩
      exact ⟨by linarith,by linarith,ht,(strip_zero_reflect_iff hχ h0 h1).mpr hz⟩
  have hset : (dirichletZeroWindow χ⁻¹ s.im).image e = dirichletZeroWindow χ (1-s).im := by
    ext z
    constructor
    · intro hz; obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp hz; rw [←heu]; exact (hmem u).2 hu
    · intro hz; exact Finset.mem_image.mpr ⟨e z, (hmem (e z)).1 (by simpa [hee] using hz),hee z⟩
  unfold dirichletLocalPoleSum
  rw [←hset, Finset.sum_image (fun _ _ _ _ h => hin h),←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  obtain ⟨h0,h1,_,_⟩ := mem_dirichletZeroWindow.mp hz
  have h0' : 0 < (e z).re := by dsimp [e]; simp; linarith
  have h1' : (e z).re < 1 := by dsimp [e]; simp; linarith
  have hm := congrArg ENat.toNat (dirichlet_zeroOrder_reflection hχ h0 h1)
  simp only [dirichletNontrivialZeroOrder_eq_poleFree χ h0' h1',
    dirichletNontrivialZeroOrder_eq_poleFree χ⁻¹ h0 h1]
  change (analyticOrderNatAt (poleFreeLFunction χ) (1-z) : ℂ) / _ = _
  rw [show analyticOrderNatAt (poleFreeLFunction χ) (1-z) =
      analyticOrderNatAt (poleFreeLFunction χ⁻¹) z from hm]
  rw [show (1-s)-e z = -(s-z) by dsimp [e]; ring,div_neg]

private theorem im_ne_zero_imp_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 ∧ z ≠ 1 := by
  constructor <;> rintro rfl <;> simp at h

private theorem logDeriv_L_eq_completed {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (ht : z.im ≠ 0) (hL : completedLFunction χ z ≠ 0) :
    logDeriv (LFunction χ) z = logDeriv (completedLFunction χ) z - logDeriv (gammaFactor χ) z := by
  obtain ⟨h0,h1⟩ := im_ne_zero_imp_ne ht
  have hreg := gammaFactor_regular_off_real χ ht
  have he : LFunction χ =ᶠ[𝓝 z] (completedLFunction χ) / (gammaFactor χ) := by
    filter_upwards [isOpen_ne.mem_nhds h0] with w hw
    exact LFunction_eq_completed_div_gammaFactor χ w (.inl hw)
  rw [(logDeriv_congr_nhds he).self_of_nhds, logDeriv_div z hL hreg.2
    (differentiableAt_completedLFunction χ z (.inl h0) (.inl h1)) hreg.1]

/-- The conductor term and both archimedean terms in the differentiated primitive
functional equation. The nonvanishing of the reflected ordinary L-value is also provided. -/
theorem dirichlet_logDeriv_reflection {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) {s : ℂ} (ht : s.im ≠ 0) (hL : LFunction χ (1-s) ≠ 0) :
    LFunction χ⁻¹ s ≠ 0 ∧
    logDeriv (LFunction χ) (1-s) + logDeriv (LFunction χ⁻¹) s =
      -Complex.log (N:ℂ) - logDeriv (gammaFactor χ) (1-s) - logDeriv (gammaFactor χ⁻¹) s := by
  have ht' : (1-s).im ≠ 0 := by simpa using ht
  obtain ⟨hs0,hs1⟩ := im_ne_zero_imp_ne ht
  obtain ⟨hu0,hu1⟩ := im_ne_zero_imp_ne ht'
  have hlc : completedLFunction χ (1-s) ≠ 0 := by
    intro h; apply hL; rw [LFunction_eq_completed_div_gammaFactor χ (1-s) (.inl hu0),h,zero_div]
  have hfe := hχ.completedLFunction_one_sub s
  let p (w : ℂ) := (N:ℂ)^(w-1/2) * rootNumber χ
  have hprod : p s * completedLFunction χ⁻¹ s ≠ 0 := hfe ▸ hlc
  have hp := left_ne_zero_of_mul hprod
  have hrc := right_ne_zero_of_mul hprod
  have hroot : rootNumber χ ≠ 0 := right_ne_zero_of_mul hp
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hrreg := gammaFactor_regular_off_real χ⁻¹ ht
  refine ⟨by rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ s (.inl hs0)]; exact div_ne_zero hrc hrreg.2, ?_⟩
  rw [logDeriv_L_eq_completed χ ht' hlc, logDeriv_L_eq_completed χ⁻¹ ht hrc]
  have hcp := ((hasDerivAt_id s).sub_const (1/2:ℂ)).const_cpow (.inl hN)
  have hld : logDeriv p s = Complex.log (N:ℂ) := by
    rw [show p = fun w : ℂ => (N:ℂ)^(w-1/2)*rootNumber χ from rfl, logDeriv_mul_const _ _ hroot,logDeriv_apply]
    change deriv (fun w : ℂ => (N:ℂ)^(w-1/2)) s / _ = _
    rw [show deriv (fun w : ℂ => (N:ℂ)^(w-1/2)) s = (N:ℂ)^(s-1/2)*Complex.log (N:ℂ)*1 from hcp.deriv]
    field_simp [Complex.cpow_ne_zero_iff.mpr (.inl hN)]
  have he : (completedLFunction χ) ∘ (fun w : ℂ => 1-w) = p * completedLFunction χ⁻¹ :=
    funext hχ.completedLFunction_one_sub
  have hh := congrArg (fun f : ℂ → ℂ => logDeriv f s) he
  change logDeriv (completedLFunction χ ∘ (fun w : ℂ => 1-w)) s =
      logDeriv (p * completedLFunction χ⁻¹) s at hh
  rw [logDeriv_comp (g := fun w : ℂ => 1-w) (x:=s)
    (differentiableAt_completedLFunction χ (1-s) (.inl hu0) (.inl hu1)) (by fun_prop),
    logDeriv_mul s hp hrc (hcp.differentiableAt.mul_const _) (differentiableAt_completedLFunction χ⁻¹ s
      (.inl hs0) (.inl hs1)),hld] at hh
  rw [show deriv (fun w : ℂ => 1-w) s = -1 by simp] at hh
  linear_combination -hh

end TruthMines.Core.NumberTheory.Analytic
