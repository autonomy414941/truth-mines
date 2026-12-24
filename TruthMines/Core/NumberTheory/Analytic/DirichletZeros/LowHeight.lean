module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.FunctionalFraction
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.RightFraction

/-!
# Local partial fractions at arbitrarily small nonzero heights

The correction added to the ordinary logarithmic derivative is `1/(s-1)` for a principal
character, and minus the first trivial-zero pole `1/s` (even) or `1/(s+1)` (odd) otherwise.
With those terms explicit the absolute constant is uniform as the ordinate tends to zero.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter Filter Set Topology

/-- Pole / trivial-zero correction to the ordinary logarithmic derivative in `-1 ≤ Re s ≤ 2`. -/
noncomputable def dirichletPoleCorrection {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := by
  classical
  exact if χ = 1 then (s-1)⁻¹ else -gammaPole χ s

private theorem poleCorrection_pair {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    dirichletPoleCorrection χ (1-s) + dirichletPoleCorrection χ⁻¹ s =
      -(gammaPole χ (1-s)) - gammaPole χ⁻¹ s := by
  classical
  by_cases h : χ = 1
  · subst χ
    have he : (1 : DirichletCharacter ℂ N).Even := MulChar.one_apply isUnit_one.neg
    simp only [dirichletPoleCorrection,ite_eq_left,inv_one,gammaPole,he]
    rw [show (1-s)-1 = -s by ring,show s-1 = -(1-s) by ring,inv_neg,inv_neg]
    ring
  · have hi : χ⁻¹ ≠ 1 := by simpa using h
    simp [dirichletPoleCorrection,h,hi,sub_eq_add_neg]

private theorem right_pole_adjust {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hσ : 1/2 ≤ s.re) (ht : s.im ≠ 0) (hL : LFunction χ s ≠ 0) :
    poleFreeLFunction χ s ≠ 0 ∧
      ‖(logDeriv (LFunction χ) s + dirichletPoleCorrection χ s) - logDeriv (poleFreeLFunction χ) s‖ ≤ 2 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have h1 : s ≠ 1 := by rintro rfl; simp at ht
    have he : poleFreeLFunction (1 : DirichletCharacter ℂ N) =ᶠ[𝓝 s]
        (fun w : ℂ => w-1) * LFunction (1 : DirichletCharacter ℂ N) := by
      filter_upwards [isOpen_ne.mem_nhds h1] with w hw
      simp [poleFreeLFunction,LFunctionTrivChar₁,Function.update_of_ne hw,LFunctionTrivChar]
    refine ⟨by rw [he.self_of_nhds]; exact mul_ne_zero (sub_ne_zero.mpr h1) hL,?_⟩
    rw [(logDeriv_congr_nhds he).self_of_nhds,
      logDeriv_mul (f := fun w : ℂ => w-1) s (sub_ne_zero.mpr h1) hL (by fun_prop)
        (differentiableAt_LFunction _ s (.inl h1))]
    simp [dirichletPoleCorrection,logDeriv_apply,add_comm]
  · have hshift (w : ℂ) (hw : 1/2 ≤ w.re) : ‖w⁻¹‖ ≤ 2 := by
      have hn : 1/2 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
      rw [norm_inv, ←one_div]; apply (div_le_iff₀ (by linarith : 0 < ‖w‖)).2; linarith
    have hp : ‖gammaPole χ s‖ ≤ 2 := by
      unfold gammaPole; split
      · exact hshift s hσ
      · exact hshift (s+1) (by simp; linarith)
    simpa [poleFreeLFunction,hχ,dirichletPoleCorrection, hL] using hp

private theorem right_corrected_fraction :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, IsPrimitive χ →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 2 → s.im ≠ 0 → LFunction χ s ≠ 0 →
      ‖logDeriv (LFunction χ) s + dirichletPoleCorrection χ s - dirichletLocalPoleSum χ s‖ ≤
        A * Real.log ((N : ℝ) * (|s.im|+2)) := by
  obtain ⟨A,hA,ha⟩ := poleFree_local_fraction_right
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + 2 / Real.log 2,by positivity,?_⟩
  intro N _ χ hχ s hσ hσ' ht hz
  obtain ⟨hn,hb⟩ := right_pole_adjust χ hσ ht hz
  have hr := ha hχ s hσ hσ' hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  let L := Real.log ((N:ℝ)*(|s.im|+2))
  have hlog : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    exact (show (2:ℝ) ≤ |s.im|+2 by linarith [abs_nonneg s.im]).trans (le_mul_of_one_le_left (by positivity) hN)
  have h2 : 2 ≤ 2/Real.log 2 * L := by
    calc (2:ℝ) = 2/Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ _ := by gcongr
  exact (norm_sub_le_norm_sub_add_norm_sub _ (logDeriv (poleFreeLFunction χ) s) _).trans
    ((add_le_add hb hr).trans (by change 2+A*L ≤ (A+2/Real.log 2)*L; linarith))

/-- Uniform corrected local formula at **every nonzero ordinate**. The complete strip is covered
with no gap as `Im s → 0`; the polar and trivial-zero terms that become unbounded in that limit
are written explicitly instead of being hidden in an error term. -/
theorem davenport_local_fraction_all_nonzero_heights :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, IsPrimitive χ →
      ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s.im ≠ 0 → LFunction χ s ≠ 0 →
      ‖logDeriv (LFunction χ) s + dirichletPoleCorrection χ s - dirichletLocalPoleSum χ s‖ ≤
        C * Real.log ((N : ℝ) * (|s.im|+2)) := by
  obtain ⟨A,hA,ha⟩ := right_corrected_fraction
  obtain ⟨B,hB,hb⟩ := norm_logDeriv_gammaFactor_add_pole
  refine ⟨A+1+2*B,by positivity,?_⟩
  intro N _ χ hχ s hσ hσ' ht hz
  let L := Real.log ((N:ℝ)*(|s.im|+2))
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hNle : (N:ℝ) ≤ N*(|s.im|+2) := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg s.im])
  have hL : 0 ≤ L := Real.log_nonneg (hN.trans hNle)
  by_cases hc : 1/2 ≤ s.re
  · exact (ha hχ s hc hσ' ht hz).trans (by change A*L ≤ (A+1+2*B)*L; gcongr; linarith)
  let r : ℂ := 1-s
  have he : 1-r = s := by dsimp [r]; ring
  have him : |r.im| = |s.im| := by simp [r]
  have hhr : r.im ≠ 0 := by simpa [r] using ht
  obtain ⟨hrz,hFE⟩ := dirichlet_logDeriv_reflection hχ (s:=r) hhr (by rwa [he])
  rw [he] at hFE
  have hinv : IsPrimitive χ⁻¹ := by simpa [IsPrimitive, conductor_inv] using hχ
  have hrr : 1/2 ≤ r.re := by simp [r]; linarith
  have hrr' : r.re ≤ 2 := by simp [r]; linarith
  have hr := ha hinv r hrr hrr' hhr hrz
  have hg := hb χ s hσ hσ' ht
  have hg' := hb χ⁻¹ r (by linarith) hrr' hhr
  rw [him] at hr hg'
  change _ ≤ A*L at hr
  have hP := dirichletLocalPoleSum_reflect hχ r
  have hcor := poleCorrection_pair χ r
  rw [he] at hP hcor
  let E := logDeriv (LFunction χ⁻¹) r + dirichletPoleCorrection χ⁻¹ r - dirichletLocalPoleSum χ⁻¹ r
  let G := logDeriv (gammaFactor χ) s + gammaPole χ s
  let H := logDeriv (gammaFactor χ⁻¹) r + gammaPole χ⁻¹ r
  have hid : logDeriv (LFunction χ) s + dirichletPoleCorrection χ s - dirichletLocalPoleSum χ s =
      -E - Complex.log (N:ℂ) - G - H := by dsimp [E,G,H]; linear_combination hFE+hcor-hP
  have hlogN : ‖Complex.log (N:ℂ)‖ ≤ L := by
    rw [←Complex.ofReal_natCast, ←Complex.ofReal_log (by positivity),Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN)]
    exact Real.log_le_log (by positivity) hNle
  have htlog : Real.log (|s.im|+2) ≤ L := Real.log_le_log (by positivity)
    (le_mul_of_one_le_left (by positivity) hN)
  rw [hid]
  calc _ ≤ ((‖E‖ + ‖Complex.log (N:ℂ)‖) + ‖G‖) + ‖H‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ (le_refl _))
            refine (norm_sub_le _ _).trans (add_le_add ?_ (le_refl _))
            simpa only [norm_neg] using norm_sub_le (-E) (Complex.log (N:ℂ))
    _ ≤ _ := by
      change ‖E‖ ≤ A*L at hr
      change ‖G‖ ≤ _ at hg
      change ‖H‖ ≤ _ at hg'
      change _ ≤ (A+1+2*B)*L
      linarith [mul_le_mul_of_nonneg_left htlog hB.le]

end TruthMines.Core.NumberTheory.Analytic
