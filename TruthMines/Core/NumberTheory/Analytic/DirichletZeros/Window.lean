module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Weighted

/-! # The finite set of actual nontrivial zeros in a strict unit ordinate window -/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeromorphicOn Metric Set

/-- Support of the analytic divisor in a closed disc; this is always finite. -/
noncomputable def zerosInClosedDisc (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : Finset ℂ :=
  ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)).toFinset

theorem mem_zerosInClosedDisc {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c z : ℂ} (hc : f c ≠ 0)
    {r : ℝ} : z ∈ zerosInClosedDisc f c r ↔ z ∈ closedBall c r ∧ f z = 0 := by
  classical
  dsimp [zerosInClosedDisc]
  rw [Set.Finite.mem_toFinset]
  let D := divisor f (closedBall c r)
  change z ∈ D.support ↔ _
  have hale : AnalyticOnNhd ℂ f univ := fun u _ => hf.analyticAt u
  have ho := hale.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ c) (mem_univ z) ((hf.analyticAt c).analyticOrderAt_eq_zero.mpr hc ▸ ENat.zero_ne_top)
  have hs (hu : z ∈ closedBall c r) : z ∈ D.support ↔ f z = 0 := by
    change divisor f (closedBall c r) z ≠ 0 ↔ _
    rw [analytic_divisor_eq_orderNat (fun w _ => hf.analyticAt w) hu, Int.natCast_ne_zero]
    rw [← (hf.analyticAt z).analyticOrderAt_ne_zero, ← Nat.cast_analyticOrderNatAt ho]
    simp
  exact ⟨fun h => ⟨D.supportWithinDomain h,(hs (D.supportWithinDomain h)).mp h⟩,
    fun h => (hs h.1).mpr h.2⟩

private theorem center_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    poleFreeLFunction χ (dirichletZeroCenter t) ≠ 0 :=
  poleFreeLFunction_ne_zero_of_one_le_re χ (by simp)

private theorem window_mem_big_disc {z : ℂ} {t : ℝ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (ht : |z.im - t| < 1) : z ∈ closedBall (dirichletZeroCenter t) 4 := by
  rw [mem_closedBall_iff_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (z - dirichletZeroCenter t)
  rw [sub_re,sub_im,dirichletZeroCenter_re,dirichletZeroCenter_im,abs_of_neg (by linarith : z.re-2 < 0)] at hn
  linarith

/-- Actual nontrivial zeros in the strict window `|Im ρ - t| < 1`; multiplicities are evaluated
by `dirichletNontrivialZeroOrder`. -/
noncomputable def dirichletZeroWindow {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) : Finset ℂ := by
  classical
  exact (zerosInClosedDisc (poleFreeLFunction χ) (dirichletZeroCenter t) 4).filter fun z =>
    0 < z.re ∧ z.re < 1 ∧ |z.im - t| < 1

theorem poleFree_eq_zero_iff_strip {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {z : ℂ}
    (h1 : z.re < 1) : poleFreeLFunction χ z = 0 ↔ LFunction χ z = 0 := by
  classical
  have hn : z ≠ 1 := by rintro rfl; simp at h1
  by_cases hχ : χ = 1
  · subst χ; simp [poleFreeLFunction,LFunctionTrivChar₁,Function.update_of_ne hn,
      LFunctionTrivChar,sub_ne_zero.mpr hn]
  · simp [poleFreeLFunction,hχ]

/-- Membership describes zeros of the ordinary L-function, not a proxy or a selectable subset. -/
theorem mem_dirichletZeroWindow {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {t : ℝ} {z : ℂ} :
    z ∈ dirichletZeroWindow χ t ↔
      0 < z.re ∧ z.re < 1 ∧ |z.im - t| < 1 ∧ LFunction χ z = 0 := by
  classical
  change z ∈ Finset.filter _ _ ↔ _
  rw [Finset.mem_filter,mem_zerosInClosedDisc (differentiable_poleFreeLFunction χ) (center_ne χ t)]
  exact ⟨fun ⟨⟨_,hz⟩,h0,h1,ht⟩ =>
    ⟨h0,h1,ht,(poleFree_eq_zero_iff_strip χ h1).mp hz⟩,
    fun ⟨h0,h1,ht,hz⟩ => ⟨⟨window_mem_big_disc h0 h1 ht,(poleFree_eq_zero_iff_strip χ h1).mpr hz⟩,h0,h1,ht⟩⟩

/-- The finite principal-part sum over actual nontrivial zeros of a primitive character (and defined
identically for other characters). -/
noncomputable def dirichletLocalPoleSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑ z ∈ dirichletZeroWindow χ s.im, (dirichletNontrivialZeroOrder χ z : ℂ) / (s-z)

end TruthMines.Core.NumberTheory.Analytic
