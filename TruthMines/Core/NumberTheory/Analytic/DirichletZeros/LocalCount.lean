module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Jensen
public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Reflection

/-!
# Local ordinate-window counts for primitive Dirichlet L-functions

A full height window `|Im ρ - t| ≤ 1` in the critical strip contains only logarithmically
many nontrivial zeros with multiplicity. The functional equation, not a hypothesis about
the critical line, controls its left half. The constants are independent of the character,
its conductor and the height.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter MeromorphicOn Metric Set

/-- On an analytic domain the divisor entry is the natural analytic multiplicity. -/
theorem analytic_divisor_eq_orderNat {f : ℂ → ℂ} {U : Set ℂ} (ha : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) :
    divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [ha.divisor_apply hz, analyticOrderNatAt]
  cases analyticOrderAt f z using ENat.recTopCoe <;> simp

/-- Every finite subcollection in a disc is bounded by its full analytic divisor mass. -/
theorem sum_analyticOrderNat_le_disc {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) (r : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ closedBall c r) :
    (∑ z ∈ S, (analyticOrderNatAt f z : ℤ)) ≤ ∑ᶠ z, divisor f (closedBall c r) z := by
  classical
  let D := divisor f (closedBall c r)
  let H := D.finiteSupport (isCompact_closedBall c r)
  have ha : AnalyticOnNhd ℂ f (closedBall c r) := fun z _ => hf.analyticAt z
  have hD : ∀ z, 0 ≤ D z := ha.divisor_nonneg
  rw [finsum_eq_finsetSum_of_support_subset (s := S ∪ H.toFinset) (fun z => D z)
    (by intro z hz; exact Finset.mem_union_right _ (H.mem_toFinset.mpr hz))]
  calc ∑ z ∈ S, (analyticOrderNatAt f z : ℤ) = ∑ z ∈ S, D z :=
          Finset.sum_congr rfl fun z hz => (analytic_divisor_eq_orderNat ha (hS z hz)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => hD z)

private theorem right_window_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (t : ℝ) (S : Finset ℂ) (hS : ∀ z ∈ S, 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im-t| ≤ 1) :
    (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ)) ≤
      Real.log (48 * N * (|t| + 5)^2) / Real.log (30/29) := by
  have hi := sum_analyticOrderNat_le_disc (differentiable_poleFreeLFunction χ) (dirichletZeroCenter t)
    (29/16) S (fun z hz => mem_dirichlet_jensen_disk (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2)
  exact (by exact_mod_cast hi : (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ)) ≤
    ((∑ᶠ z, divisor (poleFreeLFunction χ) (closedBall (dirichletZeroCenter t) (29/16)) z : ℤ) : ℝ))
    |>.trans (dirichlet_jensen_local_mass χ t)

/-- A fully explicit local zero estimate at every height for any finite set in the critical strip
window; nonzeros contribute zero and repeated zeros contribute their true analytic multiplicity. -/
theorem dirichlet_local_zero_count_explicit {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsPrimitive χ) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ |z.im - t| ≤ 1) :
    (∑ z ∈ S, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ)) ≤
      2 * (Real.log (48 * N * (|t| + 5) ^ 2) / Real.log (30/29)) := by
  classical
  let R := S.filter fun z => 1/2 ≤ z.re
  let L := S.filter fun z => ¬1/2 ≤ z.re
  let e : ℂ → ℂ := fun z => 1-z
  have inj : Function.Injective e := by intro x y h; dsimp [e] at h; linear_combination -h
  have hr := right_window_bound χ t R fun z hz => by
    obtain ⟨hzS,hzr⟩ := Finset.mem_filter.mp hz
    exact ⟨hzr, (hS z hzS).2.1.le, (hS z hzS).2.2⟩
  have hl := right_window_bound χ⁻¹ (-t) (L.image e) fun y hy => by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzS,hzr⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0,h1,ht⟩ := hS z hzS
    simp only [e, sub_re,one_re,sub_im,one_im,zero_sub,sub_neg_eq_add]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [show -z.im + t = -(z.im - t) by ring, abs_neg]; exact ht
  rw [Finset.sum_image (fun _ _ _ _ h => inj h), abs_neg] at hl
  have heq (z : ℂ) (hz : z ∈ L) :
      analyticOrderNatAt (poleFreeLFunction χ⁻¹) (e z) = analyticOrderNatAt (poleFreeLFunction χ) z := by
    obtain ⟨h0,h1,_⟩ := hS z (Finset.mem_filter.mp hz).1
    have h := dirichlet_zeroOrder_reflection hχ (s := 1-z)
      (by simp only [sub_re,one_re]; linarith) (by simp only [sub_re,one_re]; linarith)
    simpa [analyticOrderNatAt,e] using congrArg ENat.toNat h.symm
  have hleq : (∑ z ∈ L, (analyticOrderNatAt (poleFreeLFunction χ⁻¹) (e z) : ℝ)) =
      ∑ z ∈ L, (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ) :=
    Finset.sum_congr rfl fun z hz => by rw [heq z hz]
  rw [hleq] at hl
  have hs := Finset.sum_filter_add_sum_filter_not S (fun z : ℂ => 1/2 ≤ z.re)
    (fun z => (analyticOrderNatAt (poleFreeLFunction χ) z : ℝ))
  change (∑ z ∈ R, _) + (∑ z ∈ L, _) = _ at hs
  linarith

end TruthMines.Core.NumberTheory.Analytic
