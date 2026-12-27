module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.LogDeriv
public import Mathlib.Analysis.Complex.HasPrimitives

/-! Remove a locally finite collection of simple principal parts on a disk.
All statements refer to punctured germs, allowing arbitrary assigned values at poles. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric
open scoped Classical

namespace Projection.Monodromy

def Principal (Q : ℂ → ℂ) (z b : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧
    Q =ᶠ[𝓝[≠] z] fun w => b / (w - z) + f w

def IntegralParts (Q : ℂ → ℂ) : Prop :=
  ∀ z, ∃ n : ℤ, Principal Q z n

variable {Q : ℂ → ℂ} {z b : ℂ}

theorem Principal.meromorphic (h : Principal Q z b) : MeromorphicAt Q z := by
  obtain ⟨f, hf, he⟩ := h
  have hp : MeromorphicAt (fun w : ℂ => b / (w - z) + f w) z :=
    MeromorphicAt.add (MeromorphicAt.div (by fun_prop) (by fun_prop)) hf.meromorphicAt
  exact hp.congr he.symm

theorem IntegralParts.meromorphic (h : IntegralParts Q) : Meromorphic Q :=
  fun w => (h w).choose_spec.meromorphic

theorem remove {D : Set ℂ} (h : ∀ z ∈ D, ∃ f, AnalyticAt ℂ f z ∧ Q =ᶠ[𝓝[≠] z] f) :
    ∃ g, AnalyticOnNhd ℂ g D ∧ ∀ z ∈ D, AnalyticAt ℂ Q z → g z = Q z := by
  have hm : MeromorphicOn Q D := by
    intro w hw
    obtain ⟨f, hf, he⟩ := h w hw
    exact hf.meromorphicAt.congr he.symm
  refine ⟨toMeromorphicNFOn Q D, ?_, ?_⟩
  · intro w hw
    obtain ⟨f, hf, he⟩ := h w hw
    have he' := (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm hw).trans
      (toMeromorphicNFAt_eventuallyEq_nhds_congr he)
    rw [toMeromorphicNFAt_eq_self.mpr hf.meromorphicNFAt] at he'
    exact hf.congr he'.symm
  · intro w hw hq
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hm hw,
      toMeromorphicNFAt_eq_self.mpr hq.meromorphicNFAt]

def ppSum (s : Finset ℂ) (n : ℂ → ℤ) : ℂ → ℂ := ∑ a ∈ s, (fun w => (n a : ℂ) / (w - a))

theorem ppSum_reg {s : Finset ℂ} (n : ℂ → ℤ) (hz : z ∉ s) :
    AnalyticAt ℂ (ppSum s n) z := by
  refine Finset.analyticAt_sum s ?_
  intro a ha
  have hne : z - a ≠ 0 := sub_ne_zero.mpr (fun h => hz (h.symm ▸ ha))
  exact AnalyticAt.div (by fun_prop) (by fun_prop) hne

theorem ppSum_erase {s : Finset ℂ} (n : ℂ → ℤ) (hz : z ∈ s) :
    ppSum s n = (fun w => (n z : ℂ) / (w-z)) + ppSum (s.erase z) n :=
  (Finset.add_sum_erase _ (fun a w => (n a : ℂ) / (w-a)) hz).symm

theorem IntegralParts.subtract_disk (hq : IntegralParts Q) (c : ℂ) (r : ℝ) :
    ∃ (s : Finset ℂ) (n : ℂ → ℤ) (g : ℂ → ℂ),
      AnalyticOnNhd ℂ g (ball c r) ∧ ∀ z ∈ ball c r, AnalyticAt ℂ Q z →
        z ∉ s ∧ g z = Q z - ppSum s n z := by
  have hm : MeromorphicOn Q (closedBall c r) := fun w _ => hq.meromorphic w
  have hf := (isCompact_closedBall c r).finite_sdiff_of_mem_codiscreteWithin
    hm.analyticAt_mem_codiscreteWithin
  let s := hf.toFinset
  have hs (w : ℂ) : w ∈ s ↔ w ∈ closedBall c r ∧ ¬ AnalyticAt ℂ Q w := by
    simp [s]
  choose n hn using hq
  have h (w : ℂ) (hw : w ∈ ball c r) :
      ∃ f, AnalyticAt ℂ f w ∧ (Q - ppSum s n) =ᶠ[𝓝[≠] w] f := by
    by_cases hw' : w ∈ s
    · obtain ⟨f, ha, he⟩ := hn w
      refine ⟨f - ppSum (s.erase w) n, ha.sub (ppSum_reg n (Finset.notMem_erase _ _)), ?_⟩
      rw [ppSum_erase n hw']
      filter_upwards [he] with u hu
      simp only [Pi.sub_apply, Pi.add_apply, hu]
      abel
    · have hwq : AnalyticAt ℂ Q w :=
        by_contra fun hq' => hw' ((hs w).2 ⟨ball_subset_closedBall hw, hq'⟩)
      exact ⟨_, hwq.sub (ppSum_reg n hw'), .refl _ _⟩
  obtain ⟨g, hg, he⟩ := remove h
  refine ⟨s, n, g, hg, ?_⟩
  intro w hw hwq
  have hw' : w ∉ s := fun h => ((hs w).1 h).2 hwq
  exact ⟨hw', he w hw (hwq.sub (ppSum_reg n hw'))⟩

end Projection.Monodromy
