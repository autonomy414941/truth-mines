module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Completion
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible

/-! # A normalized holomorphic logarithm of gamma on the right half-plane -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

private theorem gamma_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  intro m he
  rw [he, neg_re, natCast_re] at hz
  exact not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _)) hz

private theorem lift_deriv {f : ℂ → ℂ} (hf : ContinuousOn f {z | 0 < z.re})
    (he : EqOn (exp ∘ f) Gamma {z | 0 < z.re}) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt f (digamma z) z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hm := ho.mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from hz)
  have hd := HasDerivAt.of_comp_left (hf.continuousAt hm) (hasDerivAt_exp _)
    (gamma_diff hz).hasDerivAt (exp_ne_zero _) (he.eventuallyEq_of_mem hm)
  rw [show exp (f z) = Gamma z from he hz] at hd
  exact hd

theorem gamma_branch :
    ∃ f : ℂ → ℂ, ∀ z : ℂ, 0 < z.re →
      HasDerivAt f (digamma z) z ∧ exp (f z) = Gamma z ∧ f (conj z) = conj (f z) := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have ho1 : (1:ℂ) ∈ U := by change 0 < (1:ℂ).re; simp
  have hc : IsSimplyConnected U := by
    have := (convex_halfSpace_re_gt 0).contractibleSpace ⟨1,ho1⟩
    exact inferInstanceAs (SimplyConnectedSpace U)
  have hd : DifferentiableOn ℂ Gamma U := fun _ hz => (gamma_diff hz).differentiableWithinAt
  obtain ⟨g,hg,he⟩ := exists_continuousOn_eqOn_exp_comp hc ho hd.continuousOn
    (by rintro ⟨z,hz,he⟩; exact Gamma_ne_zero_of_re_pos hz he)
  let f := fun z => g z - g 1
  let r := fun z : ℂ => conj (f (conj z))
  have hf : ContinuousOn f U := hg.sub continuousOn_const
  have hr : ContinuousOn r U := (show Continuous (⇑(conj : ℂ →+* ℂ)) by fun_prop).comp_continuousOn
    (hf.comp (f := ⇑(conj : ℂ →+* ℂ)) (by fun_prop) (fun _ hz => hz))
  have ef : EqOn (exp ∘ f) Gamma U := by
    intro z hz
    change exp (g z - g 1) = _
    rw [exp_sub, show exp (g z) = Gamma z from he hz,
      show exp (g 1) = Gamma 1 from he ho1, Gamma_one, div_one]
  have er : EqOn (exp ∘ r) Gamma U := by
    intro z hz
    change exp (conj (f (conj z))) = _
    rw [exp_conj, show exp (f (conj z)) = Gamma (conj z) from ef (show conj z ∈ U from hz),
      Gamma_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hs : EqOn r f U := ho.eqOn_of_deriv_eq (convex_halfSpace_re_gt _).isPreconnected
    (fun _ hz => (lift_deriv hr er hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (lift_deriv hf ef hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (lift_deriv hr er hz).deriv.trans (lift_deriv hf ef hz).deriv.symm)
    ho1 (by simp [f,r])
  refine ⟨f, fun z hz => ⟨lift_deriv hf ef hz, ef hz, ?_⟩⟩
  simpa only [r, starRingEnd_self_apply] using congrArg (⇑conj) (hs (show z ∈ U from hz))

def gammaLog := Classical.choose gamma_branch

theorem gammaLog_spec {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt gammaLog (digamma z) z ∧ exp (gammaLog z) = Gamma z ∧
      gammaLog (conj z) = conj (gammaLog z) :=
  Classical.choose_spec gamma_branch z hz

end Infinity

end TruthMines.Results.PositiveTwists
