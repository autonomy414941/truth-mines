module

public import TruthMines.Martin.Machines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Finite tags distinguishing the inputs on sets of high probability -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace TruthMines.Martin

open scoped ProbabilityTheory


def likely (K : Kernel X X) := {x | 1/2 < (K x).real {x}}

variable {K : Kernel X X} [IsMarkovKernel K]

theorem measurable_likely : MeasurableSet (likely K) := by
  let diag := {p : Pair | p.2 = p.1}
  have hm : MeasurableSet diag := measurableSet_eq_fun measurable_snd measurable_fst
  exact measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left (κ:=K) hm).ennreal_toReal

theorem likely_bound (K : Kernel X X) [IsMarkovKernel K] :
    fair.real (likely K)ᶜ ≤ 2*(joining K).real {p | p.1 ≠ p.2} := by
  let E := {p : Pair | p.1 ≠ p.2}
  have hm : MeasurableSet E := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have he : ENNReal.ofReal (1/2) * fair (likely K)ᶜ ≤ joining K E := by
    rw [joining,Measure.compProd_apply hm, ← setLIntegral_const,
      ← lintegral_indicator measurable_likely.compl]
    apply lintegral_mono
    intro x
    by_cases h : x ∈ (likely K)ᶜ
    · rw [indicator_of_mem h]
      have hh : (K x).real {x} ≤ 1/2 := not_lt.mp h
      change _ ≤ K x (Prod.mk x ⁻¹' E)
      rw [show Prod.mk x ⁻¹' E = {x}ᶜ by ext; simp [E,eq_comm],
        ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      change _ ≤ (K x).real {x}ᶜ
      rw [measureReal_compl (measurableSet_singleton _),probReal_univ]
      linarith
    · rw [indicator_of_notMem h]
      exact zero_le
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hh
  change _ ≤ 2 * (joining K).real E
  simp only [Measure.real]
  linarith

theorem likely_inj {Y : Type*} {D : X → Y} (h : Along K D) : InjOn D (likely K) := by
  intro x hx y hy he
  by_contra hn
  have ha : 1/2 < (K x).real {x} := hx
  have hb : 1/2 < (K y).real {y} := hy
  rw [← h.constant x y he] at hb
  have hh : (K x).real ({x} ∪ {y}) ≤ 1 := measureReal_le_one
  rw [measureReal_union (disjoint_singleton.mpr hn) (measurableSet_singleton _)] at hh
  linarith

def tag (n : ℕ) (x y : X) : X := fun r i => if i < n then x r i else y r (i-n)

theorem measurable_tag (n : ℕ) {F : X → X} (hF : Measurable F) :
    Measurable (fun x => tag n x (F x)) := by
  apply Measurable.of_eval
  intro r
  apply Measurable.of_eval
  intro i
  by_cases h : i < n
  · simp only [tag,h,ite_true]
    exact (measurable_pi_apply i).comp (measurable_pi_apply r)
  · simp only [tag,h,ite_false]
    exact (measurable_pi_apply (i-n)).comp ((measurable_pi_apply r).comp hF)

theorem tag_degree (n : ℕ) (x y : X) : SameDegree (tag n x y) y := by
  induction n generalizing x with
  | zero => rw [show tag 0 x y = y by ext; simp [tag]]; exact same_equivalence.refl y
  | succ n ih =>
    have he : dropCol (tag (n+1) x y) = tag n (dropCol x) y := by
      ext r i
      simp [dropCol,dropBit,tag]
    have h := drop_degree (tag (n+1) x y)
    rw [he] at h
    exact h.symm.trans (ih _)

theorem tag_implies_label (n : ℕ) {F : X → X} {x y : X}
    (h : tag n x (F x) = tag n y (F y)) : label F n x = label F n y := by
  apply Prod.ext
  · funext r i
    change F x r i = F y r i
    simpa [tag] using congrFun (congrFun h r) (i+n)
  · funext r i
    change x r i.val = y r i.val
    simpa [tag] using congrFun (congrFun h r) i.val

theorem large_tag {F : X → X} (hF : Measurable F) (h : Selectors F) (hd : Diffuse F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ A : Set X, MeasurableSet A ∧ fair.real Aᶜ ≤ ε ∧
      InjOn (fun x => tag n x (F x)) A := by
  let δ := (ε / 2000)^2
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    (h.stable hF (show 0 < δ by unfold δ; positivity))).exists
  let K := resample (measurable_label hF n)
  refine ⟨n,hn,likely K,measurable_likely,?_,fun _ hx _ hy he =>
    likely_inj (resample_along (measurable_label hF n)) hx hy (tag_implies_label n he)⟩
  have hm : MeasurableSet {p : Pair | F p.1 = F p.2} :=
    measurableSet_eq_fun (hF.comp measurable_fst) (hF.comp measurable_snd)
  have ht := hs.diagonal hm (diffuse_independent hF hd) (coupled_eq hF n)
  have hc : cost δ ≤ ε/40 := by
    rw [cost,Real.sqrt_le_iff]
    exact ⟨by positivity,by unfold δ; nlinarith [sq_nonneg ε]⟩
  refine (likely_bound K).trans ?_
  change 2 * (coupling hF n).real {p | p.1 ≠ p.2} ≤ _
  linarith

end TruthMines.Martin
