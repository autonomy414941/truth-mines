module

public import TruthMines.Results.FiveBody.FieldBall
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# A uniform time of existence for separated data of bounded speed
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open Metric ODE
open scoped NNReal

lemma local_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {t h : ℝ} {a L K : ℝ≥0} {z : E} (hh : 0 < h)
    (hb : ∀ x ∈ closedBall z a, ‖f x‖ ≤ L)
    (hl : LipschitzOnWith K f (closedBall z a)) (hm : (L:ℝ)*(2*h) ≤ a) :
    ∃ α : ℝ → E, α t = z ∧ ∀ s ∈ Icc t (t+h), α s ∈ closedBall z a ∧
      HasDerivAt α (f (α s)) s := by
  let t₀ : Icc (t-2*h) (t+2*h) := ⟨t,by constructor <;> linarith⟩
  have hf : IsPicardLindelof (fun _ => f) t₀ z a 0 L K :=
    IsPicardLindelof.of_time_independent hb hl (by
      simp only [t₀,add_sub_cancel_left,sub_sub_cancel,max_self,NNReal.coe_zero,sub_zero]
      exact hm)
  have hz : z ∈ closedBall z ((0:ℝ≥0):ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := FunSpace.exists_isFixedPt_next hf hz
  have he (r : ℝ) (hr : r ∈ Icc (t-2*h) (t+2*h)) :
      α.compProj r = picard (fun _ => f) t z α.compProj r := by
    rw [FunSpace.compProj_of_mem hr]
    exact (congrArg (fun y : FunSpace t₀ z 0 L => y ⟨r,hr⟩) hα.symm).trans
      (FunSpace.next_apply hf hz α)
  refine ⟨α.compProj,(he t t₀.property).trans picard_apply₀,?_⟩
  intro s hs
  have hn : Icc (t-2*h) (t+2*h) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  refine ⟨α.compProj_mem_closedBall hf.mul_max_le,?_⟩
  exact ((hasDerivWithinAt_picard_Icc t₀.property hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    z (mem_of_mem_nhds hn)).congr_of_mem he (mem_of_mem_nhds hn)).hasDerivAt hn

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {d V t T : ℝ} {z : FullPhase ι}

theorem uniform_time (hm : ∀ i, 0 < m i) (hd : 0 < d) (hv : 0 ≤ V) :
    ∃ h > (0:ℝ), ∀ (t : ℝ) (z : FullPhase ι), Separated d z.1 → ‖z.2‖ ≤ V →
      ∃ (q u : ℝ → Config ι), (q t,u t) = z ∧ Regular m q u (Icc t (t+h)) := by
  have hn : 0 ≤ ∑ i, m i := Finset.sum_nonneg fun i _ => (hm i).le
  let a : ℝ≥0 := ⟨d/16,by positivity⟩
  let L : ℝ≥0 := ⟨V + d/16 + (∑ i, m i)/(d/2)^2,by positivity⟩
  let K : ℝ≥0 := ⟨1 + (∑ i, m i)*(44/(d/2)^3),by positivity⟩
  have ha : 0 < (a:ℝ) := by change 0 < d/16; positivity
  have hL : 0 < (L:ℝ) := by change 0 < V + d/16 + (∑ i, m i)/(d/2)^2; positivity
  let h := (a:ℝ)/(2*L)
  have hh : 0 < h := by unfold h; positivity
  refine ⟨h,hh,fun t z hs hu => ?_⟩
  obtain ⟨α,hα,hr⟩ := local_solution (t := t) (f := vectorField m) (a := a) (L := L)
    (K := K) (z := z) hh (fun _ hx => vector_bound hm hd hs hu hx)
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy => vector_variation hm hd hs hx hy)
    (by unfold h; field_simp; exact le_rfl)
  refine ⟨fun s => (α s).1,fun s => (α s).2,hα,?_,?_,?_⟩
  · intro s hs'
    exact (ContinuousLinearMap.fst ℝ (Config ι) (Config ι)).hasFDerivAt.comp_hasDerivAt s
      (hr s hs').2
  · intro s hs'
    exact (ContinuousLinearMap.snd ℝ (Config ι) (Config ι)).hasFDerivAt.comp_hasDerivAt s
      (hr s hs').2
  · intro s hs'
    exact (hs.ball hd (hr s hs').1).free (half_pos hd)

end TruthMines.FiveBody
