module

public import DirectSCC.Normal

/-! # Orientation and the differential on the initial hypersurface -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.MGHD

namespace TruthMines.Results.StrongCosmicCensorship
namespace Direct

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₃" => 𝓘(ℝ, Vec3)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  {a : VacuumInitialData Vec3 S}
variable {D H : Dev a} {e : D.M → H.M}

lemma Comparison.normal (h : Comparison D H e) (s : S) :
    (mfderiv I₄ I₄ e (D.marking.map s) (D.marking.normal s) : Vec4) = H.marking.normal s := by
  let x := D.marking.map s
  let L : Vec4 →L[ℝ] Vec4 := mfderiv I₄ I₄ e x
  let n : Vec4 := D.marking.normal s
  let v : Vec4 := L n
  have he : e x = H.marking.map s := h.marking s
  have hv : H.metric.form (e x) v v = -1 :=
    (h.iso x n n).trans (D.marking.unit s)
  have ht : H.metric.form (e x) (H.orient.field (e x)) v < 0 := by
    have h1 := (h.iso x (D.orient.field x) (D.orient.field x)).trans_lt (D.orient.timelike x)
    have h2 := (H.metric.symmetric (e x) _ _).trans_lt (h.time x)
    have h3 := (h.iso x (D.orient.field x) n).trans_lt (D.future_normal s)
    have h4 : v ≠ 0 := by
      intro h0
      let B : Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ := H.metric.form (e x)
      have h' : B v v = -1 := hv
      simp [h0] at h'
    exact H.metric.pair_neg_of_future h1 (H.orient.timelike _) h2
      ⟨(hv.trans_le (by norm_num)), h3.le⟩ h4
  refine normal_unique H s v (he ▸ hv) (he ▸ ht) ?_
  intro u
  have hd : L (mfderiv I₃ I₄ D.marking.map s u) = (mfderiv I₃ I₄ H.marking.map s u : Vec4) := by
    have h₁ := h.smooth.contMDiffAt (x := x)
    have h₂ := D.marking.embedded.contMDiff.mdifferentiableAt (x := s) (by simp)
    have hc := mfderiv_comp_apply (g := e) (f := D.marking.map) s
      (h₁.mdifferentiableAt (by simp)) h₂ u
    exact hc.symm.trans (congrArg (fun f : S → H.M => (mfderiv I₃ I₄ f s u : Vec4))
      (show e ∘ D.marking.map = H.marking.map from funext h.marking))
  have ho : H.metric.form (e x) v (L (mfderiv I₃ I₄ D.marking.map s u)) = 0 :=
    (h.iso x n _).trans (D.marking.orth s u)
  rw [hd] at ho
  exact (congrArg (fun z => H.metric.form z v (mfderiv I₃ I₄ H.marking.map s u)) he).symm.trans ho

end Direct
end TruthMines.Results.StrongCosmicCensorship
