module

public import TruthMines.Results.NullFaceAttachment.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The missing coordinate on the closed box and strict order in the interior -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

def height : Event → ℝ := extendFrom (side S.r) S.u

def P (b : Event) : Event := (b.1,b.2.1,S.height b)

lemma u_cont : ContinuousOn S.u (side S.r) := S.cont.snd.snd

lemma height_eq (ha : a ∈ side S.r) : S.height a = S.u a :=
  extendFrom_eq (subset_closure ha) (S.u_cont _ ha)

lemma height_last (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0) :
    S.height b = S.last b :=
  extendFrom_eq (dense_side S.hr.1 (S.wider hb)) (S.approach hb hv)

lemma height_limit (hb : b ∈ closedSide (S.r/2)) :
    Tendsto S.u (𝓝[side S.r] b) (𝓝 (S.height b)) := by
  rcases hb.2.eq_or_lt with hv|hv
  · rw [S.height_last hb hv]
    exact S.approach hb hv
  have h : b ∈ side S.r := ⟨(S.shrink hb).le,hv⟩
  rw [S.height_eq h]
  exact S.u_cont _ h

lemma height_cont : ContinuousOn S.height (closedSide (S.r/2)) :=
  continuousOn_extendFrom (fun _ hb => dense_side S.hr.1 (S.wider hb))
    (fun _ hb => ⟨_,S.height_limit hb⟩)

lemma small_zero : (0:Event) ∈ closedSide (S.r/2) :=
  ⟨by rw [norm_zero];exact half_pos S.hr.1 |>.le,le_rfl⟩

lemma height_zero : S.height 0 = 0 := by
  have hv : Tendsto (ray Y 0) (𝓝[<] 0) (𝓝 0) := d.hit.exit.2
  refine tendsto_nhds_unique ((S.height_limit S.small_zero).comp S.central)
    (hv.snd_nhds.snd_nhds.congr' ?_)
  filter_upwards [S.center] with t ht
  exact congrArg (fun p : Event => p.2.2) ht.symm

lemma P_cont : ContinuousOn S.P (closedSide (S.r/2)) :=
  continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk S.height_cont)

lemma P_zero : S.P 0 = 0 := Prod.ext rfl (Prod.ext rfl S.height_zero)

lemma P_eq (ha : a ∈ side S.r) : S.P a = S.q a := by
  unfold P
  rw [S.height_eq ha]
  exact (S.q_eq ha).symm

lemma u_mono {v : ℝ} {x : Plane} (hs : (v,x,s) ∈ side S.r)
    (ht : (v,x,t) ∈ side S.r) (hst : s < t) : S.u (v,x,s) < S.u (v,x,t) := by
  let l : ℝ → Event := fun w => (v,x,w)
  have hsub : MapsTo l (Icc s t) (side S.r) := by
    intro w hw
    obtain ⟨hv,hx,hs'⟩ := (norm_iff _).mp hs.1
    have ht' : |t| ≤ S.r := ((norm_iff _).mp ht.1).2.2
    exact ⟨(norm_iff _).mpr ⟨hv,hx,abs_le.mpr
      ⟨(abs_le.mp hs').1.trans hw.1,hw.2.trans (abs_le.mp ht').2⟩⟩,hs.2⟩
  have hc : Continuous l := by unfold l;fun_prop
  have hu := S.u_cont.comp hc.continuousOn hsub
  have he (w : ℝ) (hw : w ∈ Icc s t) : S.q (l w) = l ((S.u ∘ l) w) := S.q_eq (hsub hw)
  have hi : MapsTo l (Icc ((S.u ∘ l) t) ((S.u ∘ l) s)) Y.source := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := intermediate_value_Icc' hst.le hu hy
    rw [← he w hw]
    exact S.src (hsub hw)
  have hd (w : ℝ) : HasDerivAt l U w :=
    (hasDerivAt_const _ v).prodMk ((hasDerivAt_const _ x).prodMk (hasDerivAt_id' _))
  have hm : StrictMonoOn (time Y ∘ l) (Icc ((S.u ∘ l) t) ((S.u ∘ l) s)) :=
    strict_on (fun w hw => fstD (((d.smooth (hi hw)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt _ (hd w))) (fun _ hw => d.hit.future _ (hi hw))
  by_contra! hn
  have hh := hm.monotoneOn (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn) hn
  have hl (w : ℝ) (hw : w ∈ Icc s t) : (time Y ∘ l) ((S.u ∘ l) w) = w := by
    rw [comp_apply,← he w hw]
    exact S.t_eq (hsub hw)
  rw [hl _ (right_mem_Icc.mpr hst.le),hl _ (left_mem_Icc.mpr hst.le)] at hh
  exact hst.not_ge hh

end Sheet

end TruthMines.Results.NullFaceAttachment
