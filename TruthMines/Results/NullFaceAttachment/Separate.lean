module

public import TruthMines.Results.NullFaceAttachment.Cap
public import TruthMines.Results.NullFaceAttachment.Osgood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Strict separation of the original labels at the null face -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart
namespace Sheet

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m} {F : Floor d}
  (S : Sheet F) {a b : Event} {s t : ℝ}

def level (u : ℝ) (p : Event) : Event := (p.1,p.2.1,u)

lemma level_cont (u : ℝ) : Continuous (level u) := by unfold level;fun_prop

def below (b : Event) (u : ℝ) := S.q ∘ level u ∘ S.W b

lemma W_lower {u : ℝ} (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0)
    (hu : |u| ≤ S.r/2) :
    Tendsto (level u ∘ S.W b) (𝓝[<] b.2.2) (𝓝 (level u b)) ∧
    ∀ᶠ s in 𝓝[<] b.2.2, ‖level u (S.W b s)‖ < S.r ∧ (S.W b s).1 < 0 := by
  have he : level u (S.apex b) = level u b := Prod.ext hv.symm rfl
  have h := S.wider hb
  have hl := (level_cont u).continuousAt.tendsto.comp (S.W_limit h hv)
  rw [he] at hl
  have hm : ‖level u b‖ < S.r :=
    S.shrink ⟨(norm_iff _).mpr ⟨(abs_v b).trans hb.1,(norm_x b).trans hb.1,hu⟩,hb.2⟩
  exact ⟨hl,(hl.norm.eventually_lt_const hm).and
    ((S.tail_mem h).mono fun _ hs => (S.W_opt h hs).2.1)⟩

lemma below_limit {u : ℝ} (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0)
    (hu : |u| ≤ S.r/2) :
    Tendsto (fun s => (S.below b u s).2.2) (𝓝[<] b.2.2) (𝓝 (S.height (level u b))) := by
  have ha : level u b ∈ closedSide (S.r/2) :=
    ⟨(norm_iff _).mpr ⟨(abs_v b).trans hb.1,(norm_x b).trans hb.1,hu⟩,hb.2⟩
  obtain ⟨hl,hm⟩ := S.W_lower hb hv hu
  exact (S.height_limit ha).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl,hm.mono fun _ h => ⟨h.1.le,h.2⟩⟩)

lemma compare_below {u : ℝ} (hb : b ∈ closedSide (S.r/2)) (hv : b.1 = 0)
    (hu : |u| ≤ S.r/2) (hu' : u < b.2.2) :
    S.height (level u b) < S.height b := by
  obtain ⟨H,h,hH,hd,hc⟩ := d.osc
  have h0 := S.wider hb
  rw [S.height_last hb hv,← sub_pos]
  have hg : Tendsto (gap (S.W b) (S.below b u)) (𝓝[<] b.2.2)
      (𝓝 (S.last b - S.height (level u b))) := (S.W_u h0).sub (S.below_limit hb hv hu)
  apply survives hH hg ((charge_cont d.K).continuousAt.tendsto.comp (S.W_limit h0 hv))
  filter_upwards [S.W_return hb hv,(S.W_lower hb hv hu).2,S.tail_mem h0,Ioo_mem_nhdsLT hu']
    with s hs hl hs' hlt
  let w := S.W b
  let q := S.below b u
  let a := level u (w s)
  have ha : a ∈ side S.r := ⟨hl.1.le,hl.2⟩
  have he : (Y (w s)).1 = s := congrArg Prod.fst (ray_image (S.earlier h0 hs'))
  have hh : mixed Y (w s) = ((w s).1,(w s).2.1,s) := Prod.ext rfl (Prod.ext rfl he)
  have huq : 0 < gap w q s := by
    have hj := S.u_mono ha (hh ▸ (show mixed Y (w s) ∈ side S.r from hs.1)) hlt.1
    rw [← hh] at hj
    unfold Sheet.u at hj
    rw [show S.q (mixed Y (w s)) = w s from hs.2] at hj
    exact sub_pos.mpr hj
  have hw : HasDerivAt w (vertical Y (w s)) s := d.hit.ray_deriv (S.earlier h0 hs')
  have ht : ContinuousAt (level u ∘ w) s := (level_cont u).continuousAt.comp hw.continuousAt
  have hq : ContinuousAt q s := (S.smooth hl.1 hl.2).continuousAt.comp (f := level u ∘ w) ht
  have hi : ∀ᶠ x in 𝓝 s, mixed Y (q x) = ((w x).1,(w x).2.1,(Y (q s)).1) := by
    have htime : (Y (q s)).1 = u := S.t_eq ha
    rw [htime]
    filter_upwards [ht.norm.eventually (gt_mem_nhds hl.1),
      hw.continuousAt.fst.eventually (gt_mem_nhds hl.2)] with x hx hx'
    exact S.inv _ ⟨hx.le,hx'⟩
  exact ⟨huq,d.gap_deriv (ray_src (S.earlier h0 hs')) (S.src ha) (S.v_eq ha) (S.x_eq ha)
    huq hw hq hi (hd _ huq).1 (hd _ huq).2 hc⟩

lemma height_mono {v : ℝ} {x : Plane} (hs : (v,x,s) ∈ closedSide (S.r/2))
    (ht : (v,x,t) ∈ closedSide (S.r/2)) (hst : s < t) :
    S.height (v,x,s) < S.height (v,x,t) := by
  rcases ht.2.eq_or_lt with hv|hv
  · exact S.compare_below ht hv ((abs_u _).trans hs.1) hst
  have ha : (v,x,s) ∈ side S.r := ⟨(S.shrink hs).le,hv⟩
  have hb : (v,x,t) ∈ side S.r := ⟨(S.shrink ht).le,hv⟩
  rw [S.height_eq ha,S.height_eq hb]
  exact S.u_mono ha hb hst

lemma P_inj : InjOn S.P (closedSide (S.r/2)) := by
  rintro ⟨v,x,s⟩ hs ⟨v',x',t⟩ ht he
  have hv : v = v' := congrArg Prod.fst he
  have hx : x = x' := congrArg (fun p : Event => p.2.1) he
  subst v' x'
  have hh : S.height (v,x,s) = S.height (v,x,t) := congrArg (fun p : Event => p.2.2) he
  rcases lt_trichotomy s t with h|rfl|h
  · exact False.elim ((S.height_mono hs ht h).ne hh)
  · rfl
  · exact False.elim ((S.height_mono ht hs h).ne hh.symm)

end Sheet

end TruthMines.Results.NullFaceAttachment
