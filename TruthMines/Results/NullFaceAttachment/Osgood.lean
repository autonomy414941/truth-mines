module

public import TruthMines.Results.NullFaceAttachment.Gap
public import TruthMines.Results.NullFaceAttachment.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One-sided Osgood comparison along the very same angular path -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart

lemma survives {t δ w : ℝ} {D H W : ℝ → ℝ} (hH : Tendsto H (𝓝[>] 0) atBot)
    (hD : Tendsto D (𝓝[<] t) (𝓝 δ)) (hW : Tendsto W (𝓝[<] t) (𝓝 w))
    (hd : ∀ᶠ s in 𝓝[<] t, 0 < D s ∧ ∃ v : ℝ, 0 ≤ v ∧
      HasDerivAt (fun x => H (D x) + W x) v s) : 0 < δ := by
  have he := hd.mono fun _ h => h.1
  have h0 := ge_of_tendsto hD (he.mono fun _ h => h.le)
  rcases h0.eq_or_lt with rfl|hp
  · have hb := (hH.comp (tendsto_nhdsWithin_iff.mpr ⟨hD,he⟩)).atBot_add hW
    let f := fun x => H (D x) + W x
    obtain ⟨s,hs,hm⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hd
    have h (u : ℝ) (hu : u ∈ Ico s t) : ∃ v, 0 ≤ v ∧ HasDerivAt f v u := (hm hu).2
    have hmon : MonotoneOn f (Ico s t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico s t)
      · intro u hu
        obtain ⟨_,_,hv⟩ := h u hu
        exact hv.continuousAt.continuousWithinAt
      · intro u hu
        obtain ⟨_,_,hv⟩ := h u (interior_subset hu)
        exact hv.differentiableAt.differentiableWithinAt
      · intro u hu
        obtain ⟨_,hn,hv⟩ := h u (interior_subset hu)
        rwa [hv.deriv]
    have h1 : ∀ᶠ u in 𝓝[<] t, u ∈ Ico s t :=
      mem_nhdsLT_iff_exists_Ico_subset.mpr ⟨s,hs,subset_rfl⟩
    obtain ⟨u,hu,hl⟩ := (h1.and (hb.eventually (eventually_lt_atBot (f s)))).exists
    exact False.elim ((hmon (left_mem_Ico.mpr hs) hu hu.1).not_gt hl)
  exact hp

/-- The accumulated error is a linear combination of the two
monotone optical parameters. -/
def charge (K : ℝ) (p : Event) : ℝ := (1+K)*p.1 + K*p.2.2

lemma charge_cont (K : ℝ) : Continuous (charge K) := by unfold charge;fun_prop

variable {g : Optical} {Y : Chart} {m : Event → Form} {d : Crossing g Y m}

/-- Gap between a timelike curve and a comparison curve. -/
def gap (w q : ℝ → Event) (s : ℝ) := (w s).2.2 - (q s).2.2

lemma Crossing.gap_deriv (d : Crossing g Y m) {w q : ℝ → Event} {s : ℝ}
    (hw : w s ∈ Y.source) (hq : q s ∈ Y.source)
    (hv : (q s).1 = (w s).1) (hx : (q s).2.1 = (w s).2.1) (hu : 0 < gap w q s)
    (hd : HasDerivAt w (vertical Y (w s)) s) (hc : ContinuousAt q s)
    (hz : ∀ᶠ x in 𝓝 s, mixed Y (q x) = ((w x).1,(w x).2.1,(Y (q s)).1))
    {H h : ℝ → ℝ} (hH : HasDerivAt H (h (gap w q s)) (gap w q s)) (hh : 0 < h (gap w q s))
    (hcost : ∀ (v : ℝ) (x : Plane) (u a : ℝ),
      (v,x,u) ∈ interiorBox → (v,x,a) ∈ interiorBox → a < u →
      ∀ z : Plane, -(1 + ‖z‖ ^ 2) ≤
        h (u - a) * (cost g (v,x,u) z - cost g (v,x,a) z)) :
    ∃ v, 0 ≤ v ∧ HasDerivAt (fun x => H (gap w q x) + charge d.K (w x)) v s := by
  let V := vertical Y (w s)
  have hf : HasDerivAt (mixed Y ∘ q) (V.1,V.2.1,(0:ℝ)) s :=
    ((fstD hd).prodMk ((fstD (sndD hd)).prodMk
      (hasDerivAt_const _ (Y (q s)).1))).congr_of_eventuallyEq hz
  obtain ⟨Z,hZ,he⟩ := d.mixed_velocity hq (hc.continuousWithinAt (s := univ)) hf.hasDerivWithinAt
  have heq : ((w s).1,(w s).2.1,(q s).2.2) = q s := Prod.ext hv.symm (Prod.ext hx.symm rfl)
  have hh' := hcost (w s).1 (w s).2.1 (w s).2.2 (q s).2.2 (d.hit.source hw)
    (heq.symm ▸ d.hit.source hq) (sub_pos.mp hu)
  rw [heq] at hh'
  have hi := d.comparison hw hq Z he hh hh'
  have hq' := hZ.hasDerivAt univ_mem
  have hD : HasDerivAt (gap w q) (V.2.2-Z.2.2) s := (sndD (sndD hd)).sub (sndD (sndD hq'))
  have hW := ((fstD hd).const_mul (1+d.K)).add ((sndD (sndD hd)).const_mul d.K)
  exact ⟨_,by rw [← add_assoc];exact hi,(hH.comp s hD).add hW⟩

end TruthMines.Results.NullFaceAttachment
