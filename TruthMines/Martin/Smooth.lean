module

public import TruthMines.Martin.Spread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Absolute continuity after three affine changes of rows -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Martin


def releaseRow (i : Row) (w : Pair) (d : Params) : Pair := w + plant i d

def randomize (i j k : Row) (t : Dice) (w : Pair) :=
  both (update k i t.2.2) (both (update j k t.2.1) (both (update i k t.1) w))

theorem measurable_randomize (i j k : Row) :
    Measurable (Function.uncurry (randomize i j k)) :=
  measurable_pair_update k i measurable_fst.snd.snd
    (measurable_pair_update j k measurable_fst.snd.fst
      (measurable_pair_update i k measurable_fst.fst measurable_snd))

theorem release_draw (i j : Row) (w : Pair) (d : Params) :
    both (update i j d) w = releaseRow i w (draw (w.1 j) (w.2 j) d) := by
  apply Prod.ext <;> funext r <;> by_cases hr : r = i <;>
    simp [both,update,rowOp,releaseRow,plant,draw,hr]

theorem update_event (i j : Row) {w : Pair} (h : w.1 j ≠ w.2 j) {P : Pair → Prop}
    (hp : ∀ᵐ b ∂noise, P (releaseRow i w b)) :
    ∀ᵐ d ∂noise, P (both (update i j d) w) := by
  simp_rw [release_draw]
  exact draw_event (P:=fun b => P (releaseRow i w b)) h hp

theorem release_ne (i : Row) (w : Pair) :
    ∀ᵐ d ∂noise, (releaseRow i w d).1 i ≠ (releaseRow i w d).2 i := by
  have hn : ∀ᵐ d ∂noise, w.1 i + d.1 ≠ w.2 i + d.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p:=fun d : Params => w.1 i + d.1 ≠ w.2 i + d.2)
      (measurableSet_eq_fun (measurable_const.add measurable_fst)
        (measurable_const.add measurable_snd)).compl).mpr ?_
    refine Eventually.of_forall fun a => ?_
    rw [ae_iff]
    simp only [ne_eq,not_not]
    refine measure_mono_null ?_ (coins_singleton (w.1 i + a - w.2 i))
    intro b hb
    exact (eq_sub_of_add_eq' hb.symm)
  simpa [releaseRow,plant] using hn

theorem release_other {i k : Row} (hik : i ≠ k) {w : Pair} (h : w.1 k ≠ w.2 k)
    (b : Params) : (releaseRow i w b).1 k ≠ (releaseRow i w b).2 k := by
  simpa [releaseRow,plant,hik.symm] using h

/-- If the source differs, two random updates supply the other two rows.
The first new row almost surely differs and can serve as source for the last update. -/
theorem randomize_ae {i j k : Row} (h : Distinct i j k) {w : Pair} (hw : w.1 k ≠ w.2 k)
    {P : Pair → Prop} (hp : ∀ᵐ x ∂independent, P x) :
    ∀ᵐ a ∂noise, ∀ᵐ b ∂noise, ∀ᵐ c ∂noise, P (randomize i j k (a,b,c) w) := by
  have ht := Measure.ae_ae_of_ae_prod ((spread_law h w).quasiMeasurePreserving.ae hp)
  apply update_event i k hw (P:=fun z => ∀ᵐ b ∂noise, ∀ᵐ c ∂noise,
    P (both (update k i c) (both (update j k b) z)))
  filter_upwards [ht,release_ne i w] with a ha hd
  apply update_event j k (release_other h.2.2 hw a) (P:=fun z => ∀ᵐ c ∂noise,
    P (both (update k i c) z))
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with b hb
  exact update_event k i (release_other h.1.symm hd b) hb

theorem rolls_ae {P : Dice → Prop} (hp : MeasurableSet {t | P t})
    (h : ∀ᵐ a ∂noise, ∀ᵐ b ∂noise, ∀ᵐ c ∂noise, P (a,b,c)) :
    ∀ᵐ t ∂rolls, P t := by
  refine (Measure.ae_prod_iff_ae_ae (μ:=noise) (ν:=noise.prod noise) (p:=P) hp).mpr ?_
  filter_upwards [h] with a ha
  exact (Measure.ae_prod_iff_ae_ae (μ:=noise) (ν:=noise) (p:=fun v => P (a,v))
    (measurable_const.prodMk measurable_id hp)).mpr ha

theorem smooth {i j k : Row} (h : Distinct i j k) {w : Pair} (hw : w.1 k ≠ w.2 k)
    {E : Set Pair} (hm : MeasurableSet E) (hp : independent E = 0) :
    ∀ᵐ t ∂rolls, randomize i j k t w ∉ E := by
  have ht : ∀ᵐ x ∂independent, x ∉ E :=
    ae_iff.mpr (measure_mono_null (fun x hx => not_not.mp hx) hp)
  have hu : Measurable (fun t => randomize i j k t w) :=
    Measurable.of_uncurry_right (f:=randomize i j k) (measurable_randomize i j k)
  exact rolls_ae (P:=fun t => randomize i j k t w ∉ E) (hu hm).compl
    (randomize_ae (P:=fun x => x ∉ E) h hw ht)

end TruthMines.Martin
