module

public import TruthMines.Results.WeakStationaryEnd.Balance
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # The limiting quadratic form and uniformity

Testing along an arbitrary escaping family also allows the angular variable
and the lift defect to vary. Only three normalized scalars and the angle
have to be restricted to compact sets.
-/

variable {g : Sym2Field4} {R a q : ℝ}

def size (g : Sym2Field4) (r : ℝ) (p : Vec4) (e : ℝ) :=
  √(-X g p + vy g r p ^ 2 + e ^ 2)

private lemma unit_size {p : Vec4} (hx : X g p < 0) (r e : ℝ) :
    0 < size g r p e ∧
    (√(-X g p) / size g r p e)^2 + (vy g r p / size g r p e)^2 +
      (e / size g r p e)^2 = 1 := by
  have hz : 0 < -X g p := by linarith
  have hp : 0 < -X g p + vy g r p ^ 2 + e ^ 2 := by positivity
  refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, Real.sq_sqrt hz.le]
  unfold size
  rw [Real.sq_sqrt hp.le, div_self hp.ne']

private lemma positiveForm {b v w : ℝ} (hq : 0 < q) (hu : q ≤ 1/2)
    (he : b^2 + v^2 + w^2 = 1) :
    0 < q*b^2 + w*v + 8*((2+q)*v^2) - 4*w*(-w-v) - 2*q*w^2 := by
  have hv := mul_nonneg hq.le (sq_nonneg v)
  have hw := mul_le_mul_of_nonneg_right hu (sq_nonneg w)
  linarith only [congrArg (fun z : ℝ => q*z) he, hq, hv, hw,
    sq_nonneg (w + v), sq_nonneg v, sq_nonneg w]

lemma compactValue {ι : Type*} (l : Ultrafilter ι) {f : ι → ℝ} {a b : ℝ}
    (hm : ∀ᶠ i in (l : Filter ι), f i ∈ Icc a b) :
    ∃ x, Tendsto f (l : Filter ι) (𝓝 x) := by
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds' (l.map f) hm
  exact ⟨x,hx⟩

structure Good (g : Sym2Field4) (R q r θ : ℝ) (p : Vec4) (e : ℝ) : Prop where
  reg : Regular g {x | R < radius x} p
  first : |A g 1 p| < 1/8
  second : |A g 2 p| < 1/8
  mc : 0 < mc g θ p
  sign : 0 < balance g q r θ p e

namespace End

variable (h : End g R a) (hq : 0 < q) (hu : q ≤ 1/2)
include h hq hu

private lemma goodLimit {ι : Type*} {l : Ultrafilter ι} (s : Scale (l : Filter ι)) (hs : Far s)
    {θ : ι → ℝ} {t : ℝ} (ht : Tendsto θ (l : Filter ι) (𝓝 t)) (e : ι → ℝ) :
    ∀ᶠ i in (l : Filter ι), Good g R q (s.r i) (θ i) (s.p i) (e i) := by
  let d := fun i => size g (s.r i) (s.p i) (e i)
  let B := fun i => √(-X g (s.p i)) / d i
  let V := fun i => vy g (s.r i) (s.p i) / d i
  let E := fun i => e i / d i
  have hd : ∀ᶠ i in (l : Filter ι), 0 < d i ∧ B i^2 + V i^2 + E i^2 = 1 := by
    filter_upwards [inside hs R] with i hi using unit_size (h.sign _ hi) _ _
  have hc (u : ι → ℝ) (h0 : ∀ᶠ i in (l : Filter ι), u i ^ 2 ≤ 1) :
      ∃ x, Tendsto u (l : Filter ι) (𝓝 x) := by
    apply compactValue l (a := -1) (b := 1)
    filter_upwards [h0] with i hi
    constructor <;> nlinarith
  obtain ⟨b,hb⟩ := hc B (hd.mono fun i hi => by linarith [hi.2, sq_nonneg (V i), sq_nonneg (E i)])
  obtain ⟨v,hv⟩ := hc V (hd.mono fun i hi => by linarith [hi.2, sq_nonneg (B i), sq_nonneg (E i)])
  obtain ⟨w,hw⟩ := hc E (hd.mono fun i hi => by linarith [hi.2, sq_nonneg (B i), sq_nonneg (V i)])
  have he : b^2 + v^2 + w^2 = 1 := tendsto_nhds_unique
    (((hb.pow 2).add (hv.pow 2)).add (hw.pow 2)) (tendsto_const_nhds.congr' (hd.mono
      fun _ hi => hi.2.symm))
  have hz : Mode s g d b v := ⟨hs,hb,by simpa only [Ratio,pow_one] using! hv⟩
  have hh := hz.balanceLim h ht (e := e) (w := w) hw q
  filter_upwards [h.regular hs, (h.beta1 hs).val0.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/8)),
    (h.beta2 hs).val0.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/8)),
    (h.mcLim hs ht).eventually (lt_mem_nhds zero_lt_one),
    hh.eventually (lt_mem_nhds (positiveForm hq hu he)), hd] with i hr h1 h2 h3 h4 h5
  refine ⟨hr,h1,h2,h3,?_⟩
  by_contra! hn
  exact h4.not_ge (div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _))

theorem good : ∃ L : ℝ, 0 < L ∧
    ∀ p : Vec4, L ≤ radius p → ∀ r : ℝ, |r| ≤ 2 * radius p →
    ∀ θ ∈ Icc 0 (2*π), ∀ e : ℝ, Good g R q r θ p e := by
  by_contra! hx
  have hh (x : ℝ) := hx (max 1 x) (lt_max_of_lt_left zero_lt_one)
  choose p hp r hr θ ht e he using hh
  let l := Ultrafilter.of (atTop : Filter ℝ)
  let s : Scale (l : Filter ℝ) := ⟨p,r⟩
  have hs : Far s := by
    refine ⟨?_, Eventually.of_forall hr⟩
    exact (tendsto_atTop_mono (f := id) (fun i => (le_max_right 1 i).trans (hp i))
      tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨t,hθ⟩ := compactValue l (f := θ) (a := 0) (b := 2*π) (Eventually.of_forall ht)
  obtain ⟨i, hi⟩ := (goodLimit h hq hu (l := l) s hs hθ e).exists
  exact he i hi

end End
end TruthMines.Results.WeakStationaryEnd
