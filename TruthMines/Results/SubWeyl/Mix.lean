module

public import TruthMines.Results.SubWeyl.Active

/-!
# Localization of logarithmic twists

Use a finite collection of fixed bumps. The remainder after each
cutoff is supported outside that bump's inner ball. We record only
the finite additive closure of the accepted local windows.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff

inductive Mix (L : Scale) (w : Word) (t : ℝ) : Window → Prop
  | zero : Mix L w t 0
  | leaf {f : Window} (h : Accept L w t f ∧ Accept L (.B .start) t f) : Mix L w t f
  | add {f g : Window} (hf : Mix L w t f) (hg : Mix L w t g) : Mix L w t (f+g)
  | congr {f g : Window} (h : Mix L w t f) (e : f =ᶠ[L.F] g) : Mix L w t g

def logTwist (f : Window) (p : ℕ → ℝ) := twist f p fun _ => log

variable {L : Scale} {w : Word} {t : ℝ} {p : ℕ → ℝ} {f : Window}

theorem Mix.smooth (hf : Mix L w t f) : ∀ᶠ i in L.F, Smooth (f i) := by
  induction hf with
  | zero => exact Eventually.of_forall fun _ => ⟨contDiff_const,HasCompactSupport.zero⟩
  | leaf h => exact h.1.base.2
  | add _ _ h k => filter_upwards [h,k] with i hi ki using hi.add ki
  | congr _ e h => filter_upwards [e,h] with i ei hi using ei ▸ hi

def frequency (p : ℕ → ℝ) (n : ℕ) := 2 + |p n|

theorem phase_size (hp : L.Size (frequency p) t) (ht : 0 < t) :
    L.Size (fun i => |p i|) t := by
  have ha : ∀ᶠ i in L.F, 4 ≤ frequency p i := by
    obtain ⟨d,h₁,h₂⟩ := exists_between ht
    filter_upwards [hp.lower h₂,(L.big h₁).eventually_ge_atTop 4] with i hi ki using ki.trans hi
  have hn : ∀ᶠ i in L.F, 0 < |p i| := by
    filter_upwards [ha] with i hi
    unfold frequency at hi
    linarith
  refine ⟨hn,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a h
    obtain ⟨d,h₁,h₂⟩ := exists_between h
    have he := ((L.size_X a).upper.const_mul 2 (by norm_num)).lt h₁
    filter_upwards [hp.lower h₂,he,ha,hn,L.pos] with i hi ki li pn pi'
    rw [lt_div_iff₀ pi',lt_log_iff_exp_lt pn]
    change L.X a i < _
    unfold frequency at hi li
    linarith
  · intro a h
    filter_upwards [hp.upper.lt h,hn,L.pos] with i hi pi' hi'
    rw [div_lt_iff₀ hi',log_lt_iff_lt_exp pi']
    exact lt_trans (by unfold frequency; linarith : |p i| < frequency p i) hi

theorem frequency_upper (hp : L.Size (frequency p) t) : L.Upper (fun i => |p i|) t :=
  hp.upper.mono (Eventually.of_forall fun i => by unfold frequency; linarith)

private theorem local_log (w : Word) (ht : 0 ≤ t) (hp : L.Size (frequency p) t)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ b : ContDiffBump c, ∀ ⦃f⦄, Light L f → Inside L f (tsupport b) →
      Accept L w t (logTwist f p) ∧ Accept L (.B .start) t (logTwist f p) := by
  obtain ⟨P,he,hl⟩ := log_chart hc
  obtain ⟨K,hk,hc',hv⟩ := (chart_room L w P).combine (chart_room L (.B .start) P)
  rw [he] at hk
  obtain ⟨b,hb⟩ := cutoff (inter_mem hk hl)
  refine ⟨b,?_⟩
  intro f hf hi
  have hi' : Inside L f K := hi.mono fun i e => e.trans (hb.trans inter_subset_left)
  have ha : Accept L w t (oscillate P (fun _ => P.a) p f) ∧
      Accept L (.B .start) t (oscillate P (fun _ => P.a) p f) := by
    rcases ht.eq_or_lt with h|h
    · subst t
      have hg : Light L (oscillate P (fun _ => P.a) p f) :=
        (weak_twist P.smooth tendsto_const_nhds hc'
          (frequency_upper hp) (hf.toSymbolOn.restrict K)).light (hi'.mul_left _) hc'
      exact ⟨hg.accept _,hg.accept _⟩
    · exact hv h tendsto_const_nhds (phase_size hp h) hf hi'
  suffices he : oscillate P (fun _ => P.a) p f =ᶠ[L.F] logTwist f p from
    ⟨ha.1.congr he,ha.2.congr he⟩
  filter_upwards [hi] with i si
  ext1 x
  by_cases hx : x ∈ tsupport (f i)
  · have hn : P.f P.a x = log x := (hb (si hx)).2
    simp only [oscillate,logTwist,twist,hn]
  · simp [oscillate,logTwist,twist,image_eq_zero_of_notMem_tsupport hx]

theorem log_mix (w : Word) (ht : 0 ≤ t) (hp : L.Size (frequency p) t)
    (hf : Light L f) {K : Set ℝ} (hc : IsCompact K) (h0 : (0:ℝ) ∉ K)
    (hs : Inside L f K) : Mix L w t (logTwist f p) := by
  classical
  choose b hb using fun x : K => local_log w ht hp (show (x:ℝ) ≠ 0 from
    fun h => h0 (h ▸ x.property))
  let U := fun x : K => Metric.ball (x:ℝ) (b x).rIn
  obtain ⟨s,hu⟩ := hc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (b _).rIn_pos⟩)
  have hi : Inside L f (⋃ x ∈ s, U x) := hs.mono fun i he => he.trans hu
  clear hs hu
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine Mix.zero.congr ?_
    filter_upwards [hi] with i ei
    ext1 x
    have he : x ∉ tsupport (f i) := fun hx => by simpa using ei hx
    simp [logTwist,twist,image_eq_zero_of_notMem_tsupport he]
  | @insert x s hx ih =>
    let w₁ := windowBump (b x)
    let w₂ : Window := fun i y => 1 + (-1) * w₁ i y
    have h₁ : SymbolOn L univ w₁ := bump_symbol _ _ _
    have h₂ : SymbolOn L univ w₂ := (SymbolOn.scalar (SoftOn.const_complex _ _ 1)).add
      ((SymbolOn.scalar (SoftOn.const_complex _ _ (-1))).mul h₁)
    let g := fun i y => f i y * w₁ i y
    let k := fun i y => f i y * w₂ i y
    have hg : Inside L g (tsupport (b x)) := by
      filter_upwards [bump_inside L (b := b x) (Subset.refl _)] with i hi'
      exact tsupport_mul_subset_right.trans hi'
    have hk : Inside L k (⋃ y ∈ s, U y) := by
      filter_upwards [hi] with i ei y hy
      have hy' : y ∈ U x ∪ ⋃ y ∈ s, U y := by
        simpa only [Finset.set_biUnion_insert] using ei (tsupport_mul_subset_left hy)
      apply hy'.resolve_left
      intro hxy
      have he : y ∉ tsupport (k i) := by
        apply notMem_tsupport_iff_eventuallyEq.mpr
        filter_upwards [Metric.isOpen_ball.mem_nhds hxy] with z hz
        have hh := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        simp [k,w₂,w₁,windowBump,hh]
      exact he hy
    refine ((Mix.leaf (hb x (hf.mul h₁) hg)).add (ih (hf.mul h₂) hk)).congr ?_
    apply Eventually.of_forall
    intro i
    ext1 y
    simp only [Pi.add_apply,logTwist,twist,w₂]
    ring

end TruthMines.Results.SubWeyl
