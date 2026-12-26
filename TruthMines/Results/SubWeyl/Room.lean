module

public import TruthMines.Results.SubWeyl.Inactive

/-!
# Local tests on a phase chart

For a specified finite word we will find one fixed compact neighborhood
of each center. Every smooth amplitude there with subpower seminorms
passes the test, also when parameters drift towards the center.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Set Real
open scoped ContDiff ComplexConjugate

variable {L : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def oscillate (P : Chart E) (θ : ℕ → E) (p : ℕ → ℝ) (f : Window) :=
  twist f p fun i => P.f (θ i)

/-- The neighborhood may depend on the word and germ, but not on the
sequence of multipliers, amplitudes or parameters. -/
def Room (L : Scale) (P : Chart E) (V : Test) :=
  ∃ K ∈ 𝓝 P.c, IsCompact K ∧
    ∀ ⦃t θ p f⦄, 0 < t → Tendsto θ L.F (𝓝 P.a) → L.Size (fun i => |p i|) t →
      Light L f → Inside L f K → V t (oscillate P θ p f)

variable {P : Chart E} {θ : ℕ → E} {p : ℕ → ℝ} {f : Window} {t : ℝ}

theorem oscillate_smooth (P : Chart E) (θ : ℕ → E) (p : ℕ → ℝ) (hf : Light L f) :
    ∀ᶠ i in L.F, Smooth (oscillate P θ p f i) := by
  filter_upwards [(hf.base 0).2] with i hi
  exact ⟨hi.1.mul (wave_smooth.comp (contDiff_const.mul (P.smooth.slice _))),hi.2.mul_right⟩

theorem oscillate_base (P : Chart E) (θ : ℕ → E) (p : ℕ → ℝ) (hf : Light L f)
    (t : ℝ) : Base L t (oscillate P θ p f) := by
  refine ⟨?_,oscillate_smooth P θ p hf⟩
  obtain ⟨r,hr,hfr⟩ := (hf.base t).1
  refine ⟨r,hr,?_⟩
  filter_upwards [hfr] with i hi
  refine ⟨hi.1,fun x => ?_,fun x h => hi.2.2 x (left_ne_zero_of_mul h)⟩
  simpa [oscillate,twist] using hi.2.1 x

theorem Scale.Size.vanish {h : ℕ → ℝ} {s : ℝ}
    (hh : L.Size (fun i => |h i|) s) (hs : s < 0) :
    Tendsto h L.F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro b hb
  obtain ⟨d,hd,hd'⟩ := exists_between hs
  have he : Tendsto (L.X d) L.F (𝓝 0) :=
    tendsto_exp_atBot.comp (L.large.const_mul_atTop_of_neg hd')
  filter_upwards [hh.upper d hd,(tendsto_order.mp he).2 _ hb] with i hi hi'
    using by simpa [Real.dist_eq] using hi.trans_lt hi'

theorem Scale.Size.mul_abs {h : ℕ → ℝ} {s : ℝ}
    (hp : L.Size (fun i => |p i|) t) (hh : L.Size (fun i => |h i|) (-s)) :
    L.Size (fun i => |p i * h i|) (t-s) := by
  rw [sub_eq_add_neg]
  exact (hp.mul hh).congr (Eventually.of_forall fun i => (abs_mul _ _).symm)

theorem base_room (L : Scale) (P : Chart E) [FiniteDimensional ℝ E] :
    Room L P (Base L) := by
  obtain ⟨K,hk,h⟩ := exists_compact_mem_nhds P.c
  exact ⟨K,h,hk,fun _ θ p _ _ _ _ hf _ => oscillate_base P θ p hf _⟩

variable [FiniteDimensional ℝ E]

theorem delta_phase (P : Chart E) (θ : ℕ → E) (p h : ℕ → ℝ) (f : Window) :
    delta (oscillate P θ p f) h =
      oscillate P.shifted (fun n => (θ n,h n)) (fun n => p n*h n) (delta f h) := by
  funext i x
  simp only [delta,oscillate,twist,Chart.shifted,map_mul,conj_wave]
  have he : wave (p i * h i * secant P.f (θ i,h i) x) =
      wave (p i * P.f (θ i) (x+h i)) * wave (-(p i * P.f (θ i) x)) := by
    rw [mul_assoc,P.smooth.secant_eq,← wave_add]
    congr 1
    ring
  rw [he]
  ring

theorem shift_room {w : Word} (h : Room L P.shifted (Accept L w)) :
    Room L P (Shift L (Accept L w)) := by
  obtain ⟨K,hK,hc,hv⟩ := h
  refine ⟨K,hK,hc,?_⟩
  intro t θ p f ht hθ hp hf hi d s hd hs hs'
  rw [delta_phase]
  have hθ' : Tendsto (fun i => (θ i,d i)) L.F (𝓝 P.shifted.a) :=
    hθ.prodMk_nhds (hd.vanish (neg_neg_of_pos (hs' ht)))
  have hi' : Inside L (delta f d) K :=
    hi.mono fun i e => (delta_support _ _).trans e
  have hf' := hf.delta_light d
  have hp' := hp.mul_abs hd
  by_cases hpos : 0 < t-s
  · rw [max_eq_right hpos.le]
    exact hv hpos hθ' hp' hf' hi'
  · rw [max_eq_left (not_lt.mp hpos)]
    apply Light.accept
    apply (weak_twist P.shifted.smooth hθ' hc
      (hp'.upper.weaken (not_lt.mp hpos)) (hf'.toSymbolOn.restrict K)).light _ hc
    exact hi'.mul_left _

end TruthMines.Results.SubWeyl
