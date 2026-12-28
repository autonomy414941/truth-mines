module

public import TruthMines.Results.PolynomialPegs.Window

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}
variable {d V H ε : ℝ}

/-- The last time a specified factor is lost in one step. -/
structure Crossing (f : ℝ → ℝ) (U H d V : ℝ) : Prop where
  start : U ≤ V
  exact_loss : f (V+H) = d*f V
  lower : ∀ t ≥ V, d*f t ≤ f (t+H)

theorem last_loss (h : Slow f) (hi : f (U+H) ≤ d*f U)
    (ht : ∀ᶠ t in atTop, d*f t < f (t+H)) : ∃ V, Crossing f U H d V := by
  let S := {t : ℝ | f (t+H) ≤ d*f t}
  have hc : IsClosed S := by
    have := h.cont
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he : S.Nonempty := ⟨U,hi⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 ht
  have hb : BddAbove S := ⟨K,fun t ht' => le_of_not_gt fun h' => (hK t h'.le).not_ge ht'⟩
  let V := sSup S
  have hV : f (V+H) ≤ d*f V := hc.csSup_mem he hb
  have hg (t : ℝ) (ht' : V ≤ t) : d*f t ≤ f (t+H) := by
    have hh : ∀ᶠ s in 𝓝[>] t, d*f s ≤ f (s+H) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact le_of_not_ge fun hf => (lt_of_le_of_lt ht' (show t < s from hs)).not_ge
        (le_csSup hb (show s ∈ S from hf))
    exact le_of_tendsto_of_tendsto ((h.cont.continuousAt.const_mul d).continuousWithinAt)
      ((h.cont.comp (continuous_id.add continuous_const)).continuousWithinAt) hh
  exact ⟨V,le_csSup hb (show U ∈ S from hi),hV.antisymm (hg V le_rfl),hg⟩

theorem Crossing.steps (c : Crossing f U H d V) (hd : 0 < d) (hh : 0 < H)
    (n : ℕ) {t : ℝ} (ht : V ≤ t) : d^n * f t ≤ f (t+n*H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hd.le).trans (c.lower _
      (ht.trans (le_add_of_nonneg_right (by positivity))))

theorem Quiet.preserve (h : Quiet f p q ρ R T k μ U)
    (e : ¬Nonempty (Pattern f p q ρ T k μ))
    (c : Crossing f U H d V) (hh : 0 < H) (hr : 0 < R) (hd : R ≤ d)
    {x y z : ℝ} (hx : V ≤ x) (hy : V ≤ y) (hz : V ≤ z)
    (ha : f y < μ*f x) (hb : f z < μ*f y) (hc : R*f x ≤ f z)
    (hl : f y < μ^3 * (p*f x+q*f z)) :
    μ^3 * f (y+H) ≤ p*f (x+H)+q*f (z+H) := by
  by_contra! hno
  apply e
  have h1 := h.apart (c.start.trans hx) ha
  have h2 := h.apart (c.start.trans hy) hb
  refine h.test (x := y) (y := y+H) h1 h2 (by simpa using hl)
    (by convert hno using 2 <;> ring_nf) ?_
  intro t ht
  rw [uIcc_of_le (le_add_of_nonneg_right hh.le)] at ht
  have hk := h.width
  have h3 := h.slow.anti (show x ≤ t-(y-x) by linarith [ht.1])
  have h4 := h.slow.anti (show t ≤ z+H by linarith [ht.2])
  refine ⟨by linarith [c.start,ht.1],?_⟩
  calc
    _ ≤ R^2*f x := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = R*(R*f x) := by ring
    _ ≤ d*f z := mul_le_mul hd hc (mul_pos hr (h.slow.pos _)).le (hr.le.trans hd)
    _ ≤ _ := (c.lower z hz).trans h4

end TruthMines.PolynomialPegs
