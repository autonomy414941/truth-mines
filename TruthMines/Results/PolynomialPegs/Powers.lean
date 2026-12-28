module

public import TruthMines.Results.PolynomialPegs.Crossing
public import TruthMines.Results.PolynomialPegs.Transfer

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)
variable {p q ρ R T k U μ : ℝ} {f : ℝ → ℝ}
variable {d V H ε : ℝ}

def NearPower (p q R ε μ : ℝ) : Prop :=
  ∀ {f : ℝ → ℝ} {T k U V H d : ℝ} {ρ : ℝ}, Quiet f p q ρ R T k μ U →
    ¬Nonempty (Pattern f p q ρ T k μ) →
    Crossing f U H d V → 0 < H → R ≤ d →
    ∀ t ≥ V, f (t+H) ≤ d*f t + ε*f V

theorem nearPower_of_quiet (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    (hr : 0 < R) (hR : R < 1) (he : 0 < ε) :
    ∀ᶠ μ in 𝓝[<] (1 : ℝ), NearPower p q R ε μ := by
  filter_upwards [level_transfer hp hq hs hR he] with μ hu
  intro f T k U V H d ρ h hn c hh hd t ht
  have hv := h.slow.pos V
  have hf := h.slow.cont
  let A (t : ℝ) := f t / f V
  let B (t : ℝ) := f (t+H) / f V
  have hz : Tendsto A atTop (𝓝 0) := by simpa [A] using h.slow.zero.div_const (f V)
  have hz' : Tendsto B atTop (𝓝 0) := hz.comp (tendsto_atTop_add_const_right _ H tendsto_id)
  have hc : B V = d := by unfold B; rw [c.exact_loss,mul_div_cancel_right₀ _ hv.ne']
  suffices B t ≤ B V*A t + ε by
    rw [hc] at this
    unfold B A at this
    rw [← mul_div_assoc,div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne'] at this
    exact this
  refine hu A B V (by unfold A; fun_prop) (by unfold B; fun_prop) hz hz'
    (div_self hv.ne') ?_ ?_ t ht
  · intro s hs
    exact ⟨div_pos (h.slow.pos _) hv,
      div_le_div_of_nonneg_right (h.slow.anti (by linarith)) hv.le,
      (div_le_one hv).mpr (h.slow.anti hs),
      div_le_div_of_nonneg_right (h.slow.anti (by linarith)) hv.le⟩
  · intro x y z hx hy hz ha hb he hl
    unfold A at ha hb he hl
    unfold B
    simp only [← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right hv,
      div_le_div_iff_of_pos_right hv] at ha hb he hl ⊢
    exact h.preserve hn c hh hr hd hx hy hz ha hb he hl

theorem NearPower.iterate (g : NearPower p q R ε μ) (h : Quiet f p q ρ R T k μ U)
    (e : ¬Nonempty (Pattern f p q ρ T k μ))
    (c : Crossing f U H d V) (hh : 0 < H) (hr : R ≤ d)
    (hd : 0 < d) (hd' : d < 1) (he : 0 < ε) (n : ℕ) :
    f (V+n*H) ≤ (d^n + n*ε)*f V := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ']
    refine (g h e c hh hr _ (le_add_of_nonneg_right (by positivity))).trans ?_
    have h1 := mul_le_mul_of_nonneg_left ih hd.le
    have h2 := mul_le_mul_of_nonneg_right hd'.le
      (show 0 ≤ (n:ℝ)*ε*f V from mul_nonneg (by positivity) (h.slow.pos V).le)
    linarith only [h1,h2]

end TruthMines.PolynomialPegs
