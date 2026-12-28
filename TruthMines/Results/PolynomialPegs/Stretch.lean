module

public import TruthMines.Results.PolynomialPegs.Barriers
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

/-- A positive radial envelope for which no exponential controls the tail. -/
structure Slow (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ t, 0 < f t
  anti : Antitone f
  zero : Tendsto f atTop (𝓝 0)
  flat : ∀ T D c : ℝ, 0 < D → c < 1 → ∃ t ≥ T, c * f t < f (t+D)

variable {f : ℝ → ℝ} {ρ : ℝ}

/-- Anchor the comparison at the last flat interval before a known drop.
Every subsequent full block up to the drop contracts by a fixed factor. -/
theorem last_flat (h : Slow f) (hr : 0 < ρ) (hr' : ρ < 1)
    (recur : ∀ t : ℝ, ∃ z ≥ t, f (z+4) ≤ ρ*f z) {N : ℝ} (hn : 10 < N)
    {n : ℕ} (hj : ((ρ+1)/2)^n < ρ) :
    ∃ b ≥ 4, ((ρ+1)/2)*f b ≤ f (b+N) ∧ f (b+(n+1 : ℝ)*N) ≤ ρ*f b := by
  let d := (ρ+1)/2
  obtain ⟨t,ht,ht'⟩ := h.flat 4 N d (by linarith) (by unfold d; linarith)
  obtain ⟨z,hz,hz'⟩ := recur t
  have hc : IsClosed {s : ℝ | d*f s ≤ f (s+N)} := by
    have := h.cont
    exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨b,⟨⟨hb,hb'⟩,he⟩,hg⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
    (show (Icc 4 z ∩ {s : ℝ | d * f s ≤ f (s+N)}).Nonempty from ⟨t,⟨ht,hz⟩,ht'.le⟩)
  refine ⟨b,hb,he,?_⟩
  rcases le_total z (b+n*N) with e|e
  · exact (h.anti (show z+4 ≤ b+(n+1 : ℝ)*N by linarith)).trans
      (hz'.trans (mul_le_mul_of_nonneg_left (h.anti hb') hr.le))
  have hi (j : ℕ) (hle : j ≤ n) : f (b+(j+1 : ℝ)*N) ≤ d^j * f b := by
    induction j with
    | zero => simpa using h.anti (show b ≤ b+N by linarith)
    | succ j ih =>
      have h₁ : b < b+(j+1 : ℝ)*N := by
        have hN : 0 < N := by linarith
        exact lt_add_of_pos_right _ (by positivity)
      have h₂ : b+(j+1 : ℝ)*N ≤ z := by
        have hh : (j:ℝ)+1 ≤ n := by exact_mod_cast hle
        nlinarith
      have hx : f (b+(j+1 : ℝ)*N + N) ≤ d*f (b+(j+1 : ℝ)*N) := by
        exact le_of_not_ge fun hl => h₁.not_ge (hg (show b+(j+1 : ℝ)*N ∈ Icc 4 z ∩ _
          from ⟨⟨hb.trans h₁.le,h₂⟩,hl⟩))
      rw [Nat.cast_succ,add_mul _ 1,one_mul,← add_assoc,pow_succ',mul_assoc]
      exact hx.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hle))
        (by unfold d; positivity))
  exact (hi n le_rfl).trans (mul_le_mul_of_nonneg_right hj.le (h.pos _).le)

/-- Between two drops of relative size 1−ρ there is an arbitrarily long,
arbitrarily flat stretch. Only the left drop has a fixed time length. -/
structure Stretch (f : ℝ → ℝ) (ρ N L : ℝ) where
  u : ℝ
  b : ℝ
  v : ℝ
  init : 4 ≤ u
  start : u ≤ b
  room : b + N < v
  bound : v ≤ b+L
  left : f (u+4) ≤ ρ*f u
  flat : ((ρ+1)/2)*f b ≤ f (b+N)
  right : f v = ρ*f b
  control : ∀ s t : ℝ, u ≤ s → t ≤ v → t ≤ s+4 → ρ^2 * f s ≤ f t

theorem stretchExists (h : Slow f) (hr : 0 < ρ) (hr' : ρ < 1)
    (hi : f (4+4) ≤ ρ*f 4) {N : ℝ} (hn : 10 < N)
    (recur : ∀ t : ℝ, ∃ z ≥ t, f (z+4) ≤ ρ*f z)
    {n : ℕ} (hj : ((ρ+1)/2)^n < ρ) : Nonempty (Stretch f ρ N ((n+1 : ℝ)*N)) := by
  obtain ⟨b,hb,hf,hb'⟩ := last_flat h hr hr' recur hn hj
  have hc : IsClosed {s : ℝ | f (s+4) ≤ ρ*f s} := by
    have := h.cont
    exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨u,⟨⟨hui,hub⟩,hu⟩,hu'⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
    (show (Icc 4 b ∩ {s : ℝ | f (s+4) ≤ ρ*f s}).Nonempty from ⟨4,⟨le_rfl,hb⟩,hi⟩)
  have hmid : ∀ s, u ≤ s → s ≤ b → ρ * f s ≤ f (s+4) := by
    intro s hsu hsb
    have hb' : u < b := by
      change f (u+4) ≤ ρ * f u at hu
      by_contra! e
      obtain rfl := hub.antisymm e
      nlinarith [h.anti (show u+4 ≤ u+N by linarith), h.pos u]
    have hm : ∀ᶠ t in 𝓝[>] s, ρ * f t ≤ f (t+4) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show s < b+1 by linarith))] with t ht ht'
      rcases le_or_gt t b with e|e
      · exact le_of_not_ge fun hn' =>
          (lt_of_le_of_lt hsu (show s < t from ht)).not_ge
            (hu' (show t ∈ Icc 4 b ∩ _ from ⟨⟨hui.trans (hsu.trans (le_of_lt ht)),e⟩,hn'⟩))
      · by_cases te : t ≤ b+1
        · nlinarith [h.pos b, h.anti e.le, h.anti (show t+4 ≤ b+N by linarith)]
        · exact False.elim (te (le_of_lt ht'))
    exact le_of_tendsto_of_tendsto
      ((h.cont.continuousAt.const_mul ρ).continuousWithinAt)
      ((h.cont.comp (continuous_id.add continuous_const)).continuousWithinAt) hm
  have hw : b+N ≤ b+(n+1 : ℝ)*N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' hw h.cont.continuousOn
    (show ρ*f b ∈ Icc (f (b+(n+1 : ℝ)*N)) (f (b+N)) from ⟨hb',by nlinarith [h.pos b]⟩)
  have hroom : b+N < v := lt_of_le_of_ne hv.1 (by intro e; rw [← e] at he; nlinarith [h.pos b])
  refine ⟨⟨u,b,v,hui,hub,hroom,hv.2,hu,hf,he,?_⟩⟩
  intro s t hsu htv hts
  rcases le_total s b with e|e
  · have hs := hmid s hsu e
    nlinarith [h.anti hts, mul_pos hr (h.pos s)]
  · have hs := h.anti e
    have ht := h.anti htv
    nlinarith [h.pos s, mul_pos hr (h.pos s)]

end TruthMines.PolynomialPegs
