module

public import TruthMines.Results.TwistPatterns.Arch.Gamma
public import TruthMines.Results.TwistPatterns.Arch.Decay
public import TruthMines.Results.TwistPatterns.Reflection.Main

/-! # Uniform choices of the reflection data at weights L and L+8 -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistPatterns.Arch

open TruthMines.Results.HybridDensity Reflection
open Complex Filter Set Topology
open scoped ComplexConjugate

/-- The local Lipschitz constant is the only varying parameter. -/
def parameters (B : ℝ) : Params where
  θ := 1 / 6
  r := 1 / 8
  ts := 1 / 1000
  CL := max 1 B
  θ_pos := by norm_num
  θ_lt := by norm_num
  r_pos := by norm_num
  ts_pos := by norm_num
  ts_le := by norm_num
  CL_ge := le_max_left _ _

structure Large (L : ℕ) : Prop where
  weight : 2 ≤ (L : ℝ)
  log_one : 1 ≤ Real.log L
  high : 64 / 3 * loss ≤ Real.log L

lemma eventually_large : ∀ᶠ L in atTop, Large L := by
  have h : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (64 / 3 * loss))] with L h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

variable {n L : ℕ}

lemma strip_pos {x : ℝ} (hx : |x| ≤ 1 / 6) (t : ℝ) :
    0 < (1 / 2 + pt x t).re := by
  simp
  linarith [(abs_le.mp hx).1]

lemma slope (hn : 8 ≤ n) (hL : Large L) (i : Twist) {x : ℝ} (t : ℝ) (hx : |x| ≤ 1 / 6) :
    61 / 8 * ℓ L i t ≤ (logDeriv (G n L i) (1 / 2 + pt x t)).re := by
  have hℓ := ℓ_lower hL.weight i t
  have h : 0 ≤ ℓ L i t - loss := by linarith [hL.log_one, hL.high]
  refine le_trans ?_ (G_low n (by linarith [hL.weight] : 1 ≤ (L : ℝ)) i (strip_pos hx t))
  rw [show (1 / 2 + pt x t).im = t by simp]
  change _ ≤ (n : ℝ) * (ℓ L i t - loss)
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_trans (by linarith [hL.high]) (mul_le_mul_of_nonneg_right h8 h)

lemma reflection_decay (hn : 8 ≤ n) (hL : Large L) (i : Twist) (t : ℝ) :
    Real.exp (2 * (1 / 6) * (1 / 8) * ℓ L i t) * ‖G n L i (1 / 2 + pt (-(1 / 6)) t)‖ ≤
      E L i t * ‖G n L i (1 / 2 + pt (1 / 6) t)‖ := by
  have h := ratio_le (G := G n L i) (t := t) (by norm_num : (0 : ℝ) < 1 / 6)
    (fun _ hx => (G_regular _ _ _ (strip_pos hx t)).1)
    (fun _ hx => (G_regular _ _ _ (strip_pos hx t)).2)
    (fun _ hx => slope hn hL i t hx)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, E]
  congr 2
  ring

def data (B : ℝ) (hn : 8 ≤ n) (hL : Large L) :
    GammaData (parameters B) charsP where
  G := G n L
  ω := sign n
  ℓ := ℓ L
  E := E L
  G_an i s hs := by
    change 1 / 2 - 1 / 6 ≤ s.re at hs
    have hd : DifferentiableOn ℂ (G n L i) {z | 0 < z.re} :=
      fun _ hz => (G_regular _ _ _ hz).1.differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) s
      (by show 0 < s.re; linarith)
  G_ne i s hs := (G_regular _ _ _ (by change 1 / 2 - 1 / 6 ≤ s.re at hs; linarith)).2
  G_bar i s _ := G_conj _ _ i s
  ω_norm := sign_norm n
  ω_bar := sign_dual n
  ℓ_cont := ℓ_cont hL.weight
  ℓ_one i t := hL.log_one.trans (ℓ_lower hL.weight i t)
  ℓ_bar _ _ := rfl
  ℓ_even i t := by simp [ℓ]
  ℓ_log i t := by
    have := q_pos i
    exact Real.log_le_log (by change 0 < (i.q : ℝ) * _; positivity)
      (mul_le_mul_of_nonneg_left (add_le_add_left hL.weight _) this.le)
  E_nonneg _ _ := (Real.exp_pos _).le
  E_half := E_half hL.weight
  E_bar _ _ := rfl
  G3 i x t hx := by
    have h := slope hn hL i t hx
    rw [logDeriv_apply] at h
    change (1 / 2 + 1 / 8) * ℓ L i t ≤ _
    linarith [hL.log_one.trans (ℓ_lower hL.weight i t)]
  G4 := reflection_decay hn hL
  int := E_integrable hL.weight
  summ := mass_sum hL.weight

structure Sufficient (B CH : ℝ) (L : ℕ) : Prop extends Large L where
  size : lstar (parameters B) ≤ Real.log L
  small : ∑' i, mass L i ≤ etastar (parameters B) CH

lemma eventually_sufficient (B : ℝ) {CH : ℝ} (hCH : 0 ≤ CH) :
    ∀ᶠ L in atTop, Sufficient B CH L := by
  have h : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_large, h.eventually (eventually_ge_atTop (lstar (parameters B))),
    mass_small (etastar_pos (parameters B) hCH)] with L h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end TruthMines.Results.TwistPatterns.Arch
