module

public import TruthMines.Results.TwistDivisors.Euler.Completion
public import TruthMines.Results.TwistDivisors.Arch.Gamma
public import TruthMines.Results.TwistDivisors.Local.Polynomial
public import TruthMines.Results.TwistDivisors.Polar.Correction

/-! # Uniform choices of displacement scale and archimedean height -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Polar

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch LocalTheory Boundary
open scoped Classical

structure Tiny (c : ℝ) : Prop where
  positive : 0 < c
  narrow : c ≤ 1/24
  input : c * W ≤ 1/1000000
  shift : Cross.cost * c * W ≤ 1/20000

theorem tiny : ∃ c, Tiny c := by
  have h₀ : Tendsto (fun c : ℝ => c * W) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt
      (s := Ioi 0)).tendsto.mul_const W
  have h₁ : Tendsto (fun c : ℝ => Cross.cost * c * W) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_assoc,mul_zero] using h₀.const_mul Cross.cost
  have h : ∀ᶠ c : ℝ in 𝓝[>] 0, Tiny c := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/24)), h₀.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000000)),
      h₁.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20000))] with c h₀ h₁ h₂ h₃
    exact ⟨h₀, le_of_lt h₁, le_of_lt h₂, le_of_lt h₃⟩
  exact h.exists

variable {n L : ℕ} {c : ℝ}

def law (hn : 8 ≤ n) : Law (1/6) := polynomial (show 8 ≤ 2*n by omega) le_rfl

structure Large (hn : 8 ≤ n) (L : ℕ) : Prop where
  room : Estimates L (law hn)
  height : (64/3)*loss ≤ Real.log L

theorem large (hn : 8 ≤ n) : ∀ᶠ L in atTop, Large hn L := by
  have h : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ample (law hn),h.eventually (eventually_ge_atTop ((64/3)*loss))] with L h₁ h₂
  exact ⟨h₁,h₂⟩

variable {hn : 8 ≤ n} (hL : Large hn L)

include hL in
lemma slope (i : Twist) (z : ℂ) (hz : |z.re| ≤ 1 / 6) :
    (5/(4*(1/6)) + 1/8) * ℓ L i z.im ≤
      (logDeriv (fun w => G n L i (1/2+w)) z).re := by
  have hd : 0 < (1/2+z).re := by norm_num; linarith [(abs_le.mp hz).1]
  have hb := hL.room.toBase
  have hh := G_low n (by linarith [hb.weight] : 1 ≤ (L : ℝ)) i hd
  have e : logDeriv (fun w => G n L i (1/2+w)) z = logDeriv (G n L i) (1/2+z) := by
    rw [← Function.comp_def,logDeriv_comp (f := G n L i) (g := fun w => 1/2+w)
      (G_regular n L i hd).1 (differentiableAt_id.const_add _)]
    simp
  rw [e]
  rw [show (1/2+z).im = z.im by simp] at hh
  refine le_trans ?_ hh
  change _ ≤ n * (ℓ L i z.im - loss)
  have h₁ := hL.height.trans (ℓ_lower hb.weight i z.im)
  have h₂ := hb.one i z.im
  have h₃ : 8 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃)
    (show 0 ≤ ℓ L i z.im - loss by linarith)]

def frame (hL : Large hn L) : Frame L (1/6) where
  factor i z := G n L i (1/2 + z)
  phase := sign n
  unit := sign_norm n
  dual_phase := sign_dual n
  dual_factor i z := by rw [G_conj];simp [map_ofNat]
  regular i z hz := by
    have h₁ := G_regular n L i (s := 1/2+z) (by norm_num;unfold lo at hz;linarith)
    exact ⟨h₁.1.comp z (differentiableAt_id.const_add _), h₁.2⟩
  slope := slope hL

def system (hL : Large hn L) (hc : Tiny c) (A : Step c) : System L (1/6) where
  law := law hn
  pos := by norm_num
  width := le_rfl
  room := hL.room
  input := U A
  input_bound p := (U_le A hc.positive.le hc.narrow p).trans
    (mul_le_mul_of_nonneg_right hc.input (τ_nonneg p))
  offset := reg Cross.kernel A
  analytic := reg_diff Cross.kernel A Cross.cost_pos.le hc.positive.le hc.narrow
  real i _ hz := (reg_conj Cross.kernel A hc.narrow i hz).symm
  small i z hz := by
    refine (reg_le Cross.kernel A Cross.cost_pos.le hc.narrow i hz).trans ?_
    have hq := q_pos i
    have hl := hL.room.toBase
    have he : size i z.im ≤ 2 * ℓ L i z.im := by
      have h₀ : Real.log ((i.q : ℝ)*(2+|z.im|)) ≤ ℓ L i z.im := Real.log_le_log
        (by positivity) (mul_le_mul_of_nonneg_left (add_le_add_left hl.weight _) hq.le)
      rw [size]
      linarith [hl.one i z.im]
    exact (mul_le_mul_of_nonneg_right hc.shift (zero_le_one.trans (size_one i z.im))).trans
      (by linarith)

end TruthMines.Results.TwistDivisors.Polar
