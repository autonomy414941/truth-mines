module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Jet

/-!
# Vanishing to high order bounds sections on a smaller ball

A single linear relation among all the jets makes the corresponding
linear combination exponentially small by Schwarz's lemma.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Graph

open Finset Filter Asymptotics Metric
open scoped Topology

variable {n d : ℕ} {ι : Type} [Fintype ι]

def combine (f : ι → Chart n → ℂ) (c : ι → ℂ) (x : Chart n) : ℂ :=
  ∑ i, c i * f i x

def Kill (p : ι → Series n) (d : ℕ) (c : ι → ℂ) : Prop :=
  ∀ a : Index n d, ∑ i, c i * jet (p i) d a = 0

theorem Kill.polynomial {p : ι → Series n} {c : ι → ℂ} (h : Kill p d c) (x : Chart n) :
    ∑ i, c i * (p i).partialSum (d+1) x = 0 := by
  simp only [jet_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  simp only [mul_left_comm (c _) (mon x a), ← Finset.mul_sum, h a, mul_zero]

theorem Kill.estimate {p : ι → Series n} {c : ι → ℂ} {f : ι → Chart n → ℂ}
    (h : Kill p d c) (hp : ∀ i, HasFPowerSeriesAt (f i) (p i) 0) :
    (combine f c) =O[𝓝 0] (fun x => ‖x‖ ^ (d+1)) := by
  let r (i : ι) (x : Chart n) := c i * (f i x - (p i).partialSum (d+1) x)
  have he : combine f c = ∑ i, r i := by
    funext x
    simp only [combine, Finset.sum_apply, r, mul_sub, Finset.sum_sub_distrib, h.polynomial, sub_zero]
  rw [he]
  apply IsBigO.sum
  intro i _
  simpa only [zero_add] using ((hp i).isBigO_sub_partialSum_pow (d+1)).const_mul_left (c i)

theorem Kill.schwarz {p : ι → Series n} {c : ι → ℂ} {f : ι → Chart n → ℂ}
    (h : Kill p d c) (hp : ∀ i, HasFPowerSeriesAt (f i) (p i) 0)
    {R M : ℝ} (hR : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (f i) (ball 0 R))
    (hb : ∀ y ∈ ball (0 : Chart n) R, ‖combine f c y‖ ≤ M)
    {x : Chart n} (hx : x ∈ ball (0 : Chart n) (R/2)) :
    ‖combine f c x‖ ≤ M * ((1:ℝ)/2)^(d+1) := by
  have est := h.estimate hp
  have zero : combine f c 0 = 0 := by
    obtain ⟨C,hC⟩ := est.bound
    have he := hC.self_of_nhds
    simpa using he
  have h₁ : DifferentiableOn ℂ (combine f c) (ball 0 R) :=
    DifferentiableOn.fun_sum fun i _ => (hd i).const_mul (c i)
  have h₂ : Set.MapsTo (combine f c) (ball 0 R) (closedBall (combine f c 0) M) := by
    intro y hy
    simpa [zero, mem_closedBall] using hb y hy
  have h₃ : (fun x => combine f c x - combine f c 0) =o[𝓝 0] (fun w => ‖w-0‖ ^ d) := by
    simpa only [zero, sub_zero] using
      est.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self d))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  have h₄ := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO h₁ h₂ h₃
    (ball_subset_ball (show R/2 ≤ R by linarith) hx)
  rw [zero,dist_zero_right] at h₄
  apply h₄.trans
  apply mul_le_mul_of_nonneg_left _ hm
  apply pow_le_pow_left₀ (div_nonneg dist_nonneg hR.le)
  rw [div_le_iff₀ hR]
  rw [mem_ball] at hx
  linarith

end Graph

end

end TruthMines.MixedRamification
