module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Eliminating boundary polynomials by replication and order of vanishing. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Filter Topology

/-- A bounded observable cannot have an increment uniformly close to a
constant larger than the error. -/
theorem bounded_increments {X : Type} (P : X → Prop) (next : X → X)
    (x₀ : X) (h₀ : P x₀) (hP : ∀ x, P x → P (next x))
    (f : X → ℝ) (M a ε : ℝ) (hf : ∀ x, P x → |f x| ≤ M)
    (ha : ∀ x, P x → |f (next x) - f x - a| ≤ ε) : |a| ≤ ε := by
  have hh (n : ℕ) : ∃ x, P x ∧ |f x - f x₀ - n*a| ≤ n*ε := by
    induction n with
    | zero => exact ⟨x₀,h₀,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨next x,hP x hx,?_⟩
      rw [Nat.cast_succ]
      exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (ha x hx)])
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M/(|a|-ε))
  rw [div_lt_iff₀ (by linarith : 0 < |a|-ε)] at hn
  obtain ⟨x,hx,he⟩ := hh n
  rcases le_total a 0 with h'|h'
  · rw [abs_of_nonpos h'] at hn
    linarith [abs_le.mp he,abs_le.mp (hf x hx),abs_le.mp (hf x₀ h₀)]
  rw [abs_of_nonneg h'] at hn
  linarith [abs_le.mp he,abs_le.mp (hf x hx),abs_le.mp (hf x₀ h₀)]

theorem low_order_zero (f : ℝ → ℝ) (hf : ContinuousAt f 0) {k : ℕ} (hk : k < 9)
    {δ D : ℝ} (hd : 0 < δ)
    (h : ∀ s, 0 < s → s ≤ δ → |s^k * f s| ≤ D * s^9) : f 0 = 0 := by
  have hh : (fun x => |f x|) ≤ᶠ[𝓝[>] (0:ℝ)] (fun x => D * x^(9-k)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with s hp he
    change 0 < s at hp
    apply le_of_mul_le_mul_left _ (pow_pos hp k)
    rw [←abs_of_pos (pow_pos hp k),←abs_mul,abs_of_pos (pow_pos hp k),
      mul_left_comm,←pow_add,Nat.add_sub_of_le hk.le]
    exact h s hp (le_of_lt he)
  have he : ContinuousAt (fun x : ℝ => D * x^(9-k)) 0 := by fun_prop
  have ht := le_of_tendsto_of_tendsto (hf.abs.continuousWithinAt.tendsto)
    (he.continuousWithinAt.tendsto) hh
  simpa [zero_pow (by omega : 9-k ≠ 0),abs_nonpos_iff] using ht

theorem boundary_zero (a b c d D δ : ℝ) (hd : 0 < δ)
    (h : ∀ s, 0 < s → s ≤ δ → |a*s^3 + b*s^4 + c*s^6 + d*s^8| ≤ D * s^9) :
    ∀ s : ℝ, a*s^3 + b*s^4 + c*s^6 + d*s^8 = 0 := by
  have ha : a = 0 := by
    have hh := low_order_zero (fun s => a+b*s+c*s^3+d*s^5) (by fun_prop)
      (by decide : 3 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst a
  have hb : b = 0 := by
    have hh := low_order_zero (fun s => b+c*s^2+d*s^4) (by fun_prop)
      (by decide : 4 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst b
  have hc : c = 0 := by
    have hh := low_order_zero (fun s => c+d*s^2) (by fun_prop)
      (by decide : 6 < 9) hd (D := D) (fun s hs he => by
        convert h s hs he using 2; ring)
    simpa using hh
  subst c
  have he : d = 0 := low_order_zero (fun _ => d) (by fun_prop)
    (by decide : 8 < 9) hd (D := D) (fun s hs he => by
      convert h s hs he using 2; ring)
  subst d
  simp

end TruthMines.Results.StrictStability
