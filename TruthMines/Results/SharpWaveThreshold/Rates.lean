/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Size
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpWaveThreshold

variable {β : ℝ} {S : Windows} {f g : Family}

theorem Growth.base {w : ℕ → ℝ} (h : Growth S w f) : Bound S w f :=
  (h.jets 0).congr fun j r _ => by simp [jet]

theorem modest_compact {K : Set ℝ} (hk : IsCompact K) (h : ∀ j, S j ⊆ K)
    {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) : Modest S (fun _ => u) := by
  refine ⟨fun _ => hu,fun k => ?_⟩
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn
    (hu.continuous_iteratedDeriv k (by simp)).continuousOn
  have h0 := (Bound.constant S A).bound
  obtain ⟨C,hC,hC'⟩ := h0
  refine ⟨fun _ => zero_le_one,C,hC,fun j r hr => ?_⟩
  exact (hA r (h j hr)).trans ((le_abs_self _).trans (hC' j r hr))

/-- Propagate decay of the zeroth order term by the scalar equation f'=fg. -/
theorem rapid_of_derivative (hf : Smooth f) (hg : Modest S g)
    (he : ∀ j r, HasDerivAt (f j) (f j r * g j r) r)
    (hv : ∀ j, ∀ r ∈ S j, |f j r| ≤ decay j) : Growth S decay f := by
  refine ⟨hf,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨fun j => (exp_pos _).le,1,le_rfl,fun j r hr => ?_⟩
      simpa [jet] using hv j r hr
    | succ k =>
      have hb := Bound.jet_mul (k := k) hf hg.smooth
        (fun i hi => ih i (Nat.lt_succ_of_le hi)) (fun i _ => hg.jets i)
      rw [mul_one] at hb
      refine hb.congr fun j r _ => ?_
      rw [jet,iteratedDeriv_succ',jet]
      have hh : deriv (f j) = (f*g) j := funext fun t => (he j t).deriv
      rw [hh]

theorem exp_rapid (hf : Smooth f) (hg : Modest S g)
    (he : ∀ j r, HasDerivAt (f j) (g j r) r)
    (hv : ∀ j, ∀ r ∈ S j, f j r ≤ -(2:ℝ)^j) :
    Growth S decay (fun j r => exp (f j r)) := by
  apply rapid_of_derivative (fun j => (hf j).exp) hg (fun j r => (he j r).exp)
  intro j r hr
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (hv j r hr)

namespace Data

variable (m : Data β)

private theorem q_modest (hb : 0 ≤ β) :
    Modest m.stage (fun j => Q (m.p j) (m.n j)) := by
  have hf := (m.p_freq.size hb).modest m.stage
  have hg := (m.n_freq.size hb).modest m.stage
  have hi : Modest m.stage (fun _ => id) := by
    apply modest_compact (K := Icc 0 2) isCompact_Icc _ contDiff_id
    intro j r hr
    refine ⟨(m.stage_pos hr).le,?_⟩
    have hh := hr.2
    unfold Mesh.e at hh
    linarith [m.thin j,m.small j]
  have hq := (hf.left hf).sub (((modest_const m.stage 1).add (hi.left hi)).left (hg.left hg))
  have he : (fun j => Q (m.p j) (m.n j)) =
      (fun j _ => m.p j) * (fun j _ => m.p j) -
      ((fun _ _ => 1) + (fun _ => id) * (fun _ => id)) *
        ((fun j _ => m.n j) * (fun j _ => m.n j)) := by
    funext j r
    simp [Q,sq]
  rw [he]
  exact hq

theorem a_modest (hb : 0 ≤ β) : Modest m.stage m.a := by
  have hq := m.q_modest hb
  refine ⟨m.smooth,fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      have he := ((Size.constant 4).mul (m.n_freq.size hb)).bound m.stage
      obtain ⟨A,hA,hb'⟩ := he.bound
      refine ⟨he.pos,A,hA,fun j t ht => ?_⟩
      simp only [jet,iteratedDeriv_zero]
      obtain ⟨hl,hu⟩ := m.stage_slope ht
      rw [abs_of_pos (by linarith [m.B_pos j] : 0 < m.a j t)]
      refine hu.trans (le_trans ?_ (hb' j t ht))
      exact (mul_le_mul_of_nonneg_left (m.tuned j).size (by norm_num : (0:ℝ) ≤ 4)).trans
        (le_abs_self _)
    | succ k =>
      have hh := Bound.jet_mul (k := k) m.smooth m.smooth
        (fun i hi => ih i (Nat.lt_succ_of_le hi)) (fun i hi => ih i (Nat.lt_succ_of_le hi))
      rw [one_mul] at hh
      refine ((hq.jets k).sub hh).congr fun j t ht => ?_
      have he : deriv (m.a j) =ᶠ[𝓝 t] (Q (m.p j) (m.n j) - m.a j*m.a j) := by
        filter_upwards [m.inside ht] with r hr
        rw [(m.slope j r hr).1.deriv,sq]
        rfl
      simp only [jet, iteratedDeriv_succ', Pi.sub_apply, Pi.mul_apply]
      rw [he.iteratedDeriv_eq]
      exact iteratedDeriv_sub ((hq.smooth j).of_le (by simp)).contDiffAt
        (((m.smooth j).mul (m.smooth j)).of_le (by simp)).contDiffAt

def F (j : ℕ) (r : ℝ) := exp (m.phase j r)

def leftRatio (j : ℕ) (r : ℝ) := exp (m.phase j r-m.phase (j+1) r)

def rightRatio (j : ℕ) (r : ℝ) := exp (m.phase (j+1) r-m.phase j r)

theorem F_rapid (hb : 0 ≤ β) : Growth m.stage decay m.F :=
  exp_rapid m.phase_smooth (m.a_modest hb) m.phase_deriv fun _ _ hr => m.phase_decay hr

theorem ratio_before (hb : 0 ≤ β) : Growth m.before decay m.leftRatio := by
  have ha := m.a_modest hb
  have h1 := ha.restrict (T := m.seam) fun _ _ h => (m.both h).1
  have h2 := ha.step.restrict (T := m.seam) fun _ _ h => (m.both h).2
  exact exp_rapid (f := fun j t => m.phase j t - m.phase (j+1) t)
    (fun j => (m.phase_smooth j).sub (m.phase_smooth (j+1)))
    ((h1.sub h2).restrict m.before_sub)
    (fun j t => (m.phase_deriv j t).fun_sub (m.phase_deriv (j+1) t))
    (fun _ _ hr => m.before_decay hr)

theorem ratio_after (hb : 0 ≤ β) : Growth m.after decay m.rightRatio := by
  have ha := m.a_modest hb
  have h1 := ha.restrict (T := m.seam) fun _ _ h => (m.both h).1
  have h2 := ha.step.restrict (T := m.seam) fun _ _ h => (m.both h).2
  exact exp_rapid (f := fun j t => m.phase (j+1) t - m.phase j t)
    (fun j => (m.phase_smooth (j+1)).sub (m.phase_smooth j))
    ((h2.sub h1).restrict m.after_sub)
    (fun j t => (m.phase_deriv (j+1) t).fun_sub (m.phase_deriv j t))
    (fun _ _ hr => m.after_decay hr)

end Data

end TruthMines.Results.SharpWaveThreshold
