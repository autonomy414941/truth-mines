/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Channels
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

namespace Data

variable {β : ℝ} (m : Data β) {j k : ℕ} {z : Point}

private theorem disjoint (h : j+2 ≤ k) {r : ℝ} (hj : r ∈ m.stage j) (hk : r ∈ m.stage k) :
    False := by
  have h1 : m.s k+m.e k ≤ m.s (j+2)+m.e (j+2) := m.right_edge.antitone h
  exact (m.left_separation (j+1)).not_ge (hj.1.trans (hk.2.trans h1))

/-- Each channel has a single possible packet on the full support of one
of its members, including the changeover intervals. -/
theorem active (hj : z.1 ∈ m.stage j) :
    m.u (color j) z = packet (m.U j) (m.p j) (m.n j) z := by
  unfold u series
  rw [tsum_eq_single j]
  · simp [Uc,blend]
  intro k hk
  by_cases h : color k = color j
  · have hn : z.1 ∉ m.stage k := by
      intro ht
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · have hg : k+1 ≠ j := by
          intro he
          rw [← he,color] at h
          cases hx : color k <;> simp [hx] at h
        exact m.disjoint (by omega : k+2 ≤ j) ht hj
      · have hg : j+1 ≠ k := by
          intro he
          rw [← he,color] at h
          cases hx : color j <;> simp [hx] at h
        exact m.disjoint (by omega : j+2 ≤ k) hj ht
    simp [Uc,blend,h,packet,(m.U_zero hn).eq_of_nhds]
  · simp [Uc,blend,h,packet]

theorem present (hz : 0 < z.1) (hs : z.1 < m.s 1) : ∃ i, m.u i z ≠ 0 := by
  obtain ⟨j,hj⟩ := m.covers hz hs
  refine ⟨color (j+1),?_⟩
  rw [m.active (m.in_stage _ hj),packet]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (m.U_pos hj).ne') (Complex.exp_ne_zero _)

def lowerWave (i : Bool) (j : ℕ) (z : Point) : ℂ :=
  if color j = i then
    ((m.lo j z.1 * m.F j z.1:ℝ):ℂ) * mode (m.p j) (m.n j) z.2.1 z.2.2 else 0

def upperWave (i : Bool) (j : ℕ) (z : Point) : ℂ :=
  if color j = i then
    ((m.hi j z.1 * m.F j z.1:ℝ):ℂ) * mode (m.p j) (m.n j) z.2.1 z.2.2 else 0

theorem residual (hb : 0 ≤ β) (i : Bool) (j : ℕ) (z : Point) :
    wave (packet (m.Uc i j) (m.p j) (m.n j)) z =
      m.lowerWave i j z + m.upperWave i j z := by
  by_cases h : color j = i
  · rw [packet_wave ((m.u_rapid hb i).smooth j)]
    simp only [lowerWave,upperWave,Uc,blend,h,ite_true]
    rw [m.radial hb]
    push_cast
    ring
  · simp [lowerWave,upperWave,Uc,blend,h,wave,packet]

private theorem transfer (a b f g t p n q l x y : ℝ) (he : a*f+b*g = t) :
    (a:ℂ)*(f*mode p n x y) +
      ((b:ℂ)*mode (p-q) (n-l) x y)*(g*mode q l x y) = t * mode p n x y := by
  rw [← he]
  push_cast
  linear_combination (b:ℂ)*g * mode_change p n q l x y

theorem interact (i : Bool) (j : ℕ) (z : Point) :
    packet (m.diag i j) 0 0 z * m.u i z +
      packet (m.mix j) (delta i m.p j) (delta i m.n j) z * m.u (!i) z =
        m.lowerWave i j z + m.upperWave i (j+1) z := by
  rw [m.diagonal_packet]
  by_cases h : z.1 ∈ m.seam j
  · obtain ⟨hj,hk⟩ := m.both h
    obtain ⟨h1,h2⟩ := m.matching j z.1
    by_cases h' : color j = i
    · subst i
      have he : color (j+1) ≠ color j := by
        rw [color]; cases color j <;> decide
      rw [m.active hj, ← show color (j+1) = !color j from rfl, m.active hk]
      simp only [diag,blend,delta,packet,lowerWave,upperWave,he,ite_true,ite_false,add_zero]
      exact transfer _ _ _ _ _ _ _ _ _ _ _ h1
    · have hi := color_other h'
      have he : (!i) = color j := by rw [← hi,color]; simp
      rw [he,m.active hj,show m.u i z = _ from hi ▸ m.active hk]
      simp only [diag,blend,delta,packet,lowerWave,upperWave,h',hi,ite_false,ite_true,zero_add]
      exact transfer _ _ _ _ _ _ _ _ _ _ _ h2
  · obtain ⟨h0,h1,h2⟩ := m.away h
    have h3 := (m.lo_zero (fun hh => h (m.before_sub j hh))).eq_of_nhds
    have h4 := (m.hi_zero (fun hh => h (m.after_sub j hh))).eq_of_nhds
    simp [diag,blend,ite_apply,h0,h1,h2,h3,h4,packet,lowerWave,upperWave]

end Data

end TruthMines.Results.SharpWaveThreshold
