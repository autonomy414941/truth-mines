/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Periodic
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

open scoped ComplexConjugate

def color : ℕ → Bool
  | 0 => false
  | j+1 => !color j

theorem color_other {j : ℕ} {i : Bool} (h : color j ≠ i) : color (j+1) = i := by
  rw [color]
  cases hj : color j <;> cases i <;> simp_all

def blend (i : Bool) (f g : Family) : Family := fun j => if color j = i then f j else g j

theorem rapid_zero : Rapid 0 := by
  refine ⟨fun _ => contDiff_const,fun k =>
    ⟨fun j => (exp_pos _).le,1,le_rfl,fun j r _ => ?_⟩⟩
  simp [jet,decay,exp_pos _ |>.le]

theorem blend_rapid (i : Bool) {f g : Family} (hf : Rapid f) (hg : Rapid g) :
    Rapid (blend i f g) := by
  refine ⟨fun j => ?_,fun k => ?_⟩
  · unfold blend
    split
    · exact hf.smooth j
    · exact hg.smooth j
  obtain ⟨A,hA,h1⟩ := (hf.jets k).bound
  obtain ⟨B,hB,h2⟩ := (hg.jets k).bound
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  refine ⟨(hf.jets k).pos,max A B,hA.trans (le_max_left _ _),fun j r hr => ?_⟩
  unfold jet blend
  split
  · exact (h1 j r hr).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha.le (le_max_left _ _) _) (exp_pos _).le)
  · exact (h2 j r hr).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb.le (le_max_right _ _) _) (exp_pos _).le)

def delta (i : Bool) (p : ℕ → ℝ) (j : ℕ) :=
  if color j = i then p j-p (j+1) else p (j+1)-p j

variable {β : ℝ} {p : ℕ → ℝ}

theorem delta_frequency (i : Bool) (hb : 0 ≤ β) (h : Frequency β p) :
    Frequency β (delta i p) := by
  apply (h.sub (h.step hb)).of_le
  intro j
  rw [delta,Pi.sub_apply]
  split <;> simp [abs_sub_comm]

theorem delta_lattice (i : Bool) (h : ∀ j, lattice (p j)) (j : ℕ) :
    lattice (delta i p j) := by
  unfold delta
  split
  · exact (h j).sub (h _)
  · exact (h _).sub (h j)

namespace Data

variable (m : Data β)

def Uc (i : Bool) : Family := blend i m.U 0
def diag (i : Bool) : Family := blend i m.rightDiag m.leftDiag

def u (i : Bool) := series (m.Uc i) m.p m.n
def diagonal (i : Bool) := series (m.diag i) 0 0
def off (i : Bool) := series m.mix (delta i m.p) (delta i m.n)

def V (i k : Bool) : Field := if i = k then m.diagonal i else m.off i

theorem loc_u (i : Bool) : Located m (m.Uc i) := by
  intro j r hr
  simp [Uc,blend,ite_apply,(m.U_zero hr).eq_of_nhds]

theorem loc_diag (i : Bool) : Located m (m.diag i) := by
  intro j r hr
  obtain ⟨_,h1,h2⟩ := m.away (j := j) (r := r) fun h => hr (m.both h).1
  simp [diag,blend,ite_apply,h1,h2]

theorem loc_mix : Located m m.mix :=
  fun _ _ hr => (m.away fun h => hr (m.both h).1).1

theorem u_rapid (hb : 0 ≤ β) (i : Bool) : Rapid (m.Uc i) :=
  blend_rapid i (m.U_rapid hb) rapid_zero

theorem regular_u (hb : 0 ≤ β) (i : Bool) : ∃ D : ℝ, 0 < D ∧ regular β D (m.u i) :=
  series_regular hb (m.u_rapid hb i) m.p_freq m.n_freq
    (fun j => ⟨(m.tuned j).lp,(m.tuned j).ln⟩) (m.loc_u i)

theorem regular_V (hb : 0 ≤ β) (i k : Bool) : ∃ D : ℝ, 0 < D ∧ regular β D (m.V i k) := by
  unfold V
  split
  · exact series_regular hb (blend_rapid i (m.rightDiag_rapid hb) (m.leftDiag_rapid hb))
      (Frequency.zero β) (Frequency.zero β) (fun _ => ⟨lattice_zero,lattice_zero⟩) (m.loc_diag i)
  · exact series_regular hb (m.mix_rapid hb) (delta_frequency i hb m.p_freq)
      (delta_frequency i hb m.n_freq)
      (fun j => ⟨delta_lattice i (fun k => (m.tuned k).lp) j,
        delta_lattice i (fun k => (m.tuned k).ln) j⟩) m.loc_mix

theorem hermitian (i k : Bool) (z : Point) : m.V i k z = conj (m.V k i z) := by
  by_cases h : i = k
  · subst k
    simp only [V,ite_true,diagonal,series,Complex.conj_tsum]
    apply tsum_congr
    intro j
    simp [packet,mode,oscillation]
  simp only [V,h,Ne.symm h,ite_false,off,series,Complex.conj_tsum]
  apply tsum_congr
  intro j
  have hc : color j = i ∨ color j = k := by
    cases h' : color j <;> cases i <;> cases k <;> simp_all
  rcases hc with he | he <;>
    simp [packet,delta,he,h,Ne.symm h,mode_star]

theorem diagonal_packet (i : Bool) (j : ℕ) (z : Point) :
    packet (m.diag i j) 0 0 z = (m.diag i j z.1:ℂ) := by
  simp [packet,mode,oscillation]

end Data

end TruthMines.Results.SharpWaveThreshold
