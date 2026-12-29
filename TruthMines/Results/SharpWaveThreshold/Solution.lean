/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.Statement
import TruthMines.Results.SharpWaveThreshold.Interaction

open Set
namespace TruthMines.Results.SharpWaveThreshold

variable {β : ℝ} (m : Data β)

private theorem forcing_summable (i : Bool) (z : Point) (hr : 0 < z.1) :
    Summable (fun j => m.lowerWave i j z) ∧ Summable (fun j => m.upperWave i j z) := by
  obtain ⟨J,hJ⟩ := m.tail hr
  have hn (j : ℕ) (hj : J ≤ j) : z.1 ∉ m.seam j :=
    fun h => hJ z.1 (by linarith) j hj (m.both h).1
  constructor
  · refine summable_of_ne_finset_zero (s := Finset.range J) fun j hj => ?_
    have h : z.1 ∉ m.before j := fun ht => hn j (by simpa using hj) (m.before_sub j ht)
    simp [Data.lowerWave,(m.lo_zero h).eq_of_nhds]
  · refine summable_of_ne_finset_zero (s := Finset.range (J+1)) fun j hj => ?_
    simp only [Finset.mem_range,not_lt] at hj
    cases j with
    | zero => omega
    | succ j =>
      have h : z.1 ∉ m.after j := fun ht => hn j (by omega) (m.after_sub j ht)
      simp [Data.upperWave,(m.hi_zero h).eq_of_nhds]

private theorem equation (hb : 0 ≤ β) (i : Bool) (z : Point)
    (hr : 0 < z.1) (hs : z.1 < m.s 1) :
    wave (m.u i) z = m.V i i z * m.u i z + m.V i (!i) z * m.u (!i) z := by
  obtain ⟨hl,hh⟩ := forcing_summable m i z hr
  have ht := (summable_nat_add_iff 1).mpr hh
  have h0 : m.upperWave i 0 z = 0 := by simp [Data.upperWave,m.hi_first hs.le]
  have he : m.V i i z = m.diagonal i z := by simp [Data.V]
  have he' : m.V i (!i) z = m.off i z := by cases i <;> simp [Data.V]
  rw [he,he']
  calc
    _ = ∑' j, (m.lowerWave i j z + m.upperWave i j z) := by
      rw [Data.u,series_wave (m.loc_u i) (m.u_rapid hb i).smooth _ _ z hr]
      exact tsum_congr fun j => m.residual hb i j z
    _ = ∑' j, (m.lowerWave i j z + m.upperWave i (j+1) z) := by
      rw [hl.tsum_add hh,hl.tsum_add ht,hh.tsum_eq_zero_add,h0,zero_add]
    _ = _ := by
      have hd := ((m.loc_diag i).summable 0 0 z).mul_right (m.u i z)
      have ho := (m.loc_mix.summable (delta i m.p) (delta i m.n) z).mul_right (m.u (!i) z)
      unfold Data.diagonal Data.off series
      rw [← tsum_mul_right,← tsum_mul_right,← hd.tsum_add ho]
      exact tsum_congr fun j => (m.interact i j z).symm

public theorem invisible : Claim.invisible := by
  intro β hb
  obtain ⟨m⟩ := data_exists hb
  have hb0 : 0 ≤ β := by linarith
  choose a ha h using m.regular_u hb0
  choose b hb' h' using fun p : Bool × Bool => m.regular_V hb0 p.1 p.2
  obtain ⟨A,hA⟩ := (finite_range a).bddAbove
  obtain ⟨B,hB⟩ := (finite_range b).bddAbove
  let D := max A B
  have hu (i : Bool) : a i ≤ D := (hA (mem_range_self i)).trans (le_max_left _ _)
  have hv (p : Bool × Bool) : b p ≤ D := (hB (mem_range_self p)).trans (le_max_right _ _)
  exact ⟨D,m.s 1,m.u,m.V,(ha false).trans_le (hu false),m.s_pos _,
    fun i => (h i).mono (ha i) (hu i),
    fun i j => (h' (i,j)).mono (hb' (i,j)) (hv (i,j)),
    m.hermitian,fun z hr hs => ⟨m.present hr hs,fun i => equation m hb0 i z hr hs⟩⟩

end TruthMines.Results.SharpWaveThreshold
