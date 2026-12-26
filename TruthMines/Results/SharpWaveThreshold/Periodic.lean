/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpWaveThreshold.LogScale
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

variable {β : ℝ} {m : Data β} {f : Family} {p n : ℕ → ℝ}

theorem Data.tail (m : Data β) {r : ℝ} (hr : 0 < r) :
    ∃ J, ∀ t : ℝ, r/2 < t → ∀ j ≥ J, t ∉ m.stage j := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp
    (m.limit.eventually (gt_mem_nhds (show 0 < r/4 by positivity)))
  refine ⟨J,fun t ht j hj h => ?_⟩
  have hh := h.2
  unfold Mesh.e at hh
  linarith [m.thin j,hJ j hj]

def Located (m : Data β) (f : Family) : Prop :=
  ∀ j r, r ∉ m.stage j → f j r = 0

theorem Located.finite (h : Located m f) (r : ℝ) : ∃ J : ℕ, ∀ j ≥ J, f j r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0,fun j _ => h j r (fun h' => hr.not_gt (m.stage_pos h'))⟩
  obtain ⟨J,hJ⟩ := m.tail hr
  exact ⟨J,fun j hj => h j r (hJ r (by linarith) j hj)⟩

theorem Located.summable (h : Located m f) (p n : ℕ → ℝ) (z : Point) :
    Summable (fun j => packet (f j) (p j) (n j) z) := by
  obtain ⟨J,hJ⟩ := h.finite z.1
  exact summable_of_ne_finset_zero (s := Finset.range J) fun j hj =>
    by simp [packet,hJ j (by simpa using hj)]

theorem series_zero (h : Located m f) (p n : ℕ → ℝ) (z : Point) (hz : z.1 ≤ 0) :
    series f p n z = 0 := by
  have hh (j : ℕ) : f j z.1 = 0 := h j z.1 (fun ht => hz.not_gt (m.stage_pos ht))
  simp [series,packet,hh]

theorem series_regular (hb : 0 ≤ β) (hf : Rapid f) (hp : Frequency β p)
    (hn : Frequency β n) (hl : ∀ j, lattice (p j) ∧ lattice (n j)) (hs : Located m f) :
    ∃ D : ℝ, 0 < D ∧ regular β D (series f p n) := by
  obtain ⟨A,hA,ha⟩ := sum_estimate hb hn hf
  refine ⟨A,hA,series_smooth hf (hp.size hb) (hn.size hb),?_,?_,series_zero hs p n,?_⟩
  · intro r x y
    exact tsum_congr fun j => congrArg (fun w : ℂ => (f j r:ℂ)*w)
      (mode_shift (hl j).1 (hl j).2 x y).1
  · intro r x y
    exact tsum_congr fun j => congrArg (fun w : ℂ => (f j r:ℂ)*w)
      (mode_shift (hl j).1 (hl j).2 x y).2
  intro r x y k hk
  obtain ⟨J,hJ⟩ := hs.finite r
  let g (j : ℕ) (t : ℝ) := packet (f j) (p j) (n j) (r,x,t)
  have he : (fun t => series f p n (r,x,t)) = fun t => ∑ j ∈ Finset.range J, g j t :=
    funext fun t => tsum_eq_sum (f := fun j => g j t)
      (fun j hj => by simp [g,packet,hJ j (by simpa using hj)])
  have hc (j : ℕ) : ContDiff ℝ ∞ (g j) :=
    (packet_smooth (hf.smooth j) (p j) (n j)).comp (by fun_prop :
      ContDiff ℝ ∞ (fun t : ℝ => (r,x,t)))
  rw [he,iteratedDeriv_fun_sum (f := g) (fun j _ => ((hc j).of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  simp only [g,packet_y_norm]
  exact ha r k hk _

theorem regular.mono {A B : ℝ} {u : Field} (h : regular β A u) (hA : 0 < A) (hB : A ≤ B) :
    regular β B u := by
  obtain ⟨hf,hx,hy,hz,hd⟩ := h
  refine ⟨hf,hx,hy,hz,fun r x y k hk => (hd r x y k hk).trans ?_⟩
  have hl := log_pos_shift k
  gcongr

/-- Away from the limiting torus the series is locally finite, allowing the
differential equation to be checked on the individual packets. -/
theorem series_wave (h : Located m f) (hf : Smooth f) (p n : ℕ → ℝ)
    (z : Point) (hz : 0 < z.1) :
    wave (series f p n) z = ∑' j, wave (packet (f j) (p j) (n j)) z := by
  obtain ⟨J,hJ⟩ := m.tail hz
  let u (j : ℕ) := packet (f j) (p j) (n j)
  have h0 (j : ℕ) (hj : j ∉ Finset.range J) (r : ℝ) (hr : z.1/2 < r) (x y : ℝ) :
      u j (r,x,y) = 0 := by
    have he := h j r (hJ r hr j (by simpa using hj))
    simp [u,packet,he]
  have hs (r : ℝ) (hr : z.1/2 < r) (x y : ℝ) :
      series f p n (r,x,y) = ∑ j ∈ Finset.range J, u j (r,x,y) :=
    tsum_eq_sum fun j hj => h0 j hj r hr x y
  have hb : z.1/2 < z.1 := by linarith
  let R (j : ℕ) (r : ℝ) := u j (r,z.2.1,z.2.2)
  let X (j : ℕ) (x : ℝ) := u j (z.1,x,z.2.2)
  let Y (j : ℕ) (y : ℝ) := u j (z.1,z.2.1,y)
  have hc (j : ℕ) : ContDiff ℝ 2 (u j) :=
    (packet_smooth (hf j) (p j) (n j)).of_le (by simp)
  have hr (j : ℕ) : ContDiff ℝ 2 (R j) :=
    (hc j).comp (by fun_prop : ContDiff ℝ 2 (fun r : ℝ => (r,z.2.1,z.2.2)))
  have hx (j : ℕ) : ContDiff ℝ 2 (X j) :=
    (hc j).comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => (z.1,x,z.2.2)))
  have hy (j : ℕ) : ContDiff ℝ 2 (Y j) :=
    (hc j).comp (by fun_prop : ContDiff ℝ 2 (fun y : ℝ => (z.1,z.2.1,y)))
  have he : (fun r => series f p n (r,z.2.1,z.2.2)) =ᶠ[𝓝 z.1]
      (fun r => ∑ j ∈ Finset.range J, R j r) := by
    filter_upwards [lt_mem_nhds hb] with r hh using hs r hh _ _
  rw [tsum_eq_sum (s := Finset.range J)]
  · rw [wave,he.iteratedDeriv_eq]
    simp only [hs z.1 hb]
    rw [iteratedDeriv_fun_sum (f := R) (fun j _ => (hr j).contDiffAt),
      iteratedDeriv_fun_sum (f := X) (fun j _ => (hx j).contDiffAt),
      iteratedDeriv_fun_sum (f := Y) (fun j _ => (hy j).contDiffAt),
      Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    rfl
  · intro j hj
    have hr' : R j =ᶠ[𝓝 z.1] (fun _ => 0) := by
      filter_upwards [lt_mem_nhds hb] with r hh using h0 j hj r hh _ _
    have hx' : X j = (fun _ => 0) := funext fun x => h0 j hj _ hb x _
    have hy' : Y j = (fun _ => 0) := funext fun y => h0 j hj _ hb _ y
    change iteratedDeriv 2 (R j) z.1 + iteratedDeriv 2 (X j) z.2.1 -
      (1+(z.1:ℂ)^2) * iteratedDeriv 2 (Y j) z.2.2 = 0
    rw [hr'.iteratedDeriv_eq,hx',hy']
    simp

end TruthMines.Results.SharpWaveThreshold
