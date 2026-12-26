module
public import TruthMines.Results.WilsonAdjointEdge.Labelling
public import TruthMines.Results.WilsonAdjointEdge.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Embedding a finite grid window and its incident links into the periodic lattice. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

variable {L : ℕ+}

def chart (o : Vertex L) (z : Grid) : Vertex L :=
  fun i => o i + (z i : ZMod L.val)

theorem chart_step (o : Vertex L) (z : Grid) (i : Fin 4) :
    chart o (z + step i) = shiftSite (chart o z) i := by
  funext j
  by_cases hj : j = i
  · subst j; simp [chart,step,shiftSite,add_assoc]
  · simp [chart,step,shiftSite,hj]

theorem chart_translate (o : Vertex L) (z : Grid) :
    chart o z = o + chart 0 z := by ext i; simp [chart]

theorem chart_inj {R : ℝ} (hL : 2*(R+4) < (L.val:ℝ)) (o : Vertex L) {z w : Grid}
    (hz : ‖point z‖ < R+4) (hw : ‖point w‖ < R+4) (he : chart o z = chart o w) :
    z = w := by
  funext i
  have hd : (L.val : ℤ) ∣ w i - z i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (add_left_cancel (congrFun he i))
  have h1 : ‖(w i:ℝ)‖ < R+4 := (PiLp.norm_apply_le (point w) i).trans_lt hw
  have h2 : ‖(z i:ℝ)‖ < R+4 := (PiLp.norm_apply_le (point z) i).trans_lt hz
  have h3 : |w i - z i| < (L.val : ℤ) := by
    rw [Real.norm_eq_abs] at h1 h2
    have ht : |(w i : ℝ) - z i| < (L.val:ℝ) := by
      linarith [abs_sub (w i : ℝ) (z i : ℝ)]
    exact_mod_cast ht
  have hd' : (L.val : ℤ) ∣ |w i - z i| := by
    rcases le_total 0 (w i-z i) with hn|hn
    · rwa [abs_of_nonneg hn]
    · rwa [abs_of_nonpos hn, dvd_neg]
  have h0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) h3 hd'
  exact (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm

variable {s : Finset Grid}

def Fits (L : ℕ+) (s : Finset Grid) : Prop := ∃ R : ℝ,
  0 < R ∧ 2*(R+4) < (L.val : ℝ) ∧ ∀ z ∈ s, ‖point z‖ < R+2

namespace Fits

theorem inj (h : Fits L s) (o : Vertex L) : InjOn (chart o) (s : Set Grid) := by
  obtain ⟨R, -, hL, hs⟩ := h
  exact fun z hz w hw => chart_inj hL o (by linarith [hs z hz]) (by linarith [hs w hw])

theorem edge_inj (h : Fits L s) (o : Vertex L) (i : Fin 4) :
    InjOn (chart o) (edges s i : Set Grid) := by
  obtain ⟨R,-,hL,hs⟩ := h
  have ht (z) (hz : z ∈ edges s i) : ‖point z‖ < R+4 := by
    rcases edges_mem.mp hz with hz | hz
    · linarith [hs z hz]
    have ha := hs _ hz
    rw [point_add,point_step] at ha
    have hb := norm_sub_le (point z + basis i) (basis i)
    rw [add_sub_cancel_right,show ‖basis i‖ = 1 by simp [basis]] at hb
    linarith
  exact fun z hz w hw => chart_inj hL o (ht z hz) (ht w hw)

theorem forward (h : Fits L s) (o : Vertex L) {z w : Grid} (hz : z ∈ s) (hw : w ∈ s)
    (i : Fin 4) (he : chart o (z + step i) = chart o w) : z + step i = w := by
  obtain ⟨R,-,hL,hs⟩ := h
  refine chart_inj hL o ?_ (by linarith [hs _ hw]) he
  rw [point_add, point_step]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [show ‖basis i‖ = 1 by simp [basis]]
  linarith [hs z hz]

theorem image_card (h : Fits L s) (o : Vertex L) {t : Finset Grid} (ht : t ⊆ s) :
    (t.image (chart o)).card = t.card :=
  Finset.card_image_of_injOn ((h.inj o).mono ht)

theorem ordered (h : Fits L s) (o : Vertex L) : Ordered (s.image (chart o)) := by
  let r := Function.invFunOn (chart o) (s : Set Grid)
  have hr (z) (hz : z ∈ s) : r (chart o z) = z :=
    h.inj o (Function.invFunOn_apply_mem hz) hz (Function.invFunOn_apply_eq hz)
  refine ⟨fun x => ((r x 0) + (L.val:ℤ)).toNat, ?_⟩
  intro e he
  obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp he
  obtain ⟨h₁,h₂⟩ := inside_mem.mp hi
  obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h₁
  obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp h₂
  have hf : z + step 0 = w := h.forward o hz hw 0 (by
    rw [chart_step,hz',hw',tip,hi'])
  have hv : (w 0) = z 0 + 1 := by rw [← hf]; simp [step]
  obtain ⟨R,hR,hL,hs⟩ := h
  have h1 : ‖(z 0:ℝ)‖ < R+2 := (PiLp.norm_apply_le (point z) 0).trans_lt (hs z hz)
  rw [Real.norm_eq_abs,abs_lt] at h1
  have h2 : -(L.val:ℤ) < z 0 := by exact_mod_cast (show -(L.val:ℝ) < z 0 by linarith)
  simp only [← hz',← hw',hr _ hz,hr _ hw,hv]
  omega
end Fits

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
