module

public import TruthMines.Results.TwoPoint.Pieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Pasting countably many graph pieces without counting their overlaps -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

def slot (n : ℕ) := Ioo (3*(n:ℝ)-1) (3*(n:ℝ)+1)

theorem slots_unique {n k : ℕ} {t : ℝ} (hn : t ∈ slot n) (hk : t ∈ slot k) : n = k := by
  unfold slot at hn hk
  rw [mem_Ioo] at hn hk
  rcases lt_trichotomy n k with h | h | h
  · have hh : (n:ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · exact h
  · have hh : (k:ℝ) + 1 ≤ n := by exact_mod_cast h
    linarith

variable (P : ℕ → Piece)

def shift (n : ℕ) (t : ℝ) := t - 3*(n:ℝ) + (P n).c

@[fun_prop] theorem continuous_shift (n : ℕ) : Continuous (shift P n) := by
  unfold shift; fun_prop

theorem mem_slot {n : ℕ} {t : ℝ} (ht : shift P n t ∈ (P n).domain) : t ∈ slot n := by
  obtain ⟨hl,hu⟩ := ht.1
  unfold shift at hl hu
  exact ⟨by linarith, by linarith⟩

def paste (t : ℝ) : Plane :=
  ∑' n : ℕ, (slot n).indicator (fun z => (P n).point (shift P n z)) t

theorem measurable_paste : Measurable (paste P) := by
  apply Measurable.tsum
  intro n
  exact ((P n).continuous_point.comp (continuous_shift P n)).measurable.indicator measurableSet_Ioo

theorem paste_eq {n : ℕ} {t : ℝ} (ht : t ∈ slot n) :
    paste P t = (P n).point (shift P n t) := by
  rw [paste, tsum_eq_single n, indicator_of_mem ht]
  intro k hk
  exact indicator_of_notMem (fun h => hk (slots_unique h ht)) _

def times (E : Set Plane) :=
  ⋃ n, ((shift P n ⁻¹' (P n).domain) ∩
    (paste P ⁻¹' (E \ ⋃ k < n, (P k).trace)))

theorem measurable_times (he : MeasurableSet E) : MeasurableSet (times P E) :=
  MeasurableSet.iUnion fun n => (((P n).measurable_domain).preimage
    (continuous_shift P n).measurable).inter ((measurable_paste P) (he.diff
      (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (P k).measurable_trace)))

theorem diff_paste {t : ℝ} (ht : t ∈ times P E) : DifferentiableAt ℝ (paste P) t := by
  obtain ⟨n,hn,_⟩ := mem_iUnion.mp ht
  have hh : DifferentiableAt ℝ (shift P n) t := by unfold shift; fun_prop
  refine (((P n).diff hn).comp t hh).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (mem_slot P hn)] with z hz
  exact paste_eq P hz

theorem paste_mem {n : ℕ} {t : ℝ} (ht : shift P n t ∈ (P n).domain) :
    paste P t ∈ (P n).trace := ⟨_,ht,(paste_eq P (mem_slot P ht)).symm⟩

theorem paste_inj (E : Set Plane) : InjOn (paste P) (times P E) := by
  intro t ht v hv h
  obtain ⟨n,hn,_,hen⟩ := mem_iUnion.mp ht
  obtain ⟨k,hk,_,hek⟩ := mem_iUnion.mp hv
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · exact (hek (mem_iUnion₂.mpr ⟨n,hnk,h ▸ paste_mem P hn⟩)).elim
  · rw [paste_eq P (mem_slot P hn), paste_eq P (mem_slot P hk)] at h
    have hh := (P n).inj h
    unfold shift at hh
    linarith
  · exact (hen (mem_iUnion₂.mpr ⟨k,hkn,h.symm ▸ paste_mem P hk⟩)).elim

def curve (he : MeasurableSet E) : Curve where
  E := times P E
  x t := (paste P t).1
  y t := (paste P t).2
  dx := deriv fun t => (paste P t).1
  dy := deriv fun t => (paste P t).2
  mE := measurable_times P he
  mx := (measurable_paste P).fst
  my := (measurable_paste P).snd
  mdx := measurable_deriv _
  mdy := measurable_deriv _
  diffx := fun _ ht => (diff_paste P ht).fst.hasDerivAt
  diffy := fun _ ht => (diff_paste P ht).snd.hasDerivAt

theorem curve_embedded (he : MeasurableSet E) : (curve P he).Embedded E := by
  refine ⟨paste_inj P E,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨n,_,h⟩ := mem_iUnion.mp (show t ∈ times P E from ht)
  exact h.1

theorem curve_covers (he : MeasurableSet E) :
    E ∩ (⋃ n, (P n).trace) ⊆ (curve P he).trace := by
  rintro p ⟨hp,hp'⟩
  have hh : ∃ n, p ∈ (P n).trace := mem_iUnion.mp hp'
  let n := Nat.find hh
  obtain ⟨b,hb,heq⟩ := (show p ∈ (P n).trace from Nat.find_spec hh)
  let t := b + 3*n - (P n).c
  have hs : shift P n t ∈ (P n).domain := by
    rwa [show shift P n t = b by unfold shift t; ring]
  have hv : paste P t = p := by
    rw [paste_eq P (mem_slot P hs),show shift P n t = b by unfold shift t; ring,heq]
  refine ⟨t,mem_iUnion.mpr ⟨n,hs,?_⟩,hv⟩
  rw [mem_preimage, hv]
  refine ⟨hp,?_⟩
  intro h'
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h'
  exact Nat.find_min hh hk h

end Projection

end TruthMines.Results.TwoPoint
