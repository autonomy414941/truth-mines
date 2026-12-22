module

public import TruthMines.MetricVoting.GroupScores.SizeBox
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# From terminal corners to all real sizes and ranks

Assign each vector of real sizes to a cell of the finest mesh, hence to
one of the certified terminal boxes. Pick its weights before quantifying
over the ranks, the order, the leader or the size of the extra charge.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

variable {ι : Type} {I : Finset ι} {f : Tables} {s : ι → ℝ} {M : Mesh} {X : ℝ → ℝ}

/-- Coverage is needed only for vectors of lower endpoints on a finite mesh.
The sizes can be sorted and padded with zeros when testing coverage. -/
def Tables.BoxTests (f : Tables) (M : Mesh) (X : ℝ → ℝ) : Prop :=
  ∀ {ι : Type} (I : Finset ι) (r : ι → ℝ), I.card ≤ 3 →
    (∀ i ∈ I, M.knot (r i) ∧ 0 ≤ r i ∧ r i < 4/5) → mass r I ≤ 1 →
    ∃ B : SizeBox ι, B.Tests I f M X ∧
      ∀ i ∈ I, B.lo i ≤ r i ∧ r i + M.step ≤ B.hi i

private theorem Tables.BoxTests.locate (hb : f.BoxTests M X) (hc : I.card ≤ 3)
    (hs : ∀ i ∈ I, 0 < s i ∧ s i < 4/5) (ht : mass s I ≤ 1) :
    ∃ B : SizeBox ι, B.Tests I f M X ∧ B.Contains I s := by
  choose r hr using fun i => M.floor (s i)
  have hr0 (i : ι) (hi : i ∈ I) : 0 ≤ r i := by
    by_contra! h
    linarith only [(hr i).1.gap M.zero h, (hr i).2.2, (hs i hi).1]
  obtain ⟨B,hB,hb⟩ := hb I r hc (fun i hi =>
    ⟨(hr i).1,hr0 i hi, (hr i).2.1.trans_lt (hs i hi).2⟩)
    ((sum_le_sum (fun i _ => (hr i).2.1)).trans ht)
  exact ⟨B,hB,fun i hi => ⟨(hb i hi).1.trans (hr i).2.1,
    (hr i).2.2.le.trans (hb i hi).2⟩⟩

private theorem SizeBox.Tests.estimate {B : SizeBox ι} (h : B.Tests I f M X)
    (hs : B.Contains I s) (hd : Density f X) (hh : M.LinearOn f.h)
    (hm : Monotone f.h) (h0 : f.h 0 = 0) (ht : I.card < 3 → mass s I = 1)
    (a : ι → Slot) (key : ι → ℕ) (hk : Set.InjOn key I)
    (ha : Layout I key a) (he : ∀ i ∈ I, (a i).size = s i)
    (hl : ∀ i ∈ I, ∀ j ∈ I, (a i).z < 1 → (a j).z < 1 → i = j)
    (u : ℝ) (hu : 0 ≤ u) (hr : u ≤ 1 - mass s I)
    (hi : ∀ i ∈ I, u ≤ s i) (hz : ∀ i ∈ I, (a i).z < 1 → u = 0) :
    -f.J 1 + (∑ i ∈ I, f.correction B.b.K ((B.w i).val I s) (a i).q (a i).z (a i).p (a i).l) +
      f.h u < 0 := by
  obtain ⟨E,v,hv,hv'⟩ := ha.draw B.b.m hk hl
  let S (t : Shift) (i : ι) := (v t i).size
  let lead (i : ι) := (a i).z < 1
  have hmean (i : ι) (hi : i ∈ I) : E.avg (fun t => S t i) = s i :=
    (hv i hi).size.mean.trans (he i hi)
  have hc (t : Shift) : B.Corner I (S t) := h.corner hs fun i hi => by
    rw [← he i hi]
    exact (hv i hi).size.atShift t
  have hn (i : ι) (hi : i ∈ I) (hn : ¬lead i) : (a i).z = 1 :=
    le_antisymm (ha.legal i hi).z1 (not_lt.mp hn)
  have hn' (t : Shift) (i : ι) (hi : i ∈ I) (hne : ¬lead i) : (v t i).z = 1 := by
    have hu := (hv i hi).top.atShift t
    rw [hn i hi hne] at hu
    exact hu.eq B.b.m.one
  let G (t : Shift) (i : ι) :=
    B.b.corrected f (lead i) ((B.w i).val I (S t)) (B.L i) (v t i)
  have hneg : E.avg (fun t => -f.J 1 + (∑ i ∈ I, G t i) + B.extra I lead (S t)) < 0 := by
    refine lt_of_lt_of_eq (E.lt fun t => ?_) (E.const 0)
    exact h.corners key (v t) lead hk (hv' t) (hc t)
      (fun i hi => ⟨((hv i hi).bottom.atShift t).1, ((hv i hi).top.atShift t).1⟩) hl (hn' t)
  rw [E.add, E.add, E.const, E.sum] at hneg
  refine lt_of_le_of_lt (add_le_add (add_le_add_right (sum_le_sum ?_) _)
    (h.extra hs hh hm h0 ht lead u hu hr hi hz E S hmean)) hneg
  intro i him
  have hw := h.weight hs i him
  exact h.cover.estimate hd (ha.legal i him) (hv i him) _ (hn i him) _ _ hw.1 hw.2
    (fun t => (B.w i).val I (S t)) ((B.w i).mean E S hmean)
    (fun t r => h.range i him _ _ (hc t) (hc r))

theorem Tables.BoxTests.boxes (hb : f.BoxTests M X) (hd : Density f X)
    (hh : M.LinearOn f.h) (hm : Monotone f.h) (h0 : f.h 0 = 0) : f.Boxes := by
  intro ι I s hc hs ht ht'
  obtain ⟨B,h,hs'⟩ := hb.locate hc hs ht
  refine ⟨B.b.K, fun i => (B.w i).val I s, h.cover.lo, h.cover.hi, h.weight hs', ?_⟩
  intro q z key u hk hq hl hu _ hr hi hz
  let l (i : ι) := s i + z i - 1
  let a (i : ι) : Slot := ⟨q i, z i, offset l key I i, l i⟩
  have he (i : ι) : (a i).size = s i := by
    simp only [Slot.size,a,l]
    linarith
  have hn (i : ι) (him : i ∈ I) : 0 ≤ l i := by
    unfold l
    linarith only [(hq i him).2.2.1]
  have hm' : mass l I ≤ 1 := by
    refine le_trans (sum_le_sum fun i him => ?_) ht
    unfold l
    linarith only [(hq i him).2.2.2]
  have ha : Layout I key a := by
    refine ⟨fun i him => ?_, fun _ _ => rfl, ?_⟩
    · obtain ⟨h1,h2,_,h4⟩ := hq i him
      refine ⟨h1,sum_nonneg (fun j hj => hn j (mem_prior.mp hj).1),hn i him,?_,
        h4,(offset_end hn key him).trans hm'⟩
      simp only [Slot.y,a,l]
      linarith only [h2]
    · simp only [he]
      exact ht
  exact h.estimate hs' hd hh hm h0 ht' a key hk ha (fun i _ => he i) hl u hu hr hi hz

end TruthMines.MetricVoting.GroupScores
