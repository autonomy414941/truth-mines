/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.SliceEnvelopes
public import TruthMines.Results.HuhProjectionAreaPentagon.DiscreteEnvelope
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite slab enclosures of an actual three-dimensional projection

A slab is enclosed using the increments of the two running boundary envelopes. Adjacent
rectangles share the entire endpoint rectangle; counting only the increment bounds actual
Lebesgue area with no smoothness assumption on the body.
-/

@[expose] public section

open Set Finset MeasureTheory
open scoped BigOperators ENNReal

namespace TruthMines.Results.HuhProjectionAreaPentagon

namespace StripEnvelope

variable {P : Set (ℝ × ℝ)} (E : StripEnvelope P)

noncomputable def slabLo (s t : ℝ) : ℝ :=
  stripLo P s - (prefixPeak (fun y => 1-stripLo P y) E.b t -
    prefixPeak (fun y => 1-stripLo P y) E.b s)

noncomputable def slabHi (s t : ℝ) : ℝ :=
  stripHi P s + (prefixPeak (stripHi P) E.a t - prefixPeak (stripHi P) E.a s)

theorem slab_encloses {s y t x : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsy : s ≤ y) (hyt : y ≤ t) (hx : (y,x) ∈ P) :
    x ∈ Icc (E.slabLo s t) (E.slabHi s t) := by
  have hl := E.lower_peak.le_forward hs ht hsy hyt
  have hh := E.upper_peak.le_forward hs ht hsy hyt
  have hxl := E.source.lo_le (show x ∈ stripSlice P y from hx)
  have hxh := E.source.le_hi (show x ∈ stripSlice P y from hx)
  constructor <;> simp only [slabLo, slabHi] <;> linarith

theorem slice_subset_slab {s y t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsy : s ≤ y) (hyt : y ≤ t) :
    Icc (stripLo P y) (stripHi P y) ⊆ Icc (E.slabLo s t) (E.slabHi s t) := by
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hsy,hyt.trans ht.2⟩
  intro x hx
  exact E.slab_encloses hs ht hsy hyt (show x ∈ stripSlice P y by rwa [E.source.slice_eq_Icc hy])

theorem slab_width_forward (s t : ℝ) :
    E.slabHi s t - E.slabLo s t = stripWidth P s + (E.forward t - E.forward s) := by
  unfold slabHi slabLo stripWidth forward
  ring

theorem slab_width_backward (s t : ℝ) :
    E.slabHi s t - E.slabLo s t = stripWidth P t + (E.backward s - E.backward t) := by
  rw [E.slab_width_forward]
  linarith [E.envelope_sum s,E.envelope_sum t]

end StripEnvelope

/-- Projections of three coordinates; the middle coordinate is the shared slicing
coordinate and is written first in the two transverse strips. -/
def projectionXY (B : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p => (p.2.1,p.1)) '' B

def projectionYZ (B : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p => (p.2.1,p.2.2)) '' B

def projectionXZ (B : Set (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun p => (p.1,p.2.2)) '' B

noncomputable def endpointRect (P Q : Set (ℝ × ℝ)) (y : ℝ) : Set (ℝ × ℝ) :=
  Icc (stripLo P y) (stripHi P y) ×ˢ Icc (stripLo Q y) (stripHi Q y)

noncomputable def slabRect {P Q : Set (ℝ × ℝ)}
    (E : StripEnvelope P) (F : StripEnvelope Q) (s t : ℝ) : Set (ℝ × ℝ) :=
  Icc (E.slabLo s t) (E.slabHi s t) ×ˢ Icc (F.slabLo s t) (F.slabHi s t)

private theorem rectangle_area {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure (ℝ × ℝ)).real (Icc a b ×ˢ Icc c d) = (b-a)*(d-c) := by
  change ((volume : Measure ℝ).prod volume (Icc a b ×ˢ Icc c d)).toReal = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

theorem endpointRect_area {P Q : Set (ℝ × ℝ)} (hP : FullStrip P) (hQ : FullStrip Q)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (volume : Measure (ℝ × ℝ)).real (endpointRect P Q y) =
      stripWidth P y * stripWidth Q y :=
  rectangle_area (hP.lo_le_hi hy) (hQ.lo_le_hi hy)

theorem endpointRect_subset_slab {P Q : Set (ℝ × ℝ)}
    (E : StripEnvelope P) (F : StripEnvelope Q) {s y t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hsy : s ≤ y) (hyt : y ≤ t) :
    endpointRect P Q y ⊆ slabRect E F s t :=
  Set.prod_mono (E.slice_subset_slab hs ht hsy hyt) (F.slice_subset_slab hs ht hsy hyt)

private theorem slabRect_area {P Q : Set (ℝ × ℝ)} (E : StripEnvelope P) (F : StripEnvelope Q)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    (volume : Measure (ℝ × ℝ)).real (slabRect E F s t) =
      (E.slabHi s t - E.slabLo s t) * (F.slabHi s t - F.slabLo s t) := by
  have hE : E.slabLo s t ≤ E.slabHi s t := by
    rw [← sub_nonneg, E.slab_width_forward]
    linarith [E.source.width_nonneg hs,E.forward_mono hs ht hst]
  have hF : F.slabLo s t ≤ F.slabHi s t := by
    rw [← sub_nonneg, F.slab_width_forward]
    linarith [F.source.width_nonneg hs,F.forward_mono hs ht hst]
  exact rectangle_area hE hF

private theorem rectangle_finite (a b c d : ℝ) :
    (volume : Measure (ℝ × ℝ)) (Icc a b ×ˢ Icc c d) ≠ ∞ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

private theorem endpointRect_measurable (P Q : Set (ℝ × ℝ)) (y : ℝ) :
    MeasurableSet (endpointRect P Q y) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Cover a chain by the first endpoint and the forward increments after subtraction of
the shared endpoint. -/
private theorem chain_forward_cover {α : Type*} (R U : ℕ → Set α) (n : ℕ)
    (hprev : ∀ j < n, R (j+1) ⊆ U j) :
    (⋃ j ∈ Finset.range n, U j) ⊆ R 0 ∪ (⋃ j ∈ Finset.range n, U j \ R j) := by
  intro p hp
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hp
  simp only [Set.mem_union, Set.mem_iUnion,Finset.mem_range,exists_prop]
  have aux : ∀ j < n, p ∈ U j → p ∈ R 0 ∨ ∃ k < n, p ∈ U k \ R k := by
    intro j
    induction j with
    | zero =>
      intro hj hU
      by_cases hR : p ∈ R 0
      · exact Or.inl hR
      · exact Or.inr ⟨0,hj,hU,hR⟩
    | succ j ih =>
      intro hj hU
      by_cases hR : p ∈ R (j+1)
      · exact ih (Nat.lt_of_succ_lt hj) (hprev j (Nat.lt_of_succ_lt hj) hR)
      · exact Or.inr ⟨j+1,hj,hU,hR⟩
  obtain ⟨j,hj,hU⟩ := hp
  exact aux j hj hU

/-- Counting a chain from the opposite endpoint uses the other shared rectangle. -/
private theorem chain_backward_cover {α : Type*} (R U : ℕ → Set α) (n : ℕ)
    (hnext : ∀ j < n, R j ⊆ U j) :
    (⋃ j ∈ Finset.range n, U j) ⊆ R n ∪ (⋃ j ∈ Finset.range n, U j \ R (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_range,exists_prop] at hp
    rcases hp with ⟨j,hj,hpj⟩
    simp only [Set.mem_union,Set.mem_iUnion,Finset.mem_range,exists_prop]
    have hprev : (p ∈ R n ∨ ∃ j < n, p ∈ U j \ R (j+1)) ∨ p ∈ U n := by
      by_cases hj' : j < n
      · have he := ih (fun k hk => hnext k (Nat.lt_succ_of_lt hk))
          (show p ∈ ⋃ k ∈ Finset.range n, U k by
            simp only [Set.mem_iUnion,Finset.mem_range,exists_prop]; exact ⟨j,hj',hpj⟩)
        left
        simpa only [Set.mem_union,Set.mem_iUnion,Finset.mem_range,exists_prop] using he
      · have hjn : j = n := by omega
        exact Or.inr (hjn ▸ hpj)
    by_cases hpn : p ∈ R (n+1)
    · exact Or.inl hpn
    · right
      rcases hprev with (hpR | ⟨k,hk,hpk⟩) | hpnU
      · exact ⟨n,Nat.lt_succ_self _,hnext n (Nat.lt_succ_self _) hpR,hpn⟩
      · exact ⟨k,Nat.lt_succ_of_lt hk,hpk⟩
      · exact ⟨n,Nat.lt_succ_self _,hpnU,hpn⟩

private theorem grid_has_slab {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ j < n, gridPoint n j ≤ y ∧ y ≤ gridPoint n (j+1) := by
  have hex : ∃ k, y ≤ gridPoint n k := ⟨n, by rw [gridPoint_last hn]; exact hy.2⟩
  have hk := Nat.find_spec hex
  have hkn := Nat.find_min' hex (show y ≤ gridPoint n n by rw [gridPoint_last hn]; exact hy.2)
  by_cases hk0 : Nat.find hex = 0
  · rw [hk0,gridPoint_zero] at hk
    refine ⟨0,hn,by rw [gridPoint_zero]; exact hy.1,?_⟩
    exact hk.trans (gridPoint_mem hn (by omega : 0+1 ≤ n)).1
  · let j := Nat.find hex - 1
    have hj : j+1 = Nat.find hex := by dsimp [j]; omega
    refine ⟨j,by omega,?_,by rwa [hj]⟩
    exact (lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))).le

theorem projectionXZ_subset_slabs (B : Set (ℝ × ℝ × ℝ))
    (E : StripEnvelope (projectionXY B)) (F : StripEnvelope (projectionYZ B))
    {n : ℕ} (hn : 0 < n) :
    projectionXZ B ⊆ ⋃ j ∈ Finset.range n,
      slabRect E F (gridPoint n j) (gridPoint n (j+1)) := by
  rintro p ⟨w,hw,rfl⟩
  have hp : (w.2.1,w.1) ∈ projectionXY B := ⟨w,hw,rfl⟩
  have hq : (w.2.1,w.2.2) ∈ projectionYZ B := ⟨w,hw,rfl⟩
  have hy := E.source.mem_fst hp
  obtain ⟨j,hj,hlo,hhi⟩ := grid_has_slab hn hy
  simp only [Set.mem_iUnion,Finset.mem_range,exists_prop]
  exact ⟨j,hj,E.slab_encloses (gridPoint_mem hn hj.le) (gridPoint_mem hn (Nat.succ_le_of_lt hj))
    hlo hhi hp,F.slab_encloses (gridPoint_mem hn hj.le) (gridPoint_mem hn (Nat.succ_le_of_lt hj))
    hlo hhi hq⟩

/-- Additive bound for a finite measurable endpoint plus finite increments. -/
private theorem area_increment_bound {T R : Set (ℝ × ℝ)} (V : ℕ → Set (ℝ × ℝ))
    (n : ℕ) (hR : volume R ≠ ∞) (hV : ∀ j < n, volume (V j) ≠ ∞)
    (hsub : T ⊆ R ∪ ⋃ j ∈ Finset.range n, V j) :
    (volume : Measure (ℝ × ℝ)).real T ≤
      volume.real R + ∑ j ∈ Finset.range n, volume.real (V j) := by
  have hs : (∑ j ∈ Finset.range n, volume (V j)) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun j hj => (hV j (Finset.mem_range.mp hj)).lt_top).ne
  have hsum : volume R + ∑ j ∈ Finset.range n, volume (V j) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hR,hs⟩
  have hle : volume T ≤ volume R + ∑ j ∈ Finset.range n, volume (V j) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
      (measure_biUnion_finset_le (Finset.range n) V)))
  simpa only [Measure.real,ENNReal.toReal_add hR hs,
    ENNReal.toReal_sum (fun j hj => hV j (Finset.mem_range.mp hj))] using
      ENNReal.toReal_mono hsum hle

/-- Forward finite-slab bound on the true projected area. -/
theorem forward_area_bound (B : Set (ℝ × ℝ × ℝ))
    (E : StripEnvelope (projectionXY B)) (F : StripEnvelope (projectionYZ B))
    {n : ℕ} (hn : 0 < n) :
    (volume : Measure (ℝ × ℝ)).real (projectionXZ B) ≤
      stripWidth (projectionXY B) 0 * stripWidth (projectionYZ B) 0 +
      ∑ j ∈ Finset.range n,
        (stripWidth (projectionXY B) (gridPoint n j) * gridDelta n F.forward j +
          stripWidth (projectionYZ B) (gridPoint n j) * gridDelta n E.forward j +
          gridDelta n E.forward j * gridDelta n F.forward j) := by
  let R := fun j => endpointRect (projectionXY B) (projectionYZ B) (gridPoint n j)
  let U := fun j => slabRect E F (gridPoint n j) (gridPoint n (j+1))
  have hr j (hj : j < n) : R j ⊆ U j :=
    endpointRect_subset_slab E F (gridPoint_mem hn hj.le)
      (gridPoint_mem hn (Nat.succ_le_of_lt hj)) le_rfl (gridPoint_mono (Nat.le_succ j))
  have ht j (hj : j < n) : R (j+1) ⊆ U j :=
    endpointRect_subset_slab E F (gridPoint_mem hn hj.le)
      (gridPoint_mem hn (Nat.succ_le_of_lt hj)) (gridPoint_mono (Nat.le_succ j)) le_rfl
  have hfin j : volume (U j) ≠ ∞ := rectangle_finite _ _ _ _
  have h := area_increment_bound (R := R 0) (fun j => U j \ R j) n (rectangle_finite _ _ _ _)
    (fun j _ => measure_ne_top_of_subset Set.sdiff_subset (hfin j))
    ((projectionXZ_subset_slabs B E F hn).trans (chain_forward_cover R U n ht))
  have hR0 : volume.real (R 0) =
      stripWidth (projectionXY B) 0 * stripWidth (projectionYZ B) 0 := by
    change volume.real (endpointRect _ _ (gridPoint n 0)) = _
    rw [gridPoint_zero,endpointRect_area E.source F.source ⟨le_rfl,zero_le_one⟩]
  have hterm : ∀ j ∈ Finset.range n, volume.real (U j \ R j) =
      stripWidth (projectionXY B) (gridPoint n j) * gridDelta n F.forward j +
      stripWidth (projectionYZ B) (gridPoint n j) * gridDelta n E.forward j +
      gridDelta n E.forward j * gridDelta n F.forward j := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hs := gridPoint_mem hn hj'.le
    have ht' := gridPoint_mem hn (Nat.succ_le_of_lt hj')
    rw [measureReal_sdiff (hr j hj') (endpointRect_measurable _ _ _) (hfin j)]
    change volume.real (slabRect E F _ _) - volume.real (endpointRect _ _ _) = _
    rw [slabRect_area E F hs ht' (gridPoint_mono (Nat.le_succ j)),
      E.slab_width_forward,F.slab_width_forward,endpointRect_area E.source F.source hs]
    unfold gridDelta
    ring
  rw [hR0,Finset.sum_congr rfl hterm] at h
  exact h

/-- Backward finite-slab bound, with the same geometric rectangles. -/
theorem backward_area_bound (B : Set (ℝ × ℝ × ℝ))
    (E : StripEnvelope (projectionXY B)) (F : StripEnvelope (projectionYZ B))
    {n : ℕ} (hn : 0 < n) :
    (volume : Measure (ℝ × ℝ)).real (projectionXZ B) ≤
      stripWidth (projectionXY B) 1 * stripWidth (projectionYZ B) 1 +
      ∑ j ∈ Finset.range n,
        (stripWidth (projectionXY B) (gridPoint n (j+1)) * (-gridDelta n F.backward j) +
          stripWidth (projectionYZ B) (gridPoint n (j+1)) * (-gridDelta n E.backward j) +
          (-gridDelta n E.backward j) * (-gridDelta n F.backward j)) := by
  let R := fun j => endpointRect (projectionXY B) (projectionYZ B) (gridPoint n j)
  let U := fun j => slabRect E F (gridPoint n j) (gridPoint n (j+1))
  have hr j (hj : j < n) : R j ⊆ U j :=
    endpointRect_subset_slab E F (gridPoint_mem hn hj.le)
      (gridPoint_mem hn (Nat.succ_le_of_lt hj)) le_rfl (gridPoint_mono (Nat.le_succ j))
  have ht j (hj : j < n) : R (j+1) ⊆ U j :=
    endpointRect_subset_slab E F (gridPoint_mem hn hj.le)
      (gridPoint_mem hn (Nat.succ_le_of_lt hj)) (gridPoint_mono (Nat.le_succ j)) le_rfl
  have hfin j : volume (U j) ≠ ∞ := rectangle_finite _ _ _ _
  have h := area_increment_bound (R := R n) (fun j => U j \ R (j+1)) n (rectangle_finite _ _ _ _)
    (fun j _ => measure_ne_top_of_subset Set.sdiff_subset (hfin j))
    ((projectionXZ_subset_slabs B E F hn).trans (chain_backward_cover R U n hr))
  have hRn : volume.real (R n) =
      stripWidth (projectionXY B) 1 * stripWidth (projectionYZ B) 1 := by
    change volume.real (endpointRect _ _ (gridPoint n n)) = _
    rw [gridPoint_last hn,endpointRect_area E.source F.source ⟨zero_le_one,le_rfl⟩]
  have hterm : ∀ j ∈ Finset.range n, volume.real (U j \ R (j+1)) =
      stripWidth (projectionXY B) (gridPoint n (j+1)) * (-gridDelta n F.backward j) +
      stripWidth (projectionYZ B) (gridPoint n (j+1)) * (-gridDelta n E.backward j) +
      (-gridDelta n E.backward j) * (-gridDelta n F.backward j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hs := gridPoint_mem hn hj'.le
    have ht' := gridPoint_mem hn (Nat.succ_le_of_lt hj')
    rw [measureReal_sdiff (ht j hj') (endpointRect_measurable _ _ _) (hfin j)]
    change volume.real (slabRect E F _ _) - volume.real (endpointRect _ _ _) = _
    rw [slabRect_area E F hs ht' (gridPoint_mono (Nat.le_succ j)),
      E.slab_width_backward,F.slab_width_backward,endpointRect_area E.source F.source ht']
    unfold gridDelta
    ring
  rw [hRn,Finset.sum_congr rfl hterm] at h
  exact h

end TruthMines.Results.HuhProjectionAreaPentagon
