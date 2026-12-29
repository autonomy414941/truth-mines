module

public import TruthMines.Results.WilsonSlabOverlap.Peel
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set

variable {Ω ι κ : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {R : ι → ι → Prop} {A B : ι → Set Ω} {q r : ℝ}

/-- Simultaneous outer probability bound on any separated set of tests. -/
def Joint (μ : Measure Ω) (R : ι → ι → Prop) (B : ι → Set Ω) (q : ℝ) : Prop :=
  ∀ s : Finset ι, (s : Set ι).Pairwise R → μ.real (⋂ i ∈ s, B i) ≤ q ^ s.card

theorem Joint.raise (h : Joint μ R B q) (hq : 0 ≤ q) (hqr : q ≤ r) :
    Joint μ R B r :=
  fun s hs => (h s hs).trans (pow_le_pow_left₀ hq hqr _)

theorem Joint.pull [IsFiniteMeasure μ] {Δ : Type} [MeasurableSpace Δ] {ν : Measure Δ}
    {f : Δ → Ω} (h : Joint μ R B q) (hf : MeasurePreserving f ν μ) :
    Joint ν R (fun i => f ⁻¹' B i) q := by
  intro s hs
  refine le_trans ?_ (h s hs)
  simp_rw [← preimage_iInter]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le _)

variable [IsFiniteMeasure μ]

theorem Joint.sub (h : Joint μ R B q) (ha : ∀ i, A i ⊆ B i) :
    Joint μ R A q := fun s hs =>
  (measureReal_mono (iInter_mono fun i => iInter_mono fun _ => ha i)).trans (h s hs)

variable [Fintype κ] [Nonempty κ]

/-- Pay only for choices made at tested sites, even if the different
choices have strongly correlated costs. -/
theorem selection (s : Finset ι) (E : ι → κ → Set Ω)
    (h : ∀ f : ι → κ, μ.real (⋂ i ∈ s, E i (f i)) ≤ q ^ s.card) :
    μ.real (⋂ i ∈ s, ⋃ k, E i k) ≤ (Fintype.card κ * q) ^ s.card := by
  classical
  let ext (g : ↥s → κ) (i : ι) := if hi : i ∈ s then g ⟨i,hi⟩ else Classical.arbitrary κ
  let C (g : ↥s → κ) := ⋂ i ∈ s, E i (ext g i)
  have he : (⋂ i ∈ s, ⋃ k, E i k) ⊆ ⋃ g, C g := by
    intro x hx
    have hh (i : ↥s) : ∃ k, x ∈ E i k :=
      mem_iUnion.mp (mem_iInter₂.mp hx i i.property)
    choose g hg using hh
    refine mem_iUnion.mpr ⟨g,mem_iInter₂.mpr fun i hi => ?_⟩
    simpa only [ext,dite_eq_left hi] using hg ⟨i,hi⟩
  refine (measureReal_mono he).trans ((measureReal_iUnion_fintype_le C).trans ?_)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun g _ => h (ext g))).trans_eq
    (by simp [mul_pow])

theorem large_class (s : Finset ι) (f : ι → κ) [DecidableEq κ] :
    ∃ k, s.card ≤ Fintype.card κ * (s.filter fun i => f i = k).card := by
  rcases Nat.eq_zero_or_pos s.card with h|h
  · exact ⟨Classical.arbitrary κ,by simp [h]⟩
  let m := Fintype.card κ
  have hm : 0 < m := Fintype.card_pos
  have hd : Finset.univ.card (α:=κ) * ((s.card-1) / m) < s.card := by
    rw [Finset.card_univ,Nat.mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  obtain ⟨k,_,hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=f) (s:=s) (fun i _ => Finset.mem_univ (f i)) hd
  have ht := Nat.lt_mul_of_div_lt hk hm
  rw [Nat.mul_comm] at ht
  exact ⟨k,show s.card ≤ m * (s.filter fun i => f i = k).card by omega⟩

theorem Joint.alternatives (E : ι → κ → Set Ω)
    (h : ∀ k, Joint μ R (fun i => E i k) (q ^ Fintype.card κ)) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Joint μ R (fun i => ⋃ k, E i k) (Fintype.card κ * q) := by
  classical
  intro s hs
  refine selection s E fun f => ?_
  obtain ⟨k,hk⟩ := large_class s f
  let t := s.filter fun i => f i = k
  have ht : (t : Set ι) ⊆ s := Finset.filter_subset _ _
  have he : (⋂ i ∈ s, E i (f i)) ⊆ ⋂ i ∈ t, E i k := by
    intro x hx
    refine mem_iInter₂.mpr fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]
    exact mem_iInter₂.mp hx i (ht hi)
  refine (measureReal_mono he).trans ((h k t (hs.mono ht)).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hq hq' hk

end TruthMines.Results.WilsonSlabOverlap
