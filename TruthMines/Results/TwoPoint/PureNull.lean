module

public import TruthMines.Results.TwoPoint.PureBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Vanishing projected length on directions with a single intersection -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory Metric
namespace TruthMines.Results.TwoPoint

namespace Projection

variable {E : Set Plane} {μ : Measure Plane} {m r δ K ε : ℝ} {p q : Plane}

variable {A : Set Plane} {B : ℝ}

theorem dense_projection_null (he : MeasurableSet E) (hu : Pure E) (hm : |m| ≤ 1)
    (hk : 0 ≤ K) (hB : 0 ≤ B)
    (hb : ∀ p ∈ A, |p.1| ≤ B ∧ |level m p| ≤ B)
    (hg : ∀ p ∈ A, m ∈ good (length.restrict E) E K p)
    (hd : ∀ p ∈ A, denseAt (good (length.restrict E) E K p) m) :
    volume (level m '' A) = 0 := by
  have hh (ε : ℝ) (hε : 0 < ε) : volume (level m '' A) ≤
      ENNReal.ofReal (2560*K*ε*(2*(4*B))) := by
    let T := fun i : ℕ => {p ∈ A | ∀ j ≥ i,
      volume (exceptional (good (length.restrict E) E K p) m (width j)) <
        ENNReal.ofReal (ε*width j)}
    have ht : A ⊆ ⋃ i, T i := by
      intro p hp
      obtain ⟨i,hi⟩ := eventually_atTop.1 ((hd p hp).small hε)
      exact mem_iUnion.mpr ⟨i,hp,hi⟩
    have hu' : Monotone fun i => level m '' T i := fun i j hij =>
      image_mono (fun _ hx => ⟨hx.1,fun k h => hx.2 k (hij.trans h)⟩)
    refine (measure_mono (image_mono ht (f := level m))).trans ?_
    rw [image_iUnion, hu'.measure_iUnion]
    exact iSup_le fun i => pure_bound he hu hm hk hε (width_pos i) (width_le i) hB
      (fun p hp => hb p hp.1) (fun p hp => hg p hp.1) (fun _ hp => hp.2 i le_rfl)
  have hl : Tendsto (fun i => ENNReal.ofReal (2560*K*width i*(2*(4*B)))) atTop (𝓝 0) := by
    have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.tendsto_ofReal ((hw.const_mul (2560*K)).mul_const (2*(4*B)))
  exact le_zero_iff.mp (ge_of_tendsto' hl fun i => hh _ (width_pos i))

theorem good_projection_null (he : MeasurableSet E) (hu : Pure E) (hm : |m| ≤ 1)
    (hk : 0 ≤ K)
    (hd : ∀ᵐ p ∂length.restrict E, m ∈ good (length.restrict E) E K p →
      denseAt (good (length.restrict E) E K p) m) :
    volume (level m '' {p | m ∈ good (length.restrict E) E K p}) = 0 := by
  let G := fun p => good (length.restrict E) E K p
  let A := fun i : ℕ => {p | (|p.1| ≤ (i:ℝ) ∧ |level m p| ≤ (i:ℝ)) ∧
    m ∈ G p ∧ denseAt (G p) m}
  let N := {p | ¬ (m ∈ G p → denseAt (G p) m)}
  have hN : length.restrict E N = 0 := ae_iff.mp hd
  have hsub : {p | m ∈ G p} ⊆ N ∩ E ∪ ⋃ i, A i := by
    intro p hp
    by_cases h : denseAt (G p) m
    · obtain ⟨i,hi⟩ := exists_nat_gt (max |p.1| |level m p|)
      exact .inr (mem_iUnion.mpr ⟨i,max_le_iff.mp hi.le,hp,h⟩)
    · exact .inl ⟨fun he => h (he hp),hp.1.1⟩
  refine measure_mono_null (image_mono hsub) ?_
  rw [image_union, image_iUnion]
  apply measure_union_null
  · have hh := image_le_restrict hm he (show N ∩ E ⊆ E from inter_subset_right)
    rw [Measure.restrict_apply' he] at hN
    rw [Measure.restrict_apply' he, inter_assoc, inter_self, hN, mul_zero] at hh
    exact le_zero_iff.mp hh
  · exact measure_iUnion_null fun i => dense_projection_null he hu hm hk (Nat.cast_nonneg i)
      (fun _ ht => ht.1) (fun _ ht => ht.2.1) (fun _ ht => ht.2.2)

theorem ae_isolated_null (he : MeasurableSet E) (hs : Sparse E) (hu : Pure E)
    (hf : length E < ∞) :
    ∀ᵐ m, |m| ≤ 1 → volume (level m '' {p ∈ E | isolated E p m}) = 0 := by
  let : IsFiniteMeasure (length.restrict E) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => ae_good_density (length.restrict E) he hs n)]
    with m hd
  intro hm
  let A := fun n : ℕ => level m '' {p | m ∈ good (length.restrict E) E (n:ℝ) p}
  have ha : volume (⋃ n, A n) = 0 := measure_iUnion_null fun n =>
    good_projection_null he hu hm (Nat.cast_nonneg n) (hd n)
  have hh : level m '' {p ∈ E | isolated E p m} ⊆
      {b | ¬ ∃ n : ℕ, regular (length.restrict E) m b n} ∪ ⋃ n, A n := by
    rintro _ ⟨p,hp,rfl⟩
    by_cases hr : ∃ n : ℕ, regular (length.restrict E) m (level m p) n
    · obtain ⟨n,hn⟩ := hr
      exact .inr (mem_iUnion.mpr ⟨n,p,⟨hp,hn⟩,rfl⟩)
    · exact .inl hr
  exact measure_mono_null hh
    (measure_union_null (ae_iff.mp (ae_regular (length.restrict E) m)) ha)

end Projection

end TruthMines.Results.TwoPoint
