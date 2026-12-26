module

public import TruthMines.Results.ReciprocalCapacity.Selection
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Compact selection inside a remainder

A layer is chosen at the cost of the current cover, with the error
measured using an independently prescribed finite measure. The next
cover can be arbitrarily more expensive than the current one.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ σ : Measure X} {u : Set (X × ℕ)} {R : Set X}

structure Layer (μ σ : Measure X) (u : Set (X × ℕ)) (R : Set X) (K : u → Set X) : Prop where
  disjoint : Pairwise (Function.onFun Disjoint K)
  compact : ∀ p, IsCompact (K p)
  null : ∀ p, σ (K p) = 0
  subset : ∀ p, K p ⊆ R
  diam : ∀ p, ediam (K p) ≤ 6 * ENNReal.ofReal (radius p.val.2)
  depth : (∑' p, (p.val.2 : ℝ≥0∞) * μ (K p)) ≤ charge μ u R

theorem select_layer [ProperSpace X] [SecondCountableTopology X]
    (hu : u.Countable) (ht : (∑' j, μ (missed u j)) < ∞)
    {S : Set X} (hs : MeasurableSet S) (hsσ : σ S = 0) (hsμ : μ Sᶜ = 0)
    {τ : Measure X} [IsFiniteMeasure τ] (ha : τ ≪ μ)
    (hR : MeasurableSet R) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ K : u → Set X, Layer μ σ u R K ∧ τ (R \ ⋃ p, K p) < δ := by
  let : Countable u := hu.to_subtype
  obtain ⟨A, hd, hm, hf, hb, hj⟩ := first_cells hu ht
  obtain ⟨e, he, he'⟩ := ENNReal.exists_pos_sum_of_countable' hδ.ne' u
  let B (p : u) := A p ∩ S ∩ R
  have hm' (p : u) : MeasurableSet (B p) := ((hm p).inter hs).inter hR
  choose K hK hk heK using fun p => (hm' p).exists_isCompact_sdiff_lt
    (measure_lt_top τ _).ne (he p).ne'
  have hA (p : u) : K p ⊆ A p := fun _ hx => (hK p hx).1.1
  have hKR (p : u) : K p ⊆ R := fun _ hx => (hK p hx).2
  have hdK : Pairwise (Function.onFun Disjoint K) :=
    fun p q hpq => (hd hpq).mono (hA p) (hA q)
  refine ⟨K, ⟨hdK, hk, fun p => measure_mono_null (fun _ hx => (hK p hx).1.2) hsσ, hKR,
    ?_, ?_⟩, ?_⟩
  · intro p
    have hu' (x) (hx : x ∈ K p) : dist x p.val.1 < 3 * radius p.val.2 := hb p (hA p hx)
    rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
    exact ediam_le_of_forall_dist_le fun x hx y hy => by
      linarith [hu' x hx, hu' y hy, dist_triangle x p.val.1 y, dist_comm y p.val.1]
  · calc
      _ ≤ ∑' p, charge μ u (K p) := ENNReal.tsum_le_tsum fun p =>
        charge_bound (hk p).measurableSet _ fun j hj' => (hA p).trans (hj p j hj')
      _ ≤ charge μ u R := by
        rw [← measure_iUnion hdK (fun p => (hk p).measurableSet)]
        exact measure_mono (iUnion_subset hKR)
  · have hsub : R \ (⋃ p, K p) ⊆ ((⋃ p, A p)ᶜ ∪ Sᶜ) ∪ ⋃ p, B p \ K p := by
      rintro x ⟨hx,hx'⟩
      by_cases h : x ∈ (⋃ p, A p)ᶜ ∪ Sᶜ
      · exact Or.inl h
      rw [mem_union, mem_compl_iff, mem_compl_iff, not_or, not_not, not_not] at h
      obtain ⟨p,hp⟩ := mem_iUnion.mp h.1
      exact Or.inr (mem_iUnion.mpr ⟨p, ⟨⟨hp,h.2⟩,hx⟩, fun hpk => hx' (mem_iUnion.mpr ⟨p,hpk⟩)⟩)
    apply lt_of_le_of_lt (measure_mono hsub)
    apply lt_of_le_of_lt (measure_union_le _ _)
    rw [measure_union_null (ha hf) (ha hsμ), zero_add]
    exact (measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum fun p => (heK p).le).trans_lt he')

end TruthMines.ReciprocalCapacity
