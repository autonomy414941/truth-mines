module

public import TruthMines.Results.WilsonSlabOverlap.Splice

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Set Filter

variable {n : ℕ} [NeZero n]

abbrev law (n : ℕ) [NeZero n] (b : ℝ) := wilsonMeasure 2 (box n) b

def FiberBound (b r : ℝ) (S : Finset (Edge n)) (B : Set (Field n)) : Prop :=
  ∀ U, (∫ V, markedWeight b B (splice S U V) ∂dg n) ≤
    r * ∫ V, boltzmannWeight b (splice S U V) ∂dg n

def Peels (b r : ℝ) (S : Finset (Edge n)) (B : Set (Field n)) : Prop :=
  ∀ A, MeasurableSet A → Blind S A → (law n b).real (A ∩ B) ≤ r * (law n b).real A

theorem marked_outer (b : ℝ) {A : Set (Field n)} (ha : MeasurableSet A)
    (S : Finset (Edge n)) :
    Integrable (fun U => ∫ V, markedWeight b A (splice S U V) ∂dg n) (dg n) := by
  have h := continuous_splice S
  have hi : Integrable (fun p : Pair n => markedWeight b A (splice S p.1 p.2))
      ((dg n).prod (dg n)) :=
    (compactInt ((continuous_boltzmannWeight b).comp h)).indicator (h.measurable ha)
  exact hi.integral_prod_left

theorem FiberBound.peels {b r : ℝ} {S : Finset (Edge n)} {B : Set (Field n)}
    (hb : FiberBound b r S B) (hm : MeasurableSet B) : Peels b r S B := by
  intro A ha hblind
  unfold law
  rw [marked_integral b (ha.inter hm) S, marked_integral b ha S, ← mul_div_assoc,
    ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono (marked_outer b (ha.inter hm) S)
    ((marked_outer b ha S).const_mul _) fun U => ?_) (partitionFunction_pos _ _ _).le
  have h (V : Field n) : splice S U V ∈ A ↔ U ∈ A := hblind _ _ (splice_off S U V)
  by_cases hU : U ∈ A
  · have h' (V : Field n) : splice S U V ∈ A := (h V).mpr hU
    have he (V : Field n) : markedWeight b (A ∩ B) (splice S U V) =
        markedWeight b B (splice S U V) := by
      by_cases hx : splice S U V ∈ B <;> simp [markedWeight,hx,h' V]
    simp_rw [he]
    simpa only [markedWeight,Set.indicator_of_mem (h' _)] using hb U
  · have h' (V : Field n) : splice S U V ∉ A := mt (h V).mp hU
    simp [markedWeight, Set.indicator, h']

/-- Peel a prescribed collection of separated events one at a time.
The bound holds for arbitrary dependence outside the tested links. -/
theorem joint_peel {ι : Type} (t : Finset ι) (S : ι → Finset (Edge n))
    (B : ι → Set (Field n)) {b r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ i ∈ t, MeasurableSet (B i)) (hp : ∀ i ∈ t, Peels b r (S i) (B i))
    (hs : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Blind (S i) (B j)) :
    (law n b).real (⋂ i ∈ t, B i) ≤ r ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have ht := Finset.subset_insert i t
    have hmi (j) (hj : j ∈ t) := hm j (ht hj)
    have hpi (j) (hj : j ∈ t) := hp j (ht hj)
    have hb : Blind (S i) (⋂ j ∈ t, B j) := by
      intro U V h
      simp only [Set.mem_iInter]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      exact hs i (Finset.mem_insert_self ..) j (ht hj)
        (by rintro rfl; contradiction) U V h
    rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.set_biInter_insert, Set.inter_comm]
    refine (hp i (Finset.mem_insert_self ..) _
      (MeasurableSet.biInter t.countable_toSet hmi) hb).trans
      (mul_le_mul_of_nonneg_left (ih hmi hpi fun j hj k hk => hs j (ht hj) k (ht hk)) hr)

end TruthMines.Results.WilsonSlabOverlap
