module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraphStep
import Mathlib.Tactic

/-!
# A product of one-successor kernels has only the price of its cycles

The relation J records the displacement and length of a path. It is
enough to have a lower bound on the length of a return. The functions
at successive sites may be different and need not be symmetric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph

open _root_.MeasureTheory DriftKernel Finset Function SlabPowers

def Cost (z : ℝ) (d n : ℕ) (v : ℝ) :=
  ∃ (m : ℕ) (a : Fin m → ℝ), d*m ≤ n ∧ (∀ i, |a i-1| ≤ z) ∧ v = ∏ i, a i

variable {z r u v : ℝ} {d m n k : ℕ}

theorem trivial_cost : Cost z d n 1 := by
  refine ⟨0,fun _ => 0,by simp,fun i => Fin.elim0 i, by simp⟩

theorem Cost.more (h : Cost z d n v) (e : n ≤ m) : Cost z d m v := by
  obtain ⟨i,a,b,c,f⟩ := h
  exact ⟨i,a,b.trans e,c,f⟩

theorem Cost.prefix (h : Cost z d n v) (e : d ≤ k)
    (a : |u-1| ≤ z) : Cost z d (k+n) (u*v) := by
  obtain ⟨i,b,c,f,rfl⟩ := h
  refine ⟨i+1,Fin.cons u b,?_,?_,?_⟩
  · rw [Nat.mul_succ]
    omega
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa using a
    · simpa using f l
  · simp [Fin.prod_univ_succ]

theorem Cost.toPriced (h : Cost z d n v) (hd : 0 < d) (e : n ≤ d*m) :
    Priced z m v := by
  obtain ⟨i,a,b,c,f⟩ := h
  exact ⟨i,a,Nat.le_of_mul_le_mul_left (b.trans e) hd,c,f⟩

variable {I X : Type*} [Fintype I] [DecidableEq I] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : I → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

structure Lengths (I : Type*) (d : ℕ) where
  J : I → I → ℕ → Prop
  add : ∀ {i j k a b}, J i j a → J j k b → J i k (a+b)
  back : ∀ {i a}, J i i a → d ≤ a

theorem prune (L : Lengths I d) (hd : 1 < d) (hr : 0 ≤ r) (hu : r ≤ 1)
    (S : Finset I) (f : I → I) (K : I → C(X × X, ℝ)) (l : I → ℕ)
    (hf : ∀ i ∈ S, f i ∈ S) (hl : ∀ i ∈ S, L.J i (f i) (l i))
    (hk : ∀ i ∈ S, DriftKernel.Path r (μ i) (μ (f i)) (K i) (l i)) :
    Cost (r^d) d (∑ i ∈ S, l i) (total μ S f K) := by
  induction S using Finset.strongInductionOn generalizing f K l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hs
    · simpa [h,total,weight] using (trivial_cost (z := r^d) (d := d) (n := 0))
    by_cases h : ∃ i ∈ S, ∀ j ∈ S, f j ≠ i
    · obtain ⟨i,hi,h⟩ := h
      obtain ⟨_,A,g,h₁,h₂,h₃,_⟩ := (hk i hi).bound
      rw [leaf μ hi h (DriftKernel.normalize h₁ h₂ h₃)]
      exact (ih (S.erase i) (erase_ssubset hi) f K l
        (fun j hj => mem_erase.mpr ⟨h j (mem_of_mem_erase hj),hf j (mem_of_mem_erase hj)⟩)
        (fun j hj => hl j (mem_of_mem_erase hj))
        (fun j hj => hk j (mem_of_mem_erase hj))).more
        (sum_le_sum_of_subset (erase_subset _ _))
    push Not at h
    have eq : S.image f = S := Subset.antisymm
      (image_subset_iff.mpr hf) (fun i hi => mem_image.mpr (h i hi))
    have hinj : Set.InjOn f S := card_image_iff.mp (congrArg Finset.card eq)
    obtain ⟨i,hi⟩ := hs
    obtain ⟨j,hj,hf'⟩ := h i hi
    have pre (k : I) (hk' : k ∈ S) (e : f k = i) : k = j :=
      hinj hk' hj (e.trans hf'.symm)
    rw [← add_sum_erase _ _ hi]
    by_cases e : j = i
    · subst j
      have a := hl i hi
      have b := hk i hi
      rw [hf'] at a b
      have e := L.back a
      rw [fixed μ hi hf' pre]
      refine Cost.prefix (ih (S.erase i) (erase_ssubset hi) f K l ?_ ?_ ?_) e
        (trace b hr hu hd e)
      · intro k h
        exact mem_erase.mpr ⟨fun z => (mem_erase.mp h).1 (pre k (mem_of_mem_erase h) z),
          hf k (mem_of_mem_erase h)⟩
      · exact fun k h => hl k (mem_of_mem_erase h)
      · exact fun k h => hk k (mem_of_mem_erase h)
    · rw [splice μ hi hj e hf' pre]
      have hx : j ∈ S.erase i := mem_erase.mpr ⟨e,hj⟩
      let t := update l j (l j+l i)
      have es : ∑ k ∈ S.erase i, t k = l i + ∑ k ∈ S.erase i, l k := by
        rw [← add_sum_erase _ t hx, ← add_sum_erase _ l hx]
        have a : ∑ k ∈ (S.erase i).erase j, t k = ∑ k ∈ (S.erase i).erase j, l k :=
          sum_congr rfl fun k h => update_of_ne (mem_erase.mp h).1 _ _
        rw [a,show t j = _ from update_self j _ l]
        omega
      rw [← es]
      apply ih _ (erase_ssubset hi)
      · intro k a
        by_cases g : k = j
        · subst k
          rw [update_self]
          exact mem_erase.mpr ⟨fun z => e (pre i hi z).symm,hf i hi⟩
        rw [update_of_ne g]
        exact mem_erase.mpr ⟨fun z => g (pre k (mem_of_mem_erase a) z),
          hf k (mem_of_mem_erase a)⟩
      · intro k a
        by_cases g : k = j
        · subst k
          have b := hl j hj
          rw [hf'] at b
          simpa only [t,update_self] using L.add b (hl i hi)
        simpa only [t,update_of_ne g] using hl k (mem_of_mem_erase a)
      · intro k a
        by_cases g : k = j
        · subst k
          have b := hk j hj
          rw [hf'] at b
          simpa only [t,update_self] using b.append (hk i hi)
        simpa only [t,update_of_ne g] using hk k (mem_of_mem_erase a)

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftGraph
