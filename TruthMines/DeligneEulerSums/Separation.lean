module

public import TruthMines.DeligneEulerSums.Differences

/-!
# Linear separation at a single endpoint

The rows detected by finite differences need not be Galois translates.
A linear relation on the restricted orbit holds on its entire span.
We eliminate a maximal weight and depth of its support using that fact.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DeligneEulerSums

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor

variable {A B : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r} {H : Subgroup Γ}
    {I : Type*} {w : I → List Bool} {S : Finset I} {l : I → ℂ}

namespace Shift

theorem on_span (h : ∀ s ∈ H, ∑ i ∈ S, l i * k.point B s (w i) = 0)
    (f) (hf : f ∈ k.orbitSpan H) :
    ∑ i ∈ S, l i * (B * r.ψ f) (w i) = 0 := by
  unfold orbitSpan at hf
  induction hf using Submodule.span_induction with
  | mem f h' =>
    obtain ⟨s, hs, rfl⟩ := h'
    exact h s hs
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add, mul_add, Series.add_apply, Finset.sum_add_distrib, hy, hz, zero_add]
  | smul a y _ hy =>
    simp only [map_smul, mul_smul_comm, Series.smul_apply, smul_eq_mul,
      mul_left_comm (l _) a, ← Finset.mul_sum, hy, mul_zero]

/-- At each index there is an element of the orbit span with a specified
leading term modulo two. Hence no finite nonzero relation holds. -/
theorem separate (hb : aug B = 1) (hi : Function.Injective w)
    (pivots : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ ∃ f ∈ k.orbitSpan H, Pivot (w i) a f)
    (h : ∀ s ∈ H, ∑ i ∈ S, l i * k.point B s (w i) = 0) :
    ∀ i ∈ S, l i = 0 := by
  classical
  intro i hiS
  by_contra hn
  let U := S.filter fun j => l j ≠ 0
  have hu : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hiS,hn⟩⟩
  have rel (s) (hs : s ∈ H) : ∑ i ∈ U, l i * k.point B s (w i) = 0 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans (h s hs)
    intro j hj ne
    have hz : l j = 0 := Classical.byContradiction fun ht => ne (Finset.mem_filter.mpr ⟨hj,ht⟩)
    rw [hz, zero_mul]
  obtain ⟨j, hju, hjw⟩ := U.exists_max_image (fun z => (w z).length) hu
  let n := (w j).length
  let E := U.filter fun i => (w i).length = n
  obtain ⟨z, hze, hzd⟩ := E.exists_max_image (fun i => (w i).count true)
    ⟨j, Finset.mem_filter.mpr ⟨hju, rfl⟩⟩
  let d := (w z).count true
  let T := E.filter fun i => (w i).count true = d
  let Z : T := ⟨z, Finset.mem_filter.mpr ⟨hze,rfl⟩⟩
  have top (i : T) : (w i.val).length = n ∧ (w i.val).count true = d := by
    obtain ⟨a,b⟩ := Finset.mem_filter.mp i.property
    exact ⟨(Finset.mem_filter.mp a).2,b⟩
  have sub : T ⊆ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  choose a ha F hf hp using fun i : T => pivots i.val
  have rowZero (t : T) : ∑ i : T, l i.val * F t (w i.val) = 0 := by
    have row : ∑ i ∈ U, l i * (B * r.ψ (F t)) (w i) = 0 := on_span rel _ (hf t)
    have eval (i) (hi : i ∈ U) :
        (B * r.ψ (F t)) (w i) = period^(w i).length * F t (w i) :=
      leading_apply r.augPsi period r.ψ_leading (hp t).layer.ord hb
        ((hjw i hi).trans_eq (top t).1.symm)
    have res : ∑ i ∈ T, l i * (B * r.ψ (F t)) (w i) = 0 := by
      refine (Finset.sum_subset sub ?_).trans row
      intro i hui hti
      rw [eval i hui]
      suffices F t (w i) = 0 by rw [this, mul_zero, mul_zero]
      rcases (hjw i hui).lt_or_eq with he|he
      · exact (hp t).layer.ord _ (he.trans_eq (top t).1.symm)
      have hie : i ∈ E := Finset.mem_filter.mpr ⟨hui,he⟩
      have hd : (w i).count true < d := lt_of_le_of_ne (hzd i hie)
        (fun eq => hti (Finset.mem_filter.mpr ⟨hie,eq⟩))
      exact (hp t).layer.shallow _ (he.trans (top t).1.symm) (hd.trans_eq (top t).2.symm)
    apply mul_left_cancel₀ (pow_ne_zero n period_ne)
    rw [mul_zero, ← res, ← Finset.sum_attach T, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval i.val (sub i.property), (top i).1, mul_left_comm]
  obtain ⟨c,hc⟩ := combinations (fun i : T => w i.val) (hi.comp Subtype.val_injective)
    F a ha hp (fun i j => (top i).1.trans (top j).1.symm)
    (fun i j => (top i).2.trans (top j).2.symm) (fun i => if i = Z then 1 else 0)
  apply (Finset.mem_filter.mp (sub Z.property)).2
  calc
    l Z.val = ∑ i : T, l i.val * ∑ t : T, c t * F t (w i.val) := by simp only [hc]; simp
    _ = ∑ t : T, c t * ∑ i : T, l i.val * F t (w i.val) := by
      simp only [Finset.mul_sum, mul_left_comm (l _) (c _)]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [rowZero, mul_zero, Finset.sum_const_zero]

end Shift

/-- All positive odd strings, including the empty one. -/
def OddIndex := {s : List ℕ // AllOdd s}

def oddWord (x : OddIndex) := word x.val

theorem oddWord_injective : Function.Injective oddWord := by
  intro x y he
  exact Subtype.ext (word_injective x.property.positive y.property.positive he)

theorem Generators.separate {r : Actor A Γ} {k : Shift r} (g : Generators k B)
    (hp : ∀ s, r.χ s = 1 → ∃ n : ℕ, 0 < n ∧ s^n ∈ H)
    {S : Finset OddIndex} {l : OddIndex → ℂ}
    (h : ∀ s ∈ H, ∑ i ∈ S, l i * k.point B s (oddWord i) = 0) :
    ∀ i ∈ S, l i = 0 :=
  Shift.separate g.shuffle.nil oddWord_injective
    (fun i => Shift.list_pivots (g.restricted hp) i.val i.property) h

end TruthMines.DeligneEulerSums
