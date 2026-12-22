module

public import TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov.Chain

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov

variable {m d : ℕ} [NeZero m]

theorem sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ZMod m → M) :
    (∑ x, f x) = ∑ j ∈ Finset.range m, f (j : ZMod m) := by
  calc
    _ = ∑ j : Fin m, f (j.val : ZMod m) := by
      symm
      have hn (j : Fin m) : (ZMod.finEquiv m).toEquiv j = (j.val : ZMod m) := by
        have hv : ((ZMod.finEquiv m).toEquiv j).val = j.val := by
          cases m with
          | zero => exact Fin.elim0 j
          | succ m => rfl
        exact (ZMod.natCast_zmod_val ((ZMod.finEquiv m).toEquiv j)).symm.trans
          (congrArg (fun x : ℕ => (x : ZMod m)) hv)
      simpa only [hn] using Equiv.sum_comp (ZMod.finEquiv m).toEquiv f
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j : ZMod m)) m

/-- Extend the quadratic weight by zero to the big cyclic ring. -/
noncomputable def cycleProfile (ℓ : ℕ) (x : ZMod m) : ℝ :=
  if x.val < ℓ then weight ℓ x.val else 0

/-- Autocorrelation of the zero-extended window on the physical ring. -/
noncomputable def cycleOverlap (ℓ : ℕ) (k : ZMod m) : ℝ :=
  ∑ x, cycleProfile ℓ x * cycleProfile ℓ (x + k)

theorem weightedWindow_as_cycle_sum (P : PeriodicProjectorChain m d) (i : ZMod m)
    {ℓ : ℕ} (hℓ : ℓ ≤ m) :
    P.weightedWindow i ℓ = ∑ x : ZMod m, cycleProfile ℓ x • P.edge (i + x) := by
  rw [sum_zmod_eq_sum_range]
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      cycleProfile ℓ (j : ZMod m) • P.edge (i + (j : ZMod m)) =
        if j < ℓ then weight ℓ j • P.edge (i + (j : ZMod m)) else 0 := by
    by_cases hh : j < ℓ <;>
      simp [cycleProfile, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj), hh]
  rw [Finset.sum_congr rfl he, ← Finset.sum_filter]
  have hfilter : (Finset.range m).filter (fun j => j < ℓ) = Finset.range ℓ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  rfl

/-- In a window shorter than half the ring, a nonnegative offset less than
the window length has the ordinary non-wrapping overlap coefficient. -/
theorem cycleOverlap_nat {ℓ k : ℕ} (hm : 2 * ℓ < m) (hk : k < ℓ) :
    cycleOverlap ℓ (k : ZMod m) = overlap ℓ k := by
  rw [cycleOverlap, sum_zmod_eq_sum_range]
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      cycleProfile ℓ (j : ZMod m) * cycleProfile ℓ ((j : ZMod m) + (k : ZMod m)) =
        if j + k < ℓ then weight ℓ j * weight ℓ (j + k) else 0 := by
    have hjm := Finset.mem_range.mp hj
    by_cases hjℓ : j < ℓ
    · have hjkm : j + k < m := by omega
      have hv : ((j : ZMod m) + (k : ZMod m)).val = j + k := by
        rw [← Nat.cast_add, ZMod.val_natCast_of_lt hjkm]
      by_cases h : j + k < ℓ
      · simp only [cycleProfile, ZMod.val_natCast_of_lt hjm, hv, ite_eq_left hjℓ, ite_eq_left h]
      · simp only [cycleProfile, ZMod.val_natCast_of_lt hjm, hv, ite_eq_left hjℓ, ite_eq_right h, mul_zero]
    · have h : ¬j + k < ℓ := by omega
      simp only [cycleProfile, ZMod.val_natCast_of_lt hjm, ite_eq_right hjℓ, zero_mul, ite_eq_right h]
  rw [Finset.sum_congr rfl he, ← Finset.sum_filter]
  have hfilter : (Finset.range m).filter (fun j => j + k < ℓ) = Finset.range (ℓ - k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  rfl

theorem cycleOverlap_neg (ℓ : ℕ) (k : ZMod m) : cycleOverlap ℓ (-k) = cycleOverlap ℓ k := by
  unfold cycleOverlap
  calc
    _ = ∑ x, cycleProfile ℓ (x + k) * cycleProfile ℓ ((x + k) + -k) :=
      (Equiv.sum_comp (Equiv.addRight k) (fun x => cycleProfile ℓ x * cycleProfile ℓ (x + -k))).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by simp [add_assoc, mul_comm]

theorem cycleOverlap_zero_of_long {ℓ : ℕ} {k : ZMod m}
    (hk : ℓ ≤ k.val) (hneg : ℓ ≤ (-k).val) : cycleOverlap ℓ k = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x.val < ℓ
  · by_cases hy : (x + k).val < ℓ
    · exfalso
      have hxlt := ZMod.val_lt x
      have hylt := ZMod.val_lt (x + k)
      by_cases hxy : x.val ≤ (x + k).val
      · have h : (((x + k).val - x.val : ℕ) : ZMod m) = k := by
          rw [Nat.cast_sub hxy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          abel
        have h' := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega : (x + k).val - x.val < m)] at h'
        omega
      · have h : ((x.val - (x + k).val : ℕ) : ZMod m) = -k := by
          rw [Nat.cast_sub (le_of_lt (lt_of_not_ge hxy)), ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val]
          abel
        have h' := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt (by omega : x.val - (x + k).val < m)] at h'
        omega
    · simp [cycleProfile, hy]
  · simp [cycleProfile, hx]

theorem cycleOverlap_zero {ℓ : ℕ} (hm : 2 * ℓ < m) (hℓ : 0 < ℓ) :
    cycleOverlap ℓ (0 : ZMod m) = overlap ℓ 0 := by
  simpa using cycleOverlap_nat hm hℓ

theorem cycleOverlap_one {ℓ : ℕ} (hm : 2 * ℓ < m) (hℓ : 1 < ℓ) :
    cycleOverlap ℓ (1 : ZMod m) = overlap ℓ 1 := by
  simpa using cycleOverlap_nat hm hℓ

theorem cycleOverlap_le_one {ℓ : ℕ} (hm : 2 * ℓ < m) {k : ZMod m} (hk : k ≠ 0) :
    cycleOverlap ℓ k ≤ overlap ℓ 1 := by
  by_cases h : k.val < ℓ
  · have hp : 1 ≤ k.val := by
      by_contra! hn
      apply hk
      have hz : k.val = 0 := by omega
      simpa only [hz, Nat.cast_zero] using (ZMod.natCast_zmod_val k).symm
    have he := cycleOverlap_nat hm h
    rw [ZMod.natCast_zmod_val] at he
    exact he.trans_le (overlap_le_one ℓ hp)
  · by_cases hn : (-k).val < ℓ
    · have hh : -k ≠ 0 := neg_ne_zero.mpr hk
      have hp : 1 ≤ (-k).val := by
        by_contra! hn'
        apply hh
        have hz : (-k).val = 0 := by omega
        simpa only [hz, Nat.cast_zero] using (ZMod.natCast_zmod_val (-k)).symm
      have he := cycleOverlap_nat hm hn
      rw [ZMod.natCast_zmod_val, cycleOverlap_neg] at he
      exact he.trans_le (overlap_le_one ℓ hp)
    · rw [cycleOverlap_zero_of_long (le_of_not_gt h) (le_of_not_gt hn)]
      exact overlap_nonneg ℓ 1

end TruthMines.Core.OperatorTheory.ManyBody.FiniteSizeGap.GossetMozgunov
