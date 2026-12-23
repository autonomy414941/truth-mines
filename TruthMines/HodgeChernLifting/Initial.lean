module

public import TruthMines.HodgeChernLifting.ValuationSlice
import Mathlib.RingTheory.Nakayama

/-!
# A degree test for an isolated central fibre

In slice coordinates modulo t, the degree N+2 piece of the polynomial
ring should be spanned by the quadratic equations times degree N.
We only use this condition in the associated graded ring. Consequently
the test is stable under arbitrary higher-order terms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A ι : Type*} [CommRing A] [IsLocalRing A]

/-- The degree N+2 multiplication test in the maximal-ideal filtration. -/
def CoversDegree (t : A) (q : ι → A) (N : ℕ) : Prop :=
  maximalIdeal A ^ (N+2) ≤ Ideal.span {t} ⊔ maximalIdeal A ^ N * equations q ⊔
    maximalIdeal A ^ (N+3)

variable [IsNoetherianRing A]

theorem isolated_of_covers {N : ℕ} {t : A} {q a : ι → A}
    (ht : t ∈ maximalIdeal A) (ha : ∀ i, a i ∈ maximalIdeal A)
    (happrox : ∀ i, a i - q i ∈ Ideal.span {t} ⊔ maximalIdeal A ^ 3)
    (hc : CoversDegree t q N) :
    (equations a ⊔ Ideal.span {t}).radical = maximalIdeal A := by
  let I := equations a ⊔ Ideal.span {t}
  let m := maximalIdeal A
  have hq : equations q ≤ I ⊔ m^3 := by
    refine equations_le.mpr fun i => ?_
    have h1 : a i ∈ I ⊔ m^3 :=
      (show equations a ≤ I ⊔ m^3 from le_sup_left.trans le_sup_left)
        (equations_le.mp le_rfl i)
    have h2 : a i - q i ∈ I ⊔ m^3 :=
      (show Ideal.span {t} ⊔ m^3 ≤ I ⊔ m^3 from sup_le_sup le_sup_right le_rfl) (happrox i)
    simpa only [sub_sub_cancel] using (I ⊔ m^3).sub_mem h1 h2
  have hmul : m^N * equations q ≤ I ⊔ m^(N+3) := by
    calc
      _ ≤ m^N * (I ⊔ m^3) := Ideal.mul_mono le_rfl hq
      _ = m^N * I ⊔ m^(N+3) := by rw [Ideal.mul_sup, pow_add]
      _ ≤ _ := sup_le_sup Ideal.mul_le_right le_rfl
  have hle : m^(N+2) ≤ I := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _)
    · exact (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).symm.le
    · rw [Ideal.smul_eq_mul, ← pow_succ']
      exact hc.trans (sup_le (sup_le (le_sup_right.trans le_sup_left) hmul) le_sup_right)
  have hi : I ≤ m := sup_le (equations_le.mpr ha)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
  have hrad : m.radical = m := (inferInstance : m.IsPrime).radical
  have hh := Ideal.radical_mono hle
  rw [Ideal.radical_pow _ (by omega : N+2 ≠ 0), hrad] at hh
  exact le_antisymm ((Ideal.radical_mono hi).trans_eq hrad) hh

end TruthMines.HodgeChernLifting
