module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! Support filtration on Boolean functions with polynomial values.
The coefficient of a monomial with support E is divisible by X^|E|.
This property is stable under the actual arithmetic operations used by
the deformed clause products. Möbius inversion then recovers all
low-order Taylor data using only small support masks. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators Polynomial
open Finset Polynomial

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Evaluate a square-free coefficient table on an actual Boolean support. -/
noncomputable def supportEval (c : Finset V → Polynomial R) (U : Finset V) : Polynomial R :=
  ∑ A ∈ U.powerset, c A

/-- Finite differences, in the Boolean support lattice. -/
noncomputable def supportMobius (f : Finset V → Polynomial R) (E : Finset V) : Polynomial R :=
  ∑ U ∈ E.powerset, (-1) ^ (E.card - U.card) * f U

private lemma alternating_interval (A E : Finset V) (hA : A ⊆ E) :
    (∑ U ∈ E.powerset.filter (fun U => A ⊆ U), (-1 : Polynomial R) ^ (E.card - U.card)) =
      if A = E then 1 else 0 := by
  classical
  have hsub (U : Finset V) (hU : U ∈ E.powerset.filter (fun U => A ⊆ U)) : U ⊆ E :=
    mem_powerset.mp (mem_filter.mp hU).1
  have hh : (∑ U ∈ E.powerset.filter (fun U => A ⊆ U),
        (-1 : Polynomial R) ^ (E.card - U.card)) =
      ∑ W ∈ (E \ A).powerset, (-1 : Polynomial R) ^ W.card := by
    apply Finset.sum_bij (fun U _ => E \ U)
    · intro U hU
      apply mem_powerset.mpr
      intro v hv
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun ha => (mem_sdiff.mp hv).2 ((mem_filter.mp hU).2 ha)⟩
    · intro U hU W hW heq
      have h1 : E \ (E \ U) = U := Finset.sdiff_sdiff_eq_self (hsub U hU)
      have h2 : E \ (E \ W) = W := Finset.sdiff_sdiff_eq_self (hsub W hW)
      rw [← h1, ← h2, heq]
    · intro W hW
      have hs := mem_powerset.mp hW
      have hWE : W ⊆ E := hs.trans sdiff_subset
      refine ⟨E \ W, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, ?_⟩, ?_⟩
      · intro a ha
        refine mem_sdiff.mpr ⟨hA ha, ?_⟩
        intro hw
        exact (mem_sdiff.mp (hs hw)).2 ha
      · exact Finset.sdiff_sdiff_eq_self hWE
    · intro U hU
      rw [card_sdiff_of_subset (hsub U hU)]
  rw [hh]
  by_cases h : A = E
  · subst A
    simp
  · have hn : (E \ A).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      exact h (Subset.antisymm hA (sdiff_eq_empty_iff_subset.mp he))
    simp only [ite_eq_right h]
    have hs := Finset.sum_powerset_neg_one_pow_card_of_nonempty hn
    have hh := congrArg (Int.castRingHom (Polynomial R)) hs
    simpa using hh

/-- Exact inversion on the finite Boolean lattice, over an arbitrary
commutative coefficient ring. -/
theorem supportMobius_eval (c : Finset V → Polynomial R) (E : Finset V) :
    supportMobius (supportEval c) E = c E := by
  classical
  unfold supportMobius supportEval
  simp_rw [Finset.mul_sum]
  have h (U : Finset V) (hU : U ∈ E.powerset) :
      (∑ A ∈ U.powerset, (-1 : Polynomial R) ^ (E.card - U.card) * c A) =
        ∑ A ∈ E.powerset, if A ⊆ U then (-1 : Polynomial R) ^ (E.card - U.card) * c A else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext A
    simp only [mem_powerset, mem_filter]
    exact ⟨fun ha => ⟨ha.trans (mem_powerset.mp hU), ha⟩, And.right⟩
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  rw [Finset.sum_eq_single E]
  · rw [← Finset.sum_filter, ← Finset.sum_mul, alternating_interval E E (Subset.refl _)]
    simp
  · intro A hA hne
    rw [← Finset.sum_filter, ← Finset.sum_mul,
      alternating_interval A E (mem_powerset.mp hA)]
    simp [hne]
  · simp

/-- Support convolution induced by multiplication of Boolean monomials.
Their supports combine by union, not by disjoint union. -/
noncomputable def supportConvolution (c d : Finset V → Polynomial R) (E : Finset V) : Polynomial R :=
  ∑ p ∈ (univ : Finset (Finset V × Finset V)).filter (fun p => p.1 ∪ p.2 = E),
    c p.1 * d p.2

theorem supportEval_convolution (c d : Finset V → Polynomial R) (U : Finset V) :
    supportEval (supportConvolution c d) U = supportEval c U * supportEval d U := by
  classical
  unfold supportEval supportConvolution
  have hf (p : Finset V × Finset V) :
      p.1 ∪ p.2 ⊆ U ↔ p.1 ⊆ U ∧ p.2 ⊆ U := union_subset_iff
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product U.powerset U.powerset
    (fun p : Finset V × Finset V => c p.1 * d p.2)]
  calc
    (∑ E ∈ U.powerset,
        ∑ p ∈ (univ : Finset (Finset V × Finset V)).filter (fun p => p.1 ∪ p.2 = E),
          c p.1 * d p.2) =
        ∑ p ∈ (univ : Finset (Finset V × Finset V)).filter (fun p => p.1 ∪ p.2 ∈ U.powerset),
          c p.1 * d p.2 := Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      congr 1
      ext p
      simp [mem_powerset, hf p]

/-- A function on Boolean supports whose high-support coefficients have
correspondingly high order at zero. -/
def SupportFiltered (f : Finset V → Polynomial R) : Prop :=
  ∃ c : Finset V → Polynomial R, f = supportEval c ∧ ∀ A, X ^ A.card ∣ c A

omit [Fintype V] in
theorem SupportFiltered.const (p : Polynomial R) :
    SupportFiltered (fun _ : Finset V => p) := by
  refine ⟨fun A => if A = ∅ then p else 0, ?_, ?_⟩
  · funext U
    unfold supportEval
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro A hA hne
      simp [hne]
    · simp
  · intro A
    by_cases h : A = ∅
    · subst A
      simp
    · simp [h]

omit [Fintype V] in
theorem SupportFiltered.singleton (v : V) (p : Polynomial R) (hp : X ∣ p) :
    SupportFiltered (fun U => if v ∈ U then p else 0) := by
  refine ⟨fun A => if A = {v} then p else 0, ?_, ?_⟩
  · funext U
    unfold supportEval
    by_cases h : v ∈ U
    · rw [ite_eq_left h, Finset.sum_eq_single {v}]
      · simp
      · intro A hA hne
        simp [hne]
      · simp [h]
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      have hn : A ≠ {v} := by
        intro he
        subst A
        exact h ((mem_powerset.mp hA) (mem_singleton_self v))
      simp [hn]
  · intro A
    by_cases h : A = {v}
    · subst A
      simpa using hp
    · simp [h]

omit [Fintype V] [DecidableEq V] in
theorem SupportFiltered.add {f g : Finset V → Polynomial R}
    (hf : SupportFiltered f) (hg : SupportFiltered g) :
    SupportFiltered (fun U => f U + g U) := by
  obtain ⟨c, rfl, hc⟩ := hf
  obtain ⟨d, rfl, hd⟩ := hg
  refine ⟨fun A => c A + d A, ?_, fun A => dvd_add (hc A) (hd A)⟩
  funext U
  simp [supportEval, Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
theorem SupportFiltered.neg {f : Finset V → Polynomial R} (hf : SupportFiltered f) :
    SupportFiltered (fun U => -f U) := by
  obtain ⟨c, rfl, hc⟩ := hf
  refine ⟨fun A => -c A, ?_, fun A => dvd_neg.mpr (hc A)⟩
  funext U
  simp [supportEval]

omit [Fintype V] [DecidableEq V] in
theorem SupportFiltered.sub {f g : Finset V → Polynomial R}
    (hf : SupportFiltered f) (hg : SupportFiltered g) :
    SupportFiltered (fun U => f U - g U) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem SupportFiltered.mul {f g : Finset V → Polynomial R}
    (hf : SupportFiltered f) (hg : SupportFiltered g) :
    SupportFiltered (fun U => f U * g U) := by
  obtain ⟨c, rfl, hc⟩ := hf
  obtain ⟨d, rfl, hd⟩ := hg
  refine ⟨supportConvolution c d, funext fun U => (supportEval_convolution c d U).symm, ?_⟩
  intro E
  unfold supportConvolution
  apply Finset.dvd_sum
  intro p hp
  have he := (mem_filter.mp hp).2
  have hle : E.card ≤ p.1.card + p.2.card := by rw [← he]; exact card_union_le _ _
  exact (pow_dvd_pow _ hle).trans (by rw [pow_add]; exact mul_dvd_mul (hc _) (hd _))

omit [Fintype V] in
theorem SupportFiltered.sum {ι : Type*} (s : Finset ι)
    (f : ι → Finset V → Polynomial R)
    (hf : ∀ i ∈ s, SupportFiltered (f i)) :
    SupportFiltered (fun U => ∑ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SupportFiltered.const (V := V) (0 : Polynomial R)
  | @insert i s hi ih =>
      simpa [sum_insert hi] using (hf i (mem_insert_self _ _)).add
        (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem SupportFiltered.prod {ι : Type*} (s : Finset ι)
    (f : ι → Finset V → Polynomial R)
    (hf : ∀ i ∈ s, SupportFiltered (f i)) :
    SupportFiltered (fun U => ∏ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SupportFiltered.const (V := V) (1 : Polynomial R)
  | @insert i s hi ih =>
      simpa [prod_insert hi] using (hf i (mem_insert_self _ _)).mul
        (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Low-order coefficients are recovered by a sum over support masks
no larger than the coefficient index. -/
theorem SupportFiltered.coeff_eval {f : Finset V → Polynomial R}
    (hf : SupportFiltered f) (U : Finset V) (j : ℕ) :
    (f U).coeff j = ∑ E ∈ U.powerset.filter (fun E => E.card ≤ j),
      (supportMobius f E).coeff j := by
  classical
  obtain ⟨c, rfl, hc⟩ := hf
  simp_rw [supportMobius_eval]
  rw [supportEval, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro E hE
  by_cases h : E.card ≤ j
  · simp [h]
  · rw [ite_eq_right h]
    exact Polynomial.X_pow_dvd_iff.mp (hc E) j (lt_of_not_ge h)

end TruthMines.Core.Complexity.SubexponentialSAT
