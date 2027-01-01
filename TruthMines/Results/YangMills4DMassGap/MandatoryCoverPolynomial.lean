/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.StatMech.ClusterExpansion.PartitionFunction
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Unforced polynomial representation of a mandatory-cover polymer gas

Marked singleton sites and genuine polymer objects are separate tags in the
native hard-core partition function. The finite algebraic identity does not
take a logarithm of the possibly vanishing covered partition function.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset Polynomial
open TruthMines.Core.Probability.StatMech

namespace TruthMines.Results.YangMills4DMassGap.MandatoryCover

variable {X P R : Type*} [DecidableEq X]
variable [CommRing R]

/-- The incompatibility graph defined by intersecting supports. -/
def supportGraph {A : Type*} (support : A → Finset X) : SimpleGraph A where
  Adj a b := a ≠ b ∧ ¬Disjoint (support a) (support b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The support of a tagged marked singleton or of a forced polymer. -/
def objectSupport (support : P → Finset X) : X ⊕ P → Finset X
  | .inl x => {x}
  | .inr p => support p

/-- Covered sites of a finite polymer family. -/
def covered (support : P → Finset X) (Γ : Finset P) : Finset X :=
  Γ.biUnion support

open Classical in
/-- The literal gas of disjoint polymers covering every mandatory site. -/
def mandatoryGas (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) (K : P → R) : R :=
  ∑ Γ ∈ polymers.powerset with
    (supportGraph support).IsIndepSet ((Γ : Finset P) : Set P) ∧ bad ⊆ covered support Γ,
      ∏ p ∈ Γ, K p

/-- The marked singleton activity is the uncovered site factor minus one;
the forced polymer absorbs all its actual site factors. -/
def objectActivity (support : P → Finset X) (bad : Finset X)
    (a : X → R) (K : P → R) : X ⊕ P → R
  | .inl x => (if x ∈ bad then 0 else a x) - 1
  | .inr p => K p * ∏ x ∈ support p, a x

/-- The hard-core polynomial, through the existing native partition function. -/
def unforced (Λ : Finset X) (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) (a : X → R) (K : P → R) : R[X] :=
  polymerPartition (supportGraph (objectSupport support)) (Λ.disjSum polymers)
    (fun o => Polynomial.X * C (objectActivity support bad a K o))

private theorem pairwise_support {A : Type*} (support : A → Finset X)
    (I : Finset A) (h : (supportGraph support).IsIndepSet (I : Set A)) :
    (I : Set A).PairwiseDisjoint support := by
  rw [SimpleGraph.isIndepSet_iff] at h
  intro i hi j hj hij
  by_contra hd
  exact h hi hj hij ⟨hij, hd⟩

theorem unforced_eval_zero (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (a : X → R) (K : P → R) :
    (unforced Λ polymers support bad a K).eval 0 = 1 := by
  change Polynomial.evalRingHom 0 (unforced Λ polymers support bad a K) = 1
  rw [unforced, map_polymerPartition]
  simp

/-- A disjoint family contains at most one object per site, since all
objects have nonempty support. -/
theorem unforced_degree_le (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (a : X → R) (K : P → R)
    (hsub : ∀ p ∈ polymers, support p ⊆ Λ)
    (hne : ∀ p ∈ polymers, (support p).Nonempty) :
    (unforced Λ polymers support bad a K).natDegree ≤ Λ.card := by
  classical
  unfold unforced polymerPartition
  refine natDegree_sum_le_of_forall_le _ _ fun I hI => ?_
  simp only [mem_filter] at hI
  obtain ⟨hI, hind⟩ := hI
  have hI := mem_powerset.mp hI
  have hobj (o : X ⊕ P) (ho : o ∈ I) :
      objectSupport support o ⊆ Λ ∧ (objectSupport support o).Nonempty := by
    cases o with
    | inl x =>
      have hx := inl_mem_disjSum.mp (hI ho)
      simp [objectSupport, hx]
    | inr p =>
      have hp := inr_mem_disjSum.mp (hI ho)
      exact ⟨hsub p hp,hne p hp⟩
  have hcov : I.biUnion (objectSupport support) ⊆ Λ := by
    intro x hx
    obtain ⟨o, ho, hxo⟩ := mem_biUnion.mp hx
    exact (hobj o ho).1 hxo
  have hcard : I.card ≤ Λ.card := by
    calc
      I.card = ∑ _o ∈ I, 1 := by simp
      _ ≤ ∑ o ∈ I, (objectSupport support o).card :=
        sum_le_sum fun o ho => card_pos.mpr (hobj o ho).2
      _ = (I.biUnion (objectSupport support)).card :=
        (card_biUnion (pairwise_support _ _ hind)).symm
      _ ≤ Λ.card := card_le_card hcov
  calc
    _ ≤ ∑ o ∈ I, (Polynomial.X * C (objectActivity support bad a K o)).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _o ∈ I, 1 := by
      refine sum_le_sum fun o _ => natDegree_mul_le.trans ?_
      simpa only [natDegree_C, add_zero] using (natDegree_X_le (R := R))
    _ = I.card := by simp
    _ ≤ _ := hcard

private theorem indep_disjSum (support : P → Finset X) (M : Finset X) (Γ : Finset P) :
    (supportGraph (objectSupport support)).IsIndepSet (M.disjSum Γ : Set (X ⊕ P)) ↔
      (supportGraph support).IsIndepSet (Γ : Set P) ∧ Disjoint M (covered support Γ) := by
  classical
  simp only [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp q hq hpq
      have h' := h (show Sum.inr p ∈ M.disjSum Γ from inr_mem_disjSum.mpr hp)
        (show Sum.inr q ∈ M.disjSum Γ from inr_mem_disjSum.mpr hq)
        (fun e => hpq (Sum.inr.inj e))
      intro ha
      exact h' ⟨fun e => ha.1 (Sum.inr.inj e), ha.2⟩
    · refine disjoint_left.mpr fun x hx hc => ?_
      obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hc
      have h' := h (show Sum.inl x ∈ M.disjSum Γ from inl_mem_disjSum.mpr hx)
        (show Sum.inr p ∈ M.disjSum Γ from inr_mem_disjSum.mpr hp) (by simp)
      exact h' ⟨by simp, fun hd => (disjoint_left.mp hd) (by simp [objectSupport])
        (show x ∈ objectSupport support (.inr p) from hxp)⟩
  · rintro ⟨hg,hd⟩ u hu v hv huv ha
    cases u with
    | inl x =>
      have hx := inl_mem_disjSum.mp hu
      cases v with
      | inl y =>
        have hn : x ≠ y := fun h => huv (congrArg Sum.inl h)
        exact ha.2 (by simpa [objectSupport] using hn)
      | inr p =>
        have hp := inr_mem_disjSum.mp hv
        have hn : x ∉ support p := fun hx' => (disjoint_left.mp hd) hx
          (mem_biUnion.mpr ⟨p,hp,hx'⟩)
        exact ha.2 (by simpa [objectSupport] using hn)
    | inr p =>
      have hp := inr_mem_disjSum.mp hu
      cases v with
      | inl x =>
        have hx := inl_mem_disjSum.mp hv
        have hn : x ∉ support p := fun hx' => (disjoint_left.mp hd) hx
          (mem_biUnion.mpr ⟨p,hp,hx'⟩)
        exact ha.2 (by simpa [objectSupport, disjoint_comm] using hn)
      | inr q =>
        have hq := inr_mem_disjSum.mp hv
        exact hg hp hq (fun h => huv (congrArg Sum.inr h))
          ⟨fun h => huv (congrArg Sum.inr h), ha.2⟩

omit [DecidableEq X] in
private theorem powerset_disjSum_eq (Λ : Finset X) (polymers : Finset P) :
    (Λ.disjSum polymers).powerset =
      (Λ.powerset ×ˢ polymers.powerset).map Finset.sumEquiv.symm.toEquiv.toEmbedding := by
  ext I
  rw [mem_powerset, mem_map]
  constructor
  · intro h
    refine ⟨(I.toLeft,I.toRight), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_powerset.mpr (subset_disjSum.mp h).1,
        mem_powerset.mpr (subset_disjSum.mp h).2⟩
    · exact toLeft_disjSum_toRight
  · rintro ⟨⟨M,Γ⟩,h,rfl⟩
    exact subset_disjSum.mpr ⟨by simpa using (mem_powerset.mp (mem_product.mp h).1),
      by simpa using (mem_powerset.mp (mem_product.mp h).2)⟩

private theorem sum_uncovered (Λ C₀ : Finset X) (u : X → R) :
    (∑ M ∈ Λ.powerset, if Disjoint M C₀ then ∏ x ∈ M,u x else 0) =
      ∏ x ∈ Λ \ C₀, (1 + u x) := by
  classical
  rw [prod_one_add, ← sum_filter]
  congr 1
  ext M
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hs,hd⟩ x hx
    exact mem_sdiff.mpr ⟨hs hx, fun hc => (disjoint_left.mp hd) hx hc⟩
  · intro h
    exact ⟨fun _ hx => (mem_sdiff.mp (h hx)).1,
      disjoint_left.mpr fun _ hx hc => (mem_sdiff.mp (h hx)).2 hc⟩

open Classical in
private theorem partition_expand (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (u : X → R) (v : P → R) :
    polymerPartition (supportGraph (objectSupport support)) (Λ.disjSum polymers)
      (Sum.elim u v) =
    ∑ Γ ∈ polymers.powerset, if (supportGraph support).IsIndepSet (Γ : Set P) then
       (∏ p ∈ Γ, v p) * ∏ x ∈ Λ \ covered support Γ, (1+u x) else 0 := by
  classical
  rw [polymerPartition, sum_filter, powerset_disjSum_eq, sum_map, sum_product, sum_comm]
  refine sum_congr rfl fun Γ _ => ?_
  simp only [Function.Embedding.coeFn_mk, OrderIso.coe_toEquiv,
    Finset.sumEquiv_symm_apply, indep_disjSum, prod_disjSum, Sum.elim_inl, Sum.elim_inr]
  by_cases hΓ : (supportGraph support).IsIndepSet (Γ : Set P)
  · simp only [hΓ, true_and, ite_eq_left]
    rw [← sum_uncovered, mul_sum]
    refine sum_congr rfl fun M _ => ?_
    by_cases hd : Disjoint M (covered support Γ) <;> simp [hd, mul_comm]
  · simp [hΓ]

private theorem covered_subset (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (hsub : ∀ p ∈ polymers, support p ⊆ Λ)
    (Γ : Finset P) (hΓ : Γ ⊆ polymers) : covered support Γ ⊆ Λ := by
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hx
  exact hsub p (hΓ hp) hxp

private theorem site_product_term (Λ bad C₀ : Finset X) (a : X → R)
    (hb : bad ⊆ Λ) (hc : C₀ ⊆ Λ) :
    (∏ x ∈ C₀, a x) * (∏ x ∈ Λ \ C₀, (if x ∈ bad then 0 else a x)) =
      if bad ⊆ C₀ then ∏ x ∈ Λ,a x else 0 := by
  classical
  by_cases h : bad ⊆ C₀
  · rw [ite_eq_left h]
    have he : (∏ x ∈ Λ \ C₀, (if x ∈ bad then 0 else a x)) =
        ∏ x ∈ Λ \ C₀,a x := by
      refine prod_congr rfl fun x hx => ?_
      exact ite_eq_right (fun hx' => (mem_sdiff.mp hx).2 (h hx'))
    rw [he, mul_comm, prod_sdiff hc]
  · rw [ite_eq_right h]
    obtain ⟨x,hx,hxc⟩ := not_subset.mp h
    have hzero : (∏ x ∈ Λ \ C₀, (if x ∈ bad then 0 else a x)) = 0 := by
      apply prod_eq_zero (mem_sdiff.mpr ⟨hb hx,hxc⟩)
      simp [hx]
    rw [hzero, mul_zero]

/-- Exact evaluation at one: the unforced polynomial equals the mandatory
gas with all local action factors restored, even when the gas is zero. -/
theorem unforced_eval_one (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (a : X → R) (K : P → R)
    (hb : bad ⊆ Λ) (hsub : ∀ p ∈ polymers, support p ⊆ Λ) :
    (unforced Λ polymers support bad a K).eval 1 =
      (∏ x ∈ Λ,a x) * mandatoryGas polymers support bad K := by
  classical
  change Polynomial.evalRingHom 1 (unforced Λ polymers support bad a K) = _
  rw [unforced, map_polymerPartition]
  have hact : (fun o => Polynomial.evalRingHom 1 (Polynomial.X * C (objectActivity support bad a K o))) =
      Sum.elim (fun x => (if x ∈ bad then 0 else a x) - 1)
        (fun p => K p * ∏ x ∈ support p,a x) := by
    funext o
    cases o <;> simp [objectActivity, eval_prod]
  rw [hact, partition_expand, mandatoryGas, sum_filter, mul_sum]
  refine sum_congr rfl fun Γ hΓ => ?_
  by_cases hind : (supportGraph support).IsIndepSet (Γ : Set P)
  · simp only [hind, true_and, ite_eq_left, prod_mul_distrib, ← add_sub_assoc, add_sub_cancel_left]
    have hpd := pairwise_support support Γ hind
    rw [← prod_biUnion hpd]
    have hcov := covered_subset Λ polymers support hsub Γ (mem_powerset.mp hΓ)
    change (∏ p ∈ Γ,K p) * (∏ x ∈ covered support Γ,a x) *
      (∏ x ∈ Λ \ covered support Γ, (if x ∈ bad then 0 else a x)) =
      (∏ x ∈ Λ,a x) * (if bad ⊆ covered support Γ then ∏ p ∈ Γ,K p else 0)
    rw [mul_assoc, site_product_term Λ bad (covered support Γ) a hb hcov]
    by_cases h : bad ⊆ covered support Γ <;> simp [h, mul_comm]
  · simp [hind]

/-- Actual residual-action specialization, with complex polynomial parameter. -/
def residualPolynomial (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (density : X → ℝ) (K : P → ℂ) : ℂ[X] :=
  unforced Λ polymers support bad (fun x => (Real.exp (-density x) : ℂ)) K

theorem residualPolynomial_eval_zero (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (density : X → ℝ) (K : P → ℂ) :
    (residualPolynomial Λ polymers support bad density K).eval 0 = 1 :=
  unforced_eval_zero Λ polymers support bad _ K

theorem residualPolynomial_degree_le (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (density : X → ℝ) (K : P → ℂ)
    (hsub : ∀ p ∈ polymers, support p ⊆ Λ)
    (hne : ∀ p ∈ polymers, (support p).Nonempty) :
    (residualPolynomial Λ polymers support bad density K).natDegree ≤ Λ.card :=
  unforced_degree_le Λ polymers support bad _ K hsub hne

/-- The unforced representation at parameter one, with the exact local
residual action sum in the exponential. -/
theorem residualPolynomial_eval_one (Λ : Finset X) (polymers : Finset P)
    (support : P → Finset X) (bad : Finset X) (density : X → ℝ) (K : P → ℂ)
    (hb : bad ⊆ Λ) (hsub : ∀ p ∈ polymers, support p ⊆ Λ) :
    (residualPolynomial Λ polymers support bad density K).eval 1 =
      (Real.exp (-(∑ x ∈ Λ,density x)) : ℂ) * mandatoryGas polymers support bad K := by
  rw [residualPolynomial, unforced_eval_one Λ polymers support bad _ K hb hsub]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]

end TruthMines.Results.YangMills4DMassGap.MandatoryCover
