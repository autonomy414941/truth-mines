module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Index
public import TruthMines.Core.Probability.StatMech.Potts.FortuinKasteleyn

/-!
# Spin configurations which are constant on open edges

By the expansion of Fortuin and Kasteleyn, the weight `exp (β m(σ))` of the Potts model is the sum
of `(exp β - 1) ^ |s|` over the sets `s` of edges on which `σ` is constant (`pottsWeight_eq_sum`).
The edges in `s` are called open.

Let the spins form a finite abelian group. This is no restriction, because the Potts model only uses
whether two spins are equal. Then the configurations in `Λ` which are constant on `s`, with the
boundary condition `0`, form a group `constantSpins Λ s`. For a family `H` of subgroups with
`H (s ∪ s') = H s ⊓ H s'`, this file compares sums with the weights `t ^ |s| |H s|`
(`subgroupWeight`). These weights satisfy the lattice condition of Holley and of Fortuin, Kasteleyn
and Ginibre because of `|H| |K| = |H ⊔ K| |H ⊓ K|`, so no clusters have to be counted. The main
results are

* `sum_subgroupWeight_mul_le`: monotonicity in the set of edges which can be open, and in the group
  of configurations;
* `sum_subgroupWeight_le_of_decreasing`: the correlation of an increasing and a decreasing event.

References: C. M. Fortuin and P. W. Kasteleyn, *Physica* 57 (1972) 536–564; R. Holley, *Comm. Math.
Phys.* 36 (1974) 227–231.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

/-! ## Comparison of weights given by subgroups -/

section Subgroups

variable {ι A : Type*} [AddCommGroup A] [Finite A]

omit [Finite A] in
/-- For subgroups `H` and `K` of a finite abelian group, `|H| |K| = |H ⊔ K| |H ⊓ K|`. -/
theorem card_mul_card_eq_sup_inf (H K : AddSubgroup A) :
    Nat.card H * Nat.card K =
      Nat.card (H ⊔ K : AddSubgroup A) * Nat.card (H ⊓ K : AddSubgroup A) := by
  have h₁ := AddSubgroup.relIndex_mul_card K H
  have h₂ := AddSubgroup.relIndex_mul_card K (H ⊔ K)
  rw [AddSubgroup.relIndex_sup_right, inf_eq_left.2 le_sup_right] at h₂
  rw [inf_comm] at h₁
  rw [← h₁, ← h₂]
  ring

/-- The weight `t ^ |s| |H s|` of a set `s` of open edges, for a family `H` of subgroups. -/
noncomputable def subgroupWeight (t : ℝ) (H : Finset ι → AddSubgroup A) (s : Finset ι) : ℝ :=
  t ^ s.card * Nat.card (H s)

variable {t : ℝ} {H : Finset ι → AddSubgroup A} {E E₁ : Finset ι}

omit [Finite A] in
theorem subgroupWeight_nonneg (ht : 0 ≤ t) (s : Finset ι) : 0 ≤ subgroupWeight t H s :=
  mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)

theorem sum_subgroupWeight_pos (ht : 0 ≤ t) (E : Finset ι) :
    0 < ∑ s ∈ E.powerset, subgroupWeight t H s := by
  refine Finset.sum_pos' (fun s _ ↦ subgroupWeight_nonneg ht s) ⟨∅, by simp, ?_⟩
  simp only [subgroupWeight, Finset.card_empty, pow_zero, one_mul]
  exact_mod_cast Nat.card_pos

variable [DecidableEq ι]

private theorem subgroupWeight_mul_le (ht : 0 ≤ t) (hH : ∀ s s', H (s ∪ s') = H s ⊓ H s')
    (Z : AddSubgroup A) (s s' : Finset ι) :
    subgroupWeight t H s * subgroupWeight t (fun s ↦ H s ⊓ Z) s' ≤
      subgroupWeight t H (s ∩ s') * subgroupWeight t (fun s ↦ H s ⊓ Z) (s ∪ s') := by
  have hanti {s s' : Finset ι} (h : s ⊆ s') : H s' ≤ H s := by
    have := hH s s'
    rw [Finset.union_eq_right.2 h] at this
    exact this.trans_le inf_le_left
  have h₁ : (H s ⊔ H s' ⊓ Z : AddSubgroup A) ≤ H (s ∩ s') :=
    sup_le (hanti Finset.inter_subset_left) (inf_le_left.trans (hanti Finset.inter_subset_right))
  have h₂ : (H s ⊓ (H s' ⊓ Z) : AddSubgroup A) = H (s ∪ s') ⊓ Z := by rw [hH, inf_assoc]
  have h₃ : (Nat.card (H s) : ℝ) * Nat.card (H s' ⊓ Z : AddSubgroup A) ≤
      Nat.card (H (s ∩ s')) * Nat.card (H (s ∪ s') ⊓ Z : AddSubgroup A) := by
    rw [← h₂]
    norm_cast
    rw [card_mul_card_eq_sup_inf]
    exact Nat.mul_le_mul_right _
      (Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective h₁))
  have h₄ : t ^ s.card * t ^ s'.card = t ^ (s ∩ s').card * t ^ (s ∪ s').card := by
    rw [← pow_add, ← pow_add, add_comm (s ∩ s').card, Finset.card_union_add_card_inter]
  simp only [subgroupWeight]
  calc _ = t ^ s.card * t ^ s'.card *
        ((Nat.card (H s) : ℝ) * Nat.card (H s' ⊓ Z : AddSubgroup A)) := by ring
    _ ≤ t ^ (s ∩ s').card * t ^ (s ∪ s').card *
        (Nat.card (H (s ∩ s')) * Nat.card (H (s ∪ s') ⊓ Z : AddSubgroup A)) := by
        rw [h₄]
        gcongr
    _ = _ := by ring

open Classical in
/-- **Comparison.** Let `P` be a property of subgroups which passes to smaller subgroups. Its
probability increases if more edges can be open and if `H s` is replaced by `H s ⊓ Z`. -/
theorem sum_subgroupWeight_mul_le (ht : 0 ≤ t) (hH : ∀ s s', H (s ∪ s') = H s ⊓ H s')
    (Z : AddSubgroup A) (hE : E₁ ⊆ E) {P : AddSubgroup A → Prop}
    (hP : ∀ K K' : AddSubgroup A, K ≤ K' → P K' → P K) :
    (∑ s ∈ E₁.powerset, if P (H s) then subgroupWeight t H s else 0) *
        ∑ s ∈ E.powerset, subgroupWeight t (fun s ↦ H s ⊓ Z) s ≤
      (∑ s ∈ E₁.powerset, subgroupWeight t H s) *
        ∑ s ∈ E.powerset, if P (H s ⊓ Z) then subgroupWeight t (fun s ↦ H s ⊓ Z) s else 0 := by
  let w₁ (s : Finset ι) : ℝ := if s ⊆ E₁ then subgroupWeight t H s else 0
  have hsum (g : Finset ι → ℝ) : ∑ s ∈ E.powerset, (if s ⊆ E₁ then g s else 0) =
      ∑ s ∈ E₁.powerset, g s := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h ↦ h.trans hE
  have key := sum_mul_sum_le_of_holley (E := E) (w₁ := w₁)
    (w₂ := subgroupWeight t fun s ↦ H s ⊓ Z) (A := {s | s ⊆ E₁ ∧ P (H s)}) (B := {s | P (H s ⊓ Z)})
    (fun s ↦ ?_) (subgroupWeight_nonneg ht) (fun s _ s' _ ↦ ?_) (fun s _ s' _ hs ↦ ?_)
  · convert key using 2
    · rw [← hsum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : s ⊆ E₁ <;> simp [Set.indicator, w₁, h]
    · exact (hsum _).symm
    · exact Finset.sum_congr rfl fun s _ ↦ by simp [Set.indicator]
  · by_cases h : s ⊆ E₁ <;> simp [w₁, h, subgroupWeight_nonneg ht]
  · by_cases h : s ⊆ E₁
    · simp only [w₁, h, Finset.inter_subset_left.trans h, ite_true]
      exact subgroupWeight_mul_le ht hH Z s s'
    · simp only [w₁, h, ite_false, zero_mul]
      refine mul_nonneg ?_ (subgroupWeight_nonneg ht _)
      split_ifs
      exacts [subgroupWeight_nonneg ht _, le_rfl]
  · refine hP _ _ ?_ hs.2
    rw [hH]
    exact inf_le_left.trans inf_le_left

open Classical in
/-- **Negative association.** An increasing event `Q` lowers the probability of a decreasing
event: here `Q` is given by a property of subgroups, and the other event by any set `D` of sets of
edges which contains all subsets of its members. -/
theorem sum_subgroupWeight_le_of_decreasing (ht : 0 ≤ t) (hH : ∀ s s', H (s ∪ s') = H s ⊓ H s')
    {P : AddSubgroup A → Prop} (hP : ∀ K K' : AddSubgroup A, K ≤ K' → P K' → P K)
    {D : Finset ι → Prop} (hD : ∀ s s', s ⊆ s' → D s' → D s) :
    (∑ s ∈ E.powerset, if D s ∧ P (H s) then subgroupWeight t H s else 0) *
        ∑ s ∈ E.powerset, subgroupWeight t H s ≤
      (∑ s ∈ E.powerset, if P (H s) then subgroupWeight t H s else 0) *
        ∑ s ∈ E.powerset, if D s then subgroupWeight t H s else 0 := by
  have hanti {s s' : Finset ι} (h : s ⊆ s') : H s' ≤ H s := by
    have := hH s s'
    rw [Finset.union_eq_right.2 h] at this
    exact this.trans_le inf_le_left
  have key := sum_mul_sum_le_of_fkg (E := E) (w := subgroupWeight t H) (A := {s | P (H s)})
    (B := {s | ¬D s}) (subgroupWeight_nonneg ht) (fun s _ s' _ ↦ ?_)
    (fun s s' h hs ↦ hP _ _ (hanti h) hs) (fun s s' h hs hs' ↦ hs (hD s s' h hs'))
  · set w := subgroupWeight t H
    have h₁ : ∑ s ∈ E.powerset, {s | P (H s)}.indicator w s =
        ∑ s ∈ E.powerset, if P (H s) then w s else 0 := rfl
    have h₂ : ∑ s ∈ E.powerset, {s | ¬D s}.indicator w s =
        ∑ s ∈ E.powerset, w s - ∑ s ∈ E.powerset, if D s then w s else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : D s <;> simp [Set.indicator, h]
    have h₃ : ∑ s ∈ E.powerset, ({s | P (H s)} ∩ {s | ¬D s}).indicator w s =
        (∑ s ∈ E.powerset, if P (H s) then w s else 0) -
          ∑ s ∈ E.powerset, if D s ∧ P (H s) then w s else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases h : D s <;> by_cases h' : P (H s) <;> simp [Set.indicator, h, h']
    rw [h₁, h₂, h₃] at key
    linarith
  · have := subgroupWeight_mul_le ht hH ⊤ s s'
    simpa only [inf_top_eq] using this

omit [Finite A] in
open Classical in
/-- The sum of a character over a subgroup. -/
theorem sum_addChar_subgroup [Fintype A] (ψ : AddChar A ℂ) (K : AddSubgroup A) :
    ∑ a : A, (if a ∈ K then ψ a else 0) = if ∀ a ∈ K, ψ a = 1 then (Nat.card K : ℂ) else 0 := by
  have h₁ := AddChar.sum_eq_ite (ψ.compAddMonoidHom K.subtype)
  have h₂ : ∑ a : A, (if a ∈ K then ψ a else 0) = ∑ a : K, ψ.compAddMonoidHom K.subtype a := by
    rw [← Finset.sum_filter, Finset.sum_subtype (p := (· ∈ K)) _ (by simp)]
    rfl
  rw [h₂, h₁, Nat.card_eq_fintype_card]
  refine if_congr ⟨fun h a ha ↦ ?_, fun h ↦ ?_⟩ rfl rfl
  · exact DFunLike.congr_fun h (⟨a, ha⟩ : K)
  · ext a
    simpa using h a a.2

end Subgroups

/-! ## Configurations which are constant on open edges -/

section Constant

variable {V S : Type*} {G : SimpleGraph V} {Λ : Finset V} {σ : V → S}

/-- The configuration `σ` is constant on every edge in `s`. -/
def IsConstantOn (σ : V → S) (s : Finset (Sym2 V)) : Prop := ∀ e ∈ s, (e.map σ).IsDiag

theorem isDiag_map_congr {e : Sym2 V} {σ σ' : V → S} (h : ∀ x ∈ e, σ x = σ' x) :
    (e.map σ).IsDiag ↔ (e.map σ').IsDiag := by
  induction e with | _ x y
  simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, h x (by simp), h y (by simp)]

theorem IsConstantOn.congr {s : Finset (Sym2 V)} {σ' : V → S} (hσ : IsConstantOn σ s)
    (h : ∀ e ∈ s, ∀ x ∈ e, σ x = σ' x) : IsConstantOn σ' s :=
  fun e he ↦ (isDiag_map_congr (h e he)).1 (hσ e he)

open Classical in
/-- The Potts weight is a sum over sets of open edges, on which the configuration is constant. -/
theorem pottsWeight_eq_sum [G.LocallyFinite] (β : ℝ) (σ : V → S) : pottsWeight G Λ β σ =
    ∑ s ∈ (edgesMeeting G Λ).powerset,
      if IsConstantOn σ s then (Real.exp β - 1) ^ s.card else 0 := by
  have h₁ : pottsWeight G Λ β σ =
      ∏ e ∈ edgesMeeting G Λ, (1 + if (e.map σ).IsDiag then Real.exp β - 1 else 0) := by
    rw [pottsWeight, mul_comm, Real.exp_nat_mul, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  rw [h₁, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : IsConstantOn σ s
  · rw [ite_eq_left h, Finset.prod_congr rfl fun e he ↦ ite_eq_left (h e he), Finset.prod_const]
  · rw [ite_eq_right h]
    simp only [IsConstantOn, not_forall] at h
    obtain ⟨e, he, hd⟩ := h
    exact Finset.prod_eq_zero he (ite_eq_right hd)

variable [AddCommGroup S]

theorem extendSpin_add (η η' : V → S) (τ τ' : Λ → S) :
    extendSpin Λ (η + η') (τ + τ') = extendSpin Λ η τ + extendSpin Λ η' τ' := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [Pi.add_apply, extendSpin_of_mem hx]
  · simp only [Pi.add_apply, extendSpin_of_notMem hx]

/-- The configurations on `Λ` which, extended by `0`, are constant on the edges in `s`. -/
def constantSpins (Λ : Finset V) (s : Finset (Sym2 V)) : AddSubgroup (Λ → S) where
  carrier := {τ | IsConstantOn (extendSpin Λ 0 τ) s}
  zero_mem' := by
    have : extendSpin Λ (0 : V → S) 0 = 0 := by
      funext x
      by_cases hx : x ∈ Λ
      · rw [extendSpin_of_mem hx]; rfl
      · rw [extendSpin_of_notMem hx]
    intro e _
    rw [this]
    induction e with | _ x y
    simp
  add_mem' {τ τ'} h h' := fun e he ↦ by
    have h₁ := h e he
    have h₂ := h' e he
    rw [← add_zero (0 : V → S), extendSpin_add]
    induction e with | _ x y
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Pi.add_apply] at h₁ h₂ ⊢
    rw [h₁, h₂]
  neg_mem' {τ} h := fun e he ↦ by
    have h₁ := h e he
    have h₂ : extendSpin Λ 0 (-τ) = -extendSpin Λ (0 : V → S) τ := by
      have := extendSpin_add (Λ := Λ) (0 : V → S) 0 (-τ) τ
      rw [add_zero, neg_add_cancel] at this
      refine eq_neg_of_add_eq_zero_left (this.symm.trans ?_)
      funext x
      by_cases hx : x ∈ Λ
      · rw [extendSpin_of_mem hx]; rfl
      · rw [extendSpin_of_notMem hx]
    rw [h₂]
    induction e with | _ x y
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Pi.neg_apply] at h₁ ⊢
    rw [h₁]

theorem mem_constantSpins {s : Finset (Sym2 V)} {τ : Λ → S} :
    τ ∈ constantSpins Λ s ↔ IsConstantOn (extendSpin Λ 0 τ) s := Iff.rfl

theorem constantSpins_union [DecidableEq (Sym2 V)] (s s' : Finset (Sym2 V)) :
    constantSpins (S := S) Λ (s ∪ s') = constantSpins Λ s ⊓ constantSpins Λ s' := by
  ext τ
  simp only [AddSubgroup.mem_inf, mem_constantSpins, IsConstantOn, Finset.mem_union, or_imp,
    forall_and]

open Classical in
/-- The configurations with boundary condition `η` which are constant on the edges in `s` are a
coset of `constantSpins Λ s`, or there are none. -/
theorem card_isConstantOn [Fintype S] (η : V → S) (s : Finset (Sym2 V)) :
    ((Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ η τ) s).card : ℝ) =
      if ∃ τ : Λ → S, IsConstantOn (extendSpin Λ η τ) s then
        (Nat.card (constantSpins (S := S) Λ s) : ℝ) else 0 := by
  split_ifs with h
  · obtain ⟨τ₀, h₀⟩ := h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    norm_cast
    refine Finset.card_bij' (fun τ _ ↦ τ - τ₀) (fun τ _ ↦ τ + τ₀) (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      (fun τ _ ↦ sub_add_cancel _ _) (fun τ _ ↦ add_sub_cancel_right _ _)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_constantSpins] at hτ ⊢
      have h₁ : extendSpin Λ η τ = extendSpin Λ 0 (τ - τ₀) + extendSpin Λ η τ₀ := by
        rw [← extendSpin_add, zero_add, sub_add_cancel]
      intro e he
      have h₂ := hτ e he
      have h₃ := h₀ e he
      rw [h₁] at h₂
      induction e with | _ x y
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Pi.add_apply] at h₂ h₃ ⊢
      rw [h₃] at h₂
      exact add_right_cancel h₂
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_constantSpins] at hτ ⊢
      have h₁ : extendSpin Λ η (τ + τ₀) = extendSpin Λ 0 τ + extendSpin Λ η τ₀ := by
        rw [← extendSpin_add, zero_add]
      intro e he
      have h₂ := hτ e he
      have h₃ := h₀ e he
      rw [h₁]
      induction e with | _ x y
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Pi.add_apply] at h₂ h₃ ⊢
      rw [h₂, h₃]
  · simp only [not_exists] at h
    simp [h]

end Constant

end TruthMines.Core.Probability.StatMech
