module

public import TruthMines.Core.Probability.StatMech.Potts.Decomposition
public import TruthMines.Core.Probability.StatMech.Potts.Specification

/-!
# The probability to be joined to the outside

For the Potts model in `Λ` with boundary condition `η`, expanded over the sets of open edges, the
quotient of `outerMass G Λ t η x` and the total weight `openMass Λ t η _` is the probability that
`x` is joined to the outside of `Λ`. Here `t = exp β - 1`. This probability is largest for a
constant boundary condition (`outerMass_mul_le`), and then it determines the probability that the
spin at `x` agrees with the boundary condition (`measureReal_pottsMeasure_zero`).

For a boundary condition which is not constant, there is an additional restriction on the open
edges: they must not join two sites off `Λ` with different spins. This is a decreasing event, so it
lowers the probability of the increasing event that `x` is joined to the outside.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] [AddCommGroup S] [Fintype S]
  {Λ : Finset V} {t β : ℝ} {η : V → S} {x : V}

omit [AddCommGroup S] in
open Classical in
/-- The total weight of the sets of open edges in `P` and the configurations with boundary condition
`η` which are constant on the open edges. -/
noncomputable def openMass (Λ : Finset V) (t : ℝ) (η : V → S) (P : Finset (Finset (Sym2 V))) : ℝ :=
  ∑ s ∈ P, t ^ s.card *
    ((Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ η τ) s).card : ℝ)

omit [AddCommGroup S] in
theorem openSum_one_eq_openMass (P : Finset (Finset (Sym2 V))) :
    openSum Λ t η P (fun _ ↦ 1) = (openMass Λ t η P : ℂ) := by
  classical
  rw [openSum, openMass, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

omit [AddCommGroup S] in
theorem openMass_nonneg (ht : 0 ≤ t) (P : Finset (Finset (Sym2 V))) : 0 ≤ openMass Λ t η P := by
  classical
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)

omit [AddCommGroup S] in
open Classical in
/-- The sum of `f` with the Potts weights is a sum over sets of open edges. -/
theorem openSum_edgesMeeting (β : ℝ) (η : V → S) (f : (V → S) → ℂ) :
    openSum Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset f =
      ∑ τ : Λ → S, (pottsWeight G Λ β (extendSpin Λ η τ) : ℂ) * f (extendSpin Λ η τ) := by
  rw [openSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [pottsWeight_eq_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> simp

omit [AddCommGroup S] in
open Classical in
theorem openMass_edgesMeeting (β : ℝ) (η : V → S) :
    openMass Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset =
      ∑ τ : Λ → S, pottsWeight G Λ β (extendSpin Λ η τ) := by
  have h := openSum_edgesMeeting (G := G) (Λ := Λ) β η fun _ ↦ 1
  rw [openSum_one_eq_openMass] at h
  simp only [mul_one] at h
  exact_mod_cast h

omit [AddCommGroup S] in
theorem openMass_pos (Λ : Finset V) (β : ℝ) (η : V → S) :
    0 < openMass Λ (Real.exp β - 1) η (edgesMeeting G Λ).powerset := by
  rw [openMass_edgesMeeting]
  exact sum_pottsWeight_pos Λ β η

open Classical in
variable (G) in
/-- The part of the total weight for which `x` is joined to the outside of `Λ`. -/
noncomputable def outerMass (Λ : Finset V) (t : ℝ) (η : V → S) (x : V) : ℝ :=
  openMass Λ t η ((edgesMeeting G Λ).powerset.filter fun s ↦ x ∈ outerSites S Λ s)

/-- **The zero boundary condition joins the most sites to the outside.** -/
theorem outerMass_mul_le (ht : 0 ≤ t) (η : V → S) (hx : x ∈ Λ) :
    outerMass G Λ t η x * openMass Λ t (0 : V → S) (edgesMeeting G Λ).powerset ≤
      outerMass G Λ t (0 : V → S) x * openMass Λ t η (edgesMeeting G Λ).powerset := by
  classical
  have key := sum_subgroupWeight_le_of_decreasing (E := edgesMeeting G Λ) (t := t)
    (H := constantSpins (S := S) Λ) ht constantSpins_union
    (P := fun K ↦ ∀ τ ∈ K, extendSpin Λ 0 τ x = 0) (fun K K' hK hP τ hτ ↦ hP τ (hK hτ))
    (D := fun s ↦ ∃ τ : Λ → S, IsConstantOn (extendSpin Λ η τ) s)
    fun s s' h ⟨τ, hτ⟩ ↦ ⟨τ, fun e he ↦ hτ e (h he)⟩
  have h₀ (s : Finset (Sym2 V)) :
      ∃ τ : Λ → S, IsConstantOn (extendSpin Λ (0 : V → S) τ) s := ⟨0, (constantSpins Λ s).zero_mem⟩
  have hout (s : Finset (Sym2 V)) : x ∈ outerSites S Λ s ↔
      ∀ τ ∈ constantSpins (S := S) Λ s, extendSpin Λ 0 τ x = 0 := by
    rw [mem_outerSites, and_iff_right hx]
  simp only [outerMass, openMass, card_isConstantOn, h₀, ite_true, Finset.sum_filter, hout]
  simp only [subgroupWeight] at key
  convert key using 2 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_ <;>
    by_cases h₁ : ∃ τ : Λ → S, IsConstantOn (extendSpin Λ η τ) s <;>
      by_cases h₂ : ∀ τ ∈ constantSpins (S := S) Λ s, extendSpin Λ 0 τ x = 0 <;> simp [h₁, h₂]

open Classical in
/-- The spin at `x` is `0` if `x` is joined to the outside, and otherwise it is uniform. -/
theorem card_mul_card_constantSpins (hx : x ∈ Λ) (s : Finset (Sym2 V)) :
    Fintype.card S * (Finset.univ.filter fun τ : Λ → S ↦
        IsConstantOn (extendSpin Λ 0 τ) s ∧ extendSpin Λ 0 τ x = 0).card =
      (if x ∈ outerSites S Λ s then Fintype.card S else 1) *
        (Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ 0 τ) s).card := by
  split_ifs with h
  · congr 2
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact fun hτ ↦ (mem_outerSites.1 h).2 τ hτ
  · rw [one_mul]
    simp only [mem_outerSites, hx, true_and, not_forall] at h
    obtain ⟨τ₁, hτ₁, hc⟩ := h
    -- For every value `a` there is a configuration with this value at `x`.
    have hex (a : S) : ∃ τ ∈ constantSpins (S := S) Λ s, extendSpin Λ 0 τ x = a := by
      let φ (b : S) : S := if b = 0 then 0 else a
      have hφ (y : V) : extendSpin Λ (0 : V → S) (φ ∘ τ₁) y = φ (extendSpin Λ 0 τ₁ y) := by
        by_cases hy : y ∈ Λ
        · rw [extendSpin_of_mem hy, extendSpin_of_mem hy, Function.comp_apply]
        · rw [extendSpin_of_notMem hy, extendSpin_of_notMem hy]
          simp [φ]
      refine ⟨φ ∘ τ₁, fun e he ↦ ?_, ?_⟩
      · have := hτ₁ e he
        induction e with | _ y z
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at this ⊢
        rw [hφ, hφ, this]
      · rw [hφ]
        simp [φ, hc]
    have hcard (a : S) : (Finset.univ.filter fun τ : Λ → S ↦
        IsConstantOn (extendSpin Λ 0 τ) s ∧ extendSpin Λ 0 τ x = a).card =
        (Finset.univ.filter fun τ : Λ → S ↦
          IsConstantOn (extendSpin Λ 0 τ) s ∧ extendSpin Λ 0 τ x = 0).card := by
      obtain ⟨τ₂, h₂, ha⟩ := hex a
      have hadd (τ τ' : Λ → S) : extendSpin Λ (0 : V → S) (τ + τ') x =
          extendSpin Λ 0 τ x + extendSpin Λ 0 τ' x := by
        rw [← Pi.add_apply, ← extendSpin_add, add_zero]
      refine Finset.card_bij' (fun τ _ ↦ τ - τ₂) (fun τ _ ↦ τ + τ₂) (fun τ hτ ↦ ?_)
        (fun τ hτ ↦ ?_) (fun τ _ ↦ sub_add_cancel _ _) (fun τ _ ↦ add_sub_cancel_right _ _)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        refine ⟨(constantSpins Λ s).sub_mem hτ.1 h₂, ?_⟩
        have := hadd (τ - τ₂) τ₂
        rw [sub_add_cancel, hτ.2, ha] at this
        exact left_eq_add.1 (this.trans (add_comm _ _))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact ⟨(constantSpins Λ s).add_mem hτ.1 h₂, by rw [hadd, hτ.2, ha, zero_add]⟩
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun τ : Λ → S ↦ extendSpin Λ 0 τ x)
      (s := Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ 0 τ) s)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)
    simp only [Finset.filter_filter, hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    exact hsum.symm

open MeasureTheory in
/-- The probability of the spin `0` for the zero boundary condition, in terms of the probability to
be joined to the outside. -/
theorem measureReal_pottsMeasure_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    (β : ℝ) (hx : x ∈ Λ) : (pottsMeasure G Λ β (0 : V → S)).real {σ | σ x = 0} =
      1 / Fintype.card S + (1 - 1 / Fintype.card S) *
        (outerMass G Λ (Real.exp β - 1) (0 : V → S) x /
          openMass Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset) := by
  classical
  have hm : MeasurableSet {σ : V → S | σ x = 0} :=
    (measurable_pi_apply x : Measurable fun σ : V → S ↦ σ x) (measurableSet_singleton 0)
  set t := Real.exp β - 1
  have hZ := sum_pottsWeight_pos (G := G) Λ β (0 : V → S)
  have hq : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h₁ : ∑ τ : Λ → S, {σ : V → S | σ x = 0}.indicator (pottsWeight G Λ β) (extendSpin Λ 0 τ) =
      ∑ s ∈ (edgesMeeting G Λ).powerset, t ^ s.card * ((Finset.univ.filter fun τ : Λ → S ↦
        IsConstantOn (extendSpin Λ 0 τ) s ∧ extendSpin Λ 0 τ x = 0).card : ℝ) := by
    have (τ : Λ → S) : {σ : V → S | σ x = 0}.indicator (pottsWeight G Λ β) (extendSpin Λ 0 τ) =
        ∑ s ∈ (edgesMeeting G Λ).powerset, if IsConstantOn (extendSpin Λ (0 : V → S) τ) s ∧
          extendSpin Λ (0 : V → S) τ x = 0 then t ^ s.card else 0 := by
      by_cases h : extendSpin Λ (0 : V → S) τ x = 0
      · rw [Set.indicator_of_mem (by exact h), pottsWeight_eq_sum]
        simp only [h, and_true]
        rfl
      · rw [Set.indicator_of_notMem (by exact h)]
        simp [h]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set A := ∑ τ : Λ → S, {σ : V → S | σ x = 0}.indicator (pottsWeight G Λ β) (extendSpin Λ 0 τ)
  set Z := openMass Λ t (0 : V → S) (edgesMeeting G Λ).powerset with hZ'
  set R := outerMass G Λ t (0 : V → S) x with hR
  -- Count the configurations for each set of open edges.
  have h₂ : Fintype.card S * A = Fintype.card S * R + (Z - R) := by
    rw [h₁, hZ', hR, outerMass, openMass, openMass, Finset.sum_filter, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h₃ := card_mul_card_constantSpins (S := S) hx s
    have h₄ : (Fintype.card S : ℝ) * ((Finset.univ.filter fun τ : Λ → S ↦
        IsConstantOn (extendSpin Λ 0 τ) s ∧ extendSpin Λ 0 τ x = 0).card : ℝ) =
        (if x ∈ outerSites S Λ s then (Fintype.card S : ℝ) else 1) *
          ((Finset.univ.filter fun τ : Λ → S ↦ IsConstantOn (extendSpin Λ 0 τ) s).card : ℝ) := by
      exact_mod_cast h₃
    rw [mul_left_comm, h₄]
    split_ifs <;> ring
  have hZpos : 0 < Z := by
    rw [hZ', openMass_edgesMeeting]
    exact hZ
  rw [measureReal_pottsMeasure Λ β _ hm, ← openMass_edgesMeeting]
  change A / Z = _
  field_simp
  linarith

end TruthMines.Core.Probability.StatMech
