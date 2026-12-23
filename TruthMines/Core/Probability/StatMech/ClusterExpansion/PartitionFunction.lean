module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Partition functions of polymer systems without zeros

A polymer system is given by a graph `G` on a type `P` of polymers and weights `w x`. Two polymers
are incompatible if they are equal or adjacent in `G`. The partition function in a finite set `Λ` of
polymers is the sum over all sets `I ⊆ Λ` of pairwise compatible polymers of the products of the
weights (`polymerPartition`). For constant weights it is the independence polynomial of the graph
induced on `Λ`, the partition function of the hard-core lattice gas.

* `polymerPartition_insert`: the recursion `Z (Λ ∪ {x}) = Z Λ + w x Z (Λ \ N(x))`.
* `DobrushinCondition.partition_ne_zero`: **Dobrushin's theorem**. Under Dobrushin's condition the
  partition functions have no zeros.
* `DobrushinCondition.norm_partition_sdiff_le`: a bound for the quotients `Z (Λ \ A) / Z Λ` which
  does not depend on `Λ`.
* `KoteckyPreissCondition.dobrushinCondition`: the condition of Kotecký and Preiss implies
  Dobrushin's condition.

References: R. L. Dobrushin, *Estimates of semi-invariants for the Ising model at low temperatures*,
Amer. Math. Soc. Transl. (2) 177 (1996) 59–81; R. Kotecký, D. Preiss, *Cluster expansion for
abstract polymer models*, Comm. Math. Phys. 103 (1986) 491–498; A. D. Scott, A. D. Sokal, *The
repulsive lattice gas, the independent-set polynomial, and the Lovász local lemma*, J. Stat. Phys.
118 (2005) 1151–1261, Corollary 5.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset Real

variable {P R 𝕜 : Type*} (G : SimpleGraph P)

open Classical in
/-- The partition function of the polymer system with incompatibility graph `G` and weights `w` in
the finite set `Λ`. -/
noncomputable def polymerPartition [CommSemiring R] (Λ : Finset P) (w : P → R) : R :=
  ∑ I ∈ Λ.powerset with G.IsIndepSet ((I : Finset P) : Set P), ∏ x ∈ I, w x

variable {G}

@[simp]
theorem polymerPartition_empty [CommSemiring R] (w : P → R) : polymerPartition G ∅ w = 1 := by
  simp [polymerPartition, sum_filter]

@[simp]
theorem polymerPartition_zero [CommSemiring R] (Λ : Finset P) :
    polymerPartition G Λ (fun _ ↦ (0 : R)) = 1 := by
  classical
  rw [polymerPartition, sum_eq_single_of_mem ∅ (by simp)]
  · simp
  · intro I _ hI
    rw [prod_const, zero_pow (card_ne_zero.2 (nonempty_iff_ne_empty.2 hI))]

theorem map_polymerPartition [CommSemiring R] {S : Type*} [CommSemiring S] (φ : R →+* S)
    (Λ : Finset P) (w : P → R) :
    φ (polymerPartition G Λ w) = polymerPartition G Λ fun x ↦ φ (w x) := by
  simp [polymerPartition, map_sum, map_prod]

open Classical in
/-- **The recursion for the partition function.** -/
theorem polymerPartition_insert [CommSemiring R] {Λ : Finset P} {x : P} (hx : x ∉ Λ) (w : P → R) :
    polymerPartition G (insert x Λ) w =
      polymerPartition G Λ w + w x * polymerPartition G {y ∈ Λ | ¬G.Adj x y} w := by
  simp only [polymerPartition, sum_filter]
  rw [sum_powerset_insert hx]
  congr 1
  rw [mul_sum, ← sum_subset (powerset_mono.2 (filter_subset (fun y ↦ ¬G.Adj x y) Λ))]
  · refine sum_congr rfl fun I hI ↦ ?_
    have hI := mem_powerset.1 hI
    have hxI : x ∉ I := fun h ↦ hx (mem_filter.1 (hI h)).1
    have : G.IsIndepSet ((insert x I : Finset P) : Set P) ↔ G.IsIndepSet (I : Set P) := by
      rw [coe_insert, SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff,
        Set.pairwise_insert_of_notMem (by simpa using hxI)]
      refine and_iff_left fun y hy ↦ ?_
      have := (mem_filter.1 (hI hy)).2
      exact ⟨this, fun h ↦ this h.symm⟩
    simp only [this, prod_insert hxI, mul_ite, mul_zero]
  · intro I hI hI'
    have hI := mem_powerset.1 hI
    rw [ite_eq_right]
    intro h
    refine hI' (mem_powerset.2 fun y hy ↦ mem_filter.2 ⟨hI hy, ?_⟩)
    exact h (by simp) (by simp [hy]) fun hxy ↦ hx (hxy ▸ hI hy)

variable (G)

/-- **Dobrushin's condition** for the weights `w` with the function `μ`: for all finite sets `F` of
neighbours of `x`, `|w x| exp (∑ y ∈ F, μ y) ≤ 1 - exp (-μ x)`. -/
def DobrushinCondition [Norm 𝕜] (w : P → 𝕜) (μ : P → ℝ) : Prop :=
  ∀ x, ∀ F : Finset P, (∀ y ∈ F, G.Adj x y) → ‖w x‖ * exp (∑ y ∈ F, μ y) ≤ 1 - exp (-μ x)

/-- **The condition of Kotecký and Preiss** for the weights `w` with the function `a`: the sum of
`|w y| exp (a y)` over all polymers `y` which are incompatible with `x` is at most `a x`. -/
def KoteckyPreissCondition [Norm 𝕜] (w : P → 𝕜) (a : P → ℝ) : Prop :=
  ∀ x, ∀ F : Finset P, (∀ y ∈ F, y = x ∨ G.Adj x y) → ∑ y ∈ F, ‖w y‖ * exp (a y) ≤ a x

variable {G}

theorem koteckyPreissCondition_iff_tsum [SeminormedAddGroup 𝕜] {w : P → 𝕜} {a : P → ℝ} :
    KoteckyPreissCondition G w a ↔ ∀ x,
      Summable (fun y : {y // y = x ∨ G.Adj x y} ↦ ‖w y‖ * exp (a y)) ∧
        ∑' y : {y // y = x ∨ G.Adj x y}, ‖w y‖ * exp (a y) ≤ a x := by
  classical
  have h₀ (y : P) : 0 ≤ ‖w y‖ * exp (a y) := by positivity
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ F hF ↦ ?_⟩
  · have h₁ (F : Finset {y // y = x ∨ G.Adj x y}) : ∑ y ∈ F, ‖w y‖ * exp (a y) ≤ a x := by
      have := h (F.map (.subtype _)) fun y hy ↦ by
        obtain ⟨z, -, rfl⟩ := mem_map.1 hy
        exact z.2
      rwa [sum_map] at this
    have h₂ := summable_of_sum_le (fun y : {y // y = x ∨ G.Adj x y} ↦ h₀ y) h₁
    exact ⟨h₂, h₂.tsum_le_of_sum_le h₁⟩
  · refine le_trans (le_of_eq ?_) ((h₁.sum_le_tsum (F.subtype _) fun y _ ↦ h₀ y).trans h₂)
    exact (sum_subtype_of_mem (fun y ↦ ‖w y‖ * exp (a y)) hF).symm

namespace DobrushinCondition

variable [NormedField 𝕜] {w : P → 𝕜} {μ : P → ℝ}

theorem nonneg (h : DobrushinCondition G w μ) (x : P) : 0 ≤ μ x := by
  have := (by positivity : 0 ≤ ‖w x‖ * exp (∑ y ∈ (∅ : Finset P), μ y)).trans (h x ∅ (by simp))
  have : exp (-μ x) ≤ 1 := by linarith
  linarith [exp_le_one_iff.1 this]

theorem mono {w' : P → 𝕜} (h : DobrushinCondition G w μ)
    (hw : ∀ x, ‖w' x‖ ≤ ‖w x‖) : DobrushinCondition G w' μ := fun x F hF ↦
  (mul_le_mul_of_nonneg_right (hw x) (exp_pos _).le).trans (h x F hF)

open Classical in
private theorem partition_aux (h : DobrushinCondition G w μ) (Λ : Finset P) :
    polymerPartition G Λ w ≠ 0 ∧ ∀ x ∈ Λ,
      ‖polymerPartition G (Λ.erase x) w‖ ≤ exp (μ x) * ‖polymerPartition G Λ w‖ := by
  induction Λ using Finset.strongInduction with | _ Λ ih
  have h₁ {Λ' : Finset P} (hΛ' : Λ' ⊂ Λ) (A : Finset P) : ‖polymerPartition G (Λ' \ A) w‖ ≤
      exp (∑ x ∈ A, μ x) * ‖polymerPartition G Λ' w‖ := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert x A hx ihA =>
      rw [sum_insert hx, exp_add, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ihA (exp_pos _).le)
      rw [sdiff_insert]
      by_cases hxA : x ∈ Λ' \ A
      · exact (ih _ (sdiff_subset.trans_ssubset hΛ')).2 x hxA
      · rw [erase_eq_of_notMem hxA]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (h.nonneg x))
  have h₂ (x : P) (hx : x ∈ Λ) : 0 < ‖polymerPartition G (Λ.erase x) w‖ ∧
      ‖polymerPartition G (Λ.erase x) w‖ ≤ exp (μ x) * ‖polymerPartition G Λ w‖ := by
    have hlt : Λ.erase x ⊂ Λ := erase_ssubset hx
    have h₃ := polymerPartition_insert (G := G) (notMem_erase x Λ) w
    rw [insert_erase hx] at h₃
    have h₄ : {y ∈ Λ.erase x | ¬G.Adj x y} = Λ.erase x \ {y ∈ Λ.erase x | G.Adj x y} := by
      ext y; simp only [mem_filter, mem_sdiff]; tauto
    have h₅ := h₁ hlt {y ∈ Λ.erase x | G.Adj x y}
    rw [← h₄] at h₅
    have h₆ := h x {y ∈ Λ.erase x | G.Adj x y} fun y hy ↦ (mem_filter.1 hy).2
    have h₇ : ‖w x * polymerPartition G {y ∈ Λ.erase x | ¬G.Adj x y} w‖ ≤
        (1 - exp (-μ x)) * ‖polymerPartition G (Λ.erase x) w‖ := by
      rw [norm_mul]
      calc _ ≤ ‖w x‖ * _ := mul_le_mul_of_nonneg_left h₅ (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h₆ (norm_nonneg _)
    have h₈ : exp (-μ x) * ‖polymerPartition G (Λ.erase x) w‖ ≤ ‖polymerPartition G Λ w‖ := by
      have := norm_sub_le (polymerPartition G Λ w)
        (w x * polymerPartition G {y ∈ Λ.erase x | ¬G.Adj x y} w)
      rw [h₃, add_sub_cancel_right, ← h₃] at this
      linarith
    refine ⟨norm_pos_iff.2 (ih _ hlt).1, ?_⟩
    calc _ = exp (μ x) * (exp (-μ x) * ‖polymerPartition G (Λ.erase x) w‖) := by
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₈ (exp_pos _).le
  refine ⟨?_, fun x hx ↦ (h₂ x hx).2⟩
  obtain rfl | ⟨x, hx⟩ := Λ.eq_empty_or_nonempty
  · simp
  · exact norm_pos_iff.1 (pos_of_mul_pos_right ((h₂ x hx).1.trans_le (h₂ x hx).2) (exp_pos _).le)

/-- **Dobrushin's theorem.** Under Dobrushin's condition the partition functions have no zeros. -/
theorem partition_ne_zero (h : DobrushinCondition G w μ) (Λ : Finset P) :
    polymerPartition G Λ w ≠ 0 := (h.partition_aux Λ).1

open Classical in
/-- Under Dobrushin's condition, the polymers in `A` change the partition function by at most the
factor `exp (∑ x ∈ A, μ x)`, for every volume. -/
theorem norm_partition_sdiff_le (h : DobrushinCondition G w μ) (Λ A : Finset P) :
    ‖polymerPartition G (Λ \ A) w‖ ≤ exp (∑ x ∈ A, μ x) * ‖polymerPartition G Λ w‖ := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ihA =>
    rw [sum_insert hx, exp_add, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ihA (exp_pos _).le)
    rw [sdiff_insert]
    by_cases hxA : x ∈ Λ \ A
    · exact (h.partition_aux _).2 x hxA
    · rw [erase_eq_of_notMem hxA]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_exp (h.nonneg x))

end DobrushinCondition

/-- The condition of Kotecký and Preiss implies Dobrushin's condition. -/
theorem KoteckyPreissCondition.dobrushinCondition [NormedField 𝕜] {w : P → 𝕜} {a : P → ℝ}
    (h : KoteckyPreissCondition G w a) :
    DobrushinCondition G w fun x ↦ ‖w x‖ * exp (a x) := by
  classical
  intro x F hF
  have hx : x ∉ F := fun h ↦ G.irrefl (hF x h)
  have h₁ := h x (insert x F) fun y hy ↦ (mem_insert.1 hy).imp_right (hF y)
  rw [sum_insert hx] at h₁
  set m := ‖w x‖ * exp (a x) with hm
  calc ‖w x‖ * exp (∑ y ∈ F, ‖w y‖ * exp (a y)) ≤ ‖w x‖ * exp (a x - m) := by
        gcongr; linarith
    _ = m * exp (-m) := by rw [sub_eq_add_neg, exp_add, ← mul_assoc]
    _ ≤ (exp m - 1) * exp (-m) := by gcongr; linarith [add_one_le_exp m]
    _ = 1 - exp (-m) := by rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero, one_mul]

end TruthMines.Core.Probability.StatMech
