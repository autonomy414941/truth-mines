module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.PartitionFunction
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Ursell

/-!
# The recursion for the cluster coefficients

Consider a polymer system with incompatibility graph `G`. A family `s` of polymers, in which a
polymer may occur more than once, has the incompatibility graph `incompatibilityGraph G s` on its
index set: `i` and `j` are adjacent if `s i` and `s j` are equal or adjacent in `G`. Let `u n` be
the sum over all sequences `s` of `n` polymers in a finite set `Λ` of the Ursell function of this
graph times the weights (`clusterSum`), and let `z n` be the `n`-th derivative at `t = 0` of the
partition function with the weights `t w`.

`iteratedDeriv_succ_polymerPartition`: `z (n + 1) = ∑ k ≤ n, (n choose k) u (k + 1) z (n - k)`. So
the numbers `u n` are the derivatives at `0` of the logarithm of the partition function.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Finset

variable {P ι κ : Type*} (G : SimpleGraph P)

/-- The incompatibility graph of a family of polymers: two different indices are adjacent if their
polymers are equal or adjacent in `G`. -/
def incompatibilityGraph (s : ι → P) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (s i = s j ∨ G.Adj (s i) (s j))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun h ↦ h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {G}

theorem incompatibilityGraph_comap (s : ι → P) {f : κ → ι} (hf : f.Injective) :
    (incompatibilityGraph G s).comap f = incompatibilityGraph G (s ∘ f) := by
  ext i j
  simp [incompatibilityGraph, hf.ne_iff]

theorem incompatibilityGraph_eq_bot_iff (s : ι → P) :
    incompatibilityGraph G s = ⊥ ↔ s.Injective ∧ G.IsIndepSet (Set.range s) := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  constructor
  · intro h
    refine ⟨fun i j hij ↦ by_contra fun hne ↦ h i j ⟨hne, .inl hij⟩, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
    exact h i j ⟨fun h ↦ hne (h ▸ rfl), .inr hadj⟩
  · rintro ⟨h₁, h₂⟩ i j ⟨hne, h | h⟩
    · exact hne (h₁ h)
    · exact h₂ ⟨i, rfl⟩ ⟨j, rfl⟩ (h₁.ne hne) h

variable (G)

/-- The sum over all families of polymers in `Λ` with index set `ι` of the Ursell function of the
incompatibility graph times the weights. -/
noncomputable def clusterSum [Fintype ι] [DecidableEq ι] (Λ : Finset P) (w : P → ℂ) : ℂ :=
  ∑ s ∈ Fintype.piFinset fun _ : ι ↦ Λ, (ursell (incompatibilityGraph G s) : ℂ) * ∏ i, w (s i)

open Classical in
/-- The sum over all families of pairwise compatible polymers in `Λ` with index set `ι` of the
weights. -/
private noncomputable def compatibleSum (ι : Type*) [Fintype ι] [DecidableEq ι] (Λ : Finset P)
    (w : P → ℂ) : ℂ :=
  ∑ s ∈ Fintype.piFinset fun _ : ι ↦ Λ,
    (if incompatibilityGraph G s = ⊥ then 1 else 0) * ∏ i, w (s i)

variable {G} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Λ : Finset P} {w : P → ℂ}

private theorem sum_piFinset_congr (e : κ ≃ ι) (F : (κ → P) → ℂ) :
    ∑ s ∈ Fintype.piFinset fun _ : ι ↦ Λ, F (s ∘ e) =
      ∑ s ∈ Fintype.piFinset fun _ : κ ↦ Λ, F s := by
  refine sum_equiv (e.symm.arrowCongr (.refl P)) (fun s ↦ ?_) fun s _ ↦ rfl
  simp only [Fintype.mem_piFinset]
  exact ⟨fun h i ↦ h _, fun h i ↦ by simpa using h (e.symm i)⟩

private theorem clusterSum_congr (e : κ ≃ ι) :
    clusterSum (ι := ι) G Λ w = clusterSum (ι := κ) G Λ w := by
  rw [clusterSum, clusterSum, ← sum_piFinset_congr e]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← incompatibilityGraph_comap s e.injective, ursell_congr]
  congr 1
  exact (e.prod_comp fun i ↦ w (s i)).symm

private theorem compatibleSum_congr (e : κ ≃ ι) :
    compatibleSum G ι Λ w = compatibleSum G κ Λ w := by
  rw [compatibleSum, compatibleSum, ← sum_piFinset_congr e]
  refine sum_congr rfl fun s _ ↦ ?_
  have h : incompatibilityGraph G (s ∘ e) = ⊥ ↔ incompatibilityGraph G s = ⊥ := by
    rw [incompatibilityGraph_eq_bot_iff, incompatibilityGraph_eq_bot_iff, e.injective_comp,
      e.surjective.range_comp]
  exact congrArg₂ (· * ·) (by congr 1; exact propext h.symm) (e.prod_comp fun i ↦ w (s i)).symm

/-- Decomposition of a family of polymers by the component of the index `v`. -/
private theorem compatibleSum_eq_sum (v : ι) : compatibleSum G ι Λ w =
    ∑ S : Finset ι with v ∈ S,
      clusterSum (ι := {i // i ∈ S}) G Λ w * compatibleSum G {i // i ∉ S} Λ w := by
  classical
  have h₁ (s : ι → P) : (if incompatibilityGraph G s = ⊥ then 1 else 0 : ℂ) =
      ∑ S : Finset ι with v ∈ S,
        (ursell (incompatibilityGraph G fun i : {i // i ∈ S} ↦ s i) : ℂ) *
          (if incompatibilityGraph G (fun i : {i // i ∉ S} ↦ s i) = ⊥ then 1 else 0) := by
    have := congrArg (Int.cast : ℤ → ℂ) (sum_ursell_mul_eq (incompatibilityGraph G s) v)
    push_cast at this
    rw [← this]
    refine sum_congr (by congr!) fun S _ ↦ ?_
    rw [incompatibilityGraph_comap s Subtype.val_injective,
      incompatibilityGraph_comap s Subtype.val_injective]
    rfl
  simp only [compatibleSum, h₁, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [clusterSum, sum_mul_sum, ← sum_product']
  refine sum_equiv (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ P) (fun s ↦ ?_) fun s _ ↦ ?_
  · simp only [Fintype.mem_piFinset, mem_product, Equiv.piEquivPiSubtypeProd_apply]
    exact ⟨fun h ↦ ⟨fun i ↦ h i, fun i ↦ h i⟩, fun h i ↦ by
      by_cases hi : i ∈ S
      exacts [h.1 ⟨i, hi⟩, h.2 ⟨i, hi⟩]⟩
  · simp only [Equiv.piEquivPiSubtypeProd_apply]
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun i ↦ w (s i), mul_mul_mul_comm]
    congr!

/-- **The recursion for the cluster coefficients**, in terms of sums over sequences. -/
private theorem compatibleSum_succ (n : ℕ) : compatibleSum G (Fin (n + 1)) Λ w =
    ∑ k ∈ range (n + 1), n.choose k * clusterSum (ι := Fin (k + 1)) G Λ w *
      compatibleSum G (Fin (n - k)) Λ w := by
  classical
  rw [compatibleSum_eq_sum 0]
  have h₁ (S : Finset (Fin (n + 1))) :
      clusterSum (ι := {i // i ∈ S}) G Λ w * compatibleSum G {i // i ∉ S} Λ w =
        clusterSum (ι := Fin #S) G Λ w * compatibleSum G (Fin (n + 1 - #S)) Λ w := by
    congr 1
    · exact clusterSum_congr (S.equivFin).symm
    · refine compatibleSum_congr (Fintype.equivFinOfCardEq ?_).symm
      simp [Fintype.card_subtype_compl]
  have h₂ : ({S | 0 ∈ S} : Finset (Finset (Fin (n + 1)))) =
      (univ.erase 0).powerset.image (insert 0) := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    refine ⟨fun h ↦ ⟨S.erase 0, erase_subset_erase _ (subset_univ S), insert_erase h⟩, ?_⟩
    rintro ⟨T, -, rfl⟩
    exact mem_insert_self 0 T
  have h₃ {T : Finset (Fin (n + 1))} (hT : T ∈ (univ.erase 0).powerset) : 0 ∉ T := fun h ↦
    notMem_erase 0 univ (mem_powerset.1 hT h)
  rw [sum_congr rfl fun S _ ↦ h₁ S, h₂, sum_image fun T hT T' hT' h ↦ by
    rw [← erase_insert (h₃ hT), h, erase_insert (h₃ hT')]]
  rw [sum_congr rfl fun T hT ↦ by rw [card_insert_of_notMem (h₃ hT)]]
  refine (sum_powerset_apply_card (fun m ↦ clusterSum (ι := Fin (m + 1)) G Λ w *
    compatibleSum G (Fin (n + 1 - (m + 1))) Λ w)).trans ?_
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, Nat.add_sub_add_right, mul_assoc]

/-- The derivatives at `0` of the partition function with the weights `t w`. -/
private theorem iteratedDeriv_eq_compatibleSum (n : ℕ) :
    iteratedDeriv n (fun t : ℂ ↦ polymerPartition G Λ fun x ↦ t * w x) 0 =
      compatibleSum G (Fin n) Λ w := by
  classical
  have h₁ (t : ℂ) : polymerPartition G Λ (fun x ↦ t * w x) =
      ∑ I ∈ Λ.powerset with G.IsIndepSet ((I : Finset P) : Set P), (∏ x ∈ I, w x) * t ^ #I := by
    refine sum_congr rfl fun I _ ↦ ?_
    rw [prod_mul_distrib, prod_const, mul_comm]
  simp only [h₁]
  rw [iteratedDeriv_fun_sum fun I _ ↦ by fun_prop]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  -- group the sequences by their sets of polymers
  have h₂ : compatibleSum G (Fin n) Λ w =
      ∑ s ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ) with incompatibilityGraph G s = ⊥,
        ∏ i, w (s i) := by
    rw [compatibleSum, sum_filter]
    exact sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  rw [h₂, ← sum_fiberwise_of_maps_to
    (t := {I ∈ Λ.powerset | G.IsIndepSet ((I : Finset P) : Set P)}) (g := fun s ↦ univ.image s)]
  · refine sum_congr rfl fun I hI ↦ ?_
    obtain ⟨hIΛ, hI⟩ := mem_filter.1 hI
    have hIΛ := mem_powerset.1 hIΛ
    have h₃ {s : Fin n → P} (hs : s.Injective) (hsI : univ.image s = I) :
        ∏ i, w (s i) = ∏ x ∈ I, w x := by
      rw [← hsI, prod_image fun i _ j _ h ↦ hs h]
    have h₄ : ({s ∈ {s ∈ Fintype.piFinset (fun _ : Fin n ↦ Λ) | incompatibilityGraph G s = ⊥} |
        univ.image s = I} : Finset (Fin n → P)) =
        (univ : Finset {s : Fin n → I // s.Bijective}).image fun s i ↦ (s.1 i : P) := by
      ext s
      simp only [mem_filter, Fintype.mem_piFinset, incompatibilityGraph_eq_bot_iff, mem_image,
        mem_univ, true_and, Subtype.exists]
      constructor
      · rintro ⟨⟨-, h₅, -⟩, h₆⟩
        have h₇ (i : Fin n) : s i ∈ I := h₆ ▸ mem_image_of_mem s (mem_univ i)
        refine ⟨fun i ↦ ⟨s i, h₇ i⟩, ⟨fun i j h ↦ h₅ (congrArg Subtype.val h), ?_⟩, rfl⟩
        rintro ⟨x, hx⟩
        obtain ⟨i, -, rfl⟩ := mem_image.1 (h₆ ▸ hx)
        exact ⟨i, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        have h₅ : (univ.image fun i ↦ (s i : P)) = I := by
          ext x
          simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (s i).2, fun hx ↦
            (hs.2 ⟨x, hx⟩).imp fun i hi ↦ congrArg Subtype.val hi⟩
        refine ⟨⟨fun i ↦ hIΛ (s i).2, Subtype.val_injective.comp hs.1, ?_⟩, h₅⟩
        have : Set.range (fun i ↦ (s i : P)) = I := by
          simpa using congrArg (fun J : Finset P ↦ (J : Set P)) h₅
        rwa [this]
    rw [sum_congr rfl fun s hs ↦ h₃ ((incompatibilityGraph_eq_bot_iff s).1
      (mem_filter.1 (mem_filter.1 hs).1).2).1 (mem_filter.1 hs).2, sum_const, h₄,
      card_image_of_injective _ fun s t h ↦ Subtype.ext (funext fun i ↦
        Subtype.ext (congrFun h i)), card_univ, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Fintype.card_congr (Equiv.bijectiveEquiv (α := Fin n) (β := I))]
    split_ifs with hn
    · rw [Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hn])).symm, Fintype.card_fin, hn]
    · have : IsEmpty (Fin n ≃ I) := ⟨fun e ↦ hn (by simpa using Fintype.card_congr e)⟩
      simp
  · intro s hs
    obtain ⟨hs, h⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨mem_powerset.2 (image_subset_iff.2 fun i _ ↦
      Fintype.mem_piFinset.1 hs i), ?_⟩
    simpa using ((incompatibilityGraph_eq_bot_iff s).1 h).2

/-- **The recursion for the cluster coefficients.** The sums `clusterSum` over sequences of `n`
polymers are the derivatives at `0` of the logarithm of the partition function with the weights
`t w`. -/
theorem iteratedDeriv_succ_polymerPartition (G : SimpleGraph P) (Λ : Finset P) (w : P → ℂ) (n : ℕ) :
    iteratedDeriv (n + 1) (fun t : ℂ ↦ polymerPartition G Λ fun x ↦ t * w x) 0 =
      ∑ k ∈ range (n + 1), n.choose k * clusterSum (ι := Fin (k + 1)) G Λ w *
        iteratedDeriv (n - k) (fun t : ℂ ↦ polymerPartition G Λ fun x ↦ t * w x) 0 := by
  simp only [iteratedDeriv_eq_compatibleSum, compatibleSum_succ]

end TruthMines.Core.Probability.StatMech
