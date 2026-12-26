module

public import TruthMines.Results.CliqueFreeFractional.Sampling

/-!
# Clique survival under independent sampling in disjoint groups
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

/-- Marginals and upper bounds on joint retention of cliques. -/
structure Thin (G : SimpleGraph V) (S : Finset V) (p : ℝ) (L : Law (Inside S)) : Prop where
  single : ∀ x ∈ S, L.E (hit x) = p
  clique : ∀ A ⊆ S, G.IsClique A → L.E (allIn A) ≤ p^#A

namespace Law

variable {A : Finset V}

theorem vanish (L : Law (Independent G U)) (ha : G.IsClique A) (big : 1 < #A) :
    L.E (allIn A) = 0 := by
  refine Eq.trans (L.congr (g := fun _ => 0) ?_) (L.const _)
  intro I hI
  refine ite_eq_right (fun hs => big.not_ge (card_le_one.mpr ?_))
  intro i hi j hj
  by_contra ne
  exact G.isIndepSet_iff.mp hI.2 (hs hi) (hs hj) ne (ha hi hj ne)

theorem clique_le (L : Law (Independent G U)) (hp : 0 ≤ p)
    (eq : ∀ x ∈ U, L.E (hit x) = p)
    (sub : A ⊆ U) (ha : G.IsClique A) : L.E (allIn A) ≤ p^#A := by
  rcases lt_trichotomy #A 1 with h | h | h
  · have emp := card_eq_zero.mp (show #A = 0 by omega)
    simp [emp, allIn_empty, L.const]
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h
    simpa [allIn_one] using (eq x (singleton_subset_iff.mp sub)).le
  rw [L.vanish ha h]
  exact pow_nonneg hp _

/-- Independent samples on U and its complement in S. -/
def join (sub : U ⊆ S) (L : Law (Independent G U)) (M : Law (Inside (S \ U))) :
    Law (Inside S) where
  E f := L.E fun I => M.E fun J => f (I ∪ J)
  const _ := by simp only [Law.const]
  add _ _ := by simp only [Law.add]
  mul _ _ := by simp only [Law.mul]
  mono h := L.mono fun I hi => M.mono fun J hj =>
    h _ (union_subset (hi.1.trans sub) (Subset.trans hj sdiff_subset))

private theorem union_test {I J : Finset V} (hI : I ⊆ U) (hJ : J ⊆ S \ U) :
    allIn A (I ∪ J) = allIn (A ∩ U) I * allIn (A \ U) J := by
  have he : A ⊆ I ∪ J ↔ A ∩ U ⊆ I ∧ A \ U ⊆ J := by
    constructor
    · intro h
      constructor
      · intro a ha
        obtain ⟨ha,hu⟩ := mem_inter.mp ha
        exact (mem_union.mp (h ha)).resolve_right fun hj => (mem_sdiff.mp (hJ hj)).2 hu
      intro a ha
      obtain ⟨ha,hu⟩ := mem_sdiff.mp ha
      exact (mem_union.mp (h ha)).resolve_left fun hi => hu (hI hi)
    rintro ⟨hi,hj⟩ a ha
    by_cases hu : a ∈ U
    · exact mem_union_left _ (hi (mem_inter.mpr ⟨ha,hu⟩))
    exact mem_union_right _ (hj (mem_sdiff.mpr ⟨ha,hu⟩))
  by_cases a : A ∩ U ⊆ I <;> by_cases b : A \ U ⊆ J <;> simp [allIn, he, a, b]

theorem join_all (sub : U ⊆ S) (L : Law (Independent G U)) (M : Law (Inside (S \ U)))
    (A : Finset V) :
    (join sub L M).E (allIn A) = L.E (allIn (A ∩ U)) * M.E (allIn (A \ U)) := by
  refine Eq.trans (L.congr (g := fun I => allIn (A ∩ U) I * M.E (allIn (A \ U))) ?_)
    (L.right _ _)
  intro I hI
  refine Eq.trans (M.congr ?_) (M.mul _ _)
  intro J hJ
  exact union_test hI.1 hJ

theorem join_thin (sub : U ⊆ S) {L : Law (Independent G U)} {M : Law (Inside (S \ U))}
    (hp : 0 ≤ p) (eq : ∀ x ∈ U, L.E (hit x) = p) (thin : Thin G (S \ U) p M) :
    Thin G S p (join sub L M) := by
  constructor
  · intro x hx
    rw [← allIn_one, join_all]
    by_cases h : x ∈ U
    · have a : {x} ∩ U = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr h)
      have b : {x} \ U = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr h)
      rw [a,b,allIn_one,eq x h,allIn_empty,M.const,mul_one]
    have a : {x} ∩ U = ∅ := by ext; simp; grind
    have b : {x} \ U = {x} := by ext; simp; grind
    rw [a,b,allIn_one,thin.single x (mem_sdiff.mpr ⟨hx,h⟩),allIn_empty,L.const,one_mul]
  intro A hA clique
  have hs : A \ U ⊆ S \ U := sdiff_subset_sdiff hA Subset.rfl
  rw [join_all, ← card_inter_add_card_sdiff A U, pow_add]
  exact mul_le_mul
    (L.clique_le hp eq inter_subset_right
      (clique.subset (coe_subset.mpr inter_subset_left)))
    (thin.clique _ hs (clique.subset (coe_subset.mpr sdiff_subset)))
    (M.all_nn _) (pow_nonneg hp _)

end Law

end TruthMines.Results.CliqueFreeFractional
