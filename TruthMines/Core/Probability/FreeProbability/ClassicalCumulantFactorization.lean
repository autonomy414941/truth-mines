module

public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulants

/-!
# Classical cumulants vanish across an independent partition

Möbius inversion on the full native finite partition lattice gives the
ordinary mixed-cumulant vanishing criterion. The moment functional
need not be positive; normalization on the empty product and exact
factorization of submoments suffice.
-/

@[expose] public section

noncomputable section
open Finset IncidenceAlgebra
open scoped BigOperators

namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [DecidableEq α] {s : Finset α}

private theorem mobius_meet_zero (P : Finpartition s) (hP : P ≠ ⊤)
    (f : Finpartition s → ℂ) (hf : ∀ Q, f (Q ⊓ P) = f Q) :
    (∑ Q : Finpartition s, mu ℂ Q ⊤ * f Q) = 0 := by
  classical
  let a : IncidenceAlgebra ℂ (Finpartition s) :=
    ⟨fun x y => if x ≤ y then f y else 0, fun _ _ h => ite_eq_right h⟩
  let b : IncidenceAlgebra ℂ (Finpartition s) := a * mu ℂ
  have hb : b * zeta ℂ = a := by
    simp [b,mul_assoc,mu_mul_zeta]
  let g : Finpartition s → ℂ := fun R => b ⊥ R
  have hg (Q : Finpartition s) :
      f Q = ∑ R : Finpartition s, if R ≤ Q then g R else 0 := by
    calc
      _ = a ⊥ Q := by simp [a]
      _ = (b * zeta ℂ : IncidenceAlgebra ℂ (Finpartition s)) ⊥ Q := by rw [hb]
      _ = ∑ R ∈ Iic Q, g R := by
        rw [mul_apply,Icc_bot]
        apply sum_congr rfl
        intro R hR
        rw [zeta_of_le (mem_Iic.mp hR),mul_one]
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext R
        simp
  calc
    _ = ∑ Q : Finpartition s, mu ℂ Q ⊤ * f (Q ⊓ P) :=
      sum_congr rfl (fun Q _ => congrArg (mu ℂ Q ⊤ * ·) (hf Q).symm)
    _ = ∑ R : Finpartition s, ∑ Q : Finpartition s,
        mu ℂ Q ⊤ * (if R ≤ Q ⊓ P then g R else 0) := by
      simp_rw [hg,mul_sum]
      exact sum_comm
    _ = 0 := by
      apply sum_eq_zero
      intro R _
      by_cases hRP : R ≤ P
      · have hn : R ≠ ⊤ := fun hr => hP (top_le_iff.mp (hr ▸ hRP))
        calc
          _ = (∑ Q : Finpartition s, if R ≤ Q then mu ℂ Q ⊤ else 0) * g R := by
            rw [sum_mul]
            apply sum_congr rfl
            intro Q _
            by_cases hRQ : R ≤ Q <;> simp [le_inf_iff,hRP,hRQ]
          _ = 0 := by rw [mobius_sum_above_top]; simp [hn]
      · simp [le_inf_iff,hRP]

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The moment product on the common refinement is the product of the
moments on all pairwise intersections, with empty blocks discarded. -/
private theorem classicalMomentPart_inf (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1)
    (x : α → A) (P Q : Finpartition s) :
    classicalMomentPart φ x (Q ⊓ P) =
      ∏ B ∈ Q.parts, ∏ C ∈ P.parts, φ (∏ i ∈ B ∩ C,x i) := by
  classical
  let Z := (Q.parts ×ˢ P.parts).filter fun p => p.1 ∩ p.2 ≠ ∅
  have hz : (Q ⊓ P).parts = Z.image (fun p => p.1 ∩ p.2) := by
    rw [Finpartition.parts_inf]
    ext T
    simp only [Z,mem_erase,mem_image,mem_filter,Finset.bot_eq_empty]
    constructor
    · rintro ⟨hne,p,hp,rfl⟩
      exact ⟨p,⟨hp,hne⟩,rfl⟩
    · rintro ⟨p,⟨hp,hne⟩,rfl⟩
      exact ⟨hne,p,hp,rfl⟩
  have hZ : Set.InjOn (fun p : Finset α × Finset α => p.1 ∩ p.2) Z := by
    intro p hp q hq he
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hp'.2
    have he' : p.1 ∩ p.2 = q.1 ∩ q.2 := he
    have hi' : i ∈ q.1 ∩ q.2 := by rw [← he']; exact hi
    have hp'' := mem_product.mp hp'.1
    have hq'' := mem_product.mp hq'.1
    apply Prod.ext
    · exact (Q.part_eq_of_mem hp''.1 (mem_inter.mp hi).1).symm.trans
        (Q.part_eq_of_mem hq''.1 (mem_inter.mp hi').1)
    · exact (P.part_eq_of_mem hp''.2 (mem_inter.mp hi).2).symm.trans
        (P.part_eq_of_mem hq''.2 (mem_inter.mp hi').2)
  rw [classicalMomentPart,hz,prod_image hZ,← prod_product']
  apply prod_subset (filter_subset _ _)
  intro p hp hn
  have he : p.1 ∩ p.2 = ∅ := by
    simpa [Z,hp] using hn
  simp [he,hφ]

/-- A nontrivial partition across which every submoment factors kills
the full joint classical cumulant. -/
theorem classicalCumulant_eq_zero_of_partition_factor
    (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (x : α → A)
    (P : Finpartition s) (hP : P ≠ ⊤)
    (hFactor : ∀ B ⊆ s, φ (∏ i ∈ B,x i) =
      ∏ C ∈ P.parts, φ (∏ i ∈ B ∩ C,x i)) :
    classicalCumulant φ x s = 0 := by
  unfold classicalCumulant
  apply mobius_meet_zero P hP
  intro Q
  rw [classicalMomentPart_inf φ hφ]
  unfold classicalMomentPart
  exact prod_congr rfl fun B hB => (hFactor B (Q.le hB)).symm


/-- A disjoint nonempty bipartition with factorizing mixed submoments
gives a zero mixed cumulant on the union. -/
theorem classicalCumulant_eq_zero_of_bipartition
    (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1 = 1) (x : α → A)
    (S T : Finset α) (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T)
    (hFactor : ∀ B ⊆ S ∪ T, φ (∏ i ∈ B,x i) =
      φ (∏ i ∈ B ∩ S,x i) * φ (∏ i ∈ B ∩ T,x i)) :
    classicalCumulant φ x (S ∪ T) = 0 := by
  classical
  have hST : S ≠ T := by
    intro h
    subst T
    exact hS.ne_empty (disjoint_self.mp hd)
  let P : Finpartition (S ∪ T) :=
    { parts := {S,T}
      supIndep := by
        rw [supIndep_iff_pairwiseDisjoint]
        intro B hB C hC hBC
        simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at hB hC
        rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
        · exact (hBC rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hBC rfl).elim
      sup_parts := by simp
      bot_notMem := by simp [hS.ne_empty.symm,hT.ne_empty.symm] }
  have hP : P ≠ ⊤ := by
    intro he
    have hcard : P.parts.card = 2 := by simp [P,hST]
    have hle : P.parts.card ≤ 1 := by
      rw [he]
      exact (card_le_card (Finpartition.parts_top_subset _)).trans_eq (card_singleton _)
    omega
  apply classicalCumulant_eq_zero_of_partition_factor φ hφ x P hP
  intro B hB
  rw [hFactor B hB]
  change _ = ∏ C ∈ ({S,T} : Finset (Finset α)), _
  rw [Finset.prod_insert (by simpa using hST),Finset.prod_singleton]

end TruthMines.Core.Probability.FreeProbability
