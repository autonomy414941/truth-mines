module

public import TruthMines.Results.PrimeProgressionUnion.Reciprocals

/-!
# A moment estimate for the intersections at a common point
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.PrimeProgressionUnion


theorem flip_count {α β : Type*} (A : Finset α) (B : Finset β) (R : α → β → Prop)
    [∀ x y, Decidable (R x y)] :
    (∑ x ∈ A, #{y ∈ B | R x y}) = ∑ y ∈ B, #{x ∈ A | R x y} := by
  simp only [card_filter]
  rw [sum_comm]

private theorem fiber_bound {α : Type*} {S : Finset α} {I : Finset ℤ}
    (f : α → ℤ) (hf : ∀ a ∈ S, f a ∈ I) :
    #S ^ 2 ≤ #I * #{z ∈ S ×ˢ S | f z.1 = f z.2} := by
  let D := {z ∈ S ×ˢ S | f z.1 = f z.2}
  have e : #D = ∑ t ∈ I, #{x ∈ S | f x = t} ^ 2 := by
    have hm : Set.MapsTo (fun z => f z.1) (D : Set (α × α)) I :=
      fun z hz => hf _ (mem_product.mp (mem_filter.mp hz).1).1
    rw [card_eq_sum_card_fiberwise hm]
    apply sum_congr rfl
    intro t _
    rw [sq, ← card_product, ← filter_product]
    congr 1
    ext z
    simp only [D, mem_filter]
    grind
  have hm : Set.MapsTo f (S : Set α) I := fun _ h => hf _ h
  change #S ^ 2 ≤ #I * #D
  rw [e, card_eq_sum_card_fiberwise hm]
  simpa only [Nat.cast_id, pow_one] using
    pow_sum_le_card_mul_sum_pow (s := I) (f := fun t => #{x ∈ S | f x = t})
      (fun _ _ => Nat.zero_le _) 1

private def pairs (E : Finset (Finset ℕ)) (j : ℕ → ℤ) :=
  {z ∈ E ×ˢ E | ∑ q ∈ z.1, j q = ∑ q ∈ z.2, j q}

private theorem short_sums {T : Finset ℕ} {k D : ℕ} {j : ℕ → ℤ}
    (hj : ∀ q ∈ T, (j q).natAbs ≤ D) :
    (#T - k) ^ (2*k) ≤ (k.factorial ^ 2 * (2*k*D+1)) * #(pairs (T.powersetCard k) j) := by
  let L : ℤ := ↑(k*D)
  have hc : #(Icc (-L) L) = 2*k*D+1 := by rw [Int.card_Icc, mul_assoc 2 k D]; unfold L; omega
  have h := fiber_bound (S := T.powersetCard k) (I := Icc (-L) L)
    (fun s => ∑ q ∈ s, j q) (by
      intro s hs
      obtain ⟨hst, hsk⟩ := mem_powersetCard.mp hs
      have b : (∑ q ∈ s, j q).natAbs ≤ k*D :=
        (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul s _ D
          (fun q hq => hj _ (hst hq))).trans (by rw [hsk, smul_eq_mul]))
      rw [mem_Icc]
      unfold L
      omega)
  rw [hc, card_powersetCard] at h
  have h' := Nat.pow_sub_le_descFactorial (#T) k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h'
  rw [show 2*k = k*2 by omega, pow_mul, mul_comm k 2, mul_assoc (k.factorial ^ 2)]
  calc
    _ ≤ (k.factorial * (#T).choose k)^2 := Nat.pow_le_pow_left
      ((Nat.pow_le_pow_left (by omega : #T - k ≤ #T + 1 - k) k).trans h') 2
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h

private theorem total_pairs {B A : Finset ℕ} {T : ℕ → Finset ℕ} {P k : ℕ}
    (hP : 1 < P) (hk : 2*k ≤ P)
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ p)
    (hB : ∀ q ∈ B, q.Prime ∧ q ≤ P^2)
    (hT : ∀ p ∈ A, T p ⊆ B)
    (j : ℕ → ℕ → ℤ)
    (hj : ∀ p ∈ A, ∃ b : ℤ, ¬ (p : ℤ) ∣ b ∧
      ∀ q ∈ T p, (p : ℤ) ∣ b - j p q * q) :
    ∑ p ∈ A, #(pairs ((T p).powersetCard k) (j p)) ≤
      #B ^ k * ((4*k+1) * #B ^ k + #A) := by
  let E := B.powersetCard k
  let C (p : ℕ) := pairs ((T p).powersetCard k) (j p)
  have sub : ∀ p ∈ A, C p ⊆ E ×ˢ E := by
    intro p hp z hz
    obtain ⟨hu, hv⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨powersetCard_mono (hT p hp) hu, powersetCard_mono (hT p hp) hv⟩
  have bound (u : Finset ℕ) (hu : u ∈ E) (v : Finset ℕ) (hv : v ∈ E) :
      #{p ∈ A | (u,v) ∈ C p} ≤ (4*k+1) + if u = v then #A else 0 := by
    by_cases h : u = v
    · rw [ite_eq_left h]
      exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
    rw [ite_eq_right h, add_zero]
    obtain ⟨hub,huc⟩ := mem_powersetCard.mp hu
    obtain ⟨hvb,hvc⟩ := mem_powersetCard.mp hv
    apply few_collisions hP hk (fun q hq => hB _ (union_subset hub hvb hq)) huc hvc h
    intro p hp
    obtain ⟨ha, he⟩ := mem_filter.mp hp
    obtain ⟨b,hb,hb'⟩ := hj _ ha
    obtain ⟨hm,hs⟩ := mem_filter.mp he
    obtain ⟨hl,hr⟩ := mem_product.mp hm
    exact ⟨(hA p ha).1, (hA p ha).2, b, j p, hb,
      fun q hq => hb' q (union_subset (mem_powersetCard.mp hl).1 (mem_powersetCard.mp hr).1 hq), hs⟩
  have es : #E ≤ #B ^ k := by
    unfold E
    rw [card_powersetCard]
    exact Nat.choose_le_pow _ _
  calc
    _ = ∑ p ∈ A, #{z ∈ E ×ˢ E | z ∈ C p} := by
      refine sum_congr rfl fun p hp => ?_
      have : {z ∈ E ×ˢ E | z ∈ C p} = C p := by
        ext z
        exact mem_filter.trans (and_iff_right_of_imp fun h => sub p hp h)
      rw [this]
    _ = ∑ u ∈ E, ∑ v ∈ E, #{p ∈ A | (u,v) ∈ C p} := by
      rw [flip_count A (E ×ˢ E) (fun p z => z ∈ C p), sum_product]
    _ ≤ ∑ _u ∈ E, ((4*k+1) * #E + #A) := by
      refine sum_le_sum fun u hu => (sum_le_sum (bound u hu)).trans ?_
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hu, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; gcongr


/-- The factor 1041 bounds the length of the interval of possible sums
in units of K when each offset has magnitude at most 20 K. -/
def momentConstant : ℕ := (26 : ℕ).factorial ^ 2 * 1041 * 106

/-- Count offset collisions in two ways. The cutoff at 26 lets us pass
from subsets back to a power of the degree without small-degree errors. -/
theorem moment_bound {B A : Finset ℕ} {T : ℕ → Finset ℕ} {P K : ℕ}
    (hP : 52 ≤ P) (hK : 1 ≤ K)
    (hA : ∀ p ∈ A, p.Prime ∧ P ≤ p)
    (hB : ∀ q ∈ B, q.Prime ∧ q ≤ P^2)
    (hT : ∀ p ∈ A, T p ⊆ B)
    (j : ℕ → ℕ → ℤ)
    (hj : ∀ p ∈ A, ∃ b : ℤ, ¬ (p : ℤ) ∣ b ∧
      ∀ q ∈ T p, (p : ℤ) ∣ b - j p q * q)
    (hD : ∀ p ∈ A, ∀ q ∈ T p, (j p q).natAbs ≤ 20 * K)
    (ht : #A ≤ #B ^ 26)
    (hl : #B ^ 2 * K ≤ ∑ p ∈ A, (#(T p) - 26)) :
    #B ^ 52 * K ^ 51 ≤ momentConstant * #A ^ 51 := by
  let c := fun p => #(pairs ((T p).powersetCard 26) (j p))
  have hc : ∑ p ∈ A, c p ≤ 106 * #B ^ 52 := by
    refine (total_pairs (k := 26) (by omega) hP hA hB hT j hj).trans ?_
    calc
      _ ≤ #B ^ 26 * ((4*26+1) * #B ^ 26 + #B ^ 26) := by gcongr
      _ = _ := by ring
  have hm : (∑ p ∈ A, (#(T p) - 26))^52 ≤ #A ^ 51 * ∑ p ∈ A, (#(T p) - 26)^52 := by
    exact pow_sum_le_card_mul_sum_pow (f := fun p => #(T p) - 26) (fun _ _ => Nat.zero_le _) 51
  have hsum : ∑ p ∈ A, (#(T p) - 26)^52 ≤
      ((26 : ℕ).factorial ^ 2 * (1041*K)) * (106 * #B ^ 52) := by
    calc
      _ ≤ ∑ p ∈ A, ((26 : ℕ).factorial ^ 2 * (1041*K)) * c p := by
        refine sum_le_sum fun p hp => (short_sums (k := 26) (hD p hp)).trans ?_
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ hc
  by_cases hb : #B = 0
  · simp [hb]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < #B ^ 52 * K by positivity)
  calc
    _ = (#B ^ 2 * K)^52 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hl 52
    _ ≤ _ := hm
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
    _ = _ := by unfold momentConstant; ring

end TruthMines.Results.PrimeProgressionUnion
