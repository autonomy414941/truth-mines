module

public import TruthMines.Results.SquarefreeBoxes.Split

/-! # Summing the cluster estimate over the possible congruence classes -/

@[expose] public section

open Finset Polynomial
noncomputable section
namespace SquarefreeBoxes

lemma count_by {α β : Type} [Nonempty β] (s : Finset α) (t : Finset β)
    (w : ℝ) (cost : β → ℝ) (R : α → β → Prop)
    (hs : ∀ i ∈ s, ∃ j ∈ t, R i j)
    (ht : ∀ j ∈ t, ∀ u ⊆ s, (∀ i ∈ u, R i j) → w * #u ≤ cost j) :
    w * #s ≤ ∑ j ∈ t, cost j := by
  classical
  choose! f hf hr using hs
  have hm : Set.MapsTo f s t := fun i hi => hf i hi
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro j hj
  apply ht j hj _ (filter_subset _ _)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact he ▸ hr i hi

variable {τ : Type} {p : Poly τ} {t : τ → ℕ} {H Z ε C : ℝ}

theorem ClassBound.modulus (h : ClassBound p t H ε C)
    (hZ : 0 < Z) (hZH : Z ≤ H) {b : ℕ} (hb : 0 < b)
    {r : ℤ[X]} (hr : ∀ (b n : ℕ), (b : ℤ)^2 ∣ (fibre p t).eval (n : ℤ) →
      b ∣ TruthMines.Core.NumberTheory.PowerFree.value r n)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ H)
    (hc : ∀ i ∈ s, Candidate (fibre p t) Z b i) :
    Z * #s ≤ TruthMines.Core.NumberTheory.PowerFree.rho r b * (C * H ^ (1 + ε)) := by
  let f := r
  let u := (range b).filter (fun i => b ∣ TruthMines.Core.NumberTheory.PowerFree.value f i)
  have he : TruthMines.Core.NumberTheory.PowerFree.rho r b * (C * H ^ (1 + ε)) =
      ∑ _j ∈ u, C * H ^ (1 + ε) := by
    rw [TruthMines.Core.NumberTheory.PowerFree.rho_eq_card, sum_const, nsmul_eq_mul]
  rw [he]
  refine count_by s u Z (fun _ => C * H ^ (1 + ε)) (fun i j => i ≡ j [MOD b]) ?_ ?_
  · intro i hi
    have hh := Nat.mod_modEq i b
    exact ⟨i%b, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hb),
      (TruthMines.Core.NumberTheory.PowerFree.same_residue f hh).mpr (hr _ _ (hc i hi).1)⟩, hh.symm⟩
  · intro j _ r hr heq
    refine h b Z hb hZ hZH r (fun i hi => hs i (hr hi)) ?_
      (fun hbZ i hi => (hc i (hr hi)).2 hbZ)
    intro a ha b' hb'
    exact ((heq b' hb').trans (heq a ha).symm).dvd

def sfDivisors (n : ℕ) := n.divisors.filter Squarefree

lemma mem_sfDivisors {b n : ℕ} (hn : 0 < n) :
    b ∈ sfDivisors n ↔ b ∣ n ∧ Squarefree b := by
  simp [sfDivisors, Nat.mem_divisors, hn.ne']

theorem ClassBound.total (h : ClassBound p t H ε C) (hC : 0 < C) (hZ : 0 < Z)
    (hZH : Z ≤ H) {D : ℤ} (hne : D ≠ 0) (hd : Resultant (fibre p t) D)
    {B : ℕ} (hB : Reduction (fibre p t) B)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i ∧ (i : ℝ) ≤ H) (hl : ∀ i ∈ s, Large (fibre p t) Z i) :
    Z * #s ≤ (∑ b ∈ sfDivisors D.natAbs, (B : ℝ) ^ #b.primeFactors) * (C * H ^ (1 + ε)) := by
  obtain ⟨f,ha,hf⟩ := hB
  have hz := Int.natAbs_pos.mpr hne
  rw [sum_mul]
  refine count_by s (sfDivisors D.natAbs) Z (fun b => (B : ℝ) ^ #b.primeFactors * (C * H ^ (1 + ε)))
    (fun i b => Candidate (fibre p t) Z b i) ?_ ?_
  · intro i hi
    obtain ⟨b,hb,hb',hc⟩ := (hl i hi).candidate hd
    exact ⟨b, (mem_sfDivisors hz).mpr ⟨hb,hb'⟩, hc⟩
  · intro b hb r hr hc
    have hsf := ((mem_sfDivisors hz).mp hb).2
    have hh := hZ.trans_le hZH
    refine (h.modulus hZ hZH (Nat.pos_of_ne_zero hsf.ne_zero) hf r
      (fun i hi => hs i (hr hi)) hc).trans ?_
    exact mul_le_mul_of_nonneg_right (rho_bound ha hsf) (by positivity)

end SquarefreeBoxes
