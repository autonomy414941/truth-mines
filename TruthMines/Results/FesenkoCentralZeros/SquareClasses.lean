module

public import TruthMines.Results.FesenkoCentralZeros.Statement.Sections
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Extracting distinct square classes from pairs of large primes
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {P Q : Finset ℕ} {X : ℕ}

private theorem divides_other {p : ℕ} {u v : ℤ} (hp : p.Prime)
    (hu : (p : ℤ) ∣ u) (hu' : ¬(p : ℤ)^2 ∣ u) (h : IsSquare ((u : ℚ) * v)) :
    (p : ℤ) ∣ v := by
  rw [← Int.cast_mul, Rat.isSquare_intCast_iff] at h
  obtain ⟨z, hz⟩ := h
  have pp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd : (p : ℤ) ∣ z := by
    have ht : (p : ℤ) ∣ z*z := hz ▸ dvd_mul_of_dvd_left hu v
    exact (pp.dvd_or_dvd ht).elim id id
  obtain ⟨t, rfl⟩ := hu
  obtain ⟨k, rfl⟩ := hd
  have he : t*v = p*(k*k) := by
    apply mul_left_cancel₀ pp.ne_zero
    rw [← mul_assoc, hz]
    ring
  refine (pp.dvd_or_dvd (show (p : ℤ) ∣ t*v from ⟨_, he⟩)).resolve_left fun h' ↦ hu' ?_
  rw [sq]
  exact mul_dvd_mul_left _ h'

private theorem four_primes (S : Finset ℕ) (hX : 1 ≤ X)
    (hs : ∀ p ∈ S, p.Prime ∧ X < p) {z : ℤ}
    (hz : z ≠ 0) (hz' : z.natAbs < X^5)
    (hd : ∀ p ∈ S, (p : ℤ) ∣ z) : S.card ≤ 4 := by
  have h0 := Int.natAbs_ne_zero.mpr hz
  have hsub : S ⊆ z.natAbs.primeFactors :=
    fun p hp ↦ Nat.mem_primeFactors.mpr ⟨(hs p hp).1, Int.natCast_dvd.mp (hd p hp), h0⟩
  have hprod := (prod_dvd_prod_of_subset _ _ id hsub).trans z.natAbs.prod_primeFactors_dvd
  by_contra! hn
  refine hz'.not_ge ((pow_le_pow_right₀ hX (show 5 ≤ S.card by omega)).trans ?_)
  calc
    _ = ∏ _i ∈ S, X := (prod_const X).symm
    _ ≤ ∏ p ∈ S, id p := prod_le_prod (fun p hp ↦ (hs p hp).2.le)
    _ ≤ _ := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hprod

private theorem four_pairs (hX : 1 ≤ X)
    (hs : ∀ p ∈ P ∪ Q, p.Prime ∧ X < p) (hPQ : Disjoint P Q)
    {z : ℤ} (hz : z ≠ 0) (hz' : z.natAbs < X^5)
    {T : Finset (ℕ × ℕ)} (ht : T ⊆ P ×ˢ Q)
    (hd : ∀ e ∈ T, (e.1 : ℤ) ∣ z ∧ (e.2 : ℤ) ∣ z) : T.card ≤ 4 := by
  let A := P.filter fun (p : ℕ) ↦ (p : ℤ) ∣ z
  let B := Q.filter fun (p : ℕ) ↦ (p : ℤ) ∣ z
  have hdis : Disjoint A B := hPQ.mono (filter_subset _ _) (filter_subset _ _)
  have hsub : A ∪ B ⊆ P ∪ Q := union_subset_union (filter_subset _ _) (filter_subset _ _)
  have hh := four_primes (A ∪ B) hX (fun p h ↦ hs p (hsub h)) hz hz'
    (by simp [A,B]; grind)
  rw [card_union_of_disjoint hdis] at hh
  have h : T ⊆ A ×ˢ B := by
    intro e he
    obtain ⟨hp, hq⟩ := mem_product.mp (ht he)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, (hd e he).1⟩,
      mem_filter.mpr ⟨hq, (hd e he).2⟩⟩
  refine (card_le_card h).trans ?_
  rw [card_product]
  nlinarith [Nat.mul_le_mul hh hh, sq_nonneg ((A.card : ℤ) - B.card)]

/-- Keep one radicand per square class. The two prime ranges are
disjoint, so the four available primes account for at most four pairs. -/
theorem distinct_classes (hX : 1 ≤ X)
    (hs : ∀ p ∈ P ∪ Q, p.Prime ∧ X < p) (hPQ : Disjoint P Q)
    (w : ℕ × ℕ → ℤ) (U : Finset (ℕ × ℕ)) (hu : U ⊆ P ×ˢ Q)
    (hw : ∀ e ∈ U, w e ≠ 0 ∧ (w e).natAbs < X^5 ∧
      (e.1 : ℤ) ∣ w e ∧ ¬(e.1 : ℤ)^2 ∣ w e ∧
      (e.2 : ℤ) ∣ w e ∧ ¬(e.2 : ℤ)^2 ∣ w e) :
    ∃ V ⊆ U, U.card ≤ 4 * V.card ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → ¬IsSquare ((w i : ℚ) * w j) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hem | ⟨x, hx⟩
    · exact ⟨∅, empty_subset _, by simp [hem]⟩
    let T := U.filter fun i ↦ IsSquare ((w i : ℚ) * w x)
    have ht : T ⊆ U := filter_subset _ _
    have hxt : x ∈ T := mem_filter.mpr ⟨hx, w x, rfl⟩
    have hcard : T.card ≤ 4 := by
      refine four_pairs hX hs hPQ (hw x hx).1 (hw x hx).2.1 (ht.trans hu) ?_
      intro e he
      obtain ⟨_, _, h1,h2,h3,h4⟩ := hw e (ht he)
      obtain ⟨hp,hq⟩ := mem_product.mp (hu (ht he))
      have ha := (mem_filter.mp he).2
      exact ⟨divides_other (hs _ (mem_union_left _ hp)).1 h1 h2 ha,
        divides_other (hs _ (mem_union_right _ hq)).1 h3 h4 ha⟩
    obtain ⟨V,hVU,hV,hpair⟩ := ih _ (sdiff_ssubset ht ⟨x,hxt⟩)
      (sdiff_subset.trans hu) (fun i hi ↦ hw i (mem_sdiff.mp hi).1)
    have hn : x ∉ V := fun h ↦ (mem_sdiff.mp (hVU h)).2 hxt
    have hdiff (j) (hj : j ∈ V) : ¬IsSquare ((w j : ℚ) * w x) :=
      fun h ↦ (mem_sdiff.mp (hVU hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hVU hj)).1, h⟩)
    refine ⟨insert x V, insert_subset hx (hVU.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hn]
      have := card_sdiff_add_card_eq_card ht
      omega
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi'
      · have h := (mem_insert.mp hj).resolve_left (Ne.symm hij)
        rw [mul_comm]
        exact hdiff j h
      rcases mem_insert.mp hj with rfl | hj'
      · exact hdiff i hi'
      · exact hpair i hi' j hj' hij

end TruthMines.Results.FesenkoCentralZeros
