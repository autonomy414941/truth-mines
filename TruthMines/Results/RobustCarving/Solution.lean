module

public import TruthMines.Results.RobustCarving.Statement
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace TruthMines.Results.RobustCarving

open Finset
open scoped Classical

section Trees

variable {V E I : Type} {P Q : Finset V → Prop} {C : Finset V}

private theorem rootAllowed (h : Admits P C) : P C := by
  cases h with
  | small _ _ hp => exact hp
  | join _ _ _ _ _ hp => exact hp

private theorem replaceAllowed (h : Admits P C)
    (hq : ∀ S, S ⊆ C → P S → Q S) : Admits Q C := by
  induction h with
  | small S hs hp => exact .small _ hs (hq S (Subset.rfl) hp)
  | join S T hst _ _ hp hS hT =>
    exact .join _ _ hst (hS fun U hu => hq U (hu.trans subset_union_left))
      (hT fun U hu => hq U (hu.trans subset_union_right)) (hq _ (Subset.rfl) hp)

private theorem paste {x y : E → V} {F : Finset E} {K : ℕ} {A : I → Finset V}
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (ha : ∀ i, Admits (fun S => boundary x y F S ≤ K) (A i))
    (hn : ∀ i, ∀ e ∈ F, x e ∈ A i ↔ y e ∈ A i) (J : Finset I) :
    Admits (fun S => boundary x y F S ≤ K) (J.biUnion A) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact .small _ (by simp) (by simp [boundary])
  | @insert i J hi ih =>
    rw [biUnion_insert]
    apply Admits.join _ _ _ (ha i) ih
    · have he (e) (hf : e ∈ F) : x e ∈ A i ∪ J.biUnion A ↔ y e ∈ A i ∪ J.biUnion A := by
        simp only [mem_union, mem_biUnion, hn _ e hf]
      rw [boundary, filter_eq_empty_iff.mpr (show ∀ e ∈ F,
        ¬¬ (x e ∈ A i ∪ J.biUnion A ↔ y e ∈ A i ∪ J.biUnion A) from
          fun e h => not_not.mpr (he e h))]
      simp
    · exact (disjoint_biUnion_right _ _ _).mpr fun j hj => hd i j (by rintro rfl; contradiction)

public theorem deletion : Claim.deletion := by
  intro V E I _ _ _ x y K D B C P hD hB hd hc hP
  let inc (v : V) := univ.filter fun e => x e = v ∨ y e = v
  let bad (i : I) := wide x y K (P i)
  let cut (i : I) := univ.filter fun e => ¬(x e ∈ C i ↔ y e ∈ C i)
  let drop (i : I) := if bad i then (C i).biUnion inc else cut i
  let F := univ \ univ.biUnion drop
  have good (i : I) (h : ¬bad i) (S) (hs : P i S) : boundary x y univ S ≤ K := by
    by_contra! hw
    exact h ⟨S, hs, hw⟩
  have safe (i : I) (e : E) (he : e ∈ F) : e ∉ drop i := fun h =>
    (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
  have miss (i : I) (h : bad i) (e : E) (he : e ∈ F) :
      x e ∉ C i ∧ y e ∉ C i := by
    have hn := safe i e he
    simp only [drop, h, ↓reduceIte, mem_biUnion, inc, mem_filter, mem_univ, true_and] at hn
    exact ⟨fun hx => hn ⟨_, hx, Or.inl rfl⟩, fun hy => hn ⟨_, hy, Or.inr rfl⟩⟩
  have agree (i : I) (e : E) (he : e ∈ F) : x e ∈ C i ↔ y e ∈ C i := by
    by_cases h : bad i
    · exact iff_of_false (miss i h e he).1 (miss i h e he).2
    · by_contra hne
      apply safe i e he
      simp [drop, h, cut, hne]
  refine ⟨F, ?_, ?_⟩
  · have hp (i) : Admits (fun S => boundary x y F S ≤ K) (C i) := by
      apply replaceAllowed (hP i)
      intro S hs hS
      by_cases h : bad i
      · have hz : (F.filter fun e => ¬(x e ∈ S ↔ y e ∈ S)) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro e he
          exact not_not.mpr (iff_of_false (notMem_mono hs (miss i h e he).1)
            (notMem_mono hs (miss i h e he).2))
        simp [boundary, hz]
      · exact (card_le_card (filter_subset_filter _ (subset_univ F))).trans (good i h S hS)
    simpa only [hc] using paste hd hp agree univ
  · have cap (i : I) : (drop i).card ≤ K + if bad i then B * D else 0 := by
      unfold drop
      by_cases h : bad i
      · simp only [h, ↓reduceIte]
        exact (card_biUnion_le_card_mul _ _ D (fun v _ => hD v)).trans
          ((Nat.mul_le_mul_right _ (hB i)).trans (Nat.le_add_left _ _))
      · simpa only [h, ↓reduceIte, add_zero, cut, boundary] using good i h (C i) (rootAllowed (hP i))
    have hs : univ \ F ⊆ univ.biUnion drop := by simp [F]
    refine (card_le_card hs).trans (card_biUnion_le.trans
      ((sum_le_sum (fun i _ => cap i)).trans ?_))
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
      smul_eq_mul, smul_eq_mul]

end Trees

public theorem clusters : Claim.clusters := by
  intro I _ N a k hN hs hsum hm
  let low := univ.filter (fun i => (N i).card ≤ 2)
  let big := univ.filter (fun i => k < 2 * a i)
  have count : Fintype.card I ≤ 2 * low.card := by
    have hl : (∑ _i : I, (3 : ℕ)) ≤
        ∑ i, ((N i).card + if (N i).card ≤ 2 then 2 else 0) := by
      refine sum_le_sum (fun i _ => ?_)
      have hi := hN i
      split <;> omega
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
      smul_eq_mul, smul_eq_mul] at hl
    unfold low
    omega
  have hl : low ⊆ big ∪ big.biUnion N := by
    intro i hi
    by_cases h : i ∈ big
    · exact mem_union_left _ h
    have ha : 2 * a i ≤ k := by simpa [big] using h
    have hpos := (hN i).1
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    have he := hm i j hj (Nat.add_le_add (mem_filter.mp hi).2 (hN j).2)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j, mem_filter.mpr ⟨mem_univ _, by omega⟩, hs i j hj⟩)
  have hsize : Fintype.card I ≤ 8 * big.card := by
    have hv := (card_le_card hl).trans (card_union_le _ _)
    have h := card_biUnion_le_card_mul big N 3 (fun i _ => (hN i).2)
    omega
  have hw : k * big.card ≤ 2 * ∑ i, a i := by
    rw [show k * big.card = ∑ _i ∈ big, k by rw [sum_const, smul_eq_mul, mul_comm], mul_sum]
    exact (sum_le_sum fun i hi => ((mem_filter.mp hi).2 : k < 2 * a i).le).trans
      (sum_le_sum_of_subset (subset_univ _))
  calc
    _ ≤ k * (8 * big.card) := Nat.mul_le_mul_left _ hsize
    _ = 8 * (k * big.card) := by ring
    _ ≤ _ := by omega

public theorem saving : Claim.saving := by
  intro I _ _ a L c n ha h
  have hp : 0 < n := by unfold n; positivity
  have he (i : I) : 2 * L i ≤ 2 + (1/n)^2 - 2 * (1/n) * a i := by
    linarith only [sq_nonneg (L i - 1), h i]
  have hh := sum_le_sum (s := univ) fun i _ => he i
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hh
  have hc := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * (1/n))
  have hn : n * ((1/n)^2) = 1/n := by field_simp
  change 2 * (∑ i, L i) ≤ n * _ - _ at hh
  rw [mul_add, hn] at hh
  linarith only [hh, hc, show 1/(2*n) = (1/n)/2 by ring]

section Order

variable {n : ℕ}

private def start (π : Equiv.Perm (Fin n)) (k : ℕ) :=
  ((univ.filter fun i : Fin n => i.val < k).image π)

private theorem nextStart (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    start π (k+1) = insert (π ⟨k, hk⟩) (start π k) := by
  have h : (univ.filter fun i : Fin n => i.val < k+1) =
      insert (⟨k,hk⟩ : Fin n) (univ.filter fun i : Fin n => i.val < k) := by
    ext j
    simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
    omega
  rw [start, h, image_insert]
  rfl

private theorem concave (f : Finset (Fin n) → ℝ)
    (hf : ∀ (S : Finset (Fin n)) (i j : Fin n), i ≠ j →
        f S + f (insert i (insert j S)) ≤ f (insert i S) + f (insert j S))
    (k : ℕ) (hk : k+1 < n) :
    firstSum f (k+2) - firstSum f (k+1) ≤ firstSum f (k+1) - firstSum f k := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := ⟨k+1, hk⟩
  let τ := Equiv.swap i j
  have hs (π : Equiv.Perm (Fin n)) : start (π * τ) k = start π k := by
    apply image_congr
    intro x hx
    have h := (mem_filter.mp hx).2
    have hi : x ≠ i := by simp only [i, Ne, Fin.ext_iff]; omega
    have hj : x ≠ j := by simp only [j, Ne, Fin.ext_iff]; omega
    simp [τ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hm (π : Equiv.Perm (Fin n)) :
      f (start π k) + f (start π (k+2)) ≤
      f (start (π * τ) (k+1)) + f (start π (k+1)) := by
    rw [nextStart π hk, nextStart π (show k < n by omega),
      nextStart (π * τ) (show k < n by omega), hs]
    have hτ : (π * τ) i = π j := by simp [τ]
    change f (start π k) + f (insert (π j) (insert (π i) (start π k))) ≤
      f (insert ((π * τ) i) (start π k)) + f (insert (π i) (start π k))
    rw [hτ]
    exact hf _ _ _ (π.injective.ne (by simp [i, j]))
  have h := sum_le_sum (s := univ) fun π _ => hm π
  have he : (∑ π, f (start (π * τ) (k+1))) = ∑ π, f (start π (k+1)) :=
    Fintype.sum_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)
  rw [sum_add_distrib, sum_add_distrib, he] at h
  change firstSum f k + firstSum f (k+2) ≤
    firstSum f (k+1) + firstSum f (k+1) at h
  linarith

public theorem ordering : Claim.ordering := by
  intro n f g hf hg
  let a (i : ℕ) := firstSum f (i+1) - firstSum f i
  have ha (i j : ℕ) (hj : j < n) (h : i ≤ j) : a j ≤ a i := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (concave f hf j hj).trans (ih (by omega))
  have hh : MonovaryOn g a (↑(range n) : Set ℕ) := by
    intro i hi j hj h
    have h1 : i < n := mem_range.mp hi
    have h2 : j < n := mem_range.mp hj
    exact hg h2 h1 (by by_contra! hne; exact h.not_ge (ha _ _ h2 hne.le))
  have hv := hh.sum_mul_sum_le_card_mul_sum
  have hs : (∑ i ∈ range n, a i) = firstSum f n - firstSum f 0 := by
    exact sum_range_sub _ _
  have he : firstSum f n = Fintype.card (Equiv.Perm (Fin n)) * f univ := by
    simp [firstSum]
  have hz : firstSum f 0 = Fintype.card (Equiv.Perm (Fin n)) * f ∅ := by
    simp [firstSum]
  rw [hs, he, hz, ← mul_sub, card_range] at hv
  exact hv

end Order

end TruthMines.Results.RobustCarving
