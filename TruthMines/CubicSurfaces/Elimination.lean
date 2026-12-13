import TruthMines.CubicSurfaces.Relations

/-! # A bounded integral equation from a linear dependence -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

def coeffBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, h => 1+h+coeffBound k (1+h+h)

/-- Eliminate a pivot without dividing. The number of rows is unrestricted. -/
theorem small_relation {ι α : Type} (k : ℕ) {s : Finset ι} (hs : #s ≤ k)
    {X h : ℕ} (hX : 2 ≤ X) (hx : #s ≤ X)
    (t : Finset α) (M : α → ι → ℤ)
    (hM : ∀ a ∈ t, ∀ i ∈ s, (M a i).natAbs ≤ X^h)
    (g : ι → ℚ) (hg : ∃ i ∈ s, g i ≠ 0)
    (he : ∀ a ∈ t, ∑ i ∈ s, g i * (M a i : ℚ) = 0) :
    ∃ f : ι → ℤ, (∃ i ∈ s, f i ≠ 0) ∧
      (∀ i ∈ s, (f i).natAbs ≤ X ^ coeffBound k h) ∧
      ∀ a ∈ t, ∑ i ∈ s, f i * M a i = 0 := by
  induction k generalizing h s M g with
  | zero =>
    obtain ⟨i,hi,_⟩ := hg
    have := card_pos.mpr ⟨i,hi⟩
    omega
  | succ k ih =>
    obtain ⟨i,hi,gi⟩ := hg
    have hpos : 0 < X := by omega
    by_cases hz : ∀ a ∈ t, M a i = 0
    · refine ⟨fun j => if i = j then 1 else 0, ⟨i,hi,by simp⟩, ?_, ?_⟩
      · intro j _
        have := Nat.one_le_pow (coeffBound (k+1) h) X hpos
        by_cases e : i = j <;> simp [e,this]
      · intro a ha
        simp [ite_mul, hi, hz a ha]
    push Not at hz
    obtain ⟨b,hb,hbi⟩ := hz
    let u := s.erase i
    have hu : #u ≤ k := by unfold u; rw [card_erase_of_mem hi]; omega
    have hx' : #u ≤ X := (card_le_card (erase_subset i s)).trans hx
    let N (a : α) (j : ι) := M b i * M a j - M a i * M b j
    have hN (a) (ha : a ∈ t) (j) (hj : j ∈ u) : (N a j).natAbs ≤ X^(1+h+h) := by
      have hjs := (mem_erase.mp hj).2
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      refine (Nat.add_le_add (Nat.mul_le_mul (hM b hb i hi) (hM a ha j hjs))
        (Nat.mul_le_mul (hM a ha i hi) (hM b hb j hjs))).trans ?_
      rw [add_assoc, pow_add, pow_one, pow_add, ← two_mul]
      exact Nat.mul_le_mul_right _ hX
    have en (a) (ha : a ∈ t) : ∑ j ∈ u, g j * (N a j : ℚ) = 0 := by
      have e : ∑ j ∈ s, g j * (N a j : ℚ) = 0 := by
        calc
          _ = (M b i : ℚ) * (∑ j ∈ s, g j * (M a j : ℚ)) -
                (M a i : ℚ) * (∑ j ∈ s, g j * (M b j : ℚ)) := by
            rw [mul_sum,mul_sum,← sum_sub_distrib]
            refine sum_congr rfl fun j _ => ?_
            simp [N]; ring
          _ = 0 := by rw [he a ha, he b hb]; ring
      rw [← add_sum_erase _ _ hi] at e
      simpa only [show N a i = 0 by dsimp [N]; ring,Int.cast_zero,mul_zero,zero_add] using e
    have gn : ∃ j ∈ u, g j ≠ 0 := by
      by_contra! h0
      have e := he b hb
      rw [← add_sum_erase _ _ hi, sum_eq_zero (fun j hj => by rw [h0 j hj,zero_mul]),
        add_zero] at e
      exact (mul_ne_zero gi (Int.cast_ne_zero.mpr hbi)) e
    obtain ⟨f,⟨j,hj,hfj⟩,hf,ef⟩ := ih hu hx' N hN g gn en
    let z := ∑ m ∈ u, f m * M b m
    let v (m : ι) := if i = m then -z else M b i * f m
    have hv (m) (hm : m ∈ u) : v m = M b i * f m :=
      ite_eq_right (Ne.symm (mem_erase.mp hm).1)
    refine ⟨v,⟨j,(mem_erase.mp hj).2,by rw [hv j hj]; exact mul_ne_zero hbi hfj⟩,?_,?_⟩
    · intro m hm
      rw [coeffBound, pow_add,pow_add X 1,pow_one,mul_assoc]
      by_cases e : i = m
      · subst m
        rw [show v i = -z by simp [v],Int.natAbs_neg]
        refine (Int.natAbs_sum_le _ _).trans ?_
        apply le_trans (b := ∑ _ ∈ u, X^h * X^coeffBound k (1+h+h))
        · refine sum_le_sum fun r hr => ?_
          rw [Int.natAbs_mul,mul_comm]
          exact Nat.mul_le_mul (hM b hb r (mem_erase.mp hr).2) (hf r hr)
        simpa using Nat.mul_le_mul_right (X^h * X^coeffBound k (1+h+h)) hx'
      · have he' : m ∈ u := mem_erase.mpr ⟨Ne.symm e,hm⟩
        rw [hv m he',Int.natAbs_mul]
        exact (Nat.mul_le_mul (hM b hb i hi) (hf m he')).trans (Nat.le_mul_of_pos_left _ hpos)
    · intro a ha
      rw [← add_sum_erase _ _ hi,show v i = -z by simp [v]]
      refine Eq.trans ?_ (ef a ha)
      rw [neg_mul,neg_add_eq_sub]
      unfold z
      rw [sum_mul,← sum_sub_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [hv m hm]
      dsimp [N]
      ring

end CubicSurfaces
