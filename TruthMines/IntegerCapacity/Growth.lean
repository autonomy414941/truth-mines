import TruthMines.IntegerCapacity.Block

noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.FractionLattices TruthMines.ShannonCapacitySevenCycle
namespace TruthMines.IntegerCapacity


/-- Number of coordinates after recursively replacing each short side a
by sides a+k−1 and ka, stopping when every side is at least m. -/
def dimension (k m a : ℕ) : ℕ :=
  if 2 ≤ k ∧ 0 < a ∧ a < m then
    dimension k m (a + (k-1)) + dimension k m (k*a)
  else 1
termination_by m - a
decreasing_by
  · omega
  · have h : 2*a ≤ k*a := Nat.mul_le_mul_right _ (by omega)
    omega

variable {k m a p q d : ℕ}

theorem dimension_pos (k m a : ℕ) : 0 < dimension k m a := by
  induction a using (dimension.induct k m) with
  | case1 a h ih _ =>
    rw [dimension, ite_eq_left h]
    omega
  | case2 a h => rw [dimension, ite_eq_right h]; exact Nat.one_pos

theorem construct (hk : 2 ≤ k) (hq : 0 < q)
    (h : (k*m+1)*q ≤ p*m) (ha : 0 < a) :
    Nonempty (Block k a p q (dimension k m a)) := by
  have hp : k*q < p := by
    by_contra! h'
    have hh := Nat.mul_le_mul_right m h'
    nlinarith
  induction a using (dimension.induct k m) with
  | case1 a hs ih ih' =>
    rw [dimension, ite_eq_left hs]
    obtain ⟨A⟩ := ih (by omega)
    obtain ⟨B⟩ := ih' (Nat.mul_pos (by omega) ha)
    exact ⟨combine hk ha A B⟩
  | case2 a hs =>
    rw [dimension, ite_eq_right hs]
    have hm : m ≤ a := by omega
    have ht := Nat.mul_le_mul_right (a-m) hp.le
    have he : a = m + (a-m) := (Nat.add_sub_of_le hm).symm
    exact ⟨singleBlock hk (by omega) hq (by rw [he]; nlinarith only [h, ht])⟩

private def word (B : Block k 1 p q d) : Option (Fin k × B.I) → Fin d → Fin p
  | none => B.extra
  | some (x, i) => B.code (x.val + 1) i

private theorem mem_base (x : Fin k) : x.val + 1 ∈ Icc 1 (k*1) := by
  rw [mem_Icc, mul_one]
  omega

private theorem exposed_base (x : Fin k) : Exposed k 1 (x.val + 1) := by
  rw [Exposed, mul_one]
  by_cases h : x.val + 1 = k
  · exact Or.inr h
  · exact Or.inl (short_step (by omega) (by omega))

private theorem separated (B : Block k 1 p q d) :
    ∀ x y, x ≠ y → WordSeparated (fractionGraph p q) (word B x) (word B y) := by
  rintro (_ | ⟨x, i⟩) (_ | ⟨y, j⟩) h
  · contradiction
  · exact (B.exposed _ (mem_base y) (exposed_base y) j).symm
  · exact B.exposed _ (mem_base x) (exposed_base x) i
  · by_cases he : x = y
    · subst y
      exact B.within _ (mem_base x) i j (fun hij => h (by rw [hij]))
    · apply B.across _ (mem_base x) _ (mem_base y) _ i j
      rcases lt_or_gt_of_ne he with h' | h'
      · exact Or.inl (short_step (by omega) (by omega))
      · exact Or.inr (short_step (by omega) (by omega))

/-- A k-ary extension of the construction for complements of odd cycles. -/
theorem code (hk : 2 ≤ k) (hq : 0 < q) (h : (k*m+1)*q ≤ p*m) :
    ∃ S : Finset (Fin (dimension k m 1) → Fin p),
      S.card = k ^ dimension k m 1 + 1 ∧
      (strongPower (fractionGraph p q) (dimension k m 1)).IsIndepSet (S : Set _) := by
  obtain ⟨B⟩ := construct hk hq h Nat.one_pos
  have hi : Function.Injective (word B) := by
    intro x y he
    by_contra hn
    exact (separated B x y hn).ne he
  refine ⟨univ.image (word B), ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, B.card]
  · apply isIndepSet_strongPower_of_pairwise_separated
    intro x hx y hy hn
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hy
    exact separated B u v (fun he => hn (by rw [he]))

/-- Fraction-graph capacity is strictly above every integer strictly
below the parameter, including every odd k at least three. -/
theorem strict_growth (hk : 2 ≤ k) (hq : 0 < q) (h : k*q < p) :
    (k : ℝ) < shannonCapacity (fractionGraph p q) := by
  have hh : (k*q+1)*q ≤ p*q := Nat.mul_le_mul_right _ h
  obtain ⟨S, he, hi⟩ := code hk hq hh
  have hr : k ^ dimension k q 1 < 1 ^ dimension k q 1 * (k ^ dimension k q 1 + 1) := by
    simp
  simpa using shannonCapacity_gt_of_indepSet _ (dimension_pos k q 1) hi he.ge Nat.one_pos hr

end TruthMines.IntegerCapacity
