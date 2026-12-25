module

public import TruthMines.Results.SevenQuadratics.Rational

/-! A bounded number of samples for each reduced residue in one offset interval. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

def multiplicity (M : ℕ) := (1 + M) * 2 * 2

variable {M X q J : ℕ} [NeZero M] [NeZero X]
  {S : Finset (Sample M X)} {r : Sample M X → ℕ}

lemma arc_numerator (n : ℕ) (h : ∀ k ∈ S, Arc k q J n) : #S ≤ (1+M)*2 := by
  rw [← Fintype.card_bool]
  apply count_all (fun k : Sample M X ↦ decide (0 ≤ offset k q n))
  intro b U hU hsign
  have hi : Set.InjOn (fun k : Sample M X ↦ (k.val:ℤ)) U :=
    fun k _ l _ he ↦ ZMod.val_injective _ ((Nat.cast_injective (R := ℤ)) he)
  rw [← card_image_of_injOn hi]
  have hc := residue_count (q := 1) (j := 1) (D := M)
    (s := U.image fun k ↦ (k.val:ℤ)) (fun _ _ _ _ ↦ Subsingleton.elim _ _) (by
      intro x hx y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      have ak := h k (hU hk)
      have al := h l (hU hl)
      have he : 0 ≤ offset k q n ↔ 0 ≤ offset l q n :=
        decide_eq_decide.mp ((hsign k hk).trans (hsign l hl).symm)
      rw [Nat.cast_one,one_mul]
      apply le_of_mul_le_mul_left _ (show (0:ℤ) < q by exact_mod_cast ak.pos)
      have hid : (q:ℤ) * (k.val - (l.val:ℤ)) = offset k q n - offset l q n := by
        unfold offset
        ring
      rw [hid]
      by_cases hp : 0 ≤ offset k q n
      · have hk' := ak.hi
        have hl' := al.lo
        rw [abs_of_nonneg hp] at hk'
        rw [abs_of_nonneg (he.mp hp)] at hl'
        linarith
      · have hk' := ak.lo
        have hl' := al.hi
        rw [abs_of_neg (lt_of_not_ge hp)] at hk'
        rw [abs_of_neg (lt_of_not_ge (mt he.mpr hp))] at hl'
        linarith)
  simpa only [one_mul] using hc

lemma arc_fiber [NeZero q] (ha : ∀ k ∈ S, Arc k q J (r k))
    (v : ZMod q) (he : ∀ k ∈ S, (r k : ZMod q) = v) :
    #S ≤ multiplicity M := by
  let T := (Icc (0:ℤ) q).filter fun n : ℤ ↦ (n:ZMod q) = v
  have ht : #T ≤ 2 := by
    have hc := residue_count (q := q) (j := 1) (D := q) (s := T)
      (fun _ hx _ hy ↦ (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by
        intro x hx y hy
        have := mem_Icc.mp (mem_filter.mp hx).1
        have := mem_Icc.mp (mem_filter.mp hy).1
        rw [Nat.cast_one,one_mul]
        omega)
    rw [mul_one, ← mul_two] at hc
    exact Nat.le_of_mul_le_mul_left hc (NeZero.pos _)
  refine le_trans ?_ (Nat.mul_le_mul_left ((1+M)*2) ht)
  apply count (fun k ↦ (r k:ℤ))
  · intro k hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by positivity,by exact_mod_cast (ha k hk).num⟩,
      by rw [Int.cast_natCast,he k hk]⟩
  intro n hn U hU heq
  apply arc_numerator (q := q) (J := J) n.toNat
  intro k hk
  rw [← heq k hk,Int.toNat_natCast]
  exact ha k (hU hk)

lemma arc_count [NeZero q] (ha : ∀ k ∈ S, Arc k q J (r k)) :
    #S ≤ multiplicity M * q := by
  rw [← ZMod.card q]
  exact count_all (fun k ↦ (r k : ZMod q))
    fun v _ hU he ↦ arc_fiber (fun k hk ↦ ha k (hU hk)) v he

end TruthMines.Results.SevenQuadratics
