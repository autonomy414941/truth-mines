module

public import TruthMines.Results.FractionLattices.Cycles
public import TruthMines.Results.IntegerCapacity.Letter

/-! Each block supplies the same number of copies of every positive letter,
with one reserved word for zero. -/

@[expose] public noncomputable section

open Finset SimpleGraph
open scoped Classical
open TruthMines.Results.FractionLattices TruthMines.Core.Combinatorics
namespace TruthMines.Results.IntegerCapacity

structure Block (k a p q d : ℕ) where
  I : Type
  [finite : Fintype I]
  card : k * Fintype.card I = k ^ d
  code : ℕ → I → Fin d → Fin p
  extra : Fin d → Fin p
  within : ∀ x ∈ Icc 1 (k*a), ∀ i j : I, i ≠ j →
    WordSeparated (fractionGraph p q) (code x i) (code x j)
  across : ∀ x ∈ Icc 1 (k*a), ∀ y ∈ Icc 1 (k*a), Apart k x y → ∀ i j : I,
    WordSeparated (fractionGraph p q) (code x i) (code y j)
  exposed : ∀ x ∈ Icc 1 (k*a), Exposed k a x → ∀ i : I,
    WordSeparated (fractionGraph p q) (code x i) extra

attribute [instance] Block.finite

variable {k a p q d e : ℕ}

theorem separate_one {x y : Fin p} (hq : 0 < q) (h : ¬ Near q x y) :
    WordSeparated (fractionGraph p q) (fun _ : Fin 1 => x) (fun _ => y) :=
  ⟨0, fun he => h (by rw [show x = y from he]; exact Near.refl hq y), fun he => h he.2⟩

def singleBlock (hk : 2 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (h : (k*a+1)*q ≤ p*a) : Block k a p q 1 where
  I := Unit
  card := by simp
  code x _ _ := letter hp k a x
  extra _ := letter hp k a 0
  within _ _ i j hne := (hne (Subsingleton.elim i j)).elim
  across x hx y hy hxy _ _ := by
    rcases hxy with hxy | hxy
    · exact (separate_one hq (letter_far hk hp h (mem_Icc.mp hy).2 (Or.inl hxy))).symm
    · exact separate_one hq (letter_far hk hp h (mem_Icc.mp hx).2 (Or.inl hxy))
  exposed x hx he _ :=
    separate_one hq (letter_far hk hp h (mem_Icc.mp hx).2
      (he.imp_right fun h' => ⟨rfl, h'⟩))

/-- Composition implements the k-fold expansion on each nonzero letter. -/
def combine (hk : 2 ≤ k) (ha : 0 < a) (A : Block k (a + (k-1)) p q d)
    (B : Block k (k*a) p q e) : Block k a p q (d+e) where
  I := Fin k × A.I × B.I
  card := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, pow_add, ← A.card, ← B.card]
    ring
  code x i := concatWords (A.code (left k x i.1) i.2.1) (B.code (right k x i.1) i.2.2)
  extra := concatWords A.extra B.extra
  within x hx := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩ hne
    by_cases hij : i = j
    · subst j
      by_cases hw : u = w
      · subst w
        exact wordSeparated_concatWords_right _ _ (B.within _ (right_range hx i.isLt) v z
          (by intro hv; subst z; contradiction))
      · exact wordSeparated_concatWords_left _ _ (A.within _ (left_range hx i.isLt) u w hw)
    · apply wordSeparated_concatWords_right
      exact B.across _ (right_range hx i.isLt) _ (right_range hx j.isLt)
        (copies (mem_Icc.mp hx).1 i.isLt j.isLt (fun h => hij (Fin.ext h))) v z
  across x hx y hy h := by
    rintro ⟨i,u,v⟩ ⟨j,w,z⟩
    rcases expand_apart hk h (mem_Icc.mp hx).1 (mem_Icc.mp hy).1 i.isLt j.isLt with he | he
    · exact wordSeparated_concatWords_left _ _ (A.across _ (left_range hx i.isLt) _
        (left_range hy j.isLt) he u w)
    · exact wordSeparated_concatWords_right _ _ (B.across _ (right_range hx i.isLt) _
        (right_range hy j.isLt) he v z)
  exposed x hx h := by
    rintro ⟨i,u,v⟩
    rcases expand_exposed hk ha h i.isLt with he | he
    · exact wordSeparated_concatWords_left _ _ (A.exposed _ (left_range hx i.isLt) he u)
    · exact wordSeparated_concatWords_right _ _ (B.exposed _ (right_range hx i.isLt) he v)

end TruthMines.Results.IntegerCapacity
