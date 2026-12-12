module

public import TruthMines.GeneralizedSidon.BlockCounts
public import TruthMines.GeneralizedSidon.BoseChowla

/-!
# Interleaving a modular Sidon set

This is the classical interleaving argument of Cilleruelo, Ruzsa and
Trujillo. An ordered count for the template bounds the **unordered**
count after interleaving, even on the diagonal.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.GeneralizedSidon
open Finset

/-- At most `g` representations, counting each unordered pair once. -/
def IsBTwo (g : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s : ℕ, ((S ×ˢ S).filter fun z => z.1 ≤ z.2 ∧ z.1 + z.2 = s).card ≤ g

/-- The ordered convention used by Martin and O'Bryant allows twice
the budget. A diagonal pair occurs in both parts of the union. -/
theorem IsBTwo.ordered {g : ℕ} {S : Finset ℕ} (h : IsBTwo g S) (s : ℕ) :
    reps S S s ≤ 2 * g := by
  let P := (S ×ˢ S).filter fun z => z.1 ≤ z.2 ∧ z.1 + z.2 = s
  have hp : P.card ≤ g := h s
  have hs : ((S ×ˢ S).filter fun z => z.1 + z.2 = s) ⊆ P ∪ P.image Prod.swap := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hmem,he⟩ := mem_filter.mp hxy
    rcases le_total x y with hle | hle
    · exact mem_union_left _ (mem_filter.mpr ⟨hmem,hle,he⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨(y,x), ?_, rfl⟩)
      exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hmem).symm, hle,
        (Nat.add_comm y x).trans he⟩
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hp (card_image_le.trans hp)))

def interleave (m : ℕ) (A D : Finset ℕ) : Finset ℕ :=
  (A ×ˢ D).image fun z => m * z.1 + z.2 + 1

theorem interleave_size {m w : ℕ} {A D : Finset ℕ}
    (hm : 0 < m) (ha : ∀ a ∈ A, a < w) (hd : ∀ i ∈ D, i < m) :
    (interleave m A D).card = A.card * D.card ∧
    ∀ x ∈ interleave m A D, 1 ≤ x ∧ x ≤ w * m := by
  unfold interleave
  constructor
  · rw [card_image_iff.mpr, card_product]
    rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj he
    change m*a + i + 1 = m*b + j + 1 at he
    have hij : i ≡ j [MOD m] := by
      have h : m*a + i ≡ m*b + j [MOD m] := Nat.add_right_cancel he ▸ Nat.ModEq.refl _
      rwa [Nat.modulus_mul_add_modEq_iff, Nat.modEq_modulus_mul_add_iff] at h
    have eq := hij.eq_of_lt_of_lt (hd i (mem_product.mp hai).2) (hd j (mem_product.mp hbj).2)
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm (show m*a = m*b by omega)) eq
  · intro x hx
    obtain ⟨⟨a,i⟩, hai, rfl⟩ := mem_image.mp hx
    obtain ⟨ha', hi⟩ := mem_product.mp hai
    have h := Nat.mul_le_mul_left m (ha a ha')
    rw [Nat.mul_succ, Nat.mul_comm m w] at h
    have := hd i hi
    change 1 ≤ m*a+i+1 ∧ m*a+i+1 ≤ w*m
    omega

/-- The two lower digits in a sum are known up to permutation, so the
upper digits have a single prescribed sum. Even when the lower digits
coincide, sorting gives a surjection from the ordered template pairs. -/
theorem interleave_bound {A D : Finset ℕ} {m g : ℕ} (hm : 0 < m)
    (ha : ∀ s, reps A A s ≤ g) (hd : ModularSidon m D) :
    IsBTwo g (interleave m A D) := by
  intro s
  let S := interleave m A D
  let P := (S ×ˢ S).filter fun z => z.1 ≤ z.2 ∧ z.1 + z.2 = s
  have dec {x y : ℕ} (h : (x,y) ∈ P) :
      ∃ a ∈ A, ∃ b ∈ A, ∃ i ∈ D, ∃ j ∈ D,
        x = m*a+i+1 ∧ y = m*b+j+1 ∧ x ≤ y ∧ m*(a+b)+(i+j)+2 = s := by
    obtain ⟨hxy,hle,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨⟨a,i⟩, hai, ex⟩ := mem_image.mp hx
    obtain ⟨⟨b,j⟩, hbj, ey⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_product.mp hai
    obtain ⟨h₃,h₄⟩ := mem_product.mp hbj
    refine ⟨a,h₁,b,h₃,i,h₂,j,h₄,ex.symm,ey.symm,hle,?_⟩
    change m*a+i+1 = x at ex
    change m*b+j+1 = y at ey
    change x + y = s at he
    rw [Nat.mul_add]
    omega
  change P.card ≤ g
  rcases P.eq_empty_or_nonempty with h | ⟨⟨x,y⟩,h⟩
  · simp [h]
  obtain ⟨a,_,b,_,i,hi,j,hj,_,_,_,hs⟩ := dec h
  apply le_trans _ (ha (a+b))
  apply card_le_card_of_surjOn (fun z : ℕ × ℕ =>
    (min (m*z.1+i+1) (m*z.2+j+1), max (m*z.1+i+1) (m*z.2+j+1)))
  rintro ⟨u,v⟩ huv
  obtain ⟨c,hc,d,hd',k,hk,l,hl,eu,ev,hle,hs'⟩ := dec huv
  have he : m*(a+b)+(i+j) = m*(c+d)+(k+l) := by omega
  have hmod : i+j ≡ k+l [MOD m] := by
    rw [← Nat.modulus_mul_add_modEq_iff (b := a+b), ← Nat.modEq_modulus_mul_add_iff (b := c+d)]
    exact he ▸ Nat.ModEq.refl _
  have hor := hd i hi j hj k hk l hl hmod
  have hcd : c+d = a+b := Nat.eq_of_mul_eq_mul_left hm (by omega)
  rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨(c,d), mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd'⟩,hcd⟩, ?_⟩
    simp only [← eu, ← ev, min_eq_left hle, max_eq_right hle]
  · refine ⟨(d,c), mem_filter.mpr ⟨mem_product.mpr ⟨hd',hc⟩, (Nat.add_comm d c).trans hcd⟩, ?_⟩
    simp only [← eu, ← ev, min_eq_right hle, max_eq_left hle]

end TruthMines.GeneralizedSidon
