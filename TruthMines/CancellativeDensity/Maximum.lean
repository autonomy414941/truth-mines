module

public import TruthMines.CancellativeDensity.Upper
public import TruthMines.CancellativeDensity.Construction

/-!
# The maximum product of two uniform families

The two families in the maximum are arbitrary. A symmetric
witness suffices on the lower side. The normalized quantity
lies between the reciprocal of a quadratic and one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative.Density

open Finset Real
open scoped Classical

variable {n k : ℕ}

def pairs (n k : ℕ) :=
  let L := ((univ : Finset (Fin n)).powersetCard k).powerset
  (L ×ˢ L).filter fun z ↦ Decodes z.1 z.2 ∧ Decodes z.2 z.1

/-- Janzer's cₖ(n), the maximum product for k-uniform cancellative pairs. -/
def maximum (n k : ℕ) := (pairs n k).sup fun z ↦ z.1.card * z.2.card

theorem attained (n k : ℕ) :
    ∃ F G : Family (Fin n), Decodes F G ∧ Decodes G F ∧ (∀ a ∈ F, a.card = k) ∧
      (∀ a ∈ G, a.card = k) ∧ maximum n k = F.card * G.card := by
  have hh : (pairs n k).Nonempty :=
    ⟨(∅,∅),mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,by simp [Decodes]⟩⟩
  obtain ⟨⟨F,G⟩,hp,he⟩ := exists_mem_eq_sup _ hh (fun z ↦ z.1.card * z.2.card)
  obtain ⟨hs,h,h'⟩ := mem_filter.mp hp
  obtain ⟨hf,hg⟩ := mem_product.mp hs
  exact ⟨F,G,h,h',fun _ ha ↦ (mem_powersetCard.mp (mem_powerset.mp hf ha)).2,
    fun _ ha ↦ (mem_powersetCard.mp (mem_powerset.mp hg ha)).2,he⟩

private theorem lower (n k : ℕ) :
    (n.choose k)^2 ≤ (4*2^k)^2 * maximum n k := by
  obtain ⟨F,_,hk,hd,he⟩ := uniform_lower (univ : Finset (Fin n)) k
  rw [card_univ,Fintype.card_fin] at he
  have hh : F ∈ ((univ : Finset (Fin n)).powersetCard k).powerset :=
    mem_powerset.mpr fun a ha ↦ mem_powersetCard.mpr ⟨subset_univ _,hk a ha⟩
  have hm : F.card * F.card ≤ maximum n k := by
    have hu : (F,F) ∈ pairs n k := mem_filter.mpr ⟨mem_product.mpr ⟨hh,hh⟩,hd,hd⟩
    exact le_sup (f := fun z ↦ z.1.card * z.2.card) hu
  refine (Nat.pow_le_pow_left he 2).trans ?_
  rw [← mul_assoc,mul_pow,show F.card^2 = F.card * F.card by ring]
  exact Nat.mul_le_mul_left _ hm

theorem maximum_pos (hk : k ≤ n) : 0 < maximum n k :=
  Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos (Nat.choose_pos hk) 2) (lower n k))

theorem sandwich (hk : 2*k ≤ n) :
    let p := (k:ℝ)/n
    let r := 2^k * (p^k * (1-p)^(n-k))
    1 ≤ (4*((n:ℝ)+1))^2 * maximum n k * r^2 ∧ (maximum n k : ℝ) * r^2 ≤ 1 := by
  obtain ⟨hp,hp',he⟩ := mode hk
  dsimp only
  constructor
  · have hh := pow_le_pow_left₀ (by norm_num) he 2
    have hl : (n.choose k : ℝ)^2 ≤ (4*2^k)^2 * maximum n k := by exact_mod_cast lower n k
    have ht := mul_le_mul_of_nonneg_left hl
      (sq_nonneg (((n:ℝ)+1)*(((k:ℝ)/n)^k*(1-(k:ℝ)/n)^(n-k))))
    linarith only [ht,hh]
  obtain ⟨F,G,h,h',hf,hg,hm⟩ := attained n k
  have hu := fixed_weight hp hp' (s := (univ : Finset (Fin n)))
    (fun _ _ ↦ mem_powerset.mpr (subset_univ _))
    (fun _ _ ↦ mem_powerset.mpr (subset_univ _)) hf hg h h'
  rw [card_univ,Fintype.card_fin] at hu
  rw [hm,Nat.cast_mul,mul_pow,← mul_assoc]
  exact hu


end TruthMines.Cancellative.Density
