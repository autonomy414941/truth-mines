module

public import TruthMines.Results.ZetaMultiplicity.NonsplitMultiplicity
public import TruthMines.Results.ZetaMultiplicity.MixedSizes

/-!
# Multiplicities when a torus does not split

The strict inequality between the torus orders in the mixed case,
or the existence of regular elements in the purely nonsplit case,
gives the strict inequality needed by the fixed-field density bound.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

private theorem slot_bound {h j c d x y q n : ℝ} (hh : 0 < h) (hc : 0 < c) (hd : 0 < d)
    (hj : 1 + j < h) (hs : h * (1/c + 1/d) = 2 * (1+j))
    (he : 2*h*n = h*(x+y) - 2*j*q) (hx : c*x ≤ q+1)
    (hy : d*y ≤ q+1 ∨ d < c ∧ d*(y-2) ≤ q-1) :
    (n-1)*h < q := by
  have ha : x ≤ (q+1) * (1/c) := by
    rw [mul_one_div,le_div_iff₀ hc,mul_comm]
    exact hx
  rcases hy with hy|⟨hlt,hy⟩
  · have hb : y ≤ (q+1) * (1/d) := by
      rw [mul_one_div,le_div_iff₀ hd,mul_comm]
      exact hy
    have hu := mul_le_mul_of_nonneg_left (add_le_add ha hb) hh.le
    have ht := congrArg (fun a : ℝ => (q+1)*a) hs
    linarith only [hu,ht,he,hj]
  · have hb : y-2 ≤ (q-1) * (1/d) := by
      rw [mul_one_div,le_div_iff₀ hd,mul_comm]
      exact hy
    have hu := mul_le_mul_of_nonneg_left (add_le_add ha hb) hh.le
    have ht := congrArg (fun a : ℝ => q*a) hs
    have hv := mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt hd hlt) hh
    linarith only [hu,ht,he,hv]

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}

theorem TwoTori.nonsplit_size (hq : 2 < Fintype.card F) (h : TwoTori H C D)
    (hc : ¬ IsSplit C) (hn : 2 ≤ (cosetRep H).mult i) :
    ((cosetRep H).mult i - 1) * Nat.card H < Fintype.card F := by
  have ha := h.left.resolve_left (fun e => hc (e.symm ▸ split_bot))
  have hj : 1 + invCount H < Nat.card H := by
    have := partition_size H
    have := ha.third
    have := Finset.card_le_card ha.subset
    omega
  have he := h.balance (ClassAverages.cosets i) (w := 1) (by
    rw [regular_mult, repeated_degree hn]
    omega)
  rw [mul_one] at he
  have hm : (((cosetRep H).mult i : ℝ)-1) * Nat.card H < Fintype.card F := by
    refine slot_bound (x := (cosetRep C).mult i) (y := (cosetRep D).mult i)
      (by exact_mod_cast Nat.card_pos) (by exact_mod_cast Nat.card_pos)
      (by exact_mod_cast Nat.card_pos) (by exact_mod_cast hj) h.size (by exact_mod_cast he)
      (by exact_mod_cast nonsplit_bound hq h.left hc hn) ?_
    by_cases hd : IsSplit D
    · refine Or.inr ⟨by exact_mod_cast h.mixed_sizes hc hd, ?_⟩
      obtain ⟨K,hk⟩ := hd.affine
      have hu := (coset_antitone hk.lower i).trans (translation_mult i)
      have hr := hk.relation _ (ClassAverages.cosets i)
      rw [regular_mult, repeated_degree hn, card_torus] at hr
      have hw : (Nat.card D : ℝ) *
          (((cosetRep D).mult i : ℝ) - (cosetRep K).mult i) = Fintype.card Fˣ := by
        have : (Nat.card D : ℤ) * (((cosetRep D).mult i : ℤ) - (cosetRep K).mult i) =
            Fintype.card Fˣ := by omega
        exact_mod_cast this
      have hq' : (Fintype.card F : ℝ) = Fintype.card Fˣ + (1 : ℝ) := by exact_mod_cast card_field F
      have hb : ((cosetRep K).mult i : ℝ) ≤ 2 := by exact_mod_cast hu
      linarith only [hw,hq',mul_le_mul_of_nonneg_left hb
        (show (0 : ℝ) ≤ Nat.card D by positivity)]
    · exact Or.inl (by exact_mod_cast nonsplit_bound hq h.right hd hn)
  have hc' : ((((cosetRep H).mult i - 1 : ℕ) : ℝ)) * Nat.card H < Fintype.card F := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    exact hm
  exact_mod_cast hc'

end TruthMines.ZetaMultiplicity.Split
