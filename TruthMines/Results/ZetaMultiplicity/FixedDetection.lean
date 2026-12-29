module

public import TruthMines.Results.ZetaMultiplicity.SplitParts
public import TruthMines.Results.ZetaMultiplicity.CosetSpan
public import TruthMines.Results.ZetaMultiplicity.InvolutionModel
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Detecting high orders by differences of fixed-field orders

If a positive difference forces a specified multiplicity and bounds
its own size by that multiplicity, the two zero-count main terms
give a positive lower proportion.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin Filter
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]

theorem fixed_detection (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)
    {H A L : Subgroup G} {n : ℕ} (hl : A < L)
    (hd : ∀ s, multiplicity (subfield ρ L) s < multiplicity (subfield ρ A) s →
      (n : ℤ) ≤ multiplicity (subfield ρ H) s ∧
        multiplicity (subfield ρ A) s ≤ multiplicity (subfield ρ H) s) :
    0 < certifiedDensity (subfield ρ H) n := by
  have he := (HasMass.fixedField ρ hρ A).sub (HasMass.fixedField ρ hρ L)
  have hh := he.certify (subfield ρ H) (n := n) (k := 1) Nat.one_pos (by
    intro s
    have hl := multiplicity_nonneg (subfield ρ L) s
    have hh := multiplicity_nonneg (subfield ρ H) s
    specialize hd s
    rw [large, Nat.cast_one, one_mul]
    split <;> omega)
  have hc : (Nat.card A : ℝ) < Nat.card L := by exact_mod_cast Subgroup.card_lt_of_lt hl
  have hp : (0 : ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hm : (0 : ℝ) < Module.finrank ℚ M := by exact_mod_cast Module.finrank_pos
  have hk : (0 : ℝ) < Module.finrank ℚ (subfield ρ H) := by exact_mod_cast Module.finrank_pos
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr (div_lt_div_of_pos_left hm hp hc))
    (mul_pos (by norm_num) hk)) hh

namespace Split

open TruthMines.ZetaMultiplicity.Odd Involutions

private theorem compare_orders {h d n a b k w m : ℤ} (hh : 0 < h) (hn : 2 ≤ n) (ha : a ≤ 4)
    (he : 2 * h * n = h * a + 2 * d * 1)
    (hf : 2 * h * m = h * b + 2 * d * w)
    (h₁ : a ≤ 2 * k) (h₂ : 2 * k ≤ b) (hw : 1 ≤ w) :
    n ≤ m ∧ k ≤ m := by
  have hd : 0 ≤ d := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hw hd
  constructor <;> apply le_of_mul_le_mul_left _ hh <;> nlinarith

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]
    {H C D K J A L : Subgroup SL(2,F)} {i : Irr ℂ SL(2,F)}
    (ρ : SL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

omit [Fintype F] [CharP F 2] [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)] in
theorem borel_lt_top : borel F < ⊤ := by
  apply lt_of_le_of_ne le_top
  intro he
  have hm : anti (1 : Fˣ) ∈ borel F := he.symm ▸ Subgroup.mem_top _
  obtain ⟨a,b,h⟩ := hm
  have := congrArg (fun x : SL(2,F) => x.val 1 0) h
  simp [upper,anti] at this

include hρ in
theorem split_detection (h : TwoTori H C D) (hc : AffineOver C K) (hd : AffineOver D J)
    (hn : 2 ≤ (cosetRep H).mult i) (hk : K ≤ A) (hj : J ≤ A) (hb : A ≤ borel F)
    (hl : A < L) (hx : ∀ s, multiplicity (subfield ρ L) s < multiplicity (subfield ρ A) s →
      ((cosetRep K).mult i : ℤ) + (cosetRep J).mult i ≤ 2 * multiplicity (subfield ρ A) s) :
    0 < certifiedDensity (subfield ρ H) ((cosetRep H).mult i) := by
  apply fixed_detection ρ hρ hl
  intro s hs
  obtain ⟨v,hv⟩ := Heilbronn.local_exists ρ hρ s
  have hp := affine_le hv hc.lower hk hb
  have hq := affine_le hv hd.lower hj hb
  have ha := (coset_antitone hc.lower i).trans (translation_mult i)
  have hb' := (coset_antitone hd.lower i).trans (translation_mult i)
  have he := h.split hc hd (ClassAverages.cosets i) (w := 1) (by
    rw [regular_mult, repeated_degree hn]
    omega)
  have hf := h.split hc hd (ClassAverages.orders ρ hρ s)
    (w := relative ρ (translations F) (torus F) s) (by
    rw [subfield_bot_multiplicity]
    exact relative_mul frobenius ρ hρ s)
  have hw : 1 ≤ relative ρ (translations F) (torus F) s := by
    have := relative_nonneg frobenius ρ hρ s
    by_contra! h
    have hz := relative_zero involutions frobenius ρ hρ (show relative ρ (translations F)
      (torus F) s = 0 by omega)
    rw [hz, hz A] at hs
    exact (lt_irrefl _ hs)
  exact compare_orders (by exact_mod_cast (Nat.card_pos (α := H))) (by exact_mod_cast hn)
    (by omega) he hf (hx s hs) (by omega) hw

end Split
end TruthMines.ZetaMultiplicity
