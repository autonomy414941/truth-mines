module

public import TruthMines.Results.ZetaMultiplicity.ArtinPairing
import all TruthMines.Results.ZetaMultiplicity.RelativeOrders

/-!
# Integral Fourier coefficients on abelian quotients

Pairing the local Heilbronn character with a linear character gives a
nonnegative integer at any point other than the pole. Only the linear
Artin factors enter this assertion.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity.Heilbronn

variable {G H : Type} [Group G] [Group H]

def coeff [Fintype H] (v : H → qbar) (χ : H →* qbar) : qbar :=
  (Nat.card H : qbar)⁻¹ * ∑ x, v x * χ x⁻¹

def Positive (v : G → qbar) : Prop :=
  ∀ {H : Type} [Group H] [Fintype H] (i : H →* G), Function.Injective i →
    ∀ χ : H →* qbar, ∃ n : ℕ, coeff (v ∘ i) χ = n

variable {E L : IntermediateField ℚ ℂ} [NumberField E] [NumberField L]

omit [NumberField E] [NumberField L] in
private theorem quotient_equiv (f : GK E →* H) (hf : Function.Surjective f)
    (hk : GKrel E L = f.ker) [(GKrel E L).Normal] :
    ∃ e : (GK E ⧸ GKrel E L) ≃ H, ∀ y, e y = f y.out := by
  let g := QuotientGroup.lift (GKrel E L) f hk.le
  have hg : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_one g).mpr
      intro x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [QuotientGroup.lift_mk, QuotientGroup.eq_one_iff, hk]
      exact fun h => h
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨x, rfl⟩
  refine ⟨Equiv.ofBijective g hg, fun y => ?_⟩
  change g y = _
  conv_lhs => rw [← QuotientGroup.out_eq' y]
  rfl

variable [ComplexTheory] [Reciprocity] [Thesis.LTheory.{0}]

theorem quotient_coeff [Fintype H] (f : GK E →* H) (hf : Function.Surjective f)
    (hk : GKrel E L = f.ker) {s : ℂ} (hs : s ≠ 1)
    (v : H → qbar) (he : ∀ x, v (f x) = theta E L s x) (χ : H →* qbar) :
    (∃ n : ℕ, coeff v χ = n) ∧ (χ = 1 → coeff v χ = (zetaOrder E s : qbar)) := by
  let := normal f hk
  let := Fintype.ofFinite (GK E ⧸ GKrel E L)
  obtain ⟨e, heq⟩ := quotient_equiv f hf hk
  have hχ : GKrel E L ≤ (χ.comp f).ker := by
    rw [hk]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
  let ψ : GalChar E := ⟨χ.comp f, Subgroup.isOpen_mono hχ isOpen_GKrel⟩
  have ha : GKrel E L ≤ ψ.toArtin.ρ.ker := by
    rw [Char.toArtin_ker]; exact hχ
  have hh : coeff v χ = (ψ.toArtin.ordL ∅ s : qbar) := by
    have hc : (Nat.card (GK E ⧸ GKrel E L) : qbar) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    apply mul_left_cancel₀ hc
    rw [coeff, ← Nat.card_congr e, ← Equiv.sum_comp e, mul_inv_cancel_left₀ hc, pairing s ha]
    apply Finset.sum_congr rfl
    intro x _
    rw [heq, he, ← map_inv, Char.toArtin_character]
    rfl
  refine ⟨⟨(ψ.toArtin.ordL ∅ s).toNat, ?_⟩, fun h => ?_⟩
  · rw [hh, ← Int.cast_natCast, Int.toNat_of_nonneg (char_nonneg ψ hs)]
  · have hψ : ψ = 1 := by
      apply CFT.Char.ext
      intro g
      change χ (f g) = 1
      rw [h]; rfl
    rw [hh, hψ, ord_one]

end TruthMines.ZetaMultiplicity.Heilbronn
