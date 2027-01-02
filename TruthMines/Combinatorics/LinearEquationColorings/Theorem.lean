module

public import TruthMines.Combinatorics.LinearEquationColorings.Statement
import TruthMines.Combinatorics.LinearEquationColorings.Proof.FixedCharacteristic

/-!
# Proofs of Fixed-Characteristic Colourings for `b₁ x + b₂ y = c z`
-/

namespace TruthMines.Combinatorics.LinearEquationColorings

public theorem exists_coloring_three_mul_sub_two.{u} :
    Claim.exists_coloring_three_mul_sub_two.{u} := by
  intro p _ F _ _ b₁ b₂ hb₁ hb₂ hb c hc hcb
  obtain ⟨ℓ, hℓ⟩ := exists_dual_pos_apply_ne_zero (b₁ + b₂) hc hcb
  set π := c - algebraMap (ZMod p) F (b₁ + b₂) with hπdef
  let e := Fintype.equivFinOfCardEq (card_colour p)
  refine ⟨fun x => e (seqColour (fun j => ℓ (π ^ j * x))), ?_⟩
  intro x y z hx hy hz hxyz hcol
  refine seqColour_not_mono hb₁ hb₂ hb (hℓ x hx) (hℓ y hy) (hℓ z hz) (fun j => ?_)
    ⟨e.injective hcol.1, e.injective hcol.2⟩
  have hcπ : c = π + algebraMap (ZMod p) F (b₁ + b₂) := by rw [hπdef, sub_add_cancel]
  have h1 : algebraMap (ZMod p) F b₁ * (π ^ j * x) + algebraMap (ZMod p) F b₂ * (π ^ j * y) =
      π ^ (j + 1) * z + algebraMap (ZMod p) F (b₁ + b₂) * (π ^ j * z) := by
    calc algebraMap (ZMod p) F b₁ * (π ^ j * x) + algebraMap (ZMod p) F b₂ * (π ^ j * y)
        = π ^ j * (algebraMap (ZMod p) F b₁ * x + algebraMap (ZMod p) F b₂ * y) := by ring
      _ = π ^ j * (c * z) := by rw [hxyz]
      _ = π ^ (j + 1) * z + algebraMap (ZMod p) F (b₁ + b₂) * (π ^ j * z) := by
        rw [hcπ]; ring
  simp only [← Algebra.smul_def] at h1
  have h2 := congrArg ℓ h1
  simp only [map_add, map_smul, smul_eq_mul] at h2
  exact h2

public theorem exists_coloring_three_mul_sub_two_sum.{u} :
    Claim.exists_coloring_three_mul_sub_two_sum.{u} := by
  intro p _ F _ _ n b hb c hc hcb
  obtain ⟨ℓ, hℓ⟩ := exists_dual_pos_apply_ne_zero (∑ i, b i) hc hcb
  set π := c - algebraMap (ZMod p) F (∑ i, b i) with hπdef
  let e := Fintype.equivFinOfCardEq (card_colour p)
  refine ⟨fun x => e (seqColour (fun j => ℓ (π ^ j * x))), ?_⟩
  intro x z hx hz hxz hcol
  refine seqColour_not_mono_sum hb (fun i => hℓ (x i) (hx i)) (hℓ z hz) (fun j => ?_)
    (fun i => e.injective (hcol i))
  have hcπ : c = π + algebraMap (ZMod p) F (∑ i, b i) := by rw [hπdef, sub_add_cancel]
  have h1 : ∑ i, algebraMap (ZMod p) F (b i) * (π ^ j * x i) =
      π ^ (j + 1) * z + algebraMap (ZMod p) F (∑ i, b i) * (π ^ j * z) := by
    calc ∑ i, algebraMap (ZMod p) F (b i) * (π ^ j * x i)
        = π ^ j * ∑ i, algebraMap (ZMod p) F (b i) * x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = π ^ j * (c * z) := by rw [hxz]
      _ = π ^ (j + 1) * z + algebraMap (ZMod p) F (∑ i, b i) * (π ^ j * z) := by
        rw [hcπ]; ring
  simp only [← Algebra.smul_def] at h1
  have h2 := congrArg ℓ h1
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h2
  exact h2

end TruthMines.Combinatorics.LinearEquationColorings
