module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Scaling
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients

/-!
# A uniform identification of the two twists along the integral pencil
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

private structure Related (q r : Sq 6) : Prop where
  e₁ : rootᵀ*q*root = (5 : ℤ) • q
  e₂ : rootᵀ*r*root = (5 : ℤ) • r
  e₃ : downᵀ*r = (11 : ℤ) • q
  e₄ : r*down = (11 : ℤ) • q
  e₅ : upᵀ*q = (1 : ℤ) • r
  e₆ : q*up = (1 : ℤ) • r

private theorem combine_twists {q r x y : Sq 6} (u : Related q r) (v : Related x y) (k : ℤ) :
    Related (q + k • x) (r + k • y) := by
  constructor <;>
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      u.e₁,u.e₂,u.e₃,u.e₄,u.e₅,u.e₆,v.e₁,v.e₂,v.e₃,v.e₄,v.e₅,v.e₆] <;> module

theorem twist_pair (h k : ℕ) :
    Twists (form ℚ (Q h k)) (form ℚ (R h k)) ElevenTwist.D ElevenTwist.C ElevenTwist.B 5 := by
  have h₁ : Related A C := by
    constructor <;> apply Entries.ext <;> simp only [product_eval] <;> decide +kernel
  have h₂ : Related middle middleTwist := by
    constructor <;> apply Entries.ext <;> simp only [product_eval] <;> decide +kernel
  have h₃ : Related B D := by
    constructor <;> apply Entries.ext <;> simp only [product_eval] <;> decide +kernel
  have e : Related (Q h k) (R h k) := combine_twists (combine_twists h₁ h₂ _) h₃ _
  exact twists_of_equations e.e₁ e.e₂ e.e₃ e.e₄ e.e₅ e.e₆

end Pencil

end Bend

end

end TruthMines.ElevenTwist
