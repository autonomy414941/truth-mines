module

public import TruthMines.Results.SphericalPoints.Sieve

/-!
# Rescaling by common divisors

The origin is excluded by the region. All remaining multiples are obtained
bijectively by shrinking the scale and dividing the residue by a unit.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.Campana TruthMines.Core.NumberTheory.Campana.Form

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m d : ℕ} (z : ZMod m × ZMod m) {X : ℝ}

lemma scale_mem (hX : 0 < X) (hd : 0 < d) (hc : Nat.Coprime d m) (x y : ℤ) :
    ((d:ℤ)*x,(d:ℤ)*y) ∈ S.cell z X ↔
      (x,y) ∈ S.cell (reduceClass d z) (X/d) := by
  have he : scaleDown ((d:ℤ)*x,(d:ℤ)*y) X = scaleDown (x,y) (X/d) := by
    ext <;> simp only [scaleDown, Int.cast_mul, Int.cast_natCast, div_div_eq_mul_div,
      mul_comm (d:ℝ)]
  simp only [S.mem_cell hX, S.mem_cell (show 0 < X/(d:ℝ) by positivity), he,
    liftVec, reduceClass, Prod.ext_iff, Int.cast_mul, Int.cast_natCast,
    div_residue hc]

lemma multiples_eq (hX : 0 < X) (hd : 0 < d) (hc : Nat.Coprime d m) :
    #(S.multiples z X d) = #(S.cell (reduceClass d z) (X/d)) := by
  have hp : (d:ℤ) ≠ 0 := by positivity
  symm
  apply card_bij (fun w _ => ((d:ℤ)*w.1,(d:ℤ)*w.2))
  · intro w hw
    exact mem_filter.mpr ⟨(S.scale_mem z hX hd hc _ _).mpr hw,
      dvd_mul_right _ _,dvd_mul_right _ _⟩
  · intro w _ u _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hp h₁) (mul_left_cancel₀ hp h₂)
  · rintro ⟨x,y⟩ h
    obtain ⟨h,⟨a,ha⟩,⟨b,hb⟩⟩ := mem_filter.mp h
    refine ⟨(a,b),(S.scale_mem z hX hd hc _ _).mp ?_,Prod.ext ha.symm hb.symm⟩
    exact (show (x,y) = ((d:ℤ)*a,(d:ℤ)*b) from Prod.ext ha hb) ▸ h

end SphericalPoints.Region
