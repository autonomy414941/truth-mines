import TruthMines.SphericalPoints.Sieve

/-!
# Rescaling by common divisors

The origin is excluded by the region. All remaining multiples are obtained
bijectively by shrinking the scale and dividing the residue by a unit.
-/

open Finset SquarefulTriples.Form

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m d : ℕ} (z : ZMod m × ZMod m) {X : ℝ}

private lemma div_residue {a b : ZMod m} (hc : Nat.Coprime d m) :
    (d : ZMod m)*a = b ↔ a = (d : ZMod m)⁻¹*b := by
  have hd := (ZMod.isUnit_iff_coprime d m).mpr hc
  constructor
  · intro h
    rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit _ hd, one_mul]
  · intro h
    rw [h, ← mul_assoc, ZMod.mul_inv_of_unit _ hd, one_mul]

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
