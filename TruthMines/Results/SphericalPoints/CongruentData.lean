module

public import TruthMines.Results.SphericalPoints.CongruentFrames

/-!
# Integrality of values and derivatives on residue classes
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {s : Signature} {e : Equation} {f : Chart s e}
variable {u v : ℤ × ℤ} {x y : Slot → ℤ}

lemma Chart.model_rat (f : Chart s e) (i : Slot) (j : ℕ) :
    (((f.G i).coeff j : ℤ) : ℚ) = (denom s : ℚ) * (f.F i).coeff j := by
  have he := congrArg (fun p => Polynomial.coeff p j) (f.model i)
  simpa only [coeff_map, Int.coe_castRingHom, coeff_C_mul] using he

lemma encodes_iff :
    Encodes f x y ↔
      (∀ i, (f.G i).coeff 0 = (denom s : ℤ) * x i) ∧
      (∀ i, (f.G i).coeff 1 = (denom s : ℤ) * s.n i * y i) := by
  have hs (i : Slot) : eval 0 (derivative (f.F i)) = (f.F i).coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  constructor
  · intro h
    constructor <;> intro i <;> apply (Int.cast_injective (α := ℚ))
    · rw [f.model_rat, coeff_zero_eq_eval_zero, h.value]
      push_cast
      rfl
    · rw [f.model_rat, ← hs, h.slope]
      push_cast
      ring
  · rintro ⟨h₀,h₁⟩
    constructor <;> intro i <;> apply mul_left_cancel₀ (denom_ne s ℚ)
    · rw [← coeff_zero_eq_eval_zero, ← f.model_rat, h₀]
      push_cast
      rfl
    · rw [hs, ← f.model_rat, h₁]
      push_cast
      ring

lemma transfer_divisibility {a b d r L x : ℤ} (ha : a = d*x) (hab : a ≡ b [ZMOD L])
    (hd : d*r ∣ L) : ∃ z, b = d*z ∧ x ≡ z [ZMOD r] := by
  obtain ⟨k,hk⟩ := hd.trans (Int.modEq_iff_dvd.mp hab)
  refine ⟨x+r*k, ?_, Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
  linear_combination hk + ha

theorem Lift.congruent (h : Lift f u x) (r : ℕ) (hv : IsCoprime v.1 v.2)
    (hu : liftVec (ZMod (denom s*s.m*r)) u = liftVec (ZMod (denom s*s.m*r)) v) :
    ∃ z, Lift f v z ∧ ∀ i, x i ≡ z i [ZMOD (r : ℤ)] := by
  obtain ⟨M,y,rfl,hm⟩ := h
  obtain ⟨N,rfl,h₁,h₂⟩ := M.congruent hv hu
  obtain ⟨h₀,hd⟩ := encodes_iff.mp hm
  have hd₀ : (denom s : ℤ)*r ∣ (↑(denom s*s.m*r) : ℤ) := by
    push_cast
    exact ⟨s.m,by ring⟩
  have hd₁ (i : Slot) : (denom s : ℤ)*s.n i*r ∣ (↑(denom s*s.m*r) : ℤ) := by
    rw [← s.product i]
    push_cast
    exact ⟨s.p i,by ring⟩
  choose z hz hc using fun i => transfer_divisibility (h₀ i) (f.congruent h₁ h₂ i 0) hd₀
  choose w hw _ using fun i => transfer_divisibility (hd i) (f.congruent h₁ h₂ i 1) (hd₁ i)
  exact ⟨z,⟨N,w,rfl,encodes_iff.mpr ⟨hz,hw⟩⟩,hc⟩

end SphericalPoints
