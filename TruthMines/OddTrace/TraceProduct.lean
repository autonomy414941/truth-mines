module

public import TruthMines.OddTrace.FormMaps
public import TruthMines.OddTrace.Transfer
public import TruthMines.OddTrace.Multiplier

/-!
# Trace product of the two maps on rational forms

The two scalar traces are taken over the respective surface fields.
We compare their product in the common overfield, identifying it
with the value of the real quadratic multiplier.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Branch Characters Cover

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]
  {v j l ζ : F}

theorem product_value (h : IsPrimitiveRoot ζ 5) :
    Characters.beta (ζ^(2:ℤ)) * Characters.beta (ζ^(-2:ℤ)) = place h (multiplier ℚ) := by
  have he : Characters.beta (ζ^(2:ℤ)) = ζ-ζ^4 := by
    norm_num [Characters.beta]
    linear_combination ζ * h.pow_eq_one
  have he' : Characters.beta (ζ^(-2:ℤ)) = ζ^4-ζ := by
    rw [show ζ^(-2:ℤ) = (ζ⁻¹)^2 by rw [zpow_neg,inv_pow,zpow_ofNat], Characters.beta,(reciprocal h).2]
    linear_combination (ζ^4 - ζ) * h.pow_eq_one
  rw [he,he',multiplier_at,alpha]
  linear_combination (2-ζ^3)*h.pow_eq_one

variable [Algebra F L] {a : Surface (algebraMap F L v) (algebraMap F L j)}
  {b : Surface (algebraMap F L v) (algebraMap F L l)}

def IsRatio (a : Surface (algebraMap F L v) (algebraMap F L j))
    (b : Surface (algebraMap F L v) (algebraMap F L l)) (s : F) (c : Joined F a b) : Prop :=
  pullAlong (rightPull a b) (volume b s) = c • pullAlong (leftPull a b) (volume a s)

theorem ratio_and_trace (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    {i : ℤ} (hi : ¬ (5:ℤ) ∣ 2*i) (h : Incident ((algebraMap F L ζ)^i) a b)
    (hx : Transcendental F a.x) (s : F) :
    ∃ c : Joined F a b,
      IsRatio a b s c ∧
      Algebra.trace (sheet F a) (Joined F a b) c =
        constant F a (Characters.beta (ζ^i)) := by
  have h' : Incident (algebraMap F L (ζ^i)) a b := by rwa [map_zpow₀]
  obtain ⟨c,hm,hc⟩ := transfer hj hl he hv (fifth_power hζ i) (distinct hζ hi) h' hx s
  refine ⟨c,?_,?_⟩
  · have h₁ := along (leftPull a b) (source a) (constant F a s)
    exact (right_volume a b s).trans (hm.trans
      (congrArg (fun t => c • t) h₁.symm))
  · rw [Characters.beta,map_sub,map_pow,map_pow]
    exact hc

theorem trace_product (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    (h : Incident ((algebraMap F L ζ)^(2:ℤ)) a b)
    (hx : Transcendental F a.x) (s : F) :
    ∃ (c : Joined F a b) (d : Joined F b a),
      IsRatio a b s c ∧
      IsRatio b a s d ∧
      algebraMap (sheet F a) L (Algebra.trace (sheet F a) (Joined F a b) c) *
        algebraMap (sheet F b) L (Algebra.trace (sheet F b) (Joined F b a) d) =
        algebraMap F L (place hζ (multiplier ℚ)) := by
  have h' := hζ.map_of_injective (algebraMap F L).injective
  have hi : ¬ (5:ℤ) ∣ 2*2 := by decide
  have hy := dominant (mapped_square hj) (mapped_square hl)
    (fifth_power h' 2) (distinct h' hi) h hx
  have hrev := (incident_reverse h' (mapped_square hj) (mapped_square hl) hi a b).mp h
  have hej : j = -l := by rw [he,neg_neg]
  obtain ⟨c,hc,ec⟩ := ratio_and_trace hj hl he hv hζ hi h hx s
  obtain ⟨d,hd,ed⟩ := ratio_and_trace hl hj hej hv hζ (i := -2) (by decide) hrev hy s
  refine ⟨c,d,hc,hd,?_⟩
  rw [ec,ed,← product_value hζ,map_mul]
  rfl

end Transfer

end Twist

end

end TruthMines.OddTrace
