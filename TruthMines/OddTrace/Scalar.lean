module

public import TruthMines.OddTrace.Composition
public import TruthMines.OddTrace.IncidencePoint

/-!
# The multiplier before specializing the coefficient field

Work over an arbitrary tower of characteristic-zero fields. Both
pullbacks and both traces are taken in the tower. Nonvanishing on
the geometric generic fiber is tested by relative differentials.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Relative

open Branch Transfer

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [CharZero k] [CharZero F] [CharZero L] [Algebra F L] [Algebra k L]
  {v j l ζ : F} (a : Surface (algebraMap F L v) (algebraMap F L j))
  (b : Surface (algebraMap F L v) (algebraMap F L l))

def observed (k : Type*) [Field k] [CharZero k] [Algebra k L]
    (a : Surface (algebraMap F L v) (algebraMap F L j)) (s : F) : Rel k L :=
  exterior k (pullAlong (algebraMap (sheet F a) L) (volume a s))

def HasScalar (k : Type*) [Field k] [CharZero k] [Algebra k L]
    (a : Surface (algebraMap F L v) (algebraMap F L j))
    (b : Surface (algebraMap F L v) (algebraMap F L l)) (s u : F) : Prop :=
  ∃ (d : degree F a b = 2) (e : degree F b a = 2),
    volume a s ≠ 0 ∧ volume b s ≠ 0 ∧ observed k a s ≠ 0 ∧
    act a b d (act b a e (volume a s)) ≠ 0 ∧
    act a b d (act b a e (volume a s)) = constant F a u • volume a s

theorem observed_ne (s : F)
    (h : exterior k (wedge a.x (algebraMap F L s)) ≠ 0) :
    observed k a s ≠ 0 := by
  have he := congrArg (exterior k) (pull_volume a s)
  refine he.trans_ne ?_
  rw [twoForm,map_smul]
  exact smul_ne_zero (inv_ne_zero a.nz) h

theorem has_scalar (hj : j^2 = 1) (hl : l^2 = 1) (he : l = -j)
    (hv : v^2 ≠ 4) (hζ : IsPrimitiveRoot ζ 5)
    (h : Incident ((algebraMap F L ζ)^(2:ℤ)) a b)
    (ht : Transcendental F a.x) (s : F)
    (hw : exterior k (wedge a.x (algebraMap F L s)) ≠ 0) :
    HasScalar k a b s (place hζ (multiplier ℚ)) := by
  obtain ⟨_,_,_,d,e⟩ := bidegree hj hl hv hζ (by decide : ¬ (5:ℤ) ∣ 2*2) h ht
  have hn := volume_ne a s (fun hz => hw ((congrArg (exterior k) hz).trans (map_zero _)))
  obtain ⟨hn₁,hn₂⟩ := act_nonzero hj hl he hv hζ h ht s hn d e
  exact ⟨d,e,hn,hn₂,observed_ne a s hw,hn₁,act_product hj hl he hv hζ h ht s d e⟩

end Relative

end Twist

end

end TruthMines.OddTrace
