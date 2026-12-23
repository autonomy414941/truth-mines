module

public import TruthMines.OddTrace.TraceProduct
public import TruthMines.OddTrace.TraceForm

/-!
# Pullback and pushforward by the irreducible correspondence

The map between spaces of rational differential forms is the pullback
from the second field followed by the trace to the first. The scalars
in the parameter field act compatibly via the two inclusions.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Transfer

open Branch

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L] [Algebra F L]
  {v j l : F} (a : Surface (algebraMap F L v) (algebraMap F L j))
  (b : Surface (algebraMap F L v) (algebraMap F L l))

def act (h : degree F a b = 2) : Forms (sheet F b) →+ Forms (sheet F a) :=
  let _ := etale_of_degree (sheet F a) (Joined F a b) h
  (traceForm (sheet F a) (Joined F a b)).toAddMonoidHom.comp
    (pullAlong (rightPull a b)).toAddMonoidHom

omit [CharZero L] in
theorem act_smul (h : degree F a b = 2) (t : F) (w : Forms (sheet F b)) :
    act a b h (constant F b t • w) = constant F a t • act a b h w := by
  let _ := etale_of_degree (sheet F a) (Joined F a b) h
  let T := traceForm (sheet F a) (Joined F a b)
  have he : rightPull a b (constant F b t) =
      algebraMap (sheet F a) (Joined F a b) (constant F a t) := rfl
  have h₁ := along_smul (rightPull a b) (constant F b t) w
  rw [he,IsScalarTower.algebraMap_smul] at h₁
  exact (congrArg T h₁).trans (map_smul T _ _)

omit [CharZero L] in
theorem act_ratio (h : degree F a b = 2) (s : F) {c : Joined F a b}
    (hc : IsRatio a b s c) :
    act a b h (volume b s) =
      Algebra.trace (sheet F a) (Joined F a b) c • volume a s := by
  let _ := etale_of_degree (sheet F a) (Joined F a b) h
  let T := traceForm (sheet F a) (Joined F a b)
  have he := (along (leftPull a b) (source a) (constant F a s)).trans
    (pull_form (sheet F a) (Joined F a b) (source a) (constant F a s)).symm
  have hm := hc.trans (congrArg (fun t => c • t) he)
  exact (congrArg T hm).trans (trace_volume _ _ (source a) (constant F a s) c)

end Transfer

end Twist

end

end TruthMines.OddTrace
