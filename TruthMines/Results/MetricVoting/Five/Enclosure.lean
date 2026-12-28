module

public import TruthMines.Results.MetricVoting.TwoLevel.Statement
import TruthMines.Results.MetricVoting.TwoLevel.Signs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interval of width 10⁻¹⁰ for the five-candidate value

A rational point of the family supplies the strict lower endpoint.
The upper test with the denominators cleared is a homogeneous quintic in
the ordered weight differences and the mass on one of the two tail names.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Four

theorem lower_decimal {D : ℝ} (h : TwoLevel.Family (1/2) D) : 2.0632328304 < D := by
  have hh := h (30433/100000) (14541/50000) (5087/25000) (20137/100000)
    (4201413801/9275600000) (501294603/1251742220) (20137/53980)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private abbrev L : Four.Tree Unit := .leaf ()
private abbrev F := @Four.Tree.fork Unit
private abbrev T := @Four.Tree.turn Unit
private abbrev S := @Four.Tree.swap Unit

private def upperForm : Quintic :=
  ⟨303517586400, 288911218880, 83946394744, 63443884152, 46090451784, 9105527592, -325427137680,
  -635866000648, -341293135264, -55865997584, -2753768952, -23884423146, 132182578062, 117341707846,
  15981574438, 133321607790, 148010050028, 28852596270, 28552763796, 9517587932, 0, -200653267140,
  -356341710144, -206591290946, -47661641908, -3653266374, -5618091276, 120696816240, 86484086562,
  11428810642, 177668341416, 178586264400, 34117252880, 42829145694, 14276381898, 0, 202904522436,
  321574539112, 154510887658, 23288107186, 203522612946, 180234505760, 36046901152, 39793969830, 13264656610,
  0, 51035175864, 42529313220, 8505862644, 12758793966, 4252931322, 0, 0, 0, 0, 0⟩

private def upperTree : Four.Tree Unit :=
  T (F (T (S (T (F (T (F (T (T (F (T (T (T (F (F (T (S (T (F (L) (T (F (L) (F (L) (L)))))))) (L)) (L))))) (T
  (S (T (F (T (F (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L) (T (S (T (F (L)
  (F (T (F (L) (T (S (T (F (L) (F (F (L) (L)) (L)))))))) (L)))))))))))))))))))))))) (L))) (T (S (T (F (T (T (F
  (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (F (F (T (F (L) (T (S (T (F (L) (F (T (T (T (F (L)
  (L))))) (L)))))))) (L)) (L)))))))))))))) (L)) (L)))) (T (T (F (T (S (T (F (L) (T (T (T (F (T (T (F (L) (F (F
  (F (T (T (T (F (T (S (T (F (L) (T (S (T (F (F (S (T (F (L) (T (T (F (T (T (F (T (F (L) (T (T (T (F (T (F (T
  (S (T (F (L) (L))))) (L))) (T (S (T (F (L) (L))))))))))) (L)))) (T (S (T (F (T (F (L) (T (F (L) (F (T (F (L)
  (T (T (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (S (T (F (T (S (T (F (F (L) (L)) (L)))))
  (L))))))))))) (L)))))) (L))))))))))) (S (T (F (T (T (F (L) (L)))) (T (F (T (F (T (S (T (F (L) (L))))) (L)))
  (T (S (T (F (T (T (F (L) (L)))) (T (F (T (F (T (S (T (F (L) (F (T (S (T (F (L) (L))))) (L)))))) (L))) (T (T
  (T (F (T (T (F (T (T (T (F (T (T (T (F (T (S (T (F (S (T (F (S (T (F (T (S (T (F (L) (T (F (L) (L)))))))
  (L)))) (T (F (T (S (T (F (T (F (T (S (T (F (L) (T (F (S (T (F (L) (L)))) (T (S (T (F (T (T (F (L) (L)))) (T
  (F (T (F (T (S (T (F (L) (L))))) (L))) (F (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (L))))))))))) (T (F (L)
  (L)))))))))))))))) (L))) (S (T (F (T (T (T (F (T (F (F (T (S (T (F (L) (T (F (L) (L))))))) (L)) (L))) (S (T
  (F (L) (L)))))))) (T (T (T (F (L) (T (F (L) (L)))))))))))))) (T (F (T (T (F (F (F (F (F (L) (L)) (T (S (T (F
  (L) (L)))))) (T (S (T (F (T (F (L) (L))) (L)))))) (T (S (T (F (T (F (L) (L))) (T (S (T (F (L) (L))))))))))
  (T (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))) (T (T (F (F (F (F (F (F (T (T (T (F (L) (F
  (L) (L)))))) (T (T (T (F (L) (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))))))) (T (S (T (F (T (F (L) (F
  (L) (L)))) (L)))))) (S (T (F (T (S (T (F (L) (L))))) (T (F (L) (L))))))) (T (F (L) (L)))) (T (F (T (S (T (F
  (L) (L))))) (L)))) (T (F (T (S (T (F (L) (L))))) (L))))))))))))) (T (T (F (T (S (T (F (S (T (F (T (F (L)
  (L))) (F (F (F (F (F (L) (L)) (L)) (L)) (L)) (L))))) (T (F (T (S (T (F (T (F (T (F (T (S (T (F (L) (F (T (F
  (L) (L))) (L)))))) (L))) (T (S (T (F (T (T (F (F (L) (L)) (L)))) (T (F (T (F (T (S (T (F (L) (T (F (L) (T (S
  (T (F (L) (L))))))))))) (L))) (T (F (T (T (T (F (T (S (T (F (T (T (F (L) (L)))) (T (F (T (F (L) (L))) (T (S
  (T (F (L) (T (F (L) (L))))))))))))) (T (F (T (S (T (F (L) (T (F (L) (L))))))) (L))))))) (T (F (T (T (F (T (S
  (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))))))))))))))) (L)))) (T (T (F (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (L))))))) (L))) (T (S
  (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (L))) (T (S (T (F (L) (L))))))))))))) (T
  (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L)))))))))))))))))
  (L)))))))))))))))))))) (T (T (F (T (S (T (F (L) (L))))) (L)))))))) (T (F (T (S (T (F (T (S (T (F (T (F (T (F
  (T (F (L) (T (F (L) (F (T (F (L) (T (F (L) (L))))) (L)))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T
  (S (T (F (L) (T (F (L) (T (F (L) (L))))))))))))) (L))))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S
  (T (F (L) (T (S (T (F (L) (L))))))))))))))))) (L))) (T (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T
  (F (L) (T (F (L) (L))))))))))))) (L))))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))) (L))) (S (T (F (T (F (T (T (F (L) (L)))) (T (T (F (L) (T (F (L) (L)))))))) (T (S (T (F (T (F
  (L) (L))) (L))))))))))))))))))))) (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F
  (L) (L))))))))))))))))) (L))))))))) (S (T (F (T (T (T (F (T (S (T (F (T (F (T (F (T (S (T (F (L) (T (S (T (F
  (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))) (L))) (S (T (F (T (T (F (F (T (F (T (T (F (L) (T (F
  (L) (T (F (L) (L)))))))) (F (T (T (F (T (S (T (F (L) (L))))) (L)))) (T (T (F (L) (T (S (T (F (L)
  (L))))))))))) (T (S (T (F (T (F (L) (T (F (L) (L))))) (L)))))) (T (S (T (F (T (F (L) (T (F (L) (L)))))
  (L)))))))) (T (S (T (F (T (S (T (F (L) (F (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (T (S (T
  (F (L) (L))))))))))))))))))) (L)))))) (L)))))))))) (T (T (F (T (F (L) (T (F (L) (T (F (L) (L)))))))
  (L)))))))) (F (T (T (T (F (T (T (F (T (S (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F
  (L) (L))))))))))))) (L))) (T (T (F (T (S (T (F (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (F (L)
  (L)))))))))))) (L))))) (T (F (T (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))))))) (T (T
  (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (T (F (T (F (L) (L))) (T (S (T (F (L)
  (L)))))))))))))))))))) (T (T (T (F (T (S (T (F (T (T (T (F (L) (L))))) (T (F (T (T (F (L) (L)))) (T (S (T (F
  (T (S (T (F (L) (L))))) (T (F (L) (L))))))))))))) (L)))))))) (T (T (T (F (T (F (T (F (S (T (F (T (S (T (F (T
  (F (L) (T (F (L) (T (F (L) (L))))))) (L))))) (T (F (T (T (F (L) (T (S (T (F (L) (L)))))))) (T (S (T (F (T (S
  (T (F (L) (L))))) (T (F (L) (L)))))))))))) (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))))) (L))))) (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (T
  (F (L) (L))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))) (L))))) (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (T (F (T (S (T (F (L) (L))))) (T (F
  (L) (L)))))))))))))))))) (T (T (F (L) (F (T (F (L) (L))) (L))))))) (T (T (T (F (T (T (T (F (T (S (T (F (T (S
  (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (F (T (S (T (F
  (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (T (T (F (T (T (F (L) (L)))) (T (T (F (T (S (T (F (L)
  (L))))) (L)))))))))))) (T (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))) (T (F (T (T (F (T
  (S (T (F (T (F (T (F (T (F (L) (L))) (L))) (T (T (F (L) (L)))))) (T (S (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L))))))))) (F (S (T (F (L) (T (F (L) (L)))))) (T (S (T (F (T (T (F (L) (T (S (T (F (L)
  (L)))))))) (T (S (T (F (T (S (T (F (L) (L))))) (F (L) (L)))))))))))))) (T (T (F (T (F (T (S (T (F (T (S (T
  (F (L) (L))))) (L))))) (T (T (F (L) (T (S (T (F (L) (L)))))))))) (F (T (T (T (F (T (S (T (F (L) (L)))))
  (L))))) (T (F (T (T (F (T (S (T (F (L) (T (T (F (L) (L)))))))) (L)))) (T (F (T (F (T (F (S (T (F (L) (L))))
  (S (T (F (L) (L)))))) (L))) (T (T (F (T (T (T (F (T (S (T (F (L) (L))))) (L))))) (S (T (F (L) (T (F (L)
  (L))))))))))))))))))))))))))))))) (S (T (F (T (T (F (T (S (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L)
  (L))))))))) (L))))) (F (T (F (T (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L)))))))))) (T (T (F (T (T (F (T (S
  (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L))))))))))))) (L)))) (T (T (F (F (T (F (T (F (T (F (L)
  (L))) (L))) (T (S (T (F (T (S (T (F (L) (L))))) (L))))))) (T (S (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L)))))) (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))))))))))) (T (S (T (F (T (F (L) (T (F (L)
  (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))) (L))))))))) (T (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L)
  (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L) (T (F (L)
  (L)))))))))))))))))))))))))))))))))))))))))))) (T (F (T (F (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F
  (L) (L))))))))) (L))))) (T (F (T (F (T (F (L) (L))) (L))) (T (S (T (F (T (S (T (F (L) (L))))) (T (F (L) (T
  (S (T (F (T (S (T (F (L) (L))))) (T (F (L) (T (S (T (F (L) (L)))))))))))))))))))))) (T (F (T (S (T (F (T (S
  (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (F
  (L) (T (F (L) (L))))))))))))))))))))))))))))))) (L))))) (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L)
  (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))))))) (L))) (T (T (F (T (S (T
  (F (T (S (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L)))))))))))))))))))
  (L))))) (T (F (T (F (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))))))))))
  (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))))))) (L))))) (T (F (T (F (T (F (L) (F (T (F (L) (T (F (L) (L))))) (L)))) (L))) (T (T (F (T (S
  (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (F (T (T (F (L) (L)))) (T (T (F (L)
  (L)))))))))))))))))))))))))) (T (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))))) (T (T (F
  (T (F (T (S (T (F (L) (T (F (L) (L))))))) (L))) (F (F (S (T (F (F (L) (L)) (T (F (L) (T (F (L) (L)))))))) (T
  (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (T (F (L) (L))))))) (T (F (T (S (T (F (L) (L)))))
  (L))))))))))))))) (S (T (F (T (S (T (F (L) (L))))) (L))))))))))) (T (F (L) (L))))))) (T (F (T (S (T (F (T (T
  (T (F (F (L) (L)) (L))))) (T (T (T (F (T (T (F (T (T (F (L) (L)))) (T (S (T (F (T (T (T (F (F (L) (L)) (T (F
  (L) (L))))))) (T (T (T (F (L) (T (F (L) (L)))))))))))))) (T (T (F (L) (F (L) (L))))))))))))) (L))))))) (T (T
  (T (F (T (T (T (F (S (T (F (T (S (T (F (T (T (F (T (S (T (F (T (T (F (F (F (L) (L)) (L)) (L)))) (T (T (F (F
  (F (L) (L)) (T (S (T (F (L) (L)))))) (T (T (F (L) (L))))))))))) (T (F (T (S (T (F (L) (T (F (L) (T (S (T (F
  (L) (T (F (L) (T (S (T (F (L) (T (F (L) (F (L) (L)))))))))))))))))))) (L)))))) (S (T (F (T (F (L) (L))) (F
  (T (T (T (F (T (S (T (F (T (T (F (T (F (L) (T (S (T (F (L) (L))))))) (L)))) (T (S (T (F (T (S (T (F (L) (T
  (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L))))))))))))))))))) (L))))))))) (S (T (F (T (T (T
  (F (T (F (L) (L))) (L))))) (T (T (T (F (L) (L)))))))))))) (T (T (T (F (T (S (T (F (T (S (T (F (L) (L)))))
  (L))))) (T (T (F (L) (T (S (T (F (L) (L)))))))))))))))))))) (T (T (F (L) (T (S (T (F (L) (T (F (L) (F (L)
  (L)))))))))))))) (S (T (F (T (T (F (L) (T (F (L) (L)))))) (L)))))))) (T (F (T (F (L) (S (T (F (T (S (T (F (T
  (F (L) (F (L) (L)))) (L))))) (T (T (F (L) (L))))))))) (L)))))))))) (S (T (F (F (L) (L))
  (L)))))))))))))))))))) (T (T (T (F (L) (L))))))))))))) (L))))) (T (T (T (F (L) (T (F (L) (L)))))))) (T (T (T
  (F (L) (L)))))) (L))))) (T (T (F (L) (T (S (T (F (L) (T (F (L) (F (F (S (T (F (L) (T (S (T (F (F (T (S (T (F
  (T (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))) (T (T (F (L) (F (T (T (T (F (L) (L))))) (L))))))))) (S
  (T (F (L) (T (F (L) (T (S (T (F (L) (L))))))))))) (L)))))))) (L)) (L))))))))))))))))))) (L))))))))))))))) (T
  (T (F (S (T (F (L) (L)))) (T (S (T (F (T (T (F (L) (L)))) (T (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (F
  (T (T (T (F (L) (L))))) (T (S (T (F (T (F (L) (L))) (L))))))))))))))))))) (T (T (T (F (T (T (T (F (T (S (T
  (F (L) (T (F (L) (F (F (L) (L)) (L)))))))) (L))))) (T (S (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S
  (T (F (L) (T (S (T (F (L) (F (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L) (T (S (T (F (L)
  (F (T (F (L) (L))) (L)))))))))))))))))))) (L)))))))))))))))))) (L))) (T (S (T (F (T (T (F (T (S (T (F (L) (T
  (S (T (F (L) (T (S (T (F (L) (F (F (T (F (L) (T (F (L) (T (F (L) (F (T (F (L) (T (S (T (F (L) (L)))))))
  (L)))))))) (L)) (L)))))))))))))) (L)))) (T (T (F (T (F (L) (T (F (L) (T (F (L) (F (F (F (T (F (T (T (F (L)
  (L)))) (T (T (F (T (S (T (F (F (T (S (T (F (T (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))) (T (T (F (L)
  (F (L) (L))))))))) (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (F (T (T (F (L) (L)))) (T (S (T (F (T (S
  (T (F (T (F (L) (F (L) (L)))) (L))))) (T (T (T (F (S (T (F (L) (L)))) (F (S (T (F (F (L) (T (S (T (F (L)
  (L)))))) (T (T (T (F (L) (L)))))))) (S (T (F (T (S (T (F (L) (T (F (L) (L))))))) (L))))))))))))))))))) (S (T
  (F (L) (L)))))))) (L)))))) (T (T (T (F (L) (T (F (L) (L)))))))) (T (T (T (F (L) (L)))))) (L))))))))
  (L)))))))))))))))))))) (T (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (S (T (F (T (T (F (L) (L)))) (T (T (F
  (L) (L))))))))))))

private theorem upper_good : Quintic.Good upperForm :=
  Quintic.verify upperTree _ (by decide +kernel)

private theorem sign {x y z v : ℝ} (hv : 0 ≤ v) (hz : v/2 ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ TwoLevel.form 2126465661 2000000000 0 x y z v (v/2) := by
  have he : TwoLevel.form 2126465661 2000000000 0 x y z v (v/2) =
      upperForm.eval (x-y) (y-z) (z-v/2) (v/2) := by
    simp only [TwoLevel.form,Quintic.eval,upperForm]
    push_cast
    ring
  rw [he]
  exact upper_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    (sub_nonneg.mpr hz) (by positivity)

theorem upper_decimal : TwoLevel.Family (1/2) 2.0632328305 := by
  intro x y z v a b c hv hz hzz hy hx ht _ _ _ _ _ _ ha hb _
  have h := sign hv (by linarith) hy hx
  have he : y+z+v = 1-x := by linarith
  have hn : v*(v/2) = 1/2*v^2 := by ring
  simp only [TwoLevel.form,ht,he,hn,one_mul,one_pow,← ha,← hb,zero_mul,sub_zero] at h
  have hu : 0 < 2*(1-x)*(z+v) := by
    have hh : 0 < 1-x := by linarith
    positivity
  apply le_of_mul_le_mul_left _ hu
  linarith only [h]

end TruthMines.MetricVoting.Five
