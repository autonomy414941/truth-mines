module

public import TruthMines.Results.SubWeyl.Statement
import TruthMines.Results.SubWeyl.Ideals
import TruthMines.Results.SubWeyl.Seven
import TruthMines.Results.SubWeyl.Critical

/-! # Individual sub-Weyl estimates for Hecke powers over ℚ(√2) -/

namespace TruthMines.Results.SubWeyl

open DiscEight

public theorem quadraticSubWeyl : Claim.quadraticSubWeyl := by
  have hn : ¬ IsSquare (2:ℕ) := irrational_sqrt_natCast_iff.mp (by
    simpa using irrational_sqrt_two)
  let A := quadratic 2 hn
  have hd : A.d = Real.sqrt 2 := by change Real.sqrt (↑(2:ℕ) : ℝ) = _; norm_num
  have e : UnitAction A.d u₀ := by
    have h := quadraticAction 2 1 1 (by norm_num)
    norm_num only [Nat.cast_ofNat,Int.cast_one,one_mul] at h
    rw [hd]
    exact h unit_gt
  refine ⟨psi,fun _ h => psi_span h,psi_norm,split_witness,continuation A unit_gt,
    fun j hj => ⟨continuation_entire A unit_gt j,fun s hs => ?_⟩,
    fun w _ hε => critical_estimate A unit_gt w hε⟩
  apply ideal_series
  have h := unit_series A unit_gt e j s hj hs
  rw [hd] at h
  exact h

end TruthMines.Results.SubWeyl
