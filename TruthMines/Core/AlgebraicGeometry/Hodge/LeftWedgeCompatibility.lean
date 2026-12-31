module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DolbeaultSymbols
public import TruthMines.Core.AlgebraicGeometry.Hodge.CovectorWedge
import TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.WedgeLeibniz

/-!
# Left exterior multiplication and native covector wedges

The native graded wedge agrees with one or two successive first-slot
exterior multiplication operators. This comparison keeps the explicit
degree transport and is independent of a complex or Kähler structure.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann

open TorusHodge TorusDolbeaultSymbols

noncomputable section

theorem wedgeCovector_leftWedge_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (ξ : W →L[ℝ] ℂ) (z : W [⋀^Fin n]→L[ℝ] ℂ) :
    cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm 1 n))
      (wedgeCovector (leftWedge ξ (TorusLefschetz.unitCov (E := W))) z) = leftWedge ξ z := by
  ext v
  rw [TorusHodgeRiemann.covector_cast_eval (Nat.add_comm 1 n)]
  have h1 := wedgeCovector_one_eval (leftWedge ξ (TorusLefschetz.unitCov (E := W))) z v
  rw [h1, leftWedge_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TorusLefschetz.leftWedge_unit]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

theorem wedgeCovector_leftWedge_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (ξ η : W →L[ℝ] ℂ) (z : W [⋀^Fin n]→L[ℝ] ℂ) :
    cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm 2 n))
      (wedgeCovector (leftWedge ξ (leftWedge η (TorusLefschetz.unitCov (E := W)))) z) =
      leftWedge ξ (leftWedge η z) := by
  have hpair : wedgeCovector (leftWedge ξ (TorusLefschetz.unitCov (E := W))) (leftWedge η (TorusLefschetz.unitCov (E := W))) =
      leftWedge ξ (leftWedge η (TorusLefschetz.unitCov (E := W))) :=
    wedgeCovector_leftWedge_one ξ (leftWedge η (TorusLefschetz.unitCov (E := W)))
  ext v
  rw [TorusHodgeRiemann.covector_cast_eval (Nat.add_comm 2 n), ← hpair]
  have hassoc := wedgeCovector_assoc_eval (leftWedge ξ (TorusLefschetz.unitCov (E := W)))
    (leftWedge η (TorusLefschetz.unitCov (E := W))) z (v ∘ finCongr (by omega : 1 + (1 + n) = n + 2))
  have hcomp : (v ∘ finCongr (by omega : 1 + (1 + n) = n + 2)) ∘ finCongr (Nat.add_assoc 1 1 n) =
      v ∘ finCongr (Nat.add_comm 2 n) := by
    funext i; apply congrArg v; apply Fin.ext; simp
  rw [← hcomp, hassoc]
  have hη : wedgeCovector (leftWedge η (TorusLefschetz.unitCov (E := W))) z =
      cast (congrArg (fun m => W [⋀^Fin m]→L[ℝ] ℂ) (Nat.add_comm n 1)) (leftWedge η z) := by
    rw [← wedgeCovector_leftWedge_one η z,
      covector_cast_cast (Nat.add_comm 1 n) (Nat.add_comm n 1), covector_cast_self rfl]
  rw [hη]
  have hξ := DFunLike.congr_fun (wedgeCovector_leftWedge_one ξ (leftWedge η z)) v
  rw [TorusHodgeRiemann.covector_cast_eval (Nat.add_comm 1 (n + 1))] at hξ
  rw [← hξ]
  rw [wedge_cast_right_eval (Nat.add_comm n 1)]
  congr 1

end

end TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
