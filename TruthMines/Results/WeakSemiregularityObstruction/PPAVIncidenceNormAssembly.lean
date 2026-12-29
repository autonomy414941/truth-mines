module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormArrays
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveRaw
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Simultaneous assembly of the thirty-six actual Hom blocks
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD
local notation "Deg" => d5RectBlockDegree

private abbrev ppavNormData4 (d:Fin 6→Fin 3→ℤ):=
  ∀ r n:Fin 6,d5RectDegree n=4→M (d n)
private abbrev ppavNormData2 (d:Fin 6→Fin 3→ℤ):=
  ∀ r n:Fin 6,d5RectDegree n=2→M (d n)×M (d n)

private def ppavNormFields (d:Fin 6→Fin 3→ℤ) (f4:ppavNormData4 d) (f2:ppavNormData2 d):PositiveFields :=
  fun r i=>
    let n:=d5BlockLabel i
    if hd:d5RectDegree n=4 then (f4 r n hd).val
    else if i=d5RowPairIndex n 0 then (f2 r n ((d5ActualCurve_degree_cases n).resolve_left hd)).1.val
    else (f2 r n ((d5ActualCurve_degree_cases n).resolve_left hd)).2.val

private theorem ppavNormFields4_value (d:Fin 6→Fin 3→ℤ) (f4:ppavNormData4 d) (f2:ppavNormData2 d)
    (r n:Fin 6) (hd:d5RectDegree n=4):
    ppavNormFields d f4 f2 r (d5RowStart n)=(f4 r n hd).val:=by
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavNormFields2₀_value (d:Fin 6→Fin 3→ℤ) (f4:ppavNormData4 d) (f2:ppavNormData2 d)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    ppavNormFields d f4 f2 r (d5RowPairIndex n 0)=(f2 r n hd).1.val:=by
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavNormFields2₁_value (d:Fin 6→Fin 3→ℤ) (f4:ppavNormData4 d) (f2:ppavNormData2 d)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    ppavNormFields d f4 f2 r (d5RowPairIndex n 1)=(f2 r n hd).2.val:=by
  fin_cases n <;> norm_num [d5RectDegree] at hd <;> rfl

private theorem ppavNormFields_smooth (d:Fin 6→Fin 3→ℤ) (f4:ppavNormData4 d) (f2:ppavNormData2 d)
    (r:Fin 6) (i:Fin 10):ContDiff ℝ ∞ (ppavNormFields d f4 f2 r i):=by
  unfold ppavNormFields
  dsimp only
  split
  · exact (f4 r _ _).property.1
  · split
    · exact (f2 r _ _).1.property.1
    · exact (f2 r _ _).2.property.1

private theorem ppavPosFields_blocks (f4:ppavNormData4 Deg) (f2:ppavNormData2 Deg)
    (h4:∀ r n hd,(ppavIncidencePositive4 n (d5NodePointB r) hd).mean (f4 r n hd)=f4 r n hd)
    (h2:∀ r n hd,(ppavIncidencePositive2 n (d5NodePointB r) hd).mean (f2 r n hd)=f2 r n hd):
    ppavPositiveBlocks (ppavNormFields Deg f4 f2):=by
  constructor
  · intro r n hd L v
    rw [ppavNormFields4_value Deg f4 f2 r n hd]
    exact ppavIncidencePositive4_fixed_value n _ hd _ (h4 r n hd) L v
  · intro r n hd L
    rw [ppavNormFields2₀_value Deg f4 f2 r n hd,ppavNormFields2₁_value Deg f4 f2 r n hd]
    exact ppavIncidencePositive2_fixed_value n _ hd _ (h2 r n hd) L

private theorem ppavNegFields_blocks (f4:ppavNormData4 (fun n=>-Deg n)) (f2:ppavNormData2 (fun n=>-Deg n))
    (h4:∀ r n hd,(ppavIncidenceNegative4 n (d5NodePointB r) hd).mean (f4 r n hd)=f4 r n hd)
    (h2:∀ r n hd,(ppavIncidenceNegative2 n (d5NodePointB r) hd).mean (f2 r n hd)=f2 r n hd):
    ppavPositiveBlocks (fun r i v=>conj (ppavNormFields (fun n=>-Deg n) f4 f2 r i v)):=by
  constructor
  · intro r n hd L v
    simp only [ppavNormFields4_value _ f4 f2 r n hd]
    exact ppavIncidenceNegative4_fixed_value n _ hd _ (h4 r n hd) L v
  · intro r n hd L
    simp only [ppavNormFields2₀_value _ f4 f2 r n hd,ppavNormFields2₁_value _ f4 f2 r n hd]
    exact ppavIncidenceNegative2_fixed_value n _ hd _ (h2 r n hd) L

private def ppavPosAssemble (f4:ppavNormData4 Deg) (f2:ppavNormData2 Deg):PV→MidMat 6 10:=
  ppavPositiveRaw (ppavNormFields Deg f4 f2)
private def ppavNegAssemble (f4:ppavNormData4 (fun n=>-Deg n)) (f2:ppavNormData2 (fun n=>-Deg n)):PV→MidMat 10 6:=
  ppavNegativeRaw (ppavNormFields (fun n=>-Deg n) f4 f2)

private theorem ppavPosAssemble_smooth (f4:ppavNormData4 Deg) (f2:ppavNormData2 Deg):
    ppavMidSmooth (ppavPosAssemble f4 f2):=
  ppavPositiveRaw_smooth _ (ppavNormFields_smooth Deg f4 f2)

private theorem ppavNegAssemble_smooth (f4:ppavNormData4 (fun n=>-Deg n)) (f2:ppavNormData2 (fun n=>-Deg n)):
    ppavMidSmooth (ppavNegAssemble f4 f2):=
  ppavNegativeRaw_smooth _ (ppavNormFields_smooth _ f4 f2)

private theorem ppavPosAssemble_deck (f4:ppavNormData4 Deg) (f2:ppavNormData2 Deg)
    (h4:∀ r n hd,(ppavIncidencePositive4 n (d5NodePointB r) hd).mean (f4 r n hd)=f4 r n hd)
    (h2:∀ r n hd,(ppavIncidencePositive2 n (d5NodePointB r) hd).mean (f2 r n hd)=f2 r n hd):
    ppavPosDeck (ppavPosAssemble f4 f2):=ppavPositiveRaw_deck _ (ppavPosFields_blocks f4 f2 h4 h2)

private theorem ppavNegAssemble_deck (f4:ppavNormData4 (fun n=>-Deg n)) (f2:ppavNormData2 (fun n=>-Deg n))
    (h4:∀ r n hd,(ppavIncidenceNegative4 n (d5NodePointB r) hd).mean (f4 r n hd)=f4 r n hd)
    (h2:∀ r n hd,(ppavIncidenceNegative2 n (d5NodePointB r) hd).mean (f2 r n hd)=f2 r n hd):
    ppavNegDeck (ppavNegAssemble f4 f2):=ppavNegativeRaw_deck _ (ppavNegFields_blocks f4 f2 h4 h2)

private theorem ppavPosAssemble_D (f4:ppavNormData4 Deg) (f2:ppavNormData2 Deg)
    (r:Fin 6) (i:Fin 10) (n:Fin 6) (hi:d5BlockLabel i=n) (a:Fin 3) (v:PV)
    (f:M (Deg n)) (hf:ppavNormFields Deg f4 f2 r i=f.val):
    (ppavNegativeGauge r i v)⁻¹*ppavRectMatrixD a (ppavPosAssemble f4 f2) v r i=
      (D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a f).val v:=by
  unfold ppavPosAssemble
  rw [ppavPositiveRaw_D _ (ppavNormFields_smooth Deg f4 f2),hf,hi,
    ←mul_assoc,inv_mul_cancel₀ (ppavNegativeGauge_ne r i v),one_mul,ppavFixedRectD_apply]

private theorem ppavNegAssemble_D (f4:ppavNormData4 (fun n=>-Deg n)) (f2:ppavNormData2 (fun n=>-Deg n))
    (r:Fin 6) (i:Fin 10) (n:Fin 6) (hi:d5BlockLabel i=n) (a:Fin 3) (v:PV)
    (f:M (-Deg n)) (hf:ppavNormFields (fun n=>-Deg n) f4 f2 r i=f.val):
    ppavNegativeGauge r i v*ppavRectMatrixD a (ppavNegAssemble f4 f2) v i r=
      (D (-Deg n) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a f).val v:=by
  unfold ppavNegAssemble
  rw [ppavNegativeRaw_D _ (ppavNormFields_smooth _ f4 f2),hf,ppavNegativeDegrees_eq,ppavNegativeShift_eq,hi,
    ppavFixedRectD_apply]

end
end TruthMines.Results.WeakSemiregularityObstruction
