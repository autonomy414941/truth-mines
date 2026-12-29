module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorFamily

/-!
# Linearity of the central forty-eight family
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
noncomputable section
local notation "PV" => AbelianCover 3

private theorem ppavDetectCombo_add {ι:Type} [Fintype ι] {n:ℕ}
    (c d:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n) (a b:Fin 3) (v:PV):
    ppavDetectCombo (fun t=>c t+d t) j k F a b v=
      ppavDetectCombo c j k F a b v+ppavDetectCombo d j k F a b v :=by
  unfold ppavDetectCombo
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_mul,add_smul]

private theorem ppavDetectCombo_smul {ι:Type} [Fintype ι] {n:ℕ}
    (z:ℂ) (c:ι→ℂ) (j k:ι→Fin 3) (F:ι→PV→DetectMat n) (a b:Fin 3) (v:PV):
    ppavDetectCombo (fun t=>z*c t) j k F a b v=z • ppavDetectCombo c j k F a b v :=by
  unfold ppavDetectCombo
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_assoc,mul_smul]

private def ppavDetectC_A_linear:(Fin 48→ℂ)→ₗ[ℂ](Fin 3→Fin 3→PV→DetectMat 10) where
  toFun:=ppavDetectC_A
  map_add' c d:=by
    funext a b v
    change ppavDetectC_A (c+d) a b v=ppavDetectC_A c a b v+ppavDetectC_A d a b v
    unfold ppavDetectC_A ppavDetectADiag ppavDetectAEdges
    simp only [Pi.add_apply]
    rw [ppavDetectCombo_add,ppavDetectCombo_add]
    abel
  map_smul' z c:=by
    funext a b v
    change ppavDetectC_A (z • c) a b v=z • ppavDetectC_A c a b v
    unfold ppavDetectC_A ppavDetectADiag ppavDetectAEdges
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [ppavDetectCombo_smul,ppavDetectCombo_smul,smul_add]

private def ppavDetectC_B_linear:(Fin 48→ℂ)→ₗ[ℂ](Fin 3→Fin 3→PV→DetectMat 6) where
  toFun:=ppavDetectC_B
  map_add' c d:=by
    funext a b v
    change ppavDetectC_B (c+d) a b v=ppavDetectC_B c a b v+ppavDetectC_B d a b v
    unfold ppavDetectC_B ppavDetectBDiag
    simp only [Pi.add_apply]
    rw [ppavDetectCombo_add]
  map_smul' z c:=by
    funext a b v
    change ppavDetectC_B (z • c) a b v=z • ppavDetectC_B c a b v
    unfold ppavDetectC_B ppavDetectBDiag
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [ppavDetectCombo_smul]

end
end TruthMines.Results.WeakSemiregularityObstruction
