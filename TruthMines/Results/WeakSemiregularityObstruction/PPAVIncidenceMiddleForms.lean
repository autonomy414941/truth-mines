module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceAdjacentExact
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatThetaEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatNodeEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M₀" => ppavFixedRectSections (0 : Fin 3 → ℤ)

private def ppavMidWedge (j k a b:Fin 3):ℂ :=
  if a=j∧b=k then 1 else if a=k∧b=j then -1 else 0

private theorem ppavMidWedge_diag (j k a:Fin 3) (hjk:j≠k):ppavMidWedge j k a a=0 := by
  fin_cases j <;> fin_cases k <;> fin_cases a <;> simp [ppavMidWedge] at hjk ⊢

private theorem ppavMidWedge_anti (j k a b:Fin 3) (hjk:j≠k):
    ppavMidWedge j k a b= -ppavMidWedge j k b a := by
  fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [ppavMidWedge] at hjk ⊢

private theorem ppavMidWedge_swap (j k a b:Fin 3) (hjk:j≠k):
    ppavMidWedge k j a b= -ppavMidWedge j k a b := by
  fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [ppavMidWedge] at hjk ⊢

private theorem ppavMidWedge_closed {m n:ℕ} (j k:Fin 3) (hjk:j≠k) (F:PV→MidMat m n)
    (hS:ppavMidSmooth F) (hD:∀ a v,a≠j→a≠k→ppavRectMatrixD a F v=0):
    ∀ a b c v,ppavRectMatrixD a (fun v=>ppavMidWedge j k b c • F v) v-
      ppavRectMatrixD b (fun v=>ppavMidWedge j k a c • F v) v+
      ppavRectMatrixD c (fun v=>ppavMidWedge j k a b • F v) v=0 := by
  intro a b c v
  rw [ppavMidD_smul _ _ hS,ppavMidD_smul _ _ hS,ppavMidD_smul _ _ hS]
  by_cases hab:a=b
  · subst b
    rw [ppavMidWedge_diag j k a hjk]
    simp
  by_cases hbc:b=c
  · subst c
    rw [ppavMidWedge_diag j k b hjk]
    simp
  by_cases hac:a=c
  · subst c
    rw [ppavMidWedge_diag j k a hjk,ppavMidWedge_anti j k b a hjk,neg_smul]
    simp
  fin_cases j <;> fin_cases k <;>
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [ppavMidWedge,hD] at hjk hab hbc hac ⊢

private def ppavMidUField (r:Fin 6) (v:PV):MidU :=
  ppavIncidenceRawOf r (d5NodeNext r) v-ppavIncidenceRawOf r r v

private theorem ppavMidUField_smooth (r:Fin 6):ppavMidSmooth (ppavMidUField r) :=
  ppavMidSmooth_sub _ _ (ppavIncidenceRawOf_smooth r _) (ppavIncidenceRawOf_smooth r r)

private theorem ppavMidUField_deck (r:Fin 6) (v:PV) (L:LL):
    ppavMidUField r (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*ppavMidUField r v := by
  unfold ppavMidUField
  rw [Matrix.sub_mul,Matrix.mul_sub,ppavIncidenceRawOf_deck,ppavIncidenceRawOf_deck]

private theorem ppavMidUField_inactive (r:Fin 6) (a:Fin 3) (v:PV)
    (ha:a≠d5ProbeDir r) (hb:a≠d5ProbeDir (d5NodeNext r)):
    ppavRectMatrixD a (ppavMidUField r) v=0 := by
  unfold ppavMidUField
  rw [ppavMidD_sub _ _ (ppavIncidenceRawOf_smooth r _) (ppavIncidenceRawOf_smooth r r),
    ppavIncidenceRawOf_inactive r _ a hb,ppavIncidenceRawOf_inactive r r a ha]
  simp

private def ppavMidBResidual (r:Fin 6) (v:PV):MidB :=
  ppavG0 v*(ppavIncidenceRawOf r r v-ppavIncidenceRawOf r (d5NodeNext r) v)

private theorem ppavMidBResidual_smooth (r:Fin 6):ppavMidSmooth (ppavMidBResidual r) :=
  ppavMidSmooth_mul _ _ ppavMidG0_smooth (ppavMidSmooth_sub _ _
    (ppavIncidenceRawOf_smooth r r) (ppavIncidenceRawOf_smooth r _))

private theorem ppavMidBResidual_deck (r:Fin 6):ppavFlatBEquivariant (ppavMidBResidual r) := by
  intro v L
  unfold ppavMidBResidual
  rw [Matrix.mul_assoc,Matrix.sub_mul,ppavIncidenceRawOf_deck,ppavIncidenceRawOf_deck,←Matrix.mul_sub,
    ←Matrix.mul_assoc,ppavG0_intertwine_JE10,Matrix.mul_assoc]

private theorem ppavMidBResidual_inactive (r:Fin 6) (a:Fin 3) (v:PV)
    (ha:a≠d5ProbeDir r) (hb:a≠d5ProbeDir (d5NodeNext r)):
    ppavRectMatrixD a (ppavMidBResidual r) v=0 := by
  unfold ppavMidBResidual
  rw [ppavRectMatrixD_mul a _ _ _
    (fun i j=>(ppavMidG0_smooth i j).differentiable (by simp) v)
    (fun i j=>(ppavMidSmooth_sub _ _ (ppavIncidenceRawOf_smooth r r) (ppavIncidenceRawOf_smooth r _) i j).differentiable (by simp) v),
    ppavMidG0_D,ppavMidD_sub _ _ (ppavIncidenceRawOf_smooth r r) (ppavIncidenceRawOf_smooth r _),
    ppavIncidenceRawOf_inactive r r a ha,ppavIncidenceRawOf_inactive r _ a hb]
  simp
  change (0:PositiveMat)*(ppavIncidenceRawOf r r v-ppavIncidenceRawOf r (d5NodeNext r) v)=0
  exact Matrix.zero_mul _

private theorem ppavMidBResidual_mean (r t:Fin 6) (c:ℂ):
    ppavTraceMean 0 1 2 (ppavBSection (fun v=>c • ppavMidBResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidBResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidBResidual_deck]) t t)=0 := by
  let F:=ppavBSection (fun v=>c • ppavMidBResidual r v)
      (ppavMidSmooth_smul _ c (ppavMidBResidual_smooth r))
      (by intro v L;rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidBResidual_deck]) t t
  change ppavTraceMean 0 1 2 F=0
  by_cases h:t=r
  · subst t
    have he:F=c • (ppavIncidenceTraceOf r r-ppavIncidenceTraceOf r (d5NodeNext r)) := by
      apply Subtype.ext;funext v
      change ppavBGauge r r v*(c • ppavMidBResidual r v:MidB) r r=
        c*((ppavIncidenceTraceOf r r).val v-(ppavIncidenceTraceOf r (d5NodeNext r)).val v)
      rw [ppavBGauge_diag,one_mul,Matrix.smul_apply,smul_eq_mul,ppavMidBResidual,Matrix.mul_sub,Matrix.sub_apply,
        ppavIncidenceTraceOf_value,ppavIncidenceTraceOf_value]
    rw [he,map_smul,map_sub,ppavIncidenceTraceOf_mean r r (Or.inl rfl),
      ppavIncidenceTraceOf_mean r _ (Or.inr rfl),sub_self,smul_zero]
  · have he:F=0:=by
      apply Subtype.ext;funext v
      change ppavBGauge t t v*(c • ppavMidBResidual r v:MidB) t t=0
      rw [ppavBGauge_diag,one_mul,Matrix.smul_apply,smul_eq_mul,ppavMidBResidual,Matrix.mul_sub,Matrix.sub_apply,
        ppavIncidenceG_RawOf_offcol r r t h v t,ppavIncidenceG_RawOf_offcol r _ t h v t,sub_self,mul_zero]
    rw [he,map_zero]

private theorem ppavMidAdjacent_wedge (r m n:Fin 6) (h:d5ProbeDir m≠d5ProbeDir n):
    ∃ W:Fin 3→PV→MidA,(∀ a,ppavMidSmooth (W a)) ∧ (∀ a,ppavAFlatEquivariant (W a)) ∧
      ∀ a b v,ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v=
        ppavMidWedge (d5ProbeDir m) (d5ProbeDir n) a b •
          (ppavIncidenceRawOf r m v*ppavIncidenceGTarget r n v) := by
  obtain ⟨W,hS,hE,hD⟩:=ppavIncidenceAdjacent_exact r m n h
  refine ⟨W,hS,hE,fun a b v=>?_⟩
  rw [hD]
  unfold ppavMidWedge
  split
  · simp
  · split <;> simp

end
end TruthMines.Results.WeakSemiregularityObstruction
