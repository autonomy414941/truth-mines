module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceAdjacentExact
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatThetaEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVFlatNodeEnd
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Central symmetric mixed middle cohomological relation

Each original node joins two different active axes. Opposite normalized
incidence corrections give the matching diagonal trace means on its two
theta components and cancel the node trace. The genuine off-diagonal
terms are exact by the positive active oscillator. Combining the two
opposite nodes supplies the symmetric mixed relation on all three axes.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

/-- A true raw two-term middle relation with the original smoothness,
automorphy, alternating cochains, and native rectangular differential. -/
private def ppavMidRelation (C:Fin 3→Fin 3→MidA):Prop :=
  ∃ U:Fin 3→Fin 3→PV→MidU,∃ WA:Fin 3→PV→MidA,∃ WB:Fin 3→PV→MidB,
    (∀ a b,ppavMidSmooth (U a b)) ∧
    (∀ a b (v:PV) (L:LL),U a b (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*U a b v) ∧
    (∀ a v,U a a v=0) ∧ (∀ a b v,U a b v= -U b a v) ∧
    (∀ a b c v,ppavRectMatrixD a (U b c) v-ppavRectMatrixD b (U a c) v+
      ppavRectMatrixD c (U a b) v=0) ∧
    (∀ a,ppavMidSmooth (WA a)) ∧ (∀ a,ppavAFlatEquivariant (WA a)) ∧
    (∀ a,ppavMidSmooth (WB a)) ∧ (∀ a,ppavFlatBEquivariant (WB a)) ∧
    (∀ a b v,ppavRectMatrixD a (WA b) v-ppavRectMatrixD b (WA a) v+U a b v*ppavG0 v=C a b) ∧
    (∀ a b v,ppavRectMatrixD a (WB b) v-ppavRectMatrixD b (WB a) v+ppavG0 v*U a b v=0)

private theorem ppavMidEdge_relation (r:Fin 6):
    ppavMidRelation (fun a b=>ppavMidWedge (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) a b • ppavMidTarget r) := by
  let j:=d5ProbeDir r
  let k:=d5ProbeDir (d5NodeNext r)
  have hjk:j≠k:=ppavMidAxis_next_ne r
  let E:=ppavMidWedge j k
  let U a b v:=E a b • ppavMidUField r v
  have hUs (a b:Fin 3):ppavMidSmooth (U a b):=ppavMidSmooth_smul _ _ (ppavMidUField_smooth r)
  have hUe (a b:Fin 3) (v:PV) (L:LL):U a b (v+ppavZCoord L.val)*ppavJ6 L=ppavJE10 L v*U a b v:=by
    change (E a b • ppavMidUField r (v+ppavZCoord L.val))*ppavJ6 L=ppavJE10 L v*(E a b • ppavMidUField r v)
    rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidUField_deck]
  have hUd (a:Fin 3) (v:PV):U a a v=0:=by
    change E a a • ppavMidUField r v=0
    dsimp only [E]
    rw [ppavMidWedge_diag j k a hjk,zero_smul]
  have hUa (a b:Fin 3) (v:PV):U a b v= -U b a v:=by
    change E a b • ppavMidUField r v= -(E b a • ppavMidUField r v)
    dsimp only [E]
    rw [ppavMidWedge_anti j k a b hjk,neg_smul]
  have hUc (a b c:Fin 3) (v:PV):ppavRectMatrixD a (U b c) v-ppavRectMatrixD b (U a c) v+
      ppavRectMatrixD c (U a b) v=0:=
    ppavMidWedge_closed j k hjk _ (ppavMidUField_smooth r) (ppavMidUField_inactive r) a b c v
  let A a b v:=E a b • ppavMidAResidual r v
  have hAs (a b:Fin 3):ppavMidSmooth (A a b):=ppavMidSmooth_smul _ _ (ppavMidAResidual_smooth r)
  have hAe (a b:Fin 3):ppavAFlatEquivariant (A a b):=by
    intro v L
    change (E a b • ppavMidAResidual r (v+ppavZCoord L.val))*ppavJE10 L v=ppavJE10 L v*(E a b • ppavMidAResidual r v)
    rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidAResidual_deck]
  have hAd (a b:Fin 3) (v:PV):ppavAFlatDiagonal (A a b v):=by
    intro i ℓ h
    change (E a b • ppavMidAResidual r v) i ℓ=0
    rw [Matrix.smul_apply,smul_eq_mul,ppavMidAResidual_diag r v i ℓ h,mul_zero]
  have hA0 (a:Fin 3) (v:PV):A a a v=0:=by
    change E a a • ppavMidAResidual r v=0
    dsimp only [E]
    rw [ppavMidWedge_diag j k a hjk,zero_smul]
  have hAa (a b:Fin 3) (v:PV):A a b v= -A b a v:=by
    change E a b • ppavMidAResidual r v= -(E b a • ppavMidAResidual r v)
    dsimp only [E]
    rw [ppavMidWedge_anti j k a b hjk,neg_smul]
  have hAc (a b c:Fin 3) (v:PV):ppavRectMatrixD a (A b c) v-ppavRectMatrixD b (A a c) v+
      ppavRectMatrixD c (A a b) v=0:=
    ppavMidWedge_closed j k hjk _ (ppavMidAResidual_smooth r) (ppavMidAResidual_inactive r) a b c v
  obtain ⟨X,hXs,hXe,hXd,hX⟩:=ppavAFlat_exact_two A hAs hAe hAd hA0 hAa hAc
    (fun t ht a b=>ppavMidAResidual_mean1 r t ht (E a b))
    (fun t ht a b=>ppavMidAResidual_mean2 r t ht (E a b))
  obtain ⟨W1,hW1s,hW1e,hW1⟩:=ppavMidAdjacent_wedge r (d5NodeNext r) r (Ne.symm hjk)
  obtain ⟨W0,hW0s,hW0e,hW0⟩:=ppavMidAdjacent_wedge r r (d5NodeNext r) hjk
  let WA a v:=X a v+W1 a v+W0 a v
  have hWAs (a:Fin 3):ppavMidSmooth (WA a):=
    ppavMidSmooth_add _ _ (ppavMidSmooth_add _ _ (hXs a) (hW1s a)) (hW0s a)
  have hWAe (a:Fin 3):ppavAFlatEquivariant (WA a):=by
    intro v L
    change (X a (v+ppavZCoord L.val)+W1 a (v+ppavZCoord L.val)+W0 a (v+ppavZCoord L.val))*ppavJE10 L v=
      ppavJE10 L v*(X a v+W1 a v+W0 a v)
    rw [Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hXe,hW1e,hW0e]
  let B a b v:=E a b • ppavMidBResidual r v
  have hBs (a b:Fin 3):ppavMidSmooth (B a b):=ppavMidSmooth_smul _ _ (ppavMidBResidual_smooth r)
  have hBe (a b:Fin 3):ppavFlatBEquivariant (B a b):=by
    intro v L
    change (E a b • ppavMidBResidual r (v+ppavZCoord L.val))*ppavJ6 L=ppavJ6 L*(E a b • ppavMidBResidual r v)
    rw [Matrix.smul_mul,Matrix.mul_smul,ppavMidBResidual_deck]
  have hB0 (a:Fin 3) (v:PV):B a a v=0:=by
    change E a a • ppavMidBResidual r v=0
    dsimp only [E]
    rw [ppavMidWedge_diag j k a hjk,zero_smul]
  have hBa (a b:Fin 3) (v:PV):B a b v= -B b a v:=by
    change E a b • ppavMidBResidual r v= -(E b a • ppavMidBResidual r v)
    dsimp only [E]
    rw [ppavMidWedge_anti j k a b hjk,neg_smul]
  have hBc (a b c:Fin 3) (v:PV):ppavRectMatrixD a (B b c) v-ppavRectMatrixD b (B a c) v+
      ppavRectMatrixD c (B a b) v=0:=
    ppavMidWedge_closed j k hjk _ (ppavMidBResidual_smooth r) (ppavMidBResidual_inactive r) a b c v
  obtain ⟨WB,hWBs,hWBe,hWB⟩:=ppavFlatB_rep_two B hBs hBe hB0 hBa hBc
  have hWB' (a b:Fin 3) (v:PV):ppavRectMatrixD a (WB b) v-ppavRectMatrixD b (WB a) v=B a b v:=by
    have h:=hWB a b v
    have hz:Matrix.diagonal (fun t=>ppavTraceMean 0 1 2 (ppavBSection (B a b) (hBs a b) (hBe a b) t t))=0:=by
      ext t s
      rw [Matrix.diagonal_apply]
      split
      · exact ppavMidBResidual_mean r t (E a b)
      · rfl
    rw [hz] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨U,WA,WB,hUs,hUe,hUd,hUa,hUc,hWAs,hWAe,hWBs,hWBe,fun a b v=>?_,fun a b v=>?_⟩
  · have hsum:ppavRectMatrixD a (WA b) v-ppavRectMatrixD b (WA a) v=
        (ppavRectMatrixD a (X b) v-ppavRectMatrixD b (X a) v)+
        (ppavRectMatrixD a (W1 b) v-ppavRectMatrixD b (W1 a) v)+
        (ppavRectMatrixD a (W0 b) v-ppavRectMatrixD b (W0 a) v):=by
      dsimp only [WA]
      rw [ppavMidD_add _ _ (ppavMidSmooth_add _ _ (hXs b) (hW1s b)) (hW0s b),
        ppavMidD_add _ _ (hXs b) (hW1s b),
        ppavMidD_add _ _ (ppavMidSmooth_add _ _ (hXs a) (hW1s a)) (hW0s a),
        ppavMidD_add _ _ (hXs a) (hW1s a)]
      abel
    rw [hsum,hX,hW1,hW0]
    change E a b • ppavMidAResidual r v+
      ppavMidWedge k j a b • (ppavIncidenceRawOf r (d5NodeNext r) v*ppavIncidenceGTarget r r v)+
      E a b • (ppavIncidenceRawOf r r v*ppavIncidenceGTarget r (d5NodeNext r) v)+
      (E a b • ppavMidUField r v)*ppavG0 v=E a b • ppavMidTarget r
    rw [ppavMidWedge_swap j k a b hjk,neg_smul,Matrix.smul_mul]
    unfold ppavMidAResidual ppavMidSelf ppavMidUField
    rw [Matrix.sub_mul,ppavMidRaw_G_decomp r (d5NodeNext r),ppavMidRaw_G_decomp r r]
    simp only [smul_sub,smul_add,E]
    abel
  · rw [hWB']
    change E a b • ppavMidBResidual r v+ppavG0 v*(E a b • ppavMidUField r v)=0
    rw [Matrix.mul_smul]
    unfold ppavMidBResidual ppavMidUField
    rw [Matrix.mul_sub,Matrix.mul_sub]
    simp only [smul_sub]
    abel

private theorem ppavMidRelation_add (C C':Fin 3→Fin 3→MidA)
    (h:ppavMidRelation C) (h':ppavMidRelation C') : ppavMidRelation (fun a b=>C a b+C' a b) := by
  obtain ⟨U,WA,WB,hUs,hUe,hUd,hUa,hUc,hWAs,hWAe,hWBs,hWBe,hA,hB⟩:=h
  obtain ⟨U',WA',WB',hUs',hUe',hUd',hUa',hUc',hWAs',hWAe',hWBs',hWBe',hA',hB'⟩:=h'
  refine ⟨fun a b v=>U a b v+U' a b v,fun a v=>WA a v+WA' a v,fun a v=>WB a v+WB' a v,
    fun a b=>ppavMidSmooth_add _ _ (hUs a b) (hUs' a b),fun a b v L=>?_,
    fun a v=>?_,fun a b v=>?_,fun a b c v=>?_,
    fun a=>ppavMidSmooth_add _ _ (hWAs a) (hWAs' a),fun a v L=>?_,
    fun a=>ppavMidSmooth_add _ _ (hWBs a) (hWBs' a),fun a v L=>?_,fun a b v=>?_,fun a b v=>?_⟩
  · rw [Matrix.add_mul,Matrix.mul_add,hUe,hUe']
  · change U a a v+U' a a v=0
    rw [hUd,hUd',add_zero]
  · change U a b v+U' a b v= -(U b a v+U' b a v)
    rw [hUa,hUa',neg_add]
  · rw [ppavMidD_add _ _ (hUs b c) (hUs' b c),ppavMidD_add _ _ (hUs a c) (hUs' a c),
      ppavMidD_add _ _ (hUs a b) (hUs' a b)]
    calc
      _=(ppavRectMatrixD a (U b c) v-ppavRectMatrixD b (U a c) v+ppavRectMatrixD c (U a b) v)+
        (ppavRectMatrixD a (U' b c) v-ppavRectMatrixD b (U' a c) v+ppavRectMatrixD c (U' a b) v):=by abel
      _=0:=by rw [hUc,hUc',add_zero]
  · rw [Matrix.add_mul,Matrix.mul_add,hWAe,hWAe']
  · rw [Matrix.add_mul,Matrix.mul_add,hWBe,hWBe']
  · rw [ppavMidD_add _ _ (hWAs b) (hWAs' b),ppavMidD_add _ _ (hWAs a) (hWAs' a),Matrix.add_mul]
    calc
      _=(ppavRectMatrixD a (WA b) v-ppavRectMatrixD b (WA a) v+U a b v*ppavG0 v)+
        (ppavRectMatrixD a (WA' b) v-ppavRectMatrixD b (WA' a) v+U' a b v*ppavG0 v):=by abel
      _=_:=by rw [hA,hA']
  · rw [ppavMidD_add _ _ (hWBs b) (hWBs' b),ppavMidD_add _ _ (hWBs a) (hWBs' a),Matrix.mul_add]
    calc
      _=(ppavRectMatrixD a (WB b) v-ppavRectMatrixD b (WB a) v+ppavG0 v*U a b v)+
        (ppavRectMatrixD a (WB' b) v-ppavRectMatrixD b (WB' a) v+ppavG0 v*U' a b v):=by abel
      _=0:=by rw [hB,hB',add_zero]

private def ppavMidGlobalTarget (a b:Fin 3):MidA :=
  Matrix.diagonal (fun i=>if d5ProbeDir (d5BlockLabel i)=b then d5BlockScale (d5BlockLabel i)
    else if d5ProbeDir (d5BlockLabel i)=a then -d5BlockScale (d5BlockLabel i) else 0)

private theorem ppavMidLabel_table (i:Fin 10):d5BlockLabel i=![0,1,1,2,2,3,4,4,5,5] i := by
  fin_cases i <;> decide

private theorem ppavMidTarget_pair (r:Fin 6) (hr:r=0∨r=1∨r=2):
    ppavMidTarget r+ppavMidTarget (r+3)=ppavMidGlobalTarget (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) := by
  ext i j
  by_cases h:i=j
  · subst j
    rw [Matrix.add_apply,ppavMidTarget_value,ppavMidTarget_value,ppavMidGlobalTarget,Matrix.diagonal_apply_eq,
      ppavMidLabel_table]
    rcases hr with h|h|h <;> subst r <;> fin_cases i <;>
      norm_num [d5ProbeDir,d5NodeNext,d5BlockScale]
  · rw [Matrix.add_apply,ppavMidTarget_off r i j h,ppavMidTarget_off (r+3) i j h,
      ppavMidGlobalTarget,Matrix.diagonal_apply_ne _ h,add_zero]

private theorem ppavMidGlobalTarget_swap (a b:Fin 3) (h:a≠b):
    ppavMidGlobalTarget b a= -ppavMidGlobalTarget a b := by
  unfold ppavMidGlobalTarget
  rw [Matrix.diagonal_neg]
  congr 1
  funext i
  by_cases ha:d5ProbeDir (d5BlockLabel i)=a <;> by_cases hb:d5ProbeDir (d5BlockLabel i)=b
  · exact False.elim (h (ha.symm.trans hb))
  all_goals simp [ha,hb,h,Ne.symm h]

private theorem ppavMidSymmetric_forward (r:Fin 6) (hr:r=0∨r=1∨r=2):
    ppavMidRelation (fun a b=>ppavMidWedge (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) a b •
      ppavMidGlobalTarget (d5ProbeDir r) (d5ProbeDir (d5NodeNext r))) := by
  have h:=ppavMidRelation_add _ _ (ppavMidEdge_relation r) (ppavMidEdge_relation (r+3))
  have h1:d5ProbeDir (r+3)=d5ProbeDir r:=by rcases hr with h|h|h <;> subst r <;> decide
  have h2:d5ProbeDir (d5NodeNext (r+3))=d5ProbeDir (d5NodeNext r):=by
    rcases hr with h|h|h <;> subst r <;> decide
  have he:(fun a b=>ppavMidWedge (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) a b • ppavMidTarget r+
      ppavMidWedge (d5ProbeDir (r+3)) (d5ProbeDir (d5NodeNext (r+3))) a b • ppavMidTarget (r+3))=
      fun a b=>ppavMidWedge (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) a b •
      ppavMidGlobalTarget (d5ProbeDir r) (d5ProbeDir (d5NodeNext r)) := by
    funext a b
    rw [h1,h2,←smul_add,ppavMidTarget_pair r hr]
  exact he ▸ h

/-- The complete central symmetric mixed middle relation, with the actual
scale factors on all six components and zero target on the node bundle. -/
private theorem ppavMidSymmetric_relation (a b:Fin 3) (hab:a≠b):
    ppavMidRelation (fun i j=>ppavMidWedge a b i j • ppavMidGlobalTarget a b) := by
  have hswap (a b:Fin 3) (h:a≠b):
      (fun i j=>ppavMidWedge b a i j • ppavMidGlobalTarget b a)=
      (fun i j=>ppavMidWedge a b i j • ppavMidGlobalTarget a b):=by
    funext i j
    rw [ppavMidWedge_swap a b i j h,ppavMidGlobalTarget_swap a b h,neg_smul,smul_neg,neg_neg]
  fin_cases a <;> fin_cases b <;> try contradiction
  · exact ppavMidSymmetric_forward 0 (Or.inl rfl)
  · exact hswap 2 0 (by decide) ▸ ppavMidSymmetric_forward 2 (Or.inr (Or.inr rfl))
  · exact hswap 0 1 (by decide) ▸ ppavMidSymmetric_forward 0 (Or.inl rfl)
  · exact ppavMidSymmetric_forward 1 (Or.inr (Or.inl rfl))
  · exact ppavMidSymmetric_forward 2 (Or.inr (Or.inr rfl))
  · exact hswap 1 2 (by decide) ▸ ppavMidSymmetric_forward 1 (Or.inr (Or.inl rfl))

end
end TruthMines.Results.WeakSemiregularityObstruction
