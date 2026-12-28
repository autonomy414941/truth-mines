module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceHomFamilies
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormReduction
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormAssembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormArrays
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity

/-!
# All actual central positive and negative Hom representatives

The local rectangular primitives are assembled without changing
the original bundle, the true differential, or the lattice action.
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

private def ppavIncSelect (f4:∀ r n:Fin 6,d5RectDegree n=4→ℂ)
    (f2:∀ r n:Fin 6,d5RectDegree n=2→ℂ) (r n:Fin 6):ℂ :=
  if h:d5RectDegree n=4 then f4 r n h else f2 r n ((d5ActualCurve_degree_cases n).resolve_left h)

private theorem ppavIncSelect4 (f4 f2) (r n:Fin 6) (h:d5RectDegree n=4):
    ppavIncSelect f4 f2 r n=f4 r n h:=by simp [ppavIncSelect,h]
private theorem ppavIncSelect2 (f4 f2) (r n:Fin 6) (h:d5RectDegree n=2):
    ppavIncSelect f4 f2 r n=f2 r n h:=by
  have hn:d5RectDegree n≠4:=by rw [h];decide
  simp [ppavIncSelect,hn]

private theorem ppavIncSelect_zero (f4 f2)
    (h4:∀ r n hd,¬(n=r∨n=d5NodeNext r)→f4 r n hd=0)
    (h2:∀ r n hd,¬(n=r∨n=d5NodeNext r)→f2 r n hd=0)
    (r n:Fin 6) (h:¬(n=r∨n=d5NodeNext r)):ppavIncSelect f4 f2 r n=0:=by
  unfold ppavIncSelect
  split
  · exact h4 _ _ _ h
  · exact h2 _ _ _ h

private theorem ppavPosCancel (r:Fin 6) (i:Fin 10) (v:PV) (x a:ℂ)
    (h:(ppavNegativeGauge r i v)⁻¹*x=a*ppavGNormalized r i v):x=a*ppavG0 v r i:=by
  calc
    x=ppavNegativeGauge r i v*((ppavNegativeGauge r i v)⁻¹*x):=by
      rw [←mul_assoc,mul_inv_cancel₀ (ppavNegativeGauge_ne r i v),one_mul]
    _=a*(ppavNegativeGauge r i v*ppavGNormalized r i v):=by rw [h];ring
    _=_:=by rw [ppavGNormalized_product]

private theorem ppavPosCancel1
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (w4:ppavNormData4 Deg) (w2:ppavNormData2 Deg) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n)
    (a:Fin 3) (v:PV) (f:M (Deg n)) (hf:ppavNormFields Deg w4 w2 r i=f.val) (c:ℂ)
    (h:ppavPosNorm1 F hS hE r n i hi a-D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a f=
      c • ppavGBlock r n i hi):
    F a v r i-ppavRectMatrixD a (ppavPosAssemble w4 w2) v r i=c*ppavG0 v r i :=by
  apply ppavPosCancel r i v _ c
  have he:=congrArg (fun x:M (Deg n)=>x.val v) h
  change (ppavNegativeGauge r i v)⁻¹*F a v r i-
    (D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a f).val v=
    c*ppavGNormalized r i v at he
  rw [←ppavPosAssemble_D w4 w2 r i n hi a v f hf,←mul_sub] at he
  exact he

private theorem ppavPosCancel2
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b)) (hE:∀ a b,ppavPosDeck (F a b))
    (w4:Fin 3→ppavNormData4 Deg) (w2:Fin 3→ppavNormData2 Deg) (r n:Fin 6) (i:Fin 10)
    (hi:d5BlockLabel i=n) (a b:Fin 3) (v:PV) (f:Fin 3→M (Deg n))
    (hf:∀ a,ppavNormFields Deg (w4 a) (w2 a) r i=(f a).val) (c:ℂ)
    (h:ppavPosNorm2 F hS hE r n i hi a b-
      (D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a (f b)-
        D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) b (f a))=c • ppavGBlock r n i hi):
    F a b v r i-(ppavRectMatrixD a (ppavPosAssemble (w4 b) (w2 b)) v-
      ppavRectMatrixD b (ppavPosAssemble (w4 a) (w2 a)) v) r i=c*ppavG0 v r i:=by
  apply ppavPosCancel r i v _ c
  have he:=congrArg (fun x:M (Deg n)=>x.val v) h
  change (ppavNegativeGauge r i v)⁻¹*F a b v r i-
    ((D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a (f b)).val v-
      (D (Deg n) (fun j=>d5BlockWeight n j (d5NodePointB r)) b (f a)).val v)=
    c*ppavGNormalized r i v at he
  rw [←ppavPosAssemble_D (w4 b) (w2 b) r i n hi a v (f b) (hf b),
    ←ppavPosAssemble_D (w4 a) (w2 a) r i n hi b v (f a) (hf a),←mul_sub,←mul_sub] at he
  exact he

private theorem ppavNegCancel2
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b)) (hE:∀ a b,ppavNegDeck (F a b))
    (w4:Fin 3→ppavNormData4 (fun n=>-Deg n)) (w2:Fin 3→ppavNormData2 (fun n=>-Deg n))
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a b:Fin 3) (v:PV) (f:Fin 3→M (-Deg n))
    (hf:∀ a,ppavNormFields _ (w4 a) (w2 a) r i=(f a).val) (c:ℂ) (G:M (-Deg n))
    (hG:G.val v=ppavNegativeNormalized (ppavIncidenceRawOf r n) r i v)
    (h:ppavNegNorm2 F hS hE r n i hi a b-
      (D (-Deg n) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a (f b)-
        D (-Deg n) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) b (f a))=c • G):
    F a b v i r-(ppavRectMatrixD a (ppavNegAssemble (w4 b) (w2 b)) v-
      ppavRectMatrixD b (ppavNegAssemble (w4 a) (w2 a)) v) i r=c*ppavIncidenceRawOf r n v i r:=by
  apply mul_left_cancel₀ (ppavNegativeGauge_ne r i v)
  have he:=congrArg (fun x:M (-Deg n)=>x.val v) h
  change ppavNegativeGauge r i v*F a b v i r-
    ((D (-Deg n) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) a (f b)).val v-
      (D (-Deg n) (-(fun j=>d5BlockWeight n j (d5NodePointB r))) b (f a)).val v)=c*G.val v at he
  rw [←ppavNegAssemble_D (w4 b) (w2 b) r i n hi a v (f b) (hf b),
    ←ppavNegAssemble_D (w4 a) (w2 a) r i n hi b v (f a) (hf a),←mul_sub,←mul_sub,hG] at he
  change ppavNegativeGauge r i v*(F a b v i r-_) = _
  rw [he]
  change c*(ppavNegativeGauge r i v*ppavIncidenceRawOf r n v i r)=_
  ring

private theorem ppavNegRepresentative4_raw (r n:Fin 6) (hd:d5RectDegree n=4) (v:PV):
    (ppavIncidenceNegative4Representative r n).val v=
      ppavNegativeNormalized (ppavIncidenceRawOf r n) r (d5RowStart n) v:=by
  simpa [ppavIncidenceRawOf,hd] using (ppavIncidenceRaw4_normalized r n v).symm

private theorem ppavNegRepresentative2_raw (r n:Fin 6) (hd:d5RectDegree n=2) (v:PV):
    (ppavIncidenceNegative2Representative r n hd).1.val v=
      ppavNegativeNormalized (ppavIncidenceRawOf r n) r (d5RowPairIndex n 0) v ∧
    (ppavIncidenceNegative2Representative r n hd).2.val v=
      ppavNegativeNormalized (ppavIncidenceRawOf r n) r (d5RowPairIndex n 1) v:=by
  have hn:d5RectDegree n≠4:=by rw [hd];decide
  have h:=ppavIncidenceRaw2_normalized r n hd v
  exact ⟨by simpa [ppavIncidenceRawOf,hn] using (congrArg Prod.fst h).symm,
    by simpa [ppavIncidenceRawOf,hn] using (congrArg Prod.snd h).symm⟩

/-- The positive degree-one representatives are the two transverse
components at each of the twelve genuine incidences. -/
private theorem ppavPosRaw1_representatives
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (hC:ppavRawClosed1 F):
    ∃ W:PV→MidMat 6 10,ppavMidSmooth W ∧ ppavPosDeck W∧∃ c d:IncCoord,
      ∀ a v,F a v-ppavRectMatrixD a W v=ppavPosClass1 c d a v :=by
  have h4 (r n:Fin 6) (hd:d5RectDegree n=4):=ppavPosNorm1_4 F hS hE hC r n hd
  have h2 (r n:Fin 6) (hd:d5RectDegree n=2):=ppavPosNorm1_2 F hS hE hC r n hd
  choose w4 hw4 s4 t4 hz4 he4 using h4
  choose w2 hw2 s2 t2 hz2 he2 using h2
  let s:=ppavIncSelect s4 s2
  let t:=ppavIncSelect t4 t2
  let c:IncCoord:=fun e=>s e.1 (ppavDetectFrom e)
  let d:IncCoord:=fun e=>t e.1 (ppavDetectFrom e)
  have hc (r n:Fin 6):ppavIncExtend c r n=s r n:=
    ppavIncExtend_from s (ppavIncSelect_zero s4 s2 (fun r n hd h=>(hz4 r n hd h).1)
      (fun r n hd h=>(hz2 r n hd h).1)) r n
  have ht (r n:Fin 6):ppavIncExtend d r n=t r n:=
    ppavIncExtend_from t (ppavIncSelect_zero t4 t2 (fun r n hd h=>(hz4 r n hd h).2)
      (fun r n hd h=>(hz2 r n hd h).2)) r n
  refine ⟨ppavPosAssemble w4 w2,ppavPosAssemble_smooth _ _,ppavPosAssemble_deck _ _ hw4 hw2,c,d,fun a v=>?_⟩
  ext r i
  rw [Matrix.sub_apply,ppavPosClass1_entry,hc,ht]
  let n:=d5BlockLabel i
  have hi:d5BlockLabel i=n:=rfl
  have hh:=ppavBlockLabel_index i
  change (d5RectDegree n=4∧i=d5RowStart n)∨(d5RectDegree n=2∧
    (i=d5RowPairIndex n 0∨i=d5RowPairIndex n 1)) at hh
  rcases hh with ⟨hd,he⟩|⟨hd,he|he⟩
  · change _=ppavPos1Coeff (d5ProbeDir n) (s r n) (t r n) a*_
    rw [show s r n=s4 r n hd from ppavIncSelect4 _ _ _ _ hd,
      show t r n=t4 r n hd from ppavIncSelect4 _ _ _ _ hd,he]
    exact ppavPosCancel1 F hS hE w4 w2 r n _ (d5RowStart_label n) a v (w4 r n hd)
      (ppavNormFields4_value _ _ _ r n hd) _ (he4 r n hd a)
  · change _=ppavPos1Coeff (d5ProbeDir n) (s r n) (t r n) a*_
    rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,
      show t r n=t2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavPosCancel1 F hS hE w4 w2 r n _ (d5RowPairIndex_label n hd 0) a v (w2 r n hd).1
      (ppavNormFields2₀_value _ _ _ r n hd) _ (congrArg Prod.fst (he2 r n hd a))
  · change _=ppavPos1Coeff (d5ProbeDir n) (s r n) (t r n) a*_
    rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,
      show t r n=t2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavPosCancel1 F hS hE w4 w2 r n _ (d5RowPairIndex_label n hd 1) a v (w2 r n hd).2
      (ppavNormFields2₁_value _ _ _ r n hd) _ (congrArg Prod.snd (he2 r n hd a))

private theorem ppavPosRaw2_representatives
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b)) (hE:∀ a b,ppavPosDeck (F a b))
    (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F):
    ∃ W:Fin 3→PV→MidMat 6 10,(∀ a,ppavMidSmooth (W a)) ∧ (∀ a,ppavPosDeck (W a))∧
      ∃ c:IncCoord,∀ a b v,F a b v-(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v)=ppavPosClass2 c a b v :=by
  have h4 (r n:Fin 6) (hd:d5RectDegree n=4):=ppavPosNorm2_4 F hS hE hC hA r n hd
  have h2 (r n:Fin 6) (hd:d5RectDegree n=2):=ppavPosNorm2_2 F hS hE hC hA r n hd
  choose w4 hw4 s4 hz4 he4 using h4
  choose w2 hw2 s2 hz2 he2 using h2
  let u4(a:Fin 3):ppavNormData4 Deg:=fun r n hd=>ppavNormSelect (d5ProbeDir n) (w4 r n hd) a
  let u2(a:Fin 3):ppavNormData2 Deg:=fun r n hd=>ppavNormSelect (d5ProbeDir n) (w2 r n hd) a
  let s:=ppavIncSelect s4 s2
  let c:IncCoord:=fun e=>s e.1 (ppavDetectFrom e)
  have hc (r n:Fin 6):ppavIncExtend c r n=s r n:=ppavIncExtend_from s (ppavIncSelect_zero s4 s2 hz4 hz2) r n
  refine ⟨fun a=>ppavPosAssemble (u4 a) (u2 a),fun a=>ppavPosAssemble_smooth _ _,
    fun a=>ppavPosAssemble_deck _ _ (fun r n hd=>ppavNormSelect_fixed _ _ (hw4 r n hd) _ a)
      (fun r n hd=>ppavNormSelect_fixed _ _ (hw2 r n hd) _ a),c,fun a b v=>?_⟩
  ext r i
  rw [Matrix.sub_apply,ppavPosClass2_entry,hc]
  let n:=d5BlockLabel i
  have hi:d5BlockLabel i=n:=rfl
  have hh:=ppavBlockLabel_index i
  change (d5RectDegree n=4∧i=d5RowStart n)∨(d5RectDegree n=2∧
    (i=d5RowPairIndex n 0∨i=d5RowPairIndex n 1)) at hh
  change _=ppavPos2Coeff (d5ProbeDir n) (s r n) a b*_
  rcases hh with ⟨hd,he⟩|⟨hd,he|he⟩
  · rw [show s r n=s4 r n hd from ppavIncSelect4 _ _ _ _ hd,he]
    exact ppavPosCancel2 F hS hE u4 u2 r n _ (d5RowStart_label n) a b v (fun a=>u4 a r n hd)
      (fun a=>ppavNormFields4_value _ _ _ r n hd) _ (he4 r n hd a b)
  · rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavPosCancel2 F hS hE u4 u2 r n _ (d5RowPairIndex_label n hd 0) a b v (fun a=>(u2 a r n hd).1)
      (fun a=>ppavNormFields2₀_value _ _ _ r n hd) _ (congrArg Prod.fst (he2 r n hd a b))
  · rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavPosCancel2 F hS hE u4 u2 r n _ (d5RowPairIndex_label n hd 1) a b v (fun a=>(u2 a r n hd).2)
      (fun a=>ppavNormFields2₁_value _ _ _ r n hd) _ (congrArg Prod.snd (he2 r n hd a b))

private theorem ppavNegRaw2_representatives
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b)) (hE:∀ a b,ppavNegDeck (F a b))
    (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F):
    ∃ W:Fin 3→PV→MidMat 10 6,(∀ a,ppavMidSmooth (W a)) ∧ (∀ a,ppavNegDeck (W a))∧
      ∃ c d:IncCoord,∀ a b v,F a b v-(ppavRectMatrixD a (W b) v-ppavRectMatrixD b (W a) v)=ppavNegClass2 c d a b v :=by
  have h4 (r n:Fin 6) (hd:d5RectDegree n=4):=ppavNegNorm2_4 F hS hE hC hA r n hd
  have h2 (r n:Fin 6) (hd:d5RectDegree n=2):=ppavNegNorm2_2 F hS hE hC hA r n hd
  choose w4 hw4 s4 t4 hz4 he4 using h4
  choose w2 hw2 s2 t2 hz2 he2 using h2
  let u4(a:Fin 3):ppavNormData4 (fun n=>-Deg n):=fun r n hd=>ppavNormSelect (d5ProbeDir n) (w4 r n hd) a
  let u2(a:Fin 3):ppavNormData2 (fun n=>-Deg n):=fun r n hd=>ppavNormSelect (d5ProbeDir n) (w2 r n hd) a
  let s:=ppavIncSelect s4 s2
  let t:=ppavIncSelect t4 t2
  let c:IncCoord:=fun e=>s e.1 (ppavDetectFrom e)
  let d:IncCoord:=fun e=>t e.1 (ppavDetectFrom e)
  have hc (r n:Fin 6):ppavIncExtend c r n=s r n:=
    ppavIncExtend_from s (ppavIncSelect_zero s4 s2 (fun r n hd h=>(hz4 r n hd h).1)
      (fun r n hd h=>(hz2 r n hd h).1)) r n
  have ht (r n:Fin 6):ppavIncExtend d r n=t r n:=
    ppavIncExtend_from t (ppavIncSelect_zero t4 t2 (fun r n hd h=>(hz4 r n hd h).2)
      (fun r n hd h=>(hz2 r n hd h).2)) r n
  refine ⟨fun a=>ppavNegAssemble (u4 a) (u2 a),fun a=>ppavNegAssemble_smooth _ _,
    fun a=>ppavNegAssemble_deck _ _ (fun r n hd=>ppavNormSelect_fixed _ _ (hw4 r n hd) _ a)
      (fun r n hd=>ppavNormSelect_fixed _ _ (hw2 r n hd) _ a),c,d,fun a b v=>?_⟩
  ext i r
  rw [Matrix.sub_apply,ppavNegClass2_entry,hc,ht]
  let n:=d5BlockLabel i
  have hi:d5BlockLabel i=n:=rfl
  have hh:=ppavBlockLabel_index i
  change (d5RectDegree n=4∧i=d5RowStart n)∨(d5RectDegree n=2∧
    (i=d5RowPairIndex n 0∨i=d5RowPairIndex n 1)) at hh
  change _=ppavNeg2Coeff (d5ProbeDir n) (s r n) (t r n) a b*ppavIncidenceRawOf r n v i r
  rcases hh with ⟨hd,he⟩|⟨hd,he|he⟩
  · rw [show s r n=s4 r n hd from ppavIncSelect4 _ _ _ _ hd,
      show t r n=t4 r n hd from ppavIncSelect4 _ _ _ _ hd,he]
    exact ppavNegCancel2 F hS hE u4 u2 r n _ (d5RowStart_label n) a b v (fun a=>u4 a r n hd)
      (fun a=>ppavNormFields4_value _ _ _ r n hd) _ _ (ppavNegRepresentative4_raw r n hd v) (he4 r n hd a b)
  · rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,
      show t r n=t2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavNegCancel2 F hS hE u4 u2 r n _ (d5RowPairIndex_label n hd 0) a b v (fun a=>(u2 a r n hd).1)
      (fun a=>ppavNormFields2₀_value _ _ _ r n hd) _ _ (ppavNegRepresentative2_raw r n hd v).1
      (congrArg Prod.fst (he2 r n hd a b))
  · rw [show s r n=s2 r n hd from ppavIncSelect2 _ _ _ _ hd,
      show t r n=t2 r n hd from ppavIncSelect2 _ _ _ _ hd,he]
    exact ppavNegCancel2 F hS hE u4 u2 r n _ (d5RowPairIndex_label n hd 1) a b v (fun a=>(u2 a r n hd).2)
      (fun a=>ppavNormFields2₁_value _ _ _ r n hd) _ _ (ppavNegRepresentative2_raw r n hd v).2
      (congrArg Prod.snd (he2 r n hd a b))

end
end TruthMines.Results.WeakSemiregularityObstruction
