module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormAssembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormArrays
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Normalized representatives of the actual central Hom cohomology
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
private abbrev ppavNormWeight (r n:Fin 6):Fin 3→ℂ:=fun j=>d5BlockWeight n j (d5NodePointB r)
local notation "Wt" => ppavNormWeight

private def ppavPos1Coeff (j:Fin 3) (s t:ℂ) (a:Fin 3):ℂ:=ppavNormSelect j (0,s,t) a
private def ppavPos2Coeff (j:Fin 3) (s:ℂ) (a b:Fin 3):ℂ:=ppavMidWedge (j+1) (j+2) a b*s
private def ppavNeg2Coeff (j:Fin 3) (s t:ℂ) (a b:Fin 3):ℂ:=
  ppavMidWedge j (j+1) a b*s+ppavMidWedge j (j+2) a b*t

private theorem ppavPos1Coeff_eq {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (s t:ℂ) (G:V) (a:Fin 3):
    ppavNormSelect j (0,s • G,t • G) a=ppavPos1Coeff j s t a • G:=by
  unfold ppavPos1Coeff ppavNormSelect
  split
  · change (0:V)= (0:ℂ) • G
    rw [zero_smul]
  · split <;> rfl

private theorem ppavPos2Coeff_eq {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (s:ℂ) (G:V) (a b:Fin 3):
    ppavNormArea j (0,0,s • G) a b=ppavPos2Coeff j s a b • G:=by
  simp [ppavNormArea,ppavPos2Coeff,mul_smul]

private theorem ppavNeg2Coeff_eq {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (s t:ℂ) (G:V) (a b:Fin 3):
    ppavNormArea j (s • G,t • G,0) a b=ppavNeg2Coeff j s t a b • G:=by
  simp [ppavNormArea,ppavNeg2Coeff,mul_smul,add_smul]

private theorem ppavPosNorm1_4
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (hC:ppavRawClosed1 F) (r n:Fin 6) (hd:d5RectDegree n=4):
    let A:=ppavIncidencePositive4 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=ppavPosNorm1 F hS hE r n (d5RowStart n) (d5RowStart_label n)
    let G:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
    ∃ w:M (Deg n),A.mean w=w ∧ ∃ s t:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0∧t=0)∧
      ∀ a,f a-D (Deg n) (Wt r n) a w=ppavPos1Coeff j s t a • G :=by
  intro A j f G
  let X:=D (Deg n) (Wt r n)
  have h (a b:Fin 3):X a (f b)=X b (f a):=ppavPosNorm1_closed F hS hE hC r n _ _ a b
  have hc:ppavRectD1 (Deg n) (Wt r n) j (j+1) (j+2) (ppavNormTriple1 j f)=0:=
    Prod.ext (sub_eq_zero.mpr (h _ _)) (Prod.ext (sub_eq_zero.mpr (h _ _)) (sub_eq_zero.mpr (h _ _)))
  have hf:=ppavNormTriple1_fixed A j f (fun a=>ppavPosBlock4_fixed (F a) (hS a) (hE a) r n hd)
  obtain ⟨w,hw,s,t,hz,he⟩:=(ppavIncidencePositive4_representatives r n hd).1 _ hc hf
  refine ⟨w,hw,s,t,hz,fun a=>?_⟩
  rw [ppavNormRepresentative1 X j f w (0,s • G,t • G) he a,ppavPos1Coeff_eq]

private theorem ppavPosNorm1_2
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (hC:ppavRawClosed1 F) (r n:Fin 6) (hd:d5RectDegree n=2):
    let A:=ppavIncidencePositive2 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=fun a=>ppavPosPair (F a) (hS a) (hE a) r n hd
    let G:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
    ∃ w:M (Deg n)×M (Deg n),A.mean w=w ∧ ∃ s t:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0∧t=0)∧
      ∀ a,f a-d5PairMap (D (Deg n) (Wt r n) a) w=ppavPos1Coeff j s t a • G :=by
  intro A j f G
  let X:=fun a=>d5PairMap (D (Deg n) (Wt r n) a)
  have h(a b:Fin 3):X a (f b)=X b (f a):=Prod.ext
    (ppavPosNorm1_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 0) a b)
    (ppavPosNorm1_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 1) a b)
  have hc:d5OpKoszul1 (X j) (X (j+1)) (X (j+2)) (ppavNormTriple1 j f)=0:=
    Prod.ext (sub_eq_zero.mpr (h _ _)) (Prod.ext (sub_eq_zero.mpr (h _ _)) (sub_eq_zero.mpr (h _ _)))
  have hf:=ppavNormTriple1_fixed A j f (fun a=>ppavPosBlock2_fixed (F a) (hS a) (hE a) r n hd)
  obtain ⟨w,hw,s,t,hz,he⟩:=(ppavIncidencePositive2_representatives r n hd).1 _ hc hf
  refine ⟨w,hw,s,t,hz,fun a=>?_⟩
  rw [ppavNormRepresentative1 X j f w (0,s • G,t • G) he a,ppavPos1Coeff_eq]

private theorem ppavPosNorm2_4
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavPosDeck (F a b)) (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F)
    (r n:Fin 6) (hd:d5RectDegree n=4):
    let A:=ppavIncidencePositive4 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=ppavPosNorm2 F hS hE r n (d5RowStart n) (d5RowStart_label n)
    let G:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
    ∃ w:M (Deg n)×M (Deg n)×M (Deg n),d5TripleMap A.mean w=w ∧ ∃ s:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0)∧
      ∀ a b,f a b-(D (Deg n) (Wt r n) a (ppavNormSelect j w b)-
        D (Deg n) (Wt r n) b (ppavNormSelect j w a))=ppavPos2Coeff j s a b • G :=by
  intro A j f G
  let X:=D (Deg n) (Wt r n)
  have hc:ppavRectD2 (Deg n) (Wt r n) j (j+1) (j+2) (ppavNormTriple2 j f)=0:=
    ppavPosNorm2_closed F hS hE hC r n (d5RowStart n) (d5RowStart_label n) j (j+1) (j+2)
  have hf:=ppavNormTriple2_fixed A j f (fun a b=>ppavPosBlock4_fixed (F a b) (hS a b) (hE a b) r n hd)
  obtain ⟨w,hw,s,hz,he⟩:=(ppavIncidencePositive4_representatives r n hd).2 _ hc hf
  have h:=ppavPosNorm2_alt F hS hE hA r n (d5RowStart n) (d5RowStart_label n)
  refine ⟨w,hw,s,hz,fun a b=>?_⟩
  rw [ppavNormRepresentative2 X j f w (0,0,s • G) h.1 h.2 he a b,ppavPos2Coeff_eq]

private theorem ppavPosNorm2_2
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavPosDeck (F a b)) (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    let A:=ppavIncidencePositive2 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=fun a b=>ppavPosPair (F a b) (hS a b) (hE a b) r n hd
    let G:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
    let X:=fun a=>d5PairMap (D (Deg n) (Wt r n) a)
    ∃ w:(M (Deg n)×M (Deg n))×(M (Deg n)×M (Deg n))×(M (Deg n)×M (Deg n)),
      d5TripleMap A.mean w=w ∧ ∃ s:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0)∧
      ∀ a b,f a b-(X a (ppavNormSelect j w b)-X b (ppavNormSelect j w a))=ppavPos2Coeff j s a b • G :=by
  intro A j f G X
  have hc:d5OpKoszul2 (X j) (X (j+1)) (X (j+2)) (ppavNormTriple2 j f)=0:=Prod.ext
    (ppavPosNorm2_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 0) j (j+1) (j+2))
    (ppavPosNorm2_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 1) j (j+1) (j+2))
  have hf:=ppavNormTriple2_fixed A j f (fun a b=>ppavPosBlock2_fixed (F a b) (hS a b) (hE a b) r n hd)
  obtain ⟨w,hw,s,hz,he⟩:=(ppavIncidencePositive2_representatives r n hd).2 _ hc hf
  have h₀:=ppavPosNorm2_alt F hS hE hA r n _ (d5RowPairIndex_label n hd 0)
  have h₁:=ppavPosNorm2_alt F hS hE hA r n _ (d5RowPairIndex_label n hd 1)
  refine ⟨w,hw,s,hz,fun a b=>?_⟩
  rw [ppavNormRepresentative2 X j f w (0,0,s • G) (fun a=>Prod.ext (h₀.1 a) (h₁.1 a))
    (fun a b=>Prod.ext (h₀.2 a b) (h₁.2 a b)) he a b,ppavPos2Coeff_eq]

private theorem ppavNegNorm2_4
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavNegDeck (F a b)) (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F)
    (r n:Fin 6) (hd:d5RectDegree n=4):
    let A:=ppavIncidenceNegative4 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=ppavNegNorm2 F hS hE r n (d5RowStart n) (d5RowStart_label n)
    let G:=ppavIncidenceNegative4Representative r n
    ∃ w:M (-Deg n)×M (-Deg n)×M (-Deg n),d5TripleMap A.mean w=w ∧
      ∃ s t:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0∧t=0)∧
      ∀ a b,f a b-(D (-Deg n) (-Wt r n) a (ppavNormSelect j w b)-
        D (-Deg n) (-Wt r n) b (ppavNormSelect j w a))=ppavNeg2Coeff j s t a b • G :=by
  intro A j f G
  let X:=D (-Deg n) (-Wt r n)
  have hc:ppavRectD2 (-Deg n) (-Wt r n) j (j+1) (j+2) (ppavNormTriple2 j f)=0:=
    ppavNegNorm2_closed F hS hE hC r n (d5RowStart n) (d5RowStart_label n) j (j+1) (j+2)
  have hf:=ppavNormTriple2_fixed A j f (fun a b=>ppavNegBlock4_fixed (F a b) (hS a b) (hE a b) r n hd)
  obtain ⟨w,hw,s,t,hz,he⟩:=ppavNormNegative4_representatives r n hd _ hc hf
  have h:=ppavNegNorm2_alt F hS hE hA r n (d5RowStart n) (d5RowStart_label n)
  refine ⟨w,hw,s,t,hz,fun a b=>?_⟩
  rw [ppavNormRepresentative2 X j f w (s • G,t • G,0) h.1 h.2 he a b,ppavNeg2Coeff_eq]

private theorem ppavNegNorm2_2
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavNegDeck (F a b)) (hC:ppavRawClosed2 F) (hA:ppavRawAlt2 F)
    (r n:Fin 6) (hd:d5RectDegree n=2):
    let A:=ppavIncidenceNegative2 n (d5NodePointB r) hd
    let j:=d5ProbeDir n
    let f:=fun a b=>ppavNegPair (F a b) (hS a b) (hE a b) r n hd
    let G:=ppavIncidenceNegative2Representative r n hd
    let X:=fun a=>d5PairMap (D (-Deg n) (-Wt r n) a)
    ∃ w:(M (-Deg n)×M (-Deg n))×(M (-Deg n)×M (-Deg n))×(M (-Deg n)×M (-Deg n)),
      d5TripleMap A.mean w=w ∧ ∃ s t:ℂ,(¬(n=r∨n=d5NodeNext r)→s=0∧t=0)∧
      ∀ a b,f a b-(X a (ppavNormSelect j w b)-X b (ppavNormSelect j w a))=ppavNeg2Coeff j s t a b • G :=by
  intro A j f G X
  have hc:d5OpKoszul2 (X j) (X (j+1)) (X (j+2)) (ppavNormTriple2 j f)=0:=Prod.ext
    (ppavNegNorm2_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 0) j (j+1) (j+2))
    (ppavNegNorm2_closed F hS hE hC r n _ (d5RowPairIndex_label n hd 1) j (j+1) (j+2))
  have hf:=ppavNormTriple2_fixed A j f (fun a b=>ppavNegBlock2_fixed (F a b) (hS a b) (hE a b) r n hd)
  obtain ⟨w,hw,s,t,hz,he⟩:=ppavNormNegative2_representatives r n hd _ hc hf
  have h₀:=ppavNegNorm2_alt F hS hE hA r n _ (d5RowPairIndex_label n hd 0)
  have h₁:=ppavNegNorm2_alt F hS hE hA r n _ (d5RowPairIndex_label n hd 1)
  refine ⟨w,hw,s,t,hz,fun a b=>?_⟩
  rw [ppavNormRepresentative2 X j f w (s • G,t • G,0) (fun a=>Prod.ext (h₀.1 a) (h₁.1 a))
    (fun a b=>Prod.ext (h₀.2 a b) (h₁.2 a b)) he a b,ppavNeg2Coeff_eq]

end
end TruthMines.Results.WeakSemiregularityObstruction
