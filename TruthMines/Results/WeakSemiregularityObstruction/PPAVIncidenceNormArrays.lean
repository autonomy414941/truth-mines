module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Actual closed raw arrays and normalized Koszul triples
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

private abbrev ppavRawClosed1 {m n:ℕ} (F:Fin 3→PV→MidMat m n):Prop :=
  ∀ a b v,ppavRectMatrixD a (F b) v=ppavRectMatrixD b (F a) v

private abbrev ppavRawClosed2 {m n:ℕ} (F:Fin 3→Fin 3→PV→MidMat m n):Prop :=
  ∀ a b c v,ppavRectMatrixD a (F b c) v-ppavRectMatrixD b (F a c) v+
    ppavRectMatrixD c (F a b) v=0

private abbrev ppavRawAlt2 {m n:ℕ} (F:Fin 3→Fin 3→PV→MidMat m n):Prop :=
  (∀ a v,F a a v=0) ∧ ∀ a b v,F a b v= -F b a v

private def ppavPosNorm1
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a:Fin 3):M (d5RectBlockDegree n) :=
  ppavPosBlock (F a) (hS a) (hE a) r n i hi

private def ppavPosNorm2
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavPosDeck (F a b)) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n)
    (a b:Fin 3):M (d5RectBlockDegree n):=
  ppavPosBlock (F a b) (hS a b) (hE a b) r n i hi

private def ppavNegNorm2
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavNegDeck (F a b)) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n)
    (a b:Fin 3):M (-(d5RectBlockDegree n)):=
  ppavNegBlock (F a b) (hS a b) (hE a b) r n i hi

private def ppavNormTriple1 {V:Type} (j:Fin 3) (f:Fin 3→V):V×V×V:=(f j,f (j+1),f (j+2))
private def ppavNormTriple2 {V:Type} (j:Fin 3) (f:Fin 3→Fin 3→V):V×V×V:=
  (f j (j+1), f j (j+2),f (j+1) (j+2))

private theorem ppavNormTriple1_fixed {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (j:Fin 3) (f:Fin 3→V) (h:∀ a,A.mean (f a)=f a):
    d5TripleMap A.mean (ppavNormTriple1 j f)=ppavNormTriple1 j f :=
  Prod.ext (h _) (Prod.ext (h _) (h _))

private theorem ppavNormTriple2_fixed {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (j:Fin 3) (f:Fin 3→Fin 3→V) (h:∀ a b,A.mean (f a b)=f a b):
    d5TripleMap A.mean (ppavNormTriple2 j f)=ppavNormTriple2 j f :=
  Prod.ext (h _ _) (Prod.ext (h _ _) (h _ _))

private theorem ppavPosNorm1_closed
    (F:Fin 3→PV→MidMat 6 10) (hS:∀ a,ppavMidSmooth (F a)) (hE:∀ a,ppavPosDeck (F a))
    (hC:ppavRawClosed1 F) (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a b:Fin 3):
    D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) a
      (ppavPosNorm1 F hS hE r n i hi b)=
    D (d5RectBlockDegree n) (fun j=>d5BlockWeight n j (d5NodePointB r)) b
      (ppavPosNorm1 F hS hE r n i hi a) :=by
  apply Subtype.ext;funext v
  simp only [ppavPosNorm1,ppavPosBlock_D,hC]

private theorem ppavPosNorm2_closed
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavPosDeck (F a b)) (hC:ppavRawClosed2 F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a b c:Fin 3):
    let d:=d5RectBlockDegree n
    let w:=fun j=>d5BlockWeight n j (d5NodePointB r)
    D d w a (ppavPosNorm2 F hS hE r n i hi b c)-
      D d w b (ppavPosNorm2 F hS hE r n i hi a c)+
      D d w c (ppavPosNorm2 F hS hE r n i hi a b)=0 :=by
  dsimp only
  apply Subtype.ext;funext v
  change (D _ _ a (ppavPosBlock (F b c) (hS b c) (hE b c) r n i hi)).val v-
    (D _ _ b (ppavPosBlock (F a c) (hS a c) (hE a c) r n i hi)).val v+
    (D _ _ c (ppavPosBlock (F a b) (hS a b) (hE a b) r n i hi)).val v=0
  rw [ppavPosBlock_D,ppavPosBlock_D,ppavPosBlock_D,←mul_sub,←mul_add]
  have h:ppavRectMatrixD a (F b c) v r i-ppavRectMatrixD b (F a c) v r i+
      ppavRectMatrixD c (F a b) v r i=0:=congrArg (fun M:MidMat 6 10=>M r i) (hC a b c v)
  rw [h,mul_zero]

private theorem ppavNegNorm2_closed
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavNegDeck (F a b)) (hC:ppavRawClosed2 F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n) (a b c:Fin 3):
    let d:=-(d5RectBlockDegree n)
    let w:=-(fun j=>d5BlockWeight n j (d5NodePointB r))
    D d w a (ppavNegNorm2 F hS hE r n i hi b c)-
      D d w b (ppavNegNorm2 F hS hE r n i hi a c)+
      D d w c (ppavNegNorm2 F hS hE r n i hi a b)=0 :=by
  dsimp only
  apply Subtype.ext;funext v
  change (D _ _ a (ppavNegBlock (F b c) (hS b c) (hE b c) r n i hi)).val v-
    (D _ _ b (ppavNegBlock (F a c) (hS a c) (hE a c) r n i hi)).val v+
    (D _ _ c (ppavNegBlock (F a b) (hS a b) (hE a b) r n i hi)).val v=0
  rw [ppavNegBlock_D,ppavNegBlock_D,ppavNegBlock_D,←mul_sub,←mul_add]
  have h:ppavRectMatrixD a (F b c) v i r-ppavRectMatrixD b (F a c) v i r+
      ppavRectMatrixD c (F a b) v i r=0:=congrArg (fun M:MidMat 10 6=>M i r) (hC a b c v)
  rw [h,mul_zero]

private theorem ppavPosNorm2_alt
    (F:Fin 3→Fin 3→PV→MidMat 6 10) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavPosDeck (F a b)) (hC:ppavRawAlt2 F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n):
    (∀ a,ppavPosNorm2 F hS hE r n i hi a a=0)∧
      ∀ a b,ppavPosNorm2 F hS hE r n i hi a b= -ppavPosNorm2 F hS hE r n i hi b a :=by
  constructor
  · intro a;apply Subtype.ext;funext v
    change _*(F a a v) r i=0
    rw [hC.1,Matrix.zero_apply,mul_zero]
  · intro a b;apply Subtype.ext;funext v
    change _*(F a b v) r i= -(_*(F b a v) r i)
    rw [hC.2,Matrix.neg_apply,mul_neg]

private theorem ppavNegNorm2_alt
    (F:Fin 3→Fin 3→PV→MidMat 10 6) (hS:∀ a b,ppavMidSmooth (F a b))
    (hE:∀ a b,ppavNegDeck (F a b)) (hC:ppavRawAlt2 F)
    (r n:Fin 6) (i:Fin 10) (hi:d5BlockLabel i=n):
    (∀ a,ppavNegNorm2 F hS hE r n i hi a a=0)∧
      ∀ a b,ppavNegNorm2 F hS hE r n i hi a b= -ppavNegNorm2 F hS hE r n i hi b a :=by
  constructor
  · intro a;apply Subtype.ext;funext v
    change _*(F a a v) i r=0
    rw [hC.1,Matrix.zero_apply,mul_zero]
  · intro a b;apply Subtype.ext;funext v
    change _*(F a b v) i r= -(_*(F b a v) i r)
    rw [hC.2,Matrix.neg_apply,mul_neg]

private def ppavNormArea {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V) (a b:Fin 3):V :=
  ppavMidWedge j (j+1) a b • u.1+ppavMidWedge j (j+2) a b • u.2.1+
    ppavMidWedge (j+1) (j+2) a b • u.2.2

private theorem ppavNormArea_diag {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V) (a:Fin 3):ppavNormArea j u a a=0:=by
  unfold ppavNormArea
  rw [ppavMidWedge_diag _ _ _ (by fin_cases j <;> decide),
    ppavMidWedge_diag _ _ _ (by fin_cases j <;> decide),
    ppavMidWedge_diag _ _ _ (by fin_cases j <;> decide)]
  simp

private theorem ppavNormArea_anti {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V) (a b:Fin 3):ppavNormArea j u a b= -ppavNormArea j u b a:=by
  unfold ppavNormArea
  rw [ppavMidWedge_anti _ _ a b (by fin_cases j <;> decide),
    ppavMidWedge_anti _ _ a b (by fin_cases j <;> decide),
    ppavMidWedge_anti _ _ a b (by fin_cases j <;> decide)]
  simp [neg_smul,neg_add]

private theorem ppavNormArea_first {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V):ppavNormArea j u j (j+1)=u.1:=by
  fin_cases j <;> simp [ppavNormArea,ppavMidWedge]
private theorem ppavNormArea_second {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V):ppavNormArea j u j (j+2)=u.2.1:=by
  fin_cases j <;> simp [ppavNormArea,ppavMidWedge]
private theorem ppavNormArea_third {V:Type} [AddCommGroup V] [Module ℂ V]
    (j:Fin 3) (u:V×V×V):ppavNormArea j u (j+1) (j+2)=u.2.2:=by
  fin_cases j <;> simp [ppavNormArea,ppavMidWedge]

private theorem ppavNormRepresentative1 {V:Type} [AddCommGroup V] [Module ℂ V]
    (X:Fin 3→V→ₗ[ℂ]V) (j:Fin 3) (f:Fin 3→V) (w:V) (u:V×V×V)
    (h:ppavNormTriple1 j f-d5OpKoszul0 (X j) (X (j+1)) (X (j+2)) w=u) (a:Fin 3):
    f a-X a w=ppavNormSelect j u a:=by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg (fun x:V×V×V=>x.2.1) h
  have h3:=congrArg (fun x:V×V×V=>x.2.2) h
  change f j-X j w=u.1 at h1
  change f (j+1)-X (j+1) w=u.2.1 at h2
  change f (j+2)-X (j+2) w=u.2.2 at h3
  fin_cases j <;> fin_cases a <;> simp [ppavNormSelect] <;> first | exact h1 | exact h2 | exact h3

private theorem ppavNormRepresentative2 {V:Type} [AddCommGroup V] [Module ℂ V]
    (X:Fin 3→V→ₗ[ℂ]V) (j:Fin 3) (f:Fin 3→Fin 3→V) (w u:V×V×V)
    (hd:∀ a,f a a=0) (ha:∀ a b,f a b= -f b a)
    (h:ppavNormTriple2 j f-d5OpKoszul1 (X j) (X (j+1)) (X (j+2)) w=u)
    (a b:Fin 3):f a b-(X a (ppavNormSelect j w b)-X b (ppavNormSelect j w a))=ppavNormArea j u a b:=by
  apply ppavNormPair_ext j _ _ (fun a=>by rw [hd,sub_self,sub_zero])
    (ppavNormArea_diag j u) (fun a b=>by rw [ha a b];abel) (ppavNormArea_anti j u)
  · rw [ppavNormSelect_first,ppavNormSelect_second,ppavNormArea_first]
    exact congrArg Prod.fst h
  · rw [ppavNormSelect_first,ppavNormSelect_third,ppavNormArea_second]
    exact congrArg (fun x:V×V×V=>x.2.1) h
  · rw [ppavNormSelect_second,ppavNormSelect_third,ppavNormArea_third]
    exact congrArg (fun x:V×V×V=>x.2.2) h

end
end TruthMines.Results.WeakSemiregularityObstruction
