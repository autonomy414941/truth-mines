module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormReduction
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorFamily
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# The twelve incidence coefficients and their actual raw form families
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice

private abbrev IncCoord := Fin 6×Fin 2→ℂ

private def ppavIncExtend (c:IncCoord) (r n:Fin 6):ℂ :=
  if n=r then c (r,0) else if n=d5NodeNext r then c (r,1) else 0

private theorem ppavIncExtend_from (c:Fin 6→Fin 6→ℂ)
    (h:∀ r n,¬(n=r∨n=d5NodeNext r)→c r n=0) (r n:Fin 6):
    ppavIncExtend (fun t=>c t.1 (ppavDetectFrom t)) r n=c r n:=by
  unfold ppavIncExtend
  by_cases h0:n=r
  · subst n;simp [ppavDetectFrom]
  · by_cases h1:n=d5NodeNext r
    · subst n;simp [h0,ppavDetectFrom]
    · simp [h0,h1,h r n (by simp [h0,h1])]

private theorem ppavIncEdge_unique (r n:Fin 6) (t:Fin 6×Fin 2)
    (hr:t.1=r) (hn:ppavDetectFrom t=n):
    t=if n=r then (r,0) else (r,1) :=by
  rcases t with ⟨s,e⟩
  change s=r at hr;subst s
  fin_cases e
  · have hn':r=n:=by simpa [ppavDetectFrom] using hn
    subst n;simp [ppavDetectFrom]
  · have hn':d5NodeNext r=n:=by simpa [ppavDetectFrom] using hn
    subst n
    have h:d5NodeNext r≠r:=by fin_cases r <;> decide
    simp [ppavDetectFrom,h]

private theorem ppavIncFrom_ne_next (r:Fin 6):r≠d5NodeNext r:=by fin_cases r <;> decide

private def ppavIncSum {m n:ℕ} (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat m n) (v:PV):MidMat m n:=
  ∑ t,c t • F t v

private theorem ppavIncSum_smooth {m n:ℕ} (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat m n)
    (h:∀ t,ppavMidSmooth (F t)):ppavMidSmooth (ppavIncSum c F):=by
  intro i j
  unfold ppavIncSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact ContDiff.sum fun t _=>contDiff_const.mul (h t i j)

private theorem ppavIncSum_D {m n:ℕ} (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat m n)
    (h:∀ t,ppavMidSmooth (F t)) (a:Fin 3) (v:PV):
    ppavRectMatrixD a (ppavIncSum c F) v=∑ t,c t • ppavRectMatrixD a (F t) v:=by
  ext i j
  change d5RectD a (fun v=>(∑ t,c t • F t v) i j) v=_
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [d5RectD_sum Finset.univ a (fun t w=>c t*F t w i j)
    (fun t _=>(differentiableAt_const _).mul ((h t i j).differentiable (by simp) v))]
  apply Finset.sum_congr rfl;intro t _
  rw [d5RectD_mul a (differentiableAt_const _) ((h t i j).differentiable (by simp) v)]
  simp [d5RectD,ppavRectMatrixD]

private theorem ppavIncSum_pos_deck (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat 6 10)
    (h:∀ t,ppavPosDeck (F t)):ppavPosDeck (ppavIncSum c F):=by
  intro v L
  unfold ppavIncSum
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [Matrix.smul_mul,Matrix.mul_smul,h t v L]

private theorem ppavIncSum_neg_deck (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat 10 6)
    (h:∀ t,ppavNegDeck (F t)):ppavNegDeck (ppavIncSum c F):=by
  intro v L
  unfold ppavIncSum
  rw [Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [Matrix.smul_mul,Matrix.mul_smul,h t v L]

private theorem ppavIncSum_add {m n:ℕ} (c d:IncCoord) (F:Fin 6×Fin 2→PV→MidMat m n) (v:PV):
    ppavIncSum (c+d) F v=ppavIncSum c F v+ppavIncSum d F v:=by
  unfold ppavIncSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro t _
  rw [Pi.add_apply,add_smul]

private theorem ppavIncSum_smul {m n:ℕ} (z:ℂ) (c:IncCoord) (F:Fin 6×Fin 2→PV→MidMat m n) (v:PV):
    ppavIncSum (z • c) F v=z • ppavIncSum c F v:=by
  unfold ppavIncSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl;intro t _
  rw [Pi.smul_apply,smul_eq_mul,mul_smul]

private theorem ppavIncSum_G_entry (c:IncCoord) (r:Fin 6) (i:Fin 10) (v:PV):
    ppavIncSum c (fun t=>ppavIncidenceGTarget t.1 (ppavDetectFrom t)) v r i=
      ppavIncExtend c r (d5BlockLabel i)*ppavG0 v r i:=by
  let n:=d5BlockLabel i
  unfold ppavIncSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h0:n=r
  · have ht:ppavDetectFrom (r,0)=n:=by simp [ppavDetectFrom,h0]
    rw [Finset.sum_eq_single (r,0)]
    · simp [ppavIncidenceGTarget,ht,ppavIncExtend,n,h0]
    · intro t _ ht'
      by_cases h:r=t.1∧n=ppavDetectFrom t
      · exact False.elim (ht' (by simpa [h0] using ppavIncEdge_unique r n t h.1.symm h.2.symm))
      · simp [ppavIncidenceGTarget,n,h]
    · simp
  · by_cases h1:n=d5NodeNext r
    · have ht:ppavDetectFrom (r,1)=n:=by simp [ppavDetectFrom,h1]
      rw [Finset.sum_eq_single (r,1)]
      · simp [ppavIncidenceGTarget,ht,ppavIncExtend,n,h0,h1,Ne.symm (ppavIncFrom_ne_next r)]
      · intro t _ ht'
        by_cases h:r=t.1∧n=ppavDetectFrom t
        · exact False.elim (ht' (by simpa [h0] using ppavIncEdge_unique r n t h.1.symm h.2.symm))
        · simp [ppavIncidenceGTarget,n,h]
      · simp
    · rw [show ppavIncExtend c r (d5BlockLabel i)=0 by change ppavIncExtend c r n=0; simp [ppavIncExtend,h0,h1],zero_mul]
      apply Finset.sum_eq_zero;intro t _
      have he:¬(r=t.1∧n=ppavDetectFrom t):=by
        rintro ⟨hr,hn⟩
        rcases ppavDetectFrom_incident t with ht|ht
        · exact h0 (hn.trans (ht.trans hr.symm))
        · exact h1 (hn.trans (ht.trans (congrArg d5NodeNext hr.symm)))
      simp [ppavIncidenceGTarget,n,he]

private theorem ppavIncSum_Raw_entry (c:IncCoord) (r:Fin 6) (i:Fin 10) (v:PV):
    ppavIncSum c (fun t=>ppavIncidenceRawOf t.1 (ppavDetectFrom t)) v i r=
      ppavIncExtend c r (d5BlockLabel i)*ppavIncidenceRawOf r (d5BlockLabel i) v i r:=by
  let n:=d5BlockLabel i
  unfold ppavIncSum
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have hz(t:Fin 6×Fin 2) (h:¬(t.1=r∧ppavDetectFrom t=n)):
      ppavIncidenceRawOf t.1 (ppavDetectFrom t) v i r=0:=by
    by_cases hr:t.1=r
    · have hn:n≠ppavDetectFrom t:=fun hn=>h ⟨hr,hn.symm⟩
      exact ppavMidRaw_offrow _ _ i hn r v
    · exact ppavIncidenceRawOf_offcol _ _ r (Ne.symm hr) v i
  by_cases h0:n=r
  · have ht:ppavDetectFrom (r,0)=n:=by simp [ppavDetectFrom,h0]
    rw [Finset.sum_eq_single (r,0)]
    · simp [ht,ppavIncExtend,n,h0]
    · intro t _ ht'
      rw [hz t (fun h=>ht' (by simpa [h0] using ppavIncEdge_unique r n t h.1 h.2)),mul_zero]
    · simp
  · by_cases h1:n=d5NodeNext r
    · have ht:ppavDetectFrom (r,1)=n:=by simp [ppavDetectFrom,h1]
      rw [Finset.sum_eq_single (r,1)]
      · simp [ht,ppavIncExtend,n,h0,h1,Ne.symm (ppavIncFrom_ne_next r)]
      · intro t _ ht'
        rw [hz t (fun h=>ht' (by simpa [h0] using ppavIncEdge_unique r n t h.1 h.2)),mul_zero]
      · simp
    · rw [show ppavIncExtend c r (d5BlockLabel i)=0 by change ppavIncExtend c r n=0; simp [ppavIncExtend,h0,h1],zero_mul]
      apply Finset.sum_eq_zero;intro t _
      have he:¬(t.1=r∧ppavDetectFrom t=n):=by
        rintro ⟨hr,hn⟩
        rcases ppavDetectFrom_incident t with ht|ht
        · exact h0 (hn.symm.trans (ht.trans hr))
        · exact h1 (hn.symm.trans (ht.trans (congrArg d5NodeNext hr)))
      rw [hz t he,mul_zero]

private def ppavPosClass1 (c d:IncCoord) (a:Fin 3):PV→MidMat 6 10 :=
  ppavIncSum (fun t=>ppavPos1Coeff (ppavDetectJ t) (c t) (d t) a)
    (fun t=>ppavIncidenceGTarget t.1 (ppavDetectFrom t))

private def ppavPosClass2 (c:IncCoord) (a b:Fin 3):PV→MidMat 6 10 :=
  ppavIncSum (fun t=>ppavPos2Coeff (ppavDetectJ t) (c t) a b)
    (fun t=>ppavIncidenceGTarget t.1 (ppavDetectFrom t))

private def ppavNegClass2 (c d:IncCoord) (a b:Fin 3):PV→MidMat 10 6 :=
  ppavIncSum (fun t=>ppavNeg2Coeff (ppavDetectJ t) (c t) (d t) a b)
    (fun t=>ppavIncidenceRawOf t.1 (ppavDetectFrom t))

private theorem ppavPosClass1_entry (c d:IncCoord) (a:Fin 3) (r:Fin 6) (i:Fin 10) (v:PV):
    ppavPosClass1 c d a v r i=
      ppavPos1Coeff (d5ProbeDir (d5BlockLabel i)) (ppavIncExtend c r (d5BlockLabel i))
        (ppavIncExtend d r (d5BlockLabel i)) a*ppavG0 v r i:=by
  rw [ppavPosClass1,ppavIncSum_G_entry]
  let n:=d5BlockLabel i
  by_cases h0:n=r
  · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0]
  · by_cases h1:n=d5NodeNext r
    · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0,h1,Ne.symm (ppavIncFrom_ne_next r)]
    · simp [ppavIncExtend,n,h0,h1,ppavPos1Coeff,ppavNormSelect]

private theorem ppavPosClass2_entry (c:IncCoord) (a b:Fin 3) (r:Fin 6) (i:Fin 10) (v:PV):
    ppavPosClass2 c a b v r i=
      ppavPos2Coeff (d5ProbeDir (d5BlockLabel i)) (ppavIncExtend c r (d5BlockLabel i)) a b*ppavG0 v r i:=by
  rw [ppavPosClass2,ppavIncSum_G_entry]
  let n:=d5BlockLabel i
  by_cases h0:n=r
  · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0]
  · by_cases h1:n=d5NodeNext r
    · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0,h1,Ne.symm (ppavIncFrom_ne_next r)]
    · simp [ppavIncExtend,n,h0,h1,ppavPos2Coeff]

private theorem ppavNegClass2_entry (c d:IncCoord) (a b:Fin 3) (r:Fin 6) (i:Fin 10) (v:PV):
    ppavNegClass2 c d a b v i r=
      ppavNeg2Coeff (d5ProbeDir (d5BlockLabel i)) (ppavIncExtend c r (d5BlockLabel i))
        (ppavIncExtend d r (d5BlockLabel i)) a b*ppavIncidenceRawOf r (d5BlockLabel i) v i r:=by
  rw [ppavNegClass2,ppavIncSum_Raw_entry]
  let n:=d5BlockLabel i
  by_cases h0:n=r
  · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0]
  · by_cases h1:n=d5NodeNext r
    · simp [ppavIncExtend,ppavDetectJ,ppavDetectFrom,n,h0,h1,Ne.symm (ppavIncFrom_ne_next r)]
    · simp [ppavIncExtend,n,h0,h1,ppavNeg2Coeff]

private theorem ppavPosClass2_smooth (c:IncCoord) (a b:Fin 3):ppavMidSmooth (ppavPosClass2 c a b):=
  ppavIncSum_smooth _ _ (fun t=>ppavMidGTarget_smooth _ _)
private theorem ppavNegClass2_smooth (c d:IncCoord) (a b:Fin 3):ppavMidSmooth (ppavNegClass2 c d a b):=
  ppavIncSum_smooth _ _ (fun t=>ppavIncidenceRawOf_smooth _ _)
private theorem ppavPosClass2_deck (c:IncCoord) (a b:Fin 3):ppavPosDeck (ppavPosClass2 c a b):=
  ppavIncSum_pos_deck _ _ (fun t=>ppavMidGTarget_deck _ _)
private theorem ppavNegClass2_deck (c d:IncCoord) (a b:Fin 3):ppavNegDeck (ppavNegClass2 c d a b):=
  ppavIncSum_neg_deck _ _ (fun t v L=>ppavIncidenceRawOf_deck _ _ L v)

end
end TruthMines.Results.WeakSemiregularityObstruction
