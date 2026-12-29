module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCrossTrace
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Exactness of the true positive incidence active direction

The positive oscillator kills a one-form supported on the active axis,
including all actual transverse character shifts. Its primitive descends
through the original central lattice, without a model replacement.
-/
@[expose] public section
namespace TruthMines.Results.WeakSemiregularityObstruction
open Set Filter Complex
open scoped ContDiff ComplexConjugate Topology Matrix
noncomputable section
local notation "PV" => AbelianCover 3
local notation "LL" => d5CentralLattice
local notation "M" => ppavFixedRectSections
local notation "D" => ppavFixedRectD

private theorem ppavRectPositiveActiveOne_exact (d:Fin 3→ℤ) (b:Fin 3→ℂ)
    (j k l:Fin 3) (hjk:j≠k) (hjl:j≠l) (hkl:k≠l) (hd:0<d j)
    (hk:d k=0) (hl:d l=0) (f:M d) (hf:∀ i,D d b i f=0):
    ∃ w:M d,D d b j w=f ∧ D d b k w=0 ∧ D d b l w=0 := by
  let u:M d×M d×M d:=(f,0,0)
  have hu:ppavRectD1 d b j k l u=0:=by
    change (D d b j 0-D d b k f,D d b j 0-D d b l f,D d b k 0-D d b l 0)=0
    simp [hf]
  obtain ⟨mk,hmk⟩:=d5FlatCharacter_small (b k)
  obtain ⟨ml,hml⟩:=d5FlatCharacter_small (b l)
  let b₁:=ppavShiftWeight b k mk
  let b₂:=ppavShiftWeight b₁ l ml
  have hbK : ‖b₂ k‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml k‖<_
    rw [ppavShiftWeight_other _ _ _ _ hkl]
    change ‖ppavShiftWeight b k mk k‖<_
    rw [ppavShiftWeight_self,add_comm]
    exact hmk
  have hbL : ‖b₂ l‖<3*Real.pi/2 := by
    change ‖ppavShiftWeight b₁ l ml l‖<_
    rw [ppavShiftWeight_self]
    change ‖ppavShiftWeight b k mk l+d5DoubleModeLinear ml‖<_
    rw [ppavShiftWeight_other _ _ _ _ (Ne.symm hkl),add_comm]
    exact hml
  let u₁:=d5TripleMap (ppavFixedChar d k (-mk)) u
  let u₂:=d5TripleMap (ppavFixedChar d l (-ml)) u₁
  have h₁:=ppavRectChar_closed1 d b k mk j k l u hu
  have h₂:=ppavRectChar_closed1 d b₁ l ml j k l u₁ h₁
  have hex:∃ w,ppavRectD0 d b j k l w=u:=by
    apply ppavRectChar_exact1 d b k mk j k l u
    apply ppavRectChar_exact1 d b₁ l ml j k l u₁
    by_cases hK:b₂ k=0
    · by_cases hL:b₂ l=0
      · let P:=(ppavFixedRectP d l hl).comp (ppavFixedRectP d k hk)
        obtain ⟨w,hw⟩:=(ppavRectMeanBoth d b₂ j k l hjk hjl hkl hk hl hK hL).1 u₂ h₂
        have hPk:ppavFixedRectIndep k (P u₂.1):=
          ppavFixedRectP_keep_indep d l k hl (Ne.symm hkl) _ (ppavFixedRectP_indep d k hk _)
        have hPl:ppavFixedRectIndep l (P u₂.1):=ppavFixedRectP_indep d l hl _
        obtain ⟨a,ha,hak,hal⟩:=ppavRectPositiveActiveExact d b₂ j k l hjk hjl hkl hd hk hl hK hL
          (P u₂.1) hPk hPl
        have hz₁:u₂.2.1=0:=by simp [u₂,u₁,u,d5TripleMap]
        have hz₂:u₂.2.2=0:=by simp [u₂,u₁,u,d5TripleMap]
        have he:ppavRectD0 d b₂ j k l a=d5TripleMap P u₂:=by
          change (D d b₂ j a,D d b₂ k a,D d b₂ l a)=(P u₂.1,P u₂.2.1,P u₂.2.2)
          rw [ha,hak,hal,hz₁,hz₂,map_zero]
        refine ⟨w+a,?_⟩
        rw [map_add,he,←hw]
        abel
      · exact (ppavRectFlatThird_exact d b₂ j k l hjl hkl hl hbL hL).1 u₂ h₂
    · exact (ppavRectFlatSecond_exact d b₂ j k l hjk hkl hk hbK hK).1 u₂ h₂
  obtain ⟨w,hw⟩:=hex
  exact ⟨w,congrArg Prod.fst hw,congrArg (fun x:M d×M d×M d=>x.2.1) hw,
    congrArg (fun x:M d×M d×M d=>x.2.2) hw⟩

private theorem ppavIncidencePositive4_active_exact (r n:Fin 6) (hd:d5RectDegree n=4):
    let d:=d5RectBlockDegree n
    let b:=fun a=>d5BlockWeight n a (d5NodePointB r)
    let j:=d5ProbeDir n
    let G:=ppavGBlock r n (d5RowStart n) (d5RowStart_label n)
    let A:=ppavIncidencePositive4 n (d5NodePointB r) hd
    ∃ w:M d,A.mean w=w ∧ ∀ a,D d b a w=if a=j then G else 0 := by
  intro d b j G A
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide:∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide:∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide:∀ a:Fin 3,a+1≠a+2) j
  have hpos:0<d j:=by change 0<d5RectBlockDegree n (d5ProbeDir n);rw [d5RectBlockDegree_active];exact d5RectDegree_pos n
  obtain ⟨w,hj,hk,hl⟩:=ppavRectPositiveActiveOne_exact d b j k l hjk hjl hkl hpos
    (d5RectBlockDegree_flat n k (Ne.symm hjk)) (d5RectBlockDegree_flat n l (Ne.symm hjl)) G
    (ppavGBlock_closed r n _ (d5RowStart_label n))
  have hG:A.mean G=G:=by
    have h:=ppavIncidencePositive4_mean_value n (d5NodePointB r) hd (ppavRectLiftGerm d _ G)
    rw [ppavGBlock4_fixed r n hd,ppavRectLiftGerm_value] at h
    exact h.symm
  refine ⟨A.mean w,ppavIncidenceMean_idem A w,fun a=>?_⟩
  rw [←A.mean_comm (D d b a) (fun L f=>(ppavIncidencePositive4_comm n _ hd L a f).symm)]
  have ha:a=j∨a=k∨a=l:=by omega
  rcases ha with rfl|rfl|rfl
  · rw [hj,hG,ite_eq_left rfl]
  · rw [hk,map_zero,ite_eq_right (Ne.symm hjk)]
  · rw [hl,map_zero,ite_eq_right (Ne.symm hjl)]

private theorem ppavIncidencePositive2_active_exact (r n:Fin 6) (hd:d5RectDegree n=2):
    let d:=d5RectBlockDegree n
    let b:=fun a=>d5BlockWeight n a (d5NodePointB r)
    let j:=d5ProbeDir n
    let G:=(ppavGBlock r n (d5RowPairIndex n 0) (d5RowPairIndex_label n hd 0),
      ppavGBlock r n (d5RowPairIndex n 1) (d5RowPairIndex_label n hd 1))
    let A:=ppavIncidencePositive2 n (d5NodePointB r) hd
    ∃ w:M d×M d,A.mean w=w ∧ ∀ a,d5PairMap (D d b a) w=if a=j then G else 0 := by
  intro d b j G A
  let k:=j+1
  let l:=j+2
  have hjk:j≠k:=(by decide:∀ a:Fin 3,a≠a+1) j
  have hjl:j≠l:=(by decide:∀ a:Fin 3,a≠a+2) j
  have hkl:k≠l:=(by decide:∀ a:Fin 3,a+1≠a+2) j
  have hpos:0<d j:=by change 0<d5RectBlockDegree n (d5ProbeDir n);rw [d5RectBlockDegree_active];exact d5RectDegree_pos n
  have h (f:M d) (hf:∀ i,D d b i f=0):∃ w:M d,D d b j w=f ∧ D d b k w=0 ∧ D d b l w=0:=
    ppavRectPositiveActiveOne_exact d b j k l hjk hjl hkl hpos
      (d5RectBlockDegree_flat n k (Ne.symm hjk)) (d5RectBlockDegree_flat n l (Ne.symm hjl)) f hf
  obtain ⟨w0,hj0,hk0,hl0⟩:=h G.1 (ppavGBlock_closed r n _ (d5RowPairIndex_label n hd 0))
  obtain ⟨w1,hj1,hk1,hl1⟩:=h G.2 (ppavGBlock_closed r n _ (d5RowPairIndex_label n hd 1))
  let w: M d×M d:=(w0,w1)
  have hG:A.mean G=G:=by
    have h:=ppavIncidencePositive2_mean_value n (d5NodePointB r) hd (ppavRectPairLift n _ G)
    have he:d5GaussianDeckMean (d5RectHalfScalar (d5NodePointB r)) (fun L=>d5RectPairDeck n L (d5NodePointB r))
        (ppavRectPairLift n (d5NodePointB r) G)=ppavRectPairLift n (d5NodePointB r) G:=
      ppavGBlock2_fixed r n hd
    rw [he,ppavRectPairLift_value] at h
    exact h.symm
  refine ⟨A.mean w,ppavIncidenceMean_idem A w,fun a=>?_⟩
  rw [←A.mean_comm (d5PairMap (D d b a)) (fun L f=>(ppavIncidencePositive2_comm n _ hd L a f).symm)]
  have ha:a=j∨a=k∨a=l:=by omega
  rcases ha with rfl|rfl|rfl
  · rw [show d5PairMap (D d b j) w=G from Prod.ext hj0 hj1,hG,ite_eq_left rfl]
  · rw [show d5PairMap (D d b k) w=0 from Prod.ext hk0 hk1,map_zero,ite_eq_right (Ne.symm hjk)]
  · rw [show d5PairMap (D d b l) w=0 from Prod.ext hl0 hl1,map_zero,ite_eq_right (Ne.symm hjl)]

end
end TruthMines.Results.WeakSemiregularityObstruction
