module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawTypes
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceNormBridge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidencePositiveRaw
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceCohomology
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRawRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceRepresentatives
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleTools
import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

/-!
# Actual rectangular block primitives, including the two normalized moments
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

private def ppavNormSelect {V:Type} (j:Fin 3) (w:V×V×V) (a:Fin 3):V:=
  if a=j then w.1 else if a=j+1 then w.2.1 else w.2.2

private theorem ppavNormSelect_first {V:Type} (j:Fin 3) (w:V×V×V):
    ppavNormSelect j w j=w.1:=by simp [ppavNormSelect]
private theorem ppavNormSelect_second {V:Type} (j:Fin 3) (w:V×V×V):
    ppavNormSelect j w (j+1)=w.2.1:=by fin_cases j <;> simp [ppavNormSelect]
private theorem ppavNormSelect_third {V:Type} (j:Fin 3) (w:V×V×V):
    ppavNormSelect j w (j+2)=w.2.2:=by fin_cases j <;> simp [ppavNormSelect]

private theorem ppavNormSelect_fixed {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (w:V×V×V) (hw:d5TripleMap A.mean w=w) (j a:Fin 3):
    A.mean (ppavNormSelect j w a)=ppavNormSelect j w a:=by
  unfold ppavNormSelect
  split
  · exact congrArg Prod.fst hw
  · split
    · exact congrArg (fun w:V×V×V=>w.2.1) hw
    · exact congrArg (fun w:V×V×V=>w.2.2) hw

private theorem ppavNormPair_ext {V:Type} [AddCommGroup V]
    (j:Fin 3) (F H:Fin 3→Fin 3→V)
    (Fd:∀ a,F a a=0) (Hd:∀ a,H a a=0)
    (Fa:∀ a b,F a b= -F b a) (Ha:∀ a b,H a b= -H b a)
    (h1:F j (j+1)=H j (j+1)) (h2:F j (j+2)=H j (j+2))
    (h3:F (j+1) (j+2)=H (j+1) (j+2)) (a b:Fin 3):F a b=H a b:=by
  have h1':F (j+1) j=H (j+1) j:=by rw [Fa (j+1) j,Ha (j+1) j,h1]
  have h2':F (j+2) j=H (j+2) j:=by rw [Fa (j+2) j,Ha (j+2) j,h2]
  have h3':F (j+2) (j+1)=H (j+2) (j+1):=by rw [Fa (j+2) (j+1),Ha (j+2) (j+1),h3]
  fin_cases j <;> fin_cases a <;> fin_cases b <;> first
    | rw [Fd,Hd]
    | exact h1
    | exact h2
    | exact h3
    | exact h1'
    | exact h2'
    | exact h3'

/-- The two negative moments give actual representative coefficients,
with the exact primitive in the original fixed-deck complex. -/
private theorem ppavNormNegative_representatives {V:Type} [AddCommGroup V] [Module ℂ V]
    (A:ppavIncidenceDeck V) (X Y Z:V→ₗ[ℂ]V) (moment:V→ₗ[ℂ]ℂ)
    (inc:Prop) [Decidable inc] (S:V)
    (hS:inc→A.mean S=S ∧ Y S=0 ∧ Z S=0 ∧ moment S=1)
    (hex:∀ u:V×V×V,d5OpKoszul2 X Y Z u=0→d5TripleMap A.mean u=u→
      (¬inc∨ppavIncidenceTwoMoments moment u=0)→
      ∃ w,d5TripleMap A.mean w=w ∧ d5OpKoszul1 X Y Z w=u)
    (u:V×V×V) (hu:d5OpKoszul2 X Y Z u=0) (hf:d5TripleMap A.mean u=u):
    ∃ w,d5TripleMap A.mean w=w ∧ ∃ a b:ℂ,(¬inc→a=0∧b=0) ∧
      u-d5OpKoszul1 X Y Z w=(a • S,b • S,0) :=by
  by_cases hi:inc
  · obtain ⟨hm,hY,hZ,hM⟩:=hS hi
    let a:=moment u.1
    let b:=moment u.2.1
    let v:V×V×V:=(a • S,b • S,0)
    have hv:d5OpKoszul2 X Y Z v=0:=by
      change X 0-Y (b • S)+Z (a • S)=0
      rw [map_zero,map_smul,map_smul,hY,hZ,smul_zero,smul_zero,sub_zero,add_zero]
    have hfix:d5TripleMap A.mean v=v:=by
      apply Prod.ext
      · change A.mean (a • S)=a • S
        rw [map_smul,hm]
      · apply Prod.ext
        · change A.mean (b • S)=b • S
          rw [map_smul,hm]
        · exact map_zero _
    have hmoment:ppavIncidenceTwoMoments moment (u-v)=0:=by
      apply Prod.ext
      · change moment (u.1-a • S)=0
        rw [map_sub,map_smul,hM,smul_eq_mul,mul_one]
        exact sub_self _
      · change moment (u.2.1-b • S)=0
        rw [map_sub,map_smul,hM,smul_eq_mul,mul_one]
        exact sub_self _
    obtain ⟨w,hw,he⟩:=hex (u-v) (by rw [map_sub,hu,hv,sub_zero])
      (by rw [map_sub,hf,hfix]) (Or.inr hmoment)
    refine ⟨w,hw,a,b,fun h=>False.elim (h hi),?_⟩
    rw [he]
    change u-(u-v)=v
    abel
  · obtain ⟨w,hw,he⟩:=hex u hu hf (Or.inl hi)
    exact ⟨w,hw,0,0,fun _=>⟨rfl,rfl⟩,by rw [he,sub_self,zero_smul,zero_smul];rfl⟩

private theorem ppavNormNegative4_representatives (r n:Fin 6) (hd:d5RectDegree n=4) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidenceNegative4 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    ∀ u,ppavRectD2 (-d) (-b) j (j+1) (j+2) u=0→d5TripleMap A.mean u=u→
      ∃ w,d5TripleMap A.mean w=w∧∃ a c:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0∧c=0)∧
        u-ppavRectD1 (-d) (-b) j (j+1) (j+2) w=
          (a • ppavIncidenceNegative4Representative r n,c • ppavIncidenceNegative4Representative r n,0) :=by
  intro d p A b j u hu hf
  apply ppavNormNegative_representatives A (D (-d) (-b) j) (D (-d) (-b) (j+1)) (D (-d) (-b) (j+2))
    (ppavIncidenceNegative4_moment r n) (n=r∨n=d5NodeNext r) (ppavIncidenceNegative4Representative r n)
  · intro hn
    have h:=ppavIncidenceNegative4Representative_spec r n hd hn
    exact ⟨h.1,h.2.1 _ (by fin_cases j <;> decide),
      h.2.1 _ (by fin_cases j <;> decide),h.2.2⟩
  · exact ppavIncidenceNegative4_exact r n hd
  · exact hu
  · exact hf

private theorem ppavNormNegative2_representatives (r n:Fin 6) (hd:d5RectDegree n=2) :
    let d:=d5RectBlockDegree n
    let p:=d5NodePointB r
    let A:=ppavIncidenceNegative2 n p hd
    let b:=fun a=>d5BlockWeight n a p
    let j:=d5ProbeDir n
    let X:=d5PairMap (D (-d) (-b) j)
    let Y:=d5PairMap (D (-d) (-b) (j+1))
    let Z:=d5PairMap (D (-d) (-b) (j+2))
    ∀ u,d5OpKoszul2 X Y Z u=0→d5TripleMap A.mean u=u→
      ∃ w,d5TripleMap A.mean w=w∧∃ a c:ℂ,(¬(n=r∨n=d5NodeNext r)→a=0∧c=0)∧
        u-d5OpKoszul1 X Y Z w=
          (a • ppavIncidenceNegative2Representative r n hd,c • ppavIncidenceNegative2Representative r n hd,0) :=by
  intro d p A b j X Y Z u hu hf
  apply ppavNormNegative_representatives A X Y Z (ppavIncidenceNegative2_moment r n hd)
    (n=r∨n=d5NodeNext r) (ppavIncidenceNegative2Representative r n hd)
  · intro hn
    have h:=ppavIncidenceNegative2Representative_spec r n hd hn
    exact ⟨h.1,h.2.1 _ (by fin_cases j <;> decide),
      h.2.1 _ (by fin_cases j <;> decide),h.2.2⟩
  · exact ppavIncidenceNegative2_exact r n hd
  · exact hu
  · exact hf

private def ppavNegFields4 (r n:Fin 6) (f:M (-(d5RectBlockDegree n))):PositiveFields :=
  fun s i v=>if s=r∧d5BlockLabel i=n then f.val v else 0

private def ppavNegFields2 (r n:Fin 6) (f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n))):PositiveFields :=
  fun s i v=>if s=r∧d5BlockLabel i=n then if i=d5RowPairIndex n 0 then f.1.val v else f.2.val v else 0

private theorem ppavNegFields4_blocks (r n:Fin 6) (hd:d5RectDegree n=4)
    (f:M (-(d5RectBlockDegree n))) (hf:(ppavIncidenceNegative4 n (d5NodePointB r) hd).mean f=f):
    ppavPositiveBlocks (fun s i v=>conj (ppavNegFields4 r n f s i v)):=by
  constructor
  · intro s t ht L v
    by_cases h:s=r∧t=n
    · rcases h with ⟨hs,htn⟩;subst s;subst t
      simpa [ppavNegFields4,d5RowStart_label] using ppavIncidenceNegative4_fixed_value n (d5NodePointB r) hd f hf L v
    · simp [ppavNegFields4,d5RowStart_label,h]
  · intro s t ht L
    have h:t≠n:=by intro h;subst t;rw [hd] at ht;norm_num at ht
    have h0:(fun v=>conj (ppavNegFields4 r n f s (d5RowPairIndex t 0) v))=(fun _=>0):=by
      funext v;simp [ppavNegFields4,d5RowPairIndex_label t ht 0,h]
    have h1:(fun v=>conj (ppavNegFields4 r n f s (d5RowPairIndex t 1) v))=(fun _=>0):=by
      funext v;simp [ppavNegFields4,d5RowPairIndex_label t ht 1,h]
    rw [h0,h1]
    unfold d5RectPairDeckFun;split <;> simp

private theorem ppavNegFields2_blocks (r n:Fin 6) (hd:d5RectDegree n=2)
    (f:M (-(d5RectBlockDegree n))×M (-(d5RectBlockDegree n)))
    (hf:(ppavIncidenceNegative2 n (d5NodePointB r) hd).mean f=f):
    ppavPositiveBlocks (fun s i v=>conj (ppavNegFields2 r n f s i v)):=by
  constructor
  · intro s t ht L v
    have h:t≠n:=by intro h;subst t;rw [hd] at ht;norm_num at ht
    simp [ppavNegFields2,d5RowStart_label,h]
  · intro s t ht L
    by_cases h:s=r∧t=n
    · rcases h with ⟨hs,htn⟩;subst s;subst t
      have hi:d5RowPairIndex n 1≠d5RowPairIndex n 0:=by fin_cases n <;> decide
      have h0:(fun v=>conj (ppavNegFields2 r n f r (d5RowPairIndex n 0) v))=fun v=>conj (f.1.val v):=by
        funext v;simp [ppavNegFields2,d5RowPairIndex_label n hd 0]
      have h1:(fun v=>conj (ppavNegFields2 r n f r (d5RowPairIndex n 1) v))=fun v=>conj (f.2.val v):=by
        funext v;simp [ppavNegFields2,d5RowPairIndex_label n hd 1,hi]
      rw [h0,h1]
      exact ppavIncidenceNegative2_fixed_value n (d5NodePointB r) hd f hf L
    · have h0:(fun v=>conj (ppavNegFields2 r n f s (d5RowPairIndex t 0) v))=(fun _=>0):=by
        funext v;simp [ppavNegFields2,d5RowPairIndex_label t ht 0,h]
      have h1:(fun v=>conj (ppavNegFields2 r n f s (d5RowPairIndex t 1) v))=(fun _=>0):=by
        funext v;simp [ppavNegFields2,d5RowPairIndex_label t ht 1,h]
      rw [h0,h1]
      unfold d5RectPairDeckFun;split <;> simp

end
end TruthMines.Results.WeakSemiregularityObstruction
