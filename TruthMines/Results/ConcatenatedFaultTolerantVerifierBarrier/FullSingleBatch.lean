module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalHierarchy

/-! Complete tensor of arbitrary single-wire operators and exact
collection of idle spectator Bell noise. The product is independent
on the physical wires and preserves any wire on which its component
is the identity, even if other coordinates are entangled. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def fullSingleBatch {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  ((List.finRange n).map fun k => wireSingleOperator k (A k)).prod

theorem fullSingleBatch_apply {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : ABNOut n) :
    fullSingleBatch A x y=∏ w, A w (x w) (y w) := by
  classical
  change wireFamilyProduct (d:=fun _ : Fin n => 1) registerSingle
    (fun i => singleQubitOperator (A i)) (List.finRange n) x y = _
  rw [wireFamilyProduct_apply_cover _ _ (fun i j h _ _ => h) _ (List.nodup_finRange n)]
  · rw [Fin.prod_univ_def]
    rfl
  · intro j; exact ⟨j,by simp,0,rfl⟩

theorem fullSingleBatch_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch (fun w => A w*B w)=fullSingleBatch A*fullSingleBatch B := by
  unfold fullSingleBatch
  simp only [wireSingleOperator_mul]
  symm
  exact listProd_map_mul _ _ _ (List.nodup_finRange n)
    (fun i j h => wireSingleOperator_comm i j h (A i) (B j))

theorem fullSingleBatch_one {n : ℕ} :
    fullSingleBatch (fun _ : Fin n => 1)=1 := by
  unfold fullSingleBatch
  simp [wireSingleOperator_one]

theorem fullSingleBatch_identity_wire {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin n) (h : A w=1) (x y : ABNOut n) (hne : x w≠y w) :
    fullSingleBatch A x y=0 := by
  rw [fullSingleBatch_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [h,Matrix.one_apply_ne hne])

theorem fullSingleBatch_bell {n : ℕ} (P : Fin n → ABNBellLabel) :
    fullSingleBatch (fun w => (P w).pauliMat)=bellPauliStringOp P :=
  (bellPauliStringOp_eq_wireBellProduct P).symm

/-- Tensor an operator on the inactive wires with identity on active
physical frame representatives. -/
def maskedInactive {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin (ftConcatM L)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈frameActiveWireList hlv then 1 else A w

theorem inactiveBatch_eq_fullSingleBatch {L lv r : ℕ} (hlv : lv+1+r=L)
    (A : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    inactiveBatch hlv A=fullSingleBatch (maskedInactive hlv A) := by
  classical
  unfold inactiveBatch frameInactiveWireList fullSingleBatch
  generalize List.finRange (ftConcatM L)=ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    by_cases h : w∈frameActiveWireList hlv
    · have hf : decide (w∉frameActiveWireList hlv)=false := decide_eq_false (fun hn => hn h)
      rw [List.filter_cons]
      simp only [hf,List.map_cons,List.prod_cons]
      have hm : maskedInactive hlv A w=1 := ite_eq_left h
      rw [hm,wireSingleOperator_one,one_mul]
      exact ih
    · have hf : decide (w∉frameActiveWireList hlv)=true := decide_eq_true h
      rw [List.filter_cons]
      simp only [hf,↓reduceIte,List.map_cons,List.prod_cons]
      have hm : maskedInactive hlv A w=A w := ite_eq_right h
      rw [hm,ih]

def editorIdleEncSingle {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ
  | 0,_ => 1
  | j+1,w => if hj : j<L then
      maskedInactive (frameDepth_eq (⟨j,hj⟩ : Fin L)) (encoderInactiveMatrix ⟨j,hj⟩ P) w *
        editorIdleEncSingle P j w else editorIdleEncSingle P j w

def editorIdleDecSingle {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ
  | 0,_ => 1
  | j+1,w => if hj : j<L then editorIdleDecSingle P j w *
      maskedInactive (frameDepth_eq (⟨j,hj⟩ : Fin L)) (decoderInactiveMatrix ⟨j,hj⟩ P) w
      else editorIdleDecSingle P j w

theorem editorIdleEnc_eq_fullSingleBatch {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (s : ℕ) :
    editorIdleEnc P s=fullSingleBatch (editorIdleEncSingle P s) := by
  induction s with
  | zero => exact fullSingleBatch_one.symm
  | succ s ih =>
    by_cases h : s<L
    · rw [editorIdleEnc,dite_eq_left h,inactiveBatch_eq_fullSingleBatch,ih,←fullSingleBatch_mul]
      congr 1; funext w; rw [editorIdleEncSingle,dite_eq_left h]
    · rw [editorIdleEnc,dite_eq_right h,ih]
      congr 1; funext w; rw [editorIdleEncSingle,dite_eq_right h]

theorem editorIdleDec_eq_fullSingleBatch {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (s : ℕ) :
    editorIdleDec P s=fullSingleBatch (editorIdleDecSingle P s) := by
  induction s with
  | zero => exact fullSingleBatch_one.symm
  | succ s ih =>
    by_cases h : s<L
    · rw [editorIdleDec,dite_eq_left h,inactiveBatch_eq_fullSingleBatch,ih,←fullSingleBatch_mul]
      congr 1; funext w; rw [editorIdleDecSingle,dite_eq_left h]
    · rw [editorIdleDec,dite_eq_right h,ih]
      congr 1; funext w; rw [editorIdleDecSingle,dite_eq_right h]

theorem idleBellStage_clean {n : ℕ} (P : ℕ → Fin n → ABNBellLabel) (s : ℕ) (w : Fin n)
    (h : ∀ t<s,P t w=.bI) : idleBellStage P s w=1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [idleBellStage,h s (by omega),ih (fun t ht => h t (by omega)),mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Every root which is activated before a depth j is acted on by no
inactive-wire noise in that or any subsequent frame stage. -/
theorem editorIdleDecSingle_root {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (j : Fin L) (w : Fin (ftConcatM L)) (hw : w∈frameActiveWireList (frameDepth_eq j)) :
    ∀ s≤L, (∀ k<s, j.1≤k) → editorIdleDecSingle P s w=1 := by
  intro s
  induction s with
  | zero => intro _ _; rfl
  | succ s ih =>
    intro hs hj
    have hsl : s<L := by omega
    rw [editorIdleDecSingle,dite_eq_left hsl,ih (by omega) (fun k hk => hj k (by omega))]
    have he := frameActive_mono j (⟨s,hsl⟩ : Fin L) (hj s (by omega)) w hw
    rw [maskedInactive,ite_eq_left he,mul_one]

/-- A clean freshly activated representative sees identity preprocessing:
all earlier spectator Bell factors on that wire are identity, and
every later stage regards it as an active wire. -/
theorem editorIdleEncSingle_clean_activated {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (j : Fin L) (w : Fin (ftConcatM L)) (hw : w∈frameActiveWireList (frameDepth_eq j))
    (hclean : ∀ t<encoderStart j,P t w=.bI) :
    ∀ s≤L, editorIdleEncSingle P s w=1 := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hsl : s<L := by omega
    rw [editorIdleEncSingle,dite_eq_left hsl,ih (by omega),mul_one]
    by_cases hsj : j.1≤s
    · have he := frameActive_mono j (⟨s,hsl⟩ : Fin L) hsj w hw
      rw [maskedInactive,ite_eq_left he]
    · unfold maskedInactive
      split_ifs with ha
      · rfl
      · unfold encoderInactiveMatrix
        apply idleBellStage_clean
        intro t ht
        apply hclean
        unfold encoderStart
        change 1+6*s+t<1+6*j.1
        omega

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
