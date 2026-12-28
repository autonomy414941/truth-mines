module

public import TruthMines.Core.Complexity.SubexponentialSAT.PrimeEnvelope

/-! Polynomial overhead of the full seed search and both leaf setup
paths. The number of seed words is polynomial because the number of
rows and nodes is fixed while each runtime code width is logarithmic. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression

theorem nat_le_two_pow (n : ℕ) : n≤2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^n := by positivity
    omega

def tablesEnvelope (Q s B : ℕ) : ℕ :=
  let g := 2^s
  colorPairCost Q s B B B B+incidenceLabelsCost Q g B+
    bucketAtCost (.reg slotCount) ((g*g)^Q) B+groupLabelsCost Q g B+groupActiveCost Q B+
    bucketAtCost (groupLenExpr Q) (Q*g) (Q*B)

theorem colorPairCost_le (Q s dv de d f B : ℕ) (hv : dv≤B) (he : de≤B) (hd : d≤B) (hf : f≤B) :
    colorPairCost Q s dv de d f≤colorPairCost Q s B B B B := by
  unfold colorPairCost colorComputeCost allocCost
  gcongr

theorem tablesComputeCost_le {Q s d k dv de B : ℕ} (hd : d≤B) (hf : (clauseBase (2*d))^k≤B)
    (hn : (clauseBase (2*d))^k*(2*d)≤B) (hv : dv≤B) (he : de≤B) :
    tablesComputeCost Q s d k dv de≤tablesEnvelope Q s B := by
  have hColor := colorPairCost_le Q s dv de d ((clauseBase (2*d))^k) B hv he hd hf
  unfold tablesComputeCost tablesEnvelope incidenceLabelsCost bucketAtCost bucketComputeCost groupLabelsCost groupActiveCost labelPrepCost allocCost
  dsimp only
  gcongr

theorem tablesEnvelope_poly (Q s : ℕ) : PolyBound (tablesEnvelope Q s) := by
  unfold tablesEnvelope colorPairCost colorComputeCost incidenceLabelsCost bucketAtCost bucketComputeCost groupLabelsCost groupActiveCost labelPrepCost allocCost
  dsimp only
  poly_bound

def scheduleSearchEnvelope (Q s B : ℕ) : ℕ :=
  2+RadixMachine.initCost (A:=Buffer) seedRoles seedTotalLen seedTotalLen 2 B+
    (tablesEnvelope Q s B+scheduleTestCost Q s+2+13*B+5)*((2*(B+1))^(Q*s)*(2*(B+1))^(Q*s))+1

theorem scheduleSearchEnvelope_poly (Q s : ℕ) : PolyBound (scheduleSearchEnvelope Q s) := by
  unfold scheduleSearchEnvelope RadixMachine.initCost
  repeat' first
    | exact tablesEnvelope_poly Q s
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul
    | apply PolyBound.pow

theorem scheduleSearchCost_le {Q s d k dv de B : ℕ} (hd : d≤B) (hf : (clauseBase (2*d))^k≤B)
    (hn : (clauseBase (2*d))^k*(2*d)≤B) (hv : dv≤B) (he : de≤B)
    (hDV : 2^dv≤2*(d+1)) (hDE : 2^de≤2*((clauseBase (2*d))^k+1))
    (hlen : seedPairLength Q s dv de≤B) :
    scheduleSearchCost Q s d k dv de≤scheduleSearchEnvelope Q s B := by
  have hCount := seedSearch_card_le Q s dv de d ((clauseBase (2*d))^k) hDV hDE
  have hCount' : (validRadixWords 2 (seedPairLength Q s dv de) (seedPairLength Q s dv de)).card≤
      (2*(B+1))^(Q*s)*(2*(B+1))^(Q*s) := hCount.trans (by gcongr)
  have hTables := tablesComputeCost_le hd hf hn hv he (Q:=Q) (s:=s)
  have hInit := radixInitCost_le seedRoles seedTotalLen seedTotalLen 2 hlen
  unfold scheduleSearchCost scheduleSearchEnvelope scheduleCandidateCost
  dsimp only
  gcongr

noncomputable def groupedPrepareEnvelope (Q s R c B : ℕ) : ℕ :=
  setManyCost (groupedSetup Q (2^s) R c)+widthPairCost Q s B B+scheduleSearchEnvelope Q s B+
    fixedLoadsCost (coefficientPayload Q (2^s) R (by positivity))

theorem groupedPrepareEnvelope_poly (Q s R c : ℕ) : PolyBound (groupedPrepareEnvelope Q s R c) := by
  unfold groupedPrepareEnvelope widthPairCost widthComputeCost
  repeat' first
    | exact scheduleSearchEnvelope_poly Q s
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem groupedPrepareCost_le {Q s R c d k dv de B : ℕ} (hd : d≤B) (hf : (clauseBase (2*d))^k≤B)
    (hn : (clauseBase (2*d))^k*(2*d)≤B) (hDV : 2^dv≤2*(d+1)) (hDE : 2^de≤2*((clauseBase (2*d))^k+1))
    (hV : 2*(d+1)≤B) (hE : 2*((clauseBase (2*d))^k+1)≤B)
    (hLen : Q*(s*(2*(d+1)))+Q*(s*(2*((clauseBase (2*d))^k+1)))≤B) :
    groupedPrepareCost Q s R c d k dv de≤groupedPrepareEnvelope Q s R c B := by
  have hv := (nat_le_two_pow dv).trans hDV
  have he := (nat_le_two_pow de).trans hDE
  have hlen : seedPairLength Q s dv de≤B := by
    unfold seedPairLength
    exact (show Q*(s*dv)+Q*(s*de)≤Q*(s*(2*(d+1)))+Q*(s*(2*((clauseBase (2*d))^k+1))) from by gcongr).trans hLen
  have hSearch := scheduleSearchCost_le hd hf hn (hv.trans hV) (he.trans hE) hDV hDE hlen (Q:=Q) (s:=s)
  unfold groupedPrepareCost groupedPrepareEnvelope widthPairCost widthComputeCost
  gcongr

def leafOverheadEnvelope (k C Q s B : ℕ) : ℕ :=
  bitmapComputeCost k B+(largeLeafExpr k C Q s).slots+5

theorem leafOverheadEnvelope_poly (k C Q s : ℕ) : PolyBound (leafOverheadEnvelope k C Q s) := by
  unfold leafOverheadEnvelope bitmapComputeCost allocCost
  poly_bound

theorem leafOverhead_le {d k C Q s B : ℕ} (hn : (clauseBase (2*d))^k*(2*d)≤B) :
    leafOverhead d k C Q s≤leafOverheadEnvelope k C Q s B := by
  unfold leafOverhead leafOverheadEnvelope bitmapComputeCost allocCost
  gcongr

def assignmentCheckEnvelope (B : ℕ) : ℕ :=
  allocCost (.reg factorCount) B+setManyCost markerSetup+39*B+1+setManyCost acceptSetup+24*B+1

theorem assignmentCheckCost_le {d k B : ℕ} (hf : (clauseBase (2*d))^k≤B) (hn : (clauseBase (2*d))^k*(2*d)≤B) :
    assignmentCheckCost d k≤assignmentCheckEnvelope B := by
  unfold assignmentCheckCost assignmentCheckEnvelope allocCost
  dsimp only
  gcongr

def fallbackEnvelope (R B : ℕ) : ℕ :=
  setManyCost (fallbackSetup R)+RadixMachine.initCost (A:=Buffer) fallbackRoles variableCount fallbackCap 2 B+
    (assignmentCheckEnvelope B+3+13*B+5)+1

theorem fallbackEnvelope_poly (R : ℕ) : PolyBound (fallbackEnvelope R) := by
  unfold fallbackEnvelope assignmentCheckEnvelope allocCost RadixMachine.initCost
  poly_bound

theorem validBinaryWords_pos (d R : ℕ) : 0<(validRadixWords 2 d R).card := by
  apply Finset.card_pos.mpr
  refine ⟨List.replicate d 0,mem_validRadixWords.mpr ⟨?_,by simp,?_⟩⟩
  · intro x hx
    have he := List.eq_of_mem_replicate hx
    simp [he]
  · simp

theorem fallbackSearchCost_le {d k R B : ℕ} (hd : d≤B) (hf : (clauseBase (2*d))^k≤B)
    (hn : (clauseBase (2*d))^k*(2*d)≤B) :
    fallbackSearchCost d k R≤fallbackEnvelope R B*(validRadixWords 2 d R).card := by
  let n := (validRadixWords 2 d R).card
  have hpos : 0<n := validBinaryWords_pos d R
  have hStep := assignmentCheckCost_le hf hn
  have hInit := radixInitCost_le fallbackRoles variableCount fallbackCap 2 hd
  calc
    _ ≤ setManyCost (fallbackSetup R)+RadixMachine.initCost (A:=Buffer) fallbackRoles variableCount fallbackCap 2 B+
      (assignmentCheckEnvelope B+3+13*B+5)*n+1 := by
      unfold fallbackSearchCost fallbackStepCost
      dsimp only [n]
      gcongr
    _ ≤ _ := affine_factor_le _ _ _ _ hpos

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
