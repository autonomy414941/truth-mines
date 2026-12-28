module

public import TruthMines.Core.Complexity.SubexponentialSAT.EnumerationEnvelope

/-! Bound the entire table of Hasse jets by its true separated
enumeration count times a uniform polynomial envelope. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression
open scoped Classical

theorem smallSupportPairs_pos (d j : ℕ) : 0<smallSupportPairs (Fin d) j := by
  unfold smallSupportPairs
  have he : (∅ : Finset (Fin d))∈(univ : Finset (Finset (Fin d))).filter (fun E => E.card≤j) := by simp
  have h := single_le_sum (f:=fun E : Finset (Fin d) => 2^E.card) (fun _ _ => Nat.zero_le _) he
  have h' : 1≤∑ E ∈ (univ : Finset (Finset (Fin d))).filter (fun E => E.card≤j),2^E.card := by simpa using h
  omega

theorem separatedCount_pos {d k Q g b : ℕ} (C : Context d k Q g b) (R : ℕ) (t : Fin Q) (j : ℕ) :
    0<separatedEnumerationCount C.L R t j := by
  unfold separatedEnumerationCount
  exact Nat.mul_pos (Nat.mul_pos (smallSupportPairs_pos d j) (measurementCount_pos g Q b R)) (groupAssignmentCount_pos C t)

noncomputable def jetStepEnvelope (Q g R E B : ℕ) : ℕ :=
  (supportEnvelope Q g R E B+parityCost B+jetAddCost+13*B+5)+1

noncomputable def jetTableStepEnvelope (Q g R E B : ℕ) : ℕ :=
  (2+RadixMachine.initCost (A:=Buffer) supportEnumRoles variableCount jetDegree 3 B)+
    jetStepEnvelope Q g R E B+((range Q).sup fun t => (jetAddress t).slots+2)

theorem jetStepEnvelope_poly (Q g R E : ℕ) : PolyBound (jetStepEnvelope Q g R E) := by
  unfold jetStepEnvelope parityCost
  repeat' first
    | exact supportEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem jetTableStepEnvelope_poly (Q g R E : ℕ) : PolyBound (jetTableStepEnvelope Q g R E) := by
  unfold jetTableStepEnvelope RadixMachine.initCost
  repeat' first
    | exact jetStepEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem jetTableStep_le_envelope {d k Q g b R J B : ℕ} {C : Context d k Q g b}
    (t : Fin Q) (j : ℕ) (h : LeafRuntimeSizes C R J B) :
    jetTableStepCost C R t J j≤jetTableStepEnvelope Q g R (exceptionalModes (Fin g) Q R).card B*
      separatedEnumerationCount C.L R t j := by
  let E := (exceptionalModes (Fin g) Q R).card
  let Y := Fintype.card (Fin g→GroupMeasurements (Fin g) Q b R)
  let A := groupAssignmentCount C.L t
  let S := smallSupportPairs (Fin d) j
  let n := Y*A
  let w := S*n
  have hY := measurementCount_pos g Q b R
  have hA := groupAssignmentCount_pos C t
  have hn : 0<n := Nat.mul_pos hY hA
  have hS : 0<S := smallSupportPairs_pos d j
  have hw : 0<w := Nat.mul_pos hS hn
  have hSupport := supportEvaluate_le_envelope (supportSpecOfWord C R t []) h
  have hParity : parityCost d≤parityCost B := by unfold parityCost; gcongr; exact h.variables'
  have hInner : jetStepCost C R t J+13*d+5≤(supportEnvelope Q g R E B+parityCost B+jetAddCost+13*B+5)*n := by
    unfold jetStepCost
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hSupport
      (hParity.trans (absorbConst _ _ hn))) (absorbConst _ _ hn))
      ((Nat.mul_le_mul_left 13 h.variables').trans (absorbConst _ _ hn))) (absorbConst _ _ hn)
  have hRadix := radixInitCost_le supportEnumRoles variableCount jetDegree 3 h.variables'
  have hAddress : (jetAddress t.val).slots+2≤(range Q).sup (fun t => (jetAddress t).slots+2) :=
    le_sup (f:=fun t => (jetAddress t).slots+2) (mem_range.mpr t.isLt)
  have hSep : separatedEnumerationCount C.L R t j=w := by
    change S*Y*A=S*(Y*A)
    exact Nat.mul_assoc _ _ _
  have hEnum : jetEnumCost C R t J j≤jetStepEnvelope Q g R E B*w := by
    unfold jetEnumCost jetStepEnvelope
    calc
      _ ≤ ((supportEnvelope Q g R E B+parityCost B+jetAddCost+13*B+5)*n)*S+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hInner) _
      _ = (supportEnvelope Q g R E B+parityCost B+jetAddCost+13*B+5)*w+1 := by unfold w; ring
      _ ≤ _ := by
        conv_rhs => rw [Nat.add_mul,one_mul]
        exact Nat.add_le_add_left (by omega : 1≤w) _
  rw [hSep]
  unfold jetTableStepCost jetEvaluateCost jetTableStepEnvelope
  rw [Nat.add_mul,Nat.add_mul]
  have hInit : 2+RadixMachine.initCost (A:=Buffer) supportEnumRoles variableCount jetDegree 3 d≤
      (2+RadixMachine.initCost (A:=Buffer) supportEnumRoles variableCount jetDegree 3 B)*w :=
    (Nat.add_le_add_left hRadix _).trans (absorbConst _ _ hw)
  have hStore := hAddress.trans (absorbConst _ _ hw)
  dsimp only [E] at hEnum ⊢
  omega

noncomputable def separatedMax {d k Q g b : ℕ} (C : Context d k Q g b) (R J : ℕ) : ℕ :=
  (univ : Finset (Fin Q)).sup fun t => (univ : Finset (Fin J)).sup fun j => separatedEnumerationCount C.L R t j.val

theorem separatedMax_ge {d k Q g b : ℕ} (C : Context d k Q g b) (R J : ℕ) (t : Fin Q) (j : Fin J) :
    separatedEnumerationCount C.L R t j.val≤separatedMax C R J :=
  (le_sup (f:=fun j : Fin J => separatedEnumerationCount C.L R t j.val) (mem_univ j)).trans
    (le_sup (f:=fun t : Fin Q => (univ : Finset (Fin J)).sup fun j => separatedEnumerationCount C.L R t j.val) (mem_univ t))

theorem separatedMax_pos {d k Q g b : ℕ} (C : Context d k Q g b) (R J : ℕ) (hQ : 0<Q) (hJ : 0<J) :
    0<separatedMax C R J :=
  (separatedCount_pos C R ⟨0,hQ⟩ 0).trans_le (separatedMax_ge C R J ⟨0,hQ⟩ ⟨0,hJ⟩)

noncomputable def jetRowEnvelope (Q g R E B : ℕ) : ℕ :=
  setManyCost jetRowSetup+(jetTableStepEnvelope Q g R E B+9)*B+1

noncomputable def jetTableEnvelope (Q g R E B : ℕ) : ℕ :=
  jetRowEnvelope Q g R E B*Q+1

theorem jetTableEnvelope_poly (Q g R E : ℕ) : PolyBound (jetTableEnvelope Q g R E) := by
  unfold jetTableEnvelope jetRowEnvelope
  repeat' first
    | exact jetTableStepEnvelope_poly Q g R E
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem jetTableCost_le_envelope {d k Q g b R J B : ℕ} (C : Context d k Q g b)
    (hQ : 0<Q) (hJ : 0<J) (h : LeafRuntimeSizes C R J B) :
    jetTableCost C R J≤jetTableEnvelope Q g R (exceptionalModes (Fin g) Q R).card B*separatedMax C R J := by
  let E := (exceptionalModes (Fin g) Q R).card
  let n := separatedMax C R J
  have hn : 0<n := separatedMax_pos C R J hQ hJ
  have hEach (t : Fin Q) (j : Fin J) : jetTableStepCost C R t J j.val≤jetTableStepEnvelope Q g R E B*n :=
    (jetTableStep_le_envelope t j.val h).trans (Nat.mul_le_mul_left _ (separatedMax_ge C R J t j))
  have hRow (t : Fin Q) : jetRowCost C R t J≤jetRowEnvelope Q g R E B*n := by
    have hSup : (univ : Finset (Fin J)).sup (fun j => jetTableStepCost C R t J j.val)≤jetTableStepEnvelope Q g R E B*n :=
      Finset.sup_le fun j _ => hEach t j
    have hStep : (univ : Finset (Fin J)).sup (fun j => jetTableStepCost C R t J j.val)+9≤(jetTableStepEnvelope Q g R E B+9)*n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add hSup (absorbConst _ _ hn)
    have hMul : ((univ : Finset (Fin J)).sup (fun j => jetTableStepCost C R t J j.val)+9)*J≤
        ((jetTableStepEnvelope Q g R E B+9)*B)*n := by
      calc
        _ ≤ ((jetTableStepEnvelope Q g R E B+9)*n)*B := Nat.mul_le_mul hStep h.order
        _ = _ := by ring
    unfold jetRowCost jetRowEnvelope
    conv_rhs => rw [Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add (absorbConst _ _ hn) hMul) hn
  have hSup : (univ : Finset (Fin Q)).sup (fun t => jetRowCost C R t J)≤jetRowEnvelope Q g R E B*n :=
    Finset.sup_le fun t _ => hRow t
  unfold jetTableCost jetTableEnvelope
  conv_rhs => rw [Nat.add_mul,one_mul]
  have hMul : (univ : Finset (Fin Q)).sup (fun t => jetRowCost C R t J)*Q≤(jetRowEnvelope Q g R E B*Q)*n := by
    calc
      _ ≤ (jetRowEnvelope Q g R E B*n)*Q := Nat.mul_le_mul_right _ hSup
      _ = _ := by ring
  exact Nat.add_le_add hMul hn

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
