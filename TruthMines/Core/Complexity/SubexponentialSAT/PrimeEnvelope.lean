module

public import TruthMines.Core.Complexity.SubexponentialSAT.JetEnvelope

/-! Trial-prime enumeration and every interpolation stage contribute
only polynomial overhead to the genuine separated jet count. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters

open Finset FiniteStackTM2.Structured BoundedLanguage.Expression ModularPolynomial

theorem divisorStepCost_le (t k : ℕ) {J B : ℕ} (h : J≤B) :
    divisorStepCost t k J≤divisorStepCost t k B := by
  unfold divisorStepCost nodePrepareCost linearCost repeatCost repeatStepCost productCost
  gcongr

theorem divisorCost_le (Q t : ℕ) {J B : ℕ} (h : J≤B) :
    divisorCost Q t J≤divisorCost Q t B := by
  have hSup : (univ : Finset (Fin Q)).sup (fun k => divisorStepCost t k.val J)≤
      (univ : Finset (Fin Q)).sup (fun k => divisorStepCost t k.val B) := by
    apply Finset.sup_le
    intro k hk
    exact (divisorStepCost_le t k.val h).trans (le_sup (f:=fun k => divisorStepCost t k.val B) hk)
  have hConst := constantCost_le one h
  unfold divisorCost divisorLoopCost
  gcongr

theorem nodeValueCost_le (Q t : ℕ) {p J B : ℕ} (hp : p≤B) (hJ : J≤B) :
    nodeValueCost p Q J t≤nodeValueCost B Q B t := by
  have hDiv := divisorCost_le Q t hJ
  unfold nodeValueCost targetLoadCost inverseCost solveCost interpEvaluateCost constantCost
  gcongr

theorem interpolateCost_le (Q : ℕ) {p J B : ℕ} (hp : p≤B) (hJ : J≤B) :
    interpolateCost p Q J≤ interpolateCost B Q B := by
  have hSup : (univ : Finset (Fin Q)).sup (fun t => nodeValueCost p Q J t.val)≤
      (univ : Finset (Fin Q)).sup (fun t => nodeValueCost B Q B t.val) := by
    apply Finset.sup_le
    intro t ht
    exact (nodeValueCost_le Q t.val hp hJ).trans (le_sup (f:=fun t => nodeValueCost B Q B t.val) ht)
  unfold interpolateCost
  gcongr

theorem PolyBound_sub {f g : ℕ→ℕ} (hf : PolyBound f) : PolyBound (fun B => f B-g B) :=
  hf.of_le (fun _ => Nat.sub_le _ _)

theorem interpolateCost_poly (Q : ℕ) : PolyBound (fun B => interpolateCost B Q B) := by
  unfold interpolateCost nodeValueCost divisorCost divisorLoopCost divisorStepCost nodePrepareCost
    linearCost repeatCost repeatStepCost productCost targetLoadCost inverseCost solveCost interpEvaluateCost constantCost
  repeat' first
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul
    | apply PolyBound_sub
    | (apply PolyBound.sup; intro i hi)

theorem primeInitCost_le (Q D : ℕ) {d J B : ℕ} (hd : d≤B) (hJ : J≤B) :
    primeInitCost Q D d J≤primeInitCost Q D B B := by
  unfold primeInitCost allocListCost allocCost
  gcongr

noncomputable def primeOutsideEnvelope (Q g R B : ℕ) : ℕ :=
  trialCost B+primeInitCost Q (localScale (α:=Fin g) (Q:=Q) R) B B+interpolateCost B Q B+4

theorem primeOutsideEnvelope_poly (Q g R : ℕ) : PolyBound (primeOutsideEnvelope Q g R) := by
  unfold primeOutsideEnvelope trialCost primeInitCost allocListCost allocCost
  repeat' first
    | exact interpolateCost_poly Q
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul
    | apply PolyBound_sub

theorem primeCandidateCost_le_envelope {d k Q g b R p J B : ℕ} (C : Context d k Q g b)
    (hQ : 0<Q) (hJ : 0<J) (hp : p≤B) (h : LeafRuntimeSizes C R J B) :
    primeCandidateCost C R p J≤
      (primeOutsideEnvelope Q g R B+jetTableEnvelope Q g R (exceptionalModes (Fin g) Q R).card B)*separatedMax C R J := by
  let E := (exceptionalModes (Fin g) Q R).card
  let n := separatedMax C R J
  have hn : 0<n := separatedMax_pos C R J hQ hJ
  have hTrial : trialCost p≤trialCost B := by unfold trialCost; gcongr
  have hInit := primeInitCost_le Q (localScale (α:=Fin g) (Q:=Q) R) h.variables' h.order
  have hInter := interpolateCost_le Q hp h.order
  have hJet := jetTableCost_le_envelope C hQ hJ h
  have hRest : trialCost p+primeInitCost Q (localScale (α:=Fin g) (Q:=Q) R) d J+interpolateCost p Q J+4≤primeOutsideEnvelope Q g R B := by
    unfold primeOutsideEnvelope
    omega
  calc
    _ = (trialCost p+primeInitCost Q (localScale (α:=Fin g) (Q:=Q) R) d J+interpolateCost p Q J+4)+jetTableCost C R J := by
      unfold primeCandidateCost primeValueCost
      ring
    _ ≤ primeOutsideEnvelope Q g R B+jetTableEnvelope Q g R E B*n := Nat.add_le_add hRest hJet
    _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add (absorbConst _ _ hn) le_rfl

noncomputable def primeScanEnvelope (Q g R B : ℕ) : ℕ :=
  setManyCost (primeScanSetup Q)+(primeOutsideEnvelope Q g R B+jetTableEnvelope Q g R (exceptionalModes (Fin g) Q R).card B+9)*(B+1)+1

theorem primeScanEnvelope_poly (Q g R : ℕ) : PolyBound (primeScanEnvelope Q g R) := by
  unfold primeScanEnvelope
  repeat' first
    | exact primeOutsideEnvelope_poly Q g R
    | exact jetTableEnvelope_poly Q g R (exceptionalModes (Fin g) Q R).card
    | exact PolyBound.const _
    | exact PolyBound.id
    | apply PolyBound.add
    | apply PolyBound.mul

theorem primeScanCost_le_envelope {d k Q g b R P J B : ℕ} (C : Context d k Q g b)
    (hQ : 0<Q) (hJ : 0<J) (hP : P≤B) (h : LeafRuntimeSizes C R J B) :
    primeScanCost C R P J≤primeScanEnvelope Q g R B*separatedMax C R J := by
  let E := (exceptionalModes (Fin g) Q R).card
  let n := separatedMax C R J
  let step := primeOutsideEnvelope Q g R B+jetTableEnvelope Q g R E B
  have hn : 0<n := separatedMax_pos C R J hQ hJ
  have hSup : primeBodyBound C R P J≤step*n := by
    unfold primeBodyBound
    apply Finset.sup_le
    intro p hp
    have hpB : p≤B := by have := mem_range.mp hp; omega
    exact primeCandidateCost_le_envelope C hQ hJ hpB h
  have hStep : primeBodyBound C R P J+9≤(step+9)*n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hSup (absorbConst _ _ hn)
  have hMul : (primeBodyBound C R P J+9)*(P+1-firstCandidate Q)≤((step+9)*(B+1))*n := by
    calc
      _ ≤ ((step+9)*n)*(B+1) := Nat.mul_le_mul hStep (by omega)
      _ = _ := by ring
  unfold primeScanCost primeScanEnvelope
  conv_rhs => rw [Nat.add_mul,Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add (absorbConst _ _ hn) hMul) hn

end TruthMines.Core.Complexity.SubexponentialSAT.LeafRegisters
