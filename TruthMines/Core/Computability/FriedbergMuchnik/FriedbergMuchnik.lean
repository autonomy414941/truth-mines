/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Computability.FriedbergMuchnik.TuringJump

/-!
# The Friedberg–Muchnik Theorem (Solution to Post's Problem)

This module formalizes the classical finite-injury priority construction of Friedberg (1957) and
Muchnik (1956), solving Post's Problem (1944) by constructing two Turing-incomparable recursively
enumerable sets `fmSetA` and `fmSetB`, and hence two incomparable r.e. Turing degrees strictly
between `0` and `0'` in Mathlib's `TuringDegree`:

1. **Primitive Recursive Priority Construction** (`fmStage`, `primrec_fmStage`, `fmSetA`, `fmSetB`,
   `rePred_fmSetA`, `rePred_fmSetB`):
   stagewise state `(maskA, maskB, nextW, reqs)` where bits in `maskA`/`maskB` only ever turn from
   `0` to `1`, witnesses are pairwise distinct and strictly below `nextW`, and whenever requirement
   `i` acts at stage `s` (enumerating its witness into its target set and preserving the oracle set
   below `s`), every lower-priority requirement `j > i` is injured and reassigned a fresh witness
   `≥ max nextW s`.
2. **Stagewise Priority Invariants & Finite-Injury Stabilization** (`fmInv`,
   `exists_no_act_after`, `req_satisfied`):
   by strong induction on priority `i`, every requirement is injured only finitely often,
   stabilizes permanently, and diagonalizes against `ofNat OracleCode i.div2`.
3. **Landmark Theorems**:
   - `friedberg_muchnik`:
     `∃ A B : ℕ → Prop, REPred A ∧ REPred B ∧ ¬ (charPart A ≤ᵀ charPart B) ∧ ¬ (charPart B ≤ᵀ charPart A)`
   - `exists_incomparable_re_turingDegrees`:
     existence of incomparable r.e. degrees strictly between `zeroDegree` and
     `turingDegreeJump zeroDegree` in `TuringDegree`.

## References

- E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bull. Amer. Math. Soc. 50 (1944), 284–316.
- A. A. Muchnik, *On the unsolvability of the problem of reducibility in the theory of algorithms*,
  Dokl. Akad. Nauk SSSR 108 (1956), 194–197.
- R. M. Friedberg, *Two recursively enumerable sets of incomparable degrees of unsolvability
  (solution of Post's problem, 1944)*, Proc. Natl. Acad. Sci. USA 43 (1957), 236–238.
- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter V.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 7.
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable
open scoped Computability

namespace TruthMines.Core.Computability.FriedbergMuchnik

/-! ### Stagewise finite-injury priority state and primitive recursive transition -/

/-- Record `(w, r, sat)` for a single priority requirement: current witness `w`, restraint stage
`r`, and satisfaction flag `sat`. -/
abbrev FMReq := ℕ × ℕ × Bool

/-- Stagewise construction state `((maskA, maskB), (nextW, reqs))`. -/
abbrev FMState := (ℕ × ℕ) × (ℕ × List FMReq)

/-- Bitmask of elements enumerated into `A` so far. -/
def FMState.maskA (st : FMState) : ℕ := st.1.1

/-- Bitmask of elements enumerated into `B` so far. -/
def FMState.maskB (st : FMState) : ℕ := st.1.2

/-- Strict upper bound on all enumerated elements and assigned witnesses so far. -/
def FMState.nextW (st : FMState) : ℕ := st.2.1

/-- Active requirement records `(w, r, sat)` at the current stage. -/
def FMState.reqs (st : FMState) : List FMReq := st.2.2

/-- Oracle bitmask queried by requirement `i`: even `i` queries `B`, odd `i` queries `A`. -/
def oracleMaskOf (st : FMState) (i : ℕ) : ℕ :=
  if i.bodd then st.maskA else st.maskB

/-- Target bitmask enumerated into by requirement `i`: even `i` enumerates into `A`, odd `i`
enumerates into `B`. -/
def targetMaskOf (st : FMState) (i : ℕ) : ℕ :=
  if i.bodd then st.maskB else st.maskA

/-- Oracle program index associated with priority requirement `i`. -/
def reqCode (i : ℕ) : OracleCode :=
  ofNat OracleCode i.div2

/-- Whether requirement `i` wants to act at stage `s` in state `st`: it must be currently active,
unsatisfied, and its oracle computation on its current witness must have a valid Kleene trace `< s` outputting `0`. -/
def wantsToAct (s : ℕ) (st : FMState) (i : ℕ) : Bool :=
  match st.reqs[i]? with
  | none => false
  | some (w, _, sat) =>
    if sat then false
    else decide (evalnBitmask s (oracleMaskOf st i) (reqCode i) w = some 0)

/-- Highest-priority (least) requirement index `< s` wanting to act at stage `s`, or `s` if none
wants to act. -/
def actingIdx (s : ℕ) (st : FMState) : ℕ :=
  (List.range s).findIdx (wantsToAct s st)

/-- Single stage transition of the Friedberg–Muchnik finite-injury construction. -/
def fmStep (s : ℕ) (st : FMState) : FMState :=
  let idx := actingIdx s st
  let base := max st.nextW s
  if idx < s then
    let w := (st.reqs.getD idx (0, 0, false)).1
    let maskA' := if idx.bodd then st.maskA else setBit st.maskA w
    let maskB' := if idx.bodd then setBit st.maskB w else st.maskB
    let nextW' := base + (s - idx)
    let reqs' := (List.range (s + 1)).map fun j =>
      if j < idx then st.reqs.getD j (0, 0, false)
      else if j = idx then (w, s, true)
      else (base + (j - (idx + 1)), 0, false)
    ((maskA', maskB'), (nextW', reqs'))
  else
    ((st.maskA, st.maskB), (base + 1, st.reqs ++ [(base, 0, false)]))

/-- The `s`-th stage state of the Friedberg–Muchnik construction. -/
def fmStage : ℕ → FMState
  | 0 => ((0, 0), (0, []))
  | s + 1 => fmStep s (fmStage s)

/-- The first recursively enumerable set `A` constructed by the priority argument. -/
def fmSetA (x : ℕ) : Prop :=
  ∃ s, Nat.testBit (fmStage s).maskA x = true

/-- The second recursively enumerable set `B` constructed by the priority argument. -/
def fmSetB (x : ℕ) : Prop :=
  ∃ s, Nat.testBit (fmStage s).maskB x = true

/-! ### Primitive recursiveness of `fmStage` and r.e.-ness of `fmSetA`, `fmSetB` -/

private def wantsToActCore (k mask : ℕ) (c : OracleCode) (o : Option FMReq) : Bool :=
  match o with
  | none => false
  | some (w, _, sat) => if sat then false else decide (evalnBitmask k mask c w = some 0)

private theorem primrec_wantsToActCore :
    Primrec (fun q : ((ℕ × ℕ) × OracleCode) × Option FMReq =>
      wantsToActCore q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  have hbody : Primrec (fun q : ((ℕ × ℕ) × OracleCode) × FMReq =>
      cond q.2.2.2 false (decide (evalnBitmask q.1.1.1 q.1.1.2 q.1.2 q.2.1 = some 0))) := by
    have hev : Primrec (fun q : ((ℕ × ℕ) × OracleCode) × FMReq =>
        evalnBitmask q.1.1.1 q.1.1.2 q.1.2 q.2.1) :=
      primrec_evalnBitmask.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
    have heq : Primrec (fun q : ((ℕ × ℕ) × OracleCode) × FMReq =>
        decide (evalnBitmask q.1.1.1 q.1.1.2 q.1.2 q.2.1 = some 0)) :=
      (Primrec.eq.comp hev (Primrec.const (some 0))).decide
    exact Primrec.cond (Primrec.snd.comp <| Primrec.snd.comp Primrec.snd) (Primrec.const false) heq
  have hsome : Primrec₂ (fun (q : ((ℕ × ℕ) × OracleCode) × Option FMReq) (r : FMReq) =>
      cond r.2.2 false (decide (evalnBitmask q.1.1.1 q.1.1.2 q.1.2 r.1 = some 0))) :=
    Primrec₂.mk <| hbody.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  refine (Primrec.option_casesOn Primrec.snd (Primrec.const false) hsome).of_eq fun q => ?_
  rcases q with ⟨⟨⟨k, mask⟩, c⟩, o⟩
  cases o with
  | none => rfl
  | some r =>
    rcases r with ⟨w, r', sat⟩
    simp [wantsToActCore, Bool.cond_eq_ite]

private theorem primrec_wantsToAct :
    Primrec (fun p : (ℕ × FMState) × ℕ => wantsToAct p.1.1 p.1.2 p.2) := by
  have hs : Primrec (fun p : (ℕ × FMState) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hmA : Primrec (fun p : (ℕ × FMState) × ℕ => p.1.2.1.1) :=
    Primrec.fst.comp <| Primrec.fst.comp <| Primrec.snd.comp Primrec.fst
  have hmB : Primrec (fun p : (ℕ × FMState) × ℕ => p.1.2.1.2) :=
    Primrec.snd.comp <| Primrec.fst.comp <| Primrec.snd.comp Primrec.fst
  have hreqs : Primrec (fun p : (ℕ × FMState) × ℕ => p.1.2.2.2) :=
    Primrec.snd.comp <| Primrec.snd.comp <| Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : (ℕ × FMState) × ℕ => p.2) := Primrec.snd
  have hopt : Primrec (fun p : (ℕ × FMState) × ℕ => p.1.2.2.2[p.2]?) :=
    Primrec.list_getElem?.comp hreqs hi
  have horacle : Primrec (fun p : (ℕ × FMState) × ℕ => oracleMaskOf p.1.2 p.2) :=
    (Primrec.cond (Primrec.nat_bodd.comp hi) hmA hmB).of_eq fun p => by
      simp [oracleMaskOf, FMState.maskA, FMState.maskB, Bool.cond_eq_ite]
  have hcode : Primrec (fun p : (ℕ × FMState) × ℕ => reqCode p.2) :=
    (Primrec.ofNat OracleCode).comp (Primrec.nat_div2.comp hi)
  refine (primrec_wantsToActCore.comp (((hs.pair horacle).pair hcode).pair hopt)).of_eq fun p => ?_
  rfl

private theorem primrec₂_actingIdx : Primrec₂ actingIdx :=
  Primrec.list_findIdx (Primrec.list_range.comp Primrec.fst) (Primrec₂.mk primrec_wantsToAct)

private theorem primrec_reqsAct :
    Primrec (fun p : (ℕ × List FMReq) × (ℕ × ℕ × ℕ) =>
      (List.range (p.1.1 + 1)).map fun j =>
        if j < p.2.1 then p.1.2.getD j (0, 0, false)
        else if j = p.2.1 then (p.2.2.1, p.1.1, true)
        else (p.2.2.2 + (j - (p.2.1 + 1)), 0, false)) := by
  let P := (ℕ × List FMReq) × (ℕ × ℕ × ℕ)
  have hs : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp hs)) ?_
  refine Primrec₂.mk ?_
  have hs' : Primrec (fun q : P × ℕ => q.1.1.1) := hs.comp Primrec.fst
  have hreqs' : Primrec (fun q : P × ℕ => q.1.1.2) := (Primrec.snd.comp Primrec.fst).comp Primrec.fst
  have hidx' : Primrec (fun q : P × ℕ => q.1.2.1) := (Primrec.fst.comp Primrec.snd).comp Primrec.fst
  have hw' : Primrec (fun q : P × ℕ => q.1.2.2.1) :=
    (Primrec.fst.comp <| Primrec.snd.comp Primrec.snd).comp Primrec.fst
  have hbase' : Primrec (fun q : P × ℕ => q.1.2.2.2) :=
    (Primrec.snd.comp <| Primrec.snd.comp Primrec.snd).comp Primrec.fst
  have hj : Primrec (fun q : P × ℕ => q.2) := Primrec.snd
  have hlt : PrimrecPred (fun q : P × ℕ => q.2 < q.1.2.1) := Primrec.nat_lt.comp hj hidx'
  have heq : PrimrecPred (fun q : P × ℕ => q.2 = q.1.2.1) := Primrec.eq.comp hj hidx'
  have hbranch1 : Primrec (fun q : P × ℕ => q.1.1.2.getD q.2 (0, 0, false)) :=
    (Primrec.list_getD (0, 0, false)).comp hreqs' hj
  have hbranch2 : Primrec (fun q : P × ℕ => (q.1.2.2.1, q.1.1.1, true)) :=
    hw'.pair (hs'.pair (Primrec.const true))
  have hbranch3 : Primrec (fun q : P × ℕ => (q.1.2.2.2 + (q.2 - (q.1.2.1 + 1)), 0, false)) :=
    (Primrec.nat_add.comp hbase' (Primrec.nat_sub.comp hj (Primrec.succ.comp hidx'))).pair
      (Primrec.const (0, false))
  exact Primrec.ite hlt hbranch1 (Primrec.ite heq hbranch2 hbranch3)

private theorem primrec₂_fmStep : Primrec₂ fmStep := by
  unfold Primrec₂
  have hs : Primrec (fun p : ℕ × FMState => p.1) := Primrec.fst
  have hmA : Primrec (fun p : ℕ × FMState => p.2.1.1) :=
    Primrec.fst.comp <| Primrec.fst.comp Primrec.snd
  have hmB : Primrec (fun p : ℕ × FMState => p.2.1.2) :=
    Primrec.snd.comp <| Primrec.fst.comp Primrec.snd
  have hnw : Primrec (fun p : ℕ × FMState => p.2.2.1) :=
    Primrec.fst.comp <| Primrec.snd.comp Primrec.snd
  have hreqs : Primrec (fun p : ℕ × FMState => p.2.2.2) :=
    Primrec.snd.comp <| Primrec.snd.comp Primrec.snd
  have hidx : Primrec (fun p : ℕ × FMState => actingIdx p.1 p.2) := primrec₂_actingIdx
  have hbase : Primrec (fun p : ℕ × FMState => max p.2.2.1 p.1) := Primrec.nat_max.comp hnw hs
  have hw : Primrec (fun p : ℕ × FMState => (p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1) :=
    Primrec.fst.comp <| (Primrec.list_getD (0, 0, false)).comp hreqs hidx
  have hmaskA' : Primrec (fun p : ℕ × FMState =>
      if (actingIdx p.1 p.2).bodd then p.2.1.1
      else setBit p.2.1.1 (p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1) :=
    (Primrec.cond (Primrec.nat_bodd.comp hidx) hmA (primrec₂_setBit.comp hmA hw)).of_eq fun p => by
      simp [Bool.cond_eq_ite]
  have hmaskB' : Primrec (fun p : ℕ × FMState =>
      if (actingIdx p.1 p.2).bodd then setBit p.2.1.2 (p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1
      else p.2.1.2) :=
    (Primrec.cond (Primrec.nat_bodd.comp hidx) (primrec₂_setBit.comp hmB hw) hmB).of_eq fun p => by
      simp [Bool.cond_eq_ite]
  have hnw' : Primrec (fun p : ℕ × FMState => max p.2.2.1 p.1 + (p.1 - actingIdx p.1 p.2)) :=
    Primrec.nat_add.comp hbase (Primrec.nat_sub.comp hs hidx)
  have hreqs' : Primrec (fun p : ℕ × FMState =>
      (List.range (p.1 + 1)).map fun j =>
        if j < actingIdx p.1 p.2 then p.2.2.2.getD j (0, 0, false)
        else if j = actingIdx p.1 p.2 then ((p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1, p.1, true)
        else (max p.2.2.1 p.1 + (j - (actingIdx p.1 p.2 + 1)), 0, false)) :=
    primrec_reqsAct.comp ((hs.pair hreqs).pair (hidx.pair (hw.pair hbase)))
  have hact : Primrec (fun p : ℕ × FMState =>
      ((if (actingIdx p.1 p.2).bodd then p.2.1.1
        else setBit p.2.1.1 (p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1,
        if (actingIdx p.1 p.2).bodd then setBit p.2.1.2 (p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1
        else p.2.1.2),
       (max p.2.2.1 p.1 + (p.1 - actingIdx p.1 p.2),
        (List.range (p.1 + 1)).map fun j =>
          if j < actingIdx p.1 p.2 then p.2.2.2.getD j (0, 0, false)
          else if j = actingIdx p.1 p.2 then ((p.2.2.2.getD (actingIdx p.1 p.2) (0, 0, false)).1, p.1, true)
          else (max p.2.2.1 p.1 + (j - (actingIdx p.1 p.2 + 1)), 0, false)))) :=
    (hmaskA'.pair hmaskB').pair (hnw'.pair hreqs')
  have hidle : Primrec (fun p : ℕ × FMState =>
      ((p.2.1.1, p.2.1.2), (max p.2.2.1 p.1 + 1, p.2.2.2 ++ [(max p.2.2.1 p.1, 0, false)]))) :=
    (hmA.pair hmB).pair
      ((Primrec.succ.comp hbase).pair
        (Primrec.list_concat.comp hreqs (hbase.pair (Primrec.const (0, false)))))
  exact (Primrec.ite (Primrec.nat_lt.comp hidx hs) hact hidle).of_eq fun p => rfl

/-- The stage function `fmStage : ℕ → FMState` is primitive recursive. -/
theorem primrec_fmStage : Primrec fmStage :=
  (Primrec.nat_rec₁ (((0, 0), (0, [])) : FMState) primrec₂_fmStep).of_eq fun s => by
    induction s with
    | zero => rfl
    | succ s ih => simp [fmStage, ih]

set_option backward.isDefEq.respectTransparency false in
private theorem rePred_of_primrec_bitmask {m : ℕ → ℕ} (hm : Primrec m) :
    REPred (fun x : ℕ => ∃ s, Nat.testBit (m s) x = true) := by
  have hbit : Primrec (fun p : ℕ × ℕ => Nat.testBit (m p.2) p.1) :=
    primrec₂_testBit.comp (hm.comp Primrec.snd) Primrec.fst
  have hf : Partrec (fun x : ℕ => Nat.rfind fun s => Part.some (Nat.testBit (m s) x)) :=
    Partrec.rfind hbit.to_comp.partrec
  refine hf.dom_re.of_eq fun x => ?_
  simp only [Part.dom_iff_mem]
  constructor
  · rintro ⟨s, hs⟩
    rw [Nat.mem_rfind] at hs
    exact ⟨s, by simpa using hs.1⟩
  · rintro ⟨s, hs⟩
    classical
    let s₀ := Nat.find (⟨s, hs⟩ : ∃ t, Nat.testBit (m t) x = true)
    refine ⟨s₀, ?_⟩
    rw [Nat.mem_rfind]
    refine ⟨by simpa using Nat.find_spec (⟨s, hs⟩ : ∃ t, Nat.testBit (m t) x = true),
      fun {t} ht => ?_⟩
    have hnt : Nat.testBit (m t) x ≠ true := Nat.find_min (⟨s, hs⟩ : ∃ t, Nat.testBit (m t) x = true) ht
    simp [Bool.eq_false_iff.2 hnt]

/-- `fmSetA` is recursively enumerable. -/
theorem rePred_fmSetA : REPred fmSetA :=
  rePred_of_primrec_bitmask (Primrec.fst.comp <| Primrec.fst.comp primrec_fmStage)

/-- `fmSetB` is recursively enumerable. -/
theorem rePred_fmSetB : REPred fmSetB :=
  rePred_of_primrec_bitmask (Primrec.snd.comp <| Primrec.fst.comp primrec_fmStage)

/-! ### Helper lemmas for `actingIdx` and stagewise monotonicity -/

/-- The `i`-th requirement record at stage `s`. -/
private def fmReq (s i : ℕ) : FMReq := (fmStage s).reqs.getD i (0, 0, false)

/-- Current witness of requirement `i` at stage `s`. -/
private def fmW (s i : ℕ) : ℕ := (fmReq s i).1

/-- Current restraint stage of requirement `i` at stage `s`. -/
private def fmR (s i : ℕ) : ℕ := (fmReq s i).2.1

/-- Current satisfaction flag of requirement `i` at stage `s`. -/
private def fmSat (s i : ℕ) : Bool := (fmReq s i).2.2

/-- Requirement `i` acts at stage `s`. -/
private def actsAt (s i : ℕ) : Prop := actingIdx s (fmStage s) = i ∧ i < s

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

private theorem actingIdx_le (s : ℕ) (st : FMState) : actingIdx s st ≤ s := by
  unfold actingIdx
  simpa using List.findIdx_le_length (p := wantsToAct s st) (xs := List.range s)

private theorem wantsToAct_of_actingIdx_lt {s : ℕ} {st : FMState} (h : actingIdx s st < s) :
    wantsToAct s st (actingIdx s st) = true := by
  have hlen : actingIdx s st < (List.range s).length := by simpa using h
  have hspec := List.findIdx_getElem (p := wantsToAct s st) (xs := List.range s) (w := hlen)
  have hget : (List.range s)[List.findIdx (wantsToAct s st) (List.range s)]'hlen =
      List.findIdx (wantsToAct s st) (List.range s) := List.getElem_range hlen
  simpa [actingIdx, hget] using hspec

private theorem not_wantsToAct_of_lt_actingIdx {s : ℕ} {st : FMState} {i : ℕ}
    (hi : i < actingIdx s st) : wantsToAct s st i = false := by
  have his : i < s := lt_of_lt_of_le hi (actingIdx_le s st)
  have hspec := List.not_of_lt_findIdx (p := wantsToAct s st) (xs := List.range s)
    (i := i) hi
  have hget : (List.range s)[i]'(by simpa using his) = i := List.getElem_range (by simpa using his)
  simpa [hget] using hspec

private theorem actingIdx_le_of_wantsToAct {s : ℕ} {st : FMState} {i : ℕ}
    (hw : wantsToAct s st i = true) : actingIdx s st ≤ i := by
  by_contra hlt
  have h' : i < actingIdx s st := Nat.lt_of_not_ge hlt
  have hf := not_wantsToAct_of_lt_actingIdx h'
  rw [hw] at hf
  cases hf

private theorem maskA_step_mono (s x : ℕ) (h : Nat.testBit (fmStage s).maskA x = true) :
    Nat.testBit (fmStage (s + 1)).maskA x = true := by
  simp only [fmStage, fmStep, FMState.maskA] at h ⊢
  split_ifs with h1 h2
  · exact h
  · rw [testBit_setBit, h, Bool.or_true]
  · exact h

private theorem maskB_step_mono (s x : ℕ) (h : Nat.testBit (fmStage s).maskB x = true) :
    Nat.testBit (fmStage (s + 1)).maskB x = true := by
  simp only [fmStage, fmStep, FMState.maskB] at h ⊢
  split_ifs with h1 h2
  · rw [testBit_setBit, h, Bool.or_true]
  · exact h
  · exact h

private theorem maskA_mono {s₁ s₂ x : ℕ} (hs : s₁ ≤ s₂) (h : Nat.testBit (fmStage s₁).maskA x = true) :
    Nat.testBit (fmStage s₂).maskA x = true := by
  induction hs with
  | refl => exact h
  | step _ ih => exact maskA_step_mono _ x ih

private theorem maskB_mono {s₁ s₂ x : ℕ} (hs : s₁ ≤ s₂) (h : Nat.testBit (fmStage s₁).maskB x = true) :
    Nat.testBit (fmStage s₂).maskB x = true := by
  induction hs with
  | refl => exact h
  | step _ ih => exact maskB_step_mono _ x ih

private theorem targetMaskOf_step_mono (s i x : ℕ)
    (h : Nat.testBit (targetMaskOf (fmStage s) i) x = true) :
    Nat.testBit (targetMaskOf (fmStage (s + 1)) i) x = true := by
  unfold targetMaskOf at h ⊢
  split_ifs at h ⊢
  · exact maskB_step_mono s x h
  · exact maskA_step_mono s x h

private theorem nextW_step_le (s : ℕ) : (fmStage s).nextW ≤ (fmStage (s + 1)).nextW := by
  simp only [fmStage, fmStep, FMState.nextW]
  split_ifs <;> dsimp only <;> omega

/-! ### Stagewise invariants of the priority construction -/

/-- Complete stagewise invariant package for stage `s`. -/
private structure FMInv (s : ℕ) : Prop where
  len : (fmStage s).reqs.length = s
  maskA_lt : ∀ x, Nat.testBit (fmStage s).maskA x = true → x < (fmStage s).nextW
  maskB_lt : ∀ x, Nat.testBit (fmStage s).maskB x = true → x < (fmStage s).nextW
  w_lt : ∀ i < s, fmW s i < (fmStage s).nextW
  w_inj : ∀ i₁ < s, ∀ i₂ < s, fmW s i₁ = fmW s i₂ → i₁ = i₂
  unsat_fresh : ∀ i < s, fmSat s i = false →
    Nat.testBit (fmStage s).maskA (fmW s i) = false ∧
    Nat.testBit (fmStage s).maskB (fmW s i) = false
  sat_inv : ∀ i < s, fmSat s i = true →
    fmR s i < s ∧
    evalnBitmask (fmR s i) (oracleMaskOf (fmStage (fmR s i)) i) (reqCode i) (fmW s i) = some 0 ∧
    Nat.testBit (targetMaskOf (fmStage s) i) (fmW s i) = true ∧
    (∀ q < fmR s i, Nat.testBit (oracleMaskOf (fmStage s) i) q =
      Nat.testBit (oracleMaskOf (fmStage (fmR s i)) i) q) ∧
    fmR s i ≤ (fmStage s).nextW ∧
    (∀ j, i < j → j < s → fmR s i ≤ fmW s j)

private theorem fmReq_succ_of_act {s j : ℕ} (hact : actingIdx s (fmStage s) < s) (hj : j < s + 1) :
    fmReq (s + 1) j =
      if j < actingIdx s (fmStage s) then fmReq s j
      else if j = actingIdx s (fmStage s) then (fmW s (actingIdx s (fmStage s)), s, true)
      else (max (fmStage s).nextW s + (j - (actingIdx s (fmStage s) + 1)), 0, false) := by
  unfold fmReq fmW
  simp only [fmStage, fmStep, FMState.reqs, hact, ↓reduceIte]
  rw [list_getD_eq_getElem _ _ _ (by simp [hj])]
  simp [List.getElem_map, List.getElem_range, fmReq, FMState.reqs, List.getD]

private theorem fmReq_succ_of_idle {s j : ℕ} (hlen : (fmStage s).reqs.length = s)
    (hidle : ¬ actingIdx s (fmStage s) < s) (hj : j < s + 1) :
    fmReq (s + 1) j =
      if j < s then fmReq s j
      else (max (fmStage s).nextW s, 0, false) := by
  unfold fmReq
  unfold FMState.reqs at hlen
  simp only [fmStage, fmStep, FMState.reqs, hidle, ↓reduceIte]
  by_cases hjs : j < s
  · simp only [hjs, ↓reduceIte]
    rw [list_getD_eq_getElem _ _ _ (by simp [hlen, hj])]
    rw [list_getD_eq_getElem _ _ _ (by omega)]
    rw [List.getElem_append_left (by omega)]
  · have hjeq : j = s := by omega
    subst hjeq
    simp only [lt_irrefl, ↓reduceIte]
    rw [list_getD_eq_getElem _ _ _ (by simp [hlen])]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]

/-- All priority invariants hold at every stage `s : ℕ`. -/
private theorem fmInv (s : ℕ) : FMInv s := by
  induction s with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp [fmStage, FMState.maskA] at hx
    · intro x hx; simp [fmStage, FMState.maskB] at hx
    · intro i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro i₁ hi₁; exact absurd hi₁ (Nat.not_lt_zero _)
    · intro i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ s ih =>
    by_cases hact : actingIdx s (fmStage s) < s
    · -- Acting case: requirement `m = actingIdx s (fmStage s)` acts at stage `s`.
      set m := actingIdx s (fmStage s)
      set base := max (fmStage s).nextW s
      have hlen' : (fmStage (s + 1)).reqs.length = s + 1 := by
        simp [fmStage, fmStep, FMState.reqs, m, hact]
      have hnw' : (fmStage (s + 1)).nextW = base + (s - m) := by
        simp [fmStage, fmStep, FMState.nextW, hact, m, base]
      have hw_m_lt : fmW s m < (fmStage s).nextW := ih.w_lt m hact
      have hwants : wantsToAct s (fmStage s) m = true := wantsToAct_of_actingIdx_lt hact
      have hlen_s : (fmStage s).reqs.length = s := ih.len
      have hreq_get : (fmStage s).reqs[m]? = some (fmReq s m) := by
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        symm
        exact list_getD_eq_getElem _ _ _ (by omega)
      have hsat_m_false : fmSat s m = false := by
        unfold wantsToAct at hwants
        rw [hreq_get] at hwants
        rcases hrm : fmReq s m with ⟨wm, rm, satm⟩
        rw [hrm] at hwants
        cases satm
        · simp [fmSat, hrm]
        · simp at hwants
      have heval_m : evalnBitmask s (oracleMaskOf (fmStage s) m) (reqCode m) (fmW s m) = some 0 := by
        unfold wantsToAct at hwants
        rw [hreq_get] at hwants
        rcases hrm : fmReq s m with ⟨wm, rm, satm⟩
        have hsatf : satm = false := by simpa [fmSat, hrm] using hsat_m_false
        rw [hrm, hsatf] at hwants
        simpa [fmW, hrm] using hwants
      have hmaskA_eq : (fmStage (s + 1)).maskA =
          if m.bodd then (fmStage s).maskA else setBit (fmStage s).maskA (fmW s m) := by
        simp [fmStage, fmStep, FMState.maskA, fmW, fmReq, hact, m]
      have hmaskB_eq : (fmStage (s + 1)).maskB =
          if m.bodd then setBit (fmStage s).maskB (fmW s m) else (fmStage s).maskB := by
        simp [fmStage, fmStep, FMState.maskB, fmW, fmReq, hact, m]
      have hw_succ : ∀ j < s + 1,
          fmW (s + 1) j = if j ≤ m then fmW s j else base + (j - (m + 1)) := by
        intro j hj
        unfold fmW
        rw [fmReq_succ_of_act hact hj]
        by_cases h1 : j < m
        · have hle : j ≤ m := le_of_lt h1
          simp [m, h1, hle]
        · by_cases h2 : j = m
          · subst h2; simp [m, fmW]
          · have hgt : ¬ j ≤ m := by omega
            simp [m, base, h1, h2, hgt]
      refine ⟨hlen', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- maskA_lt
        intro x hx
        rw [hmaskA_eq] at hx
        rw [hnw']
        by_cases hodd : m.bodd = true
        · simp [hodd] at hx
          have := ih.maskA_lt x hx; omega
        · simp [hodd, testBit_setBit] at hx
          rcases hx with rfl | hx
          · omega
          · have := ih.maskA_lt x hx; omega
      · -- maskB_lt
        intro x hx
        rw [hmaskB_eq] at hx
        rw [hnw']
        by_cases hodd : m.bodd = true
        · simp [hodd, testBit_setBit] at hx
          rcases hx with rfl | hx
          · omega
          · have := ih.maskB_lt x hx; omega
        · simp [hodd] at hx
          have := ih.maskB_lt x hx; omega
      · -- w_lt
        intro i hi
        rw [hw_succ i hi, hnw']
        split_ifs with him
        · have := ih.w_lt i (by omega); omega
        · omega
      · -- w_inj
        intro i₁ hi₁ i₂ hi₂ heq
        rw [hw_succ i₁ hi₁, hw_succ i₂ hi₂] at heq
        split_ifs at heq with h1 h2 h2
        · exact ih.w_inj i₁ (by omega) i₂ (by omega) heq
        · have := ih.w_lt i₁ (by omega); omega
        · have := ih.w_lt i₂ (by omega); omega
        · omega
      · -- unsat_fresh
        intro i hi hsat
        have hreq := fmReq_succ_of_act hact hi
        by_cases him : i < m
        · have hreqi : fmReq (s + 1) i = fmReq s i := by simpa [m, him] using hreq
          have hwi : fmW (s + 1) i = fmW s i := by simp [fmW, hreqi]
          have hsati : fmSat s i = false := by simpa [fmSat, hreqi] using hsat
          have hne : fmW s m ≠ fmW s i := fun heq =>
            ne_of_gt him (ih.w_inj m hact i (by omega) heq)
          obtain ⟨hfA, hfB⟩ := ih.unsat_fresh i (by omega) hsati
          rw [hwi, hmaskA_eq, hmaskB_eq]
          constructor <;> split_ifs <;> simp [testBit_setBit, hne, hfA, hfB]
        · by_cases hieq : i = m
          · subst hieq
            have : fmSat (s + 1) m = true := by
              unfold fmSat; rw [hreq]; simp [m]
            rw [this] at hsat; cases hsat
          · have hwi : fmW (s + 1) i = base + (i - (m + 1)) := by
              rw [hw_succ i hi]; simp [show ¬ i ≤ m by omega]
            have hge : (fmStage s).nextW ≤ fmW (s + 1) i := by omega
            have hne : fmW s m ≠ fmW (s + 1) i := by omega
            have hfA : Nat.testBit (fmStage s).maskA (fmW (s + 1) i) = false := by
              cases hb : Nat.testBit (fmStage s).maskA (fmW (s + 1) i)
              · rfl
              · exact absurd (ih.maskA_lt _ hb) (by omega)
            have hfB : Nat.testBit (fmStage s).maskB (fmW (s + 1) i) = false := by
              cases hb : Nat.testBit (fmStage s).maskB (fmW (s + 1) i)
              · rfl
              · exact absurd (ih.maskB_lt _ hb) (by omega)
            rw [hmaskA_eq, hmaskB_eq]
            constructor <;> split_ifs <;> simp [testBit_setBit, hne, hfA, hfB]
      · -- sat_inv
        intro i hi hsat
        have hreq := fmReq_succ_of_act hact hi
        by_cases him : i < m
        · have hreqi : fmReq (s + 1) i = fmReq s i := by simpa [m, him] using hreq
          have hwi : fmW (s + 1) i = fmW s i := by simp [fmW, hreqi]
          have hri : fmR (s + 1) i = fmR s i := by simp [fmR, hreqi]
          have hsati : fmSat s i = true := by simpa [fmSat, hreqi] using hsat
          obtain ⟨hrlt, hev, htarg, horacle, hrnw, hrj⟩ := ih.sat_inv i (by omega) hsati
          have hrm_le : fmR s i ≤ fmW s m := hrj m him hact
          refine ⟨by omega, by rwa [hri, hwi], ?_, ?_, ?_, ?_⟩
          · rw [hwi]; exact targetMaskOf_step_mono s i (fmW s i) htarg
          · intro q hq
            rw [hri] at hq ⊢
            have hne : fmW s m ≠ q := by omega
            have hsame : Nat.testBit (oracleMaskOf (fmStage (s + 1)) i) q =
                Nat.testBit (oracleMaskOf (fmStage s) i) q := by
              unfold oracleMaskOf
              rw [hmaskA_eq, hmaskB_eq]
              split_ifs <;> simp [testBit_setBit, hne]
            rw [hsame, horacle q hq]
          · rw [hri, hnw']; omega
          · intro j hij hjs
            rw [hri, hw_succ j hjs]
            split_ifs with hjm
            · exact hrj j hij (by omega)
            · omega
        · by_cases hieq : i = m
          · subst hieq
            have hreqm : fmReq (s + 1) m = (fmW s m, s, true) := by
              rw [hreq]; simp [m]
            have hwi : fmW (s + 1) m = fmW s m := by simp [fmW, hreqm]
            have hri : fmR (s + 1) m = s := by simp [fmR, hreqm]
            refine ⟨by omega, by rwa [hri, hwi], ?_, ?_, ?_, ?_⟩
            · rw [hwi]
              unfold targetMaskOf
              rw [hmaskA_eq, hmaskB_eq]
              by_cases hodd : m.bodd = true
              · simp [hodd, testBit_setBit]
              · simp [hodd, testBit_setBit]
            · intro q hq
              rw [hri]
              unfold oracleMaskOf
              rw [hmaskA_eq, hmaskB_eq]
              by_cases hodd : m.bodd = true
              · simp [hodd]
              · simp [hodd]
            · rw [hri, hnw']; omega
            · intro j hij hjs
              rw [hri, hw_succ j hjs]
              have hgt : ¬ j ≤ m := by omega
              simp only [hgt, ↓reduceIte]
              omega
          · have hsatf : fmSat (s + 1) i = false := by
              unfold fmSat; rw [hreq]; simp [m, him, hieq]
            rw [hsatf] at hsat; cases hsat
    · -- Idle case: no requirement acts at stage `s`.
      set base := max (fmStage s).nextW s
      have hlen' : (fmStage (s + 1)).reqs.length = s + 1 := by
        have hlen_s : (fmStage s).reqs.length = s := ih.len
        unfold FMState.reqs at hlen_s
        simp [fmStage, fmStep, FMState.reqs, hact, hlen_s]
      have hnw' : (fmStage (s + 1)).nextW = base + 1 := by
        simp [fmStage, fmStep, FMState.nextW, hact, base]
      have hmaskA_eq : (fmStage (s + 1)).maskA = (fmStage s).maskA := by
        simp [fmStage, fmStep, FMState.maskA, hact]
      have hmaskB_eq : (fmStage (s + 1)).maskB = (fmStage s).maskB := by
        simp [fmStage, fmStep, FMState.maskB, hact]
      have hw_succ : ∀ j < s + 1, fmW (s + 1) j = if j < s then fmW s j else base := by
        intro j hj
        unfold fmW
        rw [fmReq_succ_of_idle ih.len hact hj]
        split_ifs <;> rfl
      refine ⟨hlen', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rw [hmaskA_eq] at hx; rw [hnw']; have := ih.maskA_lt x hx; omega
      · intro x hx; rw [hmaskB_eq] at hx; rw [hnw']; have := ih.maskB_lt x hx; omega
      · intro i hi
        rw [hw_succ i hi, hnw']
        split_ifs with his
        · have := ih.w_lt i his; omega
        · omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [hw_succ i₁ hi₁, hw_succ i₂ hi₂] at heq
        split_ifs at heq with h1 h2 h2
        · exact ih.w_inj i₁ h1 i₂ h2 heq
        · have := ih.w_lt i₁ h1; omega
        · have := ih.w_lt i₂ h2; omega
        · omega
      · intro i hi hsat
        have hreq := fmReq_succ_of_idle ih.len hact hi
        by_cases his : i < s
        · have hreqi : fmReq (s + 1) i = fmReq s i := by simpa [his] using hreq
          have hwi : fmW (s + 1) i = fmW s i := by simp [fmW, hreqi]
          have hsati : fmSat s i = false := by simpa [fmSat, hreqi] using hsat
          rw [hwi, hmaskA_eq, hmaskB_eq]
          exact ih.unsat_fresh i his hsati
        · have hwi : fmW (s + 1) i = base := by rw [hw_succ i hi]; simp [his]
          rw [hwi, hmaskA_eq, hmaskB_eq]
          constructor
          · cases hb : Nat.testBit (fmStage s).maskA base
            · rfl
            · exact absurd (ih.maskA_lt _ hb) (by omega)
          · cases hb : Nat.testBit (fmStage s).maskB base
            · rfl
            · exact absurd (ih.maskB_lt _ hb) (by omega)
      · intro i hi hsat
        have hreq := fmReq_succ_of_idle ih.len hact hi
        by_cases his : i < s
        · have hreqi : fmReq (s + 1) i = fmReq s i := by simpa [his] using hreq
          have hwi : fmW (s + 1) i = fmW s i := by simp [fmW, hreqi]
          have hri : fmR (s + 1) i = fmR s i := by simp [fmR, hreqi]
          have hsati : fmSat s i = true := by simpa [fmSat, hreqi] using hsat
          obtain ⟨hrlt, hev, htarg, horacle, hrnw, hrj⟩ := ih.sat_inv i his hsati
          refine ⟨by omega, by rwa [hri, hwi], ?_, ?_, ?_, ?_⟩
          · rw [hwi]; exact targetMaskOf_step_mono s i (fmW s i) htarg
          · intro q hq
            rw [hri] at hq ⊢
            have hsame : oracleMaskOf (fmStage (s + 1)) i = oracleMaskOf (fmStage s) i := by
              unfold oracleMaskOf; rw [hmaskA_eq, hmaskB_eq]
            rw [hsame]; exact horacle q hq
          · rw [hri, hnw']; omega
          · intro j hij hjs
            rw [hri, hw_succ j hjs]
            split_ifs with hjs'
            · exact hrj j hij hjs'
            · omega
        · have hsatf : fmSat (s + 1) i = false := by
            unfold fmSat; rw [hreq]; simp [his]
          rw [hsatf] at hsat; cases hsat

/-! ### Finite-injury stabilization and requirement satisfaction -/

private theorem req_preserved_of_no_higher_act {s i : ℕ} (his : i < s)
    (hno : ∀ k < i, ¬ actsAt s k) (hnotself : ¬ actsAt s i) :
    fmReq (s + 1) i = fmReq s i := by
  by_cases hact : actingIdx s (fmStage s) < s
  · have hilt : i < actingIdx s (fmStage s) := by
      by_contra hge
      have hle : actingIdx s (fmStage s) ≤ i := Nat.le_of_not_lt hge
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hno (actingIdx s (fmStage s)) hlt ⟨rfl, hact⟩
      · exact hnotself ⟨heq, his⟩
    rw [fmReq_succ_of_act hact (by omega)]
    simp [hilt]
  · rw [fmReq_succ_of_idle (fmInv s).len hact (by omega)]
    simp [his]

private theorem sat_preserved_of_no_higher_act {s i : ℕ} (his : i < s)
    (hno : ∀ k < i, ¬ actsAt s k) (hsat : fmSat s i = true) :
    fmReq (s + 1) i = fmReq s i := by
  refine req_preserved_of_no_higher_act his hno fun hself => ?_
  have hwants := wantsToAct_of_actingIdx_lt (s := s) (st := fmStage s) (by rw [hself.1]; exact his)
  rw [hself.1] at hwants
  have hlen := (fmInv s).len
  have hget : (fmStage s).reqs[i]? = some (fmReq s i) := by
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1; symm; exact list_getD_eq_getElem _ _ _ (by omega)
  unfold wantsToAct at hwants
  rw [hget] at hwants
  rcases hri : fmReq s i with ⟨wi, ri, sati⟩
  have hsatt : sati = true := by simpa [fmSat, hri] using hsat
  rw [hri, hsatt] at hwants
  simp at hwants

/-- **Finite Injury Stabilization Lemma**: by strong induction on priority `i`, every requirement
`i` acts only finitely many times (in fact, at most once after all higher-priority requirements
`k < i` have stopped acting). -/
private theorem exists_no_act_after (i : ℕ) : ∃ s₀, ∀ t ≥ s₀, ¬ actsAt t i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hbound : ∃ B, i < B ∧ ∀ k < i, ∀ t ≥ B, ¬ actsAt t k := by
      suffices ∀ m ≤ i, ∃ B, i < B ∧ ∀ k < m, ∀ t ≥ B, ¬ actsAt t k from this i le_rfl
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨i + 1, Nat.lt_succ_self i, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ihm =>
        intro hm
        obtain ⟨B₁, hB₁, h1⟩ := ihm (Nat.le_of_succ_le hm)
        obtain ⟨B₂, h2⟩ := ih m (Nat.lt_of_succ_le hm)
        refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), fun k hk t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · exact h1 k hlt t (le_trans (le_max_left _ _) ht)
        · exact h2 t (le_trans (le_max_right _ _) ht)
    obtain ⟨B, hiB, hno⟩ := hbound
    by_cases hex : ∃ s₁ ≥ B, actsAt s₁ i
    · rcases hex with ⟨s₁, hs₁B, hact₁⟩
      have hsat_after : ∀ t ≥ s₁ + 1, fmSat t i = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          unfold fmSat
          rw [fmReq_succ_of_act (by rw [hact₁.1]; exact hact₁.2) (by omega)]
          simp [hact₁.1]
        | succ t ht ihsat =>
          have hreq := sat_preserved_of_no_higher_act (s := t) (i := i) (by omega)
            (fun k hk => hno k hk t (by omega)) ihsat
          simpa [fmSat, hreq] using ihsat
      refine ⟨s₁ + 1, fun t ht hactt => ?_⟩
      have hsat := hsat_after t ht
      have hget : (fmStage t).reqs[i]? = some (fmReq t i) := by
        have hlen := (fmInv t).len
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1; symm; exact list_getD_eq_getElem _ _ _ (by omega)
      have hwants := wantsToAct_of_actingIdx_lt (s := t) (st := fmStage t)
        (by rw [hactt.1]; exact hactt.2)
      rw [hactt.1] at hwants
      unfold wantsToAct at hwants
      rw [hget] at hwants
      rcases hri : fmReq t i with ⟨wi, ri, sati⟩
      have hsatt : sati = true := by simpa [fmSat, hri] using hsat
      rw [hri, hsatt] at hwants
      simp at hwants
    · push Not at hex
      exact ⟨B, hex⟩

private theorem exists_prefix_stabilized_A (k : ℕ) :
    ∃ s, ∀ q < k, Nat.testBit (fmStage s).maskA q = true ↔ fmSetA q := by
  induction k with
  | zero => exact ⟨0, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    by_cases hA : fmSetA k
    · rcases hA with ⟨s₂, hs₂⟩
      refine ⟨max s₁ s₂, fun q hq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · constructor
        · intro h; exact ⟨max s₁ s₂, h⟩
        · intro h; exact maskA_mono (le_max_left _ _) ((hs₁ q hlt).2 h)
      · constructor
        · intro h; exact ⟨max s₁ s₂, h⟩
        · intro _; exact maskA_mono (le_max_right _ _) hs₂
    · refine ⟨s₁, fun q hq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact hs₁ q hlt
      · exact ⟨fun h => absurd ⟨s₁, h⟩ hA, fun h => absurd h hA⟩

private theorem exists_prefix_stabilized_B (k : ℕ) :
    ∃ s, ∀ q < k, Nat.testBit (fmStage s).maskB q = true ↔ fmSetB q := by
  induction k with
  | zero => exact ⟨0, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    by_cases hB : fmSetB k
    · rcases hB with ⟨s₂, hs₂⟩
      refine ⟨max s₁ s₂, fun q hq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · constructor
        · intro h; exact ⟨max s₁ s₂, h⟩
        · intro h; exact maskB_mono (le_max_left _ _) ((hs₁ q hlt).2 h)
      · constructor
        · intro h; exact ⟨max s₁ s₂, h⟩
        · intro _; exact maskB_mono (le_max_right _ _) hs₂
    · refine ⟨s₁, fun q hq => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | rfl
      · exact hs₁ q hlt
      · exact ⟨fun h => absurd ⟨s₁, h⟩ hB, fun h => absurd h hB⟩

/-- Oracle set associated with priority requirement `i`: `fmSetB` for even `i`, `fmSetA` for odd `i`. -/
def oracleSetOf (i : ℕ) : ℕ → Prop :=
  if i.bodd then fmSetA else fmSetB

/-- Target set associated with priority requirement `i`: `fmSetA` for even `i`, `fmSetB` for odd `i`. -/
def targetSetOf (i : ℕ) : ℕ → Prop :=
  if i.bodd then fmSetB else fmSetA

private theorem oracleSetOf_iff (i q : ℕ) :
    oracleSetOf i q ↔ ∃ s, Nat.testBit (oracleMaskOf (fmStage s) i) q = true := by
  unfold oracleSetOf oracleMaskOf
  split_ifs <;> rfl

private theorem targetSetOf_iff (i q : ℕ) :
    targetSetOf i q ↔ ∃ s, Nat.testBit (targetMaskOf (fmStage s) i) q = true := by
  unfold targetSetOf targetMaskOf
  split_ifs <;> rfl

private theorem oracleMaskOf_mono {i s₁ s₂ q : ℕ} (hs : s₁ ≤ s₂)
    (h : Nat.testBit (oracleMaskOf (fmStage s₁) i) q = true) :
    Nat.testBit (oracleMaskOf (fmStage s₂) i) q = true := by
  unfold oracleMaskOf at h ⊢
  split_ifs at h ⊢
  · exact maskA_mono hs h
  · exact maskB_mono hs h

private theorem exists_prefix_stabilized_oracle (i k : ℕ) :
    ∃ s, ∀ q < k, Nat.testBit (oracleMaskOf (fmStage s) i) q = true ↔ oracleSetOf i q := by
  unfold oracleMaskOf oracleSetOf
  split_ifs
  · exact exists_prefix_stabilized_A k
  · exact exists_prefix_stabilized_B k

/-- **Requirement Satisfaction Theorem**: every priority requirement `i` is satisfied, i.e.,
`evalOracle (charPart (oracleSetOf i)) (reqCode i) ≠ charPart (targetSetOf i)`. -/
theorem req_satisfied (i : ℕ) :
    evalOracle (charPart (oracleSetOf i)) (reqCode i) ≠ charPart (targetSetOf i) := by
  -- Find a stage `B > i` after which neither `i` nor any higher-priority `k < i` ever acts.
  have hbound : ∃ B, i < B ∧ ∀ k ≤ i, ∀ t ≥ B, ¬ actsAt t k := by
    suffices ∀ m, ∃ B, i < B ∧ ∀ k < m, ∀ t ≥ B, ¬ actsAt t k from by
      obtain ⟨B, hiB, h⟩ := this (i + 1)
      exact ⟨B, hiB, fun k hk => h k (Nat.lt_succ_of_le hk)⟩
    intro m
    induction m with
    | zero => exact ⟨i + 1, Nat.lt_succ_self i, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ihm =>
      obtain ⟨B₁, hB₁, h1⟩ := ihm
      obtain ⟨B₂, h2⟩ := exists_no_act_after m
      refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), fun k hk t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · exact h1 k hlt t (le_trans (le_max_left _ _) ht)
      · exact h2 t (le_trans (le_max_right _ _) ht)
  obtain ⟨B, hiB, hno⟩ := hbound
  -- After stage `B`, requirement `i`'s record `(w, r, sat)` is permanently frozen.
  have hfrozen : ∀ t ≥ B, fmReq t i = fmReq B i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht iht =>
      rw [req_preserved_of_no_higher_act (by omega)
        (fun k hk => hno k (le_of_lt hk) t (by omega))
        (hno i le_rfl t (by omega)), iht]
  set w := fmW B i
  set r := fmR B i
  cases hsat : fmSat B i with
  | true =>
    -- Case 1: requirement `i` is permanently satisfied after stage `B`.
    obtain ⟨hrlt, hev, htarg, _, _, _⟩ := (fmInv B).sat_inv i hiB hsat
    have hagree : ∀ q < r,
        Nat.testBit (oracleMaskOf (fmStage r) i) q = true ↔ oracleSetOf i q := by
      intro q hq
      rw [oracleSetOf_iff]
      constructor
      · intro hbit; exact ⟨r, hbit⟩
      · rintro ⟨t, ht⟩
        let t' := max t B
        have ht' : Nat.testBit (oracleMaskOf (fmStage t') i) q = true :=
          oracleMaskOf_mono (le_max_left _ _) ht
        have hreq' : fmReq t' i = fmReq B i := hfrozen t' (le_max_right _ _)
        have hsat' : fmSat t' i = true := by simpa [fmSat, hreq'] using hsat
        have hr' : fmR t' i = r := by simp [fmR, hreq', r]
        have hor := ((fmInv t').sat_inv i (by omega) hsat').2.2.2.1 q (by omega)
        rw [hr'] at hor
        rwa [← hor]
    have h0 : 0 ∈ evalOracle (charPart (oracleSetOf i)) (reqCode i) w :=
      evalnBitmask_sound_charPart hagree hev
    have hw_in : targetSetOf i w := by
      rw [targetSetOf_iff]; exact ⟨B, htarg⟩
    have h1 : 1 ∈ charPart (targetSetOf i) w := one_mem_charPart hw_in
    intro heq
    rw [heq] at h0
    have := Part.mem_unique h0 h1
    omega
  | false =>
    -- Case 2: requirement `i` is never satisfied at or after stage `B`.
    have hw_notin : ¬ targetSetOf i w := by
      rw [targetSetOf_iff]
      rintro ⟨t, ht⟩
      let t' := max t B
      have hreq' : fmReq t' i = fmReq B i := hfrozen t' (le_max_right _ _)
      have hsat' : fmSat t' i = false := by simpa [fmSat, hreq'] using hsat
      have hw' : fmW t' i = w := by simp [fmW, hreq', w]
      obtain ⟨hfA, hfB⟩ := (fmInv t').unsat_fresh i (by omega) hsat'
      rw [hw'] at hfA hfB
      have ht' : Nat.testBit (targetMaskOf (fmStage t') i) w = true := by
        unfold targetMaskOf at ht ⊢
        split_ifs at ht ⊢
        · exact maskB_mono (le_max_left _ _) ht
        · exact maskA_mono (le_max_left _ _) ht
      unfold targetMaskOf at ht'
      split_ifs at ht'
      · rw [hfB] at ht'; cases ht'
      · rw [hfA] at ht'; cases ht'
    intro heq
    have h0 : 0 ∈ evalOracle (charPart (oracleSetOf i)) (reqCode i) w := by
      rw [heq]
      exact zero_mem_charPart hw_notin
    obtain ⟨k, mask, hmask, hevk⟩ := evalOracle_charPart_iff_exists_evalnBitmask.1 h0
    obtain ⟨s₁, hs₁⟩ := exists_prefix_stabilized_oracle i k
    let s := max (max B s₁) k
    have hsB : B ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
    have hss₁ : s₁ ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
    have hks : k ≤ s := le_max_right _ _
    have hbitEq : ∀ q < k,
        Nat.testBit mask q = Nat.testBit (oracleMaskOf (fmStage s) i) q := by
      intro q hq
      have h1 := hmask q hq
      have h2 : Nat.testBit (oracleMaskOf (fmStage s) i) q = true ↔ oracleSetOf i q := by
        constructor
        · intro hb; exact (oracleSetOf_iff i q).2 ⟨s, hb⟩
        · intro ho; exact oracleMaskOf_mono hss₁ ((hs₁ q hq).2 ho)
      cases hb1 : Nat.testBit mask q <;> cases hb2 : Nat.testBit (oracleMaskOf (fmStage s) i) q
      · rfl
      · exact absurd (h1.2 (h2.1 hb2)) (by simp [hb1])
      · exact absurd (h2.2 (h1.1 hb1)) (by simp [hb2])
      · rfl
    have hevs : 0 ∈ evalnBitmask s (oracleMaskOf (fmStage s) i) (reqCode i) w :=
      evalnBitmask_mono hks hbitEq hevk
    have hreq_s : fmReq s i = fmReq B i := hfrozen s hsB
    have hget : (fmStage s).reqs[i]? = some (fmReq s i) := by
      have hlen := (fmInv s).len
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1; symm; exact list_getD_eq_getElem _ _ _ (by omega)
    have hwants : wantsToAct s (fmStage s) i = true := by
      unfold wantsToAct
      rw [hget, hreq_s]
      rcases hrb : fmReq B i with ⟨wb, rb, satb⟩
      have hsatf : satb = false := by simpa [fmSat, hrb] using hsat
      have hwb : wb = w := by simp [w, fmW, hrb]
      rw [hsatf, hwb]
      simpa [Option.mem_def] using hevs
    have hle : actingIdx s (fmStage s) ≤ i := actingIdx_le_of_wantsToAct hwants
    exact hno (actingIdx s (fmStage s)) hle s hsB ⟨rfl, by omega⟩

/-! ### Main Landmark Theorems: Friedberg–Muchnik & Solution to Post's Problem -/

/-- `fmSetA` is not Turing reducible to `fmSetB`. -/
theorem not_fmSetA_turingReducible_fmSetB : ¬ (charPart fmSetA ≤ᵀ charPart fmSetB) := by
  intro h
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.1 h
  have hsat := req_satisfied (2 * encode c)
  have hbodd : (2 * encode c).bodd = false := by simp [Nat.bodd_mul]
  have hdiv2 : (2 * encode c).div2 = encode c := by simp [Nat.div2_val]
  have hcode : reqCode (2 * encode c) = c := by simp [reqCode, hdiv2]
  have hor : oracleSetOf (2 * encode c) = fmSetB := by simp [oracleSetOf, hbodd]
  have htarg : targetSetOf (2 * encode c) = fmSetA := by simp [targetSetOf, hbodd]
  rw [hor, htarg, hcode] at hsat
  exact hsat hc

/-- `fmSetB` is not Turing reducible to `fmSetA`. -/
theorem not_fmSetB_turingReducible_fmSetA : ¬ (charPart fmSetB ≤ᵀ charPart fmSetA) := by
  intro h
  obtain ⟨c, hc⟩ := turingReducible_iff_exists_code.1 h
  have hsat := req_satisfied (2 * encode c + 1)
  have hcode : reqCode (2 * encode c + 1) = c := by simp [reqCode]
  have hor : oracleSetOf (2 * encode c + 1) = fmSetA := by simp [oracleSetOf]
  have htarg : targetSetOf (2 * encode c + 1) = fmSetB := by simp [targetSetOf]
  rw [hor, htarg, hcode] at hsat
  exact hsat hc

/-- **Friedberg–Muchnik Theorem** (Muchnik 1956; Friedberg 1957; Soare Ch. 7; Odifreddi
Vol. I Ch. V): there exist two recursively enumerable predicates `A, B : ℕ → Prop` whose
characteristic functions are Turing-incomparable. -/
theorem friedberg_muchnik :
    ∃ A B : ℕ → Prop,
      REPred A ∧ REPred B ∧
      ¬ (charPart A ≤ᵀ charPart B) ∧ ¬ (charPart B ≤ᵀ charPart A) :=
  ⟨fmSetA, fmSetB, rePred_fmSetA, rePred_fmSetB,
    not_fmSetA_turingReducible_fmSetB, not_fmSetB_turingReducible_fmSetA⟩

/-- **Solution to Post's Problem on `TuringDegree`**: there exist two recursively enumerable sets
`A, B : ℕ → Prop` whose Turing degrees are incomparable and lie strictly between `0` and `0'`. -/
theorem exists_incomparable_re_turingDegrees :
    ∃ A B : ℕ → Prop,
      REPred A ∧ REPred B ∧
      zeroDegree < turingDegree (charPart A) ∧
      turingDegree (charPart A) < turingDegreeJump zeroDegree ∧
      zeroDegree < turingDegree (charPart B) ∧
      turingDegree (charPart B) < turingDegreeJump zeroDegree ∧
      ¬ (turingDegree (charPart A) ≤ turingDegree (charPart B)) ∧
      ¬ (turingDegree (charPart B) ≤ turingDegree (charPart A)) := by
  obtain ⟨A, B, hA, hB, hAB, hBA⟩ := friedberg_muchnik
  have hnotAB : ¬ (turingDegree (charPart A) ≤ turingDegree (charPart B)) :=
    fun h => hAB (turingDegree_le_iff.1 h)
  have hnotBA : ¬ (turingDegree (charPart B) ≤ turingDegree (charPart A)) :=
    fun h => hBA (turingDegree_le_iff.1 h)
  have hA0 : zeroDegree < turingDegree (charPart A) :=
    lt_iff_le_not_ge.2 ⟨zeroDegree_le _, fun h => hnotAB (le_trans h (zeroDegree_le _))⟩
  have hB0 : zeroDegree < turingDegree (charPart B) :=
    lt_iff_le_not_ge.2 ⟨zeroDegree_le _, fun h => hnotBA (le_trans h (zeroDegree_le _))⟩
  have hA1 : turingDegree (charPart A) < turingDegreeJump zeroDegree :=
    lt_iff_le_not_ge.2 ⟨rePred_turingDegree_le_jump_zero hA,
      fun h => hnotBA (le_trans (rePred_turingDegree_le_jump_zero hB) h)⟩
  have hB1 : turingDegree (charPart B) < turingDegreeJump zeroDegree :=
    lt_iff_le_not_ge.2 ⟨rePred_turingDegree_le_jump_zero hB,
      fun h => hnotAB (le_trans (rePred_turingDegree_le_jump_zero hA) h)⟩
  exact ⟨A, B, hA, hB, hA0, hA1, hB0, hB1, hnotAB, hnotBA⟩

end TruthMines.Core.Computability.FriedbergMuchnik
