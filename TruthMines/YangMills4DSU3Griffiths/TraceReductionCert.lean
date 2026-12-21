module

public import TruthMines.YangMills4DSU3Griffiths.MinimalSurfaceCert

/-!
# Explicit Zero-Search 119-Step Multi-Trace Sewing & Loop Simplicity Certificate for `(C_4^(3), Σ_4^(3))`

Kernel-checked (`:= rfl`, zero `native_decide`) syntactic verification of:
1. Vertex-simplicity, link-simplicity, and closed-walk connectivity of the 62-link loop `C_4^(3)`;
2. Step-by-step multi-trace reduction (`56` merges and `1` split across `23` witness-boundary links
   and `34` two-plaquette interior links—touching zero seam links—plus `62` adjacent inverse
   cancellations across the remaining `39` witness-boundary links and `23` two-plaquette interior
   links) reducing `[C_4^(3)] ++ Σ_4^(3)` to `[w₀ ++ w₀, w₀]` on the 16-link triple-junction seam
   loop `w₀` (`56 + 1 = 57` quadratic Haar link integrations, factor `(1 / 3)^57`), leaving the
   seam for a single separate cubic Haar integration (`∫ Tr(g) Tr(g²) = -1`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DSU3Griffiths

/-- Oriented link step inside the finite box `B_{4,4}`. -/
abbrev BoxStep := BoxAddr × Bool

def boxStepStart (st : BoxStep) : BoxAddr :=
  if st.2 then ⟨st.1.x0, st.1.x1, st.1.x2, st.1.x3, 0⟩
  else st.1.shift st.1.s 0

def boxStepEnd (st : BoxStep) : BoxAddr :=
  if st.2 then st.1.shift st.1.s 0
  else ⟨st.1.x0, st.1.x1, st.1.x2, st.1.x3, 0⟩

def checkClosedBoxWalkAux (firstStart : BoxAddr) : List BoxStep → Bool
  | [] => false
  | [st] => BoxAddr.beq (boxStepEnd st) firstStart
  | st1 :: st2 :: rest =>
      BoxAddr.beq (boxStepEnd st1) (boxStepStart st2) &&
      checkClosedBoxWalkAux firstStart (st2 :: rest)

def checkSimpleClosedBoxLoop (γ : List BoxStep) : Bool :=
  match γ with
  | [] => false
  | st0 :: _ =>
      (γ.all fun st => isValidLinkAddr st.1) &&
      checkClosedBoxWalkAux (boxStepStart st0) γ &&
      listNodupB (γ.map boxStepStart) &&
      listNodupB (γ.map Prod.fst)

theorem cert_witnessLoopBox_simple :
    checkSimpleClosedBoxLoop witnessLoopBoxIds = true :=
  rfl

/-- Oriented 4-step boundary word of box plaquette `pa` with orientation `fwd`. -/
def boxPlaqWord (pa : BoxAddr) (fwd : Bool) : List BoxStep :=
  let (μ, ν) := planeDirs pa.s
  if fwd then
    [(⟨pa.x0, pa.x1, pa.x2, pa.x3, μ⟩, true),
     (pa.shift μ ν, true),
     (pa.shift ν μ, false),
     (⟨pa.x0, pa.x1, pa.x2, pa.x3, ν⟩, false)]
  else
    [(⟨pa.x0, pa.x1, pa.x2, pa.x3, ν⟩, true),
     (pa.shift ν μ, true),
     (pa.shift μ ν, false),
     (⟨pa.x0, pa.x1, pa.x2, pa.x3, μ⟩, false)]

def initialSigmaTraceWords : List (List BoxStep) :=
  witnessLoopBoxIds :: (sigmaBoxEntries.map fun e => boxPlaqWord e.1 e.2.1)

/-- Elementary syntactic multi-trace reduction step (`cancel`, `merge`, or `split`). -/
inductive TraceStep : Type
  | cancel (wIdx rot : ℕ) : TraceStep
  | merge (ea : BoxAddr) (idx1 rot1 idx2 rot2 : ℕ) : TraceStep
  | split (ea : BoxAddr) (wIdx rot posTrue : ℕ) : TraceStep

def rotateList {α : Type} (w : List α) (r : ℕ) : List α :=
  w.drop r ++ w.take r

def removeIdx {α : Type} : List α → ℕ → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: removeIdx xs n

def removeTwoIdx {α : Type} (xs : List α) (i j : ℕ) : List α :=
  if Nat.ble i j then removeIdx (removeIdx xs j) i
  else removeIdx (removeIdx xs i) j

def replaceIdx {α : Type} : List α → ℕ → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: replaceIdx xs n v

def wordNotContainsLink (ea : BoxAddr) (w : List BoxStep) : Bool :=
  !(w.any fun st => BoxAddr.beq st.1 ea)

/-- Validated transition `(words, powerOfOneThird) → Option (words', powerOfOneThird')`. -/
def applyTraceStep (state : List (List BoxStep) × ℕ) (step : TraceStep) :
    Option (List (List BoxStep) × ℕ) :=
  let (words, k) := state
  match step with
  | .cancel wIdx rot =>
      match words[wIdx]? with
      | none => none
      | some w =>
          if Nat.ble w.length rot then none
          else
            match rotateList w rot with
            | (e1, b1) :: (e2, b2) :: tail =>
                if BoxAddr.beq e1 e2 && (!Bool.beq b1 b2) then
                  some (replaceIdx words wIdx tail, k)
                else none
            | _ => none
  | .merge ea idx1 rot1 idx2 rot2 =>
      if Nat.beq idx1 idx2 then none
      else
        match words[idx1]?, words[idx2]? with
        | some w1, some w2 =>
            if Nat.ble w1.length rot1 || Nat.ble w2.length rot2 then none
            else
              let rw1 := rotateList w1 rot1
              let rw2 := rotateList w2 rot2
              let A := rw1.take (rw1.length - 1)
              match rw1.drop (rw1.length - 1), rw2 with
              | [(e1, true)], (e2, false) :: B =>
                  let rest := removeTwoIdx words idx1 idx2
                  if BoxAddr.beq e1 ea && BoxAddr.beq e2 ea &&
                     wordNotContainsLink ea A && wordNotContainsLink ea B &&
                     (rest.all (wordNotContainsLink ea)) then
                    some ((A ++ B) :: rest, k + 1)
                  else none
              | _, _ => none
        | _, _ => none
  | .split ea wIdx rot posTrue =>
      match words[wIdx]? with
      | none => none
      | some w =>
          if Nat.ble w.length rot then none
          else
            let rw := rotateList w rot
            if Nat.ble (rw.length - 1) posTrue then none
            else
              let A := rw.take posTrue
              let midAndEnd := rw.drop posTrue
              match midAndEnd with
              | (e1, true) :: afterTrue =>
                  let B := afterTrue.take (afterTrue.length - 1)
                  match afterTrue.drop (afterTrue.length - 1) with
                  | [(e2, false)] =>
                      let rest := removeIdx words wIdx
                      if BoxAddr.beq e1 ea && BoxAddr.beq e2 ea &&
                         wordNotContainsLink ea A && wordNotContainsLink ea B &&
                         (rest.all (wordNotContainsLink ea)) then
                        some (A :: B :: rest, k + 1)
                      else none
                  | _ => none
              | _ => none

def runTraceSteps : Option (List (List BoxStep) × ℕ) → List TraceStep →
    Option (List (List BoxStep) × ℕ)
  | none, _ => none
  | some st, [] => some st
  | some st, s :: rest => runTraceSteps (applyTraceStep st s) rest

def traceStepsCert : List TraceStep :=
[
  .merge ⟨0, 1, 0, 0, 2⟩ 0 40 1 3, .cancel 0 60, .merge ⟨0, 1, 0, 1, 1⟩ 1 1 0 61,
  .cancel 0 2, .merge ⟨0, 1, 1, 0, 0⟩ 0 2 1 3, .cancel 0 60,
  .merge ⟨0, 1, 1, 1, 2⟩ 3 1 1 3, .merge ⟨0, 1, 1, 1, 3⟩ 3 1 2 3, .merge ⟨0, 1, 1, 2, 0⟩ 2 24 0 5,
  .cancel 0 60, .merge ⟨0, 1, 2, 1, 0⟩ 0 22 1 5, .cancel 0 62,
  .merge ⟨0, 2, 0, 1, 1⟩ 1 1 0 21, .cancel 0 2, .merge ⟨0, 2, 1, 1, 2⟩ 1 1 0 43,
  .cancel 0 67, .merge ⟨0, 2, 1, 1, 3⟩ 1 1 0 47, .cancel 0 67,
  .merge ⟨0, 3, 0, 1, 1⟩ 1 1 0 41, .cancel 0 2, .merge ⟨0, 3, 1, 1, 2⟩ 1 1 0 43,
  .cancel 0 67, .merge ⟨0, 3, 1, 1, 3⟩ 1 1 0 47, .cancel 0 67,
  .merge ⟨0, 4, 0, 1, 1⟩ 1 1 0 41, .cancel 0 2, .merge ⟨0, 4, 1, 1, 2⟩ 1 1 0 43,
  .cancel 0 67, .merge ⟨0, 4, 1, 1, 3⟩ 1 1 0 47, .cancel 0 67,
  .merge ⟨0, 5, 0, 1, 0⟩ 1 1 0 41, .cancel 0 2, .merge ⟨0, 5, 1, 1, 2⟩ 1 1 0 43,
  .cancel 0 67, .merge ⟨0, 5, 1, 1, 3⟩ 1 1 0 47, .cancel 0 67,
  .merge ⟨1, 0, 1, 1, 0⟩ 0 31 1 3, .merge ⟨1, 0, 1, 1, 1⟩ 0 66 1 3, .cancel 0 66,
  .cancel 0 67, .cancel 0 65, .merge ⟨1, 1, 1, 0, 0⟩ 0 22 1 3,
  .cancel 0 62, .merge ⟨1, 1, 1, 1, 3⟩ 0 25 1 3, .cancel 0 65,
  .merge ⟨1, 5, 0, 1, 0⟩ 1 1 0 30, .cancel 0 2, .merge ⟨1, 5, 1, 1, 2⟩ 1 1 0 43,
  .cancel 0 65, .merge ⟨1, 5, 1, 1, 3⟩ 1 1 0 45, .merge ⟨1, 5, 1, 2, 0⟩ 0 1 1 3,
  .cancel 0 64, .cancel 0 65, .merge ⟨2, 0, 1, 1, 0⟩ 0 32 1 3,
  .cancel 0 62, .merge ⟨2, 1, 1, 0, 2⟩ 0 22 1 3, .cancel 0 62,
  .cancel 0 1, .merge ⟨2, 1, 1, 1, 2⟩ 0 0 1 3, .cancel 0 63,
  .merge ⟨2, 1, 1, 1, 3⟩ 0 21 1 3, .cancel 0 63, .merge ⟨2, 5, 0, 1, 0⟩ 1 1 0 28,
  .cancel 0 2, .merge ⟨2, 5, 1, 1, 2⟩ 1 1 0 41, .merge ⟨2, 5, 1, 1, 3⟩ 1 1 0 44,
  .merge ⟨2, 5, 1, 2, 1⟩ 1 1 0 65, .cancel 0 67, .merge ⟨2, 5, 2, 1, 0⟩ 0 25 1 3,
  .merge ⟨2, 5, 2, 1, 1⟩ 0 66 1 3, .cancel 0 66, .merge ⟨3, 0, 0, 1, 1⟩ 0 18 1 3,
  .cancel 0 66, .cancel 0 67, .merge ⟨3, 1, 0, 1, 0⟩ 0 2 1 3,
  .cancel 0 64, .merge ⟨3, 1, 1, 1, 2⟩ 0 19 1 3, .cancel 0 67,
  .merge ⟨3, 1, 1, 1, 3⟩ 0 23 1 3, .cancel 0 67, .merge ⟨3, 5, 0, 1, 0⟩ 1 1 0 28,
  .cancel 0 2, .merge ⟨3, 5, 1, 1, 2⟩ 1 1 0 47, .merge ⟨3, 5, 1, 1, 3⟩ 1 1 0 44,
  .merge ⟨4, 1, 0, 1, 1⟩ 0 42 1 3, .cancel 0 68, .merge ⟨4, 1, 1, 1, 2⟩ 0 19 1 3,
  .cancel 0 71, .merge ⟨4, 1, 1, 1, 3⟩ 0 25 1 3, .cancel 0 71,
  .merge ⟨4, 2, 0, 1, 1⟩ 0 27 1 3, .cancel 0 68, .merge ⟨4, 2, 1, 1, 2⟩ 0 19 1 3,
  .cancel 0 71, .merge ⟨4, 2, 1, 1, 3⟩ 0 25 1 3, .cancel 0 71,
  .merge ⟨4, 3, 0, 1, 1⟩ 0 27 1 3, .cancel 0 68, .merge ⟨4, 3, 1, 1, 2⟩ 0 19 1 3,
  .cancel 0 71, .merge ⟨4, 3, 1, 1, 3⟩ 0 25 1 3, .cancel 0 71,
  .merge ⟨4, 4, 0, 1, 1⟩ 0 27 1 3, .cancel 0 68, .cancel 0 1,
  .merge ⟨4, 4, 1, 1, 2⟩ 0 16 1 3, .cancel 0 69, .merge ⟨4, 4, 1, 1, 3⟩ 0 25 1 3,
  .cancel 0 69, .split ⟨2, 5, 1, 2, 0⟩ 0 2 46, .cancel 0 45,
  .cancel 0 43, .cancel 0 41, .cancel 0 39,
  .cancel 0 37, .cancel 0 35, .cancel 0 33,
  .cancel 1 19, .cancel 1 17
]

def wordEqB : List BoxStep → List BoxStep → Bool
  | [], [] => true
  | (e1, b1) :: r1, (e2, b2) :: r2 => BoxAddr.beq e1 e2 && Bool.beq b1 b2 && wordEqB r1 r2
  | _, _ => false

def checkFinalTraceState : Option (List (List BoxStep) × ℕ) → Bool
  | some ([wLong, wShort], k) =>
      Nat.beq k 57 &&
      match wShort with
      | [] => false
      | (e0, _) :: tail =>
          wordNotContainsLink e0 tail &&
          wordEqB wLong (wShort ++ wShort)
  | _ => false

theorem cert_sigma_multiTrace_reduction :
    checkFinalTraceState (runTraceSteps (some (initialSigmaTraceWords, 0)) traceStepsCert) = true :=
  rfl

end TruthMines.YangMills4DSU3Griffiths
