import TruthMines.FanSubfieldObstruction.NrcOrbitNodes
import TruthMines.FanSubfieldObstruction.NrcOrbitImageData
import TruthMines.FanSubfieldObstruction.GlynnPackedField
import TruthMines.FanSubfieldObstruction.NrcLineTransport

/-!
# Quotient images and lifting of `PGL(2, 9)` orbit edges on normal chart lines
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcOrbitTable

open Finset GlynnBoundary GlynnPacked GlynnOrbitTable NrcSecant

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def nrcFieldDigit (x j : Nat) : F9 := fin9ToF9 (digit x j)

def nrcUnpack5 (word : Nat) : Row 5 :=
  ((BitVec.ofNat 5 word, BitVec.ofNat 5 (word >>> 5)),
    (BitVec.ofNat 5 (word >>> 10), BitVec.ofNat 5 (word >>> 15)))

def nrcLowImage (g : Fin 4) (n : Fin 729) : Row 5 :=
  nrcUnpack5 (NrcOrbitImageData.low (729 * g.val + n.val))

def nrcHighImage (g : Fin 4) (n : Fin 81) : Row 5 :=
  nrcUnpack5 (NrcOrbitImageData.high (81 * g.val + n.val))

/-- `g = 0, 1, 2` evaluate `nrcMonomialGenerator g`; `g = 3` is the identity on the quotient. -/
def nrcImage (g : Fin 4) (n : Nat) : Row 5 :=
  add (nrcLowImage g (Fin.ofNat 729 n)) (nrcHighImage g (Fin.ofNat 81 (n / 729)))

def nrcPredecessor (i : Fin 21585) : Fin 21585 := Fin.ofNat 21585 (NrcOrbitData.parent i.val)
def nrcGenerator (i : Fin 21585) : Fin 3 := Fin.ofNat 3 (NrcOrbitData.generator i.val)
def nrcOrbit (i : Fin 21585) : Fin 44 := Fin.ofNat 44 (NrcOrbitData.orbit i.val)
def nrcScalar (i : Fin 21585) (j : Nat) : F9 := nrcFieldDigit (NrcOrbitData.operations i.val) j

def nrcCombination (i : Fin 21585) (j : Nat) : Row 5 :=
  let p := nrcPredecessor i
  let g := (nrcGenerator i).castSucc
  add (scale (nrcScalar i j) (nrcImage g (nrcOriginCode p)))
      (scale (nrcScalar i (j + 1)) (nrcImage g (nrcDirectionCode p)))

def nrcEdgeCheck (i : Fin 21585) : Prop :=
  if nrcPredecessor i = i then
    nrcOriginCode i = nrcRepOrigin (nrcOrbit i) ∧
      nrcDirectionCode i = nrcRepDirection (nrcOrbit i)
  else
    nrcPredecessor i < i ∧
    nrcScalar i 0 * nrcScalar i 3 - nrcScalar i 1 * nrcScalar i 2 ≠ 0 ∧
    nrcImage 3 (nrcOriginCode i) = nrcCombination i 0 ∧
    nrcImage 3 (nrcDirectionCode i) = nrcCombination i 2

instance (i : Fin 21585) : Decidable (nrcEdgeCheck i) := by
  unfold nrcEdgeCheck; infer_instance

def nrcEntry (g : Fin 4) (j k : Fin 5) : F9 :=
  if g.val < 3 then nrcFieldDigit (NrcOrbitData.action (5 * g.val + j.val)) k.val
  else if j = k then 1 else 0

private theorem low_eval : ∀ (g : Fin 4) (n : Fin 729) (k : Fin 5),
    read (nrcLowImage g n) k =
      nrcFieldDigit n.val 0 * nrcEntry g 0 k +
      nrcFieldDigit n.val 1 * nrcEntry g 1 k +
      nrcFieldDigit n.val 2 * nrcEntry g 2 k := by
  suffices h : ∀ (g : Fin 4) (a : Fin 9) (b : Fin 81) (k : Fin 5),
      let n := Fin.ofNat 729 (81 * a.val + b.val)
      read (nrcLowImage g n) k =
        nrcFieldDigit n.val 0 * nrcEntry g 0 k +
        nrcFieldDigit n.val 1 * nrcEntry g 1 k +
        nrcFieldDigit n.val 2 * nrcEntry g 2 k by
    intro g n k
    let a : Fin 9 := ⟨n.val / 81, by have := n.isLt; omega⟩
    let b : Fin 81 := Fin.ofNat 81 n.val
    have he : Fin.ofNat 729 (81 * a.val + b.val) = n := by
      apply Fin.ext
      change (81 * (n.val / 81) + n.val % 81) % 729 = n.val
      rw [Nat.div_add_mod, Nat.mod_eq_of_lt n.isLt]
    exact he ▸ h g a b k
  intro g a
  fin_cases g <;> fin_cases a <;> decide +kernel

private theorem high_eval : ∀ (g : Fin 4) (n : Fin 81) (k : Fin 5),
    read (nrcHighImage g n) k =
      nrcFieldDigit n.val 0 * nrcEntry g 3 k +
      nrcFieldDigit n.val 1 * nrcEntry g 4 k := by
  intro g
  fin_cases g <;> decide +kernel

private theorem low_digit (n : Nat) (k : Fin 3) :
    nrcFieldDigit (n % 729) k.val = nrcFieldDigit n k.val := by
  apply congrArg fin9ToF9
  apply Fin.ext
  fin_cases k
  · dsimp [digit, Fin.ofNat]; omega
  · dsimp [digit, Fin.ofNat]; omega
  · dsimp [digit, Fin.ofNat]; omega

private theorem high_digit (n : Nat) (k : Fin 2) :
    nrcFieldDigit (n / 729 % 81) k.val = nrcFieldDigit n (k.val + 3) := by
  apply congrArg fin9ToF9
  apply Fin.ext
  fin_cases k
  · dsimp [digit, Fin.ofNat]; omega
  · dsimp [digit, Fin.ofNat]; omega

theorem read_nrcImage (g : Fin 4) (n : Nat) (k : Fin 5) :
    read (nrcImage g n) k = ∑ j : Fin 5, nrcFieldDigit n j.val * nrcEntry g j k := by
  rw [nrcImage, read_add, low_eval, high_eval]
  change (nrcFieldDigit (n % 729) 0 * _ + nrcFieldDigit (n % 729) 1 * _ +
      nrcFieldDigit (n % 729) 2 * _) +
    (nrcFieldDigit (n / 729 % 81) 0 * _ + nrcFieldDigit (n / 729 % 81) 1 * _) = _
  have l0 := low_digit n 0
  have l1 := low_digit n 1
  have l2 := low_digit n 2
  have h3 := high_digit n 0
  have h4 := high_digit n 1
  change nrcFieldDigit (n % 729) 0 = _ at l0
  change nrcFieldDigit (n % 729) 1 = _ at l1
  change nrcFieldDigit (n % 729) 2 = _ at l2
  change nrcFieldDigit (n / 729 % 81) 0 = nrcFieldDigit n 3 at h3
  change nrcFieldDigit (n / 729 % 81) 1 = nrcFieldDigit n 4 at h4
  rw [l0, l1, l2, h3, h4]
  simp [Fin.sum_univ_succ, add_assoc]

theorem read_nrcIdentity (n : Nat) (k : Fin 5) :
    read (nrcImage 3 n) k = nrcFieldDigit n k.val := by
  simp [read_nrcImage, nrcEntry]

private def pad (v : Fin 5 → F9) (i : Fin 10) : F9 :=
  if h : i.val < 5 then 0 else v ⟨i.val - 5, by have := i.isLt; omega⟩

private def unitHeight (j : Fin 5) (i : Fin 10) : F9 :=
  if i.val = j.val + 5 then 1 else 0

private def shiftEntry (g : Fin 3) (j k : Fin 5) : F9 :=
  nrcFieldDigit (NrcOrbitData.shift (5 * g.val + j.val)) k.val

private def shift (g : Fin 3) (n : Nat) (k : Fin 5) : F9 :=
  ∑ j : Fin 5, nrcFieldDigit n j.val * shiftEntry g j k

private theorem unit_action : ∀ (g : Fin 3) (j : Fin 5) (i : Fin 10),
    pad (nrcEntry g.castSucc j) i =
      (nrcMonomialGenerator g).act (.id F9) (unitHeight j) i +
        ∑ k : Fin 5, shiftEntry g j k * base i k := by
  decide +kernel

private theorem expand_decode (n : Nat) (i : Fin 10) :
    decode n i = ∑ j : Fin 5, nrcFieldDigit n j.val * unitHeight j i := by
  fin_cases i <;> simp [decode, unitHeight, Fin.sum_univ_succ, nrcFieldDigit]

private theorem image_action (g : Fin 3) (n : Nat) (i : Fin 10) :
    pad (read (nrcImage g.castSucc n)) i =
      (nrcMonomialGenerator g).act (.id F9) (decode n) i +
        ∑ k : Fin 5, shift g n k * base i k := by
  calc
    _ = ∑ j : Fin 5, nrcFieldDigit n j.val * pad (nrcEntry g.castSucc j) i := by
      by_cases hi : i.val < 5 <;> simp [pad, hi, read_nrcImage]
    _ = _ := by
      simp_rw [unit_action]
      simp only [mul_add, sum_add_distrib]
      congr 1
      · simp only [NrcMonomial.act]
        rw [expand_decode, mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      · simp only [shift, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro j _
        ring

private theorem lift_combination (g : Fin 3) (u v w : Nat) (a b : F9)
    (h : nrcImage 3 w = add (scale a (nrcImage g.castSucc u)) (scale b (nrcImage g.castSucc v)))
    (i : Fin 10) :
    decode w i = a * (nrcMonomialGenerator g).act (.id F9) (decode u) i +
      b * (nrcMonomialGenerator g).act (.id F9) (decode v) i +
      ∑ k : Fin 5, (a * shift g u k + b * shift g v k) * base i k := by
  have hw : decode w i =
      a * pad (read (nrcImage g.castSucc u)) i + b * pad (read (nrcImage g.castSucc v)) i := by
    by_cases hi : i.val < 5
    · simp [decode, pad, hi]
    · let k : Fin 5 := ⟨i.val - 5, by have := i.isLt; omega⟩
      have hr := congrArg (fun z => read z k) h
      rw [read_nrcIdentity, read_add, read_scale, read_scale] at hr
      simpa [decode, hi, pad, nrcFieldDigit, k] using hr
  rw [hw, image_action, image_action]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  ring

/-- Every verified non-root edge in the 21,585-node quotient table lifts to a
`NormalLineTransport` between the corresponding `NormalChartLine`s. -/
theorem nrc_transport (i : Fin 21585) (hi : nrcEdgeCheck i) (hn : nrcPredecessor i ≠ i) :
    Nonempty (NormalLineTransport (nrcNode (nrcPredecessor i)) (nrcNode i)) := by
  simp only [nrcEdgeCheck, hn, ↓reduceIte] at hi
  exact ⟨{
    symmetry := nrcMonomialGenerator (nrcGenerator i)
    a := nrcScalar i 0
    b := nrcScalar i 1
    c := nrcScalar i 2
    d := nrcScalar i 3
    nonsingular := hi.2.1
    originShift := fun k =>
      nrcScalar i 0 * shift (nrcGenerator i) (nrcOriginCode (nrcPredecessor i)) k +
      nrcScalar i 1 * shift (nrcGenerator i) (nrcDirectionCode (nrcPredecessor i)) k
    directionShift := fun k =>
      nrcScalar i 2 * shift (nrcGenerator i) (nrcOriginCode (nrcPredecessor i)) k +
      nrcScalar i 3 * shift (nrcGenerator i) (nrcDirectionCode (nrcPredecessor i)) k
    origin_eq := lift_combination _ _ _ _ _ _ hi.2.2.1
    direction_eq := lift_combination _ _ _ _ _ _ hi.2.2.2 }⟩

end TruthMines.FanSubfieldObstruction.NrcOrbitTable
