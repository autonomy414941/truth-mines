module

public import TruthMines.Results.MultiplicativeComplexity.Statement
public import TruthMines.Results.MultiplicativeComplexity.CircuitEval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Output Projections of Obuchi's Map

Obuchi's map `Qmap` needs six AND gates in general and seven in a quadratic circuit. Here the five
outputs are only required up to a multiple of a fixed nonzero direction `n`. Six quadratic gates
then suffice for every `n`, so the gap of six against seven needs all five outputs.

The tables hold one six-gate quadratic circuit for each of the 31 directions. Each circuit is
verified by comparing the 21 square-free degree-≤-2 ANF coefficients (`Bool` parity) of every
output against `Qmap x a + direction m a * Qmap x (pivot m)`.
-/

@[expose] public section

namespace TruthMines.Results.MultiplicativeComplexity.OutputProjections

/-- The direction with bit mask `m`. -/
def direction (m : Fin 32) : Fin 5 → F := fun a => bitF m.val a.val

-- BEGIN GENERATED
/-- Left input of each AND gate, as a bit mask of the six variables. Row `m` is for the direction with bit mask `m`. -/
def lefts : Fin 32 → Fin 6 → ℕ :=
  ![
    ![0, 0, 0, 0, 0, 0],
    ![5, 6, 1, 16, 26, 24],
    ![1, 6, 1, 16, 26, 24],
    ![6, 1, 4, 18, 24, 16],
    ![1, 5, 1, 20, 30, 22],
    ![5, 1, 7, 18, 24, 26],
    ![1, 1, 2, 18, 26, 24],
    ![1, 4, 7, 20, 30, 22],
    ![1, 5, 6, 3, 8, 0],
    ![5, 6, 1, 18, 24, 16],
    ![1, 6, 1, 18, 24, 16],
    ![6, 1, 3, 19, 27, 17],
    ![1, 5, 1, 23, 29, 21],
    ![5, 1, 7, 18, 16, 26],
    ![1, 1, 2, 18, 16, 26],
    ![1, 4, 7, 23, 29, 21],
    ![1, 5, 6, 7, 10, 0],
    ![5, 6, 1, 18, 16, 26],
    ![1, 6, 1, 18, 16, 26],
    ![6, 1, 18, 24, 16, 26],
    ![1, 5, 1, 17, 27, 19],
    ![5, 1, 7, 18, 24, 16],
    ![1, 1, 2, 18, 16, 24],
    ![1, 4, 7, 17, 27, 19],
    ![1, 5, 6, 2, 6, 0],
    ![5, 6, 1, 18, 24, 26],
    ![1, 6, 1, 18, 24, 26],
    ![6, 1, 2, 18, 16, 26],
    ![1, 5, 1, 18, 24, 16],
    ![5, 1, 7, 16, 26, 24],
    ![1, 1, 2, 16, 26, 24],
    ![1, 4, 7, 18, 24, 16]]

/-- Right input of each AND gate. -/
def rights : Fin 32 → Fin 6 → ℕ :=
  ![
    ![0, 0, 0, 0, 0, 0],
    ![9, 11, 2, 36, 41, 47],
    ![14, 11, 2, 36, 41, 47],
    ![11, 2, 8, 34, 47, 36],
    ![14, 9, 2, 34, 47, 36],
    ![9, 2, 10, 34, 47, 41],
    ![14, 4, 12, 35, 40, 46],
    ![2, 8, 10, 34, 47, 36],
    ![14, 9, 11, 16, 51, 0],
    ![9, 11, 2, 34, 47, 36],
    ![14, 11, 2, 34, 47, 36],
    ![11, 8, 12, 35, 40, 37],
    ![14, 9, 2, 41, 36, 47],
    ![9, 2, 10, 34, 36, 41],
    ![14, 4, 12, 35, 37, 40],
    ![2, 8, 10, 41, 36, 47],
    ![14, 9, 11, 16, 51, 0],
    ![9, 11, 2, 34, 36, 41],
    ![14, 11, 2, 34, 36, 41],
    ![11, 12, 34, 47, 36, 41],
    ![14, 9, 2, 41, 36, 47],
    ![9, 2, 10, 34, 47, 36],
    ![14, 4, 12, 35, 37, 46],
    ![2, 8, 10, 41, 36, 47],
    ![14, 9, 11, 33, 16, 0],
    ![9, 11, 2, 34, 47, 41],
    ![14, 11, 2, 34, 47, 41],
    ![11, 4, 12, 35, 37, 40],
    ![14, 9, 2, 34, 47, 36],
    ![9, 2, 10, 36, 41, 47],
    ![14, 4, 12, 37, 40, 46],
    ![2, 8, 10, 34, 47, 36]]

/-- Variables that each output adds to its gates. -/
def outVars : Fin 32 → Fin 5 → ℕ :=
  ![
    ![0, 0, 0, 0, 0],
    ![0, 1, 2, 10, 10],
    ![0, 0, 2, 10, 10],
    ![0, 0, 2, 8, 10],
    ![0, 1, 0, 15, 10],
    ![0, 1, 2, 9, 9],
    ![0, 0, 0, 10, 10],
    ![0, 0, 2, 14, 10],
    ![0, 1, 2, 0, 3],
    ![0, 1, 2, 9, 10],
    ![0, 0, 2, 8, 10],
    ![0, 2, 2, 11, 11],
    ![0, 1, 0, 5, 1],
    ![0, 1, 2, 10, 9],
    ![0, 0, 0, 8, 10],
    ![0, 0, 2, 7, 1],
    ![0, 1, 2, 0, 0],
    ![0, 1, 2, 10, 9],
    ![0, 0, 2, 10, 8],
    ![0, 2, 2, 10, 10],
    ![0, 1, 0, 1, 3],
    ![0, 1, 2, 9, 10],
    ![0, 0, 0, 10, 8],
    ![0, 0, 2, 1, 1],
    ![0, 1, 2, 0, 1],
    ![0, 1, 2, 9, 9],
    ![0, 0, 2, 8, 8],
    ![0, 2, 2, 10, 10],
    ![0, 1, 0, 11, 8],
    ![0, 1, 2, 10, 10],
    ![0, 0, 0, 8, 8],
    ![0, 0, 2, 8, 10]]

/-- Gates that each output adds up, as a bit mask of the six gates. -/
def outGates : Fin 32 → Fin 5 → ℕ :=
  ![
    ![0, 0, 0, 0, 0],
    ![0, 1, 2, 26, 46],
    ![1, 0, 2, 26, 46],
    ![0, 6, 1, 31, 51],
    ![1, 2, 0, 27, 52],
    ![0, 1, 6, 31, 45],
    ![1, 0, 7, 45, 29],
    ![0, 3, 5, 27, 49],
    ![1, 2, 4, 0, 31],
    ![0, 1, 2, 27, 54],
    ![1, 0, 2, 27, 54],
    ![0, 7, 1, 51, 30],
    ![1, 2, 0, 24, 52],
    ![0, 1, 6, 54, 45],
    ![1, 0, 7, 52, 45],
    ![0, 3, 5, 29, 49],
    ![1, 2, 4, 28, 0],
    ![0, 1, 2, 50, 47],
    ![1, 0, 2, 50, 47],
    ![0, 60, 1, 49, 27],
    ![1, 2, 0, 24, 52],
    ![0, 1, 6, 31, 52],
    ![1, 0, 7, 45, 52],
    ![0, 3, 5, 24, 52],
    ![1, 2, 4, 0, 27],
    ![0, 1, 2, 27, 47],
    ![1, 0, 2, 27, 47],
    ![0, 7, 1, 51, 44],
    ![1, 2, 0, 27, 52],
    ![0, 1, 6, 30, 44],
    ![1, 0, 7, 28, 44],
    ![0, 3, 5, 30, 52]]

/-- The lowest output index at which the direction is nonzero. -/
def pivot : Fin 32 → Fin 5 :=
  ![0, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
-- END GENERATED

/-- The quadratic circuit for the direction with bit mask `m`. -/
def circuit (m : Fin 32) : Circuit (Fin 6) (Fin 5) where
  size := 6
  left := fun k => ⟨0, fun i => bitF (lefts m k) i.val, 0⟩
  right := fun k => ⟨0, fun i => bitF (rights m k) i.val, 0⟩
  out := fun a => ⟨0, fun i => bitF (outVars m a) i.val, fun k => bitF (outGates m a) k.val⟩

theorem circuit_isQuadratic (m : Fin 32) : (circuit m).IsQuadratic :=
  fun _ _ => ⟨rfl, rfl⟩

/-- The 15 pairs `(i, j)` with `i < j` in `Fin 6`. -/
private def qPairs : Fin 15 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (0, 5)
  | 5 => (1, 2) | 6 => (1, 3) | 7 => (1, 4) | 8 => (1, 5)
  | 9 => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | 14 => (4, 5)

/-- Convert a Boolean to `F`. -/
private def b2f (b : Bool) : F := if b then 1 else 0

private theorem b2f_xor (a b : Bool) : b2f (xor a b) = b2f a + b2f b := by
  cases a <;> cases b <;> decide

private theorem b2f_and (a b : Bool) : b2f (a && b) = b2f a * b2f b := by
  cases a <;> cases b <;> decide

/-- Bitmask representation of the quadratic ANF coefficients of `Qmap` (indices 0..14 match `qPairs`). -/
private def qmapQuadMask : Fin 5 → Fin 15 → Bool
  | 0 => fun k => match k.val with | 0 | 1 | 2 => true | _ => false
  | 1 => fun k => match k.val with | 1 | 2 | 9 => true | _ => false
  | 2 => fun k => match k.val with | 0 | 1 | 5 | 6 | 9 => true | _ => false
  | 3 => fun k => match k.val with | 1 | 2 | 3 | 5 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 4 => fun k => match k.val with | 1 | 2 | 3 | 5 | 7 | 12 | 13 => true | _ => false

/-- Linear ANF coefficient of `xᵢ` in `(circuit m).outVal · a`. -/
private def circLinBool (m : Fin 32) (a : Fin 5) (i : Fin 6) : Bool :=
  (outVars m a).testBit i.val !=
  (List.finRange 6).foldl (fun acc k =>
    acc != ((outGates m a).testBit k.val &&
            (lefts m k).testBit i.val &&
            (rights m k).testBit i.val)) false

/-- Quadratic ANF coefficient of `x_{qPairs p}` in `(circuit m).outVal · a`. -/
private def circQuadBool (m : Fin 32) (a : Fin 5) (p : Fin 15) : Bool :=
  let i := (qPairs p).1.val
  let j := (qPairs p).2.val
  (List.finRange 6).foldl (fun acc k =>
    acc != ((outGates m a).testBit k.val &&
            (((lefts m k).testBit i && (rights m k).testBit j) !=
             ((lefts m k).testBit j && (rights m k).testBit i)))) false

/-- Target quadratic ANF coefficient of `Qmap x a + direction m a * Qmap x (pivot m)`. -/
private def targetQuadBool (m : Fin 32) (a : Fin 5) (p : Fin 15) : Bool :=
  qmapQuadMask a p != (m.val.testBit a.val && qmapQuadMask (pivot m) p)

private theorem qmap_eq_quad_sum (x : Fin 6 → F) (a : Fin 5) :
    Qmap x a = ∑ p : Fin 15, b2f (qmapQuadMask a p) * (x (qPairs p).1 * x (qPairs p).2) := by
  fin_cases a <;> simp [Qmap, Fin.sum_univ_succ, qmapQuadMask, qPairs, b2f] <;> ring

private theorem foldl_xor_b2f {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    b2f (l.foldl (fun acc k => xor acc (f k)) init) = b2f init + (l.map (fun k => b2f (f k))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, b2f_xor]
    ring

private theorem finRange_map_sum (f : Fin 6 → F) :
    ((List.finRange 6).map f).sum = ∑ k : Fin 6, f k := by
  simp [List.finRange, Fin.sum_univ_six, add_assoc]

private theorem mul_expand6 (l r x : Fin 6 → F) :
    (l 0 * x 0 + l 1 * x 1 + l 2 * x 2 + l 3 * x 3 + l 4 * x 4 + l 5 * x 5) *
    (r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3 + r 4 * x 4 + r 5 * x 5) =
    (l 0 * r 0 * x 0 + l 1 * r 1 * x 1 + l 2 * r 2 * x 2 +
      l 3 * r 3 * x 3 + l 4 * r 4 * x 4 + l 5 * r 5 * x 5) +
    ((l 0 * r 1 + l 1 * r 0) * (x 0 * x 1) +
     (l 0 * r 2 + l 2 * r 0) * (x 0 * x 2) +
     (l 0 * r 3 + l 3 * r 0) * (x 0 * x 3) +
     (l 0 * r 4 + l 4 * r 0) * (x 0 * x 4) +
     (l 0 * r 5 + l 5 * r 0) * (x 0 * x 5) +
     (l 1 * r 2 + l 2 * r 1) * (x 1 * x 2) +
     (l 1 * r 3 + l 3 * r 1) * (x 1 * x 3) +
     (l 1 * r 4 + l 4 * r 1) * (x 1 * x 4) +
     (l 1 * r 5 + l 5 * r 1) * (x 1 * x 5) +
     (l 2 * r 3 + l 3 * r 2) * (x 2 * x 3) +
     (l 2 * r 4 + l 4 * r 2) * (x 2 * x 4) +
     (l 2 * r 5 + l 5 * r 2) * (x 2 * x 5) +
     (l 3 * r 4 + l 4 * r 3) * (x 3 * x 4) +
     (l 3 * r 5 + l 5 * r 3) * (x 3 * x 5) +
     (l 4 * r 5 + l 5 * r 4) * (x 4 * x 5)) := by
  have hsq : ∀ i : Fin 6, x i * x i = x i := fun i => F_mul_self (x i)
  have h := show
    (l 0 * x 0 + l 1 * x 1 + l 2 * x 2 + l 3 * x 3 + l 4 * x 4 + l 5 * x 5) *
    (r 0 * x 0 + r 1 * x 1 + r 2 * x 2 + r 3 * x 3 + r 4 * x 4 + r 5 * x 5) =
    (l 0 * r 0 * (x 0 * x 0) + l 1 * r 1 * (x 1 * x 1) + l 2 * r 2 * (x 2 * x 2) +
      l 3 * r 3 * (x 3 * x 3) + l 4 * r 4 * (x 4 * x 4) + l 5 * r 5 * (x 5 * x 5)) +
    ((l 0 * r 1 + l 1 * r 0) * (x 0 * x 1) +
     (l 0 * r 2 + l 2 * r 0) * (x 0 * x 2) +
     (l 0 * r 3 + l 3 * r 0) * (x 0 * x 3) +
     (l 0 * r 4 + l 4 * r 0) * (x 0 * x 4) +
     (l 0 * r 5 + l 5 * r 0) * (x 0 * x 5) +
     (l 1 * r 2 + l 2 * r 1) * (x 1 * x 2) +
     (l 1 * r 3 + l 3 * r 1) * (x 1 * x 3) +
     (l 1 * r 4 + l 4 * r 1) * (x 1 * x 4) +
     (l 1 * r 5 + l 5 * r 1) * (x 1 * x 5) +
     (l 2 * r 3 + l 3 * r 2) * (x 2 * x 3) +
     (l 2 * r 4 + l 4 * r 2) * (x 2 * x 4) +
     (l 2 * r 5 + l 5 * r 2) * (x 2 * x 5) +
     (l 3 * r 4 + l 4 * r 3) * (x 3 * x 4) +
     (l 3 * r 5 + l 5 * r 3) * (x 3 * x 5) +
     (l 4 * r 5 + l 5 * r 4) * (x 4 * x 5)) by ring
  simpa only [hsq] using h

private theorem mask_mul_expand (L R : ℕ) (x : Fin 6 → F) :
    (∑ i : Fin 6, bitF L i.val * x i) * (∑ i : Fin 6, bitF R i.val * x i) =
      ∑ i : Fin 6, b2f (L.testBit i.val && R.testBit i.val) * x i +
      ∑ p : Fin 15, b2f (xor (L.testBit (qPairs p).1.val && R.testBit (qPairs p).2.val)
                              (L.testBit (qPairs p).2.val && R.testBit (qPairs p).1.val)) *
        (x (qPairs p).1 * x (qPairs p).2) := by
  have h1 := mul_expand6 (fun i => bitF L i.val) (fun i => bitF R i.val) x
  have hbit : ∀ i : Fin 6, bitF L i.val = b2f (L.testBit i.val) := fun _ => rfl
  have hbitR : ∀ i : Fin 6, bitF R i.val = b2f (R.testBit i.val) := fun _ => rfl
  rw [Fin.sum_univ_six, Fin.sum_univ_six, Fin.sum_univ_six]
  rw [show (∑ p : Fin 15, b2f (xor (L.testBit (qPairs p).1.val && R.testBit (qPairs p).2.val)
                              (L.testBit (qPairs p).2.val && R.testBit (qPairs p).1.val)) *
        (x (qPairs p).1 * x (qPairs p).2)) =
      (bitF L 0 * bitF R 1 + bitF L 1 * bitF R 0) * (x 0 * x 1) +
      (bitF L 0 * bitF R 2 + bitF L 2 * bitF R 0) * (x 0 * x 2) +
      (bitF L 0 * bitF R 3 + bitF L 3 * bitF R 0) * (x 0 * x 3) +
      (bitF L 0 * bitF R 4 + bitF L 4 * bitF R 0) * (x 0 * x 4) +
      (bitF L 0 * bitF R 5 + bitF L 5 * bitF R 0) * (x 0 * x 5) +
      (bitF L 1 * bitF R 2 + bitF L 2 * bitF R 1) * (x 1 * x 2) +
      (bitF L 1 * bitF R 3 + bitF L 3 * bitF R 1) * (x 1 * x 3) +
      (bitF L 1 * bitF R 4 + bitF L 4 * bitF R 1) * (x 1 * x 4) +
      (bitF L 1 * bitF R 5 + bitF L 5 * bitF R 1) * (x 1 * x 5) +
      (bitF L 2 * bitF R 3 + bitF L 3 * bitF R 2) * (x 2 * x 3) +
      (bitF L 2 * bitF R 4 + bitF L 4 * bitF R 2) * (x 2 * x 4) +
      (bitF L 2 * bitF R 5 + bitF L 5 * bitF R 2) * (x 2 * x 5) +
      (bitF L 3 * bitF R 4 + bitF L 4 * bitF R 3) * (x 3 * x 4) +
      (bitF L 3 * bitF R 5 + bitF L 5 * bitF R 3) * (x 3 * x 5) +
      (bitF L 4 * bitF R 5 + bitF L 5 * bitF R 4) * (x 4 * x 5) by
        simp [Fin.sum_univ_succ, qPairs, b2f_xor, b2f_and, ← hbit, ← hbitR]; ring]
  simp only [b2f_and, ← hbit, ← hbitR]
  have hv3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have hv5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4, hv5] at h1 ⊢
  exact h1

private theorem circuit_outVal_anf (m : Fin 32) (x : Fin 6 → F) (a : Fin 5) :
    (circuit m).outVal x a =
      ∑ i : Fin 6, b2f (circLinBool m a i) * x i +
      ∑ p : Fin 15, b2f (circQuadBool m a p) * (x (qPairs p).1 * x (qPairs p).2) := by
  rw [Circuit.outVal_of_isQuadratic (circuit m) (circuit_isQuadratic m)]
  simp only [circuit, zero_add]
  have hgates : ∑ r : Fin 6, bitF (outGates m a) r.val *
      ((∑ i : Fin 6, bitF (lefts m r) i.val * x i) * (∑ i : Fin 6, bitF (rights m r) i.val * x i)) =
      ∑ i : Fin 6, (∑ r : Fin 6, b2f ((outGates m a).testBit r.val &&
        (lefts m r).testBit i.val && (rights m r).testBit i.val)) * x i +
      ∑ p : Fin 15, (∑ r : Fin 6, b2f ((outGates m a).testBit r.val &&
        xor ((lefts m r).testBit (qPairs p).1.val && (rights m r).testBit (qPairs p).2.val)
            ((lefts m r).testBit (qPairs p).2.val && (rights m r).testBit (qPairs p).1.val))) *
        (x (qPairs p).1 * x (qPairs p).2) := by
    have hstep : ∀ r : Fin 6,
        bitF (outGates m a) r.val *
          ((∑ i : Fin 6, bitF (lefts m r) i.val * x i) * (∑ i : Fin 6, bitF (rights m r) i.val * x i)) =
        ∑ i : Fin 6, b2f ((outGates m a).testBit r.val &&
          (lefts m r).testBit i.val && (rights m r).testBit i.val) * x i +
        ∑ p : Fin 15, b2f ((outGates m a).testBit r.val &&
          xor ((lefts m r).testBit (qPairs p).1.val && (rights m r).testBit (qPairs p).2.val)
              ((lefts m r).testBit (qPairs p).2.val && (rights m r).testBit (qPairs p).1.val)) *
          (x (qPairs p).1 * x (qPairs p).2) := by
      intro r
      rw [mask_mul_expand, mul_add, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hba : ∀ (b1 b2 b3 : Bool), b2f b1 * (b2f (b2 && b3) * x i) = b2f (b1 && b2 && b3) * x i := by
          intro b1 b2 b3; rw [← mul_assoc]; congr 1; cases b1 <;> cases b2 <;> cases b3 <;> decide
        exact hba ((outGates m a).testBit r.val) ((lefts m r).testBit i.val) ((rights m r).testBit i.val)
      · refine Finset.sum_congr rfl fun p _ => ?_
        have hba : ∀ (b1 b2 : Bool) (y : F), b2f b1 * (b2f b2 * y) = b2f (b1 && b2) * y := by
          intro b1 b2 y; rw [← mul_assoc]; congr 1; cases b1 <;> cases b2 <;> decide
        exact hba ((outGates m a).testBit r.val) _ _
    trans ∑ r : Fin 6, (∑ i : Fin 6, b2f ((outGates m a).testBit r.val &&
          (lefts m r).testBit i.val && (rights m r).testBit i.val) * x i +
        ∑ p : Fin 15, b2f ((outGates m a).testBit r.val &&
          xor ((lefts m r).testBit (qPairs p).1.val && (rights m r).testBit (qPairs p).2.val)
              ((lefts m r).testBit (qPairs p).2.val && (rights m r).testBit (qPairs p).1.val)) *
          (x (qPairs p).1 * x (qPairs p).2))
    · exact Finset.sum_congr rfl fun r _ => hstep r
    rw [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul ..).symm
  change ∑ i : Fin 6, bitF (outVars m a) i.val * x i +
    ∑ r : Fin 6, bitF (outGates m a) r.val *
      ((∑ i : Fin 6, bitF (lefts m r) i.val * x i) * (∑ i : Fin 6, bitF (rights m r) i.val * x i)) = _
  rw [hgates, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul]
    refine congrArg (· * x i) ?_
    rw [circLinBool, Bool.bne_eq_xor, b2f_xor, foldl_xor_b2f, finRange_map_sum]
    have hz : b2f false = 0 := rfl
    rw [hz, zero_add]
    rfl
  · refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (· * (x (qPairs p).1 * x (qPairs p).2)) ?_
    rw [circQuadBool, foldl_xor_b2f, finRange_map_sum]
    have hz : b2f false = 0 := rfl
    rw [hz, zero_add]

private theorem circLinBool_eq_false :
    ∀ (m : Fin 32), m ≠ 0 → ∀ (a : Fin 5) (i : Fin 6), circLinBool m a i = false := by
  intro m hm
  fin_cases m
  · exact absurd rfl hm
  all_goals decide +kernel

private theorem circQuadBool_eq_target :
    ∀ (m : Fin 32), m ≠ 0 → ∀ (a : Fin 5) (p : Fin 15), circQuadBool m a p = targetQuadBool m a p := by
  intro m hm
  fin_cases m
  · exact absurd rfl hm
  all_goals decide +kernel

/-- Each circuit computes `Qmap` up to a multiple of its direction. -/
theorem circuit_outVal (m : Fin 32) (hm : m ≠ 0) (x : Fin 6 → F) (a : Fin 5) :
    (circuit m).outVal x a = Qmap x a + direction m a * Qmap x (pivot m) := by
  rw [circuit_outVal_anf]
  have hL : ∑ i : Fin 6, b2f (circLinBool m a i) * x i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [circLinBool_eq_false m hm a i]; simp [b2f]
  rw [hL, zero_add]
  rw [qmap_eq_quad_sum x a, qmap_eq_quad_sum x (pivot m), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [circQuadBool_eq_target m hm a p, targetQuadBool, Bool.bne_eq_xor, b2f_xor, b2f_and]
  dsimp only [direction, bitF, b2f]; ring

theorem direction_surjective (n : Fin 5 → F) : ∃ m : Fin 32, direction m = n := by
  revert n
  decide +kernel

/-- Up to a multiple of any nonzero direction `n`, six quadratic AND gates compute `Qmap`. -/
public theorem qmcLe_six_modulo_direction (n : Fin 5 → F) (hn : n ≠ 0) :
    ∃ e : (Fin 6 → F) → F, QMCLe (fun x a => Qmap x a + n a * e x) 6 := by
  obtain ⟨m, rfl⟩ := direction_surjective n
  have hm : m ≠ 0 := by
    rintro rfl
    exact hn (by decide)
  exact ⟨fun x => Qmap x (pivot m), circuit m, circuit_isQuadratic m, le_of_eq rfl,
    fun x a => circuit_outVal m hm x a⟩

end TruthMines.Results.MultiplicativeComplexity.OutputProjections
