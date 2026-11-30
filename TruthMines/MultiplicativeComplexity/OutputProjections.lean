import TruthMines.MultiplicativeComplexity.Basic

/-!
# Output projections of Obuchi's map

Obuchi's map `Qmap` needs six AND gates in general and seven in a quadratic circuit. Here the five
outputs are only required up to a multiple of a fixed nonzero direction `n`. Six quadratic gates
then suffice for every `n`, so the gap of six against seven needs all five outputs.

The tables hold one six-gate quadratic circuit for each of the 31 directions.
`experiments/output-projections/search.py --lean` prints them.
-/

namespace TruthMines.MultiplicativeComplexity.OutputProjections

open SixVsSeven

/-- Bit `i` of `n` as an element of `𝔽₂`. -/
def bit (n i : ℕ) : F := if n.testBit i then 1 else 0

/-- The direction with bit mask `m`. -/
def direction (m : Fin 32) : Fin 5 → F := fun a => bit m.val a.val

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
  left := fun k => ⟨0, fun i => bit (lefts m k) i.val, 0⟩
  right := fun k => ⟨0, fun i => bit (rights m k) i.val, 0⟩
  out := fun a => ⟨0, fun i => bit (outVars m a) i.val, fun k => bit (outGates m a) k.val⟩

theorem circuit_isQuadratic (m : Fin 32) : (circuit m).IsQuadratic :=
  fun _ _ => ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- Each circuit computes `Qmap` up to a multiple of its direction. -/
theorem circuit_outVal (m : Fin 32) (hm : m ≠ 0) (x : Fin 6 → F) (a : Fin 5) :
    (circuit m).outVal x a = Qmap x a + direction m a * Qmap x (pivot m) := by
  rw [outVal_eq_seq]
  revert hm x a
  fin_cases m <;> decide +kernel

theorem direction_surjective (n : Fin 5 → F) : ∃ m : Fin 32, direction m = n := by
  revert n
  decide +kernel

/-- Up to a multiple of any nonzero direction `n`, six quadratic AND gates compute `Qmap`. -/
theorem qmcLe_six_modulo_direction (n : Fin 5 → F) (hn : n ≠ 0) :
    ∃ e : (Fin 6 → F) → F, QMCLe (fun x a => Qmap x a + n a * e x) 6 := by
  obtain ⟨m, rfl⟩ := direction_surjective n
  have hm : m ≠ 0 := by
    rintro rfl
    exact hn (by decide)
  exact ⟨fun x => Qmap x (pivot m), circuit m, circuit_isQuadratic m, le_of_eq rfl,
    fun x a => circuit_outVal m hm x a⟩

end TruthMines.MultiplicativeComplexity.OutputProjections
