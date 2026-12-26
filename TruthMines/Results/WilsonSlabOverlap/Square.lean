module

public import TruthMines.Results.WilsonSlabOverlap.Chords

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion
variable {n : ℕ}

def face (x : Site n) (a c : Fin 4) (h : a < c) : Face n := ⟨(x,a,c),h⟩

def pathTwo (U : Field n) (x : Site n) (a c : Fin 4) :=
  U (x,a) * U (shiftSite x a,c)

def square (U : Field n) (x : Site n) (a c : Fin 4) :=
  pathTwo U x a c * (pathTwo U x c a)⁻¹

theorem square_face (U : Field n) (x : Site n) {a c : Fin 4} (h : a < c) :
    square U x a c = plaquetteHolonomy U (face x a c h) := by
  simp [square,pathTwo,plaquetteHolonomy,face,mul_assoc]

theorem square_refresh (U W : Field n) (x : Site n) {a c : Fin 4}
    (ha : 0 < a) (hc : 0 < c) :
    square (refresh U W) x a c = square U x a c := by
  simp only [square,pathTwo,refresh_spatial _ _ _ ha,refresh_spatial _ _ _ hc]

/-- The two vertical faces on one of the paths to the opposite corner. -/
def stair (U : Field n) (x : Site n) (a c : Fin 4) :=
  ribbon U x a * wrap (U (upper x a)) (ribbon U (shiftSite x a) c)

def stairSum (U : Field n) (x : Site n) (a c : Fin 4) :=
  imag (ribbon U x a) + rot (U (upper x a)) (imag (ribbon U (shiftSite x a) c))

theorem stair_eq (U : Field n) (x : Site n) (a c : Fin 4) :
    stair U x a c = (timeLink U x)⁻¹ * pathTwo U x a c *
    timeLink U (shiftSite (shiftSite x a) c) * (pathTwo U (shiftSite x 0) a c)⁻¹ := by
  unfold stair ribbon wrap pathTwo upper
  rw [shiftSite_comm x a 0]
  group

/-- Both paths end at exactly the same upper corner. -/
theorem stair_square (U : Field n) (x : Site n) (a c : Fin 4) :
    stair U x a c * square U (shiftSite x 0) a c =
      wrap (timeLink U x)⁻¹ (square U x a c) * stair U x c a := by
  rw [stair_eq,stair_eq,shiftSite_comm x c a]
  unfold wrap square
  group

theorem stair_bounds (U : Field n) (x : Site n) (a c : Fin 4) {r : ℝ}
    (h : chord (ribbon U x a) 1 ≤ r)
    (h' : chord (ribbon U (shiftSite x a) c) 1 ≤ r) :
    chord (stair U x a c) 1 ≤ 2*r ∧ ‖imag (stair U x a c) - stairSum U x a c‖ ≤ r^2 := by
  let g := ribbon U x a
  let k := wrap (U (upper x a)) (ribbon U (shiftSite x a) c)
  have hk : chord k 1 ≤ r := by unfold k; rwa [chord_wrap]
  constructor
  · exact (chord_product g k).trans ((add_le_add h hk).trans_eq (by ring))
  · have he : stairSum U x a c = imag g + imag k := by rw [stairSum]; unfold k; rw [imag_wrap]
    rw [he,sq]
    exact (imag_product g k).trans (mul_le_mul h hk (chord_nonneg _ _)
      ((chord_nonneg _ _).trans h))

end TruthMines.Results.WilsonSlabOverlap
