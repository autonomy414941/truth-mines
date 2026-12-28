module

public import TruthMines.Results.SquarefulTriples.Frame

/-!
# Gram determinants of the two diagonal pairings
-/

@[expose] public section

namespace SquarefulTriples

def gram (a b c d e g : ℤ) := a*d*g + 2*b*c*e - a*e^2 - d*c^2 - g*b^2

namespace Form

variable (f : Form) (p q r : Coord)

def minor (p q : Coord) := f.eu p p * f.eu q q - f.eu p q ^ 2

def mixed (p q r : Coord) := f.eu p p * f.eu q r - f.eu p q * f.eu p r

set_option maxHeartbeats 1500000 in
lemma det_eu :
    gram (f.eu p p) (f.eu p q) (f.eu p r) (f.eu q q) (f.eu q r) (f.eu r r) =
      f.index * p.vol q r ^ 2 := by
  unfold gram eu index Coord.vol
  ring

set_option maxHeartbeats 1500000 in
lemma det_signed :
    gram (f.pairing p p) (f.pairing p q) (f.pairing p r)
        (f.pairing q q) (f.pairing q r) (f.pairing r r) =
      -f.index * p.vol q r ^ 2 := by
  unfold gram pairing index Coord.vol
  ring

lemma minor_move (k : ℤ) :
    f.minor p (r.lin q 1 k) =
      f.minor p r + 2*k*f.mixed p q r + k^2*f.minor p q := by
  unfold minor mixed
  rw [eu_quad,eu_lin,f.eu_symm r q]
  ring

lemma minor_det :
    f.minor p q * f.minor p r - f.mixed p q r ^ 2 =
      f.eu p p * (f.index * p.vol q r ^ 2) := by
  rw [← det_eu]
  unfold gram minor mixed
  ring

end Form

namespace Ternary.Frame

variable {f : Form} {L : Ternary f} {p q r : Coord} (h : L.Frame p q r)

include h

lemma signed :
    gram (f.pairing p p) (f.pairing p q) (f.pairing p r)
        (f.pairing q q) (f.pairing q r) (f.pairing r r) = -f.index^3 := by
  rw [f.det_signed,h.det]
  ring

lemma euclidean :
    f.minor p q * f.minor p r - f.mixed p q r ^ 2 =
      f.eu p p * f.index ^ 3 := by
  rw [f.minor_det,h.det]
  ring

end Ternary.Frame
end SquarefulTriples
