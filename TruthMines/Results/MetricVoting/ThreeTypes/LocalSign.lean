module

public import TruthMines.Results.MetricVoting.TwoLevel.Signs
import Mathlib.Tactic.Ring

/-!
# Localizing the two-level weights

Subtract a positive multiple of a quadratic penalty from the cleared
polynomial at 2.11263537. The resulting quintic is nonnegative. The
subdivision refines that of TwoLevel.Signs near the maximum, and is
checked directly by the same kernel proof.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Four TwoLevel

noncomputable def penalty (x y z n : ℝ) : ℝ :=
  (1000000*x-210942*n)^2 + (1000000*y-201474*n)^2 +
    (1000000*z-120847*n)^2 - (200*n)^2

private abbrev L : Tree Unit := .leaf ()
private abbrev F := @Tree.fork Unit
private abbrev T := @Tree.turn Unit
private abbrev S := @Tree.swap Unit

private def polynomial : Quintic :=
  ⟨1853938370204, 4260657042448, -10058881868576, -15263954296, 76804147377540, 64353810791016,
    -5975810808572, -55608668506944, -78642113257160, 51059097818752, 35562938577540,
    -7143298936328, 64175752203256, 278248771585288, 117918890845704, 48209854404080,
    245875014654688, 153159745450608, 47523404161632, 47523404161632, 0, -3877002589388,
    -27739876404492, -43766901092252, -17529314686132, 2374712591016, -3039064346940,
    74474405728972, 206961982326108, 84943097450196, 72274532484896, 295967829497136,
    179187882212240, 71436594242448, 71436594242448, 0, 13810533410612, 108002950763672,
    205082411016732, 110889993663672, 76730928231836, 258016714706120, 170159432774284,
    62920394821224, 62920394821224, 0, 19541474370204, 58624423110612, 39082948740408,
    19541474370204, 19541474370204, 0, 0, 0, 0, 0⟩

private def partition : Tree Unit :=
  F (T (F (T (F (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (T (F (L) (L)))))) (T (F (T
  (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L))) (T (F (T (S (T (F (T (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))) (T (S (T
  (F (T (S (T (F (T (F (L) (T (S (T (F (L) (L))))))) (L))))) (T (T (T (F (L) (L))))))))))))) (T (F
  (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L))))))))))))))) (L)))))
  (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (F (L) (L)))))))))) (L))) (T (F (T (S (T (F (T (F
  (T (F (L) (L))) (L))) (T (S (T (F (T (S (T (F (L) (L))))) (F (L) (L)))))))))) (T (F (T (T (F (T
  (S (T (F (L) (L))))) (L)))) (L))))))) (T (T (F (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (S
  (T (F (L) (L))))))))))))))) (L))))))))))) (T (T (F (T (S (T (F (L) (L))))) (L))))))))) (L))) (T
  (F (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (F (T (S (T (F (T (F (L) (L))) (L))))) (F (T (F
  (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))) (T (F (T (S (T (F (T (T (F (L) (T (S (T
  (F (L) (T (F (L) (T (F (L) (T (F (L) (L)))))))))))))) (T (S (T (F (T (S (T (F (T (F (L) (T (S (T
  (F (L) (L))))))) (L))))) (T (T (T (F (L) (L))))))))))))) (T (F (T (S (T (F (T (S (T (F (L) (T (S
  (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L) (L))))))))))))))))) (L))))) (F (T (F (T (F (T (S
  (T (F (L) (T (S (T (F (L) (F (T (F (T (T (F (T (S (T (F (T (F (T (F (T (F (L) (T (F (L) (T (F
  (L) (T (F (L) (T (F (L) (L))))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F
  (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))) (L))))) (T (S (T (F (T (S (T (F (T (F (T
  (F (L) (T (F (L) (L))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T
  (F (L) (L))) (L))))))))))) (T (S (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (S (T (F (T (S
  (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (L))) (L))))))))))))))))))))) (T (S (T (F
  (T (S (T (F (L) (L))))) (L))))))))) (T (T (T (F (T (T (F (T (S (T (F (T (F (T (F (L) (T (F (L)
  (T (F (L) (T (F (L) (T (F (L) (L))))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S
  (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))))) (L))))) (T (F
  (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L))))))))))) (L))) (T (S (T (F (T (S (T
  (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))))))))))) (L))))) (F (L) (T (T (F (T (S (T (F (L) (L))))) (L))))))))))))))))))) (T
  (S (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))))))))))) (L))) (T (S (T (F (T (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F
  (L) (T (S (T (F (L) (L))))))))))))))))) (L)))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L))) (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L)))))))))))))))) (T (T (F
  (T (S (T (F (T (S (T (F (T (F (T (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (F (T (T (F (L) (T
  (F (L) (L)))))) (T (T (F (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (T (T (F (T (T (F
  (L) (L)))) (T (T (F (T (S (T (F (T (F (L) (L))) (L))))) (L)))))))))))))))) (T (F (T (F (L) (T (F
  (L) (T (F (L) (T (F (L) (T (F (L) (L))))))))))) (L))))) (T (S (T (F (T (F (T (F (T (S (T (F (L)
  (L))))) (L))) (S (T (F (T (T (T (F (L) (L))))) (T (S (T (F (T (F (L) (L))) (L)))))))))) (T (F (T
  (F (L) (L))) (L))))))))))) (T (S (T (F (T (F (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F
  (L) (T (S (T (F (T (T (T (F (T (T (F (T (S (T (F (L) (L))))) (L)))) (L))))) (T (S (T (F (T (F (T
  (F (L) (L))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (T (S (T (F (T (F (L) (T (F (F (L) (L))
  (L))))) (L))))) (T (S (T (F (T (F (T (F (T (S (T (F (T (T (F (L) (L)))) (T (S (T (F (T (S (T (F
  (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L)))))
  (T (F (T (F (L) (L))) (L))))))))))) (T (F (T (T (F (L) (L)))) (T (T (F (L) (L)))))))))))))) (T
  (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (S (T (F (L) (T (S (T (F (T (F (L) (L))) (L)))))))))
  (L))))) (T (S (T (F (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L)))))
  (T (S (T (F (T (S (T (F (T (T (F (L) (L)))) (T (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (F
  (T (F (L) (L))) (T (S (T (F (L) (L)))))))))))))) (S (T (F (L) (L)))))))))))) (T (F (T (F (L) (T
  (F (L) (L))))) (L))))))))))))))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L)))))
  (L))))))))) (T (F (S (T (F (T (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (S (T (F (T (F (L)
  (L))) (L))))))))) (L)))) (T (F (T (S (T (F (L) (T (S (T (F (L) (L)))))))))
  (L))))))))))))))))))))))))) (L))))) (T (T (F (T (F (T (T (F (L) (L)))) (T (T (F (T (S (T (F (T
  (F (L) (T (F (L) (L))))) (L))))) (T (S (T (F (T (F (L) (T (F (L) (L))))) (L)))))))))) (T (T (T
  (F (L) (L)))))))))))) (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (F (L)
  (L)))))))))))) (L))))) (F (F (L) (T (F (L) (T (F (L) (L)))))) (T (F (T (S (T (F (T (S (T (F (T
  (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))) (L))))) (T (T
  (F (T (F (L) (T (F (L) (T (F (L) (L))))))) (L)))))))) (T (F (T (F (L) (T (F (L) (T (F (T (S (T
  (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (F (S (T (F (T (S (T (F (T (S (T (F (T
  (F (L) (T (F (L) (L))))) (L))))) (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))))))) (T (T (F
  (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))) (T (F (T (S (T (F (T (T (F (T (S (T (F (L)
  (T (S (T (F (L) (L))))))))) (L)))) (T (S (T (F (T (S (T (F (T (F (T (F (L) (T (F (L) (L)))))
  (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (S (T (F (T (S (T (F (T (F (L)
  (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (S (T (F (T (F (L) (L))) (L)))))))))))))))))
  (L))))))))) (T (F (T (S (T (F (L) (L))))) (L))))))))))))) (L)))))))))))))) (T (F (T (F (T (F (T
  (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))) (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F
  (L) (T (S (T (F (L) (L))))))))))))))))) (L))))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L))) (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))))))))))))))) (T (F (T
  (F (T (S (T (F (T (F (T (F (L) (L))) (L))) (T (S (T (F (T (S (T (F (L) (L))))) (L))))))))) (T (F
  (T (T (F (T (S (T (F (T (F (T (F (T (F (L) (F (L) (L)))) (L))) (T (S (T (F (T (S (T (F (T (S (T
  (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))) (L))))) (L))))))) (T (S (T (F (T (S (T (F
  (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L))))))))))))))) (L))))))))) (T (T (T (F (L)
  (L)))))))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F
  (L) (L))))))))))))) (L))))))))) (L))) (T (F (T (S (T (F (T (F (T (F (L) (L))) (L))) (T (S (T (F
  (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))) (L))))))))) (F (L) (T (S (T (F
  (L) (T (S (T (F (L) (L)))))))))))))))))) (L))))) (L)))))))))) (L))) (T (F (T (S (T (F (T (F (T
  (F (L) (F (T (F (L) (L))) (L)))) (L))) (T (S (T (F (T (S (T (F (T (F (L) (T (S (T (F (L) (T (S
  (T (F (L) (L))))))))))) (L))))) (F (T (F (T (F (L) (T (F (L) (T (T (T (F (T (F (T (F (T (S (T (F
  (L) (L))))) (L))) (T (F (T (S (T (F (L) (L))))) (L))))) (L))))))))) (L))) (T (S (T (F (T (S (T
  (F (L) (L))))) (L)))))))))))))) (T (F (T (T (F (T (S (T (F (L) (L))))) (L)))) (T (F (T (F (L)
  (L))) (L))))))))) (T (T (F (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (T (S (T (F
  (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))))))))))))))))) (L))))))))))) (T (T (F (T (S
  (T (F (L) (L))))) (L))))))))) (L)))

private theorem positive : Quintic.Good polynomial :=
  Quintic.verify partition _ (by decide +kernel)

theorem local_sign {x y z v : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) :
    0 ≤ form 11126353700000 10000000000000 0 x y z v 0 -
      4*(x+y+z+v)*(y+z+v)*(z+v)*penalty x y z (x+y+z+v) := by
  have he : form 11126353700000 10000000000000 0 x y z v 0 -
      4*(x+y+z+v)*(y+z+v)*(z+v)*penalty x y z (x+y+z+v) =
      polynomial.eval (x-y) (y-z) z v := by
    simp only [form,penalty,Quintic.eval,polynomial]
    push_cast
    ring
  rw [he]
  exact positive _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) hz hv

end TruthMines.MetricVoting.ThreeTypes
