module

public import TruthMines.Results.MetricVoting.Four.Quintic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign checks in four variables

The tail has mass v and contributes u*v to the second moment. At u = 0
and u = v/2 the inequalities are homogeneous quintics after clearing
denominators. Use the elementary cone splits verified in Four.Quintic.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

open Four

noncomputable def form (m l p x y z v u : ℝ) : ℝ :=
  let n := x+y+z+v
  let e := y+z+v
  let t := z+v
  let H := 2*n*e*t
  let A := (e^2+y^2+z^2+v*u)*t
  let B := n*(t^2+z^2+v*u)
  let C₀ := n*e*(v+u)
  let J := H*z + (x-z)*A + (y-z)*B
  m*n*(n*H-J) - l*(n^2-x^2-y^2-z^2-v*u)*H - p*n^2*(H-A-B-C₀)

private abbrev L : Tree Unit := .leaf ()
private abbrev F := @Tree.fork Unit
private abbrev T := @Tree.turn Unit
private abbrev S := @Tree.swap Unit

private def halfForm : Quintic :=
  ⟨
    2493000, 3263100, 1573780, 553340, 206580, 35640, -685350, -2212510, -1686730, -502770,
    -68160, 128730, 574190, 319250, 790, 665250, 647020, 99850, 137820, 38980, 0, -654300,
    -1506780, -1134170, -363840, -42990, 69630, 350800, 128000, -17030, 825720, 723160, 107400,
    196290, 54990, 0, 1028820, 1545340, 708090, 102430, 979020, 822650, 154960, 184410, 56250, 0,
    251880, 204680, 40240, 60360, 19250, 0, 0, 0, 0, 0⟩

private def halfTree : Tree Unit :=
  F (T (F (T (F (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (F (T (F (T (F (L) (L))) (L))) (F (T
  (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (S (T (F (T (F (L) (L))) (L))))))))) (T (T (F
  (L) (L))))))))) (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (T (F (L) (F (T (S (T (F
  (L) (L))))) (L)))))) (L))))) (T (F (T (F (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (F (T (F
  (T (F (L) (L))) (L))) (F (T (S (T (F (T (S (T (F (T (F (L) (L))) (T (S (T (F (L) (L))))))))) (T
  (S (T (F (T (F (L) (L))) (L))))))))) (T (T (F (T (S (T (F (L) (T (S (T (F (L) (L)))))))))
  (L))))))))) (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (T (F (L) (F (T (S (T (F (T (F
  (L) (L))) (L))))) (T (S (T (F (T (F (L) (L))) (L)))))))))) (L)))))

private theorem half_good : Quintic.Good halfForm :=
  Quintic.verify halfTree _ (by decide +kernel)

theorem half_sign {x y z v : ℝ} (hv : 0 ≤ v) (hz : v/2 ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ form 10495 10000 870 x y z v (v/2) := by
  have he : form 10495 10000 870 x y z v (v/2) =
      halfForm.eval (x-y) (y-z) (z-v/2) (v/2) := by
    simp only [form, Quintic.eval, halfForm]
    push_cast
    ring
  rw [he]
  exact half_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    (sub_nonneg.mpr hz) (by positivity)

private def diffuseForm : Quintic :=
  ⟨
    353, 1465, 829, 119, 5586, 5184, -91, -4595, -12693, -9657, -7428, -312, 3858, 13344, -4418,
    4996, 20980, 6680, 4864, 3192, 0, -222, -2886, -8328, -10674, -5010, -299, 2720, 2805, -7010,
    6592, 21116, 5220, 6460, 3952, 0, 1569, 10879, 18674, 9364, 7871, 23485, 13288, 5884, 4630, 0,
    2144, 6014, 3870, 1935, 1726, 0, 0, 0, 0, 0⟩

private def diffuseTree : Tree Unit :=
  F (T (F (T (F (T (F (T (S (T (F (T (F (L) (T (F (L) (T (F (L) (L))))))) (L))))) (T (F (T (F (T
  (F (L) (L))) (L))) (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (T (F (L) (L))))))))) (T (F
  (T (S (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L))))))))) (L))))) (F (T (F (T (F (T (S (T
  (F (L) (T (S (T (F (L) (F (L) (L)))))))))) (L))) (T (F (T (S (T (F (T (T (F (L) (L)))) (T (S (T
  (F (T (S (T (F (L) (L))))) (F (L) (L)))))))))) (T (F (T (S (T (F (L) (L))))) (L))))))) (T (T (F
  (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (L))))))))))))))) (L))))))))) (T (F (T
  (F (L) (T (F (L) (L))))) (L))))) (T (F (T (F (T (F (T (S (T (F (T (F (L) (T (F (L) (T (F (L) (T
  (F (L) (T (F (L) (T (F (L) (L))))))))))))) (L))))) (T (F (T (F (T (F (L) (F (T (F (L) (T (F (L)
  (L))))) (L)))) (L))) (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (T (F (L) (F (T (S (T (F
  (L) (L))))) (L)))))))))) (T (F (T (S (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T
  (F (L) (T (F (L) (L))))))))))))))) (L))))) (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (F (T
  (F (L) (T (F (L) (L))))) (L)))))))))) (L))) (T (F (T (S (T (F (T (T (F (L) (L)))) (T (S (T (F (T
  (S (T (F (L) (L))))) (F (L) (L)))))))))) (T (F (T (S (T (F (L) (L))))) (L))))))) (T (T (F (T (S
  (T (F (L) (T (S (T (F (L) (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (T (F (L)
  (L))))))))))))))))))))))) (L))))))))) (T (F (T (F (L) (T (F (L) (F (T (S (T (F (L) (T (S (T (F
  (L) (L))))))))) (L)))))) (L)))))

private theorem diffuse_good : Quintic.Good diffuseForm :=
  Quintic.verify diffuseTree _ (by decide +kernel)

theorem diffuse_sign {x y z v : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ form 1072 1000 209 x y z v 0 := by
  have he : form 1072 1000 209 x y z v 0 =
      diffuseForm.eval (x-y) (y-z) z v := by
    simp only [form, Quintic.eval, diffuseForm]
    push_cast
    ring
  rw [he]
  exact diffuse_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    hz hv

private def numericForm : Quintic :=
  ⟨
    22527076, 47797836, -141227428, -14873628, 962599296, 810974736, -64837544, -651119124,
    -908303220, 815306896, 692274384, -84620936, 692274384, 3246642628, 1579639004, 537906140,
    2771407952, 1788447660, 535162456, 535162456, 0, -43682310, -326931404, -492057750, -65415148,
    143393508, -40938626, 820577630, 2480722044, 1174151636, 805487368, 3351624560, 2101083040,
    802743684, 802743684, 0, 156317690, 1226642602, 2363176900, 1292851988, 868953070, 2940649824,
    1960433216, 712635380, 712635380, 0, 222527076, 667581228, 445054152, 222527076, 222527076, 0,
    0, 0, 0, 0⟩

private def numericTree : Tree Unit :=
  F (T (F (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (F (T (S (T (F (T (F (L) (L))) (L))))) (F
  (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (F (T (S (T (F (T (T (F (L) (T (S (T (F (L) (T (F
  (L) (L)))))))))) (T (S (T (F (T (S (T (F (T (F (L) (T (S (T (F (L) (L))))))) (L))))) (L)))))))))
  (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L)))))))))))))))
  (L))))) (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (F (L) (L)))))))))) (L))) (T (F (T (S (T
  (F (T (F (T (F (L) (L))) (L))) (T (S (T (F (T (S (T (F (L) (L))))) (F (L) (L)))))))))) (T (F (T
  (T (F (T (S (T (F (L) (L))))) (L)))) (L))))))) (T (T (F (T (S (T (F (L) (T (S (T (F (L) (T (F
  (L) (T (S (T (F (L) (L))))))))))))))) (L))))))))))) (T (T (F (T (S (T (F (L) (L))))) (L)))))))))
  (L))) (T (F (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (F (T (S (T (F (T (F (L) (L))) (L)))))
  (F (T (F (T (F (T (S (T (F (L) (L))))) (L))) (T (F (T (S (T (F (T (T (F (L) (T (S (T (F (L) (T
  (F (L) (T (F (L) (T (F (L) (L)))))))))))))) (T (S (T (F (T (S (T (F (T (F (L) (T (S (T (F (L)
  (L))))))) (L))))) (L))))))))) (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (T (F (L) (T (F (L) (L))))))))))))))))) (L))))) (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L)
  (F (T (F (T (T (F (T (S (T (F (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L)
  (L))))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T
  (S (T (F (L) (L))))))))))))))))) (L))))) (T (S (T (F (T (S (T (F (T (F (T (F (L) (T (F (L)
  (L))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (L)))
  (L))))))))))) (T (S (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (S (T (F (T (S (T (F (T (S
  (T (F (L) (L))))) (L))))) (T (F (T (F (L) (L))) (L))))))))))))))))))))) (T (S (T (F (T (S (T (F
  (L) (L))))) (L))))))))) (T (T (T (F (T (T (F (T (S (T (F (T (F (T (F (L) (T (F (L) (T (F (L) (T
  (F (L) (T (F (L) (L))))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T
  (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))))))) (L))))) (T (F (T (F (T (F
  (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L))))))))))) (L))) (T (S (T (F (T (S (T (F (T (S (T
  (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L)))))))))))))))))))))
  (L))))) (F (L) (T (T (F (T (S (T (F (L) (L))))) (L))))))))))))))))))) (T (S (T (F (T (F (T (S (T
  (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L)))))))))))))))))))))
  (L))) (T (S (T (F (T (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))))))))))) (L)))) (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))) (T (F
  (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L)))))))))))))))) (T (T (F (T (S (T (F (T (S (T (F
  (T (F (T (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (F (T (T (F (L) (L)))) (T (T (F (T (S (T
  (F (T (F (L) (T (F (L) (L))))) (L))))) (T (T (T (F (L) (T (T (F (T (S (T (F (T (F (L) (L)))
  (L))))) (L)))))))))))))))) (T (F (T (F (L) (T (F (L) (T (F (L) (T (F (L) (T (F (L) (L)))))))))))
  (L))))) (T (S (T (F (T (F (T (F (T (S (T (F (L) (L))))) (L))) (S (T (F (T (T (T (F (L) (L)))))
  (T (S (T (F (T (F (L) (L))) (L)))))))))) (T (F (T (F (L) (L))) (L))))))))))) (T (S (T (F (T (F
  (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (T (T (T (F (T (T (F (T (S
  (T (F (L) (L))))) (L)))) (L))))) (T (S (T (F (T (F (T (F (L) (L))) (L))) (T (S (T (F (T (S (T (F
  (T (S (T (F (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (S (T (F (T (F (T (F (T (S (T (F
  (T (T (F (L) (L)))) (T (S (T (F (T (S (T (F (T (F (T (F (L) (T (F (L) (L))))) (L))) (T (S (T (F
  (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (F (L) (L))) (L))))))))))) (T (F (T (T (F
  (L) (L)))) (T (T (F (L) (L)))))))))))))) (T (F (T (S (T (F (L) (L))))) (L))))) (T (F (T (S (T (F
  (L) (T (S (T (F (T (F (L) (L))) (L))))))))) (L))))) (T (S (T (F (T (S (T (F (T (S (T (F (T (S (T
  (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (S (T (F (T (S (T (F (T (T (F (L) (L)))) (T (S (T
  (F (T (S (T (F (T (F (L) (L))) (L))))) (F (T (F (T (S (T (F (L) (L))))) (L))) (T (S (T (F (T (T
  (F (L) (L)))) (L)))))))))))))) (S (T (F (L) (L)))))))))))) (T (F (T (F (L) (T (F (L) (L)))))
  (L))))))))))))))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (L))))))))) (T (F (S
  (T (F (T (S (T (F (T (S (T (F (T (F (L) (L))) (L))))) (T (S (T (F (T (F (L) (L))) (L)))))))))
  (L)))) (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))))))))))))))))))))))) (L))))) (T
  (T (F (T (F (T (T (F (L) (L)))) (T (T (F (T (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (S
  (T (F (T (F (L) (T (F (L) (L))))) (L)))))))))) (L)))))))) (T (F (T (F (L) (T (F (L) (T (F (L) (T
  (F (L) (T (F (L) (L))))))))))) (L))))) (F (F (L) (T (F (L) (T (F (L) (L)))))) (T (F (T (S (T (F
  (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L)))))))))))))))))
  (L))))) (T (T (F (T (F (L) (T (F (L) (T (F (L) (L))))))) (L)))))))) (T (F (T (F (L) (T (F (L) (T
  (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (F (S (T (F (T (S (T (F (T
  (S (T (F (T (F (L) (T (F (L) (L))))) (L))))) (T (S (T (F (T (F (L) (T (F (L) (L))))) (L)))))))))
  (T (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))) (T (F (T (S (T (F (T (T (F (T (S
  (T (F (L) (T (S (T (F (L) (L))))))))) (L)))) (T (S (T (F (T (S (T (F (T (F (T (F (L) (T (F (L)
  (L))))) (L))) (T (S (T (F (T (S (T (F (T (S (T (F (L) (L))))) (L))))) (T (S (T (F (T (S (T (F (T
  (F (L) (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (T (S (T (F (T (F (L) (L)))
  (L))))))))))))))))) (L))))))))) (T (F (T (S (T (F (L) (L))))) (L))))))))))))) (L))))))))))))))
  (T (F (T (F (T (F (T (S (T (F (L) (T (S (T (F (L) (T (F (L) (L))))))))))) (L))) (T (F (T (S (T
  (F (L) (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))))))) (L))))) (T (F (T (F
  (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))) (T (F (T (S (T (F (L) (T (S (T (F (L)
  (L))))))))) (L))))))))))))))))) (T (F (T (F (T (S (T (F (T (F (T (F (L) (L))) (L))) (T (S (T (F
  (T (S (T (F (L) (L))))) (L))))))))) (T (F (T (T (F (T (S (T (F (T (F (T (F (T (F (L) (L))) (L)))
  (T (S (T (F (T (S (T (F (T (S (T (F (L) (T (S (T (F (L) (L))))))))) (L))))) (L))))))) (T (S (T
  (F (T (S (T (F (L) (T (S (T (F (L) (T (S (T (F (L) (L))))))))))))) (L))))))))) (T (T (T (F (L)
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

private theorem numeric_good : Quintic.Good numericForm :=
  Quintic.verify numericTree _ (by decide +kernel)

theorem numeric_sign {x y z v : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ form 111263538 100000000 0 x y z v 0 := by
  have he : form 111263538 100000000 0 x y z v 0 =
      numericForm.eval (x-y) (y-z) z v := by
    simp only [form, Quintic.eval, numericForm]
    push_cast
    ring
  rw [he]
  exact numeric_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    hz hv

end TruthMines.MetricVoting.TwoLevel
