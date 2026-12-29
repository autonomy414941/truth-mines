module

public import TruthMines.Results.MetricVoting.Four.Quintic
import Mathlib.Tactic.Ring

/-!
# Two exact sign certificates

Set n=x+y+z+u, e=y+z+u and t=z+u. Clearing denominators by 2net gives the
quintic below. Its variables for subdivision are x−y, y−z, z−u and u.
The first inequality includes a penalty for a+b+c<1. The second gives
the stated numerical enclosure. T and S reorder coordinates, F bisects,
and L checks all coefficients.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Four

noncomputable def form (m l k x y z u : ℝ) : ℝ :=
  let n := x+y+z+u
  let e := y+z+u
  let t := z+u
  let H := 2*n*e*t
  let A := (e^2+y^2+z^2+u^2)*t
  let B := n*(t^2+z^2+u^2)
  let C₀ := 2*n*e*u
  let J := H*z + (x-z)*A + (y-z)*B
  m*n*(n*H-J) - l*(n^2-x^2-y^2-z^2-u^2)*H - k*n^2*(H-A-B-C₀)

private abbrev L : Tree Unit := .leaf ()
private abbrev F := @Tree.fork Unit
private abbrev T := @Tree.turn Unit
private abbrev S := @Tree.swap Unit

private def boundaryForm : Quintic :=
  ⟨
    4774656, 9835520, 8507888, 4755992, 1895712, 356832, -2282240, -7751584, -7779208, -3216816,
    -547392, 1091840, 3665440, 2545680, 253048, 3551200, 4609264, 1146920, 918944, 419472, 0,
    -1936896, -5484352, -5423120, -2308392, -362904, 737824, 2397408, 1403424, 74632, 4349792,
    5307680, 1296480, 1338416, 609208, 0, 4255248, 8400936, 5274368, 1068856, 5025864, 5925072,
    1638592, 1259120, 599560, 0, 1259472, 1449384, 409824, 409824, 199912, 0, 0, 0, 0, 0⟩

private def boundaryTree : Tree Unit :=
  T (T (T (F (T (S (T (S (F (L) (T (S (T (F (L) (L)))))))))) (T (F (T (S (F (L) (L)))) (L))))))

private theorem boundary_good : Quintic.Good boundaryForm :=
  Quintic.verify boundaryTree _ (by decide +kernel)

theorem boundary_sign {x y z u : ℝ} (hu : 0 ≤ u) (hz : u ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ form 104956 100000 5000 x y z u := by
  have he : form 104956 100000 5000 x y z u =
      boundaryForm.eval (x-y) (y-z) (z-u) u := by
    simp only [form, Quintic.eval, boundaryForm]
    push_cast
    ring
  rw [he]
  exact boundary_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (sub_nonneg.mpr hz) hu

private def numericForm : Quintic :=
  ⟨
    28554624, 47182080, 34314552, 25383468, 15364848, 3569328, -48408960, -122280336, -98957332,
    -31253264, -3671568, -272640, 29471760, 30667720, 5832692, 33914800, 48096056, 13470180,
    9189776, 4594888, 0, -28963584, -70029408, -59417480, -21278068, -2728116, 985296, 23987632,
    21942696, 4048028, 43501168, 57880720, 15965920, 13784664, 6892332, 0, 41353992, 84212244,
    54345472, 11288924, 50659956, 61552288, 17586368, 12991480, 6495740, 0, 12594888, 14694036,
    4198296, 4198296, 2099148, 0, 0, 0, 0, 0⟩

private def numericTree : Tree Unit :=
  T (T (T (F (T (S (T (S (F (L) (T (F (L) (T (F (S (T (F (L) (T (F (L) (L)))))) (T (S (T (F (T
  (F (L) (S (F (S (T (F (L) (L)))) (T (S (T (S (F (T (F (T (S (T (S (F (L) (T (F (L) (T (S (T (F
  (L) (T (F (L) (L)))))))))))))) (T (T (T (F (L) (S (F (L) (T (F (L) (L))))))))))) (T (F (T (S
  (T (S (F (L) (T (T (F (L) (L))))))))) (S (T (S (F (L) (L)))))))))))))))) (L)))))))))))))) (T
  (F (T (T (F (L) (T (S (T (F (S (T (F (L) (L)))) (T (S (T (F (T (T (S (F (L) (T (S (F (L)
  (L)))))))) (T (S (T (F (T (S (F (T (T (T (F (S (T (F (T (F (L) (S (F (L) (T (S (T (S (F (L)
  (L)))))))))) (L)))) (T (F (T (F (T (T (T (F (L) (T (F (L) (L))))))) (S (F (T (T (T (F (L) (T
  (F (L) (L))))))) (T (S (F (T (S (T (F (T (S (T (S (F (L) (T (F (L) (T (F (L) (T (F (L) (T (S
  (T (F (T (T (T (S (F (L) (L)))))) (T (S (T (F (T (S (F (L) (L)))) (L)))))))))))))))))))) (T (S
  (F (T (T (F (L) (T (F (T (F (T (F (T (S (F (L) (T (S (T (F (L) (L)))))))) (S (T (S (F (L) (T
  (S (T (F (L) (L))))))))))) (T (T (S (F (L) (L))))))) (T (S (T (F (T (S (T (S (F (T (S (T (S (F
  (L) (T (F (L) (T (S (F (F (T (T (T (S (F (T (S (F (L) (L)))) (L)))))) (T (S (T (F (T (S (F (L)
  (L)))) (L)))))) (T (S (T (F (T (S (F (L) (L)))) (L))))))))))))))) (T (T (T (F (L) (T (T (S (F
  (T (T (T (S (F (F (T (F (T (S (T (S (F (L) (T (S (T (F (L) (L)))))))))) (T (T (S (F (T (S (T
  (S (F (L) (L)))))) (L))))))) (S (T (F (L) (T (T (S (F (T (S (T (S (F (L) (L)))))) (L)))))))))
  (L)))))) (T (S (T (F (T (F (T (F (T (S (F (L) (T (S (T (F (L) (L)))))))) (S (T (S (F (L)
  (L))))))) (S (F (T (T (S (F (T (S (T (S (F (T (S (T (S (F (L) (L)))))) (L)))))) (L))))) (T (T
  (S (F (T (S (T (S (F (T (S (T (S (F (L) (L)))))) (L)))))) (L))))))))) (T (T (F (T (S (F (L) (T
  (S (T (F (L) (L)))))))) (S (T (S (F (L) (L))))))))))))))))))))))))) (T (T (T (F (T (S (T (S (F
  (L) (T (F (L) (L)))))))) (T (T (T (F (T (T (S (F (L) (L))))) (T (F (T (S (F (L) (L))))
  (L)))))))))))))))))))) (T (T (F (L) (T (S (T (F (L) (T (S (T (F (T (T (F (T (S (F (L) (L))))
  (L)))) (T (F (S (T (F (T (S (F (L) (L)))) (L)))) (T (F (T (S (T (S (F (T (S (T (S (F (L) (T (S
  (T (S (F (L) (L))))))))))) (T (T (F (L) (L))))))))) (S (T (S (F (L)
  (L))))))))))))))))))))))))))) (T (T (F (L) (T (F (L) (L))))))))))))) (S (T (F (L) (L))))))))))
  (L)))) (L)))))))))))))))) (T (S (F (T (T (F (S (T (S (F (L) (L))))) (T (S (F (L) (T (S (T (F
  (L) (L))))))))))) (T (S (T (F (T (T (F (L) (L)))) (T (S (T (F (T (F (T (S (T (S (F (L) (T (T
  (S (F (L) (T (S (T (S (F (L) (T (S (T (F (L) (T (F (L) (L))))))))))))))))))))) (T (S (F (L) (T
  (S (T (F (L) (T (S (T (S (F (L) (L))))))))))))))) (T (F (T (T (T (S (F (T (S (T (S (F (T (S (F
  (F (T (F (L) (S (F (L) (T (S (F (T (S (T (F (L) (T (S (T (S (F (F (L) (L)) (L))))))))))
  (L)))))))) (L)) (L)))) (L)))))) (L)))))) (T (T (T (F (L) (T (S (F (T (S (T (F (L) (T (S (F (T
  (S (T (F (L) (S (F (S (T (S (F (L) (L))))) (T (S (T (S (F (F (T (S (T (S (F (T (T (T (S (F (T
  (S (F (L) (L)))) (L)))))) (T (S (T (F (T (S (F (L) (L)))) (L)))))))))) (T (T (S (F (L)
  (L)))))) (T (T (S (F (L) (L)))))))))))))))) (L)))))))) (L))))))))))))))))))))))))))

private theorem numeric_good : Quintic.Good numericForm :=
  Quintic.verify numericTree _ (by decide +kernel)

theorem numeric_sign {x y z u : ℝ} (hu : 0 ≤ u) (hz : u ≤ z)
    (hy : z ≤ y) (hx : y ≤ x) : 0 ≤ form 1049574 1000000 0 x y z u := by
  have he : form 1049574 1000000 0 x y z u =
      numericForm.eval (x-y) (y-z) (z-u) u := by
    simp only [form, Quintic.eval, numericForm]
    push_cast
    ring
  rw [he]
  exact numeric_good _ _ _ _ (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (sub_nonneg.mpr hz) hu

end TruthMines.MetricVoting.Four
