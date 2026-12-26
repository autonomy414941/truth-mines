module

public import TruthMines.Results.GeometricFractions.QuadraticPart

/-!
# The affine section after a digit change

After subtracting its value at zero, a fractional linear term becomes
a multiple of X / (1 + sX), with s = t / (1 + t). The resulting form
has particularly simple first and second partial derivatives.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Field K] [Fintype I] {o : Orbit I K}
    {n : ℕ} {P Q : Form I K} {d : I → ℕ} {i : I}

def slope (t : K) := t / (1+t)

def chart (t v : K) := (Frame.step t).high v / (Frame.step t).low v

theorem chart_sub (t v : K) (h : 1+t ≠ 0) (hv : (Frame.step t).low v ≠ 0) :
    chart t v - chart t 0 = v / ((1+t)*(Frame.step t).low v) := by
  simp only [chart,Frame.high,Frame.low,Frame.step,mul_zero,add_zero] at *
  field_simp
  ring

theorem low_normal (t v : K) (h : 1+t ≠ 0) :
    (Frame.step t).low v = (1+t)*(1 + slope t * v) := by
  unfold Frame.low Frame.step slope
  dsimp
  field_simp

def residual (d : I → ℕ) (i j : I) := d j - if j = i then 1 else 0

def others (d : I → ℕ) (s : I → K) (i : I) : MvPolynomial I K :=
  ∏ j, (1 + C (s j) * X j) ^ residual d i j

def shape (d : I → ℕ) (s c : I → K) : MvPolynomial I K :=
  ∑ i, C (c i) * (X i * others d s i)

def volume (t : I → K) (d : I → ℕ) := ∏ j, (1+t j) ^ d j

theorem volume_ne (o : Orbit I K) (n : ℕ) (d : I → ℕ) : volume (o.t n) d ≠ 0 :=
  prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (o.unit n j)

def chartTip (t : I → K) (d : I → ℕ) (P : Form I K) (i : I) :=
  volume t d * tip P i / (1+t i)^2

theorem eval_transfer (hp : Holds (o.y n) d P) (v : I → K)
    (hv : ∀ i, (Frame.step (o.t n i)).low (v i) ≠ 0) :
    eval v (start (o.transfer n 0 d P)) =
      (∏ i, (Frame.step (o.t n i)).low (v i) ^ d i) *
        ((P.coeff 0).coeff 1 + ∑ i, tip P i * chart (o.t n i) (v i)) := by
  let f := Polynomial.evalRingHom (0 : K)
  let w i := chart (o.t n i) (v i)
  have he (j : I) : (o.A n j).map f = Frame.step (o.t n j) := by
    simp [Orbit.A,f]
  have hw (j : I) : ((o.A n j).map f).low (v j) * w j = ((o.A n j).map f).high (v j) := by
    rw [he]
    exact mul_div_cancel₀ _ (hv j)
  have hh := eval_pull f (o.A n) v w hw (pieces_box (o.pos n) 0 true hp.2.2)
  have heval (x : I → K) (B : Form I K) : eval₂Hom f x B = eval x (start B) := (eval_map f x B).symm
  rw [heval,heval] at hh
  change eval v (start (o.transfer n 0 d P)) =
    (∏ j, ((o.A n j).map f).low (v j) ^ d j) * eval w (start (pieces (o.q n) 0 true P)) at hh
  simpa only [he,initial_affine (o.pos n),map_add,map_sum,map_mul,eval_C,eval_X] using hh

end TruthMines.GeometricFractions
