module

public import TruthMines.Results.JacobianConsecutive.Ratio


/-!
# A bound independent of all coefficients of the approximating polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

private theorem bin_step (P T V : LaurentPolyY K) (i : ℕ) (a : ℕ → K) :
    delta P T (i+1) (bin (i+1) a T V) =
      delta P T 1 V * bin i (fun j => a (j+1)) T V +
      V * delta P T i (bin i (fun j => a (j+1)) T V) := by
  rw [bin,delta_add,delta_base,laurentBracket_C_right,zero_mul,zero_add,
    Nat.add_comm i 1,delta_mul]

variable {r s d b : ℤ} {P Q T V : LaurentPolyY K} {c : K} {m : ℕ}

theorem delta_bin_bound (ht : Bound r s b T) (hv : Bound r s (b+d) V)
    (hd : 0 ≤ d) (h : Bound r s (b-s) (delta P T 1 V)) (n : ℕ) (a : ℕ → K) :
    Bound r s (b-s+((n:ℤ)-1)*(b+d)) (delta P T n (bin n a T V)) := by
  induction n generalizing a with
  | zero =>
    rw [bin,delta,Nat.cast_zero,Nat.cast_zero,C_zero,laurentBracket_C_right,mul_zero,zero_mul,zero_mul,
      sub_zero]
    exact bound_zero _ _ _
  | succ n ih =>
    rw [bin_step]
    apply Bound.add
    · exact (h.mul (bin_bound ht hv hd n _)).weaken (by push_cast; linarith)
    exact (hv.mul (ih _)).weaken (by push_cast; linarith)

theorem numerator_bound (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 ≤ d) (hj : laurentBracket P Q = C c) (a : ℕ → K) :
    Bound r s (2*((m+1)*(m*d-s)))
      ((pderivY P)^(m+1) * laurentBracket P (num m a P Q) -
        num m a P Q * laurentBracket P ((pderivY P)^(m+1))) := by
  let t := m*d-s
  have ht : Bound r s t (pderivY P) := dy_limit hp
  have hv : Bound r s (t+d) (pderivY Q) := (dy_limit hq).weaken (by unfold t; linarith)
  have hw : Bound r s (t-s) (delta P (pderivY P) 1 (pderivY Q)) := by
    rw [ratio_eq hj]
    exact limit_neg ((dy_limit ht).scale _)
  have he := delta_bin_bound ht hv hd hw (m+1) a
  have hb : Bound r s ((m+2)*t) (delta P (pderivY P) (m+1) (num m a P Q)) := by
    rw [num,delta_add,delta_sub,delta_base,hj,delta_ratio]
    apply Bound.add
    · apply Bound.sub
      · exact ((ht.pow (m+1+1)).scale c).weaken (by push_cast; linarith)
      exact ((hp.mul hw).mul (ht.pow m)).weaken (by unfold t; linarith)
    exact he.weaken (by push_cast; unfold t; linarith)
  rw [delta_full]
  exact ((ht.pow m).mul hb).weaken (by unfold t; linarith)

theorem numerator_top (hp : Bound r s (m*d) P) (hq : Bound r s ((m+1)*d) Q)
    (hd : 0 ≤ d) (he : r+s ≤ m*d) (hj : laurentBracket P Q = C c) (a : ℕ → K)
    {h : ℤ} (hh : 0 < h)
    (hn : Bound r s ((m+1)*(m*d-s)+h) (num m a P Q)) :
    let D := (pderivY P)^(m+1)
    let N := num m a P Q
    let p := face r s (m*d) P
    let f := face r s ((m+1)*(m*d-s)+h) N
    let g := face r s ((m+1)*(m*d-s)) D
    Polynomial.C ((m*d:ℤ):K) * p * (g*f.derivative-f*g.derivative) =
      Polynomial.C (h:K) * p.derivative * f * g := by
  intro D N p f g
  let w := (m+1)*(m*d-s)
  have ht : Bound r s w D := by
    unfold w D
    rw [← Nat.cast_succ]
    exact (dy_limit hp).pow _
  have hb := numerator_bound hp hq hd hj a
  have hx := hb.face_zero (show 2*((m+1)*(m*d-s)) < w+(m*d+(w+h)-(r+s)) by
    unfold w; omega)
  have h₂ := hn.face_mul (hp.bracket ht)
  rw [show (m+1)*(m*d-s)+h+(m*d+w-(r+s)) = w+(m*d+(w+h)-(r+s)) by unfold w; ring] at h₂
  rw [face_sub,h₂,ht.face_mul (hp.bracket hn)] at hx
  have h₃ := hp.face_bracket hn
  have h₄ := hp.face_bracket ht
  dsimp only [p,f,g,D,N,w] at *
  simp only [Int.cast_add,map_add] at h₃
  linear_combination Polynomial.C (r:K)*hx -
    face r s ((m+1)*(m*d-s)) ((pderivY P)^(m+1)) * h₃ +
    face r s ((m+1)*(m*d-s)+h) (num m a P Q) * h₄

end
end TruthMines.JacobianConsecutive
