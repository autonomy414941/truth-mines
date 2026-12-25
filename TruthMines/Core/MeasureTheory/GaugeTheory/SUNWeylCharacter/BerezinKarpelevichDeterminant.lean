/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.BerezinKarpelevich
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TruthMines.Core.InformationTheory.Quantum.SchmidtDecomposition

/-! # The classical Berezin–Karpelevich determinant

The normalized modified-Bessel kernel is entire in its squared
argument and uses neither square-root choices nor division by
spectral variables. Infinite Cauchy–Binet converts the genuine
double-unitary Schur series to a determinant; the identity therefore
holds also at zero and repeated eigenvalues. On real squared
spectral pairs the kernel reduces directly to the usual modified
Bessel determinant.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix
open SUNWeylIntegration SU2WilsonBessel SUNWilsonCharacter
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ} [NeZero N]

/-- The normalized modified-Bessel kernel, equal to the entire power
series I_d(2√z)/(√z)^d without any square-root or zero-division choice. -/
def rectangularBesselKernel (d : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ,z^k/((k.factorial:ℂ)*((k+d).factorial:ℂ))

theorem summable_rectangularBesselKernel_norm (d : ℕ) (z : ℂ) :
    Summable (fun k : ℕ => ‖z^k/((k.factorial:ℂ)*((k+d).factorial:ℂ))‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (Real.summable_pow_div_factorial ‖z‖)
  intro k
  rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,← div_div]
  apply div_le_self (by positivity)
  exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k+d))

theorem hasSum_rectangularBesselKernel (d : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => z^k/((k.factorial:ℂ)*((k+d).factorial:ℂ)))
      (rectangularBesselKernel d z) :=
  (summable_rectangularBesselKernel_norm d z).of_norm.hasSum

omit [NeZero N] in
private theorem det_rectangularBessel_series (d : ℕ) (t : ℂ) (x y : Fin N → ℂ) :
    HasSum (fun s : SchurPartition N =>
      MvPolynomial.eval x (polynomialAlternant s.val) *
      MvPolynomial.eval y (polynomialAlternant s.val) *
        (t^(∑ i, (s.val i+descentExponents i)) /
          ((∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) *
           (∏ i : Fin N, ((schurExponent s i+d).factorial:ℂ)))))
      (Matrix.of fun i j : Fin N => rectangularBesselKernel d (t*x i*y j)).det := by
  let e := schurToStrictAntiEquiv N
  let u (i : Fin N) (r : ℕ) := x i^r
  let v (j : Fin N) (r : ℕ) := (t*y j)^r / ((r.factorial:ℂ)*((r+d).factorial:ℂ))
  have hterm (i j : Fin N) (r : ℕ) : u i r * v j r =
      (t*x i*y j)^r/((r.factorial:ℂ)*((r+d).factorial:ℂ)) := by
    simp only [u,v,mul_pow]
    ring
  have hs (i j : Fin N) : Summable (fun r => ‖u i r*v j r‖) := by
    simp_rw [hterm]
    exact summable_rectangularBesselKernel_norm d _
  have hb := (TruthMines.Core.LinearAlgebra.infinite_cauchy_binet u v hs).1
  have hm : (Matrix.of fun i j : Fin N => ∑' r,u i r*v j r) =
      Matrix.of fun i j : Fin N => rectangularBesselKernel d (t*x i*y j) := by
    ext i j : 1
    change (∑' r,u i r*v j r)=rectangularBesselKernel d (t*x i*y j)
    simp_rw [hterm,rectangularBesselKernel]
  rw [hm] at hb
  have hh := e.hasSum_iff.mpr hb
  have he (s : SchurPartition N) :
      (Matrix.of fun i j : Fin N => u i ((e s).val j)).det *
        (Matrix.of fun i j : Fin N => v i ((e s).val j)).det =
      MvPolynomial.eval x (polynomialAlternant s.val) *
      MvPolynomial.eval y (polynomialAlternant s.val) *
        (t^(∑ i,(s.val i+descentExponents i)) /
          ((∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) *
           (∏ i : Fin N, ((schurExponent s i+d).factorial:ℂ)))) := by
    let k (i : Fin N) := s.val i+descentExponents i
    change (Matrix.of fun i j : Fin N => x i^k j).det *
      (Matrix.of fun i j : Fin N => (t*y i)^k j / (((k j).factorial:ℂ)*((k j+d).factorial:ℂ))).det = _
    have hv : (Matrix.of fun i j : Fin N => (t*y i)^k j / (((k j).factorial:ℂ)*((k j+d).factorial:ℂ))) =
        (Matrix.of fun i j : Fin N => y i^k j) *
          diagonal (fun i => t^k i / (((k i).factorial:ℂ)*((k i+d).factorial:ℂ))) := by
      ext i j
      rw [Matrix.mul_diagonal]
      simp only [Matrix.of_apply,mul_pow]
      ring
    rw [hv,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_div_distrib,
      Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      schur_degree_factorials s,schur_degree_factorials_shift s d]
    rw [← eval_polynomialAlternant_eq_det, ← eval_polynomialAlternant_eq_det]
    ring
  simpa only [Function.comp_def,he] using hh

/-- Full rectangular Berezin–Karpelevich determinant for the genuine
four complex sources, all complex couplings, all characteristic roots,
and every rank difference. In particular repeated or zero roots
require no limiting prescription on the Schur-series side. -/
theorem berezinKarpelevich_determinant (d : ℕ) (τ : ℂ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) (x y : Fin N → ℂ)
    (hx : (Aᴴ*C).charpoly=(diagonal x).charpoly)
    (hy : (Dᴴ*B).charpoly=(diagonal y).charpoly) :
    (τ^2)^(N*(N-1)/2) * (Matrix.vandermonde x).det * (Matrix.vandermonde y).det *
      berezinKarpelevich d τ A B C D =
        ((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
          (Matrix.of fun i j : Fin N => rectangularBesselKernel d (τ^2*x i*y j)).det := by
  let Δx := MvPolynomial.eval x (polynomialAlternant (0:Fin N → ℕ))
  let Δy := MvPolynomial.eval y (polynomialAlternant (0:Fin N → ℕ))
  let K := (∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))
  have ha := ((hasSum_berezinKarpelevich d τ A B C D).1).mul_left
    ((τ^2)^(N*(N-1)/2)*Δx*Δy)
  have hb := (det_rectangularBessel_series d (τ^2) x y).mul_left K
  have he (s : SchurPartition N) :
      ((τ^2)^(N*(N-1)/2)*Δx*Δy) * berezinKarpelevichTerm d τ (Aᴴ*C) (Dᴴ*B) s =
      K * (MvPolynomial.eval x (polynomialAlternant s.val) *
        MvPolynomial.eval y (polynomialAlternant s.val) *
        ((τ^2)^(∑ i,(s.val i+descentExponents i)) /
          ((∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) *
           (∏ i : Fin N, ((schurExponent s i+d).factorial:ℂ))))) := by
    have hxs := congrArg (MvPolynomial.eval x) (schurPolynomial_bialternant s)
    have hys := congrArg (MvPolynomial.eval y) (schurPolynomial_bialternant s)
    rw [map_mul] at hxs hys
    rw [berezinKarpelevichTerm,
      matrixSchur_eq_eval_of_charpoly (NeZero.pos N) s hx,
      matrixSchur_eq_eval_of_charpoly (NeZero.pos N) s hy,
      hxs,hys,Finset.sum_add_distrib,sum_descent,pow_add]
    dsimp [Δx,Δy,K]
    ring
  simp_rw [he] at ha
  have h := ha.unique hb
  have hd := eval_polynomialAlternant_zero_mul_self x y
  change Δx*Δy=(Matrix.vandermonde x).det*(Matrix.vandermonde y).det at hd
  simpa only [mul_assoc,hd,K] using h

/-- Exact quotient at every regular complex spectral pair. -/
theorem berezinKarpelevich_determinant_div (d : ℕ) (τ : ℂ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) (x y : Fin N → ℂ)
    (hx : (Aᴴ*C).charpoly=(diagonal x).charpoly)
    (hy : (Dᴴ*B).charpoly=(diagonal y).charpoly)
    (h : (τ^2)^(N*(N-1)/2)*(Matrix.vandermonde x).det*(Matrix.vandermonde y).det≠0) :
    berezinKarpelevich d τ A B C D =
        (((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
          (Matrix.of fun i j : Fin N => rectangularBesselKernel d (τ^2*x i*y j)).det) /
        ((τ^2)^(N*(N-1)/2)*(Matrix.vandermonde x).det*(Matrix.vandermonde y).det) := by
  apply (eq_div_iff h).2
  rw [mul_comm]
  exact berezinKarpelevich_determinant d τ A B C D x y hx hy

/-- Agreement with the already existing genuine angular-integral
modified Bessel function, including at the zero argument. -/
theorem rectangularBesselKernel_eq_modifiedBesselI (d : ℕ) (r : ℝ) :
    (r:ℂ)^d*rectangularBesselKernel d ((r:ℂ)^2) = (modifiedBesselI d (2*r):ℂ) := by
  have h := Complex.ofRealCLM.hasSum (hasSum_modifiedBesselI_taylor (2*r) d).1
  have h' := (hasSum_rectangularBesselKernel d ((r:ℂ)^2)).mul_left ((r:ℂ)^d)
  have he (k : ℕ) :
      (r:ℂ)^d*((r:ℂ)^2)^k/((k.factorial:ℂ)*((k+d).factorial:ℂ)) =
        (((2*r/2)^(d+2*k)/((k.factorial:ℝ)*((d+k).factorial:ℝ))):ℝ) := by
    push_cast
    rw [show (2*(r:ℂ)/2)=(r:ℂ) by ring, Nat.add_comm d k,pow_add,pow_mul]
  have hc : (fun k : ℕ => (r:ℂ)^d*(((r:ℂ)^2)^k/((k.factorial:ℂ)*((k+d).factorial:ℂ)))) =
      (fun k : ℕ => (↑(((2*r/2)^(d+2*k))/((k.factorial:ℝ)*((d+k).factorial:ℝ))):ℂ)) := by
    funext k
    rw [← he]
    ring
  rw [hc] at h'
  exact h'.unique h

/-- The conventional modified-Bessel determinant numerator at real
square-root spectral data and real coupling. The identity remains
valid even when any root or Vandermonde vanishes. -/
theorem berezinKarpelevich_bessel (d : ℕ) (τ : ℝ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) (x y : Fin N → ℝ)
    (hx : (Aᴴ*C).charpoly=(diagonal fun i => (x i:ℂ)^2).charpoly)
    (hy : (Dᴴ*B).charpoly=(diagonal fun i => (y i:ℂ)^2).charpoly) :
    ((τ:ℂ)^2)^(N*(N-1)/2) * (∏ i : Fin N,((τ:ℂ)*(x i:ℂ))^d) *
      (∏ i : Fin N,(y i:ℂ)^d) *
      (Matrix.vandermonde (fun i => (x i:ℂ)^2)).det *
      (Matrix.vandermonde (fun i => (y i:ℂ)^2)).det *
      berezinKarpelevich d (τ:ℂ) A B C D =
        ((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
          (Matrix.of fun i j : Fin N => (modifiedBesselI d (2*τ*x i*y j):ℂ)).det := by
  let K := Matrix.of fun i j : Fin N => rectangularBesselKernel d ((τ:ℂ)^2*(x i:ℂ)^2*(y j:ℂ)^2)
  let L := diagonal (fun i : Fin N => ((τ:ℂ)*(x i:ℂ))^d)
  let R := diagonal (fun i : Fin N => (y i:ℂ)^d)
  have hK : L*K*R=Matrix.of fun i j : Fin N => (modifiedBesselI d (2*τ*x i*y j):ℂ) := by
    ext i j
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,L,R,K]
    have hh := rectangularBesselKernel_eq_modifiedBesselI d (τ*x i*y j)
    push_cast at hh
    rw [show 2*τ*x i*y j = 2*(τ*x i*y j) by ring]
    rw [← hh]
    rw [show ((τ:ℂ)*(x i:ℂ)*(y j:ℂ))^2 = (τ:ℂ)^2*(x i:ℂ)^2*(y j:ℂ)^2 by ring, mul_pow]
    ring
  have hd := congrArg Matrix.det hK
  rw [Matrix.det_mul,Matrix.det_mul] at hd
  dsimp only [L,R] at hd
  rw [Matrix.det_diagonal,Matrix.det_diagonal] at hd
  rw [← hd]
  have h := berezinKarpelevich_determinant d (τ:ℂ) A B C D
    (fun i => (x i:ℂ)^2) (fun i => (y i:ℂ)^2) hx hy
  change ((τ:ℂ)^2)^(N*(N-1)/2) * _ * _ * _ = _ * K.det at h
  linear_combination (∏ i : Fin N,((τ:ℂ)*(x i:ℂ))^d) * (∏ i : Fin N,(y i:ℂ)^d) * h

/-- The usual modified-Bessel quotient on the regular real singular
spectra, with the exact normalized Haar constant. -/
theorem berezinKarpelevich_bessel_div (d : ℕ) (τ : ℝ)
    (A B C D : Matrix (Fin (N+d)) (Fin N) ℂ) (x y : Fin N → ℝ)
    (hx : (Aᴴ*C).charpoly=(diagonal fun i => (x i:ℂ)^2).charpoly)
    (hy : (Dᴴ*B).charpoly=(diagonal fun i => (y i:ℂ)^2).charpoly)
    (h : ((τ:ℂ)^2)^(N*(N-1)/2) * (∏ i : Fin N,((τ:ℂ)*(x i:ℂ))^d) *
      (∏ i : Fin N,(y i:ℂ)^d) *
      (Matrix.vandermonde (fun i => (x i:ℂ)^2)).det *
      (Matrix.vandermonde (fun i => (y i:ℂ)^2)).det ≠ 0) :
    berezinKarpelevich d (τ:ℂ) A B C D =
        (((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
          (Matrix.of fun i j : Fin N => (modifiedBesselI d (2*τ*x i*y j):ℂ)).det) /
        (((τ:ℂ)^2)^(N*(N-1)/2) * (∏ i : Fin N,((τ:ℂ)*(x i:ℂ))^d) *
          (∏ i : Fin N,(y i:ℂ)^d) *
          (Matrix.vandermonde (fun i => (x i:ℂ)^2)).det *
          (Matrix.vandermonde (fun i => (y i:ℂ)^2)).det) := by
  apply (eq_div_iff h).2
  rw [mul_comm]
  exact berezinKarpelevich_bessel d τ A B C D x y hx hy

/-- The ordinary rectangular spherical integral for arbitrary complex
rectangular matrices: the nonnegative squared singular spectra are
provided by the existing genuine Mathlib-matrix SVD theorem, including
all singular matrices and repeated singular values. -/
theorem berezinKarpelevich_singular_spectra (d : ℕ) (τ : ℝ)
    (A B : Matrix (Fin (N+d)) (Fin N) ℂ) :
    ∃ x y : Fin N → ℝ, (∀ i,0≤x i) ∧ (∀ i,0≤y i) ∧
      (Aᴴ*A).charpoly=(diagonal fun i => (x i:ℂ)^2).charpoly ∧
      (Bᴴ*B).charpoly=(diagonal fun i => (y i:ℂ)^2).charpoly ∧
      ((τ:ℂ)^2)^(N*(N-1)/2) * (∏ i : Fin N,((τ:ℂ)*(x i:ℂ))^d) *
        (∏ i : Fin N,(y i:ℂ)^d) *
        (Matrix.vandermonde (fun i => (x i:ℂ)^2)).det *
        (Matrix.vandermonde (fun i => (y i:ℂ)^2)).det *
        berezinKarpelevich d (τ:ℂ) A B A B =
          ((∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ))) *
            (Matrix.of fun i j : Fin N => (modifiedBesselI d (2*τ*x i*y j):ℂ)).det := by
  obtain ⟨W,U,x,hU,hx,_,_,hA⟩ := TruthMines.Core.InformationTheory.Quantum.Matrix.exists_svd A
  obtain ⟨Z,V,y,hV,hy,_,_,hB⟩ := TruthMines.Core.InformationTheory.Quantum.Matrix.exists_svd B
  have hUU : Uᴴ*U=1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hVV : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hAx : (Aᴴ*A).charpoly=(diagonal fun i => (x i:ℂ)^2).charpoly := by
    rw [hA,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hUU,one_mul]
    push_cast
    rfl
  have hBy : (Bᴴ*B).charpoly=(diagonal fun i => (y i:ℂ)^2).charpoly := by
    rw [hB,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hVV,one_mul]
    push_cast
    rfl
  exact ⟨x,y,hx,hy,hAx,hBy,berezinKarpelevich_bessel d τ A B A B x y hAx hBy⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
