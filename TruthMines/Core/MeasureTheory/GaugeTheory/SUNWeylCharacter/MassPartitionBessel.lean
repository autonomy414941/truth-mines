/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.ChargedSchurSeries
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.BesselLaurent
import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.HarishChandraIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The classical finite-volume mass partition integral

The normalized compact-group integral in Balantekin, *Character
Expansions, Itzykson–Zuber Integrals, and the QCD Partition Function*,
Phys. Rev. D 62 (2000), eqs. (5.5)–(5.12), using dimensionless mass
matrices. The unequal-mass determinant has the usual ascending
Vandermonde and all collisions are covered by the absolute Schur series.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix
open SUNWeylIntegration CompactGraph CompactHarmonic SU2WilsonBessel SUNWilsonCharacter
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

/-- The actual finite-volume effective mass partition integral with
normalized full-unitary Haar and integral topological charge. -/
def qcdMassPartition [NeZero N] (ν : ℤ) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ U : UN N, U.val.det^ν *
    Complex.exp ((1/2:ℂ)*((Mᴴ*U.val).trace+(U.valᴴ*M).trace)) ∂unHaar N

/-- The real mass spectrum as its actual complex diagonal matrix. -/
def massDiagonal (m : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => (m i:ℂ)

@[simp] theorem massDiagonal_conjTranspose (m : Fin N → ℝ) :
    (massDiagonal m)ᴴ=massDiagonal m := by
  rw [massDiagonal,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp

private theorem unitary_det_inv (U : UN N) : (U⁻¹).val.det=(U.val.det)⁻¹ := by
  have h := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.prop)
  have hn : U.val.det≠0 := by intro e; rw [e,norm_zero] at h; norm_num at h
  apply ((mul_eq_one_iff_inv_eq₀ hn).mp ?_).symm
  rw [← Matrix.det_mul]
  change (U.val*star U.val).det=1
  rw [Matrix.mem_unitaryGroup_iff.mp U.prop,Matrix.det_one]

theorem qcdMassPartition_neg_diagonal [NeZero N] (ν : ℤ) (m : Fin N → ℝ) :
    qcdMassPartition (-ν) (massDiagonal m)=qcdMassPartition ν (massDiagonal m) := by
  let f (U : UN N) := U.val.det^ν *
    Complex.exp ((1/2:ℂ)*(((massDiagonal m)ᴴ*U.val).trace+(U.valᴴ*massDiagonal m).trace))
  have he (U : UN N) : f U⁻¹ =
      U.val.det^(-ν)*Complex.exp ((1/2:ℂ)*
        (((massDiagonal m)ᴴ*U.val).trace+(U.valᴴ*massDiagonal m).trace)) := by
    dsimp only [f]
    rw [unitary_det_inv,_root_.inv_zpow,_root_.zpow_neg,massDiagonal_conjTranspose]
    change _ * Complex.exp ((1/2:ℂ)*((massDiagonal m*U.valᴴ).trace+
      ((U.valᴴ)ᴴ*massDiagonal m).trace)) = _
    rw [Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm (massDiagonal m) U.valᴴ,
      Matrix.trace_mul_comm U.val (massDiagonal m),add_comm]
  have h := integral_inv_eq_self f (unHaar N)
  simp_rw [he] at h
  exact h

theorem qcdMassPartition_abs_diagonal [NeZero N] (ν : ℤ) (m : Fin N → ℝ) :
    qcdMassPartition ν (massDiagonal m) =
      qcdMassPartition (ν.natAbs:ℤ) (massDiagonal m) := by
  by_cases h : 0≤ν
  · rw [Int.natAbs_of_nonneg h]
  · have hn : ν=-(ν.natAbs:ℤ) := Int.eq_neg_natAbs_of_nonpos (le_of_not_ge h)
    conv_lhs => rw [hn]
    exact qcdMassPartition_neg_diagonal _ _

private theorem chargedSchur_massTerm_explicit [NeZero N] (ν : ℕ) (m : Fin N → ℝ)
    (s : SchurPartition N) :
    chargedSchurTerm ν (1/2) (fun i => (m i:ℂ)) (fun i => (m i:ℂ)) s =
      (1/2:ℂ)^(2*(∑ i,s.val i)+N*ν) * (∏ i : Fin N,(i.val.factorial:ℂ)) *
        (∏ i : Fin N,(m i:ℂ))^ν *
        MvPolynomial.eval (fun i => (m i:ℂ)^2) (schurPolynomial s) *
        (Matrix.vandermonde fun i => (schurExponent s i:ℂ)).det /
        ((∏ i : Fin N, ((schurExponent s i).factorial:ℂ)) *
          ∏ i : Fin N, ((schurExponent s i+ν).factorial:ℂ)) := by
  let hN := NeZero.pos N
  have hd : ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ)≠0 := by
    exact_mod_cast Nat.succ_ne_zero (irrepOfIndex hN (partitionIndex hN s)).representative.dimensionMinusOne
  have hk (i : Fin N) : schurExponent (shiftedPartition s ν) i = schurExponent s i+ν := by
    simp [schurExponent,Nat.add_comm,Nat.add_left_comm]
  have hm : diagonal (fun i => (m i:ℂ))*diagonal (fun i => (m i:ℂ)) =
      diagonal (fun i => (m i:ℂ)^2) := by rw [Matrix.diagonal_mul_diagonal]; simp [pow_two]
  rw [chargedSchurTerm,chargedSchurTermMatrix,schurTaylorWeight_dimension hN (shiftedPartition s ν),
    partitionIndex_shifted,Matrix.det_diagonal,hm,matrixSchur_diagonal hN,
    sum_shiftedPartition,schurTaylorWeight]
  simp_rw [hk]
  rw [two_mul,pow_add,pow_add,pow_add]
  field_simp [hd]

/-- The full absolutely convergent charged Schur expansion of the partition
integral at arbitrary real mass spectra, including repeated and zero masses. -/
theorem qcdMassPartition_schur [NeZero N] (ν : ℤ) (m : Fin N → ℝ) :
    HasSum (chargedSchurTerm ν.natAbs (1/2) (fun i => (m i:ℂ)) (fun i => (m i:ℂ)))
      (qcdMassPartition ν (massDiagonal m)) ∧
    Summable (fun s => ‖chargedSchurTerm ν.natAbs (1/2) (fun i => (m i:ℂ)) (fun i => (m i:ℂ)) s‖) := by
  rw [qcdMassPartition_abs_diagonal ν m]
  unfold qcdMassPartition
  simp only [massDiagonal_conjTranspose,zpow_natCast]
  have ht (U : UN N) : (U.valᴴ*massDiagonal m).trace=(massDiagonal m*U.valᴴ).trace := Matrix.trace_mul_comm _ _
  simp_rw [ht,massDiagonal]
  exact hasSum_charged_diagonal _ _ (by norm_num) _ _

private def besselMinorU (m : ℝ) (ν r : ℕ) : ℂ := ((m:ℂ)/2)^(ν+2*r)
private def besselMinorV (ν d r : ℕ) : ℂ :=
  (r.descFactorial d:ℂ)/((r.factorial:ℂ)*((r+ν).factorial:ℂ))

private theorem besselMinor_shift (m : ℝ) (ν d r : ℕ) :
    besselMinorU m ν (r+d)*besselMinorV ν d (r+d) =
      ((m:ℂ)/2)^d * (((m:ℂ)/2)^(ν+d+2*r)/
        ((r.factorial:ℂ)*((ν+d+r).factorial:ℂ))) := by
  have hf : (r.factorial:ℂ)*((r+d).descFactorial d:ℂ)=((r+d).factorial:ℂ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (n:=r+d) (k:=d) (by omega))
  have hn : ((r+d).descFactorial d:ℂ)≠0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d≤r+d)).ne'
  rw [besselMinorU,besselMinorV,← hf,show ν+2*(r+d)=d+(ν+d+2*r) by omega,pow_add,
    show r+d+ν=ν+d+r by omega]
  field_simp [hn,show (r.factorial:ℂ)≠0 by exact_mod_cast Nat.factorial_ne_zero r]

private theorem besselMinor_series (m : ℝ) (ν d : ℕ) :
    HasSum (fun r => besselMinorU m ν r*besselMinorV ν d r)
      (((m:ℂ)/2)^d*(modifiedBesselI (ν+d) m:ℂ)) ∧
    Summable (fun r => ‖besselMinorU m ν r*besselMinorV ν d r‖) := by
  obtain ⟨hh,hs⟩ := hasSum_modifiedBesselI_taylor m (ν+d)
  have hC := Complex.ofRealCLM.hasSum hh
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] at hC
  have hshift := hC.mul_left (((m:ℂ)/2)^d)
  simp_rw [← besselMinor_shift m ν d] at hshift
  have hzero : ∑ r ∈ Finset.range d,besselMinorU m ν r*besselMinorV ν d r=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [besselMinorV,Nat.descFactorial_of_lt (Finset.mem_range.mp hr)]
  have hfull := HasSum.sum_range_add
    (f:=fun r => besselMinorU m ν r*besselMinorV ν d r) (k:=d) hshift
  have hsC : Summable (fun r : ℕ => ‖((m:ℂ)/2)^(ν+d+2*r)/
      ((r.factorial:ℂ)*((ν+d+r).factorial:ℂ))‖) := by
    apply hs.congr
    intro r
    rw [← Complex.norm_real]
    congr 1
    push_cast
    rfl
  have hsShift : Summable (fun r => ‖besselMinorU m ν (r+d)*besselMinorV ν d (r+d)‖) := by
    simp_rw [besselMinor_shift,norm_mul]
    exact hsC.mul_left _
  have hsFull := HasSum.sum_range_add
    (f := fun r => ‖besselMinorU m ν r*besselMinorV ν d r‖) (k:=d) hsShift.hasSum
  exact ⟨by simpa only [hzero,zero_add] using hfull,hsFull.summable⟩


private theorem mass_fallingFactorial_det (s : SchurPartition N) :
    (Matrix.of fun i j : Fin N =>
      ((s.val j+descentExponents j).descFactorial i.val:ℂ)).det =
      ((Equiv.Perm.sign (Fin.revPerm (n:=N)):ℤ):ℂ) *
        (Matrix.vandermonde fun i => (schurExponent s i:ℂ)).det := by
  let k (i : Fin N) := s.val i+descentExponents i
  let A : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j => (k j).descFactorial i.val
  change A.det = _
  have ht : A.transpose = Matrix.of fun i j : Fin N =>
      (descPochhammer ℂ j.val).eval (k i:ℂ) := by
    ext i j
    simp [A,descPochhammer_eval_eq_descFactorial]
  -- Mathlib's monic-polynomial evaluation determinant is the Vandermonde.
  have hV : (Matrix.vandermonde fun i => (k i:ℂ)) =
      (Matrix.vandermonde fun i => (schurExponent s i:ℂ)).submatrix Fin.revPerm id := by
    ext i j
    simp only [Matrix.vandermonde_apply,Matrix.submatrix_apply,id_eq]
    congr 2
    simp only [k,schurExponent,Fin.revPerm_apply,Fin.rev_rev,Fin.val_rev,descentExponents]
    omega
  rw [← Matrix.det_transpose,ht,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun i => (k i:ℂ)) (fun j => descPochhammer ℂ j.val)
      (fun j => descPochhammer_natDegree ℂ j.val)
      (fun j => monic_descPochhammer ℂ j.val),hV,Matrix.det_permute]

private theorem besselMinor_product [NeZero N] (ν : ℕ) (m : Fin N → ℝ)
    (s : SchurPartition N) :
    (∏ i : Fin N,(i.val.factorial:ℂ)) *
      ((Matrix.of fun i j : Fin N => besselMinorU (m i) ν (s.val j+descentExponents j)).det *
        (Matrix.of fun i j : Fin N => besselMinorV ν i.val (s.val j+descentExponents j)).det) =
      ((1/2:ℂ)^(2*(N*(N-1)/2))*(Matrix.vandermonde fun i => (m i:ℂ)^2).det) *
        chargedSchurTerm ν (1/2) (fun i => (m i:ℂ)) (fun i => (m i:ℂ)) s := by
  let k (j : Fin N) := s.val j+descentExponents j
  let R : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (m i:ℂ)^(2*k j)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (k j).descFactorial i.val
  have hu : (Matrix.of fun i j : Fin N => besselMinorU (m i) ν (k j)) =
      (diagonal (fun i => (m i:ℂ)^ν)*R) *
        diagonal (fun j => (1/2:ℂ)^(ν+2*k j)) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change ((m i:ℂ)/2)^(ν+2*k j) =
      (m i:ℂ)^ν*(m i:ℂ)^(2*k j)*(1/2:ℂ)^(ν+2*k j)
    simp only [div_eq_mul_inv,mul_pow,pow_add,one_mul]
    ring
  have hv : (Matrix.of fun i j : Fin N => besselMinorV ν i.val (k j)) =
      D * diagonal (fun j => (((k j).factorial:ℂ)*((k j+ν).factorial:ℂ))⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have hD := mass_fallingFactorial_det s
  change D.det = _ at hD
  have hR : R.det = MvPolynomial.eval (fun i => (m i:ℂ)^2) (polynomialAlternant s.val) := by
    rw [eval_polynomialAlternant_eq_det]
    congr 1
    ext i j
    simp only [R,Matrix.of_apply,k,pow_mul]
  have halt := congrArg (MvPolynomial.eval (fun i => (m i:ℂ)^2)) (schurPolynomial_bialternant s)
  rw [map_mul,eval_polynomialAlternant_zero_eq_sign_vandermonde] at halt
  have hk : (∑ i : Fin N, k i) = (∑ i,s.val i)+N*(N-1)/2 := by
    simp [k,Finset.sum_add_distrib,sum_descent]
  have hsum : (∑ i : Fin N, (ν+2*k i)) =
      (2*(∑ i,s.val i)+N*ν)+2*(N*(N-1)/2) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hk]
    simp [Nat.mul_add,Nat.add_comm,Nat.add_assoc]
  have hf : (∏ i : Fin N, ((k i).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i).factorial:ℂ) := schur_degree_factorials s
  have hfν : (∏ i : Fin N, ((k i+ν).factorial:ℂ)) =
      ∏ i : Fin N, ((schurExponent s i+ν).factorial:ℂ) := by
    simpa [k,schurExponent,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using schur_degree_factorials (shiftedPartition s ν)
  change (∏ i : Fin N,(i.val.factorial:ℂ)) *
    ((Matrix.of fun i j : Fin N => besselMinorU (m i) ν (k j)).det *
      (Matrix.of fun i j : Fin N => besselMinorV ν i.val (k j)).det) = _
  rw [hu,hv,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Matrix.det_diagonal,hD,hR,halt,Finset.prod_pow_eq_pow_sum,hsum,pow_add,Finset.prod_pow,
    Finset.prod_inv_distrib,Finset.prod_mul_distrib,hf,hfν,chargedSchur_massTerm_explicit]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n:=N))) with h|h
  · simp [h,div_eq_mul_inv,_root_.mul_inv_rev]; ring
  · simp [h,div_eq_mul_inv,_root_.mul_inv_rev]; ring

/-- Leutwyler–Smilga unequal-mass determinant, in the conventional ascending
Vandermonde orientation. The denominator-free equality is valid for
every real mass vector, every integer charge and every positive rank,
including zero or repeated masses. -/
theorem qcdMassPartition_bessel [NeZero N] (ν : ℤ) (m : Fin N → ℝ) :
    (Matrix.vandermonde fun i => (m i:ℂ)^2).det * qcdMassPartition ν (massDiagonal m) =
      (2:ℂ)^(N*(N-1)/2) * (∏ i : Fin N,(i.val.factorial:ℂ)) *
        (Matrix.of fun i j : Fin N => (m i:ℂ)^j.val *
          (modifiedBesselI (ν.natAbs+j.val) (m i):ℂ)).det := by
  let S := N*(N-1)/2
  let C := ∏ i : Fin N,(i.val.factorial:ℂ)
  let Δ := (Matrix.vandermonde fun i => (m i:ℂ)^2).det
  let B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j =>
    (m i:ℂ)^j.val * (modifiedBesselI (ν.natAbs+j.val) (m i):ℂ)
  let u (i : Fin N) (r : ℕ) := besselMinorU (m i) ν.natAbs r
  let v (j : Fin N) (r : ℕ) := besselMinorV ν.natAbs j.val r
  have hb := (TruthMines.Core.LinearAlgebra.infinite_cauchy_binet u v
    (fun i j => (besselMinor_series (m i) ν.natAbs j.val).2)).1
  have hm : (Matrix.of fun i j : Fin N => ∑' r,u i r*v j r) =
      B * diagonal (fun j => (1/2:ℂ)^j.val) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (∑' r,besselMinorU (m i) ν.natAbs r*besselMinorV ν.natAbs j.val r) = _
    rw [(besselMinor_series (m i) ν.natAbs j.val).1.tsum_eq]
    simp only [B,Matrix.of_apply,div_eq_mul_inv,one_mul,mul_pow]
    ring
  rw [hm,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum] at hb
  have hS : (∑ i : Fin N,i.val)=S := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i),Finset.sum_range_id]
  rw [hS] at hb
  have hcb := (schurToStrictAntiEquiv N).hasSum_iff.mpr hb
  have hcb' := hcb.mul_left C
  have hq := (qcdMassPartition_schur ν m).1.mul_left ((1/2:ℂ)^(2*S)*Δ)
  have he (s : SchurPartition N) :
      C*((Matrix.of fun i j : Fin N => u i (((schurToStrictAntiEquiv N) s).val j)).det *
        (Matrix.of fun i j : Fin N => v i (((schurToStrictAntiEquiv N) s).val j)).det) =
      ((1/2:ℂ)^(2*S)*Δ)*chargedSchurTerm ν.natAbs (1/2) (fun i => (m i:ℂ)) (fun i => (m i:ℂ)) s :=
    besselMinor_product ν.natAbs m s
  change HasSum (fun s : SchurPartition N => C*((Matrix.of fun i j : Fin N =>
      u i (((schurToStrictAntiEquiv N) s).val j)).det *
        (Matrix.of fun i j : Fin N => v i (((schurToStrictAntiEquiv N) s).val j)).det))
      (C*(B.det*(1/2:ℂ)^S)) at hcb'
  simp_rw [he] at hcb'
  have h := hq.unique hcb'
  have hhalf : (2:ℂ)^S*(1/2:ℂ)^S=1 := by rw [← mul_pow]; norm_num
  have hpow : (1/2:ℂ)^(2*S)=((1/2:ℂ)^S)^2 := by rw [Nat.mul_comm,pow_mul]
  change Δ*qcdMassPartition ν (massDiagonal m) = (2:ℂ)^S*C*B.det
  rw [hpow] at h
  calc Δ*qcdMassPartition ν (massDiagonal m) =
      ((2:ℂ)^S)^2*(((1/2:ℂ)^S)^2*Δ*qcdMassPartition ν (massDiagonal m)) := by
        calc _ = ((2:ℂ)^S*(1/2:ℂ)^S)^2*(Δ*qcdMassPartition ν (massDiagonal m)) := by rw [hhalf]; simp
          _ = _ := by ring
    _ = (2:ℂ)^S*C*B.det := by
      rw [h]
      calc ((2:ℂ)^S)^2*(C*(B.det*(1/2:ℂ)^S)) =
          ((2:ℂ)^S*(1/2:ℂ)^S)*((2:ℂ)^S*C*B.det) := by ring
        _ = _ := by rw [hhalf,one_mul]

/-- The usual determinant quotient for a mass spectrum with distinct
squared masses. No nonzero-mass condition is imposed. -/
theorem qcdMassPartition_bessel_div [NeZero N] (ν : ℤ) (m : Fin N → ℝ)
    (hm : Function.Injective fun i => (m i:ℂ)^2) :
    qcdMassPartition ν (massDiagonal m) =
      ((2:ℂ)^(N*(N-1)/2)*(∏ i : Fin N,(i.val.factorial:ℂ)) *
        (Matrix.of fun i j : Fin N => (m i:ℂ)^j.val *
          (modifiedBesselI (ν.natAbs+j.val) (m i):ℂ)).det) /
        (Matrix.vandermonde fun i => (m i:ℂ)^2).det := by
  apply (eq_div_iff (Matrix.det_vandermonde_ne_zero_iff.mpr hm)).2
  rw [mul_comm]
  exact qcdMassPartition_bessel ν m

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
