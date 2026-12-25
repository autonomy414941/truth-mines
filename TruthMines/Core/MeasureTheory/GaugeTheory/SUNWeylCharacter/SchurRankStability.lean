/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurExponential
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Stability of genuine Schur functions under increasing rank

Appending zero coordinates specializes the Schur bialternant to its
lower-rank counterpart, after cancellation of the same nonzero
polynomial monomial from both alternants. The rectangular product
identity for native matrix characteristic polynomials transports this
to both orders of rectangular matrix multiplication. The Vandermonde
factorial weight and normalized rectangular character coefficient
are computed with the actual partition exponents.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter

open BigOperators Matrix Finset
open scoped Matrix
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

private theorem append_zero_apply {R : Type*} [Zero R] (x : Fin N → R)
    (d : ℕ) (i : Fin (N+d)) :
    Fin.append x (0 : Fin d → R) i = if h:i.val<N then x ⟨i.val,h⟩ else 0 := by
  unfold Fin.append Fin.addCases
  split_ifs with h
  · rfl
  · simp

/-- Regard a lower-rank partition in a larger rank by padding with zero parts. -/
def padPartition (s : SchurPartition N) (d : ℕ) : SchurPartition (N+d) :=
  ⟨Fin.append s.val (0 : Fin d → ℕ), by
    intro i j hij
    have hij' : i.val≤j.val := hij
    simp only [append_zero_apply]
    split_ifs with hj hi hi
    · exact s.property hij'
    · omega
    · exact Nat.zero_le _
    · exact le_rfl⟩

private theorem padPartition_step (s : SchurPartition N) (d : ℕ) :
    (padPartition s (d+1)).val = Fin.lastCases 0 (padPartition s d).val := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [padPartition,append_zero_apply]
  · simp [padPartition,append_zero_apply]

private theorem zeroExtend_step {R : Type*} [Zero R] (x : Fin N → R) (d : ℕ) :
    (Fin.append x (0 : Fin (d+1) → R)) = Fin.lastCases 0 (Fin.append x (0 : Fin d → R)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [append_zero_apply]
  · simp [append_zero_apply]

private def restrictPolynomial (N : ℕ) :
    MvPolynomial (Fin (N+1)) ℂ →+* MvPolynomial (Fin N) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Fin.lastCases 0 MvPolynomial.X)

private theorem restrict_alternant (m : Fin N → ℕ) :
    restrictPolynomial N (polynomialAlternant (Fin.lastCases 0 m)) =
      (∏ i : Fin N,MvPolynomial.X i) * polynomialAlternant m := by
  let R := MvPolynomial (Fin N) ℂ
  let E := restrictPolynomial N
  let B : Matrix (Fin (N+1)) (Fin (N+1)) R := Matrix.of fun i j =>
    (Fin.lastCases 0 MvPolynomial.X i)^(Fin.lastCases 0 m j+descentExponents j)
  have hB : (Matrix.of fun i j : Fin (N+1) =>
    MvPolynomial.X i ^ (Fin.lastCases 0 m j+descentExponents j)).map E = B := by
    ext i j
    simp [E,restrictPolynomial,B]
  rw [polynomialAlternant,RingHom.map_det,show E.mapMatrix _=B from hB,
    Matrix.det_succ_row B (Fin.last N),Fin.sum_univ_castSucc]
  have hzero : ∀ j : Fin N, B (Fin.last N) j.castSucc = 0 := by
    intro j
    have hpos : 0 < m j+descentExponents j.castSucc := by
      simp [descentExponents]
    simp only [B,Matrix.of_apply,Fin.lastCases_last,Fin.lastCases_castSucc]
    exact zero_pow hpos.ne'
  simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  have hlast : B (Fin.last N) (Fin.last N)=1 := by simp [B,descentExponents]
  rw [hlast,mul_one,Fin.val_last,← two_mul,pow_mul]
  simp only [neg_one_pow_two,one_pow,one_mul]
  rw [Fin.succAbove_last]
  have hminor : B.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun i j : Fin N => MvPolynomial.X i * MvPolynomial.X i^(m j+descentExponents j)) := by
    ext i j : 1
    have he : m j+descentExponents j.castSucc = (m j+descentExponents j)+1 := by
      simp [descentExponents]; omega
    simp only [B,Matrix.submatrix_apply,Matrix.of_apply,Fin.lastCases_castSucc,he,pow_succ]
    ring
  rw [hminor,show (Matrix.of fun i j : Fin N => MvPolynomial.X i *
      MvPolynomial.X i^(m j+descentExponents j)) =
      Matrix.of (fun i j => MvPolynomial.X i * (Matrix.of
        (fun a b : Fin N => MvPolynomial.X a^(m b+descentExponents b))) i j) from rfl,
    Matrix.det_mul_column]
  rfl

private theorem restrict_schur (s : SchurPartition N) (t : SchurPartition (N+1))
    (ht : t.val=Fin.lastCases 0 s.val) :
    restrictPolynomial N (schurPolynomial t) = schurPolynomial s := by
  have h := congrArg (restrictPolynomial N) (schurPolynomial_bialternant t)
  have hz : (0 : Fin (N+1) → ℕ) = Fin.lastCases 0 (0 : Fin N → ℕ) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [map_mul,ht,hz,restrict_alternant,restrict_alternant,schurPolynomial_bialternant s] at h
  have hn : (∏ i : Fin N,(MvPolynomial.X i : MvPolynomial (Fin N) ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
  have hn' : polynomialAlternant (0 : Fin N → ℕ) ≠ 0 := polynomialAlternant_zero_ne_zero
  exact (mul_left_cancel₀ (mul_ne_zero hn hn') (by simpa [mul_assoc] using h)).symm

private theorem eval_restrictPolynomial (x : Fin N → ℂ) (p : MvPolynomial (Fin (N+1)) ℂ) :
    MvPolynomial.eval (Fin.lastCases 0 x) p = MvPolynomial.eval x (restrictPolynomial N p) := by
  let L := MvPolynomial.eval (Fin.lastCases 0 x)
  let R := (MvPolynomial.eval x).comp (restrictPolynomial N)
  have h : L=R := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [L,R,restrictPolynomial]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [L,R,restrictPolynomial]
  exact congrArg (fun f : MvPolynomial (Fin (N+1)) ℂ →+* ℂ => f p) h

theorem eval_schur_pad (s : SchurPartition N) (x : Fin N → ℂ) (d : ℕ) :
    MvPolynomial.eval (Fin.append x (0 : Fin d → ℂ)) (schurPolynomial (padPartition s d)) =
      MvPolynomial.eval x (schurPolynomial s) := by
  induction d with
  | zero =>
    have hx : (Fin.append x (0 : Fin 0 → ℂ))=x := by
      funext i
      exact Fin.append_left x (0 : Fin 0 → ℂ) i
    have hs : padPartition s 0=s := by
      apply Subtype.ext
      funext i
      exact Fin.append_left s.val (0 : Fin 0 → ℕ) i
    rw [hx,hs]
  | succ d ih =>
    rw [zeroExtend_step,eval_restrictPolynomial]
    change MvPolynomial.eval (Fin.append x (0 : Fin d → ℂ)) (restrictPolynomial (N+d)
      (schurPolynomial (padPartition s (d+1)))) = _
    rw [restrict_schur (padPartition s d) _ (padPartition_step s d),ih]


private theorem charpoly_zeroExtend (x : Fin N → ℂ) (d : ℕ) :
    (diagonal (Fin.append x (0 : Fin d → ℂ))).charpoly = Polynomial.X^d * (diagonal x).charpoly := by
  rw [Matrix.charpoly_diagonal,Matrix.charpoly_diagonal,Fin.prod_univ_add]
  have ha (i : Fin N) : Fin.append x (0 : Fin d → ℂ) (Fin.castAdd d i)=x i := by
    simp
  have hb (i : Fin d) : Fin.append x (0 : Fin d → ℂ) (Fin.natAdd N i)=0 := by
    simp
  simp_rw [ha,hb,map_zero,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ac_rfl


/-- Stability of the actual matrix Schur function for both rectangular products. -/
theorem matrixSchur_pad_rectangular (hN : 0<N) (s : SchurPartition N) (d : ℕ)
    (A : Matrix (Fin (N+d)) (Fin N) ℂ) (B : Matrix (Fin N) (Fin (N+d)) ℂ) :
    matrixSchur (padPartition s d) (A*B) = matrixSchur s (B*A) := by
  obtain ⟨x,hx⟩ := exists_charpoly_diagonal (B*A)
  have h : (A*B).charpoly = (diagonal (Fin.append x (0 : Fin d → ℂ))).charpoly := by
    rw [charpoly_zeroExtend,← hx,Matrix.charpoly_mul_comm_of_le A B (by simp)]
    simp
  rw [matrixSchur_eq_eval_of_charpoly (by omega) (padPartition s d) h,
    matrixSchur_eq_eval_of_charpoly hN s hx,eval_schur_pad]

private theorem schurExponent_padOne (s : SchurPartition N) (t : SchurPartition (N+1))
    (ht : t.val=Fin.lastCases 0 s.val) :
    schurExponent t = Fin.cases 0 (fun i => schurExponent s i+1) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hr : Fin.revPerm (0 : Fin (N+1))=Fin.last N := by
      apply Fin.ext; simp
    simp [schurExponent,ht,hr]
  · have hr : Fin.revPerm j.succ = (Fin.revPerm j).castSucc := by
      apply Fin.ext; simp [Fin.val_rev]
    simp [schurExponent,ht,hr,Nat.add_assoc]

private theorem det_vandermonde_head_zero (x : Fin N → ℂ) :
    (Matrix.vandermonde (Fin.cases 0 (fun i => x i+1))).det =
      (∏ i,(x i+1)) * (Matrix.vandermonde x).det := by
  let A := Matrix.vandermonde (Fin.cases 0 (fun i => x i+1))
  have h0 : A 0 0=1 := by simp [A,Matrix.vandermonde]
  have hz : ∀ j : Fin N, A 0 j.succ=0 := by
    intro j
    simp [A,Matrix.vandermonde]
  change A.det=_
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp only [h0,hz,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul]
  have hm : A.submatrix Fin.succ (0 : Fin (N+1)).succAbove =
      Matrix.of fun i j : Fin N => (x i+1) * (Matrix.vandermonde (fun i => x i+1)) i j := by
    ext i j
    simp [A,Matrix.vandermonde,Fin.succAbove_zero,pow_succ,mul_comm]
  rw [hm,Matrix.det_mul_column,Matrix.det_vandermonde_add]

private theorem schurTaylorWeight_padOne (s : SchurPartition N) (t : SchurPartition (N+1))
    (ht : t.val=Fin.lastCases 0 s.val) :
    schurTaylorWeight t = schurTaylorWeight s := by
  have he := schurExponent_padOne s t ht
  have hn : (fun i : Fin (N+1) => (schurExponent t i:ℂ)) =
      Fin.cases 0 (fun i => (schurExponent s i:ℂ)+1) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [he]
  rw [schurTaylorWeight,schurTaylorWeight,hn,det_vandermonde_head_zero,he,Fin.prod_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Nat.factorial_zero,Nat.cast_one,one_mul]
  simp_rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Finset.prod_mul_distrib]
  have hne : (∏ i : Fin N, ((schurExponent s i:ℂ)+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.succ_ne_zero (schurExponent s i)
  field_simp [hne]

theorem schurTaylorWeight_pad (s : SchurPartition N) (d : ℕ) :
    schurTaylorWeight (padPartition s d) = schurTaylorWeight s := by
  induction d with
  | zero =>
    have hs : padPartition s 0=s := by
      apply Subtype.ext
      funext i
      exact Fin.append_left s.val (0 : Fin 0 → ℕ) i
    rw [hs]
  | succ d ih =>
    exact (schurTaylorWeight_padOne (padPartition s d) _ (padPartition_step s d)).trans ih


private theorem factorial_pad (s : SchurPartition N) (d : ℕ) :
    (∏ i : Fin (N+d), ((schurExponent (padPartition s d) i).factorial:ℂ)) =
      (∏ j : Fin d,(j.val.factorial:ℂ)) * (∏ i : Fin N,((schurExponent s i+d).factorial:ℂ)) := by
  rw [← schur_degree_factorials,Fin.prod_univ_add]
  have ha (i : Fin N) : (padPartition s d).val (Fin.castAdd d i) +
      descentExponents (Fin.castAdd d i)=s.val i+descentExponents i+d := by
    have hp : (padPartition s d).val (Fin.castAdd d i)=s.val i := by simp [padPartition]
    rw [hp]
    simp [descentExponents]
    omega
  have hb (i : Fin d) : (padPartition s d).val (Fin.natAdd N i)+
      descentExponents (Fin.natAdd N i)=descentExponents i := by
    have hp : (padPartition s d).val (Fin.natAdd N i)=0 := by simp [padPartition]
    rw [hp,zero_add]
    simp [descentExponents]
    omega
  simp_rw [ha,hb]
  have h1 := schur_degree_factorials_shift s d
  have h2 : (∏ i : Fin d, ((descentExponents i).factorial : ℂ)) =
      ∏ i : Fin d, (i.val.factorial:ℂ) := by
    apply Fintype.prod_equiv Fin.revPerm
    intro i
    simp [descentExponents,Fin.val_rev,Nat.sub_sub,Nat.add_comm]
  rw [h1,h2,mul_comm]

private theorem factorial_staircase_add (N d : ℕ) :
    (∏ i : Fin (N+d),(i.val.factorial:ℂ)) =
      (∏ i : Fin d,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ)) := by
  calc
    _ = ∏ i : Fin (d+N),(i.val.factorial:ℂ) :=
      Fintype.prod_equiv (finCongr (Nat.add_comm N d)) _ _ (fun i => rfl)
    _ = _ := by rw [Fin.prod_univ_add]; rfl

/-- The exact scalar coefficient of the double-unitary Schur expansion. -/
theorem normalized_rectangular_weight [NeZero N] (d : ℕ) (s : SchurPartition N) :
    schurTaylorWeight s * schurTaylorWeight s /
      (((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ) *
        ((irrepOfIndex (Nat.add_pos_left (NeZero.pos N) d) (partitionIndex (Nat.add_pos_left (NeZero.pos N) d) (padPartition s d))).dimension:ℂ)) =
    (∏ i : Fin N,(i.val.factorial:ℂ)) * (∏ i : Fin N,((d+i.val).factorial:ℂ)) /
      ((∏ i : Fin N,((schurExponent s i).factorial:ℂ)) *
      (∏ i : Fin N,((schurExponent s i+d).factorial:ℂ))) := by
  have hN := NeZero.pos N
  have hM : 0<N+d := by omega
  let dimN := ((irrepOfIndex hN (partitionIndex hN s)).dimension:ℂ)
  let dimM := ((irrepOfIndex hM (partitionIndex hM (padPartition s d))).dimension:ℂ)
  have hdN : dimN≠0 := by
    dsimp [dimN]
    exact_mod_cast Nat.succ_ne_zero ((irrepOfIndex hN (partitionIndex hN s)).representative.dimensionMinusOne)
  have hdM : dimM≠0 := by
    dsimp [dimM]
    exact_mod_cast Nat.succ_ne_zero ((irrepOfIndex hM (partitionIndex hM (padPartition s d))).representative.dimensionMinusOne)
  change schurTaylorWeight s*schurTaylorWeight s/(dimN*dimM)=_
  have hNw := schurTaylorWeight_dimension hN s
  have hMw := schurTaylorWeight_dimension hM (padPartition s d)
  rw [schurTaylorWeight_pad,factorial_pad,factorial_staircase_add] at hMw
  change schurTaylorWeight s = dimN * _ / _ at hNw
  change schurTaylorWeight s = dimM * _ / _ at hMw
  nth_rw 1 [hNw]
  nth_rw 1 [hMw]
  have hn (e : ℕ) (f : Fin e → ℕ) : (∏ i : Fin e, ((f i).factorial:ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (f i)
  field_simp [hdN,hdM,hn]


end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
