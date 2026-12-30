module

public import TruthMines.Results.JacobianConsecutive.Polynomial
public import TruthMines.Results.JacobianDegreeColumn.Total


/-!
# Putting pure transverse powers on the two total-degree faces
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- Interchange x and y after the linear translation y ↦ y + tx. -/
def orient (t : K) (P : LaurentPolyY K) :=
  ofPoly (swapPoly (toPoly (shearAut (-1) t P)))

variable {P Q F G H J R T : LaurentPolyY K} {m n b g i j : ℕ} {a : ℕ → K} {c : K}

private theorem orient_coeff (t : K) (i j : ℕ) :
    (orient t P).coeff (↑i,j) = (shearAut (-1) t P).coeff (↑j,i) := by
  rw [orient,coeff_ofPoly_nat,coeffXY_swapPoly,coeffXY_toPoly]

theorem orient_top (hp : Bound 1 1 n P) {t : K}
    (ht : (face 1 1 n P).eval t ≠ 0) : PureTop n (orient t P) := by
  have hr : IsPolynomialSupport (orient t P) := isPolynomialSupport_ofPoly _
  have hs : (1:ℤ) * -(-1) = 1 := by decide
  refine ⟨reg_iff.mpr hr,?_,?_⟩
  · rintro ⟨i,j⟩ hh
    have hi : 0 ≤ i := hr _ hh
    lift i to ℕ using hi
    rw [Finsupp.mem_support_iff,orient_coeff,← Finsupp.mem_support_iff] at hh
    have hw := hp.shear hs.le t _ hh
    simpa only [weight,one_mul,add_comm] using hw
  have he := hp.shear_face hs.le t
  rw [ite_eq_left hs] at he
  have hx : (face 1 1 n (shearAut (-1) t P)).coeff 0 ≠ 0 := by
    rw [he,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add]
    exact ht
  rw [coeff_face (i:=n) (by decide) (by simp)] at hx
  simpa only [Tip,Nat.cast_zero] using
    (show (orient t P).coeff (↑(0:ℕ),n) ≠ 0 by rw [orient_coeff];exact hx)

/-- The determinant is multiplied by -1. -/
theorem orient_pair (h : Pair m n P Q) (hp : Regular P) (hq : Regular Q)
    (t : K) : Pair m n (orient t P) (orient t Q) := by
  obtain ⟨c,hc,hj⟩ := (h.shear (-1) t).unit
  have he : jacobianBracket (toPoly (shearAut (-1) t P)) (toPoly (shearAut (-1) t Q)) =
      MvPolynomial.C c := by
    apply ofPoly_injective
    rw [ofPoly_jacobianBracket,
      ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp (hp.shear (k:=-1) (by decide) t)),
      ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp (hq.shear (k:=-1) (by decide) t)),hj,ofPoly_C]
  refine ⟨h.idx,-c,neg_ne_zero.mpr hc,?_⟩
  rw [orient,orient,← ofPoly_jacobianBracket,jacobianBracket_swapPoly,he,
    swapPoly_C,map_neg,ofPoly_C]
  exact (map_neg (algebraMap K (LaurentPolyY K)) c).symm

/-- The support computation at total degree, as in JacobianDegreeColumn.Total. -/
theorem total_top {A : MvPolynomial (Fin 2) K} (hn : 0 < n) (ha : A.totalDegree = n) :
    Bound 1 1 n (ofPoly A) ∧ face 1 1 n (ofPoly A) ≠ 0 := by
  have exp (p : Fin 2 →₀ ℕ) : (p.sum fun _ e => e) = p 0+p 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  constructor
  · rintro ⟨i,j⟩ hj
    have hi : 0 ≤ i := isPolynomialSupport_ofPoly A _ hj
    lift i to ℕ using hi
    rw [Finsupp.mem_support_iff,coeff_ofPoly_nat,coeffXY] at hj
    have hw := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hj)
    rw [ha,exp,xyExp_zero,xyExp_one] at hw
    simp only [weight,one_mul]
    exact_mod_cast hw
  have hs : A.support.Nonempty := by
    by_contra he
    rw [MvPolynomial.totalDegree,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sup_empty] at ha
    exact hn.ne' ha.symm
  obtain ⟨p,hp,hw⟩ := Finset.exists_mem_eq_sup A.support hs (fun p => p.sum fun _ e => e)
  change A.totalDegree = _ at hw
  rw [ha,exp] at hw
  have hv : Tip (p 0) (p 1) (ofPoly A) := by
    rw [Tip,coeff_of_point]
    exact MvPolynomial.mem_support_iff.mp hp
  apply hv.face_ne (by decide)
  rw [one_mul,one_mul]
  exact_mod_cast hw.symm

theorem oriented [CharZero K] {A B : MvPolynomial (Fin 2) K}
    (hm : 0 < m*b) (hn : 0 < n*b) (hi : Reduced m n)
    (hp : A.totalDegree = m*b) (hq : B.totalDegree = n*b) (h : IsPlanarKellerPair A B) :
    ∃ P Q : LaurentPolyY K, Pair m n P Q ∧ PureTop (m*b) P ∧ PureTop (n*b) Q := by
  let _ : Infinite K := Infinite.of_injective (fun i : ℕ => (i:K)) Nat.cast_injective
  obtain ⟨bp,fp⟩ := total_top hm hp
  obtain ⟨bq,fq⟩ := total_top hn hq
  have ht : ∃ t : K, (face 1 1 (m*b:ℕ) (ofPoly A) * face 1 1 (n*b:ℕ) (ofPoly B)).eval t ≠ 0 := by
    by_contra! hh
    exact mul_ne_zero fp fq (Polynomial.funext fun z => by rw [hh,Polynomial.eval_zero])
  obtain ⟨t,ht⟩ := ht
  rw [Polynomial.eval_mul] at ht
  have pair : Pair m n (ofPoly A) (ofPoly B) := by
    obtain ⟨c,hc⟩ := h
    exact ⟨hi,c,c.ne_zero,by rw [← ofPoly_jacobianBracket,hc,ofPoly_C]⟩
  exact ⟨_,_,orient_pair pair (reg_iff.mpr (isPolynomialSupport_ofPoly _))
    (reg_iff.mpr (isPolynomialSupport_ofPoly _)) t,orient_top bp (left_ne_zero_of_mul ht),
    orient_top bq (right_ne_zero_of_mul ht)⟩

end
end TruthMines.JacobianConsecutive
