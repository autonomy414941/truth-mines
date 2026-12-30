module

public import TruthMines.Results.JacobianDegreeColumn.Descent


/-!
# Ordinary pairs and the upper end of a positive face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeColumn

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11

noncomputable section

variable {K : Type*} [Field K]

variable {r s d : ℤ} {m n : ℕ} {P Q : LaurentPolyY K} {B : Polynomial K}
variable {b a : ℕ}

/-- The initial part of the descent keeps both components polynomial. -/
structure Ordinary (m n : ℕ) (P Q : LaurentPolyY K) : Prop where
  pair : Pair m n P Q
  hp : IsPolynomialSupport P
  hq : IsPolynomialSupport Q

theorem Ordinary.flip_pair (h : Ordinary m n P Q) : Ordinary m n (flip P) (flip Q) := by
  obtain ⟨c,hc,hj⟩ := h.pair.unit
  refine ⟨⟨h.pair.idx,-c,neg_ne_zero.mpr hc,?_⟩,flip_poly _,flip_poly _⟩
  rw [flip_bracket h.hp h.hq,hj,← ofPoly_C,flip_ofPoly,swapPoly_C,
    ← map_neg,← map_neg,ofPoly_C]

theorem Ordinary.translate (h : Ordinary m n P Q) (hs : 0 ≤ s) (z : K) :
    Ordinary m n (shearAut (-s) z P) (shearAut (-s) z Q) :=
  ⟨h.pair.shear _ _,shear_poly h.hp (by omega) z,shear_poly h.hq (by omega) z⟩

theorem Ordinary.nonneg {I : ℤ} (h : Ordinary m n P Q)
    (v : Vertex r s I b m n P Q) : 0 ≤ I := by
  have hp : (m*I,m*b) ∈ P.coeff.support := Finsupp.mem_support_iff.mpr v.p.tip
  have hh : 0 ≤ (m : ℤ)*I := h.hp _ hp
  have hm : 0 < (m : ℤ) := by have := h.pair.idx.lower; omega
  exact nonneg_of_mul_nonneg_right hh hm

private theorem flip_bottom (hs : 0 < s) (hw : (b : ℤ)+s*a = d)
    (hp : Bound 1 s (m*d) P) (hf : face 1 s (m*d) P ≠ 0)
    (hh : (face 1 s (m*d) P).natDegree = m*a) :
    Bottom s 1 (m*(a : ℤ)) (m*b) (flip P) := by
  have hw' : 1*(↑(m*b : ℕ) : ℤ)+s*(↑(m*a : ℕ) : ℤ) = m*d := by
    rw [← hw]
    push_cast
    ring
  have ht : (face 1 s (m*d) P).coeff (m*a) ≠ 0 := by
    rw [← hh,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  rw [coeff_face (by decide) hw'] at ht
  have hu : s*(m*(a : ℤ))+1*(↑(m*b : ℕ) : ℤ) = m*d := by
    rw [scaled,← hw]
    ring
  refine ⟨?_,by rw [hu]; exact hp.flip_bound,?_⟩
  · rw [Tip,← Nat.cast_mul,coeff_flip]
    exact ht
  intro p hp' hline
  obtain ⟨i,j,rfl,hij⟩ := mem_flip hp'
  have he : 1*(j : ℤ)+s*i = m*d := (add_comm _ _).trans (hline.trans hu)
  have hc : (face 1 s (m*d) P).coeff i ≠ 0 := by
    rw [coeff_face (by decide) he]
    exact Finsupp.mem_support_iff.mp hij
  have hle : i ≤ m*a := (Polynomial.le_natDegree_of_ne_zero hc).trans_eq hh
  change m*b ≤ j
  apply Int.ofNat_le.mp
  linarith [mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle) hs.le]

theorem Ordinary.upper (poly : Ordinary m n P Q) (h : Chart 1 s d m n P Q B)
    (hs : 0 < s) (hw : (b : ℤ)+s*B.natDegree = d) :
    Vertex s 1 B.natDegree b m n (flip P) (flip Q) :=
  ⟨poly.flip_pair.pair,hs,flip_bottom hs hw h.bp (h.fp.ne h.hb) h.fp.degree,
    flip_bottom hs hw h.bq (h.fq.ne h.hb) h.fq.degree⟩

/-- An ordinary vertex strictly above the diagonal and off the axes.
Its coordinate sum is at most the original degree gcd g. -/
def Start (K : Type*) [Field K] (g m n : ℕ) : Prop :=
  ∃ (j b : ℕ) (r s : ℤ) (P Q : LaurentPolyY K), 0 < j ∧ j < b ∧ 2*b ≤ g+j ∧
    0 < s ∧ Ordinary m n P Q ∧ Vertex r s ((b : ℤ)-j) b m n P Q

theorem Ordinary.forces_axis {I : ℤ} {g : ℕ} (avoid : ¬ Start K g m n)
    (h : Ordinary m n P Q) (v : Vertex r s I b m n P Q) (hs : 0 < s)
    (hlt : I < (b : ℤ)) (hu : I+b ≤ g) : I = 0 := by
  have hx := h.nonneg v
  by_contra hn
  let j := b-I.toNat
  have hj : I = (b : ℤ)-j := by unfold j; omega
  rw [hj] at v
  exact avoid ⟨j,b,r,s,P,Q,by omega,by omega,by omega,hs,h,v⟩

end
end TruthMines.JacobianDegreeColumn
