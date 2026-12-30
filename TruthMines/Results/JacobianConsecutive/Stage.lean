module

public import TruthMines.Results.JacobianConsecutive.Tools
public import TruthMines.Results.JacobianDegreeColumn.Selection


/-!
# Positive basic weights before the constant-bracket face
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

/-- A strict face in the tree. The sum r+s can be nonpositive on
the branches ending with basic weight zero. -/
structure Stage (m b : ℕ) (r s d : ℤ) (P Q : LaurentPolyY K) (B : Polynomial K) : Prop where
  pair : Pair m (m+1) P Q
  hr : 0 < r
  hg : r.gcd s = 1
  hd : 0 < d
  hp : Bound r s (m*d) P
  hq : Bound r s ((m+1)*d) Q
  fp : Power r s d m P B
  fq : Power r s d (m+1) Q B
  hb : B ≠ 0
  deg : B.natDegree = b
  pos : 0 < b
  size : r ≤ b
  budget : (r+s)*b ≤ d+r*(m-1)
  cop : ∀ l : ℕ, 0 < l → r*(2*l) ≤ (r+s)*b-d → m.Coprime l
  unit_tip : b=1 → r+s-d ≤ m-2
  aux : 0 < r+s → Chart r s d m (m+1) P Q B

variable {m b k : ℕ} {r s u v d D I : ℤ} {P Q H : LaurentPolyY K}
variable {B : Polynomial K} {z : K} {a : ℕ → K}

theorem Stage.hm (h : Stage m b r s d P Q B) : 2 ≤ m := h.pair.idx.lower

theorem Stage.room (h : Stage m b r s d P Q B) : r+s-d ≤ m-2 := by
  have hb := h.pos
  by_cases hb' : b = 1
  · exact h.unit_tip hb'
  have hx := mul_le_mul_of_nonneg_right h.size (show (0:ℤ) ≤ m-1 by have := h.hm; omega)
  have ht := mul_lt_mul_of_pos_right (show (1:ℤ) < b by omega) h.hd
  have : r+s-d < m-1 := by
    apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg b)
    linarith [h.budget]
  omega

theorem Stage.margin (h : Stage m b r s d P Q B) : r+s ≤ m*d := by
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ d by have := h.hd; omega)
    (show (0:ℤ) ≤ m-1 by have := h.hm; omega)
  linarith [h.room]

theorem Stage.dp (h : Stage m b r s d P Q B) :
    (face r s (m*d) P).natDegree = m*b := h.fp.degree.trans (by rw [h.deg])

variable [CharZero K]

theorem face_cost {N : ℤ} (hr : 0 < r) (hg : r.gcd s = 1)
    (hp : Power r s N m P B) (hm : 0 < m) (hb : B ≠ 0) (hz : z ≠ 0) :
    r * B.rootMultiplicity z ≤ (B.natDegree:ℤ) := by
  obtain ⟨R,rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
  have hN : 0 < R := by omega
  let F := face R s (m*N) P
  have hF : F ≠ 0 := hp.ne hb
  have hsp : ∀ i, F.coeff i ≠ 0 → R ∣ i-F.natTrailingDegree := by
    intro i hi
    have ht : F.coeff F.natTrailingDegree ≠ 0 :=
      Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hF
    obtain ⟨x,_,hx⟩ := point_of_face_coeff hi
    obtain ⟨y,_,hy⟩ := point_of_face_coeff ht
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub (Polynomial.natTrailingDegree_le_of_ne_zero hi)]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left
      ⟨y-x,by linear_combination hx-hy⟩
  have hc := Polynomial.natDegree_le_of_dvd (binomial_dvd hN hz hF hsp) hF
  unfold F at hc
  rw [hp.degree,Polynomial.natDegree_pow,hp.mult hb,degree_binomial hN,mul_assoc] at hc
  have := le_of_mul_le_mul_left hc hm
  rw [mul_comm]
  exact_mod_cast this

theorem Stage.cost (h : Stage m b r s d P Q B) (hz : z ≠ 0) :
    r*B.rootMultiplicity z ≤ (b:ℤ) := by
  rw [← h.deg]
  exact face_cost h.hr h.hg h.fp (by have := h.hm; omega) h.hb hz

theorem Stage.high [IsAlgClosed K] (h : Stage m b r s d P Q B)
    (hh : d < (r+s)*b) : ∃ z : K, d < (r+s)*B.rootMultiplicity z := by
  have he : 0 < r+s :=
    pos_of_mul_pos_left (h.hd.trans hh) (Int.natCast_nonneg b)
  obtain ⟨_,_,hT,_⟩ := (h.aux he).aux
  exact hT.high (by rw [h.deg]; exact hh.le)

end
end TruthMines.JacobianConsecutive
