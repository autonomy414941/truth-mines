module

public import TruthMines.Results.JacobianDoubleGap.Transfer
public import TruthMines.Results.JacobianConsecutive.Follow

/-!
# Strict faces with a doubled budget
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m b k n : ℕ} {r s u v d D i w j : ℤ}
variable {P Q H V F G R T Y Z : LaurentPolyY K}
variable {B I J : Polynomial K} {z : K} {x y : RatY K}

/-- Arithmetic and geometric invariants carried along each strict face.
The basic degree of the second coordinate is 2m+1. -/
structure Strict (m b : ℕ) (r s d : ℤ) (P Q : LaurentPolyY K) (B : Polynomial K) : Prop where
  pair : Pair m (2*m+1) P Q
  hm : 3≤m
  hr : 0<r
  hg : r.gcd s=1
  hd : 0<d
  hp : Bound r s (m*d) P
  hq : Bound r s (2*(m*d)+d) Q
  fp : Power r s d m P B
  fq : Power r s d (2*m+1) Q B
  hb : B≠0
  deg : B.natDegree=b
  pos : 0<b
  size : r≤b
  budget : 2*((r+s)*b-d)≤r*(m-1)
  cop : ∀ l : ℕ, 0<l → r*(3*l)≤(r+s)*b-d → m.Coprime l
  aux : 0<r+s → Chart r s d m (2*m+1) P Q B

theorem Strict.room (h : Strict m b r s d P Q B) : 2*(r+s-d)≤m-1 := by
  have hb := h.pos
  have hx := mul_le_mul_of_nonneg_right h.size (show (0:ℤ)≤m-1 by have := h.hm;omega)
  have ht := mul_le_mul_of_nonneg_right (show (1:ℤ)≤b by omega) h.hd.le
  apply le_of_mul_le_mul_right _ (show (0:ℤ)<b by omega)
  linarith only [ht,hx,h.budget]

theorem Strict.margin (h : Strict m b r s d P Q B) : r+s<m*d := by
  have hx := mul_le_mul_of_nonneg_left (show 1≤d by have := h.hd;omega)
    (show (0:ℤ)≤m-1 by have := h.hm;omega)
  have hm : (3:ℤ)≤m := by exact_mod_cast h.hm
  linarith [h.room]

theorem Strict.dp (h : Strict m b r s d P Q B) :
    (face r s (m*d) P).natDegree=m*b := h.fp.degree.trans (by rw [h.deg])

theorem Strict.cost [CharZero K] (h : Strict m b r s d P Q B) (hz : z≠0) :
    r*B.rootMultiplicity z ≤ (b:ℤ) := by
  rw [← h.deg]
  exact face_cost h.hr h.hg h.fp (by have := h.hm;omega) h.hb hz

theorem Strict.high [CharZero K] [IsAlgClosed K] (h : Strict m b r s d P Q B)
    (hh : d < (r+s)*b) : ∃ z : K, d < (r+s)*B.rootMultiplicity z := by
  have he : 0<r+s := pos_of_mul_pos_left (h.hd.trans hh) (Int.natCast_nonneg b)
  obtain ⟨_,_,hT,_⟩ := (h.aux he).aux
  exact hT.high (by rw [h.deg];exact hh.le)

/-- After choosing a root, the incoming common vertex has coordinates (i,b). -/
structure Entry (m b : ℕ) (u v D i : ℤ) (P Q : LaurentPolyY K) : Prop where
  turn : Vertex u v i b m (2*m+1) P Q
  ht : u*i+v*b=D
  hm : 3≤m
  pos : 0<b
  hd : 0<D
  budget : 2*((b:ℤ)-i)≤m-1
  cop : ∀ l : ℕ, 0<l → (3:ℤ)*l≤b-i → m.Coprime l
  unit_tip : b=1 → 2*(u+v-D)≤m-1

theorem Entry.hu (h : Entry m b u v D i P Q) : 0<u := h.turn.hr

theorem Entry.hp (h : Entry m b u v D i P Q) : Bound u v (m*D) P := by
  simpa only [scaled,h.ht] using h.turn.p.bound

theorem Entry.angle (h : Entry m b u v D i P Q)
    (he : r*i+s*b=d) : r*D-u*d=(r*v-u*s)*b := by rw [← h.ht,← he];ring

end
end TruthMines.JacobianDoubleGap
