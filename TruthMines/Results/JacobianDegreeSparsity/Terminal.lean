module

public import TruthMines.Results.JacobianDegreeColumn.Total


/-!
# Monotonicity of the difference of the two vertex coordinates
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDegreeSparsity

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

variable {K : Type*} [Field K] [CharZero K]
variable {m n g j b k D R E : ℕ}

/-- Nonzero roots cost R times their multiplicity in the old chart.
This is essential because the new difference is not divided by R. -/
private theorem ramified_le (hR : 0 < R) (hw : D+R*j = E*b)
    (hc : R*k ≤ b) : E*k-D ≤ j := by
  apply le_of_mul_le_mul_left _ hR
  rw [Nat.mul_sub]
  have h₁ : R*(E*k) ≤ E*b := by
    rw [mul_left_comm R]
    exact Nat.mul_le_mul_left _ hc
  have h₂ : D ≤ R*D := Nat.le_mul_of_pos_left D hR
  omega

/-- For either kind of proper cut the difference stays positive and
never increases. No upper bound on g is used. -/
private theorem smaller {s : ℤ} {P Q : LaurentPolyY K} {B : Polynomial K} {z : K}
    (h : Chart R s D m n P Q B) (he : (R : ℤ)+s = E)
    (hw : D+R*j = E*b) (hz : B.rootMultiplicity z = k)
    (hk : D < E*k) (hl : k < b) (hr : Route R E D b k z) :
    ∃ l r t, ∃ U V : LaurentPolyY K, (0 < l ∧ l ≤ j) ∧
      Vertex r t ((k : ℤ)-l) k m n U V := by
  have hR : 0 < R := by exact_mod_cast h.hr
  rcases hr with ⟨rfl,-,hs⟩ | ⟨-,hc,-⟩
  · obtain ⟨l,h₀⟩ := zero_index hw hl hk hs
    have h₁ : 0 < l := Nat.pos_of_mul_pos_left (by omega : 0 < R*l)
    have h₂ : l ≤ j := by
      have := Nat.mul_le_mul_left E hl.le
      exact le_of_mul_le_mul_left (by omega : R*l ≤ R*j) hR
    have hu : (R : ℤ)*l+D = (E : ℤ)*k := by exact_mod_cast h₀
    refine ⟨l,_,_,P,Q,⟨h₁,h₂⟩,h.at_zero ?_ hz⟩
    linear_combination -hu + (k : ℤ)*he
  let l := E*k-D
  have hu : (l : ℤ)+D = (E : ℤ)*k := by
    exact_mod_cast (Nat.sub_add_cancel hk.le : l+D = E*k)
  have ht : 1*((k : ℤ)-l)+(R+s-1)*k = D := by
    linear_combination -hu + (k : ℤ)*he
  obtain ⟨U,V,hv⟩ := h.follow ht hz
  exact ⟨l,_,_,U,V,⟨Nat.sub_pos_of_lt hk,ramified_le hR hw hc⟩,hv⟩

private theorem terminal_lt (hi : Reduced m n) (hb : 0 < b) (hj : 0 < j)
    (hd : ((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) : b < j := by
  have hm := hi.lower
  have hn := hi.second
  by_contra! h
  rw [Nat.add_mul] at hd
  rcases hd with h₁|h₁
  · have ht := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < m) hj) h₁
    have := Nat.mul_le_mul_left m h
    have := Nat.mul_le_mul hn hb
    omega
  have ht := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < n) hj) h₁
  have := Nat.mul_le_mul_left n h
  have := Nat.mul_le_mul hm hb
  omega

theorem terminal_of_start [IsAlgClosed K] (hi : Reduced m n) (hs : Start K g m n) :
    ∃ j b : ℕ, 0 < b ∧ b < j ∧ j+2 ≤ g ∧
      (((m+n)*b-1) ∣ m*j ∨ ((m+n)*b-1) ∣ n*j) := by
  by_contra hn
  let A : Barrier K m n := {
    keep := fun j b _ _ _ _ => 0 < j ∧ 0 < b ∧ j+2 ≤ g
    positive := fun h => ⟨h.1,h.2.1⟩
    terminal := fun h ht => hn ⟨_,_,h.2.1,terminal_lt hi h.2.1 h.1 ht,h.2.2,ht⟩
    slide := fun h _ _ => h
    step := by
      intro j b r s P Q R D E k u B z _ H F hE _ hw hz hk hl hr
      obtain ⟨l,a,c,U,V,⟨h₁,h₂⟩,hv⟩ := smaller F hE hw hz hk hl hr
      exact ⟨l,a,c,U,V,⟨h₁,Nat.pos_of_mul_pos_left (by omega : 0 < E*k),
        by have := H.2.2; omega⟩,hv⟩
  }
  obtain ⟨j,b,r,s,P,Q,hj,hb,hg,_,_,v⟩ := hs
  exact A.excludes ⟨hj,by omega,by omega⟩ v (slope_cap v.hr s)

end TruthMines.JacobianDegreeSparsity
