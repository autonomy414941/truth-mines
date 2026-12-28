module

public import TruthMines.Results.JacobianIntermediate.Fraction
public import TruthMines.Results.JacobianIntermediate.Form

/-!
# Clearing finitely many coefficients in the base field
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {D E' : Polynomial K} {z c : K} {A B : ℕ → Polynomial K}
variable {x y t u v : Plane K}
variable {a b e g : Polynomial (ground P)}

/-- Coefficient i of a, after multiplication by D(P), is Aᵢ(P). -/
def Clears (a : Polynomial (ground P)) (d : ℕ) (D : Polynomial K)
    (A : ℕ → Polynomial K) : Prop :=
  ∀ i ≤ d, inc (Polynomial.aeval P (A i)) =
    inc (Polynomial.aeval P D)*(a.coeff i:Plane K)

theorem Clears.mul (h : Clears a d D A) (E : Polynomial K) :
    Clears a d (E*D) (fun i => E*A i) := by
  intro i hi
  rw [map_mul,map_mul,h i hi,map_mul,map_mul,mul_assoc]

theorem Clears.nonzero (L : Lens P Q) (h : Clears a d D A) (hd : D≠0)
    {i : ℕ} (hi : i≤d) (ha : a.coeff i≠0) : A i≠0 := by
  have hn := inc_ne (L.base_ne hd)
  have hx : (a.coeff i:Plane K)≠0 := fun e => ha (Subtype.ext e)
  intro e
  have hh := h i hi
  rw [e,map_zero,map_zero] at hh
  exact mul_ne_zero hn hx hh.symm

private theorem clear_scalar (L : Lens P Q) (u : ground P) :
    ∃ r s : Polynomial K, s≠0 ∧ inc (Polynomial.aeval P r)=inc (Polynomial.aeval P s)*(u:Plane K) := by
  by_cases he : (u:Plane K)=0
  · exact ⟨0,1,one_ne_zero,by rw [map_zero,map_zero,he,mul_zero]⟩
  obtain ⟨r,s,_,hs,h⟩ := base_fraction he u.property
  exact ⟨r,s,hs,by rw [mul_comm];exact ((eq_div_iff (inc_ne (L.base_ne hs))).mp h).symm⟩

theorem clear_one (L : Lens P Q) (a : Polynomial (ground P)) (d : ℕ) :
    ∃ D A, D≠0 ∧ Clears a d D A := by
  classical
  choose r s hs h using fun i => clear_scalar L (a.coeff i)
  let D := ∏ i ∈ Finset.range (d+1), s i
  have hd : D≠0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs i
  have h' (i : ℕ) : ∃ b : Polynomial K, i≤d →
      inc (Polynomial.aeval P b) = inc (Polynomial.aeval P D)*(a.coeff i:Plane K) := by
    by_cases hi : i≤d
    · obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem s
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      change D=s i*c at hc
      exact ⟨r i*c,fun _ => by rw [hc,map_mul,map_mul,h i,map_mul,map_mul];ring⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose A ha using h'
  exact ⟨_,_,hd,ha⟩

theorem clear_two (L : Lens P Q) (a b : Polynomial (ground P)) (d : ℕ) :
    ∃ D A B, D≠0 ∧ Clears a d D A ∧ Clears b d D B := by
  obtain ⟨E,A,he,ha⟩ := clear_one L a d
  obtain ⟨D,B,hd,hb⟩ := clear_one L b d
  exact ⟨D*E,_,(fun i => E*B i),mul_ne_zero hd he,ha.mul D,by rw [mul_comm];exact hb.mul E⟩

end
end TruthMines.JacobianIntermediate
