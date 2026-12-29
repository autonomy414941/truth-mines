module

public import TruthMines.Results.JacobianElliptic.Small
public import TruthMines.Results.JacobianElliptic.Shear

/-!
# Reduced degrees over an algebraically closed field
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}
variable {A B : Polynomial K} {m n g : ℕ} {T : MvPolynomial (Fin 2) K}

variable [CharZero K] [IsAlgClosed K]

theorem Contact.restrict (D : Contact P Q)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (ht : 0<(D.init T).rootMultiplicity 0)
    (hm : 2≤m) (hc : m.Coprime n) (he : (n:ℤ)*D.wt P=(m:ℤ)*D.wt Q) :
    (m=2 ∨ m=3) ∧ ∃ k : ℕ, 0<k ∧ 1+k*m ∣ n := by
  have ha : m ∣ (D.init P).natDegree := by
    apply ratio_dvd (b:=(D.init Q).natDegree) hc
    apply mul_left_cancel₀ D.first.ne'
    linear_combination ((D.init P).natDegree:ℤ)*he-(m:ℤ)*D.balance
  have hh := D.height_dvd f (hm.trans (Nat.le_of_dvd D.varying ha))
  obtain ⟨L,p⟩ := D.follow D.origin
  have hq := p.divides f D.qn
  rw [p.weight] at hq
  exact restriction hm D.varying ht ha hc he D.first D.second (D.height_pos f) hh hq
    (D.last_dvd f D.origin) (D.size f ht)

theorem excludes_linear (h : IsPlanarKellerPair P Q)
    (ha : a∈ground P) (hb : b∈ground P) (he : Presents P a b) : 1<P.totalDegree := by
  obtain ⟨_,_,_,_,_,f,hm⟩ := minimal_model h ha hb he
  exact f.toFlow.nonlinear h hm f.nonsingular

theorem closed_case (h : IsPlanarKellerPair P Q)
    (ha : a∈ground P) (hb : b∈ground P) (he : Presents P a b)
    (hp : P.totalDegree=g*m) (hq : Q.totalDegree=g*n)
    (hc : m.Coprime n) (hm : 2≤m) (hn : 0<n) :
    (m=2 ∨ m=3) ∧ ∃ k : ℕ, 0<k ∧ 1+k*m ∣ n := by
  obtain ⟨A,B,x,y,t,f,hminimal⟩ := minimal_model h ha hb he
  obtain ⟨T,_,rfl⟩ := f.toFlow.polynomial h hminimal f.nonsingular
  have h₁ := f.toFlow.nonlinear h hminimal f.nonsingular
  have h₂ := (degrees_positive h).2
  have h₃ : n*P.totalDegree=m*Q.totalDegree := by rw [hp,hq];ring
  obtain ⟨D,hr,ht⟩ := find_contact h (by omega) (by omega) hn h₃ f
  exact D.restrict f ht hm hc hr

end
end TruthMines.JacobianElliptic
