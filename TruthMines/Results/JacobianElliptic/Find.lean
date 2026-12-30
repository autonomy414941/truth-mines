module

public import TruthMines.Results.JacobianElliptic.Contact
public import TruthMines.Results.JacobianElliptic.Nonunit

/-!
# Finding a balanced contact at which the multiplier vanishes
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}

variable [CharZero K] [IsAlgClosed K]

theorem find_contact (h : IsPlanarKellerPair P Q)
    (hp : 2<P.totalDegree+Q.totalDegree)
    (hm : 0<m) (hn : 0<n) (he : n*P.totalDegree=m*Q.totalDegree)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T)) :
    ∃ D : Contact P Q, ↑n*D.wt P=↑m*D.wt Q ∧ 0<(D.init T).rootMultiplicity 0 := by
  have ht := (map_ne_zero_iff _ inc_inj).mp f.tn
  obtain ⟨L,Z,hZ,hu,hv⟩ := visible h ht (f.vertical h) (f.nonunit h)
  have hp' : P≠0 := by simpa using fiber_ne h 0
  have hq := L.lens.q_ne
  have he' : (↑n:ℤ)*P.totalDegree=↑m*Q.totalDegree := by exact_mod_cast he
  have hw : (P^n).totalDegree=(Q^m).totalDegree := by
    apply Int.ofNat_inj.mp
    change totalWeight.val (P^n)=totalWeight.val (Q^m)
    rw [WeightFn.pow _ hp',WeightFn.pow _ hq]
    exact he'
  have hl : L.wt (P^n)<L.wt (Q^m) := by
    rw [L.wt_pow hp',L.wt_pow hq,show L.wt P=0 from wt_sharp L.first,mul_zero]
    exact mul_pos (by exact_mod_cast hm) L.positive
  obtain ⟨r,s,w,hr,hs,hs',h₁,h₂,h₃⟩ :=
    L.meeting (pow_ne_zero n hp') (pow_ne_zero m hq) hw hl
  rw [map_pow] at h₁ h₂
  rw [map_pow,map_pow] at h₃
  have hP := sharp_exact hr.ne' s L.first.ne
  have hQ := sharp_exact hr.ne' s L.nonzero
  obtain ⟨hd,hn',hz⟩ := above_zero L.pos hr hs L.first L.varying hP
  have hj := higher_pos L.pos hr hs.le (L.sharp hq) L.positive
  obtain ⟨heq,heq'⟩ := power_level L.pair hP hQ hd hj h₁ h₂ h₃.ne'
  have hu' : vWeight 1 L.t (L.f P^n)=vWeight 1 L.t (L.f Q^m) := by
    rw [wt_sharp ((L.upper hp').pow n),wt_sharp ((L.upper hq).pow m)]
    linear_combination L.a*he'
  have hb := proportional hr (below_upper h L hp hr hs' heq') hP hQ hd hj heq' hn'
    hn heq hu' L.pair
  have hz' : Z≠0 := fun e => hZ.ne' (by rw [e,MvPolynomial.totalDegree_zero])
  obtain ⟨hh,hc⟩ := unit_face hu (L.upper hz') (mul_pos L.scale (by exact_mod_cast hZ)) hr s
  let C : Chart K := ⟨L.f,L.inj,L.constants,r,s,hr,preserves_of_pair h L.constants L.pair⟩
  let D : Contact P Q := ⟨C,h,L.pair,hd,hj,heq',hn',hz,hb,L.t,L.a,L.scale,hs',L.upper,Z,hh,hc⟩
  exact ⟨D,heq,visible_above L.pos hr hs (L.sharp ht)
    (sharp_exact hr.ne' s (L.sharp ht).ne) hv⟩

end
end TruthMines.JacobianElliptic
