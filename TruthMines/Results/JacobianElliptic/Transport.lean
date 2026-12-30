module

public import TruthMines.Results.JacobianElliptic.Leg

/-!
# Weights between the contact and a terminal place
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}
variable {D : Contact P Q} {L : Pole P Q}

namespace Leg

variable [CharZero K]

theorem bounds (p : Leg D z L) (hf : F≠0) :
    D.wt F-D.wt P*((D.init F).rootMultiplicity z:ℤ)≤L.wt F ∧
      L.wt F≤D.wt F-D.wt P*((L.lens.initial F).natDegree:ℤ) := by
  obtain ⟨hs,he⟩ := p.retain hf
  have hw := L.sharp hf
  constructor
  · obtain ⟨x,hx,hx'⟩ := first_point hs.top he
    have h := hw.lim _ hx
    rw [p.first,p.last] at h
    simp only [LaurentPolyY.weight,one_mul,sub_mul] at h hx'
    linarith only [h,hx']
  change L.wt F≤D.wt F-D.wt P*((face L.r L.s (L.wt F) (L.f F)).natDegree:ℤ)
  obtain ⟨y,hy,hy'⟩ := top_point hw.top
  have h := hs.lim _ hy
  simp only [LaurentPolyY.weight] at h hy'
  rw [p.first,p.last] at h hy' ⊢
  linarith only [h,hy']

theorem le_order (p : Leg D z L) (hf : F≠0) :
    (L.lens.initial F).natDegree≤(D.init F).rootMultiplicity z := by
  obtain ⟨h₁,h₂⟩ := p.bounds hf
  apply Int.ofNat_le.mp
  apply le_of_mul_le_mul_left _ D.first
  linarith only [h₁,h₂]

theorem degree [IsAlgClosed K] (p : Leg D z L) (vf : Vertical P F) :
    (L.lens.initial F).natDegree=(D.init F).rootMultiplicity z := by
  obtain ⟨A,ha,G,hg⟩ := vf
  have hn : F*G≠0 := hg ▸ L.lens.base_ne ha
  have hf := left_ne_zero_of_mul hn
  have hG := right_ne_zero_of_mul hn
  obtain ⟨c,hc,hi⟩ := (D.base_top D.pn D.first ha).2
  have he : (L.lens.initial (Polynomial.aeval P A)).natDegree =
      (D.init (Polynomial.aeval P A)).rootMultiplicity z := by
    rw [L.lens.initial_eq (L.lens.base ha),(L.lens.on_base A).2,
      Polynomial.natDegree_comp,L.lens.linear,hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
        (pow_ne_zero _ (D.init_ne D.pn))),Polynomial.rootMultiplicity_C,
      mult_power (D.init_ne D.pn),D.simple p.root,zero_add]
  rw [hg,D.init_mul hf hG,L.lens.init_mul hf hG,
    Polynomial.natDegree_mul (L.lens.init_ne hf) (L.lens.init_ne hG),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (D.init_ne hf) (D.init_ne hG))] at he
  have := p.le_order hf
  have := p.le_order hG
  omega

theorem exact_weight [IsAlgClosed K] (p : Leg D z L) (vf : Vertical P F) :
    L.wt F=D.wt F-D.wt P*((D.init F).rootMultiplicity z:ℤ) := by
  have hf : F≠0 := by
    obtain ⟨A,ha,h⟩ := vf
    exact ne_zero_of_dvd_ne_zero (L.lens.base_ne ha) h
  have h := p.bounds hf
  rw [p.degree vf] at h
  exact le_antisymm h.2 h.1

end Leg

end
end TruthMines.JacobianElliptic
