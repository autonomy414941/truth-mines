module

public import TruthMines.Results.JacobianElliptic.Tangent
public import TruthMines.Results.JacobianElliptic.Contact
public import TruthMines.Results.JacobianElliptic.Secondary
public import TruthMines.Results.JacobianElliptic.Dominance

/-!
# Both orders of the derivative of a fraction at a terminal place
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

variable [CharZero K]

theorem terminal_tangent (h : IsPlanarKellerPair P Q) (L : Pole P Q)
    (hf : F≠0) (hg : G≠0) (hd : L.wt F≠L.wt G) :
    tangent P F G≠0 ∧ L.wt (tangent P F G)=L.wt F+L.wt G-L.wt Q ∧
      (L.lens.initial (tangent P F G)).natDegree=
        (L.lens.initial F).natDegree+(L.lens.initial G).natDegree := by
  obtain ⟨c,hc,he⟩ := preserves_of_pair h L.constants L.pair
  obtain ⟨hs,hi⟩ := exact_numerator L.pos L.first L.lens.linear (L.sharp hf) (L.sharp hg) hd
  have hh : numerator (L.f P) (L.f F) (L.f G)=C c*L.f (tangent P F G) := by
    rw [numerator,he,he,tangent,map_sub,map_mul,map_mul]
    ring
  have hl := terminal_level L.pair L.first (L.sharp L.lens.q_ne) L.varying L.positive
  rw [hh,hl] at hs hi
  have hn : tangent P F G≠0 := fun e => hs.ne (by rw [e,map_zero,mul_zero])
  have h₀ : Sharp L.r L.s 0 (C c) :=
    ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr hc⟩
  have h₁ := sharp_unique hs (h₀.mul (L.sharp hn))
  rw [h₁,h₀.lim.face_mul (L.sharp hn).lim,face_C,Polynomial.natDegree_C_mul hc] at hi
  rw [zero_add] at h₁
  exact ⟨hn,h₁.symm,hi⟩

def terminal (h : IsPlanarKellerPair P Q) (L : Pole P Q) : Chart K :=
  ⟨L.f,L.inj,L.constants,L.r,L.s,L.pos,preserves_of_pair h L.constants L.pair⟩

/-- Degree at infinity of a rational function's terminal initial form. -/
def terminalDegree (h : IsPlanarKellerPair P Q) (L : Pole P Q) :=
  (terminal h L).secondary Place.infinity

omit [CharZero K] in
theorem terminal_refines (h : IsPlanarKellerPair P Q) (L : Pole P Q) :
    Refines (liftWeight L.weight) (terminalDegree h L) :=
  (terminal h L).secondary_refines _

theorem terminal_degree_inc (h : IsPlanarKellerPair P Q) (L : Pole P Q) (hf : F≠0) :
    terminalDegree h L (inc F)=(L.lens.initial F).natDegree :=
  (terminal h L).secondary_inc Place.infinity hf

omit [CharZero K] in
theorem tangent_eq (P F : MvPolynomial (Fin 2) K) (hg : G≠0)
    (he : x=inc F/inc G) : inc (tangent P F G)=inc G^2*diff P x := by
  have e : inc G*x=inc F := (mul_comm _ _).trans ((eq_div_iff (inc_ne hg)).mp he)
  have hx := diff_eq P hg e
  rw [tangent,map_sub,map_mul,map_mul]
  linear_combination -inc G*hx+inc (jacobianBracket P G)*e

end
end TruthMines.JacobianElliptic
