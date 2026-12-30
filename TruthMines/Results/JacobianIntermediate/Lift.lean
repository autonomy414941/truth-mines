module

public import TruthMines.Results.JacobianDoubleGap.Fractions
public import TruthMines.Results.JacobianConsecutive.Turn
public import TruthMines.Results.JacobianConsecutive.Passage

/-!
# Transporting the upper weight through a change of chart
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v d j l a e i M N : ℤ} {k m n b : ℕ}
variable {P Q F G E R W T Y : LaurentPolyY K} {z c : K}

/-- A scalar multiple of an incoming weight survives the substitution.
We apply this to the weight recording the original total degree. -/
def Lift (g : LaurentPolyY K →+* LaurentPolyY K) (a b d : ℤ) : Prop :=
  ∀ {F : LaurentPolyY K} {w}, Sharp 1 a w F → Sharp 1 b (d*w) (g F)

theorem Lift.chain {f g : LaurentPolyY K →+* LaurentPolyY K}
    (hf : Lift f a i d) (hg : Lift g i j e) : Lift (g.comp f) a j (e*d) := by
  intro F w h
  rw [mul_assoc]
  exact hg (hf h)

theorem scale_sharp (hr : 0<r) (h : Sharp 1 a d F) :
    Sharp r (r*a) (r*d) F := by
  constructor
  · intro p hp
    have he := mul_le_mul_of_nonneg_left (h.lim _ hp) hr.le
    unfold weight at *
    linarith only [he]
  obtain ⟨x,hx,hw⟩ := top_point h.top
  unfold weight at hw
  exact Tip.face_ne (show Tip x (face 1 a d F).natDegree F from Finsupp.mem_support_iff.mp hx)
    hr.ne' (by linarith only [congrArg (r*·) hw])

theorem turn_lift [CharZero K] (hr : 0<r) (ha : s≤r*a) (z : K) :
    Lift (Turn.translated hr s z).f a (r+r*a-1) r := by
  intro F w h
  let k := -(r+s-1)
  have he : 1 * -k ≤ r+r*a-1 := by unfold k;omega
  change Sharp 1 (r+r*a-1) (r*w) (shearAut k z (ramify r F))
  have hh := scale_sharp hr h
  have hx := ramify_bound hh.lim
  refine ⟨hx.shear he z,?_⟩
  rw [hx.shear_face he,ramify_face hh.lim]
  rw [ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
  exact hh.top

end
end TruthMines.JacobianIntermediate
