module

public import TruthMines.Results.JacobianIntermediate.Start
public import TruthMines.Results.JacobianIntermediate.Base

/-!
# Charts with an upper weight recording every total degree
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

/-- A Newton chart, from total degree to a face over the P-line.
The chart is allowed even when Q is bounded. -/
structure Route (P Q : MvPolynomial (Fin 2) K) where
  f : MvPolynomial (Fin 2) K →+* LaurentPolyY K
  inj : Function.Injective f
  constants : ∀ c, f (MvPolynomial.C c) = C c
  pair : Pair 2 3 (f P) (f Q)
  r : ℤ
  s : ℤ
  t : ℤ
  a : ℤ
  pos : 0<r
  scale : 0<a
  cap : s≤r*t
  upper : ∀ {X}, X≠0 → Sharp 1 t (a*X.totalDegree) (f X)
  first : Sharp r s 0 (f P)
  varying : 0<(face r s 0 (f P)).natDegree

namespace Route

variable (L : Route P Q)

def wt (F : MvPolynomial (Fin 2) K) := vWeight L.r L.s (L.f F)

theorem sharp (hf : F≠0) : Sharp L.r L.s (L.wt F) (L.f F) :=
  sharp_exact L.pos.ne' L.s ((map_ne_zero_iff L.f L.inj).mpr hf)

theorem wt_mul (hf : F≠0) (hg : G≠0) : L.wt (F*G)=L.wt F+L.wt G := by
  rw [wt,map_mul,wt_sharp ((L.sharp hf).mul (L.sharp hg))]

theorem wt_pow (hf : F≠0) (n : ℕ) : L.wt (F^n)=↑n*L.wt F := by
  rw [wt,map_pow,wt_sharp ((L.sharp hf).pow n)]

theorem on_base (B : Polynomial K) :
    Bound L.r L.s 0 (L.f (Polynomial.aeval P B)) ∧
    face L.r L.s 0 (L.f (Polynomial.aeval P B))=B.comp (face L.r L.s 0 (L.f P)) :=
  map_over L.constants L.first B

theorem base (hb : B≠0) : Sharp L.r L.s 0 (L.f (Polynomial.aeval P B)) := by
  refine ⟨(L.on_base B).1,?_⟩
  rw [(L.on_base B).2]
  intro he
  obtain ⟨_,hh⟩ := (Polynomial.comp_eq_zero_iff.mp he).resolve_left hb
  have h := congrArg Polynomial.natDegree hh
  rw [Polynomial.natDegree_C] at h
  exact L.varying.ne' h

theorem base_wt (hb : B≠0) : L.wt (Polynomial.aeval P B)=0 := wt_sharp (L.base hb)

end Route

/-- A route ending at a pole of Q. -/
structure Pole (P Q : MvPolynomial (Fin 2) K) extends Route P Q where
  positive : 0<toRoute.wt Q

namespace Pole
variable (L : Pole P Q)

theorem nonzero : L.f Q≠0 := by
  have h := L.positive
  intro he
  simp [Route.wt, he,vWeight] at h

def lens [CharZero K] : Lens P Q :=
  let hq := sharp_exact L.pos.ne' L.s L.nonzero
  let h := degrees_at_zero L.pair L.first L.varying L.positive hq
  ⟨L.f,L.inj,L.constants,L.r,L.s,_,L.pos,L.positive,L.first,hq,h.1,h.2⟩

end Pole

end
end TruthMines.JacobianIntermediate
