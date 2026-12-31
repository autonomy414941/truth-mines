module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Coefficients
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Cohomology
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Transgression
import Mathlib.Tactic.Abel

/-!
# Obstruction cycles for arbitrary small extensions

Choose any lift x of a Maurer–Cartan representative. Its defect
d x + x² is in the extended Lie ideal up to coefficients in J. In
the quotient by the Lie ideal this is precisely a J-valued error.
The Bianchi identity proves closedness modulo that ideal, so every
scalar component defines a class in H².
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]

/-- The small-extension condition. Usually m is the maximal ideal of
a local Artin K-algebra B. Neither locality nor finite dimension is
needed for the obstruction calculation. -/
structure Small (m J : Ideal B) : Prop where
  le : J ≤ m
  annihilated : m * J = ⊥

namespace Pair

variable (P : Pair K R)

/-- The defect of the Maurer–Cartan equation, on a representative. -/
def defect (x : B ⊗[K] R) : B ⊗[K] R := P.D.lTensor B x + x*x

/-- A Maurer–Cartan representative for the quotient DG Lie algebra
with coefficients in the specified ideal. -/
def MaurerCartan (m : Ideal B) (x : B ⊗[K] R) : Prop :=
  x ∈ coefficients m (P.degree 1) ∧ P.defect x ∈ coefficients (⊤ : Ideal B) P.I

/-- A lift of a solution over B/J as a degree-one cochain over B. -/
structure Lift (P : Pair K R) (m J : Ideal B) (x : B ⊗[K] R) : Prop where
  small : Small m J
  point : x ∈ coefficients m (P.degree 1)
  equation : P.defect x ∈ coefficients (⊤ : Ideal B) P.I ⊔
    coefficients J (⊤ : Submodule K R)

variable {m J : Ideal B} {x : B ⊗[K] R}

theorem defect_degree (hx : x ∈ coefficients m (P.degree 1)) :
    P.defect x ∈ coefficients m (P.degree 2) := by
  refine Submodule.add_mem _ (coefficients.map_mem P.D (P.raises 1) hx) ?_
  exact coefficients.mono Ideal.mul_le_right le_rfl
    (coefficients.mul hx hx (fun _ ha _ hb => SetLike.mul_mem_graded ha hb))

theorem oddB (hx : x ∈ coefficients m (P.degree 1)) : P.signB B x = -x := by
  apply coefficients.induction hx
  · intro b _ z hz
    rw [signB_tmul, P.sign_one hz, tmul_neg]
  · intro a b ha hb
    rw [map_add,ha,hb,neg_add]

theorem signB_mem {v : B ⊗[K] R} (hv : v ∈ coefficients J (⊤ : Submodule K R)) :
    P.signB B v ∈ coefficients J (⊤ : Submodule K R) := by
  apply coefficients.induction hv
  · intro b hb z _
    rw [signB_tmul]
    exact coefficients.tmul hb Submodule.mem_top
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem odd_bracket (hx : x ∈ coefficients m (P.degree 1))
    {v : B ⊗[K] R} (hv : v ∈ coefficients (⊤ : Ideal B) P.I) :
    P.signB B v * x - x * v ∈ coefficients (⊤ : Ideal B) P.I := by
  apply coefficients.induction hx
  · intro b _ u hu
    apply coefficients.induction hv
    · intro c _ w hw
      have he : P.s w * u - u * w ∈ P.I := by
        simpa [bracket,neg_sub] using P.I.neg_mem (P.lie 1 u hu w hw)
      rw [signB_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm c b, ← tmul_sub]
      exact coefficients.tmul Submodule.mem_top he
    · intro a e ha he
      rw [map_add, add_mul, mul_add, add_sub_add_comm]
      exact Submodule.add_mem _ ha he
  · intro a b ha hb
    rw [mul_add, add_mul, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

theorem curvature_mem (B : Type*) [CommRing B] [Algebra K B] :
    P.curvatureB B ∈ coefficients (⊤ : Ideal B) P.I :=
  coefficients.tmul Submodule.mem_top P.contains

theorem twist_defect (x : B ⊗[K] R) :
    twist (P.D.lTensor B).toAddMonoidHom (P.curvatureB B) x =
      P.curvatureB B + P.defect x := add_assoc _ _ _

theorem bianchi (hx : x ∈ coefficients m (P.degree 1)) :
    P.D.lTensor B (P.defect x) =
      P.signB B (P.curvatureB B + P.defect x) * x - x * (P.curvatureB B + P.defect x) := by
  have h := (P.curvedB B).twist_bianchi (a := x) (P.oddB hx)
  have e := (P.curvedB B).twist_even (a := x) (P.oddB hx)
  rw [P.twist_defect] at h e
  rw [show P.signB B _ = _ from e]
  change P.D.lTensor B (_ + _) = _ at h
  rwa [map_add, show P.D.lTensor B (P.curvatureB B) = 0 from (P.curvedB B).bianchi,
    zero_add] at h

variable {P}

namespace Lift

theorem closed (h : P.Lift m J x) :
    P.D.lTensor B (P.defect x) ∈ coefficients (⊤ : Ideal B) P.I := by
  obtain ⟨v,hv,z,hz,he⟩ := Submodule.mem_sup.mp h.equation
  rw [P.bianchi h.point, ← he, ← add_assoc, map_add, add_mul, mul_add,
    coefficients.kill (show J * m = ⊥ by rw [mul_comm,h.small.annihilated])
      (P.signB_mem hz) h.point, coefficients.kill h.small.annihilated h.point hz,
    add_zero,add_zero]
  exact P.odd_bracket h.point (Submodule.add_mem _ (P.curvature_mem B) hv)

/-- Coefficients of the actual lifted defect, without choosing a
splitting of the vector spaces or of the curved Lie pair. -/
def cycle (h : P.Lift m J x) (l : B →ₗ[K] K) : P.lieQuotient.cycles 2 :=
  ⟨extract B l (P.defect x), coefficients.extract_mem l (P.defect_degree h.point), by
    change P.D (extract B l (P.defect x)) ∈ P.I
    rw [← extract_lTensor]
    exact coefficients.extract_mem l h.closed⟩

/-- The obstruction class in a scalar direction of the small ideal. -/
def obstruction (h : P.Lift m J x) (l : B →ₗ[K] K) : P.lieQuotient.H 2 :=
  P.lieQuotient.toH 2 (h.cycle l)

end Lift
end Pair
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
