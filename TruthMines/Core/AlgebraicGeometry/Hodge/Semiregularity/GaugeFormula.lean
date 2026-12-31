module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Canonicity
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Reduction
import Mathlib.Tactic.NoncommRing
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Unipotent changes of frame for curved algebras

Use the equation y(1+b) = (1+b)x − db for a gauge change from x
to y. This works over any nilpotent parameter ideal. In particular
1+b can be the finite exponential of a degree-zero cochain.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {P : Pair K R} {m : Ideal B} {x y b : B ⊗[K] R}

theorem power_zero_degree (hb : b ∈ coefficients m (P.degree 0)) (n : ℕ) :
    b ^ n ∈ coefficients (m^n) (P.degree 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact coefficients.tmul (b := 1) (x := 1) (by simp) (SetLike.one_mem_graded _)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact coefficients.mul ih hb (fun _ h _ g => SetLike.mul_mem_graded h g)

theorem nilpotent_zero_degree (hb : b ∈ coefficients m (P.degree 0)) (hm : IsNilpotent m) :
    IsNilpotent b := by
  obtain ⟨n,hn⟩ := hm
  refine ⟨n, ?_⟩
  have h := power_zero_degree hb n
  rw [hn] at h
  apply coefficients.induction (p := fun a => a = 0) h
  · intro a ha z _
    have e : a = 0 := ha
    rw [e,zero_tmul]
  · intro c d hc hd
    rw [hc,hd,add_zero]

theorem signB_zero_degree (hb : b ∈ coefficients m (P.degree 0)) :
    P.signB B b = b := by
  apply coefficients.induction hb
  · intro c _ a ha
    rw [signB_tmul,P.parity 0 _ ha,ite_eq_left (by decide : Even (0:ℤ))]
  · intro c d hc hd
    rw [map_add,hc,hd]

/-- A unipotent representative of a gauge transformation. -/
def Change (P : Pair K R) (b x y : B ⊗[K] R) : Prop :=
  y * (1+b) = (1+b) * x - P.D.lTensor B b

private theorem right_cancel (hn : IsNilpotent b) {u v : B ⊗[K] R}
    (h : u * (1+b) = v * (1+b)) : u = v :=
  hn.isUnit_one_add.mul_right_cancel h

theorem Change.unique (hn : IsNilpotent b) {z : B ⊗[K] R}
    (h : P.Change b x y) (h' : P.Change b x z) : y = z :=
  right_cancel hn (h.trans h'.symm)

theorem change_exists (hb : b ∈ coefficients m (P.degree 0))
    (hx : x ∈ coefficients m (P.degree 1)) (hn : IsNilpotent b) :
    ∃ y ∈ coefficients m (P.degree 1), P.Change b x y := by
  let a := (1+b) * x - P.D.lTensor B b
  have ha : a ∈ coefficients m (P.degree 1) := by
    unfold a
    rw [add_mul, one_mul]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hx
      (coefficients.mono Ideal.mul_le_left le_rfl
        (coefficients.mul hb hx (fun _ u _ v => SetLike.mul_mem_graded u v))))
      (coefficients.map_mem P.D (P.raises 0) hb)
  have aux (n : ℕ) : ∃ y ∈ coefficients m (P.degree 1), y * (1+b) = a - a*(-b)^n := by
    induction n with
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,e⟩ := ih
      refine ⟨a-y*b, Submodule.sub_mem _ ha
        (coefficients.mono Ideal.mul_le_left le_rfl
          (coefficients.mul hy hb (fun _ u _ v => SetLike.mul_mem_graded u v))),?_⟩
      rw [pow_succ, show (a-y*b)*(1+b) = a + (a-y*(1+b))*b by noncomm_ring, e]
      noncomm_ring
  obtain ⟨n,h⟩ := hn.neg
  obtain ⟨y,hy,e⟩ := aux n
  rw [h,mul_zero,sub_zero] at e
  exact ⟨y,hy,e⟩

/-- Transformation of the full curvature, including the curvature
of the starting connection. -/
theorem Change.intertwine (h : P.Change b x y) (hb : b ∈ coefficients m (P.degree 0))
    (hy : y ∈ coefficients m (P.degree 1)) :
    (P.curvatureB B + P.defect y) * (1+b) =
      (1+b) * (P.curvatureB B + P.defect x) := by
  unfold Change at h
  have he := congrArg (P.D.lTensor B) h
  have ho : P.D.lTensor B (1+b) = P.D.lTensor B b := by
    have e : P.D.lTensor B 1 = 0 := by
      have e := P.leibnizB B (1 : B ⊗[K] R) 1
      simpa using e.symm
    rw [map_add, e, zero_add]
  have hs : P.signB B (1+b) = 1+b := by rw [map_add,map_one,signB_zero_degree hb]
  rw [P.leibnizB B, P.oddB hy, ho, map_sub, P.leibnizB B, ho, hs,
    show P.D.lTensor B (P.D.lTensor B b) = _ from (P.curvedB B).square b] at he
  have e : P.D.lTensor B y * (1+b) =
      P.D.lTensor B b * x + (1+b) * P.D.lTensor B x -
      (P.curvatureB B * b - b * P.curvatureB B) - (-y * P.D.lTensor B b) :=
    eq_sub_of_add_eq he
  unfold defect
  rw [add_mul,add_mul,e,mul_assoc y y,h,mul_sub y,← mul_assoc y (1+b) x,h]
  noncomm_ring

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
