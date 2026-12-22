module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Recovering an unbounded self-adjoint operator from its bounded resolvent

An injective bounded self-adjoint operator R has dense range. On its actual range,
the partial operator A defined by A(Rx)=x−Rx is self-adjoint: the adjoint equation
forces R(y+A†y)=y, so no extra adjoint-domain vectors exist. For a positive
contraction the recovered operator is nonnegative.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian

open scoped InnerProductSpace
open LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse-resolvent graph, on its maximal natural domain rather than an arbitrarily
specified dense test space. -/
def fromResolvent (R : H →L[ℂ] H) (hi : Function.Injective R) : H →ₗ.[ℂ] H where
  domain := R.toLinearMap.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap - R.toLinearMap.range.subtype

omit [CompleteSpace H] in
theorem resolvent_mem (R : H →L[ℂ] H) (hi : Function.Injective R) (x : H) :
    R x ∈ (fromResolvent R hi).domain := ⟨x, rfl⟩

omit [CompleteSpace H] in
theorem fromResolvent_apply (R : H →L[ℂ] H) (hi : Function.Injective R) (x : H) :
    fromResolvent R hi ⟨R x, resolvent_mem R hi x⟩ = x - R x := by
  let e := LinearEquiv.ofInjective R.toLinearMap hi
  change e.symm (e x) - R x = x - R x
  rw [e.symm_apply_apply]

private theorem range_dense (R : H →L[ℂ] H) (hi : Function.Injective R) (hs : IsSelfAdjoint R) :
    Dense ((fromResolvent R hi).domain : Set H) := by
  change Dense (R.toLinearMap.range : Set H)
  have hor : R.toLinearMap.rangeᗮ = ⊥ := by
    rw [R.orthogonal_range, hs.adjoint_eq]
    exact LinearMap.ker_eq_bot.mpr hi
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hor, Submodule.bot_orthogonal_eq_top])

omit [CompleteSpace H] in
/-- R(y+z)=y is exactly the graph relation z=Ay, with no prior domain condition. -/
theorem mem_graph_iff (R : H →L[ℂ] H) (hi : Function.Injective R) (y z : H) :
    (y,z) ∈ (fromResolvent R hi).graph ↔ R (y+z) = y := by
  constructor
  · intro h
    obtain ⟨v, hv, hw⟩ := ((fromResolvent R hi).mem_graph_iff).mp h
    change (v:H) = y at hv
    change fromResolvent R hi v = z at hw
    subst y
    subst z
    obtain ⟨x,hx⟩ := v.property
    have hv : v = ⟨R x, resolvent_mem R hi x⟩ := Subtype.ext hx.symm
    rw [hv, fromResolvent_apply]
    simp
  · intro h
    apply ((fromResolvent R hi).mem_graph_iff).mpr
    refine ⟨⟨R (y+z),resolvent_mem R hi _⟩, h, ?_⟩
    rw [fromResolvent_apply, h]
    abel

/-- The operator recovered from a self-adjoint injective bounded resolvent is globally
self-adjoint as a Mathlib partially defined linear operator. -/
theorem fromResolvent_selfAdjoint (R : H →L[ℂ] H) (hi : Function.Injective R)
    (hs : IsSelfAdjoint R) : IsSelfAdjoint (fromResolvent R hi) := by
  let A := fromResolvent R hi
  have hd : Dense (A.domain : Set H) := range_dense R hi hs
  have sym (x y : A.domain) : inner ℂ (A x) (y:H) = inner ℂ (x:H) (A y) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨y, hy⟩ := y
    obtain ⟨b, rfl⟩ := hy
    change inner ℂ (fromResolvent R hi _) (R b) = inner ℂ (R a) (fromResolvent R hi _)
    calc
      _ = inner ℂ (a - R a) (R b) := congrArg (fun v : H => inner ℂ v (R b)) (fromResolvent_apply R hi a)
      _ = inner ℂ (R a) (b - R b) := by
        rw [inner_sub_left, inner_sub_right]
        exact congrArg (· - inner ℂ (R a) (R b)) (hs.isSymmetric a b).symm
      _ = _ := congrArg (fun v : H => inner ℂ (R a) v) (fromResolvent_apply R hi b).symm
  change A.adjoint = A
  apply le_antisymm
  · let adj := A.adjoint_isFormalAdjoint hd
    have inv (y : A.adjoint.domain) : R (A.adjoint y + (y:H)) = (y:H) := by
      apply ext_inner_right ℂ
      intro x
      have hf := adj y ⟨R x, resolvent_mem R hi x⟩
      change inner ℂ (A.adjoint y) (R x) = inner ℂ (y:H) (fromResolvent R hi _) at hf
      rw [fromResolvent_apply, inner_sub_right] at hf
      calc
        _ = inner ℂ (A.adjoint y + (y:H)) (R x) := hs.isSymmetric _ _
        _ = _ := by rw [inner_add_left, hf]; abel
    refine ⟨fun y hy => ⟨_, inv ⟨y,hy⟩⟩, ?_⟩
    intro x y hxy
    have h := (mem_graph_iff R hi (x:H) (A.adjoint x)).mpr (by simpa [add_comm] using inv x)
    obtain ⟨v, hv, he⟩ := (A.mem_graph_iff).mp h
    have hvy : v = y := Subtype.ext (hv.trans hxy)
    simpa [hvy] using he.symm
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hd (fun x y => sym x y)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.LogHamiltonian
