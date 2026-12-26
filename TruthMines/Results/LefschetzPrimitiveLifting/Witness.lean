module

public import TruthMines.Results.LefschetzPrimitiveLifting.Primitive

/-! Trace tests from commutators annihilate all ambient primitive lifts. -/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Equiv
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K]

theorem trace_from_bracket {U : Type*} [AddCommGroup U] [Module K U]
    (D : Subalgebra K (End K U)) {g b a y v : End K U} (ha : a ∈ D)
    (hg : ⁅g, b⁆ = a) (hy : ⁅g, y⁆ = 0) (hv : v - y ∈ traceAnnihilator D) :
    trace K U (a * v) = 0 := by
  have h0 : trace K U (a * y) = 0 := by
    rw [← hg, ← lie_skew, neg_mul, map_neg, trace_lie_mul_eq, hy, mul_zero, map_zero, neg_zero]
  have hh := hv a ha
  rw [trace_mul_comm, mul_sub, map_sub, h0, sub_zero] at hh
  exact hh

end
end TruthMines.Results.LefschetzPrimitiveLifting
