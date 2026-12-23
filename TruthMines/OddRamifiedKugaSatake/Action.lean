module

public import TruthMines.OddRamifiedKugaSatake.Generic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The action of the correspondence followed by its transpose

This is an equality of rational two-forms on the geometric generic locus,
with a nonvanishing assertion on the input form. The trace is taken along
the full incidence fibre in each direction. The proof first identifies the
fibres as two-element finite sets and then evaluates both traces.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

open KaehlerDifferential

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- Trace the value of a function over the geometric fibre over the sextic. -/
def toSextic {M : Type*} [AddCommMonoid M] (s a u k : K)
    (f : K × K → M) (p : K × K) : M :=
  ∑ᶠ q ∈ {q : K × K | Incidence s a u k p.1 p.2 q.1 q.2}, f q

/-- Trace the value of a function over the geometric fibre over the octic. -/
def toOctic {M : Type*} [AddCommMonoid M] (s a u k : K)
    (f : K × K → M) (q : K × K) : M :=
  ∑ᶠ p ∈ {p : K × K | Incidence s a u k p.1 p.2 q.1 q.2}, f p

/-- The holomorphic candidate on the sextic, evaluated on the chart. -/
def sexticForm (B : Type*) [Field B] [Algebra B K] (t : K) (p : K × K) :
    ExteriorAlgebra K Ω[K⁄B] := planeForm B t p.1 p.2

/-- The adjoint candidate on the octic, evaluated on the chart. -/
def octicForm (B : Type*) [Field B] [Algebra B K] (t a : K) (q : K × K) :
    ExteriorAlgebra K Ω[K⁄B] := adjointForm B t a q.1 q.2

variable {s t a u k x y z v : K} [IsAlgClosed K] [CharZero K]

/-- The action in the direction with multiplier `2 - s`. -/
theorem toOctic_apply (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0)
    (ds : wedgeBase B t s = 0) (da : wedgeBase B t a = 0) (dk : wedgeBase B t k = 0)
    (dz : wedgeBase B t z ≠ 0) (hv : v ^ 2 = (2 - s) * octic a u k z) (hv₀ : v ≠ 0) :
    toOctic s a u k (sexticForm B t) (z, v) = (2 - s) • octicForm B t a (z, v) := by
  have g := good_of_variable _ dz hs ha (k := -k) (by simpa using hp)
    (by simpa [sub_eq_add_neg] using hm) ds da (by simp [dk])
  obtain ⟨S, hS, _, he⟩ := trace_sextic hs ha g ds da dk hv hv₀
  have hF : {p : K × K | Incidence s a u k p.1 p.2 z v} = ↑S := by
    ext ⟨w, b⟩
    exact (hS _ _).symm
  unfold toOctic
  change (∑ᶠ p ∈ {p : K × K | Incidence s a u k p.1 p.2 z v}, sexticForm B t p) = _
  rw [hF, finsum_mem_coe_finset]
  exact he

/-- The composite trace is a nonzero, prescribed quadratic multiplier.
No choice of a root or enumeration appears in this statement. -/
theorem composite_trace (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0)
    (ds : wedgeBase B t s = 0) (da : wedgeBase B t a = 0)
    (du : wedgeBase B t u = 0) (dk : wedgeBase B t k = 0)
    (dx : wedgeBase B t x ≠ 0) (hy : y ^ 2 = sextic a u k x) :
    sexticForm B t (x, y) ≠ 0 ∧
    toSextic s a u k (toOctic s a u k (sexticForm B t)) (x, y) =
      (2 - s) • sexticForm B t (x, y) := by
  have hy₀ : y ≠ 0 := by
    intro h
    apply sextic_ne _ dx da du dk
    rw [← hy, h]
    norm_num
  refine ⟨smul_ne_zero (inv_ne_zero hy₀) dx, ?_⟩
  have g := good_of_variable _ dx hs ha hm hp ds da dk
  obtain ⟨S, hS, _, he⟩ := trace_octic hs ha g ds da dk hy hy₀
  have hF : {q : K × K | Incidence s a u k x y q.1 q.2} = ↑S := by
    ext ⟨w, b⟩
    exact (hS _ _).symm
  change (∑ᶠ q ∈ {q : K × K | Incidence s a u k x y q.1 q.2},
    toOctic s a u k (sexticForm B t) q) = (2 - s) • planeForm B t x y
  rw [hF, finsum_mem_coe_finset, ← he, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨z, v⟩ hv
  have i := (hS _ _).mp hv
  have dz := variable_right _ dx hs ha hm hp ds da dk i.base
  exact toOctic_apply hs ha hm hp ds da dk dz i.right
    (((g.simple z i.base).nonzero hs ha i).mp hy₀)

end TruthMines.OddRamifiedKugaSatake
