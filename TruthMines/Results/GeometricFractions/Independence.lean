module

public import TruthMines.Results.GeometricFractions.Profiles
public import TruthMines.Results.GeometricFractions.PrefixGrowth
public import TruthMines.Results.GeometricFractions.Transport

/-!
# Independence from a single separating profile
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions

variable {a : ℤ} {I K : Type} [Field K] {u : ℕ → ℕ} {d : I → ℕ → ℤ}

namespace LimitProfile

variable (s : LimitProfile u a d)

def window (r : Root a K) (hu : Spaced u) (hd : ∀ i, Sparse u a (d i))
    {y : I → ℕ → ℝ} (hy : ∀ i, Expansion (d i) (y i)) :
    Window r.σ (s.pattern r) where
  z j n := r.ratio ^ gap u (s.p n+j)
  x j i n := coordinate r (y i (u (s.p n+j)+1))
  small j := small_ratio r hu ((tendsto_add_atTop_nat j).comp s.tends)
  bounded _ i _ := abs_coordinate r ((hy i).range _)
  next j := by
    filter_upwards [s.ratio j] with n he
    change r.ratio ^ gap u (s.p n+j+1) = _ ^ s.q j
    rw [he,pow_mul]
  recurrence j i := by
    filter_upwards [s.occurs j i] with n he
    have hc := GeometricFractions.recurrence r hu.strict (hd i) (hy i) (s.p n+j)
    rw [he] at hc
    exact hc

theorem transport (r : Root a K) (hr : Generated r) (hu : Spaced u)
    (hd : ∀ i, Sparse u a (d i)) {y : I → ℕ → ℝ} (hy : ∀ i, Expansion (d i) (y i)) :
    Transport (s.window r hu hd hy) (denominatorSize r u s.p)
      (fun n i => prefixFrame r (d i) (u (s.p n)+1)) (fun i => value (d i)) := by
  refine ⟨fun n i => prefix_det r _ _,fun i => moderate_prefix r hr hu (hd i) _,?_⟩
  intro n i
  obtain ⟨_,hb⟩ := (hd i).bounded
  exact prefix_sends r hb (hy i) _

end LimitProfile

namespace Profile

variable (s : Profile u a d)

include s

theorem independent_finite [Fintype I] (ha : 1 ≤ a) (hu : Spaced u)
    (hd : ∀ i, Sparse u a (d i)) : AlgebraicIndependent ℚ (fun i => value (d i)) := by
  obtain ⟨K,_,_,r,hr⟩ := generated_exists ha
  have he (i : I) : ∃ y, Expansion (d i) y := by
    obtain ⟨_,hb⟩ := (hd i).bounded
    exact hb.exists_expansion
  choose y hy using he
  exact (s.window r hu hd hy).independent hr (s.distinct r hd)
    (UnitScale.powers r (fun n => gap u (s.p n))) (s.transport r hr hu hd hy)

/-- A separating profile suffices even for an infinite family. -/
theorem independent (ha : 1 ≤ a) (hu : Spaced u) (hd : ∀ i, Sparse u a (d i)) :
    AlgebraicIndependent ℚ (fun i => value (d i)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  exact (s.restrict (fun i : t => i.val) Subtype.val_injective).independent_finite
    ha hu (fun i => hd i)

end Profile

end TruthMines.GeometricFractions
