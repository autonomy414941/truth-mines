module

public import TruthMines.OddTrace.Intertwining

/-!
# Sharp denominator on the integral summand

The correspondence has a left inverse with denominator five on the
simultaneous kernels of the two pull-push operations. Every integral
linear return map, even one without any incidence restriction, has
scalar divisible by five if it acts by a scalar after the forward map.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

open Cover
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {g σ τ ζ : k}
  (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1) (ht : τ^2 = 1)

def reduced (x : Cycles g σ) : Prop :=
  hyper g σ x = 0 ∧ pentagon h g hs x = 0

theorem reduced_return (he : σ = -τ) {x : Cycles g σ} (hx : reduced h hs x) :
    2 • link h g ht hs (-1) (link h g hs ht 1 x) -
      adjacent h g hs (link h g ht hs (-1) (link h g hs ht 1 x)) = 5 • x := by
  have h₀ : flipCycle g σ x = -x := eq_neg_of_add_eq_zero_right hx.1
  have hkill (i : ℤ) : hyper g σ (link h g hs hs i x) = 0 := by
    change link h g hs hs i x + flipCycle g σ (link h g hs hs i x) = 0
    rw [← flip_link,h₀,map_neg,add_neg_cancel]
  rw [inverse_identity h hs ht he, hx.2,map_sub,hkill 2,hkill 1]
  simp

def sheet (x : Surface g σ) : Cycles g σ := pt x - pt x.reverse

def witness (x : Surface g σ) : Cycles g σ :=
  5 • sheet x - pentagon h g hs (sheet x)

theorem witness_reduced (x : Surface g σ) : reduced h hs (witness h hs x) := by
  have h₀ : flipCycle g σ (sheet x) = -sheet x := by
    rw [sheet,map_sub,flip_pt,flip_pt,Surface.reverse_twice,neg_sub]
  constructor
  · change witness h hs x + flipCycle g σ (witness h hs x) = 0
    rw [witness,map_sub,map_nsmul,← pentagon_flip,h₀,map_neg]
    abel
  · rw [witness,map_sub,map_nsmul,pentagon_sq,sub_self]

omit [IsAlgClosed k] in
theorem plane_other (hs : σ^2 = 1) (x : Surface g σ) : plane x ≠ plane x.reverse :=
  fun he => Surface.reverse_ne x (same_plane hs x x.reverse rfl he).symm

theorem witness_coeff (hg : g ≠ 2*σ) (x : Surface g σ) : witness h hs x x = 4 := by
  simp only [witness,sheet,Finsupp.sub_apply,Finsupp.smul_apply,map_sub,pentagon_coeff h hs hg]
  simp [pt,plane_other hs x,Surface.reverse_ne]

theorem witness_link (he : σ = -τ) (hg : g ≠ 2*τ) (x : Surface g σ) :
    link h g hs ht 1 (witness h hs x) = 5 • link h g hs ht 1 (sheet x) := by
  rw [witness,map_sub,map_nsmul,sheet,link_kills h hs ht he hg,sub_zero]

theorem sharp (he : σ = -τ) (hs' : g ≠ 2*σ) (ht' : g ≠ 2*τ)
    (x : Surface g σ) (d : ℤ) (f : Correspondence g τ σ)
    (hf : ∀ u : Cycles g σ, reduced h hs u → f (link h g hs ht 1 u) = d • u) :
    5 ∣ d := by
  have e := hf (witness h hs x) (witness_reduced h hs x)
  rw [witness_link h hs ht he ht',map_nsmul] at e
  have eq := DFunLike.congr_fun e x
  simp only [Finsupp.smul_apply,witness_coeff h hs hs',nsmul_eq_mul, zsmul_eq_mul] at eq
  have hdiv : (5 : ℤ) * f (link h g hs ht 1 (sheet x)) x = d * 4 := by
    simpa using eq
  omega

end Twist

end

end TruthMines.OddTrace
