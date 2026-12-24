module

public import TruthMines.QuinticMass.Project

/-!
# Integrality of a mixed contraction after a uniform rational scaling
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]

/-- A real period in the image of the integer ring. -/
def Whole (r : ℝ) : Prop := ∃ k : ℤ, r = k

namespace Whole
variable {x y : ℝ}

theorem plus (h : Whole x) (g : Whole y) : Whole (x+y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i+j,(Int.cast_add i j).symm⟩

theorem minus (h : Whole x) (g : Whole y) : Whole (x-y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i-j,(Int.cast_sub i j).symm⟩

theorem times (h : Whole x) (g : Whole y) : Whole (x*y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i*j,(Int.cast_mul i j).symm⟩

theorem five (h : Whole x) : Whole (5*x) := (show Whole 5 from ⟨5,by norm_num⟩).times h

end Whole

/-- Integer periods on all ordered lattice parallelepipeds. -/
def Integral (L : Submodule ℤ V) (w : Cov V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ∀ t ∈ L, Whole (val4 w x y z t)

namespace Blocks
variable (s : Blocks V) {w : Cov V} {L : Submodule ℤ V}
  (stable : ∀ x ∈ L, s.T x ∈ L) (hw : Integral L w)

include stable hw

theorem pair_whole (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (z : V) (hz : z ∈ L)
    (t : V) (ht : t ∈ L) : Whole (10 * s.pairSum w x y z t) := by
  rw [s.pair_project]
  exact (hw x hx y hy z hz t ht).five.plus
    (hw _ (s.D_mem stable hx) _ (s.D_mem stable hy) z hz t ht)

theorem both_whole (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (z : V) (hz : z ∈ L)
    (t : V) (ht : t ∈ L) : Whole (100 * s.bothSum w x y z t) := by
  rw [show (100:ℝ) = 10*10 by norm_num,mul_assoc,s.both_project,mul_add,mul_left_comm 10 5]
  exact (s.pair_whole stable hw x hx y hy z hz t ht).five.plus
    (s.pair_whole stable hw x hx y hy _ (s.D_mem stable hz) _ (s.D_mem stable ht))

theorem mixed_whole (x : V) (hx : x ∈ L) (y : V) (hy : y ∈ L) (z : V) (hz : z ∈ L)
    (t : V) (ht : t ∈ L) : Whole (1000 * s.mixed w x y z t) := by
  rw [show (1000:ℝ) = 100*10 by norm_num,mul_assoc,s.mixed_project,mul_sub,mul_left_comm 100 5]
  exact (s.both_whole stable hw x hx y hy z hz t ht).five.minus
    (s.both_whole stable hw _ (s.D_mem stable hx) y hy _ (s.D_mem stable hz) t ht)

end Blocks

end

end TruthMines.QuinticMass
