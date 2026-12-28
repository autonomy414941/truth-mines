module

public import TruthMines.Results.VacuumLens.Rigidity
public import TruthMines.Results.WeylBlackLens.GeometricLine
public import TruthMines.Results.WeylBlackLens.MassPositivity
public import TruthMines.Results.WeylBlackLens.ScaleData

/-!
# Finite-rod rigidity after recovering the physical mass
-/

@[expose] public section

namespace TruthMines.Results.WeylBlackLens

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.VacuumLens

namespace Exterior

variable {w : Weyl} {c : Line} {e : Rods} {i : ℝ} {d : End}

/-- The normalized spectral system is the conclusion of the analytic
reconstruction, including all residues and interval tests. -/
theorem admissible (h : Exterior w c e) (s : MassScale) (hm : s.μ = massCoeff c e) :
    (s.rods e).Admissible (c.angles .left) (c.angles .right) := by
  refine ⟨s.lattice (h.axes .left).lattice,s.lattice (h.axes .right).lattice,?_,
    s.profile (spectral c e .left),s.profile (spectral c e .right),
    spin c e .left/s.r^3,spin c e .right/s.r^3,?_,
    fun ht => s.balance (h.balance (s.down_lt.mp ht))⟩
  · intro i
    induction i using s.all_down with
    | h i =>
      intro hi ht
      simp only [MassScale.rods,MassScale.side,s.up_down]
      rw [h.neighbour _ (s.erased.mp hi) (s.last (A := e.A) ht)]
  refine ⟨div_nonneg h.horizon.length s.positive.le,s.data h hm .left,?_,?_,?_⟩
  · rw [← neg_div]
    exact s.data h hm .right
  · simpa [MassScale.rods,MassScale.side] using! h.orientation
  · simp only [MassScale.rods,s.poles,MassScale.profile]
    intro x hx
    obtain ⟨hd,he⟩ := h.paired (s.recover hx)
    rw [s.up_sub]
    exact ⟨(s.determinant _).trans hd,s.reflection he⟩

theorem classify (h : Exterior w c e) (hm : 0 < massCoeff c e) :
    e.diagram ∈ ({([(0,1)], [(1,0)], 1), ([(0,1),(1,0)], [(1,0)], 0)} :
      Set (List (ℤ × ℤ) × List (ℤ × ℤ) × ℕ)) := by
  let s : MassScale := ⟨Real.sqrt (massCoeff c e),Real.sqrt_pos.mpr hm⟩
  rw [← s.diagram e]
  exact Set.mem_insert_iff.mpr ((h.admissible s (Real.sq_sqrt hm.le)).cases.imp_right
    Set.mem_singleton_iff.mpr)
end Exterior

/-! ## The two possible axis lists from the vacuum metric -/

namespace VacuumExterior

variable {w : Weyl} {e : Pattern} {x i j : ℝ} {d : End}

theorem causal (h : VacuumExterior w e) (hx : x < 0 ∨ e.h < x) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), 0 ≤ e.n x ⬝ᵥ w.g (y,x) *ᵥ e.n x := by
  filter_upwards [self_mem_nhdsWithin] with y hy
  apply h.slices.spatial (y,x) hy
  rcases hx with h₁|h₂
  · simp [Pattern.n,h₁,Chain.direction,rotation]
  · simp [Pattern.n,h₂,(h.length.trans_lt h₂).not_gt,Chain.direction,rotation]

theorem enrich_exterior (h : VacuumExterior w e) :
    ∃ c, Exterior w c (enrich w c e) := by
  obtain ⟨m,T,hr,hh⟩ := h.line
  refine ⟨chart w e m T,hr,hh,fun _ _ => h.causal,?_,h.full_axes m T,
    h.orientation,h.first,h.next,fun _ hi hm => h.last_direction hi hm⟩
  intro d
  obtain ⟨hc,hd,ha⟩ := h.flat.axis e.h d
  exact ⟨hc,hd,ha,by rw [complete_side]; rfl⟩

/-- No spectral conditions enter the exterior data. -/
theorem rigidity (h : VacuumExterior w e) :
    e.diagram ∈ ({([(0,1)], [(1,0)], 1), ([(0,1),(1,0)], [(1,0)], 0)} :
      Set (List (ℤ × ℤ) × List (ℤ × ℤ) × ℕ)) := by
  obtain ⟨c,hc⟩ := h.enrich_exterior
  exact hc.classify (Sphere.mass_positive h.vacuum h.slices h.length h.openRod hc.clock_mass)

end VacuumExterior

end

end TruthMines.Results.WeylBlackLens
