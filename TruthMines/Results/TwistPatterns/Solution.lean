module

public import TruthMines.Results.TwistPatterns.Statement
import TruthMines.Results.TwistPatterns.Kernel.Dirichlet
import TruthMines.Results.TwistPatterns.Local.Euler
import TruthMines.Results.TwistPatterns.Local.Roots
import TruthMines.Results.TwistPatterns.Growth.Bounds

/-! # A joint prescription theorem for all primitive character twists -/

namespace TruthMines.Results.TwistPatterns

open HybridDensity Reflection Polar Arch LocalTheory Filter

public theorem twistPatterns : Claim.twistPatterns := by
  classical
  obtain ⟨CH, hCH, ⟨K⟩⟩ := kernel_dir (by norm_num : (1 : ℝ) / 2 < 3 / 4 - 1 / 6)
  obtain ⟨c, hc⟩ := budget_exists hCH
  obtain ⟨L₀, h⟩ := eventually_atTop.mp (eventually_sufficient cap hCH)
  refine ⟨c, hc.pos, by linarith [hc.upper], L₀, ?_⟩
  intro L hL a ha hr
  let A : Step c := ⟨a, fun i => by rw [abs_of_nonneg (ha i).1]; exact (ha i).2, hr⟩
  obtain ⟨R⟩ := realize K hc A first (le_refl 8) (h L hL)
  obtain ⟨R'⟩ := realize K hc A.neg second (Nat.le_add_right 8 4) (h (L + 8) (by omega))
  refine ⟨R.t, R'.t, pair R R', ?_, pair_zeros R R', pair_simple R R',
    fun _ hi => pair_order R R' hi⟩
  exact {
    tempered := fun p _ => tempered (R.small p) (R'.small p)
    diagonal := LocalTheory.diagonal R R'
    euler := LocalTheory.euler R R'
    entire := pair_entire R R'
    order := Growth.order R R'
    strips := Growth.strips R R'
    conjugate := pair_conjugate R R'
    unit := gauss_unit
    equation := pair_equation R R' }

end TruthMines.Results.TwistPatterns
