module

public import TruthMines.MixedRamification.MixedPolarization
public import TruthMines.MixedRamification.OddTransport

/-!
# Polarized Kuga–Satake tori at the mixed periods

Every admissible real multiplication period gives a complex torus
for every choice of a rational basis. The polarization is integral
on this lattice.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

open TruthMines.Core.Geometry.Hodge

def PolarizedTori (q : QuadraticForm ℚ Six) : Prop :=
  ∀ (x y : ℝ ⊗[ℚ] Six) (s : ℝ), s^2 = (5 : ℝ) →
    sqrtFive.baseChange ℝ x = s • x → sqrtFive.baseChange ℝ y = s • y →
    UnitPlane q x y →
      Nonempty (Frame (H q) (rotation q x y)) ∧
      ∀ F : Frame (H q) (rotation q x y), Nonempty (HermitianPolarization F.lattice)

theorem AllPolarized.tori {q : QuadraticForm ℚ Six} (h : AllPolarized q) :
    PolarizedTori q := by
  intro x y s hs hx hy hp
  refine ⟨hp.frame,fun F => ?_⟩
  obtain ⟨R⟩ := F.riemann (h x y s hs hx hy hp)
  exact ⟨R.toHermitianPolarization⟩

theorem polarized_tori {m : ℤ} (hm : 0 < m) :
    PolarizedTori (form ℚ (m • source)) ∧ PolarizedTori (form ℚ (m • twist)) ∧
      PolarizedTori (form ℚ partner) ∧
    GraphsCompare (form ℚ (m • source)) (form ℚ partner)
      sqrtFive (direct m 4 11) 5 auxiliary auxiliary ∧
    GraphsCompare (form ℚ (m • twist)) (form ℚ partner)
      sqrtFive (direct m 15 22) 5 auxiliary auxiliary := by
  obtain ⟨h₁,h₂,h₃⟩ := all_polarized hm
  exact ⟨h₁.tori,h₂.tori,h₃.tori,mixed_graphs hm⟩

end Family

end

end TruthMines.MixedRamification
