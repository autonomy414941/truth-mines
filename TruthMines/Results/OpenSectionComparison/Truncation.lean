module

public import TruthMines.Results.OpenSectionComparison.Statement
import TruthMines.Results.OpenSectionComparison.Diagonal

/-! Lifting horizontal sections without changing their nonambient class. -/

public section

namespace TruthMines.Results.OpenSectionComparison

universe u

namespace Leading

variable {T : Tower.{u}} {p : ℕ} (L : Leading T p)
include L

theorem leading_boundary {x : T.C (p + 1)} (hx : T.Flat p x) :
    L.A.Boundary (L.lead x) := by
  apply L.range.bottom
  have ha : (fun i => T.D p i x) = (fun _ => 0) := funext hx
  obtain ⟨z, hz⟩ := L.ker (L.A.h 0 0 (L.lead x)) (by rw [L.action x, ha, L.zero])
  exact ⟨z, hz.symm⟩

theorem raise {x : T.C (p + 1)} (hx : T.Flat p x) :
    ∃ y, T.Flat (p + 1) y ∧ T.cl (p + 2) y = T.cl (p + 1) x := by
  obtain ⟨a, ha, hz, y, hy⟩ := L.exactness x hx (L.leading_boundary hx)
  refine ⟨y, ?_, ?_⟩
  · intro i
    apply T.inj p
    rw [← T.comm, hy, map_sub, hx i, ha i, sub_self, map_zero]
  · rw [← T.lower, hy, map_sub, hz, sub_zero]

end Leading

theorem Tower.iterate (T : Tower.{u}) (r : ℕ) (L : ∀ p, p < r → Leading T p)
    {x : T.C 1} (hx : T.Flat 0 x) :
    ∃ y, T.Flat r y ∧ T.cl (r + 1) y = T.cl 1 x := by
  induction r with
  | zero => exact ⟨x, hx, rfl⟩
  | succ r ih =>
    obtain ⟨y, hy, h⟩ := ih (fun i hi => L i (by omega))
    obtain ⟨z, hz, hc⟩ := (L r (by omega)).raise hy
    exact ⟨z, hz, hc.trans h⟩

end TruthMines.Results.OpenSectionComparison
