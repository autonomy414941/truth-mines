module

public import TruthMines.Results.JacobianF11.Exclusion


set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianF11

open MvPolynomial JacobianConjecture

variable {K : Type*} [Field K]

/-- No plane Keller pair has the F11 starting edge with even smaller multiplicity.
Only the first degree of the second component is prescribed. -/
theorem exclude_even_F11 [CharZero K] {P Q : MvPolynomial (Fin 2) K}
    {m n : ℕ} (hm : 2 ≤ m) (he : Even m) (hn : n + 1 = 3 * m)
    {θ a : K} (hθ : θ ≠ 0) (ha : a ≠ 0)
    (hP : Profile P m θ a) (hQ : degreeOf 0 Q = 7 * n) :
    ¬ IsPlanarKellerPair P Q := by
  intro hj
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hP.reduce hQ ⟨hm, hn⟩ hθ ha hj
  exact h.impossible hm he

end TruthMines.JacobianF11
