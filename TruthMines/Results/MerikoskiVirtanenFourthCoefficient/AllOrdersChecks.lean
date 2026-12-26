module

public import TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrdersArithmetic
import Mathlib.Tactic.FinCases

/-! The finite kernel checks for the uniform spectral family. The small and
large parameter regimes use the same cleared algebraic recipe. -/

@[expose] public section

namespace TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders

set_option maxHeartbeats 600000 in
private theorem short0 : ∀ j k l : Fin 5, valid ![0,j,k,l] = true →
    shortTest ![0,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem short1 : ∀ j k l : Fin 5, valid ![1,j,k,l] = true →
    shortTest ![1,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem short2 : ∀ j k l : Fin 5, valid ![2,j,k,l] = true →
    shortTest ![2,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem short3 : ∀ j k l : Fin 5, valid ![3,j,k,l] = true →
    shortTest ![3,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem short4 : ∀ j k l : Fin 5, valid ![4,j,k,l] = true →
    shortTest ![4,j,k,l] = true := by decide

theorem small_checked (p : Code) (hp : valid p = true) : shortTest p = true := by
  have ht : ∀ i j k l : Fin 5, valid ![i,j,k,l] = true → shortTest ![i,j,k,l] = true := by
    intro i
    fin_cases i
    · exact short0
    · exact short1
    · exact short2
    · exact short3
    · exact short4
  rw [code_eta p] at hp ⊢
  exact ht _ _ _ _ hp

set_option maxHeartbeats 600000 in
private theorem long0 : ∀ j k l : Fin 5, valid ![0,j,k,l] = true →
    longTest ![0,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem long1 : ∀ j k l : Fin 5, valid ![1,j,k,l] = true →
    longTest ![1,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem long2 : ∀ j k l : Fin 5, valid ![2,j,k,l] = true →
    longTest ![2,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem long3 : ∀ j k l : Fin 5, valid ![3,j,k,l] = true →
    longTest ![3,j,k,l] = true := by decide

set_option maxHeartbeats 600000 in
private theorem long4 : ∀ j k l : Fin 5, valid ![4,j,k,l] = true →
    longTest ![4,j,k,l] = true := by decide

theorem large_checked (p : Code) (hp : valid p = true) : longTest p = true := by
  have ht : ∀ i j k l : Fin 5, valid ![i,j,k,l] = true → longTest ![i,j,k,l] = true := by
    intro i
    fin_cases i
    · exact long0
    · exact long1
    · exact long2
    · exact long3
    · exact long4
  rw [code_eta p] at hp ⊢
  exact ht _ _ _ _ hp

end TruthMines.Results.MerikoskiVirtanenFourthCoefficient.AllOrders
