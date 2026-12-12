import TruthMines.Frontier
import TruthMines.FanSystemConicRigidity.Main

set_option autoImplicit false

/-!
# Registered Questions for `TruthMines.FanSystemConicRigidity`
-/

namespace TruthMines.FanSystemConicRigidity

/-- Sharp geometric conic rigidity of Fan's reduced matching system `D_2^{(1)}(H)` on planar
six-arcs over any field with `(2 : K) ≠ 0`, and its exact biconditional conic characterization
in characteristic three. -/
@[open_question, search_keys "Fan matching system" "projective conic rigidity" "six-arc" "MDS conjecture"]
def FanSystemD21ConicRigidity : Prop :=
  (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    ∀ (v : Fin 6 → Fin 3 → K), IsArc6 v →
      ∀ (x : Fin 6 → Fin 6 → K), InFanKernelD21 v x →
        (∃ i j : Fin 6, x i j ≠ 0) → LiesOnConic v) ∧
  (∀ (K : Type) [Field K] [CharP K 3] (v : Fin 6 → Fin 3 → K), IsArc6 v →
    ((∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) ↔
      LiesOnConic v))

theorem fanSystemD21ConicRigidity_proved : FanSystemD21ConicRigidity :=
  ⟨fun _ _ h2 _ hv _ hker hxne => fan_D21_sharp_conic_rigidity h2 hv hker hxne,
   fun _ _ _ _ hv => fan_D21_char_three_exact_characterization hv⟩

end TruthMines.FanSystemConicRigidity
