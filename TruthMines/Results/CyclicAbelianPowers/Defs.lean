module

public import TruthMines.Results.CyclicAbelianPowers.Statement
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fin.Basic

/-!
# Cyclic Avoidance of Abelian Powers

Core definitions for abelian equivalence, abelian `N`-powers of period `m`, infinite periodic
extensions `w^ω`, cyclic avoidance of abelian `N`-powers, and the threshold `𝒜(k)` introduced by
Jarkko Peltomäki and Markus A. Whiteland, *"Avoiding abelian powers cyclically"*,
*Advances in Applied Mathematics* **121** (2020), 102095 (`arXiv:2006.06307`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CyclicAbelianPowers

theorem AbelianEquiv.refl {k : Nat} (u : List (Fin k)) : AbelianEquiv u u :=
  fun _ => rfl

theorem AbelianEquiv.symm {k : Nat} {u v : List (Fin k)} (h : AbelianEquiv u v) :
    AbelianEquiv v u :=
  fun a => (h a).symm

theorem AbelianEquiv.trans {k : Nat} {u v w : List (Fin k)}
    (h₁ : AbelianEquiv u v) (h₂ : AbelianEquiv v w) : AbelianEquiv u w :=
  fun a => (h₁ a).trans (h₂ a)

@[simp]
theorem length_sliceInfinite {α : Type} (W : Nat → α) (start len : Nat) :
    (sliceInfinite W start len).length = len := by
  simp [sliceInfinite]

theorem sliceInfinite_add {α : Type} (W : Nat → α) (start len₁ len₂ : Nat) :
    sliceInfinite W start (len₁ + len₂) =
      sliceInfinite W start len₁ ++ sliceInfinite W (start + len₁) len₂ := by
  simp only [sliceInfinite, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [Function.comp, Nat.add_assoc]

theorem flatten_take_le {α : Type} :
    ∀ (blocks : List (List α)) (r : Nat),
      ∃ rest : List α, blocks.flatten = (blocks.take r).flatten ++ rest
  | [], _ => ⟨[], by simp⟩
  | b :: bs, 0 => ⟨(b :: bs).flatten, by simp⟩
  | b :: bs, r + 1 => by
      rcases flatten_take_le bs r with ⟨rest, hrest⟩
      refine ⟨rest, ?_⟩
      simp [List.take_succ_cons, hrest, List.append_assoc]

/-- Monotonicity of cyclic abelian power avoidance in the exponent: if `2 ≤ N₁ ≤ N₂` and `w`
avoids abelian `N₁`-powers cyclically, then `w` avoids abelian `N₂`-powers cyclically. -/
theorem avoidsAbelianPowersCyclically_mono {k : Nat} {N₁ N₂ : Nat} {w : List (Fin k)}
    (hN₁ : 2 ≤ N₁) (hle : N₁ ≤ N₂) (h : AvoidsAbelianPowersCyclically N₁ w) :
    AvoidsAbelianPowersCyclically N₂ w := by
  rcases h with ⟨hw, hAvoid⟩
  refine ⟨hw, fun u m hPow hOcc => ?_⟩
  rcases hPow with ⟨_, hm, blocks, hlen, rfl, hblen, hbeq⟩
  rcases hOcc with ⟨start, hslice⟩
  rcases flatten_take_le blocks N₁ with ⟨rest, hsplit⟩
  let u' := (blocks.take N₁).flatten
  have hPow' : IsAbelianPower N₁ m u' := by
    refine ⟨hN₁, hm, blocks.take N₁, ?_, rfl, ?_, ?_⟩
    · simp [hlen, hle]
    · intro b hb
      exact hblen b (List.mem_of_mem_take hb)
    · intro b₁ hb₁ b₂ hb₂
      exact hbeq b₁ (List.mem_of_mem_take hb₁) b₂ (List.mem_of_mem_take hb₂)
  have hOcc' : OccursInInfinite u' (periodicWord w hw) := by
    refine ⟨start, ?_⟩
    have htot : blocks.flatten.length = u'.length + rest.length := by
      rw [hsplit, List.length_append]
    rw [htot, sliceInfinite_add] at hslice
    rw [hsplit] at hslice
    exact (List.append_inj hslice (length_sliceInfinite _ _ _)).left
  exact hAvoid u' m hPow' hOcc'

theorem allLengthsAvoidAbelianPowersCyclically_mono {k N₁ N₂ : Nat}
    (hle : N₁ ≤ N₂) (h : AllLengthsAvoidAbelianPowersCyclically k N₁) :
    AllLengthsAvoidAbelianPowersCyclically k N₂ := by
  rcases h with ⟨hN₁, hall⟩
  refine ⟨Nat.le_trans hN₁ hle, fun n hn => ?_⟩
  rcases hall n hn with ⟨w, hlen, hav⟩
  exact ⟨w, hlen, avoidsAbelianPowersCyclically_mono hN₁ hle hav⟩

end TruthMines.Results.CyclicAbelianPowers
