module

public import TruthMines.OddRamifiedKugaSatake.Ambient
public import TruthMines.OddRamifiedKugaSatake.Obstruction
public import TruthMines.OddRamifiedKugaSatake.Multiplier

/-!
# One twist for a prescribed finite set of odd ramified primes

There is a single ternary subspace of the fixed ambient quadratic
space over the real quadratic field which has all the indicated
ramified local even Clifford factors on its rational transfer.
This transfer cannot embed into three hyperbolic planes and a line.
Twisting by the scalar from the incidence correspondence produces
an explicit such embedding.

This is a theorem about the quadratic spaces and their Clifford
algebras. It makes no assumption about algebraic cycles on K3s.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace RM

open Module

theorem eta_class (m x y : ℚ) :
    eta ℚ ≠ (m : E ℚ) * ((x : E ℚ) + (y : E ℚ) * root ℚ) ^ 2 :=
  multiplier_class (root_sq ℚ) m x y

/-- Prescribed local ramification and opposite embedding behaviour. -/
theorem prescribed_arithmetic (P : Finset ℕ) (hne : P.Nonempty)
    (hP : ∀ p ∈ P, Poles.Inert p) :
    ∃ u : ℚ, 0 < Spin.disc u ∧
      (∃ a b : E ℚ, a ^ 2 + b ^ 2 = coefficient u) ∧
      (∃ i : ternary u →qᵢ ambient ℚ, Function.Injective i) ∧
      (∃ v : Fin 3 → E ℚ, v ≠ 0 ∧ transfer u v = 0) ∧
      (∀ S : Submodule ℚ (Fin 3 → E ℚ), (∀ v ∈ S, transfer u v = 0) → finrank ℚ S ≤ 1) ∧
      (∀ m : ℚ, IsEmpty (transfer u →qᵢ seven m)) ∧
      (∃ i : twist u →qᵢ kummer ℚ, Function.Injective i) ∧
      ∀ p, ∀ hp : p ∈ P, letI : Fact p.Prime := ⟨(hP p hp).1⟩
        Nonempty (CliffordAlgebra.even (transfer (u : ℚ_[p])) ≃ₐ[ℚ_[p]]
          Spin.Block (2 * (1 + (u : ℚ_[p]))) × Spin.Block (2 * (1 + (u : ℚ_[p])))) ∧
        (∀ x : Spin.D (2 * (1 + (u : ℚ_[p]))), x ≠ 0 → IsUnit x) := by
  obtain ⟨x, z, h⟩ := Poles.prescribed P hP
  let u := Poles.parameter (x : ℚ) z
  obtain ⟨⟨a, b, hab⟩, hd⟩ := by_parameters (x : ℚ) z
  obtain ⟨p, hp⟩ := hne
  let : Fact p.Prime := ⟨(hP p hp).1⟩
  have hu : ‖(u : ℚ_[p])‖ = (p : ℝ) := h p hp
  have hn := (hP p hp).nonsquare
  refine ⟨u, hd, ⟨a, b, hab⟩, ⟨embed hab, embed_injective hab⟩, ?_, isotropic_bound hn hu,
    no_embedding hn hu, ⟨toKummer u, toKummer_injective u⟩, ?_⟩
  · refine ⟨![1, 0, 0], fun e => one_ne_zero (congrFun e 0), ?_⟩
    simp [transfer_apply, QuadraticAlgebra.im_one]
  · intro l hl
    let : Fact l.Prime := ⟨(hP l hl).1⟩
    exact local_factors (hP l hl).nonsquare (h l hl)

end RM

end TruthMines.OddRamifiedKugaSatake
