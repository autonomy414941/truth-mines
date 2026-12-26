module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurfaceCollisions

/-!
# Residual overlaps of a four-hexagon collar

The pair-of-arcs checks leave two reflected point contacts when the fifth
neighbor is not hexagonal. The other two hexagons witness octagons that
exclude these contacts, even if they occur simultaneously.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

def fourHexResidualRepresentative (hit₁₃ hit₁₅ : Bool) (v : Fin 20) : Fin 20 :=
  if hit₁₃ = true ∧ v = 13 then 5 else if hit₁₅ = true ∧ v = 15 then 8 else v

def fourHexResidualOctagon (hit₁₃ : Bool) : List (Fin 20) :=
  if hit₁₃ then [0, 1, 8, 9, 10, 11, 12, 5] else [0, 1, 8, 16, 17, 18, 19, 5]

theorem four_hex_residual_octagon_checked (hit₁₃ hit₁₅ : Bool)
    (h : hit₁₃ = true ∨ hit₁₅ = true) :
    CheckedCollapsedOctagon (pentagonRingEdge false)
      (fourHexResidualRepresentative hit₁₃ hit₁₅) (fourHexResidualOctagon hit₁₃) := by
  cases hit₁₃ <;> cases hit₁₅ <;> first | decide | simp at h

abbrev FourHexUsed (v : Fin 20) : Prop := v ≠ 6 ∧ v ≠ 7

def FourHexResidualOnly {V : Type*} (f : Fin 20 → V) : Prop :=
  ∀ u v, FourHexUsed u → FourHexUsed v → f u = f v →
    u = v ∨ (u = 5 ∧ v = 13) ∨ (u = 13 ∧ v = 5) ∨ (u = 8 ∧ v = 15) ∨ (u = 15 ∧ v = 8)

private theorem four_hex_residual_sites (hit₁₃ : Bool) (v : Fin 20)
    (h : v ∈ fourHexResidualOctagon hit₁₃) : FourHexUsed v ∧ v ≠ 13 ∧ v ≠ 15 := by
  cases hit₁₃ <;> fin_cases v <;> first | decide | simp [fourHexResidualOctagon] at h

theorem four_hex_residual_contact_forces_C8 {V : Type*} {G : SimpleGraph V}
    (f : Fin 20 → V) (hOnly : FourHexResidualOnly f)
    (hEdge : ∀ u v, pentagonRingEdge false u v = true → G.Adj (f u) (f v))
    (h : f 13 = f 5 ∨ f 15 = f 8) : HasCycleLength G 8 := by
  classical
  let a := decide (f 13 = f 5)
  let b := decide (f 15 = f 8)
  have hh : a = true ∨ b = true := by
    rcases h with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)
  have hconst (v : Fin 20) : f (fourHexResidualRepresentative a b v) = f v := by
    unfold fourHexResidualRepresentative
    split
    · next hv =>
      rw [hv.2]
      exact (of_decide_eq_true hv.1).symm
    · split
      · next hv =>
        rw [hv.2]
        exact (of_decide_eq_true hv.1).symm
      · rfl
  have hInj : ∀ u ∈ fourHexResidualOctagon a, ∀ v ∈ fourHexResidualOctagon a,
      f u = f v → u = v := by
    intro u hu v hv he
    obtain ⟨hU, hu13, hu15⟩ := four_hex_residual_sites a u hu
    obtain ⟨hV, hv13, hv15⟩ := four_hex_residual_sites a v hv
    rcases hOnly u v hU hV he with hEq | ⟨_, h13⟩ | ⟨h13, _⟩ | ⟨_, h15⟩ | ⟨h15, _⟩
    · exact hEq
    · exact False.elim (hv13 h13)
    · exact False.elim (hu13 h13)
    · exact False.elim (hv15 h15)
    · exact False.elim (hu15 h15)
  exact checkedOctagon_realizes f hInj
    (fun _ _ he => collapsedEdge_sound f hconst hEdge he)
    (four_hex_residual_octagon_checked a b hh).1

theorem four_hex_used_labels_injective {V : Type*} {G : SimpleGraph V}
    (f : Fin 20 → V) (hOnly : FourHexResidualOnly f)
    (hEdge : ∀ u v, pentagonRingEdge false u v = true → G.Adj (f u) (f v))
    (hNo : ¬ HasCycleLength G 8)
    {u v : Fin 20} (hU : FourHexUsed u) (hV : FourHexUsed v) (hEq : f u = f v) : u = v := by
  rcases hOnly u v hU hV hEq with h | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact h
  · exact False.elim (hNo (four_hex_residual_contact_forces_C8 f hOnly hEdge
      (Or.inl (by simpa only [hu, hv] using hEq.symm))))
  · exact False.elim (hNo (four_hex_residual_contact_forces_C8 f hOnly hEdge
      (Or.inl (by simpa only [hu, hv] using hEq))))
  · exact False.elim (hNo (four_hex_residual_contact_forces_C8 f hOnly hEdge
      (Or.inr (by simpa only [hu, hv] using hEq.symm))))
  · exact False.elim (hNo (four_hex_residual_contact_forces_C8 f hOnly hEdge
      (Or.inr (by simpa only [hu, hv] using hEq))))

end TruthMines.Results.TriangleFreeToroidalDyadicCycles
