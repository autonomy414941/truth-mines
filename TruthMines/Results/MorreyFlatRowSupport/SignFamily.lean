module
public import Mathlib.Data.Set.Insert

/-! Finite-chamber sign obstruction. The statement below does not even require
finiteness: it applies as soon as two sign patterns differ by one coordinate. -/
@[expose] public section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- If every coordinate changes sign and no sign pattern is constant, the
presence of an adjacent pair forces two coordinates to change together. -/
theorem twoSimultaneousSigns {ι S : Type*} (pos : S → Set ι)
    (realizesPos : ∀ i, ∃ s, i ∈ pos s)
    (realizesNeg : ∀ i, ∃ s, i ∉ pos s)
    (mixedPos : ∀ s, (pos s).Nonempty)
    (mixedNeg : ∀ s, ∃ i, i ∉ pos s)
    {s₀ s₁ : S} {i : ι} (hi : i ∉ pos s₀) (hadj : pos s₁ = insert i (pos s₀)) :
    ∃ a b : ι, a ≠ b ∧ ∃ p n : S,
      a ∈ pos p ∧ b ∈ pos p ∧ a ∉ pos n ∧ b ∉ pos n := by
  classical
  by_contra h
  have single {a b : ι} {p n : S} (hap : a ∈ pos p) (hbp : b ∈ pos p)
      (han : a ∉ pos n) (hbn : b ∉ pos n) : a = b := by
    by_contra hne
    exact h ⟨a, b, hne, p, n, hap, hbp, han, hbn⟩
  obtain ⟨a, ha⟩ := mixedPos s₀
  obtain ⟨b, hb⟩ := mixedNeg s₁
  have hi₁ : i ∈ pos s₁ := hadj ▸ Set.mem_insert i _
  have ha₁ : a ∈ pos s₁ := hadj ▸ Set.mem_insert_of_mem i ha
  have hb₀ : b ∉ pos s₀ := fun h' => hb (hadj ▸ Set.mem_insert_of_mem i h')
  obtain ⟨n, hna⟩ := realizesNeg a
  obtain ⟨p, hpb⟩ := realizesPos b
  have hin : i ∈ pos n := by
    by_contra hn
    exact hi ((single ha₁ hi₁ hna hn) ▸ ha)
  have hbn : b ∉ pos n := by
    intro hn
    exact hb ((single hin hn hi hb₀) ▸ hi₁)
  have hip : i ∉ pos p := by
    intro hp
    exact hb ((single hp hpb hi hb₀) ▸ hi₁)
  have hap : a ∈ pos p := by
    by_contra hp
    exact hi ((single ha₁ hi₁ hp hip) ▸ ha)
  exact hb ((single hap hpb hna hbn) ▸ ha₁)

end TruthMines.Results.MorreyFlatRowSupport
end
