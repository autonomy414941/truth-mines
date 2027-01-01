/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.Stage2SO3Irrep
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryMatrixCoordinates

/-! # Character profile for every genuine finite-dimensional unitary SO(3) action

The actual invariant orthogonal complement and native trace of a
product endomorphism decompose the character by finite-dimensional
induction. Every irreducible component is the even highest weight
already identified using the actual SU(2) → SO(3) cover.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.Stage2

open TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel CompactGraph
open CompactGraph.RepCoeff
open scoped BigOperators Classical InnerProductSpace

universe v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- True trace split along an invariant orthogonal complement. -/
theorem orthogonal_character_add (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (S : Subrepresentation ρ) (g : SO3) :
    ρ.character g = S.toRepresentation.character g+
      (orthogonalSubrepresentation hρ S).toRepresentation.character g := by
  let T := orthogonalSubrepresentation hρ S
  let e := S.toSubmodule.prodEquivOfIsCompl T.toSubmodule S.toSubmodule.isCompl_orthogonal
  let A := (S.toRepresentation g).prodMap (T.toRepresentation g)
  have he : e.conj A = ρ g := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (A (e.symm (e y)))=ρ g (e y)
    rw [e.symm_apply_apply]
    change (ρ g y.1.val)+(ρ g y.2.val)=ρ g (y.1.val+y.2.val)
    exact (map_add _ _ _).symm
  unfold Representation.character
  rw [← he,LinearMap.trace_conj']
  exact LinearMap.trace_prodMap' _ _

/-- Actual full character decomposition, including the dimension.
No finite-dimensional approximation of an infinite representation. -/
theorem so3_unitary_character_profile (ρ : Representation ℂ SO3 H)
    (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ) :
    ∃ (l : ℕ) (j : Fin l → ℕ), Module.finrank ℂ H = ∑ i, (2*j i+1) ∧
      ∀ g : SUN 2, ρ.character (su2ToSO3 g)=∑ i, (spinCharacter (2*j i) g : ℂ) := by
  have hmain : ∀ n : ℕ, ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [FiniteDimensional ℂ V], Module.finrank ℂ V=n →
      ∀ (σ : Representation ℂ SO3 V), PreservesInner σ → ContinuousOrbits σ →
      ∃ (l : ℕ) (j : Fin l→ℕ), Module.finrank ℂ V=∑ i,(2*j i+1) ∧
        ∀ g : SUN 2, σ.character (su2ToSO3 g)=∑ i,(spinCharacter (2*j i) g:ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ _ hn σ hs hcont
      classical
      by_cases hV : Nontrivial V
      · have := hV
        by_cases hS : ∀ S : Subrepresentation σ, S=⊥ ∨ S=⊤
        · have hbot : (⊥ : Subrepresentation σ)≠⊤ := by
            intro he
            exact bot_ne_top (congrArg Subrepresentation.toSubmodule he)
          have hI : Representation.IsIrreducible σ :=
            { toNontrivial := ⟨⟨⊥,⊤,hbot⟩⟩
              eq_bot_or_eq_top := hS }
          obtain ⟨A,⟨e⟩⟩ := exists_irrepModel_equiv σ hs hcont hI
          obtain ⟨j,hd,hχ⟩ := so3_irrep_integerSpin A
          refine ⟨1,fun _=>j,?_,?_⟩
          · have h := e.toLinearEquiv.finrank_eq
            rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hd] at h
            simpa using h
          · intro g
            rw [Representation.char_iso e,hχ]
            simp
        · push Not at hS
          obtain ⟨S,hSb,hSt⟩ := hS
          let T := orthogonalSubrepresentation hs S
          have hSb' : S.toSubmodule≠⊥ := fun he=>hSb (Subrepresentation.toSubmodule_injective he)
          have hSt' : S.toSubmodule≠⊤ := fun he=>hSt (Subrepresentation.toSubmodule_injective he)
          have hTt : T.toSubmodule≠⊤ := fun he=>hSb' ((S.toSubmodule.orthogonal_eq_top_iff).mp he)
          have hDS : Module.finrank ℂ S.toSubmodule<n := hn ▸ Submodule.finrank_lt hSt'
          have hDT : Module.finrank ℂ T.toSubmodule<n := hn ▸ Submodule.finrank_lt hTt
          obtain ⟨l₁,j₁,hd₁,hχ₁⟩ := ih _ hDS S.toSubmodule rfl S.toRepresentation
            (subrepresentation_preservesInner hs S) (subrepresentation_continuousOrbits hcont S)
          obtain ⟨l₂,j₂,hd₂,hχ₂⟩ := ih _ hDT T.toSubmodule rfl T.toRepresentation
            (subrepresentation_preservesInner hs T) (subrepresentation_continuousOrbits hcont T)
          refine ⟨l₁+l₂,Fin.addCases j₁ j₂,?_,?_⟩
          · rw [Fin.sum_univ_add]
            simp only [Fin.addCases_left,Fin.addCases_right]
            rw [← hd₁,← hd₂]
            exact S.toSubmodule.finrank_add_finrank_orthogonal.symm
          · intro g
            rw [orthogonal_character_add σ hs S,hχ₁,hχ₂,Fin.sum_univ_add]
            simp
      · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hV
        refine ⟨0,Fin.elim0,by simp [Module.finrank_zero_of_subsingleton],?_⟩
        intro g
        simp [Representation.character,Subsingleton.elim (σ (su2ToSO3 g)) (0 : V→ₗ[ℂ]V)]
  exact hmain _ H rfl ρ hρ hc

end TruthMines.Results.YangMills4DMassGap.Stage2
