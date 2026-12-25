module

public import TruthMines.Results.DisconnectedRealizationSpace.Statement.Defs

/-!
# Statements for the 12-Point Rank-3 Oriented Matroid with a Disconnected Realization Space

Headline claims establishing that the 12-point rank-3 chirotope `chi12` (realized by `matX1`
and `matX2` with 13 lines / 16 zero brackets and trivial signed automorphism group) has
disconnected Tsukamoto realization space, positive quotient, unquotiented realization sets, and
relabeling quotient.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.DisconnectedRealizationSpace

/-- Complete bundled statement of the 12-point disconnected realization space theorem. -/
def Claim.disconnectedRealizationSpace12_proved : Prop :=
  (matrixChirotope matX1 = chi12 ∧
   matrixChirotope matX2 = chi12 ∧
   lines13.card = 13 ∧
   lineTriples.card = 16 ∧
   ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
     (chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples)) ∧
  ((∀ s t : ℝ, det3 (paramVec 1 s t) (paramVec 10 s t) (paramVec 11 s t) =
      (s - 1) ^ 2 * (s ^ 2 - t + 1) * (s * t - s + 1)) ∧
   Continuous sepOnSpace ∧
   (∀ x : RealizationSpace chi12, sepOnSpace x ≠ 0) ∧
   sepOnSpace classX1 = 1 / 2 ∧
   sepOnSpace classX2 = -1 / 2) ∧
  ((¬ IsPreconnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ ConnectedSpace (RealizationSpace chi12) ∧
    connectedComponent classX1 ≠ connectedComponent classX2 ∧
    ¬ Joined classX1 classX2 ∧
    IsEmpty (Path classX1 classX2)) ∧
   Nonempty (RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ ConnectedSpace (PosRealizationSpace chi12) ∧
    connectedComponent posClassX1 ≠ connectedComponent posClassX2 ∧
    ¬ Joined posClassX1 posClassX2 ∧
    IsEmpty (Path posClassX1 posClassX2)) ∧
   (¬ IsPreconnected (RealizationSet chi12) ∧
    ¬ IsConnected (RealizationSet chi12) ∧
    ¬ ConnectedSpace (RealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
             (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_realizationSet⟩ : RealizationSet chi12)
                  (⟨matX2, matX2_mem_realizationSet⟩ : RealizationSet chi12))) ∧
   (¬ IsPreconnected (PosRealizationSet chi12) ∧
    ¬ IsConnected (PosRealizationSet chi12) ∧
    ¬ ConnectedSpace (PosRealizationSet chi12) ∧
    connectedComponent (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12) ≠
      connectedComponent (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    ¬ Joined (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
             (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12) ∧
    IsEmpty (Path (⟨matX1, matX1_mem_posRealizationSet⟩ : PosRealizationSet chi12)
                  (⟨matX2, matX2_mem_posRealizationSet⟩ : PosRealizationSet chi12)))) ∧
  ((∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1) ∧
   Nonempty (RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ ConnectedSpace (RelabelingQuotient chi12) ∧
    connectedComponent relabelClassX1 ≠ connectedComponent relabelClassX2 ∧
    ¬ Joined relabelClassX1 relabelClassX2 ∧
    IsEmpty (Path relabelClassX1 relabelClassX2)))

/-- Existential headline corollary: there exists a realizable rank-3 chirotope on 12 elements
with disconnected Tsukamoto, positive, and relabeling realization spaces and trivial signed
automorphism group. -/
def Claim.exists_disconnected_realization_space_12_points : Prop :=
  ∃ χ : Chirotope 12,
    (∃ i j k : Fin 12, χ i j k ≠ 0) ∧
    Nonempty (RealizationSpace χ) ∧
    Nonempty (PosRealizationSpace χ) ∧
    Nonempty (RelabelingQuotient χ) ∧
    ¬ IsPreconnected (Set.univ : Set (RealizationSpace χ)) ∧
    ¬ IsPreconnected (Set.univ : Set (PosRealizationSpace χ)) ∧
    ¬ IsPreconnected (Set.univ : Set (RelabelingQuotient χ)) ∧
    (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1)

end TruthMines.Results.DisconnectedRealizationSpace
