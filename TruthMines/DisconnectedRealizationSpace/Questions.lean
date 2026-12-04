import TruthMines.Frontier
import TruthMines.DisconnectedRealizationSpace.Automorphisms

/-!
# Named Questions and Frontier for the 12-Point Disconnected Realization Space

This module bundles and registers our end-to-end formal proof of the 12-point rank-3 oriented
matroid with a disconnected realization space from
`experiments/smallest-disconnected-realization-space/README.md`:

* `TwelvePointDisconnectedRealizationSpace`:
  1. Explicit `3 × 12` integer realizations `matX1` and `matX2` define the same rank-3 chirotope
     `chi12` via `Matrix.det` across all `12^3` ordered triples (`220` unordered 3-subsets), whose
     vanishing brackets on distinct triples are precisely the `16` triples of the `13` lines.
  2. The continuous `GL(3, ℝ)`-invariant separating function `g ∘ σ` (where `g(s, t) = s t - s + 1`
     divides `[2, 11, 12] = (s - 1)^2 (s^2 - t + 1) (s t - s + 1)`) never vanishes on Tsukamoto's
     quotient realization space `RealizationSpace chi12 = {X ∈ ℝ^{3×12} : χ_X = ±χ} / GL(3, ℝ)`
     and evaluates to `1/2` at `[X1]` and `-1/2` at `[X2]`.
  3. Consequently, `RealizationSpace chi12`, the homeomorphic positive quotient
     `PosRealizationSpace chi12 = {X : χ_X = χ} / GL⁺(3, ℝ)`, and the unquotiented realization sets
     `RealizationSet chi12` and `PosRealizationSet chi12` are all disconnected (`¬ IsPreconnected`,
     `¬ IsConnected`, `¬ ConnectedSpace`) and admit no continuous path joining the classes of
     `matX1` and `matX2`.
  4. The signed automorphism group of `chi12` is trivial (`π = 1 ∧ ε = 1`), so the relabeling
     quotient `RelabelingQuotient chi12` is homeomorphic to `RealizationSpace chi12` and is also
     disconnected with no continuous path joining the relabeling classes of `matX1` and `matX2`.

Scope note (matching `experiments/smallest-disconnected-realization-space/README.md` and
`prior-work.md`): this lowers the smallest known number of elements of a rank-3 oriented matroid
with a disconnected realization space from Tsukamoto's (2013) 13 elements to 12 elements (placing
the minimum in `{9, 10, 11, 12}`); it does not assert connectedness for all oriented matroids on
9, 10, or 11 elements.
-/

namespace TruthMines.DisconnectedRealizationSpace

/-- Complete statement of the 12-point disconnected realization space theorem, covering chirotope
agreement, the 13 lines / 16 zero brackets, factorization and non-vanishing of the separating
invariant, disconnectedness and path-separation of `R(χ)`, `R⁺(χ)`, and unquotiented sets,
triviality of signed automorphisms, and disconnectedness of the relabeling quotient. -/
def SmallestDisconnectedRealizationSpaceStatement : Prop :=
  -- (1) Explicit integer realizations X1, X2 realize the same rank-3 chirotope chi12 with 13 lines / 16 zeros
  (matrixChirotope matX1 = chi12 ∧
   matrixChirotope matX2 = chi12 ∧
   thirteenLines.card = 13 ∧
   lineTriples.card = 16 ∧
   ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
     (chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples)) ∧
  -- (2) Bracket factorization and continuous separating invariant on Tsukamoto's quotient R(chi12)
  ((∀ s t : ℝ, det3 (paramVec 1 s t) (paramVec 10 s t) (paramVec 11 s t) =
      (s - 1) ^ 2 * (s ^ 2 - t + 1) * (s * t - s + 1)) ∧
   Continuous sepOnSpace ∧
   (∀ x : RealizationSpace chi12, sepOnSpace x ≠ 0) ∧
   sepOnSpace classX1 = 1 / 2 ∧
   sepOnSpace classX2 = -1 / 2) ∧
  -- (3) Disconnectedness & non-existence of paths in R(chi12), R⁺(chi12), and unquotiented sets
  ((¬ IsPreconnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RealizationSpace chi12)) ∧
    ¬ ConnectedSpace (RealizationSpace chi12) ∧
    ¬ Joined classX1 classX2 ∧
    IsEmpty (Path classX1 classX2)) ∧
   Nonempty (RealizationSpace chi12 ≃ₜ PosRealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ IsConnected (Set.univ : Set (PosRealizationSpace chi12)) ∧
    ¬ ConnectedSpace (PosRealizationSpace chi12) ∧
    ¬ Joined posClassX1 posClassX2 ∧
    IsEmpty (Path posClassX1 posClassX2)) ∧
   (¬ IsPreconnected (RealizationSet chi12) ∧
    ¬ IsConnected (RealizationSet chi12)) ∧
   (¬ IsPreconnected (PosRealizationSet chi12) ∧
    ¬ IsConnected (PosRealizationSet chi12))) ∧
  -- (4) Trivial signed automorphism group and disconnected relabeling quotient
  ((∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1) ∧
   Nonempty (RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ ConnectedSpace (RelabelingQuotient chi12) ∧
    ¬ Joined relabelClassX1 relabelClassX2 ∧
    IsEmpty (Path relabelClassX1 relabelClassX2)))

/-- Bundled proof of `SmallestDisconnectedRealizationSpaceStatement`. -/
theorem smallest_disconnected_realization_space :
    SmallestDisconnectedRealizationSpaceStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨matrixChirotope_matX1, matrixChirotope_matX2, thirteenLines_card, lineTriples_card,
      fun i j k hij hik hjk ↦ chi12_eq_zero_iff_lineTriple hij hik hjk⟩
  · exact ⟨det3_paramVec_1_10_11, continuous_sepOnSpace, sepOnSpace_ne_zero,
      sepOnSpace_classX1, sepOnSpace_classX2⟩
  · exact ⟨realizationSpace_disconnected,
      ⟨realizationSpaceHomeomorphPos⟩,
      posRealizationSpace_disconnected,
      ⟨realizationSet_disconnected.1, realizationSet_disconnected.2.1⟩,
      ⟨posRealizationSet_disconnected.1, posRealizationSet_disconnected.2.1⟩⟩
  · exact ⟨signed_automorphism_trivial,
      ⟨relabelingQuotientHomeomorph⟩,
      relabelingQuotient_disconnected⟩

/-- Existential headline corollary: there exists a realizable rank-3 oriented matroid on 12
elements whose Tsukamoto realization space, positive quotient realization space, and relabeling
quotient are all nonempty and disconnected, with trivial signed automorphism group. -/
theorem exists_twelve_point_disconnected_realization_space :
    ∃ χ : Chirotope 12,
      Nonempty (RealizationSpace χ) ∧
      ¬ IsConnected (Set.univ : Set (RealizationSpace χ)) ∧
      ¬ IsConnected (Set.univ : Set (PosRealizationSpace χ)) ∧
      ¬ IsConnected (Set.univ : Set (RelabelingQuotient χ)) ∧
      (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1) :=
  ⟨chi12,
   ⟨classX1⟩,
   realizationSpace_disconnected.2.1,
   posRealizationSpace_disconnected.2.1,
   relabelingQuotient_disconnected.2.1,
   signed_automorphism_trivial⟩

/-! ## Settled questions -/

/-- **12-Point Rank-3 Oriented Matroid with Disconnected Realization Space** (improving Tsukamoto's
2013 13-element record to 12 elements, placing the minimum for Ringel's isotopy problem in rank 3
within `{9, 10, 11, 12}`): explicit integer realizations `X1, X2` share the rank-3 chirotope
`chi12` with 13 lines (16 vanishing brackets), have trivial signed automorphism group, and lie in
different connected components of Tsukamoto's quotient realization space `R(chi12)`, the positive
quotient `R⁺(chi12)`, the unquotiented realization sets, and the relabeling quotient. Settled by
`smallest_disconnected_realization_space` (does not settle connectedness on 9, 10, or 11 elements). -/
@[open_question, search_keys "oriented matroid" "realization space" "disconnected" "Ringel isotopy" "Tsukamoto" "chirotope" "12 points"]
def TwelvePointDisconnectedRealizationSpace : Prop :=
  SmallestDisconnectedRealizationSpaceStatement

/-- Proof of `TwelvePointDisconnectedRealizationSpace` from
`smallest_disconnected_realization_space`. -/
theorem twelvePointDisconnectedRealizationSpace_proved :
    TwelvePointDisconnectedRealizationSpace :=
  smallest_disconnected_realization_space

end TruthMines.DisconnectedRealizationSpace
