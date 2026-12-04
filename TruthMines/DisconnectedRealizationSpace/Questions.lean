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
     `¬ IsConnected`, `¬ ConnectedSpace`), separate the classes/points of `matX1` and `matX2` into
     distinct connected components, and admit no continuous path joining them.
  4. The signed automorphism group of `chi12` is trivial (`π = 1 ∧ ε = 1`), so the relabeling
     quotient `RelabelingQuotient chi12` is homeomorphic to `RealizationSpace chi12`, is also
     disconnected, separates the relabeling classes of `matX1` and `matX2` into distinct connected
     components, and admits no continuous path joining them.

Scope note (matching `experiments/smallest-disconnected-realization-space/README.md` and
`prior-work.md`): this formalizes the explicit 12-element construction improving Tsukamoto's (2013)
13-element upper bound on the minimum number of elements of a rank-3 oriented matroid with a
disconnected realization space. The literature lower bound (contractibility for fewer than 9
elements, cited in Tsukamoto 2013), connectedness on 9–11 elements, acyclic reorientations / affine
point configurations, and the 940-class computational search in `experiments/` are not formalized
here.
-/

namespace TruthMines.DisconnectedRealizationSpace

/-- Complete statement of the 12-point disconnected realization space theorem, covering chirotope
agreement, the 13 lines / 16 zero brackets, factorization and non-vanishing of the separating
invariant, disconnectedness, distinct connected components, and path-separation of `R(χ)`, `R⁺(χ)`,
and the unquotiented realization sets, triviality of signed automorphisms, and disconnectedness of
the relabeling quotient. -/
def TwelvePointDisconnectedRealizationSpaceStatement : Prop :=
  -- Explicit integer realizations X1, X2 realize the same rank-3 chirotope chi12 with 13 lines / 16 zeros
  (matrixChirotope matX1 = chi12 ∧
   matrixChirotope matX2 = chi12 ∧
   thirteenLines.card = 13 ∧
   lineTriples.card = 16 ∧
   ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
     (chi12 i j k = 0 ↔ ({i, j, k} : Finset (Fin 12)) ∈ lineTriples)) ∧
  -- Bracket factorization and continuous separating invariant on Tsukamoto's quotient R(chi12)
  ((∀ s t : ℝ, det3 (paramVec 1 s t) (paramVec 10 s t) (paramVec 11 s t) =
      (s - 1) ^ 2 * (s ^ 2 - t + 1) * (s * t - s + 1)) ∧
   Continuous sepOnSpace ∧
   (∀ x : RealizationSpace chi12, sepOnSpace x ≠ 0) ∧
   sepOnSpace classX1 = 1 / 2 ∧
   sepOnSpace classX2 = -1 / 2) ∧
  -- Disconnectedness, distinct connected components, and non-existence of paths in R(chi12), R⁺(chi12), and unquotiented sets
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
  -- Trivial signed automorphism group and disconnected relabeling quotient
  ((∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism chi12 π ε → π = 1 ∧ ε = 1) ∧
   Nonempty (RelabelingQuotient chi12 ≃ₜ RealizationSpace chi12) ∧
   (¬ IsPreconnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ IsConnected (Set.univ : Set (RelabelingQuotient chi12)) ∧
    ¬ ConnectedSpace (RelabelingQuotient chi12) ∧
    connectedComponent relabelClassX1 ≠ connectedComponent relabelClassX2 ∧
    ¬ Joined relabelClassX1 relabelClassX2 ∧
    IsEmpty (Path relabelClassX1 relabelClassX2)))

/-- Bundled proof of `TwelvePointDisconnectedRealizationSpaceStatement`. -/
theorem twelve_point_disconnected_realization_space :
    TwelvePointDisconnectedRealizationSpaceStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨matrixChirotope_matX1, matrixChirotope_matX2, thirteenLines_card, lineTriples_card,
      fun i j k hij hik hjk ↦ chi12_eq_zero_iff_lineTriple hij hik hjk⟩
  · exact ⟨det3_paramVec_1_10_11, continuous_sepOnSpace, sepOnSpace_ne_zero,
      sepOnSpace_classX1, sepOnSpace_classX2⟩
  · exact ⟨realizationSpace_disconnected,
      ⟨realizationSpaceHomeomorphPos⟩,
      posRealizationSpace_disconnected,
      realizationSet_disconnected,
      posRealizationSet_disconnected⟩
  · exact ⟨signed_automorphism_trivial,
      ⟨relabelingQuotientHomeomorph⟩,
      relabelingQuotient_disconnected⟩

/-- Existential headline corollary: there exists a realizable rank-3 chirotope on 12 elements
(realized by a rank-3 matrix with a nonzero `3 × 3` bracket) whose Tsukamoto realization space,
positive quotient realization space, and relabeling quotient are all nonempty and not preconnected
(hence disconnected), with trivial signed automorphism group. -/
theorem exists_twelve_point_disconnected_realization_space :
    ∃ χ : Chirotope 12,
      (∃ i j k : Fin 12, χ i j k ≠ 0) ∧
      Nonempty (RealizationSpace χ) ∧
      Nonempty (PosRealizationSpace χ) ∧
      Nonempty (RelabelingQuotient χ) ∧
      ¬ IsPreconnected (Set.univ : Set (RealizationSpace χ)) ∧
      ¬ IsPreconnected (Set.univ : Set (PosRealizationSpace χ)) ∧
      ¬ IsPreconnected (Set.univ : Set (RelabelingQuotient χ)) ∧
      (∀ (π : Equiv.Perm (Fin 12)) (ε : ℤ), IsSignedAutomorphism χ π ε → π = 1 ∧ ε = 1) :=
  ⟨chi12,
   ⟨0, 1, 2, by decide⟩,
   ⟨classX1⟩,
   ⟨posClassX1⟩,
   ⟨relabelClassX1⟩,
   realizationSpace_disconnected.1,
   posRealizationSpace_disconnected.1,
   relabelingQuotient_disconnected.1,
   signed_automorphism_trivial⟩

/-! ## Settled questions -/

/-- **12-Point Rank-3 Oriented Matroid with Disconnected Realization Space** (improving Tsukamoto's
2013 13-element upper bound to 12 elements; the literature lower bound of 9 elements is cited from
Tsukamoto 2013 and not formalized here): explicit integer realizations `X1, X2` share the rank-3
chirotope `chi12` with 13 lines (16 vanishing brackets), have trivial signed automorphism group,
and lie in distinct connected components (with no joining continuous path) of Tsukamoto's quotient
realization space `R(chi12)`, the positive quotient `R⁺(chi12)`, the unquotiented realization sets,
and the relabeling quotient. Settled by `twelve_point_disconnected_realization_space` (does not
settle connectedness on 9, 10, or 11 elements). -/
@[open_question, search_keys "oriented matroid" "realization space" "disconnected" "Ringel isotopy" "Tsukamoto" "chirotope" "12 points"]
def TwelvePointDisconnectedRealizationSpace : Prop :=
  TwelvePointDisconnectedRealizationSpaceStatement

/-- Proof of `TwelvePointDisconnectedRealizationSpace` from
`twelve_point_disconnected_realization_space`. -/
theorem twelvePointDisconnectedRealizationSpace_proved :
    TwelvePointDisconnectedRealizationSpace :=
  twelve_point_disconnected_realization_space

end TruthMines.DisconnectedRealizationSpace
