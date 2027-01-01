module

public import TruthMines.Results.FanSubfieldObstruction.FiveSetReconstruction
public import TruthMines.Results.FanSubfieldObstruction.Nrc11Kernel
public import TruthMines.Results.FanSubfieldObstruction.TwoCenterWeights

/-!
# Failure of five-set vanishing under double projection

Every nonzero parent kernel in characteristic three has a canonical double
projection violating five-set vanishing. An 11-point normal rational curve
over the field of order 81 realizes this obstruction.
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

namespace TruthMines.FanSubfieldObstruction

open Finset TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- The proposed five-set descent condition on the actual doubly projected vector. -/
def FiveSetDescent.Statement (K : Type*) [Field K] : Prop :=
  ∀ (v : Fin 11 → Fin 6 → K), IsArc v →
    ∀ y : Finset (Fin 11) → K, InChowdhuryLeftKernel v 2 y →
      ∀ (x : Fin 11) (z : Fin 10) (A U : Finset (Fin 9)),
        A.card = 5 → U.card = 2 → Disjoint A U →
        fiveSetWeight A (fun T => twoCenterKernel x z y T *
          ∏ u ∈ U, detRow (projectFrom (projectFrom v x) z) u T) = 0

/-- H4*(6) over a specified field. The campaign conjectures this in characteristic three. -/
def H4Star6.Statement (K : Type*) [Field K] : Prop :=
  ∀ (v : Fin 11 → Fin 6 → K), IsArc v →
    (∃ (y : Finset (Fin 11) → K), InChowdhuryLeftKernel v 2 y ∧
      ∃ C, C.card = 5 ∧ y C ≠ 0) → LiesOnNRC v

/-- The first open dimension of the characteristic-three MDS campaign over GF(81):
an 83-arc in projective dimension 29 does not exist. -/
def MdsGF81Dimension30.Statement : Prop :=
  ¬ ∃ v : Fin 83 → Fin 30 → GaloisField 3 4, IsArc v

/-- For any nonzero row, any disjoint determinant pair gives a nonzero
five-set weight on an actual projection outside that row and pair. -/
theorem exists_nonzero_projected_fiveSetWeight [CharP K 3]
    {v : Fin 11 → Fin 6 → K} (hv : IsArc v) {y : Finset (Fin 11) → K}
    (hy : InChowdhuryLeftKernel v 2 y) {C U : Finset (Fin 11)}
    (hC : C.card = 5) (hyC : y C ≠ 0) (hU : U.card = 2) (hd : Disjoint C U) :
    ∃ (x : Fin 11) (z : Fin 10) (A V : Finset (Fin 9)),
      A.map (twoCenterEmbedding x z).toEmbedding = C ∧
      V.map (twoCenterEmbedding x z).toEmbedding = U ∧
      A.card = 5 ∧ V.card = 2 ∧ Disjoint A V ∧
      InChowdhuryLeftKernel (projectFrom (projectFrom v x) z) 2 (twoCenterKernel x z y) ∧
      InFanKernelD (projectFrom (projectFrom v x) z) 2 (twoCenterKernel x z y) ∧
      fiveSetWeight A (fun T => twoCenterKernel x z y T *
        ∏ u ∈ V, detRow (projectFrom (projectFrom v x) z) u T) ≠ 0 := by
  classical
  have hn : y C * ∏ u ∈ U, detRow v u C ≠ 0 :=
    mul_ne_zero hyC (prod_ne_zero_iff.mpr (fun u hu =>
      detRow_ne_zero_of_isArc hv hC (disjoint_right.mp hd hu)))
  rw [← reconstruct_chowdhury_fiveSetWeight hy hC hU hd] at hn
  obtain ⟨P, hP, hweight⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hP
  obtain ⟨x, z, rfl⟩ := exists_centerPair hcard
  obtain ⟨hrest, hPC⟩ := subset_sdiff.mp hsub
  obtain ⟨A, hA⟩ := exists_map_twoCenterEmbedding x z hPC
  obtain ⟨V, hV⟩ := exists_map_twoCenterEmbedding x z (subset_sdiff.mp hrest).2
  have hcA : A.card = 5 := by rw [← card_map (twoCenterEmbedding x z).toEmbedding, hA, hC]
  have hcV : V.card = 2 := by rw [← card_map (twoCenterEmbedding x z).toEmbedding, hV, hU]
  have hdAV : Disjoint A V := by rwa [← disjoint_map (twoCenterEmbedding x z).toEmbedding, hA, hV]
  obtain ⟨c, _, hscale⟩ := twoCenter_fiveSetWeight hv x z y
  have heq := hscale A V hcV
  rw [hA, hV] at heq
  rw [heq] at hweight
  exact ⟨x, z, A, V, hA, hV, hcA, hcV, hdAV, (twoCenterKernel_mem hv x z hy).1,
    (twoCenterKernel_mem hv x z hy).2, right_ne_zero_of_mul hweight⟩

private theorem violates_fiveSetDescent_of_kernel [CharP K 3] {v : Fin 11 → Fin 6 → K}
    (hv : IsArc v) {y : Finset (Fin 11) → K} (hy : InChowdhuryLeftKernel v 2 y)
    {C : Finset (Fin 11)} (hC : C.card = 5) (hyC : y C ≠ 0) : ¬ FiveSetDescent.Statement K := by
  intro hdes
  have hcard : 2 ≤ (univ \ C).card := by
    rw [card_sdiff_of_subset (subset_univ C), hC, card_univ, Fintype.card_fin]
    decide
  obtain ⟨U, hsub, hU⟩ := exists_subset_card_eq hcard
  obtain ⟨x, z, A, V, _, _, hA, hV, hd, _, _, hn⟩ :=
    exists_nonzero_projected_fiveSetWeight hv hy hC hyC hU (subset_sdiff.mp hsub).2.symm
  exact hn (hdes v hv y hy x z A V hA hV hd)

/-- Universal five-set descent fails over every characteristic-three field
with at least 11 elements. -/
theorem not_fiveSetDescent_of_11_nodes [CharP K 3] (emb : Fin 11 ↪ K) :
    ¬ FiveSetDescent.Statement K := by
  obtain ⟨_, hv, _, _, hy, _, hC, hyC⟩ := affineNrc_11_kernel emb
  exact violates_fiveSetDescent_of_kernel hv hy hC hyC

/-- A normal rational curve over GF(81) refutes universal five-set descent. -/
theorem not_fiveSetDescent_gf81 : ¬ FiveSetDescent.Statement (GaloisField 3 4) := by
  obtain ⟨_, hv, _, _, hy, _, hC, hyC⟩ := nrc_11_kernel_gf81
  exact violates_fiveSetDescent_of_kernel hv hy hC hyC

end TruthMines.FanSubfieldObstruction
