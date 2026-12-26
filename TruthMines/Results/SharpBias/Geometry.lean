module

public import TruthMines.Results.SharpBias.Bilinear
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! Geometric rank via transcendence degree. The rank of a finite set
in the algebraic matroid is the number of algebraically independent
coordinates in a transcendence basis selected from that set. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open AlgebraicIndependent Set
noncomputable section

variable {F K I J O : Type} [Field F] [Field K] [Algebra F K]

variable [Fintype I] [Fintype J]

theorem free_points (F ι : Type) [Field F] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : IsAlgClosed E)
      (x : ι → E), AlgebraicIndependent F x := by
  let R := MvPolynomial ι F
  let L := FractionRing R
  let E := AlgebraicClosure L
  have hi := (IsTranscendenceBasis.mvPolynomial ι F).1
  have hj := hi.map' (f := IsScalarTower.toAlgHom F R L) (IsFractionRing.injective R L)
  let f := IsScalarTower.toAlgHom F L E
  exact ⟨E, inferInstance, inferInstance, inferInstance, _, hj.map' (f := f) f.injective⟩

theorem free_rank {x : I → K} (h : AlgebraicIndependent F x) :
    (matroid F K).eRk (range x) = ↑(Fintype.card I) := by
  have hi : (matroid F K).Indep (range x) := h.to_subtype_range
  rw [hi.eRk_eq_encard, ← (Set.finite_range x).cast_ncard_eq,
    Set.ncard_range_of_injective h.injective, Nat.card_eq_fintype_card]

omit [Field K] in
theorem range_size (x : I → K) : (range x).encard ≤ ↑(Fintype.card I) := by
  simpa [ENat.card_eq_coe_fintype_card] using encard_image_le x univ

theorem recover_size {x : I → K} (h : AlgebraicIndependent F x) {S : Set K} (z : J → K)
    (hs : range x ⊆ (matroid F K).closure (S ∪ range z)) :
    ↑(Fintype.card I) ≤ (matroid F K).eRk S + ↑(Fintype.card J) := by
  rw [← free_rank h]
  refine ((matroid F K).eRk_mono hs).trans ?_
  rw [Matroid.eRk_closure_eq]
  exact ((matroid F K).eRk_union_le_eRk_add_encard _ _).trans
    (add_le_add_right (range_size z) _)

theorem GeomAtLeast.sides {T : O → I → J → F} {r : ℕ} (h : GeomAtLeast T r) :
    r ≤ Fintype.card I ∧ r ≤ Fintype.card J := by
  constructor
  · obtain ⟨E, _, _, _, y, hy⟩ := free_points F J
    have hh := h E 0 y (by simp [pair])
    have h' := (add_le_add_left ((matroid F E).eRk_mono
      (subset_union_right (s := range (0 : I → E)) (t := range y))) r).trans hh
    rw [free_rank hy] at h'
    norm_cast at h'
    omega
  · obtain ⟨E, _, _, _, x, hx⟩ := free_points F I
    have hh := h E x 0 (by simp [pair])
    have h' := (add_le_add_left ((matroid F E).eRk_mono
      (subset_union_left (s := range x) (t := range (0 : J → E)))) r).trans hh
    rw [free_rank hx] at h'
    norm_cast at h'
    omega

end
end TruthMines.Results.SharpBias
