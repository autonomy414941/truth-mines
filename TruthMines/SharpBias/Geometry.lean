import TruthMines.SharpBias.Bilinear
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-! Geometric rank via transcendence degree. The rank of a finite set
in the algebraic matroid is the number of algebraically independent
coordinates in a transcendence basis selected from that set. -/

namespace TruthMines.SharpBias
open AlgebraicIndependent Set
noncomputable section

variable {F K I J O : Type} [Field F] [Field K] [Algebra F K]

def liftTensor (K : Type) [Field K] [Algebra F K] (T : O → I → J → F) : O → I → J → K :=
  fun o i j => algebraMap F K (T o i j)

variable [Fintype I] [Fintype J]

/-- Every point on the zero variety of the contraction, over any field
extension, has coordinate transcendence degree at most the ambient
dimension minus r. Equivalently, the zero variety has codimension ≥ r. -/
def GeomAtLeast (T : O → I → J → F) (r : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (x : I → E) (y : J → E),
    (∀ o, pair (liftTensor E T o) x y = 0) →
      (matroid F E).eRk (range x ∪ range y) + r ≤
        (↑(Fintype.card I + Fintype.card J) : ℕ∞)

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
end TruthMines.SharpBias
