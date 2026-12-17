import TruthMines.PlanarPhoton.Trace

/-!
# An orthonormal eigenbasis for a compact symmetric operator

Assemble bases of the eigenspaces, including the zero eigenspace. Mathlib's
compact spectral theorem supplies density.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

open Module.End

theorem eigenbasis (S : H →L[ℝ] H) (hc : IsCompactOperator S) (hs : S.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ H), ∀ i, ∃ a : ℝ, S (b i) = a • b i := by
  let V (a : ℝ) := eigenspace S.toLinearMap a
  have good (a : ℝ) : ∃ w : Set (V a), Nonempty (HilbertBasis w ℝ (V a)) := by
    have : CompleteSpace (V a) := (S.isClosed_eigenspace a).completeSpace_coe
    obtain ⟨w,b,_⟩ := exists_hilbertBasis ℝ (V a)
    exact ⟨w, ⟨b⟩⟩
  choose w hw using good
  let b (a : ℝ) := (hw a).some
  let v : (Σ a : ℝ, w a) → H := fun i => (b i.1 i.2).val
  have ortho : Orthonormal ℝ v := by
    constructor
    · rintro ⟨a,i⟩
      exact (b a).orthonormal.norm_eq_one i
    · rintro ⟨a,i⟩ ⟨c,j⟩ ne
      by_cases e : a = c
      · subst c
        exact (b a).orthonormal.inner_eq_zero (show i ≠ j from fun h => ne (by rw [h]))
      · exact hs.orthogonalFamily_eigenspaces e (b a i) (b c j)
  have total : (Submodule.span ℝ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs,
      ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro a
    rw [Submodule.mem_orthogonal]
    intro y hy
    let T := (innerSL ℝ x).comp (V a).subtypeL
    have incl : Submodule.span ℝ (range (b a)) ≤ T.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪x,(b a i).val⟫_ℝ = 0
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span
        (show v ⟨a,i⟩ ∈ range v from mem_range_self _))
    have top := Submodule.topologicalClosure_minimal _ incl T.isClosed_ker
    rw [(b a).dense_span] at top
    rw [real_inner_comm]
    exact (show (⟨y,hy⟩ : V a) ∈ T.ker from top Submodule.mem_top)
  refine ⟨_, HilbertBasis.mkOfOrthogonalEqBot ortho total, ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact fun i => ⟨i.1, mem_eigenspace_iff.mp (b i.1 i.2).property⟩

end TruthMines.PlanarPhoton
