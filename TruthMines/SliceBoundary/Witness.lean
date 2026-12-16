import TruthMines.SliceBoundary.Simple

/-! A finite set of basis coefficients suffices to define a slice cover. -/

open Module Finset TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E]

def entries (U : Submodule E (ι → E)) : Set E :=
  Set.range fun p : Fin (finrank E U) × ι => (finBasis E U p.1).val p.2

theorem descend (U : Submodule E (ι → E))
    (h : entries U ⊆ Set.range (algebraMap K E)) :
    ∃ V : Submodule K (ι → K), codim V = codim U ∧ ∀ x ∈ V, embed E x ∈ U := by
  let B := finBasis E U
  have hh (i : Fin (finrank E U)) (j : ι) :
      ∃ x : K, algebraMap K E x = (B i).val j := h ⟨(i,j),rfl⟩
  choose v hv using hh
  let L : (ι → K) →ₗ[K] (ι → E) :=
    { toFun := embed E
      map_add' := by intro x y; funext j; simp [embed]
      map_smul' := by intro c x; funext j; simp [embed, Algebra.smul_def] }
  have he : L ∘ v = U.subtype ∘ B := by funext i j; exact hv i j
  have hi : LinearIndependent K v := by
    apply LinearIndependent.of_comp L
    rw [he]
    have hinj : Function.Injective fun k : K => k • (1 : E) := by
      simpa only [Algebra.smul_def, mul_one] using (algebraMap K E).injective
    exact LinearIndependent.restrict_scalars hinj
      (B.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective))
  refine ⟨Submodule.span K (Set.range v), ?_, ?_⟩
  · rw [codim, finrank_span_eq_card hi, Fintype.card_fin]
    rfl
  · have hl : Submodule.span K (Set.range v) ≤ (U.restrictScalars K).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (L ∘ v) i ∈ U
      rw [he]
      exact (B i).property
    exact fun _ hx => hl hx

theorem define_cover (T : Table ι K) (U V W : Submodule E (ι → E))
    (h : Vanishes (changeField T) U V W)
    (hs : entries U ∪ entries V ∪ entries W ⊆ Set.range (algebraMap K E)) :
    sliceRank T ≤ codim U + codim V + codim W := by
  obtain ⟨A,ha,hA⟩ := descend (K := K) U (fun _ hx => hs (.inl (.inl hx)))
  obtain ⟨B,hb,hB⟩ := descend (K := K) V (fun _ hx => hs (.inl (.inr hx)))
  obtain ⟨C,hc,hC⟩ := descend (K := K) W (fun _ hx => hs (.inr hx))
  apply sliceRank_le
  refine ⟨A,B,C,?_,by rw [ha,hb,hc]⟩
  intro x hx y hy z hz
  apply (algebraMap K E).injective
  rw [← extend_form, map_zero]
  exact h _ (hA x hx) _ (hB y hy) _ (hC z hz)

end
end TruthMines.SliceBoundary
