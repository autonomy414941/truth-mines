module

public import TruthMines.Results.FewDistances.ThreeDistance64.BipyramidBalance

/-! # Affine basis and spanning directions from the source pentad -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Three base marks and either apex are an affine basis. -/
theorem exists_bipyramid_apex_basis (R : Fin 5 → E)
    (hdim : Module.finrank ℝ E=3)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => R (j.succAbove i)))
    (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (k : Fin 2) :
    ∃ B : AffineBasis (Fin 4) ℝ E,
      (∀ i : Fin 3,B i.castSucc=R (e (.inl i))) ∧ B (Fin.last 3)=R (e (.inr k)) := by
  let l := if k=0 then (1:Fin 2) else 0
  have hkl : k≠l := by fin_cases k <;> decide
  let d := e (.inr l)
  let p : Fin 4 → Fin 5 := Fin.snoc (fun i => e (.inl i)) (e (.inr k))
  have hpB (i : Fin 3) : p i.castSucc=e (.inl i) := Fin.snoc_castSucc _ _ _
  have hpA : p (Fin.last 3)=e (.inr k) := Fin.snoc_last _ _
  have hpi : Function.Injective p := by
    intro i j h
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
    · rw [hpB,hpB] at h
      exact congrArg Fin.castSucc (Sum.inl.inj (e.injective h))
    · rw [hpB,hpA] at h
      exact (Sum.inl_ne_inr (e.injective h)).elim
    · rw [hpA,hpB] at h
      exact (Sum.inl_ne_inr (e.injective h.symm)).elim
    · rfl
  have hpd (i : Fin 4) : p i≠d := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
    · intro h
      rw [hpB] at h
      exact Sum.inl_ne_inr (e.injective h)
    · intro h
      rw [hpA] at h
      exact hkl (Sum.inr.inj (e.injective h))
  have hG (i : Fin 4) : ∃ j : Fin 4,d.succAbove j=p i := Fin.exists_succAbove_eq (hpd i)
  choose g hg using hG
  have hgi : Function.Injective g := by
    intro i j h
    apply hpi
    rw [← hg i,← hg j,h]
  have hI := (hind d).comp_embedding (⟨g,hgi⟩ : Fin 4 ↪ Fin 4)
  change AffineIndependent ℝ (fun i : Fin 4 => R (d.succAbove (g i))) at hI
  simp only [hg] at hI
  have hT := hI.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [hdim])
  let B : AffineBasis (Fin 4) ℝ E := ⟨fun i => R (p i),hI,hT⟩
  exact ⟨B,fun i => congrArg R (hpB i),congrArg R hpA⟩

/-- The three base-to-apex differences span the whole ambient space. -/
theorem span_bipyramid_apex_differences (R : Fin 5 → E)
    (hdim : Module.finrank ℝ E=3)
    (hind : ∀ j : Fin 5, AffineIndependent ℝ (fun i : Fin 4 => R (j.succAbove i)))
    (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (k : Fin 2) :
    Submodule.span ℝ (Set.range (fun i : Fin 3 => R (e (.inl i))-R (e (.inr k))))=⊤ := by
  obtain ⟨B,hB,hK⟩ := exists_bipyramid_apex_basis R hdim hind e k
  have hspan : vectorSpan ℝ (Set.range B)=⊤ := by
    rw [← direction_affineSpan,B.tot,AffineSubspace.direction_top]
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_range_self (Fin.last 3))] at hspan
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro x ⟨y,⟨j,rfl⟩,rfl⟩
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
  · exact Submodule.subset_span ⟨j,by rw [hB,hK]; rfl⟩
  · simp

end TruthMines.FewDistances.ThreeDistance64
