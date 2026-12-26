/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.SpectralObjectPagesConvergence

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v
variable {C : Type u} [Category.{v,u} C] [Abelian C]
    (Y : Abelian.SpectralObject C EInt) [Y.IsFirstQuadrant]

set_option backward.isDefEq.respectTransparency false

theorem rectanglePageZero (m n : ℕ)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j)))
    (r : ℕ) (i j : ℕ) (hij : m < i ∨ n < j) :
    IsZero ((Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)).X (i,j)) := by
  induction r with
  | zero => exact h i j hij
  | succ r ih =>
    let K := Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)
    have hz : IsZero (K.homology (i,j)) :=
      (K.sc (i,j)).isZero_homology_of_isZero_X₂ ih
    exact hz.of_iso (Y.E₂SpectralSequenceNat.iso ((r:ℤ)+2) ((r.succ:ℤ)+2) (i,j)).symm

theorem rectangleCornerOutZero (m n : ℕ)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j)))
    (r : ℕ) (x : ℕ × ℕ) :
    (Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)).d (m,n) x = 0 := by
  let K := Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)
  by_cases hr : (ComplexShape.spectralSequenceNat (((r:ℤ)+2),1-((r:ℤ)+2))).Rel (m,n) x
  · have hs := (ComplexShape.spectralSequenceNat_rel_iff _ _ _).mp hr
    have hx : m < x.1 := by omega
    exact (rectanglePageZero Y m n h r x.1 x.2 (Or.inl hx)).eq_of_tgt _ _
  · exact K.shape _ _ hr

theorem rectangleCornerInZero (m n : ℕ)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j)))
    (r : ℕ) (x : ℕ × ℕ) :
    (Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)).d x (m,n) = 0 := by
  let K := Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)
  by_cases hr : (ComplexShape.spectralSequenceNat (((r:ℤ)+2),1-((r:ℤ)+2))).Rel x (m,n)
  · have hs := (ComplexShape.spectralSequenceNat_rel_iff _ _ _).mp hr
    have hx : n < x.2 := by omega
    exact (rectanglePageZero Y m n h r x.1 x.2 (Or.inr hx)).eq_of_src _ _
  · exact K.shape _ _ hr

def rectangleCornerPageIso (m n : ℕ)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j))) (r : ℕ) :
    (Y.E₂SpectralSequenceNat.page 2).X (m,n) ≅ (Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)).X (m,n) := by
  induction r with
  | zero => exact Iso.refl _
  | succ r ih =>
    let K := Y.E₂SpectralSequenceNat.page ((r:ℤ)+2)
    let S := K.sc (m,n)
    let d := ShortComplex.HomologyData.ofZeros S
      (rectangleCornerInZero Y m n h r _) (rectangleCornerOutZero Y m n h r _)
    have e : K.homology (m,n) ≅ K.X (m,n) := d.left.homologyIso
    exact ih ≪≫ e.symm ≪≫ Y.E₂SpectralSequenceNat.iso ((r:ℤ)+2) ((r.succ:ℤ)+2) (m,n)

theorem rectangleFiltrationStep (t j : ℕ) (hj : j ≤ t)
    (h : IsZero ((Y.E₂SpectralSequenceNat.page ((t:ℤ)+2)).X (t-j,j))) :
    spectralAbutmentFiltration Y t (j:ℤ) =
      spectralAbutmentFiltration Y t (WithBotTop.coe ((j:ℤ)+1)) := by
  have e := spectralFirstQuadrantPageGradedIso Y (t-j) j ((t:ℤ)+2)
    (by omega) (by omega) (by omega)
  have hsum : ((t-j:ℕ):ℤ)+(j:ℤ) = (t:ℤ) := by omega
  let f := spectralFiltrationInclusion Y (((t-j:ℕ):ℤ)+(j:ℤ))
       (coreE₂CohomologicalNat.le₁₂ (t-j,j))
  have hz : IsZero (cokernel f) := h.of_iso e.symm
  letI : Epi f := Preadditive.epi_of_isZero_cokernel _ hz
  letI : IsIso f := isIso_of_mono_of_epi _
  have he : spectralAbutmentFiltration Y (((t-j:ℕ):ℤ)+(j:ℤ)) (j:ℤ) =
      spectralAbutmentFiltration Y (((t-j:ℕ):ℤ)+(j:ℤ)) (WithBotTop.coe ((j:ℤ)+1)) := by
    apply Subobject.mk_eq_mk_of_comm _ _ (asIso f)
    exact spectralFiltrationInclusion_ι Y _ _
  rw [hsum] at he
  exact he

/-- First-quadrant rectangle support forces vanishing of the genuine abutment
above the sum of its two edge lengths. -/
theorem rectangleAbutmentZero (m n t : ℕ) (ht : m+n < t)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j))) :
    IsZero (spectralAbutment Y t) := by
  let F (j : ℕ) := spectralAbutmentFiltration Y t (j:ℤ)
  have hb : F 0 = ⊥ := (spectralFirstQuadrantFiltration_bounds Y t).1
  have hu : F (t+1) = ⊤ := by
    simpa [F] using (spectralFirstQuadrantFiltration_bounds Y t).2
  have hstep (j : ℕ) (hj : j ≤ t) : F j = F (j+1) := by
    have h' : m < t-j ∨ n < j := by omega
    simpa [F] using rectangleFiltrationStep Y t j hj (rectanglePageZero Y m n h t (t-j) j h')
  have hall (j : ℕ) (hj : j ≤ t+1) : F j = ⊥ := by
    induction j with
    | zero => exact hb
    | succ j ih => rw [← hstep j (by omega)]; exact ih (by omega)
  have he : (⊤ : Subobject (spectralAbutment Y t)) = ⊥ := hu.symm.trans (hall _ le_rfl)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (Subobject.mk_eq_bot_iff_zero).mp
  simpa only [Subobject.mk_eq_top_of_isIso] using he

/-- At the top total degree the actual HSS corner survives and equals the
actual abutment, through the consecutive page maps and filtration quotient. -/
def rectangleCornerAbutmentIso (m n : ℕ)
    (h : ∀ i j : ℕ, m < i ∨ n < j → IsZero ((Y.E₂SpectralSequenceNat.page 2).X (i,j))) :
    (Y.E₂SpectralSequenceNat.page 2).X (m,n) ≅ spectralAbutment Y ((m:ℤ)+(n:ℤ)) := by
  let t := m+n
  let F (j : ℕ) := spectralAbutmentFiltration Y t (j:ℤ)
  have hb : F 0 = ⊥ := (spectralFirstQuadrantFiltration_bounds Y t).1
  have hu : F (t+1) = ⊤ := by
    simpa [F] using (spectralFirstQuadrantFiltration_bounds Y t).2
  have hstep (j : ℕ) (hj : j ≤ t) (hne : j ≠ n) : F j = F (j+1) := by
    have h' : m < t-j ∨ n < j := by dsimp [t] at *; omega
    simpa [F] using rectangleFiltrationStep Y t j hj (rectanglePageZero Y m n h t (t-j) j h')
  have hlow (j : ℕ) (hj : j ≤ n) : F j = ⊥ := by
    induction j with
    | zero => exact hb
    | succ j ih => rw [← hstep j (by dsimp [t]; omega) (by omega)]; exact ih (by omega)
  have hhigh (k : ℕ) (hk : k ≤ m) : F (t+1-k) = ⊤ := by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      have h' : t+1-k = t+1-(k+1)+1 := by dsimp [t]; omega
      rw [hstep (t+1-(k+1)) (by dsimp [t]; omega) (by dsimp [t]; omega), ← h']
      exact ih (by omega)
  have hlo : spectralAbutmentFiltration Y ((m:ℤ)+(n:ℤ)) (n:ℤ) = ⊥ := by
    simpa [F,t] using hlow n le_rfl
  have hhi : spectralAbutmentFiltration Y ((m:ℤ)+(n:ℤ)) (WithBotTop.coe ((n:ℤ)+1)) = ⊤ := by
    have he : t+1-m = n+1 := by dsimp [t]; omega
    simpa [F,t,he] using hhigh m le_rfl
  let q := (n:ℤ)
  let N := ((m:ℤ)+(n:ℤ))
  let f := spectralFiltrationInclusion Y N (coreE₂CohomologicalNat.le₁₂ (m,n))
  have hz : IsZero (spectralFiltrationObject Y N q) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (image.ι (spectralFiltrationMap Y N q))).mp
    rw [Category.id_comp,zero_comp]
    exact (Subobject.mk_eq_bot_iff_zero).mp hlo
  have hf : f = 0 := hz.eq_of_src _ _
  let e : cokernel f ≅ spectralFiltrationObject Y N (WithBotTop.coe (q+1)) :=
    eqToIso (congrArg (fun g => cokernel g) hf) ≪≫ cokernelZeroIsoTarget
  letI : IsIso (image.ι (spectralFiltrationMap Y N (WithBotTop.coe (q+1)))) :=
    (Subobject.isIso_iff_mk_eq_top _).mpr hhi
  exact rectangleCornerPageIso Y m n h t ≪≫
    spectralFirstQuadrantPageGradedIso Y m n ((t:ℤ)+2) (by omega)
      (by dsimp [t]; omega) (by dsimp [t]; omega) ≪≫
    e ≪≫ asIso (image.ι (spectralFiltrationMap Y N (WithBotTop.coe (q+1))))

end TruthMines.Core.CategoryTheory
