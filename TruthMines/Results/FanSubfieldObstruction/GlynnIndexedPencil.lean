module

public import TruthMines.Results.FanSubfieldObstruction.GlynnIncidenceBasis
public import TruthMines.Results.FanSubfieldObstruction.GlynnInterpolation
public import TruthMines.Results.FanSubfieldObstruction.GlynnRationalLines

/-!
# The finite height pencil in lexicographic coordinates

Every entry uses six five-point interpolation residuals and the fixed
systematic basis. A split certificate for these indexed matrices therefore
certifies the original determinant equations over any extension.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

/-- The mixed matrix over the base field, in the verifier's row and column order. -/
def mixed (h : Fin 10 → F9) : Matrix (Fin 210) (Fin 77) F9 :=
  fun s k => ∑ j : Fin 6, basisEntry (extn s j) k *
    residualHeight (.id F9) (extn s j) (pivotLabel s) h

private noncomputable def pivot (S : Finset (Fin 11)) : Fin 11 :=
  if hs : S.card = 4 ∧ 0 ∉ S then (pivotLabel (face.symm ⟨S,hs⟩)).succ else 0

private theorem pivot_ok (S : Finset (Fin 11)) (hs : S.card = 4) (hz : 0 ∉ S) :
    pivot S ∉ insert 0 S := by
  obtain ⟨s,he⟩ := face.surjective (⟨S,hs,hz⟩ : GlynnFace)
  have hp : (pivotLabel s).succ ∉ (face s).val := pivotLabel_outside s
  rw [he] at hp
  simp [pivot, hs, hz, ← he, hp]

private theorem extension_sum (s : Fin 210) (g : Finset (Fin 11) → F9) :
    (∑ i ∈ glynnExtensions (face s), g (insert i (face s).val)) =
      ∑ j, g (row (extn s j)).val := by
  let S := face s
  have hprod : (∑ C : GlynnRow, glynnIncidence S C * g C.val) =
      ∑ i ∈ glynnExtensions S, g (insert i S.val) := by
    simp only [glynnIncidence, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi0, hi'⟩ := mem_erase.mp hi
    have hiS := (mem_sdiff.mp hi').2
    let D : GlynnRow := ⟨insert i S.val, by rw [card_insert_of_notMem hiS, S.property.1],
      by simp [hi0.symm, S.property.2]⟩
    rw [sum_eq_single D]
    · simp [D]
    · intro C _ hC
      have hn : insert i S.val ≠ C.val := fun e => hC (Subtype.ext e.symm)
      simp [hn]
    · simp
  refine hprod.symm.trans (sum_supported (fun j => row (extn s j)) (row.injective.comp (extn_inj s))
    (fun C => glynnIncidence S C * g C.val) _ ?_ ?_)
  · intro j
    rw [incidence_eq, ite_eq_left ((extension_cover s _).mpr ⟨j,rfl⟩), one_mul]
  · intro C hn
    rw [incidence_eq, ite_eq_right (fun h => by obtain ⟨j,hj⟩ := (extension_cover s _).mp h; exact hn j hj),
      zero_mul]

private theorem mixed_eq (h : Fin 10 → F9) (s : Fin 210) (k : Fin 77) :
    glynnMixedMatrix (glynnColumns basis) pivot h (face s) k = mixed h s k := by
  let S := face s
  let g := fun C => glynnColumns basis C k *
    (detRow (glynnLift (.id F9) h) (pivot S.val) C / detRow (glynnLift (.id F9) h) 0 C)
  change (∑ i ∈ glynnExtensions S, g (insert i S.val)) = _
  rw [extension_sum s g]
  apply sum_congr rfl
  intro j _
  have hp : pivot S.val = (pivotLabel s).succ := by
    simp [S,pivot,(face s).property.1,(face s).property.2]
  simp [g, hp, minor_ratio_eq_residual, glynnColumns, (row _).property.1,
    (row _).property.2, basis]

private noncomputable def liftCertificate (a b : Fin 10 → F9) (cert : SplitRowCertificate (mixed a) (mixed b)) :
    SplitRowCertificate (glynnMixedMatrix (glynnColumns basis) pivot a)
      (glynnMixedMatrix (glynnColumns basis) pivot b) where
  combine := fun k S => cert.combine k (face.symm S)
  rows := cert.rows
  left := cert.left
  right := cert.right
  nonzero := cert.nonzero
  independent := cert.independent
  left_eq := by
    apply Matrix.ext
    intro i k
    rw [← cert.left_eq]
    exact Fintype.sum_equiv face.symm
      (fun S => cert.combine i (face.symm S) * glynnMixedMatrix (glynnColumns basis) pivot a S k)
      (fun s => cert.combine i s * mixed a s k) (by
        intro S
        obtain ⟨s,rfl⟩ := face.surjective S
        simp only [mixed_eq, Equiv.symm_apply_apply])
  right_eq := by
    apply Matrix.ext
    intro i k
    rw [← cert.right_eq]
    exact Fintype.sum_equiv face.symm
      (fun S => cert.combine i (face.symm S) * glynnMixedMatrix (glynnColumns basis) pivot b S k)
      (fun s => cert.combine i s * mixed b s k) (by
        intro S
        obtain ⟨s,rfl⟩ := face.surjective S
        simp only [mixed_eq, Equiv.symm_apply_apply])

/-- A certificate on the indexed residual matrices removes a whole rational
height line, simultaneously in every extension. -/
theorem exclude_line {L : Type*} [Field L] (line : GlynnChartLine)
    (cert : SplitRowCertificate (mixed line.origin) (mixed line.direction))
    (φ : F9 →+* L) (t : L) (ht : ∀ s, t ≠ φ s) :
    ¬ DeficientGlynnHeight φ (line.eval φ t) := by
  intro hd
  obtain ⟨y,⟨C,hC,hn⟩,hy⟩ := hd.2
  exact hn (glynn_line_exclusion_of_certificate φ _ _ t ht pivot pivot_ok (glynnColumns basis)
    (glynn_incidence_span basis extract combine reconstruct φ)
    (liftCertificate _ _ cert) hd.1 hy C hC)

/-- The concrete finite certificates suffice for the original quadratic-extension statement. -/
theorem exclusion_of_line_certificates
    (cert : ∀ line : GlynnChartLine, line.Admissible →
      Nonempty (SplitRowCertificate (mixed line.origin) (mixed line.direction))) :
    GlynnLiftExclusionStatement := by
  apply glynnLiftExclusionStatement_iff_admissible_lines.mpr
  intro line ha φ t ht
  exact exclude_line line (cert line ha).some φ t ht

end TruthMines.FanSubfieldObstruction.GlynnBoundary
