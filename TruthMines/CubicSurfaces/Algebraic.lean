import TruthMines.CubicSurfaces.Data

/-! # Separability of the vertical projection and the transcendence basis -/

open Finset Filter MvPolynomial TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith IntermediateField
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {L E : Type} [Field L] [Field E] {m : ℕ}

lemma map_line (u v : Vec L) (φ : L →+* E) (F : Form) :
    (restrictLine u v F).map φ = restrictLine (φ ∘ u) (φ ∘ v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp,hr]
  | mul_X p i hp => simp [hp]

lemma vertical_root [CharZero L] {F : Form} (u : Vec L) (t : L) (S : IntermediateField ℚ L)
    (hu : ∀ i, u i ∈ S) (he : value F (along u (vertical L) t) = 0)
    (hd : value (pderiv 2 F) (along u (vertical L) t) ≠ 0) : IsAlgebraic S t := by
  let a : Vec S := fun i => ⟨u i,hu i⟩
  let p := restrictLine a (vertical S) F
  have hp : p.map (algebraMap S L) = restrictLine u (vertical L) F := by
    have v : (algebraMap S L) ∘ vertical S = vertical L := by
      ext i
      fin_cases i <;> simp [vertical]
    rw [map_line,v]
    rfl
  refine ⟨p,?_,by rw [Polynomial.aeval_def,← Polynomial.eval_map,hp,line_value]; exact he⟩
  intro hz
  rw [hz,Polynomial.map_zero] at hp
  have h := line_derivative F u (vertical L)
  rw [← hp] at h
  simp [Fin.sum_univ_four,vertical] at h
  exact hd (by rw [← line_value,vertical,← h,Polynomial.eval_zero])

def generated [CharZero L] (z : Slot m → L) (c : Fin m → L) :=
  adjoin ℚ (Set.range z ∪ Set.range c)

lemma basis_property [CharZero L] {z : Slot m → L} {c : Fin m → L} {F : Form}
    (hi : AlgebraicIndependent ℚ z) (hg : generated z c = ⊤)
    (he : ∀ i, value F (lift z c i) = 0) (hd : ∀ i, grad F z c i 2 ≠ 0) :
    IsTranscendenceBasis ℚ z := by
  refine IntermediateField.tb_iff.mpr ⟨hi,top_unique ?_⟩
  rw [← hg]
  let S := adjoin ℚ (Set.range z)
  refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset
    ((subset_adjoin ℚ _).trans (show (S : Set L) ⊆ S.acl from S.le_acl)) ?_)
  rintro _ ⟨i,rfl⟩
  let u := lift z (fun _ => 0) i
  have ht : along u (vertical L) (c i) = lift z c i := by
    ext j
    fin_cases j <;> simp [u,along,vertical,lift]
  apply mem_acl.mpr
  refine vertical_root (F := F) u (c i) S ?_ (by rw [ht]; exact he i)
    (by rw [ht]; exact hd i)
  have hz (j) : z j ∈ S := subset_adjoin _ _ (Set.mem_range_self _)
  intro j
  fin_cases j <;> simp [u,lift,hz]

end CubicSurfaces
