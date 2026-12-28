module

public import TruthMines.Results.ZetaMultiplicity.AffineInduction
public import TruthMines.Results.ZetaMultiplicity.ProjectiveIndicator
public import TruthMines.Results.ZetaMultiplicity.EvenMaximum
import TruthMines.Results.ZetaMultiplicity.Transvections
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# The maximum irreducible degree of PGL₂ in odd characteristic

The indicator handles the case of no translation invariants. Otherwise
a line in those invariants gives the index bound. Comparing the affine
subgroup of PSL₂ with the translations detects a degree attaining it.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Artin Matrix Subgroup
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type} [Field F] [Fintype F]
    [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)]

attribute [local instance] finite_projective

omit [TopologicalSpace PGL(2,F)] [DiscreteTopology PGL(2,F)] in
private theorem affine_index :
    (additive F ⊔ (dilate F).range).index = Fintype.card F + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(additive F ⊔ (dilate F).range : Subgroup _)))
  rw [card_mul_index,card_PGL₂,card_SL₂,sup_comm,← Nat.card_congr dilate_pair.equiv,Nat.card_prod,
    card_dilate,card_additive,mul_comm (Fintype.card F)]

theorem degree_le (hq : Fintype.card F % 2 = 1) (i : Irr ℂ PGL(2,F)) :
    i.rep.dim ≤ Fintype.card F + 1 := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  rcases Nat.eq_zero_or_pos ((cosetRep (additive F)).mult i) with h | h
  · have := codimension_le (two_ne hq) i
    omega
  · rw [← affine_index]
    exact affine_degree dilate_pair.normalizes i h

private theorem affine_kernel (i : Irr ℂ PGL(2,F))
    (h : (cosetRep (additive F)).mult i = i.rep.dim) :
    (cosetRep (squareTorus F ⊔ additive F)).mult i = i.rep.dim := by
  rw [mult,pair_comm,cosetRep,pair_perm] at h
  have he : (i.rep.restrict (additive F)).ρ.invariants = ⊤ :=
    Submodule.eq_top_of_finrank_eq h
  have hk : additive F ≤ i.rep.ρ.ker := by
    intro g hg
    apply LinearMap.ext
    intro x
    have hx : x ∈ (i.rep.restrict (additive F)).ρ.invariants := by rw [he]; trivial
    exact hx ⟨g,hg⟩
  let K := i.rep.ρ.ker.comap (project F)
  have ht (x : F) : upper 1 x ∈ K := hk (mem_additive.mpr ⟨x,rfl⟩)
  have hm := Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ (ht 1) (anti 1)
  have hc : (anti (1:Fˣ) * upper (1:Fˣ) 1 * (anti (1:Fˣ))⁻¹) 1 0 ≠ 0 := by
    change ((anti (1:Fˣ)).val * (upper (1:Fˣ) 1).val * (anti (1:Fˣ)).val.adjugate) 1 0 ≠ 0
    simp [anti,upper,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  have hK := generated_by_translations ht hm hc
  rw [mult,pair_comm,cosetRep]
  apply pair_perm_of_le_ker
  refine sup_le ?_ hk
  intro g hg
  obtain ⟨a,rfl⟩ := mem_squareTorus.mp hg
  exact show upper a 0 ∈ K by rw [hK]; trivial

private theorem affine_parity (hq : Fintype.card F % 2 = 1) (i : Irr ℂ PGL(2,F)) :
    2 ∣ ((cosetRep (additive F)).mult i : ℤ) - (cosetRep (squareTorus F ⊔ additive F)).mult i := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  obtain ⟨D,_,_,_,he⟩ := reflection_extension weyl_square (squareTorus F) weyl_outside
    weyl_inverts weyl_conjugate
  have hh := mult_identity D ⊥ (zpowers (weyl F)) (squareTorus F) 2 1 2 1
    (fun g => by rw [he,← involution_transport weyl_square weyl_ne]; omega) i
  have hf := mult_identity (squareTorus F) (additive F) ⊥ (squareTorus F ⊔ additive F)
    (Nat.card (squareTorus F)) 1 1 (Nat.card (squareTorus F)) (fun g => by
      simpa only [one_mul] using square_pair.relation g) i
  obtain ⟨w, hw⟩ := dilate_pair.divides_mult i
  rw [card_dilate, Int.natCast_sub Fintype.card_pos,Nat.cast_one] at hw
  have ht : (Fintype.card F:ℤ)-1 = 2 * Nat.card (squareTorus F) := by
    have := card_square hq
    omega
  rw [ht,mul_assoc] at hw
  have hi : 2 ∣ ((cosetRep (⊥ : Subgroup PGL(2,F))).mult i : ℤ) - (cosetRep (additive F)).mult i :=
    ⟨_, hw⟩
  have hv : ((cosetRep (squareTorus F)).mult i : ℤ) -
      (cosetRep (squareTorus F ⊔ additive F)).mult i = 2*w := by
    apply mul_left_cancel₀ (show (Nat.card (squareTorus F):ℤ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
    rw [mul_sub,← mul_assoc, mul_comm _ (2:ℤ),mul_assoc,← hw]
    zify at hf
    omega
  omega

theorem exists_maximum (hq : Fintype.card F % 2 = 1) (hl : 3 < Fintype.card F) :
    ∃ i : Irr ℂ PGL(2,F), i.rep.dim = Fintype.card F + 1 := by
  let : Fintype PGL(2,F) := Fintype.ofFinite _
  have hc : Nat.card (additive F) < Nat.card ↥(squareTorus F ⊔ additive F : Subgroup _) := by
    rw [card_additive,card_square_affine]
    have := card_square hq
    simpa using Nat.mul_lt_mul_of_pos_right (show 1 < Nat.card (squareTorus F) by omega)
      (Fintype.card_pos (α := F))
  obtain ⟨i,hi⟩ := exists_mult_gt hc
  have hp := affine_parity hq i
  have hn := coset_antitone (show (⊥ : Subgroup PGL(2,F)) ≤ additive F from bot_le) i
  rw [regular_mult] at hn
  have hh : (cosetRep (additive F)).mult i < i.rep.dim :=
    lt_of_le_of_ne hn (fun h => hi.ne ((affine_kernel i h).trans h.symm))
  have hd := dilate_pair.divides_mult i
  rw [regular_mult,card_dilate] at hd
  have := Int.le_of_dvd (sub_pos.mpr (Int.ofNat_lt.mpr hh)) hd
  have := degree_le hq i
  exact ⟨i,by omega⟩

end TruthMines.ZetaMultiplicity.Odd
