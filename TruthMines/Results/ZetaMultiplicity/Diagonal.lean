module

public import TruthMines.Results.ZetaMultiplicity.SplitParts
import all TruthMines.Results.ZetaMultiplicity.SplitTorus
import all TruthMines.Results.ZetaMultiplicity.StronglyReal

/-!
# Recognizing split torus parts

An upper triangular element of nonzero trace has a diagonal conjugate.
Everything commuting with it is upper triangular and becomes diagonal
under the same conjugation.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Matrix

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {g x y : SL(2,F)}

omit [Fintype F] in
theorem diag_difference {a : Fˣ} {b : F} (h : tr (upper a b) ≠ 0) :
    (↑a⁻¹ : F) ≠ a := by
  intro e
  apply h
  rw [tr_zero, involution_iff]
  exact e.symm

omit [Fintype F] in
theorem upper_regular (a : Fˣ) (ha : a ≠ 1) (b : F) : tr (upper a b) ≠ 0 := by
  intro h
  have he : (a : F) = ↑a⁻¹ := (involution_iff _).mp ((tr_zero _).mp h)
  have hs : (a : F)^2 = (1 : F)^2 := by rw [one_pow,sq,← Units.mul_inv a,he]
  exact ha (Units.ext ((eq_or_eq_neg_of_sq_eq_sq _ _ hs).elim id (fun e => e.trans (CharTwo.neg_eq _))))

omit [Fintype F] in
theorem cent_borel (hx : x ∈ borel F) (hr : tr x ≠ 0) : cent x ≤ borel F := by
  obtain ⟨a,b,rfl⟩ := hx
  intro g hg
  have he := congrArg (fun y : SL(2,F) => y.val 1 0) (mem_cent.mp hg).eq
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [upper] at he
  have hz : g 1 0 = 0 := by
    by_contra hn
    rw [mul_comm (g 1 0)] at he
    exact diag_difference hr (mul_right_cancel₀ hn (by simpa using he))
  obtain ⟨a,ha⟩ := Odd.upper_of_zero hz
  exact ⟨a,_,ha.symm⟩

omit [Fintype F] in
theorem cent_torus {a : Fˣ} (hr : tr (upper a 0) ≠ 0) : cent (upper a 0) = torus F := by
  ext g
  constructor
  · intro hg
    obtain ⟨c,b,rfl⟩ := cent_borel ⟨a,0,rfl⟩ hr hg
    have he := (mem_cent.mp hg).eq
    rw [upper_mul,upper_mul] at he
    have hb := (upper_inj he).2
    simp only [zero_mul,add_zero,mul_zero,zero_add] at hb
    refine ⟨c,?_⟩
    have hz : b = 0 := by
      by_contra hn
      rw [mul_comm b] at hb
      exact diag_difference hr (mul_right_cancel₀ hn hb.symm)
    rw [hz]
  · rintro ⟨c,rfl⟩
    apply mem_cent.mpr
    rw [Commute, SemiconjBy, upper_mul,upper_mul,mul_comm a]
    simp

theorem SemisimpleCentralizer.split_of_borel (h : SemisimpleCentralizer H C)
    (hx : x ∈ C) (hn : x ≠ 1) (hg : IsConj x y) (hy : y ∈ borel F) : IsSplit C := by
  obtain ⟨a,b,rfl⟩ := hy
  obtain ⟨w,hw⟩ := isConj_iff.mp hg
  have hr : tr (upper a b) ≠ 0 := by rw [← hw, ← MulAut.conj_apply, tr_conj]; exact h.regular hx hn
  have ha : a ≠ 1 := fun e => diag_difference hr (by simp [e])
  have hm : a ≠ -1 := fun e => ha (Units.ext (by
    simp only [e, Units.val_neg, Units.val_one, CharTwo.neg_eq]))
  obtain ⟨v,hv⟩ := isConj_iff.mp (hg.trans (conj_upper a ha hm b))
  refine ⟨v,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [h.eq hx hn] at hz
  rw [← cent_torus (upper_regular a ha 0), ← hv, mem_cent]
  exact (mem_cent.mp hz.2).map (MulAut.conj v)

theorem SemisimpleCentralizer.separate_split (h : SemisimpleCentralizer H C)
    (hc : ¬ IsSplit C) (hd : IsSplit D) : Disjoint (bundle H C) (bundle H D) := by
  obtain ⟨v,hv⟩ := hd
  apply Finset.disjoint_left.mpr
  intro y hy hz
  obtain ⟨hn,w,hw⟩ := mem_bundle.mp hy
  obtain ⟨_,u,hu⟩ := mem_bundle.mp hz
  obtain ⟨a,ha⟩ := hv (Subgroup.mem_map_of_mem _ hu)
  have he : IsConj (MulAut.conj w.val y.val) (MulAut.conj v (MulAut.conj u.val y.val)) :=
    (isConj_iff.mpr ⟨w.val,rfl⟩).symm.trans
      ((isConj_iff.mpr ⟨u.val,rfl⟩).trans (isConj_iff.mpr ⟨v,rfl⟩))
  exact hc (h.split_of_borel hw (fun e =>
    hn ((MulAut.conj w.val).injective (e.trans (map_one _).symm))) he ⟨a,0,ha⟩)

theorem diagonal_part (hq : 2 < Fintype.card F) :
    SemisimpleCentralizer ⊤ (torus F) := by
  have hc : 1 < Fintype.card Fˣ := by have := card_field F; omega
  have : Nontrivial Fˣ := Fintype.one_lt_card_iff_nontrivial.mp hc
  obtain ⟨a,ha⟩ := exists_ne (1 : Fˣ)
  have hr := upper_regular a ha 0
  exact ⟨_,Subgroup.mem_top _,hr,by rw [top_inf_eq,cent_torus hr]⟩

end TruthMines.ZetaMultiplicity.Split
