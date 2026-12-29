module

public import TruthMines.Results.ZetaMultiplicity.InvolutionOrbit
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Involution count from the stabilizer of one point

When H contains an involution, let V be its translation subgroup at
the fixed point and L the stabilizer of that point. Then the number
of involutions is [H:L](|V|−1).
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Subgroup Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

private theorem cent_translation {F : Type} [Field F] [CharP F 2] {g : SL(2,F)} (hc : Commute (upper 1 1) g) :
    g = upper 1 (g.val 0 1) := by
  have hh (i : Fin 2) := congrArg (fun z : SL(2,F) => z.val 0 i) hc.eq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hh
  have h₀ : g.val 1 0 = 0 := by simpa [upper] using hh 0
  have h₁ : g.val 1 1 = g.val 0 0 := by
    have he := hh 1
    simp [upper] at he
    rw [add_comm (g.val 0 0)] at he
    exact add_left_cancel he
  have he := Odd.det_entries g
  rw [h₀,mul_zero,sub_zero,h₁,← sq] at he
  have ha : g.val 0 0 = 1 :=
    (eq_or_eq_neg_of_sq_eq_sq _ (1:F) (by simpa using he)).elim id
      (fun h => h.trans (CharTwo.neg_eq _))
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, h₀, h₁, ha]

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H : Subgroup SL(2,F)} {g x : SL(2,F)}

def pointTranslations (H : Subgroup SL(2,F)) (g : SL(2,F)) :=
  H ⊓ (translations F).comap (MulAut.conj g).toMonoidHom

def pointStabilizer (H : Subgroup SL(2,F)) (g : SL(2,F)) :=
  H ⊓ (borel F).comap (MulAut.conj g).toMonoidHom

omit [Fintype F] [CharP F 2] in
theorem point_le : pointTranslations H g ≤ pointStabilizer H g :=
  fun _ h => ⟨h.1, translations_le_borel h.2⟩

omit [Fintype F] [CharP F 2] in
theorem point_transport {w : SL(2,F)} (hx : x ∈ pointTranslations H g)
    (hn : x ≠ 1) (hw : w ∈ H) :
    MulAut.conj w x ∈ pointTranslations H g ↔ w ∈ pointStabilizer H g := by
  have he : MulAut.conj g (MulAut.conj w x) = MulAut.conj (MulAut.conj g w) (MulAut.conj g x) := by
    rw [MulAut.conj_apply w, map_mul,map_mul,map_inv, MulAut.conj_apply (MulAut.conj g w)]
  have hm : MulAut.conj g x ∈ translations F := hx.2
  have hh : MulAut.conj g x ≠ 1 := fun e => hn ((MulAut.conj g).injective (e.trans (map_one _).symm))
  change (_ ∈ H ∧ MulAut.conj g (MulAut.conj w x) ∈ translations F) ↔
    (w ∈ H ∧ MulAut.conj g w ∈ borel F)
  rw [SemisimpleCentralizer.conj_mem hw, he, and_iff_right (show x ∈ H from hx.1), and_iff_right hw]
  exact ⟨borel_of_transport hm hh,fun h => borel_transport h hm⟩

omit [Fintype F] [CharP F 2] in
theorem point_normalizes : pointStabilizer H g ≤ reducer H (pointTranslations H g) := by
  intro w hw
  refine ⟨hw.1, ((le_normalizer_iff (H := pointStabilizer H g)).mpr ?_) hw⟩
  intro u hu y hy
  by_cases hn : y = 1
  · simp [hn]
  exact (point_transport hy hn hu.1).mpr hu

omit [Fintype F] [CharP F 2] in
theorem point_disjoint : DisjointConjugates H (pointTranslations H g) := by
  intro y hy hn w hw hm
  exact (point_normalizes ((point_transport hy hn hw).mp hm)).2

theorem invSet_bundle (hx : x ∈ H) (hg : MulAut.conj g x = upper 1 1)
    (ht : x*x = 1) : invSet H = bundle H (pointTranslations H g) := by
  ext y
  rw [mem_invSet, mem_bundle]
  apply and_congr_right
  intro hy
  constructor
  · intro hm
    rcases involution_alternative ht hm hx y.prop with hc|⟨w,hw⟩
    · have he := hc.map (MulAut.conj g)
      rw [hg] at he
      refine ⟨1,?_⟩
      rw [Subgroup.coe_one, map_one, MulAut.one_apply]
      exact ⟨y.prop,_,(cent_translation he).symm⟩
    · exact ⟨w,by rw [hw]; exact ⟨hx,1,hg.symm⟩⟩
  · rintro ⟨w,hw⟩
    have hh := involutions.square (MulAut.conj g (MulAut.conj w.val y.val)) hw.2
    apply (MulAut.conj w.val).injective
    apply (MulAut.conj g).injective
    rwa [map_mul,map_mul,map_one,map_one]

theorem point_count (hx : x ∈ H) (hg : MulAut.conj g x = upper 1 1) (hn : x ≠ 1)
    (ht : x*x = 1) :
    Nat.card (pointStabilizer H g) * invCount H + Nat.card H =
      Nat.card H * Nat.card (pointTranslations H g) := by
  have he : pointStabilizer H g = reducer H (pointTranslations H g) := by
    apply le_antisymm point_normalizes
    intro w hw
    have h : x ∈ pointTranslations H g := ⟨hx,1,hg.symm⟩
    exact (point_transport h hn hw.1).mp ((mem_normalizer_iff.mp hw.2 _).mp h)
  have e := bundle_sum (fun _ => 1) (fun _ _ _ => rfl) (show pointTranslations H g ≤ H from
    inf_le_left) point_disjoint
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card,
    ← he, ← invSet_bundle hx hg ht] at e
  rw [mul_sub,mul_one,eq_sub_iff_add_eq] at e
  exact_mod_cast e

end TruthMines.ZetaMultiplicity.Split
