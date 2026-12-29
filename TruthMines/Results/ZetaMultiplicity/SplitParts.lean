module

public import TruthMines.Results.ZetaMultiplicity.ClassAverages

/-!
# Replacing split tori by affine subgroups

For each split part first conjugate it into the standard diagonal group
and then adjoin all translations. The two correction terms from these
operations combine with the number of involutions into an integer
multiple of the relative order.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D K J : Subgroup SL(2,F)} {a : Subgroup SL(2,F) → ℤ}

def IsSplit (C : Subgroup SL(2,F)) : Prop :=
  ∃ g : SL(2,F), C.map (MulAut.conj g).toMonoidHom ≤ torus F

structure AffineOver (C K : Subgroup SL(2,F)) : Prop where
  lower : translations F ≤ K
  upper : K ≤ borel F
  relation : ∀ a : Subgroup SL(2,F) → ℤ, ClassAverages a →
    (Nat.card C : ℤ) * (a C - a K) = a ⊥ - a (translations F)

omit [Fintype F] [CharP F 2] in
theorem split_bot : IsSplit (⊥ : Subgroup SL(2,F)) := ⟨1,by simp⟩

omit [Fintype F] [CharP F 2] in
theorem translations_le_borel : translations F ≤ borel F := by
  rintro _ ⟨a,rfl⟩
  exact ⟨1,a,rfl⟩

theorem IsSplit.affine (h : IsSplit C) : ∃ K, AffineOver C K := by
  obtain ⟨g,hg⟩ := h
  let e := (MulAut.conj g).toMonoidHom
  let T := C.map e
  have ht : T ≤ torus F := hg
  have hb : T ≤ borel F := by
    intro x hx
    obtain ⟨a,rfl⟩ := ht hx
    exact ⟨a,0,rfl⟩
  refine ⟨T ⊔ translations F, le_sup_right, sup_le hb translations_le_borel, ?_⟩
  intro a ha
  have hf : FrobeniusPair T (translations F) :=
    ⟨ht.trans frobenius.normalizes, fun _ _ h => frobenius.free (ht h)⟩
  have he := ha.respects T (translations F) ⊥ (T ⊔ translations F) (Nat.card T) 1 1
    (Nat.card T) (fun g => by simpa only [one_mul] using hf.relation g)
  have hc : Nat.card T = Nat.card C := Subgroup.card_map_of_injective
    (show Function.Injective e from (MulAut.conj g).injective)
  rw [hc, show a T = a C from ha.conjugate g C, Nat.cast_one, one_mul, one_mul] at he
  linear_combination he

omit [CharP F 2] in
theorem AffineOver.mean (h : AffineOver C K) (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    (a C : ℝ) = a K + (1 / (Nat.card C : ℝ)) * Nat.card (torus F) * w := by
  have he : (Nat.card C : ℝ) * ((a C : ℝ) - a K) = (Nat.card (torus F) : ℝ) * w := by
    exact_mod_cast (h.relation _ ha).trans hw.symm
  have hc : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  field_simp
  linear_combination he

theorem TwoTori.split (h : TwoTori H C D) (hc : AffineOver C K) (hd : AffineOver D J)
    (ha : ClassAverages a) {w : ℤ}
    (hw : (Nat.card (torus F) : ℤ) * w = a ⊥ - a (translations F)) :
    2 * (Nat.card H : ℤ) * a H = (Nat.card H : ℤ) * (a K + a J) +
      2 * ((Nat.card (torus F) : ℤ) - invCount H) * w := by
  rw [h.balance ha hw]
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hq : (Fintype.card F : ℝ) = Nat.card (torus F) + (1 : ℝ) := by
    rw [card_torus]
    exact_mod_cast card_field F
  rw [hc.mean ha hw, hd.mean ha hw, hq]
  linear_combination (Nat.card (torus F) : ℝ) * (w : ℝ) * h.size

end TruthMines.ZetaMultiplicity.Split
