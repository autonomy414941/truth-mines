module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.CharP.Two

/-!
# The split torus, its normalizer and a class sum in even characteristic

Write B for the upper triangular subgroup, T for the diagonal subgroup and D
for T together with its other Weyl coset in SL₂. We compare class sums by
pairing each element of D outside T with a nonidentity upper unipotent.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type*} [Field F]

def upper (a : Fˣ) (b : F) : SL(2, F) :=
  ⟨!![(a : F), b; 0, (↑a⁻¹ : F)], by simp⟩

lemma upper_one : upper (1 : Fˣ) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private lemma upper_mul (a c : Fˣ) (b d : F) :
    upper a b * upper c d = upper (a*c) (a*d + b*↑c⁻¹) := by
  apply Subtype.ext
  change (!![(a : F), b; 0, (↑a⁻¹ : F)] * !![(c : F), d; 0, (↑c⁻¹ : F)]) = _
  simp [upper, mul_comm]

private lemma upper_inv (a : Fˣ) (b : F) : (upper a b)⁻¹ = upper a⁻¹ (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upper_mul, mul_inv_cancel]
  simpa [mul_comm] using (upper_one (F := F))

private lemma upper_inj {a c : Fˣ} {b d : F} (h : upper a b = upper c d) :
    a = c ∧ b = d := by
  exact ⟨Units.ext (congrArg (fun x : SL(2, F) => x 0 0) h),
    congrArg (fun x : SL(2, F) => x 0 1) h⟩

variable (F) in
def borel : Subgroup SL(2, F) where
  carrier := {g | ∃ a b, upper a b = g}
  one_mem' := ⟨1, 0, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨_, _, (upper_mul a c b d).symm⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, (upper_inv a b).symm⟩

variable (F) in
def torus : Subgroup SL(2, F) where
  carrier := {g | ∃ a, upper a 0 = g}
  one_mem' := ⟨1, upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩
    exact ⟨a*c, by rw [upper_mul]; simp⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by rw [upper_inv, neg_zero]⟩

def anti (a : Fˣ) : SL(2, F) :=
  ⟨!![0, (a : F); -(↑a⁻¹ : F), 0], by simp⟩

private lemma anti_mul (a c : Fˣ) : anti a * anti c = upper (-(a*c⁻¹)) 0 := by
  apply Subtype.ext
  change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
  simp [upper, mul_comm]

private lemma upper_anti (a c : Fˣ) : upper a 0 * anti c = anti (a*c) := by
  apply Subtype.ext
  change (!![(a : F), 0; 0, (↑a⁻¹ : F)] * !![0, (c : F); -(↑c⁻¹ : F), 0]) = _
  simp [anti, mul_comm]

private lemma anti_upper (a c : Fˣ) : anti a * upper c 0 = anti (a*c⁻¹) := by
  apply Subtype.ext
  change (!![0, (a : F); -(↑a⁻¹ : F), 0] * !![(c : F), 0; 0, (↑c⁻¹ : F)]) = _
  simp [anti, mul_comm]

variable (F) in
def dihedral : Subgroup SL(2, F) where
  carrier := {g | (∃ a, upper a 0 = g) ∨ ∃ a, anti a = g}
  one_mem' := .inl ⟨1, upper_one⟩
  mul_mem' := by
    rintro _ _ (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · exact .inl ⟨a*c, by rw [upper_mul]; simp⟩
    · exact .inr ⟨_, (upper_anti a c).symm⟩
    · exact .inr ⟨_, (anti_upper a c).symm⟩
    · exact .inl ⟨_, (anti_mul a c).symm⟩
  inv_mem' := by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact .inl ⟨a⁻¹, by rw [upper_inv, neg_zero]⟩
    · exact .inr ⟨-a, (inv_eq_of_mul_eq_one_right (by simp [anti_mul, upper_one])).symm⟩

theorem torus_le_dihedral (F : Type*) [Field F] : torus F ≤ dihedral F :=
  fun _ h => .inl h

private def borelEquiv : Fˣ × F ≃ borel F :=
  Equiv.ofBijective (fun z => ⟨upper z.1 z.2, z.1, z.2, rfl⟩) (by
    constructor
    · intro x y h
      exact Prod.ext (upper_inj (congrArg Subtype.val h)).1 (upper_inj (congrArg Subtype.val h)).2
    · rintro ⟨_, a, b, rfl⟩
      exact ⟨(a, b), rfl⟩)

private def torusEquiv : Fˣ ≃ torus F :=
  Equiv.ofBijective (fun a => ⟨upper a 0, a, rfl⟩) (by
    constructor
    · intro x y h
      exact (upper_inj (congrArg Subtype.val h)).1
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩)

private lemma upper_ne_anti (x y : Fˣ) : upper x 0 ≠ anti y :=
  fun h => x.ne_zero (congrArg (fun g : SL(2, F) => g 0 0) h)

private def dihedralEquiv : Fˣ ⊕ Fˣ ≃ dihedral F :=
  Equiv.ofBijective (Sum.elim (fun a => ⟨upper a 0, .inl ⟨a, rfl⟩⟩)
    (fun a => ⟨anti a, .inr ⟨a, rfl⟩⟩)) (by
    constructor
    · rintro (x | x) (y | y) h
      · exact congrArg Sum.inl (upper_inj (congrArg Subtype.val h)).1
      · exact (upper_ne_anti x y (congrArg Subtype.val h)).elim
      · exact (upper_ne_anti y x (congrArg Subtype.val h.symm)).elim
      · exact congrArg Sum.inr (Units.ext (congrArg (fun g : dihedral F => g.val 0 1) h))
    · rintro ⟨_, (⟨a, rfl⟩ | ⟨a, rfl⟩)⟩
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr a, rfl⟩)

variable [CharP F 2]

private lemma conj_anti (a : Fˣ) : IsConj (upper (1 : Fˣ) (a : F)) (anti a) := by
  let g : SL(2, F) := ⟨!![1, 0; (↑a⁻¹ : F), 1], by simp⟩
  refine ⟨toUnits g, ?_⟩
  change g * upper (1 : Fˣ) (a : F) = anti a * g
  apply Subtype.ext
  change (g.val * (upper 1 (a : F)).val) = (anti a).val * g.val
  simp [g, upper, anti, CharTwo.neg_eq, CharTwo.add_self_eq_zero]

omit [CharP F 2] in
private lemma conj_upper (a : Fˣ) (ha : a ≠ 1) (hn : a ≠ -1) (b : F) : IsConj (upper a b) (upper a 0) := by
  have hn : (a : F) - ↑a⁻¹ ≠ 0 := by
    intro h
    have hs : (a : F)^2 = (1 : F)^2 := by
      rw [one_pow, sq, ← Units.mul_inv a, ← sub_eq_zero.mp h]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with e | e
    · exact ha (Units.ext e)
    · exact hn (Units.ext e)
  let x := b / ((a : F) - ↑a⁻¹)
  refine ⟨toUnits (upper 1 x), ?_⟩
  change upper 1 x * upper a b = upper a 0 * upper 1 x
  rw [upper_mul, upper_mul, one_mul, mul_one, Units.val_one, one_mul, zero_mul, add_zero]
  congr 1
  have hx : x * ((a : F) - ↑a⁻¹) = b := div_mul_cancel₀ _ hn
  rw [mul_sub] at hx
  rw [← hx, sub_add_cancel, mul_comm]

section Sums

variable [Fintype F]

theorem card_borel (F : Type*) [Field F] [Fintype F] :
    Nat.card (borel F) = Fintype.card Fˣ * Fintype.card F := by
  rw [← Nat.card_congr borelEquiv, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem card_torus (F : Type*) [Field F] [Fintype F] :
    Nat.card (torus F) = Fintype.card Fˣ := by
  rw [← Nat.card_congr torusEquiv, Nat.card_eq_fintype_card]

theorem card_dihedral (F : Type*) [Field F] [Fintype F] :
    Nat.card (dihedral F) = 2 * Fintype.card Fˣ := by
  rw [← Nat.card_congr dihedralEquiv, Nat.card_eq_fintype_card, Fintype.card_sum, two_mul]

theorem card_field (F : Type*) [Field F] [Fintype F] :
    Fintype.card F = Fintype.card Fˣ + 1 := by
  rw [Fintype.card_units, Nat.sub_add_cancel Fintype.card_pos]

variable {R : Type*} [CommRing R] (f : SL(2, F) → R)
  (hf : ∀ {g h}, IsConj g h → f g = f h)

include hf in
private lemma unipotent_sum :
    ∑ b : F, f (upper 1 b) = f 1 + ∑ a : Fˣ, f (anti a) := by
  rw [← add_sum_erase _ _ (mem_univ (0 : F)), upper_one]
  congr 1
  symm
  refine sum_bij (fun a _ => (a : F)) (fun a _ => mem_erase.mpr ⟨a.ne_zero, mem_univ _⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun a _ => (hf (conj_anti a)).symm)
  exact fun b hb => ⟨Units.mk0 b (mem_erase.mp hb).1, mem_univ _, rfl⟩

include hf in
private lemma discrepancy :
    (∑ a : Fˣ, ∑ b : F, f (upper a b)) - Fintype.card F * ∑ a : Fˣ, f (upper a 0) =
      (∑ a : Fˣ, f (anti a)) - Fintype.card Fˣ * f 1 := by
  rw [mul_sum, ← sum_sub_distrib, sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [unipotent_sum f hf, upper_one, card_field F]
    push_cast
    ring
  · intro a _ ha
    simp [fun b => hf (conj_upper a ha (by rw [show -(1 : Fˣ) = 1 from Units.ext (CharTwo.neg_eq _)]; exact ha) b)]

include hf in
/-- The integrally scaled class sum identity underlying the zeta relation. -/
theorem class_sum :
    (∑ g : borel F, f g) + Fintype.card Fˣ * f 1 =
      (∑ g : dihedral F, f g) + Fintype.card Fˣ * ∑ g : torus F, f g := by
  rw [← Equiv.sum_comp borelEquiv, ← Equiv.sum_comp dihedralEquiv, ← Equiv.sum_comp torusEquiv,
    Fintype.sum_prod_type, Fintype.sum_sum_type]
  change (∑ a : Fˣ, ∑ b : F, f (upper a b)) + Fintype.card Fˣ * f 1 =
    (∑ a : Fˣ, f (upper a 0)) + (∑ a : Fˣ, f (anti a)) +
      Fintype.card Fˣ * ∑ a : Fˣ, f (upper a 0)
  have he := discrepancy f hf
  rw [card_field F] at he
  push_cast at he
  rw [sub_eq_iff_eq_add.mp he]
  ring

end Sums

end TruthMines.ZetaMultiplicity.Split
