module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal permutations with at most two agreements

Use the convention that inversion fixes zero. Off the two poles the agreement
equation is quadratic. An agreement at a pole forces a second quadratic, whose
discriminant only involves the two multipliers. Excluding square discriminants
allows us to take all translates on both sides of each reciprocal map.
-/

@[expose] public section

open Function Finset

namespace TruthMines.PermutationArrays

/-- A set of permutations on n letters at Hamming distance at least n − 2. -/
def HasTwoAgreementArray (n m : ℕ) : Prop :=
  ∃ C : Finset (Equiv.Perm (Fin n)), C.card = m ∧
    ∀ σ ∈ C, ∀ τ ∈ C, σ ≠ τ → n - 2 ≤ #{i | σ i ≠ τ i}

namespace Reciprocal

variable {F : Type*} [Field F]

def row (a u c x : F) : F := a / (x - u) + c

private lemma row_inj {a : F} (ha : a ≠ 0) (u c : F) : Injective (row a u c) := by
  intro x y he
  simp only [row, div_eq_mul_inv, add_left_inj, mul_right_inj' ha, inv_inj, sub_left_inj] at he
  exact he

variable {a b u v c d x y z : F}

private lemma pole (h : ¬IsSquare (a * (a - 4 * b)))
    (huv : u ≠ v)
    (hu : row a u c u = row b v d u) (hx : row a u c x = row b v d x)
    (hxu : x ≠ u) (hxv : x ≠ v) : False := by
  simp only [row, sub_self, div_zero, zero_add] at hu
  rw [row, row, hu] at hx
  have he : a * (x - v) * (u - v) + b * (x - u) ^ 2 = 0 := by
    field_simp [sub_ne_zero.mpr hxu, sub_ne_zero.mpr hxv, sub_ne_zero.mpr huv] at hx
    linear_combination hx
  apply h
  refine ⟨(2 * b * (x - u) + a * (u - v)) / (u - v), ?_⟩
  field_simp [sub_ne_zero.mpr huv]
  linear_combination -4 * b * he

private lemma divided_difference (hx : row a u c x = row b v d x)
    (hy : row a u c y = row b v d y) (hxy : x ≠ y)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) :
    a * (x - v) * (y - v) = b * (x - u) * (y - u) := by
  have he : a / (x - u) - a / (y - u) = b / (x - v) - b / (y - v) := by
    unfold row at hx hy
    linear_combination hx - hy
  field_simp [sub_ne_zero.mpr hxu, sub_ne_zero.mpr hxv,
    sub_ne_zero.mpr hyu, sub_ne_zero.mpr hyv] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  linear_combination -he

private lemma three (ha : a ≠ 0) (hab : ¬IsSquare (a * (a - 4 * b)))
    (hba : ¬IsSquare (b * (b - 4 * a)))
    (hx : row a u c x = row b v d x) (hy : row a u c y = row b v d y)
    (hz : row a u c z = row b v d z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    a = b ∧ u = v ∧ c = d := by
  by_cases huv : u = v
  · subst v
    have hcd : c = d := by
      by_cases h : x = u
      · simpa [row, h] using hx
      by_cases h' : y = u
      · simpa [row, h'] using hy
      have hh := divided_difference hx hy hxy h h h' h'
      have e := mul_right_cancel₀ (sub_ne_zero.mpr h)
        (mul_right_cancel₀ (sub_ne_zero.mpr h') hh)
      simpa [row, e] using hx
    have he : ∀ t, t ≠ u → row a u c t = row b u d t → a = b := by
      intro t ht eq
      rw [row, row, hcd, add_left_inj] at eq
      exact (div_left_inj' (sub_ne_zero.mpr ht)).mp eq
    refine ⟨?_, rfl, hcd⟩
    by_cases h : x = u
    · exact he y (h ▸ Ne.symm hxy) hy
    exact he x h hx
  have off : ∀ t, row a u c t = row b v d t → t ≠ u ∧ t ≠ v := by
    intro t ht
    have exists_third : ∃ w, row a u c w = row b v d w ∧ w ≠ u ∧ w ≠ v := by
      by_cases h : x ≠ u ∧ x ≠ v
      · exact ⟨x, hx, h⟩
      by_cases h' : y ≠ u ∧ y ≠ v
      · exact ⟨y, hy, h'⟩
      exact ⟨z, hz, by grind⟩
    obtain ⟨w, hw, hw₁, hw₂⟩ := exists_third
    constructor
    · rintro rfl
      exact pole hab huv ht hw hw₁ hw₂
    · rintro rfl
      exact pole hba (Ne.symm huv) ht.symm hw.symm hw₂ hw₁
  obtain ⟨xu, xv⟩ := off x hx
  obtain ⟨yu, yv⟩ := off y hy
  obtain ⟨zu, zv⟩ := off z hz
  have h := divided_difference hx hy hxy xu xv yu yv
  have h' := divided_difference hx hz hxz xu xv zu zv
  have he : a * (x - v) = b * (x - u) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hyz)
    linear_combination h - h'
  rw [← he] at h
  exact (huv (sub_right_injective (mul_left_cancel₀
    (mul_ne_zero ha (sub_ne_zero.mpr xv)) h).symm)).elim

/-- The discriminant condition is imposed on ordered pairs, including the diagonal. -/
theorem of_multipliers [Fintype F] (S : Finset F) {q : ℕ} (hF : Fintype.card F = q)
    (hq : 2 < q) (good : ∀ a ∈ S, ∀ b ∈ S, ¬IsSquare (a * (a - 4 * b))) :
    HasTwoAgreementArray q (#S * q ^ 2) := by
  classical
  let e := Fintype.equivFinOfCardEq hF
  have nz (a : S) : a.val ≠ 0 := by
    intro he
    have := good a a.property a a.property
    simp [he] at this
  let code (i : S × F × F) : Equiv.Perm (Fin q) :=
    e.permCongr (Equiv.ofBijective _ (row_inj (nz i.1) i.2.1 i.2.2).bijective_of_finite)
  have bound {i j : S × F × F} (h : i ≠ j) : #{t | code i t = code j t} ≤ 2 := by
    by_contra! hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
    have hh := three (nz i.1) (good i.1 i.1.property j.1 j.1.property)
      (good j.1 j.1.property i.1 i.1.property) (u := i.2.1) (v := j.2.1)
      (c := i.2.2) (d := j.2.2) (x := e.symm x) (y := e.symm y) (z := e.symm z)
      (e.injective (mem_filter.mp hx).2) (e.injective (mem_filter.mp hy).2)
      (e.injective (mem_filter.mp hz).2) (e.symm.injective.ne hxy)
      (e.symm.injective.ne hxz) (e.symm.injective.ne hyz)
    exact h (Prod.ext (Subtype.ext hh.1) (Prod.ext hh.2.1 hh.2.2))
  have hi : Injective code := by
    intro i j he
    by_contra h
    have := bound h
    simp [he] at this
    omega
  refine ⟨univ.image code, ?_, ?_⟩
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_coe, hF, sq]
  intro σ hσ τ hτ hn
  obtain ⟨i, _, rfl⟩ := mem_image.mp hσ
  obtain ⟨j, _, rfl⟩ := mem_image.mp hτ
  have ht := card_filter_add_card_filter_not (s := univ) (fun t => code i t = code j t)
  rw [card_univ, Fintype.card_fin] at ht
  change _ + #{t | code i t ≠ code j t} = q at ht
  have := bound (mt (congrArg code) hn)
  omega

end Reciprocal
end TruthMines.PermutationArrays
