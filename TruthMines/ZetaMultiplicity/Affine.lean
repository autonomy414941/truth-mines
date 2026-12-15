module

public import TruthMines.ZetaMultiplicity.Frobenius
public import TruthMines.ZetaMultiplicity.ProjectiveSubgroups
import all TruthMines.ZetaMultiplicity.SplitTorus

/-! # The projective torus acts freely on nontrivial translations -/

@[expose] public noncomputable section

open Matrix Finset
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd

open Split

variable {F : Type*} [Field F]

theorem proj_eq_iff {a b : SL(2,F)} :
    proj F a = proj F b ↔ a = b ∨ a = -b := by
  constructor
  · intro h
    have hh : a * b⁻¹ ∈ (proj F).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    rcases proj_ker.mp hh with he | he
    · exact .inl (mul_inv_eq_one.mp he)
    · exact .inr (by simpa using (mul_inv_eq_iff_eq_mul.mp he))
  · rintro (rfl | rfl)
    · rfl
    · exact proj_neg _

def diagHom (F : Type*) [Field F] : Fˣ →* PSL(2,F) where
  toFun a := proj F (upper a 0)
  map_one' := by rw [upper_one, map_one]
  map_mul' := by
    intro x y
    rw [← map_mul, upper_mul, mul_zero, zero_mul, add_zero]

theorem diag_range (F : Type*) [Field F] : (diagHom F).range = T F := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨upper a 0, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩

def tr (x : F) : PSL(2,F) := proj F (upper 1 x)

theorem tr_zero : tr (0 : F) = 1 := by rw [tr, upper_one, map_one]

theorem tr_mul (x y : F) : tr x * tr y = tr (x+y) := by
  simp [tr, ← map_mul, upper_mul, add_comm]

theorem tr_mem_torus {x : F} (h : tr x ∈ T F) : x = 0 := by
  obtain ⟨_, ⟨a, rfl⟩, he⟩ := h
  rcases proj_eq_iff.mp he.symm with hh | hh
  · exact (upper_inj hh).2
  · rw [← upper_neg, neg_zero] at hh
    exact (upper_inj hh).2

theorem tr_injective : Function.Injective (tr (F := F)) := by
  intro x y h
  apply sub_eq_zero.mp
  apply tr_mem_torus
  rw [sub_eq_add_neg, ← tr_mul, h, tr_mul, add_neg_cancel, tr_zero]
  exact (T F).one_mem

def trEquiv (F : Type*) [Field F] : F ≃ U F :=
  Equiv.ofBijective (fun x => ⟨tr x, upper 1 x, ⟨x, rfl⟩, rfl⟩) (by
    constructor
    · exact fun _ _ he => tr_injective (congrArg Subtype.val he)
    · rintro ⟨_, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩)

theorem diag_conjugate (a : Fˣ) (x : F) :
    diagHom F a * tr x * (diagHom F a)⁻¹ = tr ((a : F)^2 * x) := by
  change proj F (upper a 0) * proj F (upper 1 x) * (proj F (upper a 0))⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul, upper_inv, upper_mul, upper_mul, inv_inv,
    mul_one, mul_inv_cancel, neg_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [tr, mul_right_comm, sq]

variable {C : Subgroup PSL(2,F)} (hc : C ≤ T F)

include hc in
theorem affine_pair : FrobeniusPair C (U F) := by
  have act {c v : PSL(2,F)} (hc' : c ∈ C) (hv : v ∈ U F) : c * v * c⁻¹ ∈ U F := by
    obtain ⟨a, rfl⟩ : c ∈ (diagHom F).range := (diag_range F).symm ▸ hc hc'
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hv
    change diagHom F a * tr x * _ ∈ U F
    rw [diag_conjugate]
    exact (trEquiv F _).property
  constructor
  · intro c hc'
    refine Subgroup.mem_normalizer_iff.mpr fun v => ⟨act hc', fun h => ?_⟩
    simpa [mul_assoc] using act (C.inv_mem hc') h
  · intro c v hc' hn hv h
    obtain ⟨a, rfl⟩ : c ∈ (diagHom F).range := (diag_range F).symm ▸ hc hc'
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hv
    change tr x = 1
    by_cases hx : x = 0
    · exact hx ▸ tr_zero
    have he : tr ((a : F)^2 * x) = tr x := by rw [← diag_conjugate]; exact mul_inv_eq_iff_eq_mul.mpr h
    have hs : (a : F)^2 = (1 : F)^2 := mul_right_cancel₀ hx (by
      rw [one_pow, one_mul]; exact tr_injective he)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with hp | hp
    · obtain rfl : a = 1 := Units.ext hp
      exact False.elim (hn (map_one _))
    · obtain rfl : a = -1 := Units.ext hp
      apply False.elim ∘ hn
      change proj F (upper (-1) 0) = _
      rw [upper_neg_one, proj_neg_one]

variable [Fintype F]

theorem card_translations_image (F : Type*) [Field F] [Fintype F] :
    Nat.card (U F) = Fintype.card F :=
  (Nat.card_congr (trEquiv F).symm).trans Nat.card_eq_fintype_card

end TruthMines.ZetaMultiplicity.Odd
