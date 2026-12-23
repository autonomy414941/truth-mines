/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.InversionGroup

/-!
# The one-root split extension of actual inversion subgroups

For an adjacent left ascent, conjugating the smaller inversion subgroup gives
the kernel of the new simple-root coordinate. This is a split exact statement
on matrices, not just an identity of cardinalities of the root index sets.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

noncomputable section

variable {F : Type*} [Field F] {n : ℕ} {i j : Fin n}
variable (h : IsSimpleRoot i j) (w : Equiv.Perm (Fin n))
variable (ha : w.symm i < w.symm j)

local notation "G" => GeneralLinearGroup (Fin n) F
local notation "s" => Equiv.swap i j
local notation "H₀" => inversionUnipotent F w
local notation "H₁" => inversionUnipotent F (s * w)

/-- The conjugation that transports an inversion subgroup across a simple reflection. -/
def simpleConjugation (F : Type*) [Field F] (i j : Fin n) :
    GeneralLinearGroup (Fin n) F ≃* GeneralLinearGroup (Fin n) F :=
  MulAut.conj (Gn.perm F (Equiv.swap i j))

local notation "C" => simpleConjugation F i j

theorem simpleConjugation_entry (g : G) (a b : Fin n) :
    (C g).val a b = g.val (s a) (s b) := by
  change (Gn.perm F s * g * (Gn.perm F s)⁻¹).val a b = _
  rw [Gn.perm_mul_mul_inv, Equiv.symm_swap]

theorem simpleConjugation_involutive (g : G) : C (C g) = g := by
  apply Units.ext
  ext a b
  rw [simpleConjugation_entry, simpleConjugation_entry, Equiv.swap_apply_self, Equiv.swap_apply_self]

theorem mem_inversionUnipotent_iff_support (g : G) :
    g ∈ H₀ ↔ (∀ a : Fin n, g.val a a = 1) ∧
      ∀ a b : Fin n, a ≠ b → g.val a b ≠ 0 → a < b ∧ w.symm b < w.symm a := by
  rw [mem_inversionUnipotent_iff]
  constructor
  · rintro ⟨hu, hd, hw⟩
    refine ⟨hd,fun a b hab hx => ⟨?_,?_⟩⟩
    · exact (lt_or_gt_of_ne hab).resolve_right (fun h₁ => hx (hu a b h₁))
    · have he : w.symm b ≠ w.symm a := fun he => hab.symm (w.symm.injective he)
      exact (lt_or_gt_of_ne he).resolve_right (fun h₁ => hx (hw a b h₁))
  · rintro ⟨hd, hs⟩
    refine ⟨fun a b hab => ?_, hd, fun a b hab => ?_⟩
    · by_contra hh
      exact hab.asymm (hs a b hab.ne' hh).1
    · by_contra hh
      exact hab.asymm (hs a b (fun he => hab.ne (congrArg w.symm he)) hh).2

include h ha in
theorem simpleConjugation_mem_step_iff (g : G) :
    (C g ∈ H₁ ∧ (C g).val i j = 0) ↔ g ∈ H₀ := by
  rw [mem_inversionUnipotent_iff_support, mem_inversionUnipotent_iff_support]
  simp only [simpleConjugation_entry, Equiv.swap_apply_left, Equiv.swap_apply_right]
  constructor
  · rintro ⟨⟨hd,hs⟩, hz⟩
    refine ⟨fun a => ?_,fun a b hab hn => ?_⟩
    · simpa only [Equiv.swap_apply_self] using hd (s a)
    · have hn' : g.val (s (s a)) (s (s b)) ≠ 0 := by simpa only [Equiv.swap_apply_self] using hn
      have hs' := hs (s a) (s b) (fun he => hab ((Equiv.swap i j).injective he)) hn'
      rcases (simpleMul_inversion_iff h ha _ _).mp hs' with he | he
      · have ha₁ : s a = i := congrArg Prod.fst he
        have hb₁ : s b = j := congrArg Prod.snd he
        exact (hn' (by rw [ha₁,hb₁,Equiv.swap_apply_left,Equiv.swap_apply_right]; exact hz)).elim
      · simpa only [Equiv.swap_apply_self] using he
  · rintro ⟨hd,hs⟩
    refine ⟨⟨fun a => hd (s a),fun a b hab hn => ?_⟩,?_⟩
    · exact (simpleMul_inversion_iff h ha _ _).mpr
        (Or.inr (hs _ _ (fun he => hab ((Equiv.swap i j).injective he)) hn))
    · by_contra hh
      exact h.lt.asymm (hs j i h.lt.ne' hh).1

/-- The old subgroup embeds as the zero-coordinate kernel. -/
def inversionSimpleEmbedding : H₀ →* H₁ where
  toFun u := ⟨C u.val, ((simpleConjugation_mem_step_iff h w ha u.val).mpr u.property).1⟩
  map_one' := Subtype.ext (by exact map_one C)
  map_mul' u u' := Subtype.ext (by exact map_mul C u.val u'.val)

theorem inversionSimpleEmbedding_entry (u : H₀) :
    (inversionSimpleEmbedding h w ha u).val.val i j = 0 :=
  ((simpleConjugation_mem_step_iff h w ha u.val).mpr u.property).2

/-- The simple-root coordinate is a group homomorphism to the additive local field. -/
def inversionSimpleCoordinate : H₁ →* Multiplicative F where
  toFun u := Multiplicative.ofAdd (u.val.val i j)
  map_one' := by
    change (1 : Matrix (Fin n) (Fin n) F) i j = 0
    exact Matrix.one_apply_ne h.lt.ne
  map_mul' u u' := by
    obtain ⟨hu,hd,_⟩ := (mem_inversionUnipotent_iff (s*w) u.val).mp u.property
    obtain ⟨hu', hd',_⟩ := (mem_inversionUnipotent_iff (s*w) u'.val).mp u'.property
    change (u.val.val * u'.val.val) i j = u.val.val i j + u'.val.val i j
    rw [Matrix.mul_apply]
    have hterm (k : Fin n) :
        u.val.val i k * u'.val.val k j =
          (if k = i then u'.val.val i j else 0) + (if k = j then u.val.val i j else 0) := by
      by_cases hki : k = i
      · subst k
        simp [hd,h.lt.ne]
      · by_cases hkj : k = j
        · subst k
          simp [hd',h.lt.ne']
        · have hk₁ : k.val ≠ i.val := fun he => hki (Fin.ext he)
          have hk₂ : k.val ≠ j.val := fun he => hkj (Fin.ext he)
          have hh : k < i ∨ j < k := by
            change k.val < i.val ∨ j.val < k.val
            have h' : i.val + 1 = j.val := h
            omega
          rcases hh with hh | hh
          · simp [hki,hkj,hu i k hh]
          · simp [hki,hkj,hu' k j hh]
    simp only [hterm,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact add_comm _ _

/-- The actual single transvection gives a section of the additive coordinate. -/
def inversionSimpleSection : Multiplicative F →* H₁ where
  toFun x :=
    ⟨(upperTransvection h.lt x.toAdd).val, (mem_inversionUnipotent_iff_support (s*w) _).mpr
      ⟨fun a => by
        rw [← upperBorelDiagonal_val,upperBorelDiagonal_upperTransvection]
        rfl,fun a b hab hn => by
          change Matrix.transvection i j x.toAdd a b ≠ 0 at hn
          simp only [Matrix.transvection,Matrix.add_apply,Matrix.one_apply_ne hab,
            zero_add,Matrix.single_apply] at hn
          have he : i = a ∧ j = b := by
            by_contra hh
            exact hn (ite_eq_right hh)
          rcases he with ⟨he₁,he₂⟩
          subst a
          subst b
          exact (simpleMul_inversion_iff h ha _ _).mpr (Or.inl rfl)⟩⟩
  map_one' := Subtype.ext (Units.ext (by
    change Matrix.transvection i j (0 : F) = 1
    simp))
  map_mul' x y := Subtype.ext (Units.ext (by
    change Matrix.transvection i j (x.toAdd + y.toAdd) =
      Matrix.transvection i j x.toAdd * Matrix.transvection i j y.toAdd
    rw [Matrix.transvection_mul_transvection_same i j h.lt.ne]))

theorem inversionSimpleCoordinate_section (x : Multiplicative F) :
    inversionSimpleCoordinate h w (inversionSimpleSection h w ha x) = x := by
  change Matrix.transvection i j x.toAdd i j = x.toAdd
  simp [Matrix.transvection,h.lt.ne]

theorem inversionSimpleCoordinate_embedding (u : H₀) :
    inversionSimpleCoordinate h w (inversionSimpleEmbedding h w ha u) = 1 :=
  inversionSimpleEmbedding_entry h w ha u

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
