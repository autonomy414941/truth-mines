module

public import TruthMines.Results.ModularSwitch.Record

/-!
# The character list can be shared across all cyclic shifts
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {K : Type} [Field K] {p a c r b t N q n s J : ℕ}

/-- The Boolean target lifted to the field, after the input dilation. -/
def profile (K : Type) [Field K] (J : ℕ) (R : ZMod q → Bool) (j : ZMod q) : K :=
  if R ((J : ZMod q) * j) then 1 else 0

theorem profile_varies [NeZero q] (hJ : Nat.Coprime J q)
    {R : ZMod q → Bool} (hR : ∃ u v, R u ≠ R v) :
    ∃ u v, profile K J R u ≠ profile K J R v := by
  obtain ⟨x, y, he⟩ := hR
  have hs := Finite.surjective_of_injective ((ZMod.isUnit_iff_coprime J q).mpr hJ).mul_right_injective
  obtain ⟨u, hu⟩ := hs x
  obtain ⟨v, hv⟩ := hs y
  refine ⟨u, v, ?_⟩
  change (J : ZMod q)*u = x at hu
  change (J : ZMod q)*v = y at hv
  unfold profile
  rw [hu, hv]
  cases e : R x <;> cases e' : R y <;> simp_all

/-- Changing the padding changes the bottom offsets only. Hence there
is no factor q in the number of frequencies needed for all q shifts. -/
theorem shifted_list [Fact p.Prime] [Fact r.Prime] [CharP K r] [NeZero q]
    {ζ : K} (hz : IsPrimitiveRoot ζ (p^c)) (hm : ((p^c:ℕ) : K) ≠ 0)
    (hcop : Nat.Coprime (p^a) (r^b)) (ht : t = copies (p^a) (p^c))
    (e : Layout t N q n) {C : Bank n s (p^c)}
    {A : ZMod (p^a * r^b) → Bool} {R : ZMod q → Bool} (h : Computes C A R) :
    ∃ S : Finset (Freq N (p^c)), S.card ≤ (1+s*p^c)^((r^b-1)*tests (p^a) (p^c)) ∧
      ∀ j : ZMod q, InList (wave ζ) S
        (fun x : Point N => profile K (p^a*p^c) R ((x.card : ZMod q) + j)) := by
  let B (z : Point q) (M : Mask t (p^a*p^c)) := asData e C M.val z
  refine ⟨recordSet (B ∅) (r^b), ?_, ?_⟩
  · have hh := record_card (B ∅) (r^b)
    rw [card_mask] at hh
    rw [tests, ← ht]
    exact hh
  intro j
  let z : Point q := pad j.val j.val_lt.le
  obtain ⟨F, hF⟩ := recover hcop ht e h z
  have hf := record_table hz hm (B z) (fun w => if F w then 1 else 0)
  have hval (x : Point N) :
      F (record (r^b) (B z) x) = R (((p^a*p^c:ℕ) : ZMod q) * (x.card + j)) := by
    rw [show F (record (r^b) (B z) x) = _ from hF x]
    simp only [z, pad_size, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
  simp only [hval] at hf
  exact hf


end TruthMines.Results.ModularSwitch
