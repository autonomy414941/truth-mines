module

public import TruthMines.Results.BicyclicCoinvariants.Linearize

/-!
# Counting solutions by the value at zero
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {a b d n : ℕ}

private theorem ker_mem {A : Type} [AddCommGroup A] (u : AddMonoid.End A) (x : A) :
    x ∈ u.ker ↔ u x = 0 := Iff.rfl

private theorem periodic_power {A : Type} [AddCommGroup A] (u : AddMonoid.End A)
    (x : A) (m : ℕ) (h : (u^m) x = x) (j : ℕ) : (u^(j%m)) x = (u^j) x := by
  have hi (k : ℕ) : ((u^m)^k) x = x := by
    induction k with
    | zero => rw [pow_zero, end_one]
    | succ k ih => rw [pow_succ, end_mul, h, ih]
  calc
    _ = (u^(j%m)) (((u^m)^(j/m)) x) := by rw [hi]
    _ = _ := by rw [← end_mul, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem cycle_count {A : Type} [AddCommGroup A] (u : AddMonoid.End A)
    (m : ℕ) [NeZero m] (D : AddMonoid.End (ZMod m → A))
    (hD : ∀ f, D f = 0 ↔ ∀ g : ZMod m, f (g+1) = u (f g)) :
    Nat.card D.ker = Nat.card (u^m-1 : AddMonoid.End A).ker := by
  have powers (f : D.ker) (k : ℕ) : f.val (k : ZMod m) = (u^k) (f.val 0) := by
    induction k with
    | zero => rw [Nat.cast_zero, pow_zero, end_one]
    | succ k ih =>
      rw [Nat.cast_succ, (hD f.val).mp f.property, ih, pow_succ', end_mul]
  let ev : D.ker → (u^m-1 : AddMonoid.End A).ker := fun f ↦
    ⟨f.val 0, by
      rw [ker_mem, end_sub, sub_eq_zero, ← powers, ZMod.natCast_self]
      rfl⟩
  apply Nat.card_congr (Equiv.ofBijective ev _)
  constructor
  · intro f g he
    have h₀ : f.val 0 = g.val 0 := congrArg Subtype.val he
    apply Subtype.ext
    funext i
    rw [← ZMod.natCast_zmod_val i, powers, powers, h₀]
  · intro x
    have hx : (u^m) x.val = x.val := by
      have e := x.property
      rw [ker_mem, end_sub, sub_eq_zero, end_one] at e
      exact e
    let f : ZMod m → A := fun g ↦ (u^g.val) x.val
    have hf (j : ℕ) : f j = (u^j) x.val := by
      unfold f
      rw [ZMod.val_natCast, periodic_power u x.val m hx]
    have hd : D f = 0 := by
      apply (hD f).mpr
      intro i
      rw [← ZMod.natCast_zmod_val i, ← Nat.cast_succ, hf, hf, pow_succ', end_mul]
    refine ⟨⟨f, hd⟩, Subtype.ext ?_⟩
    change (u^ZMod.val (0 : ZMod m)) x.val = x.val
    rw [ZMod.val_zero, pow_zero, end_one]

/-- The finite-precision right root suffices to count all solutions. -/
theorem root_order (T F : Mat p s) (E : Fin d → Mat p s)
    (hz : residue F = 0) (he : act b n ((1 - correction E F)*F) = act b n T) (a : ℕ) :
    presented T E a b n = orderAt F a b n := by
  have hd (f : Columns p s a b n) : relation T E a b n f = 0 ↔
      ∀ g, f (g+1) = (1+act b n F : AddMonoid.End (Short p s b n)) (f g) := by
    rw [linearize T F E hz he f, end_sub, end_one, sub_eq_iff_eq_add', funext_iff]
    exact Iff.rfl
  change Nat.card (_ ⧸ (relation T E a b n).range) = sizeAt (omegaAt b (Y p s)) (omegaAt a F) n
  rw [← short_count, endo_count, endo_count, cycle_count _ _ _ hd,
    omegaAt, map_sub, map_one, map_pow, map_add, map_one]

theorem base_order (U T : Mat p s) (hu : IsUnit U) (n : ℕ) :
    orderAt (U*T) 0 0 n = orderAt T 0 0 n := by
  change sizeAt (omegaAt 0 (Y p s)) (omegaAt 0 (U*T)) n =
    sizeAt (omegaAt 0 (Y p s)) (omegaAt 0 T) n
  rw [omega_zero (U*T), omega_zero T, ← short_count, ← short_count,
    endo_count, endo_count, map_mul]
  have he : (act 0 n U * act 0 n T).ker = (act 0 n T).ker := by
    ext x
    rw [ker_mem, ker_mem, end_mul]
    exact ⟨fun h ↦ unit_end (hu.map (act 0 n)) (h.trans (map_zero _).symm),
      fun h ↦ by rw [h, map_zero]⟩
  rw [he]

end TruthMines.Results.BicyclicCoinvariants
