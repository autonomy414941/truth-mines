module

public import TruthMines.Results.CirculantEvenCycles.PathColoring
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Twisted-Torus 3-ECD Colourings and Non-Invertible 4-Regular Circulants

This module proves that every connected simple non-invertible 4-regular circulant graph
`C_n(a, b)` of odd order `n ≥ 7` admits a `3`-ecd (`HasKEcd (circulant4 n a b) 3`).

Using the twisted-torus isomorphism from `TruthMines.Results.CirculantEvenCycles.PathColoring`,
every such circulant is isomorphic to `twistedTorusGraph L d s` with odd `L, d ≥ 3` and
`0 ≤ s < L`. We establish explicit closed-form `3`-ecd colourings covering all twisted-torus
regimes:
- unit-predecessor twist (`s = L - 1`),
- width-5 twist (`L = 5, s = 2`),
- coprime twist (`L ≥ 7, 2 ≤ s < L / 2, Nat.Coprime s L`),
- untwisted grid (`s = 0, d > L`), and
- composite twist (`d > gcd s L ≥ 3, 0 < s < L / 2`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.CirculantEvenCycles

open SimpleGraph

/-! ### Shared class-level 3-ecd criterion and arithmetic helpers -/

private lemma odd_mod_two {n : ℕ} (h : Odd n) : n % 2 = 1 := by
  rcases h with ⟨k, rfl⟩
  omega

private lemma mul_mod_two_of_odd {a d : ℕ} (hd : d % 2 = 1) : (a * d) % 2 = a % 2 := by
  rw [Nat.mul_mod, hd, mul_one, Nat.mod_mod]

private lemma add_mul_odd_mod_two (a b c d : ℕ) (hd : d % 2 = 1) :
    (a + b * d + c) % 2 = (a + b + c) % 2 := by
  rw [Nat.add_mod, Nat.add_mod a (b * d), mul_mod_two_of_odd hd,
    ← Nat.add_mod a b, ← Nat.add_mod]

private lemma cyclic_shift_eq {L x a : ℕ} (hx : x < L) (ha : a ≤ L) :
    (x + L - a) % L = if a ≤ x then x - a else x + L - a := by
  split_ifs with h
  · rw [show x + L - a = (x - a) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Class-level matching predicate at a degree-4 torus vertex: the two incident horizontal
classes are distinct and agree as an unordered pair with the two incident vertical classes. -/
private abbrev ValidClassQuad (h1 h2 v1 v2 : ℕ) : Prop :=
  h1 ≠ h2 ∧ ((h1 = v1 ∧ h2 = v2) ∨ (h1 = v2 ∧ h2 = v1))

/-- Class-level reduction for `3`-ecd colourings of `twistedTorusGraph L d s`.
Horizontal edges receive even colours `2 * cH x y` and vertical edges receive odd colours
`2 * cV x y + 1`, so `Valid4Tuple` reduces to `ValidClassQuad` at every grid vertex. -/
private theorem has3Ecd_twistedTorus_of_classes {L d s : ℕ} [NeZero L] [NeZero d]
    (hL : 3 ≤ L) (hd : 3 ≤ d) (hs : s < L)
    (cH cV : ℕ → ℕ → ℕ)
    (hcH : ∀ x < L, ∀ y < d, cH x y < 3)
    (hcV : ∀ x < L, ∀ y < d, cV x y < 3)
    (hvalid : ∀ x < L, ∀ y < d,
      ValidClassQuad
        (cH (if x = 0 then L - 1 else x - 1) y)
        (cH x y)
        (if 0 < y then cV x (y - 1) else cV ((x + (L - s)) % L) (d - 1))
        (cV x y)) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  let fH : Fin L × Fin d → Fin 6 := fun p =>
    ⟨2 * cH p.1.val p.2.val, by have := hcH p.1.val p.1.isLt p.2.val p.2.isLt; omega⟩
  let fV : Fin L × Fin d → Fin 6 := fun p =>
    ⟨2 * cV p.1.val p.2.val + 1, by have := hcV p.1.val p.1.isLt p.2.val p.2.isLt; omega⟩
  have hvalid4 : ∀ p : Fin L × Fin d,
      Valid4Tuple
        (fH ((horizStep L d).symm p)) (fH p)
        (fV ((vertStep L d s).symm p)) (fV p) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hxPrev : (x + (L - 1)) % L = if x = 0 then L - 1 else x - 1 := by
      split_ifs with hz
      · subst hz; simp only [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · rw [show x + (L - 1) = (x - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hv := hvalid x hx y hy
    refine valid4Tuple_of_even_odd ?_ ?_ ?_ ?_ ?_ ?_
    · dsimp only [fH]; omega
    · dsimp only [fH]; omega
    · dsimp only [fV]; omega
    · dsimp only [fV]; omega
    · intro heq
      have hval := congrArg Fin.val heq
      simp only [fH, horizStep_symm_apply, hxPrev] at hval
      exact hv.1 (by omega)
    · by_cases hy0 : 0 < y
      · simp only [fH, fV, horizStep_symm_apply, vertStep_symm_apply, hxPrev, dite_eq_left hy0]
        rw [ValidClassQuad, ite_eq_left hy0] at hv
        rcases hv.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
      · simp only [fH, fV, horizStep_symm_apply, vertStep_symm_apply, hxPrev,
          Nat.mod_eq_of_lt hs, dite_eq_right hy0]
        rw [ValidClassQuad, ite_eq_right hy0] at hv
        rcases hv.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; constructor <;> omega
        · right; constructor <;> omega
  rcases exists_isKEcdColoring_3_twistedTorus hL hd hs fH fV hvalid4 with ⟨F, hF⟩
  exact isKEcdColoring_imp_hasKEcd hF

/-! ### Reusable horizontal-row parity patterns -/

private def zeroCutRow (u : ℕ) : ℕ :=
  if u = 0 then 2 else u % 2

private lemma zeroCutRow_lt (u : ℕ) : zeroCutRow u < 3 := by
  unfold zeroCutRow; split_ifs <;> omega

private lemma zeroCutRow_valid {L x : ℕ} (hL : 3 ≤ L) (hL2 : L % 2 = 1) (hx : x < L) :
    let xPrev := if x = 0 then L - 1 else x - 1
    (x = 0 → zeroCutRow xPrev = 0 ∧ zeroCutRow x = 2) ∧
    (x = 1 → zeroCutRow xPrev = 2 ∧ zeroCutRow x = 1) ∧
    (2 ≤ x → zeroCutRow xPrev < 2 ∧ zeroCutRow x < 2 ∧ zeroCutRow xPrev ≠ zeroCutRow x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    unfold zeroCutRow
    rw [ite_eq_left rfl, ite_eq_right (by omega : L - 1 ≠ 0), ite_eq_left rfl]
    omega
  · rintro rfl
    unfold zeroCutRow
    rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), show (1 : ℕ) - 1 = 0 by rfl, ite_eq_left rfl,
      ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
    omega
  · intro hx2
    unfold zeroCutRow
    rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : x - 1 ≠ 0), ite_eq_right (by omega : x ≠ 0)]
    omega

private def cyclicRow (L x0 c0 u : ℕ) : ℕ :=
  if u = x0 then 2 else (c0 + (u + L - (x0 + 1)) % L) % 2

private lemma cyclicRow_lt (L x0 c0 u : ℕ) : cyclicRow L x0 c0 u < 3 := by
  unfold cyclicRow; split_ifs <;> omega

private lemma cyclicRow_valid {L x x0 c0 : ℕ} (hL : 3 ≤ L) (hL2 : L % 2 = 1)
    (hx : x < L) (hx0 : x0 + 1 < L) :
    let xPrev := if x = 0 then L - 1 else x - 1
    (x = x0 → cyclicRow L x0 c0 xPrev = (c0 + 1) % 2 ∧ cyclicRow L x0 c0 x = 2) ∧
    (x = x0 + 1 → cyclicRow L x0 c0 xPrev = 2 ∧ cyclicRow L x0 c0 x = c0 % 2) ∧
    (x ≠ x0 → x ≠ x0 + 1 →
      cyclicRow L x0 c0 xPrev < 2 ∧ cyclicRow L x0 c0 x < 2 ∧
      cyclicRow L x0 c0 xPrev ≠ cyclicRow L x0 c0 x) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hxx0
    subst hxx0
    have hprev_ne : (if x = 0 then L - 1 else x - 1) ≠ x := by split_ifs <;> omega
    have hcyc : ((if x = 0 then L - 1 else x - 1) + L - (x + 1)) % L = L - 2 := by
      by_cases hz : x = 0
      · subst hz
        rw [ite_eq_left rfl, show L - 1 + L - 1 = (L - 2) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hz, show x - 1 + L - (x + 1) = L - 2 by omega, Nat.mod_eq_of_lt (by omega)]
    unfold cyclicRow
    rw [ite_eq_right hprev_ne, hcyc, ite_eq_left rfl]
    omega
  · intro hxx1
    subst hxx1
    have hprev_eq : (if x0 + 1 = 0 then L - 1 else x0 + 1 - 1) = x0 := by
      rw [ite_eq_right (by omega)]; omega
    have hcyc : (x0 + 1 + L - (x0 + 1)) % L = 0 := by
      rw [show x0 + 1 + L - (x0 + 1) = L by omega, Nat.mod_self]
    unfold cyclicRow
    rw [hprev_eq, ite_eq_left rfl, ite_eq_right (by omega : x0 + 1 ≠ x0), hcyc]
    omega
  · intro hne0 hne1
    have hprev_ne : (if x = 0 then L - 1 else x - 1) ≠ x0 := by split_ifs <;> omega
    unfold cyclicRow
    rw [ite_eq_right hprev_ne, ite_eq_right hne0]
    by_cases hx0z : x = 0
    · subst hx0z
      rw [ite_eq_left rfl, cyclic_shift_eq (by omega : L - 1 < L) (by omega),
        cyclic_shift_eq (by omega : 0 < L) (by omega),
        ite_eq_left (by omega : x0 + 1 ≤ L - 1), ite_eq_right (by omega : ¬ (x0 + 1 ≤ 0))]
      omega
    · rw [ite_eq_right hx0z, cyclic_shift_eq (by omega : x - 1 < L) (by omega),
        cyclic_shift_eq hx (by omega)]
      by_cases hle : x0 + 1 ≤ x
      · rw [ite_eq_left hle, ite_eq_left (by omega : x0 + 1 ≤ x - 1)]; omega
      · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ (x0 + 1 ≤ x - 1))]; omega

private def twoCutRow (r0 c1 u : ℕ) : ℕ :=
  if u = 0 ∨ u = r0 then 2
  else if 1 ≤ u ∧ u < r0 then (u - 1) % 2
  else (c1 + (u - (r0 + 1))) % 2

private lemma twoCutRow_lt (r0 c1 u : ℕ) : twoCutRow r0 c1 u < 3 := by
  unfold twoCutRow; split_ifs <;> omega

private lemma twoCutRow_valid {L x r0 c1 : ℕ} (hL : 5 ≤ L) (hL2 : L % 2 = 1)
    (hx : x < L) (hr0_lo : 2 ≤ r0) (hr0_hi : r0 ≤ L - 2) :
    let xPrev := if x = 0 then L - 1 else x - 1
    (x = 0 → twoCutRow r0 c1 xPrev = (c1 + r0 + 1) % 2 ∧ twoCutRow r0 c1 x = 2) ∧
    (x = 1 → twoCutRow r0 c1 xPrev = 2 ∧ twoCutRow r0 c1 x = 0) ∧
    (x = r0 → twoCutRow r0 c1 xPrev = r0 % 2 ∧ twoCutRow r0 c1 x = 2) ∧
    (x = r0 + 1 → twoCutRow r0 c1 xPrev = 2 ∧ twoCutRow r0 c1 x = c1 % 2) ∧
    (x ≠ 0 → x ≠ 1 → x ≠ r0 → x ≠ r0 + 1 →
      twoCutRow r0 c1 xPrev < 2 ∧ twoCutRow r0 c1 x < 2 ∧
      twoCutRow r0 c1 xPrev ≠ twoCutRow r0 c1 x) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    unfold twoCutRow
    rw [ite_eq_left rfl, ite_eq_right (by omega : ¬ (L - 1 = 0 ∨ L - 1 = r0)),
      ite_eq_right (by omega : ¬ (1 ≤ L - 1 ∧ L - 1 < r0)), ite_eq_left (Or.inl rfl)]
    omega
  · rintro rfl
    unfold twoCutRow
    rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), show (1 : ℕ) - 1 = 0 by rfl, ite_eq_left (Or.inl rfl),
      ite_eq_right (by omega : ¬ ((1 : ℕ) = 0 ∨ 1 = r0)), ite_eq_left (by omega : (1 : ℕ) ≤ 1 ∧ 1 < r0)]
    omega
  · rintro rfl
    unfold twoCutRow
    rw [ite_eq_right (by omega : x ≠ 0), ite_eq_right (by omega : ¬ (x - 1 = 0 ∨ x - 1 = x)),
      ite_eq_left (by omega : 1 ≤ x - 1 ∧ x - 1 < x), ite_eq_left (Or.inr rfl)]
    omega
  · rintro rfl
    unfold twoCutRow
    rw [ite_eq_right (by omega : r0 + 1 ≠ 0), show r0 + 1 - 1 = r0 by omega, ite_eq_left (Or.inr rfl),
      ite_eq_right (by omega : ¬ (r0 + 1 = 0 ∨ r0 + 1 = r0)),
      ite_eq_right (by omega : ¬ (1 ≤ r0 + 1 ∧ r0 + 1 < r0))]
    omega
  · intro hx0 hx1 hxr0 hxr1
    unfold twoCutRow
    rw [ite_eq_right hx0, ite_eq_right (by omega : ¬ (x - 1 = 0 ∨ x - 1 = r0)),
      ite_eq_right (by omega : ¬ (x = 0 ∨ x = r0))]
    by_cases hlt : x < r0
    · rw [ite_eq_left (by omega : 1 ≤ x - 1 ∧ x - 1 < r0), ite_eq_left (by omega : 1 ≤ x ∧ x < r0)]
      omega
    · rw [ite_eq_right (by omega : ¬ (1 ≤ x - 1 ∧ x - 1 < r0)),
        ite_eq_right (by omega : ¬ (1 ≤ x ∧ x < r0))]
      omega

/-! ### Modular inverse arithmetic helpers -/

private lemma exists_mul_mod_eq_one {m s : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime s m) :
    ∃ t : ℕ, 0 < t ∧ t < m ∧ (s * t) % m = 1 := by
  have : NeZero m := ⟨by omega⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime s hcop
  let t : ℕ := (((u⁻¹ : (ZMod m)ˣ) : ZMod m)).val
  have ht_lt : t < m := ZMod.val_lt _
  have hmul_zmod : (s : ZMod m) * (t : ZMod m) = ((1 : ℕ) : ZMod m) := by
    have hs_cast : ((u : (ZMod m)ˣ) : ZMod m) = (s : ZMod m) :=
      ZMod.coe_unitOfCoprime s hcop
    have ht_cast : (t : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) :=
      ZMod.natCast_zmod_val _
    rw [← hs_cast, ht_cast, Units.mul_inv, Nat.cast_one]
  have hst : (s * t) % m = 1 := by
    have hval := congrArg ZMod.val hmul_zmod
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
    exact hval
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero, Nat.zero_mod] at hst
    omega
  exact ⟨t, ht_pos, ht_lt, hst⟩

private lemma mul_inv_cancel_mod {m s t x : ℕ} (hst : (s * t) % m = 1) (hx : x < m) :
    (s * ((t * x) % m)) % m = x := by
  calc (s * ((t * x) % m)) % m
      = ((s % m) * (((t * x) % m) % m)) % m := Nat.mul_mod _ _ _
    _ = ((s % m) * ((t * x) % m)) % m := by rw [Nat.mod_mod]
    _ = (s * (t * x)) % m := (Nat.mul_mod _ _ _).symm
    _ = ((s * t) * x) % m := by rw [mul_assoc]
    _ = (((s * t) % m) * (x % m)) % m := Nat.mul_mod _ _ _
    _ = (1 * (x % m)) % m := by rw [hst]
    _ = x := by rw [one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx]

private lemma inv_mul_cancel_mod {m s t k : ℕ} (hst : (s * t) % m = 1) (hk : k < m) :
    (t * ((k * s) % m)) % m = k := by
  have hts : (t * s) % m = 1 := by rw [mul_comm]; exact hst
  rw [mul_comm k s]
  exact mul_inv_cancel_mod hts hk

private lemma mul_mod_eq_iff {m s t x k : ℕ} (hst : (s * t) % m = 1) (hx : x < m) (hk : k < m) :
    (t * x) % m = k ↔ x = (k * s) % m := by
  constructor
  · intro h
    rw [← h, mul_comm ((t * x) % m) s, mul_inv_cancel_mod hst hx]
  · intro h
    rw [h]
    exact inv_mul_cancel_mod hst hk

private lemma mul_add_one_mod {m s t a : ℕ} (hst : (s * t) % m = 1) :
    (t * (((a * s) % m + 1) % m)) % m = (t + a) % m := by
  have hts : (t * s) % m = 1 := by rw [mul_comm]; exact hst
  calc (t * (((a * s) % m + 1) % m)) % m
      = ((t % m) * ((((a * s) % m + 1) % m) % m)) % m := Nat.mul_mod _ _ _
    _ = ((t % m) * (((a * s) % m + 1) % m)) % m := by rw [Nat.mod_mod]
    _ = (t * ((a * s) % m + 1)) % m := (Nat.mul_mod _ _ _).symm
    _ = (t * ((a * s) % m) + t) % m := by rw [mul_add, mul_one]
    _ = ((t * ((a * s) % m)) % m + t % m) % m := Nat.add_mod _ _ _
    _ = ((t * (a * s)) % m + t % m) % m := by
          rw [Nat.mul_mod t ((a * s) % m), Nat.mod_mod, ← Nat.mul_mod]
    _ = ((a * (t * s)) % m + t % m) % m := by rw [show t * (a * s) = a * (t * s) by ring]
    _ = (((a % m) * ((t * s) % m)) % m + t % m) % m := by rw [Nat.mul_mod a (t * s)]
    _ = ((a % m) + t % m) % m := by rw [hts, mul_one, Nat.mod_mod]
    _ = (t + a) % m := by rw [add_comm, ← Nat.add_mod]

private lemma mul_sub_twist_mod {m s t x : ℕ} (hm : 2 ≤ m) (hs : s < m)
    (hst : (s * t) % m = 1) :
    (t * ((x + (m - s)) % m)) % m =
      if (t * x) % m = 0 then m - 1 else (t * x) % m - 1 := by
  have hts : (t * s) % m = 1 := by rw [mul_comm]; exact hst
  have hstep : ((t * ((x + (m - s)) % m)) % m + 1) % m = (t * x) % m := by
    calc ((t * ((x + (m - s)) % m)) % m + 1) % m
        = ((t * (x + (m - s))) % m + (t * s) % m) % m := by
            rw [Nat.mul_mod t ((x + (m - s)) % m), Nat.mod_mod, ← Nat.mul_mod, hts]
      _ = (t * (x + (m - s)) + t * s) % m := (Nat.add_mod _ _ _).symm
      _ = (t * x + m * t) % m := by
            have hms : m - s + s = m := Nat.sub_add_cancel (le_of_lt hs)
            rw [show t * (x + (m - s)) + t * s = t * x + t * (m - s + s) by ring,
              hms, mul_comm t m]
      _ = (t * x) % m := Nat.add_mul_mod_self_left _ _ _
  set k := (t * x) % m
  set k' := (t * ((x + (m - s)) % m)) % m
  have hk : k < m := Nat.mod_lt _ (by omega)
  have hk' : k' < m := Nat.mod_lt _ (by omega)
  by_cases hlt : k' + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at hstep
    split_ifs with hz <;> omega
  · have heq : k' + 1 = m := by omega
    rw [heq, Nat.mod_self] at hstep
    split_ifs with hz <;> omega

/-! ### Unit-predecessor twist (`s = L - 1`) -/

private def unitPredVertClass (L d x y : ℕ) : ℕ :=
  if x = 0 then (if y % 2 = 1 then 2 else 0)
  else if x = 1 then (if y % 2 = 0 then 2 else 1)
  else (1 + (L - 1 - x) * d + y) % 2

private lemma unitPredVertClass_of_ge_two {L d x y : ℕ} (hd2 : d % 2 = 1) (hx : 2 ≤ x) :
    unitPredVertClass L d x y = (1 + (L - 1 - x) + y) % 2 := by
  unfold unitPredVertClass
  rw [ite_eq_right (by omega), ite_eq_right (by omega), add_mul_odd_mod_two _ _ _ d hd2]

/-- Every twisted torus `T(L, d, L - 1)` with odd `L, d ≥ 3` admits a `3`-ecd. -/
theorem twistedTorus_unitPred_has3Ecd {L d : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d) :
    HasKEcd (twistedTorusGraph L d (L - 1)) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  refine has3Ecd_twistedTorus_of_classes hL hd (by omega)
    (fun x _ => zeroCutRow x) (unitPredVertClass L d) ?_ ?_ ?_
  · intro x _ y _; exact zeroCutRow_lt x
  · intro x _ y _; unfold unitPredVertClass; split_ifs <;> omega
  · intro x hx y hy
    have hH := zeroCutRow_valid hL hL2 hx
    have hwrap : (x + (L - (L - 1))) % L = if x + 1 < L then x + 1 else 0 := by
      split_ifs with hlt
      · rw [show x + (L - (L - 1)) = x + 1 by omega, Nat.mod_eq_of_lt hlt]
      · rw [show x + (L - (L - 1)) = L by omega, Nat.mod_self]
    rw [hwrap]
    by_cases hx0 : x = 0
    · subst hx0
      rcases hH.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      by_cases hy0 : 0 < y
      · rw [ite_eq_left hy0]
        by_cases hp : y % 2 = 1
        · have hv1 : unitPredVertClass L d 0 (y - 1) = 0 := by
            unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_right (by omega)]
          have hv2 : unitPredVertClass L d 0 y = 2 := by
            unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_left hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hv1 : unitPredVertClass L d 0 (y - 1) = 2 := by
            unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_left (by omega)]
          have hv2 : unitPredVertClass L d 0 y = 0 := by
            unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_right hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
      · rw [ite_eq_right hy0, ite_eq_left (by omega : 0 + 1 < L)]
        have hv1 : unitPredVertClass L d 1 (d - 1) = 2 := by
          unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
        have hv2 : unitPredVertClass L d 0 y = 0 := by
          unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_right (by omega)]
        rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hx1 : x = 1
      · subst hx1
        rcases hH.2.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        by_cases hy0 : 0 < y
        · rw [ite_eq_left hy0]
          by_cases hp : y % 2 = 0
          · have hv1 : unitPredVertClass L d 1 (y - 1) = 1 := by
              unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
            have hv2 : unitPredVertClass L d 1 y = 2 := by
              unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hp]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : unitPredVertClass L d 1 (y - 1) = 2 := by
              unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
            have hv2 : unitPredVertClass L d 1 y = 1 := by
              unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right hp]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
        · rw [ite_eq_right hy0, ite_eq_left (by omega : 1 + 1 < L)]
          have hv1 : unitPredVertClass L d 2 (d - 1) = 1 := by
            rw [unitPredVertClass_of_ge_two hd2 (by omega)]; omega
          have hv2 : unitPredVertClass L d 1 y = 2 := by
            unfold unitPredVertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
      · have hxge2 : 2 ≤ x := by omega
        rcases hH.2.2 hxge2 with ⟨hh1_lt, hh2_lt, hh_ne⟩
        have hv2 : unitPredVertClass L d x y = (1 + (L - 1 - x) + y) % 2 :=
          unitPredVertClass_of_ge_two hd2 hxge2
        rw [hv2]
        by_cases hy0 : 0 < y
        · rw [ite_eq_left hy0, unitPredVertClass_of_ge_two hd2 hxge2]
          unfold ValidClassQuad; omega
        · rw [ite_eq_right hy0]
          by_cases hxlast : x + 1 < L
          · rw [ite_eq_left hxlast, unitPredVertClass_of_ge_two hd2 (by omega)]
            unfold ValidClassQuad; omega
          · rw [ite_eq_right hxlast]
            have hv1 : unitPredVertClass L d 0 (d - 1) = 0 := by
              unfold unitPredVertClass; rw [ite_eq_left rfl, ite_eq_right (by omega)]
            rw [hv1]; unfold ValidClassQuad; omega

/-! ### Width-5 twist (`L = 5, s = 2`) -/

private def width5HorizClass (x y : ℕ) : ℕ :=
  let x0 := if y < 3 then y else 3
  if x = x0 then 2 else (1 + (x + 5 - (x0 + 1)) % 5) % 2

private def width5VertClass (x y : ℕ) : ℕ :=
  if x = 0 then y % 2
  else if x = 1 then (if y = 0 then 2 else (y + 1) % 2)
  else if x = 2 then (if y = 1 then 2 else if y = 0 then 1 else y % 2)
  else if x = 3 then (if y = 2 then 2 else if y < 2 then y % 2 else if y % 2 = 0 then 2 else 0)
  else (if y < 3 then (y + 1) % 2 else if y % 2 = 1 then 2 else 1)

private lemma width5VertClass_wrap {d : ℕ} (hd : 3 ≤ d) (hd2 : d % 2 = 1) :
    width5VertClass 0 (d - 1) = 0 ∧
    width5VertClass 1 (d - 1) = 1 ∧
    width5VertClass 2 (d - 1) = 0 ∧
    width5VertClass 3 (d - 1) = 2 ∧
    width5VertClass 4 (d - 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold width5VertClass; rw [ite_eq_left rfl]; omega
  · unfold width5VertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; omega
  · unfold width5VertClass
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · unfold width5VertClass
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    by_cases h2 : d - 1 = 2
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right (by omega), ite_eq_left (by omega)]
  · unfold width5VertClass
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h3 : d - 1 < 3
    · rw [ite_eq_left h3]; omega
    · rw [ite_eq_right h3, ite_eq_right (by omega)]

/-- Every twisted torus `T(5, d, 2)` with odd `d ≥ 3` admits a `3`-ecd. -/
theorem twistedTorus_width5_has3Ecd {d : ℕ} [NeZero d]
    (hoddD : Odd d) (hd : 3 ≤ d) :
    HasKEcd (twistedTorusGraph 5 d 2) 3 := by
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  have ⟨hw0, hw1, hw2, hw3, hw4⟩ := width5VertClass_wrap hd hd2
  refine has3Ecd_twistedTorus_of_classes (by omega) hd (by omega)
    width5HorizClass width5VertClass ?_ ?_ ?_
  · intro x _ y _; unfold width5HorizClass; dsimp only; split_ifs <;> omega
  · intro x _ y _; unfold width5VertClass; split_ifs <;> omega
  · intro x hx y hy
    rcases (show y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ 4 ≤ y by omega) with
      rfl | rfl | rfl | rfl | hy4
    · -- `y = 0`
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℕ)))]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · rw [show (0 + (5 - 2)) % 5 = 3 by decide, hw3]; decide
      · rw [show (1 + (5 - 2)) % 5 = 4 by decide, hw4]; decide
      · rw [show (2 + (5 - 2)) % 5 = 0 by decide, hw0]; decide
      · rw [show (3 + (5 - 2)) % 5 = 1 by decide, hw1]; decide
      · rw [show (4 + (5 - 2)) % 5 = 2 by decide, hw2]; decide
    · -- `y = 1`
      rw [ite_eq_left (by omega : 0 < (1 : ℕ))]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · -- `y = 2`
      rw [ite_eq_left (by omega : 0 < (2 : ℕ))]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · -- `y = 3`
      rw [ite_eq_left (by omega : 0 < (3 : ℕ))]
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · -- `4 ≤ y`
      have hy0 : 0 < y := by omega
      have hyn3 : ¬ (y < 3) := by omega
      have hy1n3 : ¬ (y - 1 < 3) := by omega
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · have hh1 : width5HorizClass 4 y = 1 := by simp [width5HorizClass, hyn3]
        have hh2 : width5HorizClass 0 y = 0 := by simp [width5HorizClass, hyn3]
        have hv1 : width5VertClass 0 (y - 1) = (y - 1) % 2 := rfl
        have hv2 : width5VertClass 0 y = y % 2 := rfl
        rw [ite_eq_left rfl, ite_eq_left hy0, hh1, hh2, hv1, hv2]; unfold ValidClassQuad; omega
      · have hh1 : width5HorizClass 0 y = 0 := by simp [width5HorizClass, hyn3]
        have hh2 : width5HorizClass 1 y = 1 := by simp [width5HorizClass, hyn3]
        have hv1 : width5VertClass 1 (y - 1) = (y - 1 + 1) % 2 := by
          unfold width5VertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
        have hv2 : width5VertClass 1 y = (y + 1) % 2 := by
          unfold width5VertClass; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
        rw [ite_eq_right (by omega), ite_eq_left hy0, hh1, hh2, hv1, hv2]; unfold ValidClassQuad; omega
      · have hh1 : width5HorizClass 1 y = 1 := by simp [width5HorizClass, hyn3]
        have hh2 : width5HorizClass 2 y = 0 := by simp [width5HorizClass, hyn3]
        have hv1 : width5VertClass 2 (y - 1) = (y - 1) % 2 := by
          unfold width5VertClass
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right (by omega)]
        have hv2 : width5VertClass 2 y = y % 2 := by
          unfold width5VertClass
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rw [ite_eq_right (by omega), ite_eq_left hy0, hh1, hh2, hv1, hv2]; unfold ValidClassQuad; omega
      · have hh1 : width5HorizClass 2 y = 0 := by simp [width5HorizClass, hyn3]
        have hh2 : width5HorizClass 3 y = 2 := by simp [width5HorizClass, hyn3]
        rw [ite_eq_right (by omega), ite_eq_left hy0, hh1, hh2]
        by_cases hp : y % 2 = 0
        · have hv1 : width5VertClass 3 (y - 1) = 0 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have hv2 : width5VertClass 3 y = 2 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hv1 : width5VertClass 3 (y - 1) = 2 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hv2 : width5VertClass 3 y = 0 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
      · have hh1 : width5HorizClass 3 y = 2 := by simp [width5HorizClass, hyn3]
        have hh2 : width5HorizClass 4 y = 1 := by simp [width5HorizClass, hyn3]
        rw [ite_eq_right (by omega), ite_eq_left hy0, hh1, hh2]
        by_cases hp : y % 2 = 1
        · have hv1 : width5VertClass 4 (y - 1) = 1 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hy1n3, ite_eq_right (by omega)]
          have hv2 : width5VertClass 4 y = 2 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hyn3, ite_eq_left hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hv1 : width5VertClass 4 (y - 1) = 2 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hy1n3, ite_eq_left (by omega)]
          have hv2 : width5VertClass 4 y = 1 := by
            unfold width5VertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right hyn3, ite_eq_right hp]
          rw [hv1, hv2]; unfold ValidClassQuad; omega

/-! ### Untwisted grid (`s = 0, d > L`) -/

private def untwistedHorizClass (L x y : ℕ) : ℕ :=
  if y < L then
    if x = y then 2 else (1 + (x + L - (y + 1)) % L) % 2
  else
    zeroCutRow x

private def untwistedVertClass (L d x y : ℕ) : ℕ :=
  if y < L ∧ x = (y + 1) % L then 2
  else if L ≤ y ∧ (y - L) % 2 = 0 ∧ x = 1 then 2
  else if L ≤ y ∧ (y - L) % 2 = 1 ∧ x = 0 then 2
  else if 2 ≤ x then ((y + d - x) % d) % 2
  else if x = 1 then (if 1 ≤ y ∧ y < L then (y - 1) % 2 else 1)
  else (if y < L - 1 then y % 2 else 0)

private lemma untwistedHorizClass_lt {L x y : ℕ} (hL : 3 ≤ L) (hL2 : L % 2 = 1)
    (hx : x < L) (hyL : y < L) :
    let xPrev := if x = 0 then L - 1 else x - 1
    (x = y → untwistedHorizClass L xPrev y = 0 ∧ untwistedHorizClass L x y = 2) ∧
    (x = (y + 1) % L → untwistedHorizClass L xPrev y = 2 ∧ untwistedHorizClass L x y = 1) ∧
    (x ≠ y → x ≠ (y + 1) % L →
      untwistedHorizClass L xPrev y < 2 ∧ untwistedHorizClass L x y < 2 ∧
      untwistedHorizClass L xPrev y ≠ untwistedHorizClass L x y) := by
  dsimp only
  have hnext : (y + 1) % L = if y + 1 < L then y + 1 else 0 := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [show y + 1 = L by omega, Nat.mod_self]
  refine ⟨?_, ?_, ?_⟩
  · intro hxy
    subst hxy
    have hprev_ne : (if x = 0 then L - 1 else x - 1) ≠ x := by split_ifs <;> omega
    have hcyc : ((if x = 0 then L - 1 else x - 1) + L - (x + 1)) % L = L - 2 := by
      by_cases hz : x = 0
      · subst hz
        rw [ite_eq_left rfl, show L - 1 + L - 1 = (L - 2) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [ite_eq_right hz, show x - 1 + L - (x + 1) = L - 2 by omega, Nat.mod_eq_of_lt (by omega)]
    unfold untwistedHorizClass
    rw [ite_eq_left hyL, ite_eq_left hyL, ite_eq_right hprev_ne, hcyc, ite_eq_left rfl]
    omega
  · intro hxn
    have hprev_eq : (if x = 0 then L - 1 else x - 1) = y := by
      rw [hnext] at hxn; split_ifs at hxn ⊢ <;> omega
    have hne : x ≠ y := by rw [hnext] at hxn; split_ifs at hxn <;> omega
    have hcyc : (x + L - (y + 1)) % L = 0 := by
      rw [hnext] at hxn
      split_ifs at hxn
      · rw [hxn, show y + 1 + L - (y + 1) = L by omega, Nat.mod_self]
      · rw [hxn, show 0 + L - (y + 1) = 0 by omega, Nat.zero_mod]
    unfold untwistedHorizClass
    rw [ite_eq_left hyL, ite_eq_left hyL, hprev_eq, ite_eq_left rfl, ite_eq_right hne, hcyc]
    omega
  · intro hne1 hne2
    have hprev_ne : (if x = 0 then L - 1 else x - 1) ≠ y := by
      rw [hnext] at hne2; split_ifs at hne2 ⊢ <;> omega
    unfold untwistedHorizClass
    rw [ite_eq_left hyL, ite_eq_left hyL, ite_eq_right hprev_ne, ite_eq_right hne1]
    rw [hnext] at hne2
    by_cases hx0 : x = 0
    · subst hx0
      rw [ite_eq_left rfl, cyclic_shift_eq (by omega : L - 1 < L) (by omega),
        cyclic_shift_eq (by omega : 0 < L) (by omega)]
      split_ifs at hne2 ⊢ <;> omega
    · rw [ite_eq_right hx0, cyclic_shift_eq (by omega : x - 1 < L) (by omega),
        cyclic_shift_eq hx (by omega)]
      split_ifs at hne2 ⊢ <;> omega

private lemma untwistedVertClass_of_ge_two {L d x y : ℕ} (hLd : L < d) (hx : 2 ≤ x) (hxL : x < L)
    (hy : y < d) (hnot : ¬ (y < L ∧ x = (y + 1) % L)) :
    untwistedVertClass L d x y = (if x ≤ y then y - x else y + d - x) % 2 := by
  unfold untwistedVertClass
  rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hx,
    cyclic_shift_eq hy (by omega : x ≤ d)]

/-- Every untwisted torus `T(L, d, 0)` with odd `3 ≤ L < d` admits a `3`-ecd. -/
theorem twistedTorus_untwisted_has3Ecd {L d : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hLd : L < d) :
    HasKEcd (twistedTorusGraph L d 0) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  have hd : 3 ≤ d := by omega
  refine has3Ecd_twistedTorus_of_classes hL hd (by omega)
    (untwistedHorizClass L) (untwistedVertClass L d) ?_ ?_ ?_
  · intro x _ y _
    unfold untwistedHorizClass
    by_cases hyL : y < L
    · rw [ite_eq_left hyL]; split_ifs <;> omega
    · rw [ite_eq_right hyL]; exact zeroCutRow_lt x
  · intro x _ y _; unfold untwistedVertClass; split_ifs <;> omega
  · intro x hx y hy
    have hwrap0 : (x + (L - 0)) % L = x := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    rw [hwrap0]
    by_cases hyL : y < L
    · have ⟨hH1, hH2, hH3⟩ := untwistedHorizClass_lt hL hL2 hx hyL
      have hnext : (y + 1) % L = if y + 1 < L then y + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show y + 1 = L by omega, Nat.mod_self]
      by_cases hxy : x = y
      · rcases hH1 hxy with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        subst hxy
        by_cases hy0 : 0 < x
        · rw [ite_eq_left hy0]
          have hv1 : untwistedVertClass L d x (x - 1) = 2 := by
            unfold untwistedVertClass
            rw [ite_eq_left ⟨by omega, by rw [show x - 1 + 1 = x by omega, Nat.mod_eq_of_lt hx]⟩]
          have hv2 : untwistedVertClass L d x x = 0 := by
            by_cases hx1 : x = 1
            · subst hx1
              unfold untwistedVertClass
              rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega : 2 < L)]; omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left ⟨by omega, by omega⟩]
            · rw [untwistedVertClass_of_ge_two hLd (by omega) hx hy]
              · simp
              · rw [hnext]; split_ifs <;> omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · rw [ite_eq_right hy0]
          have hx0 : x = 0 := by omega
          subst hx0
          have hv1 : untwistedVertClass L d 0 (d - 1) = 2 := by
            unfold untwistedVertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, rfl⟩]
          have hv2 : untwistedVertClass L d 0 0 = 0 := by
            unfold untwistedVertClass
            rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega : 1 < L)]; omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hxn : x = (y + 1) % L
        · rcases hH2 hxn with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hv2 : untwistedVertClass L d x y = 2 := by
            unfold untwistedVertClass; rw [ite_eq_left ⟨hyL, hxn⟩]
          rw [hv2]
          by_cases hy0 : 0 < y
          · rw [ite_eq_left hy0]
            have hv1 : untwistedVertClass L d x (y - 1) = 1 := by
              by_cases hylast : y + 1 < L
              · have hxval : x = y + 1 := by rw [hnext, ite_eq_left hylast] at hxn; exact hxn
                rw [untwistedVertClass_of_ge_two hLd (by omega) hx (by omega)]
                · rw [ite_eq_right (by omega)]; omega
                · rintro ⟨_, heq⟩
                  rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hyL] at heq
                  omega
              · have hx0 : x = 0 := by rw [hnext, ite_eq_right hylast] at hxn; exact hxn
                subst hx0
                unfold untwistedVertClass
                rw [ite_eq_right (by rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hyL]; omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega)]
                omega
            rw [hv1]; unfold ValidClassQuad; omega
          · rw [ite_eq_right hy0]
            have hyz : y = 0 := by omega
            subst hyz
            have hx1 : x = 1 := by rw [hnext, ite_eq_left (by omega : 0 + 1 < L)] at hxn; exact hxn
            subst hx1
            have hv1 : untwistedVertClass L d 1 (d - 1) = 1 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left rfl, ite_eq_right (by omega)]
            rw [hv1]; unfold ValidClassQuad; omega
        · rcases hH3 hxy hxn with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have hv_pair :
              (if 0 < y then untwistedVertClass L d x (y - 1) else untwistedVertClass L d x (d - 1)) < 2 ∧
              untwistedVertClass L d x y < 2 ∧
              (if 0 < y then untwistedVertClass L d x (y - 1) else untwistedVertClass L d x (d - 1)) ≠
                untwistedVertClass L d x y := by
            by_cases hx0 : x = 0
            · subst hx0
              have hypos : 0 < y := by omega
              have hylt : y < L - 1 := by rw [hnext] at hxn; split_ifs at hxn <;> omega
              rw [ite_eq_left hypos]
              have hv1 : untwistedVertClass L d 0 (y - 1) = (y - 1) % 2 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hyL]; omega),
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left (by omega)]
              have hv2 : untwistedVertClass L d 0 y = y % 2 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left hylt]
              rw [hv1, hv2]; omega
            · by_cases hx1 : x = 1
              · subst hx1
                have hyge2 : 2 ≤ y := by rw [hnext] at hxn; split_ifs at hxn <;> omega
                rw [ite_eq_left (by omega : 0 < y)]
                have hv1 : untwistedVertClass L d 1 (y - 1) = (y - 2) % 2 := by
                  unfold untwistedVertClass
                  rw [ite_eq_right (by rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hyL]; omega),
                    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                    ite_eq_left ⟨by omega, by omega⟩]
                  rfl
                have hv2 : untwistedVertClass L d 1 y = (y - 1) % 2 := by
                  unfold untwistedVertClass
                  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_left rfl, ite_eq_left ⟨by omega, hyL⟩]
                rw [hv1, hv2]; omega
              · have hxge2 : 2 ≤ x := by omega
                have hv2 : untwistedVertClass L d x y = (if x ≤ y then y - x else y + d - x) % 2 :=
                  untwistedVertClass_of_ge_two hLd hxge2 hx hy (by omega)
                rw [hv2]
                by_cases hy0 : 0 < y
                · rw [ite_eq_left hy0]
                  have hnot1 : ¬ (y - 1 < L ∧ x = (y - 1 + 1) % L) := by
                    rintro ⟨_, heq⟩
                    rw [show y - 1 + 1 = y by omega, Nat.mod_eq_of_lt hyL] at heq
                    exact hxy heq
                  rw [untwistedVertClass_of_ge_two hLd hxge2 hx (by omega) hnot1]
                  by_cases hle : x ≤ y
                  · rw [ite_eq_left hle, ite_eq_left (by omega : x ≤ y - 1)]; omega
                  · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ (x ≤ y - 1))]; omega
                · rw [ite_eq_right hy0]
                  have hyz : y = 0 := by omega
                  subst hyz
                  rw [untwistedVertClass_of_ge_two hLd hxge2 hx (by omega) (by omega),
                    ite_eq_left (by omega : x ≤ d - 1), ite_eq_right (by omega : ¬ (x ≤ 0))]
                  omega
          unfold ValidClassQuad; omega
    · -- `L ≤ y < d`
      have hy0 : 0 < y := by omega
      have hH := zeroCutRow_valid hL hL2 hx
      have hH_eq : ∀ u, untwistedHorizClass L u y = zeroCutRow u := by
        intro u; unfold untwistedHorizClass; rw [ite_eq_right hyL]
      rw [ite_eq_left hy0, hH_eq, hH_eq]
      by_cases hx0 : x = 0
      · subst hx0
        rcases hH.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        by_cases hyEqL : y = L
        · subst y
          have hv1 : untwistedVertClass L d 0 (L - 1) = 2 := by
            unfold untwistedVertClass
            rw [ite_eq_left ⟨by omega, by rw [show L - 1 + 1 = L by omega, Nat.mod_self]⟩]
          have hv2 : untwistedVertClass L d 0 L = 0 := by
            unfold untwistedVertClass
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hy1geL : L ≤ y - 1 := by omega
          by_cases hp : (y - L) % 2 = 1
          · have hv1 : untwistedVertClass L d 0 (y - 1) = 0 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            have hv2 : untwistedVertClass L d 0 y = 2 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, hp, rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : untwistedVertClass L d 0 (y - 1) = 2 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hy1geL, by omega, rfl⟩]
            have hv2 : untwistedVertClass L d 0 y = 0 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hx1 : x = 1
        · subst hx1
          rcases hH.2.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          by_cases hyEqL : y = L
          · subst y
            have hv1 : untwistedVertClass L d 1 (L - 1) = 1 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by rw [show L - 1 + 1 = L by omega, Nat.mod_self]; omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left ⟨by omega, by omega⟩]
              omega
            have hv2 : untwistedVertClass L d 1 L = 2 := by
              unfold untwistedVertClass
              rw [ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by simp, rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hy1geL : L ≤ y - 1 := by omega
            by_cases hp : (y - L) % 2 = 0
            · have hv1 : untwistedVertClass L d 1 (y - 1) = 1 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left rfl, ite_eq_right (by omega)]
              have hv2 : untwistedVertClass L d 1 y = 2 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, hp, rfl⟩]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · have hv1 : untwistedVertClass L d 1 (y - 1) = 2 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by omega), ite_eq_left ⟨hy1geL, by omega, rfl⟩]
              have hv2 : untwistedVertClass L d 1 y = 1 := by
                unfold untwistedVertClass
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left rfl, ite_eq_right (by omega)]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hxge2 : 2 ≤ x := by omega
          rcases hH.2.2 hxge2 with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have hnot1 : ¬ (y - 1 < L ∧ x = (y - 1 + 1) % L) := by
            rintro ⟨h1, heq⟩
            have hyeq : y = L := by omega
            subst y
            rw [show L - 1 + 1 = L by omega, Nat.mod_self] at heq
            omega
          have hv1 : untwistedVertClass L d x (y - 1) = (y - 1 - x) % 2 := by
            rw [untwistedVertClass_of_ge_two hLd hxge2 hx (by omega) hnot1, ite_eq_left (by omega)]
          have hv2 : untwistedVertClass L d x y = (y - x) % 2 := by
            rw [untwistedVertClass_of_ge_two hLd hxge2 hx hy (by omega), ite_eq_left (by omega)]
          rw [hv1, hv2]
          unfold ValidClassQuad; omega

/-! ### Coprime twist (`L ≥ 7, 2 ≤ s < L / 2, Nat.Coprime s L`) -/

/-! #### General `a`-shift coprime colouring -/

private def coprimeShiftHorizClass (L d s a x y : ℕ) : ℕ :=
  if y = 0 then twoCutRow (((a + 1) * s) % L) 0 x
  else if y < d - 1 then zeroCutRow x
  else cyclicRow L ((a * s) % L) (1 + a) x

private def coprimeShiftKVal (L s t a k y : ℕ) : ℕ :=
  let r0 := ((a + 1) * s) % L
  if 1 ≤ k ∧ k ≤ a then (k - 1 + y) % 2
  else if a + 1 ≤ k ∧ k ≤ t - 1 then (r0 + (k - (a + 1)) + y) % 2
  else if t + 1 ≤ k ∧ k ≤ t + a then (1 + (k - (t + 1)) + y) % 2
  else (k - (t + a + 1) + y) % 2

private def coprimeShiftVertClass (L d s t a x y : ℕ) : ℕ :=
  let xm := (a * s) % L
  if y = d - 1 ∧ (x = xm ∨ x = xm + 1) then 2
  else if y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1) then 2
  else if x = 0 then (if y < d - 1 then 0 else 1)
  else if x = 1 then (if y < d - 1 then 1 else 0)
  else coprimeShiftKVal L s t a ((t * x) % L) y

private lemma coprimeShiftKVal_lt_two (L s t a k y : ℕ) :
    coprimeShiftKVal L s t a k y < 2 := by
  unfold coprimeShiftKVal; dsimp only; split_ifs <;> omega

private lemma coprimeShiftKVal_step_y (L s t a k y : ℕ) (hy : 0 < y) :
    coprimeShiftKVal L s t a k (y - 1) ≠ coprimeShiftKVal L s t a k y := by
  unfold coprimeShiftKVal; dsimp only; split_ifs <;> omega

private lemma coprimeShift_valid_row0_generic {L d s t a x : ℕ}
    (hL : 7 ≤ L) (hd : 3 ≤ d) (hd2 : d % 2 = 1)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L)
    (ht2 : 2 ≤ t) (_htL : t ≤ L - 2) (hst : (s * t) % L = 1)
    (ha_lt : a + 2 ≤ t) (hta_lt : t + a + 1 < L)
    (hxm : a = 0 ∨ (2 ≤ (a * s) % L ∧ (a * s) % L ≤ L - 2))
    (hr0_lo : 2 ≤ ((a + 1) * s) % L) (hr0_hi : ((a + 1) * s) % L ≤ L - 2)
    (hx : x < L)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxr0 : x ≠ ((a + 1) * s) % L) (hxr1 : x ≠ ((a + 1) * s) % L + 1) :
    coprimeShiftVertClass L d s t a ((x + (L - s)) % L) (d - 1) < 2 ∧
    coprimeShiftVertClass L d s t a x 0 < 2 ∧
    coprimeShiftVertClass L d s t a ((x + (L - s)) % L) (d - 1) ≠
      coprimeShiftVertClass L d s t a x 0 := by
  set xm := (a * s) % L with hxm_def
  set r0 := ((a + 1) * s) % L with hr0_def
  have hxm_lt : xm + 1 < L := by
    rcases hxm with rfl | ⟨_, hhi⟩
    · simp only [zero_mul, Nat.zero_mod] at hxm_def; omega
    · omega
  have htxm : (t * xm) % L = a := inv_mul_cancel_mod hst (by omega)
  have htxm1 : (t * (xm + 1)) % L = t + a := by
    have h := mul_add_one_mod (m := L) (a := a) hst
    rw [← hxm_def, Nat.mod_eq_of_lt hxm_lt, Nat.mod_eq_of_lt (by omega : t + a < L)] at h
    exact h
  have htr0 : (t * r0) % L = a + 1 := inv_mul_cancel_mod hst (by omega)
  have htr01 : (t * (r0 + 1)) % L = t + a + 1 := by
    have h := mul_add_one_mod (m := L) (a := a + 1) hst
    rw [← hr0_def, Nat.mod_eq_of_lt (by omega : r0 + 1 < L),
      show t + (a + 1) = t + a + 1 by omega, Nat.mod_eq_of_lt hta_lt] at h
    exact h
  have ht0 : (t * 0) % L = 0 := by simp
  have ht1 : (t * 1) % L = t := by rw [mul_one, Nat.mod_eq_of_lt (by omega)]
  have hkeq : ∀ u < L, ∀ k < L, (t * u) % L = k ↔ u = (k * s) % L :=
    fun u hu k hk => mul_mod_eq_iff hst hu hk
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = xm ∨ u = xm + 1)) →
      coprimeShiftVertClass L d s t a u y = coprimeShiftKVal L s t a ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeShiftVertClass; dsimp only
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  set x' := (x + (L - s)) % L
  have hx'_lt : x' < L := Nat.mod_lt _ (by omega)
  set k := (t * x) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  have hk'_eq : (t * x') % L = if k = 0 then L - 1 else k - 1 :=
    mul_sub_twist_mod (by omega) (by omega) hst
  have hk_ne0 : k ≠ 0 := by
    intro h; exact hx0 (by simpa using (hkeq x hx 0 (by omega)).mp h)
  have hk_net : k ≠ t := by
    intro h
    have h1 := (hkeq x hx t (by omega)).mp h
    have h2 := (hkeq 1 (by omega) t (by omega)).mp ht1
    exact hx1 (h1.trans h2.symm)
  have hk_nea1 : k ≠ a + 1 := by
    intro h
    have h1 := (hkeq x hx (a + 1) (by omega)).mp h
    have h2 := (hkeq r0 (by omega) (a + 1) (by omega)).mp htr0
    exact hxr0 (h1.trans h2.symm)
  have hk_neta1 : k ≠ t + a + 1 := by
    intro h
    have h1 := (hkeq x hx (t + a + 1) (by omega)).mp h
    have h2 := (hkeq (r0 + 1) (by omega) (t + a + 1) (by omega)).mp htr01
    exact hxr1 (h1.trans h2.symm)
  have hk'val : (t * x') % L = k - 1 := by rw [hk'_eq, ite_eq_right hk_ne0]
  have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = xm ∨ x' = xm + 1)) := by
    rintro ⟨_, h | h⟩
    · rw [h, htxm] at hk'val; omega
    · rw [h, htxm1] at hk'val; omega
  have hv2 : coprimeShiftVertClass L d s t a x 0 = coprimeShiftKVal L s t a k 0 :=
    hV_ge2 x 0 (by omega) (fun h => by have := h.1; omega)
  rw [hv2]
  by_cases hk1 : k = 1
  · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hk_nea1 (by omega)
    have hx'0 : x' = 0 := by
      have h0 : (t * x') % L = 0 := by rw [hk'val, hk1]
      simpa using (hkeq x' hx'_lt 0 (by omega)).mp h0
    have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = 1 := by
      rw [hx'0]
      unfold coprimeShiftVertClass; dsimp only
      rw [ite_eq_right (fun ⟨_, h1⟩ => by rcases h1 with h1 | h1 <;> omega),
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_left rfl, ite_eq_right (by omega)]
    have hkv : coprimeShiftKVal L s t a k 0 = 0 := by
      rw [hk1]; unfold coprimeShiftKVal; dsimp only
      rw [ite_eq_left ⟨le_rfl, ha_pos⟩]
    rw [hv1, hkv]; omega
  · by_cases hkt1 : k = t + 1
    · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => hk_neta1 (by omega)
      have hx'1 : x' = 1 := by
        have h0 : (t * x') % L = t := by rw [hk'val, hkt1]; omega
        have h1 := (hkeq x' hx'_lt t (by omega)).mp h0
        have h2 := (hkeq 1 (by omega) t (by omega)).mp ht1
        exact h1.trans h2.symm
      have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = 0 := by
        rw [hx'1]
        unfold coprimeShiftVertClass; dsimp only
        rw [ite_eq_right (fun ⟨_, h1⟩ => by rcases h1 with h1 | h1 <;> omega),
          ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
          ite_eq_right (by omega)]
      have hkv : coprimeShiftKVal L s t a k 0 = 1 := by
        rw [hkt1]; unfold coprimeShiftKVal; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega⟩]; omega
      rw [hv1, hkv]; omega
    · have hx'ge2 : 2 ≤ x' := by
        have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
        have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
        omega
      rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
      unfold coprimeShiftKVal; dsimp only
      by_cases h1 : k ≤ a
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, h1⟩]; omega
      · by_cases h2 : k ≤ t - 1
        · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
            ite_eq_right (by omega), ite_eq_left ⟨by omega, h2⟩]; omega
        · by_cases h3 : k ≤ t + a
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, h3⟩]; omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega

private lemma coprimeShift_valid_row0 {L d s t a x : ℕ}
    (hL : 7 ≤ L) (hL2 : L % 2 = 1) (hd : 3 ≤ d) (hd2 : d % 2 = 1)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L)
    (ht2 : 2 ≤ t) (htL : t ≤ L - 2) (hst : (s * t) % L = 1)
    (ha_lt : a + 2 ≤ t) (hta_lt : t + a + 1 < L)
    (hxm : a = 0 ∨ (2 ≤ (a * s) % L ∧ (a * s) % L ≤ L - 2))
    (hr0_lo : 2 ≤ ((a + 1) * s) % L) (hr0_hi : ((a + 1) * s) % L ≤ L - 2)
    (hpar : (((a + 1) * s) % L + a) % 2 = t % 2)
    (hx : x < L) :
    ValidClassQuad
      (coprimeShiftHorizClass L d s a (if x = 0 then L - 1 else x - 1) 0)
      (coprimeShiftHorizClass L d s a x 0)
      (coprimeShiftVertClass L d s t a ((x + (L - s)) % L) (d - 1))
      (coprimeShiftVertClass L d s t a x 0) := by
  set xm := (a * s) % L with hxm_def
  set r0 := ((a + 1) * s) % L with hr0_def
  have hxm_lt : xm + 1 < L := by
    rcases hxm with rfl | ⟨_, hhi⟩
    · simp only [zero_mul, Nat.zero_mod] at hxm_def; omega
    · omega
  have htxm : (t * xm) % L = a := inv_mul_cancel_mod hst (by omega)
  have htxm1 : (t * (xm + 1)) % L = t + a := by
    have h := mul_add_one_mod (m := L) (a := a) hst
    rw [← hxm_def, Nat.mod_eq_of_lt hxm_lt, Nat.mod_eq_of_lt (by omega : t + a < L)] at h
    exact h
  have htr0 : (t * r0) % L = a + 1 := inv_mul_cancel_mod hst (by omega)
  have htr01 : (t * (r0 + 1)) % L = t + a + 1 := by
    have h := mul_add_one_mod (m := L) (a := a + 1) hst
    rw [← hr0_def, Nat.mod_eq_of_lt (by omega : r0 + 1 < L),
      show t + (a + 1) = t + a + 1 by omega, Nat.mod_eq_of_lt hta_lt] at h
    exact h
  have ht0 : (t * 0) % L = 0 := by simp
  have ht1 : (t * 1) % L = t := by rw [mul_one, Nat.mod_eq_of_lt (by omega)]
  have hkeq : ∀ u < L, ∀ k < L, (t * u) % L = k ↔ u = (k * s) % L :=
    fun u hu k hk => mul_mod_eq_iff hst hu hk
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = xm ∨ u = xm + 1)) →
      coprimeShiftVertClass L d s t a u y = coprimeShiftKVal L s t a ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeShiftVertClass; dsimp only
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  set x' := (x + (L - s)) % L
  have hx'_lt : x' < L := Nat.mod_lt _ (by omega)
  set k := (t * x) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  have hk'_eq : (t * x') % L = if k = 0 then L - 1 else k - 1 :=
    mul_sub_twist_mod (by omega) (by omega) hst
  have hH := twoCutRow_valid (L := L) (x := x) (r0 := r0) (c1 := 0)
    (by omega) hL2 hx hr0_lo hr0_hi
  have hH_eq : ∀ u, coprimeShiftHorizClass L d s a u 0 = twoCutRow r0 0 u := by
    intro u; unfold coprimeShiftHorizClass; rw [ite_eq_left rfl]
  rw [hH_eq, hH_eq]
  by_cases hx0 : x = 0
  · subst hx0
    rcases hH.1 rfl with ⟨hh1, hh2⟩
    rw [hh1, hh2]
    have hk'val : (t * x') % L = L - 1 := by rw [hk'_eq, ite_eq_left ht0]
    have hx'ge2 : 2 ≤ x' := by
      have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
      have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
      omega
    have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = xm ∨ x' = xm + 1)) := by
      rintro ⟨_, h | h⟩
      · rw [h, htxm] at hk'val; omega
      · rw [h, htxm1] at hk'val; omega
    have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = (r0 + 1) % 2 := by
      rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
      unfold coprimeShiftKVal; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hv2 : coprimeShiftVertClass L d s t a 0 0 = 2 := by
      unfold coprimeShiftVertClass; dsimp only
      rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
    rw [hv1, hv2]; unfold ValidClassQuad; omega
  · by_cases hx1 : x = 1
    · subst hx1
      rcases hH.2.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      have hkt1 : k = t := ht1
      have hk'val : (t * x') % L = t - 1 := by rw [hk'_eq, ite_eq_right (by omega), hkt1]
      have hx'ge2 : 2 ≤ x' := by
        have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
        have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
        omega
      have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = xm ∨ x' = xm + 1)) := by
        rintro ⟨_, h | h⟩
        · rw [h, htxm] at hk'val; omega
        · rw [h, htxm1] at hk'val; omega
      have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = 0 := by
        rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
        unfold coprimeShiftKVal; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl⟩]; omega
      have hv2 : coprimeShiftVertClass L d s t a 1 0 = 2 := by
        unfold coprimeShiftVertClass; dsimp only
        rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
      rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hxr0 : x = r0
      · subst hxr0
        rcases hH.2.2.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        have hkr0 : k = a + 1 := htr0
        have hk'val : (t * x') % L = a := by rw [hk'_eq, ite_eq_right (by omega), hkr0]; omega
        have hx'eq : x' = xm := (hkeq x' hx'_lt a (by omega)).mp hk'val
        have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = 2 := by
          unfold coprimeShiftVertClass; dsimp only; rw [ite_eq_left ⟨rfl, Or.inl hx'eq⟩]
        have hv2 : coprimeShiftVertClass L d s t a r0 0 = r0 % 2 := by
          rw [hV_ge2 r0 0 hr0_lo (fun h => by have := h.1; omega), htr0]
          unfold coprimeShiftKVal; dsimp only
          rw [ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega⟩]; omega
        rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hxr1 : x = r0 + 1
        · subst hxr1
          rcases hH.2.2.2.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hkr1 : k = t + a + 1 := htr01
          have hk'val : (t * x') % L = t + a := by rw [hk'_eq, ite_eq_right (by omega), hkr1]; omega
          have hx'eq : x' = xm + 1 := by
            have h1 := (hkeq x' hx'_lt (t + a) (by omega)).mp hk'val
            have h2 := (hkeq (xm + 1) hxm_lt (t + a) (by omega)).mp htxm1
            exact h1.trans h2.symm
          have hv1 : coprimeShiftVertClass L d s t a x' (d - 1) = 2 := by
            unfold coprimeShiftVertClass; dsimp only; rw [ite_eq_left ⟨rfl, Or.inr hx'eq⟩]
          have hv2 : coprimeShiftVertClass L d s t a (r0 + 1) 0 = 0 := by
            rw [hV_ge2 (r0 + 1) 0 (by omega) (fun h => by have := h.1; omega), htr01]
            unfold coprimeShiftKVal; dsimp only
            rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · rcases hH.2.2.2.2 hx0 hx1 hxr0 hxr1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have ⟨hv1_lt, hv2_lt, hv_ne⟩ := coprimeShift_valid_row0_generic hL hd hd2 hs2 h2s
            ht2 htL hst ha_lt hta_lt hxm hr0_lo hr0_hi hx hx0 hx1 hxr0 hxr1
          dsimp only [x']
          unfold ValidClassQuad; omega

private theorem twistedTorus_coprimeShift_has3Ecd {L d s t a : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 7 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L)
    (ht2 : 2 ≤ t) (htL : t ≤ L - 2) (hst : (s * t) % L = 1)
    (ha_lt : a + 2 ≤ t) (hta_lt : t + a + 1 < L)
    (hxm : a = 0 ∨ (2 ≤ (a * s) % L ∧ (a * s) % L ≤ L - 2))
    (hr0_lo : 2 ≤ ((a + 1) * s) % L) (hr0_hi : ((a + 1) * s) % L ≤ L - 2)
    (hpar : (((a + 1) * s) % L + a) % 2 = t % 2) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  set xm := (a * s) % L with hxm_def
  have hxm_lt : xm + 1 < L := by
    rcases hxm with rfl | ⟨_, hhi⟩
    · simp only [zero_mul, Nat.zero_mod] at hxm_def; omega
    · omega
  have hxm_zero_iff : xm = 0 ↔ a = 0 := by
    constructor
    · intro hz
      rcases hxm with ha0 | ⟨hlo, _⟩
      · exact ha0
      · omega
    · rintro rfl; simp [hxm_def]
  have htxm : (t * xm) % L = a := inv_mul_cancel_mod hst (by omega)
  have htxm1 : (t * (xm + 1)) % L = t + a := by
    have h := mul_add_one_mod (m := L) (a := a) hst
    rw [← hxm_def, Nat.mod_eq_of_lt hxm_lt, Nat.mod_eq_of_lt (by omega : t + a < L)] at h
    exact h
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = xm ∨ u = xm + 1)) →
      coprimeShiftVertClass L d s t a u y = coprimeShiftKVal L s t a ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeShiftVertClass; dsimp only
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine has3Ecd_twistedTorus_of_classes (by omega) hd (by omega)
    (coprimeShiftHorizClass L d s a) (coprimeShiftVertClass L d s t a) ?_ ?_ ?_
  · intro x _ y _
    unfold coprimeShiftHorizClass
    by_cases hy0 : y = 0
    · rw [ite_eq_left hy0]; exact twoCutRow_lt _ _ _
    · rw [ite_eq_right hy0]
      by_cases hyd : y < d - 1
      · rw [ite_eq_left hyd]; exact zeroCutRow_lt _
      · rw [ite_eq_right hyd]; exact cyclicRow_lt _ _ _ _
  · intro x _ y _
    unfold coprimeShiftVertClass; dsimp only
    by_cases h1 : y = d - 1 ∧ (x = xm ∨ x = xm + 1)
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1)
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : x = 0
        · rw [ite_eq_left h3]; split_ifs <;> omega
        · rw [ite_eq_right h3]
          by_cases h4 : x = 1
          · rw [ite_eq_left h4]; split_ifs <;> omega
          · rw [ite_eq_right h4]; have := coprimeShiftKVal_lt_two L s t a ((t * x) % L) y; omega
  · intro x hx y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℕ)))]
      exact coprimeShift_valid_row0 hL hL2 hd hd2 hs2 h2s ht2 htL hst ha_lt hta_lt
        hxm hr0_lo hr0_hi hpar hx
    · -- `0 < y < d`
      rw [ite_eq_left (by omega : 0 < y)]
      by_cases hyd : y < d - 1
      · -- Interior rows `1 ≤ y ≤ d - 2`
        have hH := zeroCutRow_valid (L := L) (x := x) (by omega) hL2 hx
        have hH_eq : ∀ u, coprimeShiftHorizClass L d s a u y = zeroCutRow u := by
          intro u; unfold coprimeShiftHorizClass; rw [ite_eq_right hy0, ite_eq_left hyd]
        rw [hH_eq, hH_eq]
        by_cases hx0 : x = 0
        · subst hx0
          rcases hH.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          by_cases hp : y % 2 = 0
          · have hv1 : coprimeShiftVertClass L d s t a 0 (y - 1) = 0 := by
              unfold coprimeShiftVertClass; dsimp only
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left (by omega)]
            have hv2 : coprimeShiftVertClass L d s t a 0 y = 2 := by
              unfold coprimeShiftVertClass; dsimp only
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inl rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : coprimeShiftVertClass L d s t a 0 (y - 1) = 2 := by
              unfold coprimeShiftVertClass; dsimp only
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
            have hv2 : coprimeShiftVertClass L d s t a 0 y = 0 := by
              unfold coprimeShiftVertClass; dsimp only
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left hyd]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hx1 : x = 1
          · subst hx1
            rcases hH.2.1 rfl with ⟨hh1, hh2⟩
            rw [hh1, hh2]
            by_cases hp : y % 2 = 0
            · have hv1 : coprimeShiftVertClass L d s t a 1 (y - 1) = 1 := by
                unfold coprimeShiftVertClass; dsimp only
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
              have hv2 : coprimeShiftVertClass L d s t a 1 y = 2 := by
                unfold coprimeShiftVertClass; dsimp only
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inr rfl⟩]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · have hv1 : coprimeShiftVertClass L d s t a 1 (y - 1) = 2 := by
                unfold coprimeShiftVertClass; dsimp only
                rw [ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
              have hv2 : coprimeShiftVertClass L d s t a 1 y = 1 := by
                unfold coprimeShiftVertClass; dsimp only
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hyd]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
          · rcases hH.2.2 (by omega) with ⟨hh1_lt, hh2_lt, hh_ne⟩
            rw [hV_ge2 x (y - 1) (by omega) (fun h => by have := h.1; omega),
              hV_ge2 x y (by omega) (fun h => by have := h.1; omega)]
            have hv1 := coprimeShiftKVal_lt_two L s t a ((t * x) % L) (y - 1)
            have hv2 := coprimeShiftKVal_lt_two L s t a ((t * x) % L) y
            have hvne := coprimeShiftKVal_step_y L s t a ((t * x) % L) y (by omega)
            unfold ValidClassQuad; omega
      · -- Top row `y = d - 1`
        have hyeq : y = d - 1 := by omega
        subst y
        have hH := cyclicRow_valid (L := L) (x := x) (x0 := xm) (c0 := 1 + a)
          (by omega) hL2 hx hxm_lt
        have hH_eq : ∀ u, coprimeShiftHorizClass L d s a u (d - 1) =
            cyclicRow L xm (1 + a) u := by
          intro u; unfold coprimeShiftHorizClass
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hH_eq, hH_eq]
        by_cases hxxm : x = xm
        · subst hxxm
          rcases hH.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hv2 : coprimeShiftVertClass L d s t a xm (d - 1) = 2 := by
            unfold coprimeShiftVertClass; dsimp only; rw [ite_eq_left ⟨rfl, Or.inl rfl⟩]
          have hv1 : coprimeShiftVertClass L d s t a xm (d - 1 - 1) = (1 + a + 1) % 2 := by
            rcases hxm with ha0 | ⟨hlo, _⟩
            · have hxm0 : xm = 0 := hxm_zero_iff.mpr ha0
              rw [hxm0]
              unfold coprimeShiftVertClass; dsimp only
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left (by omega)]
              omega
            · have ha_pos : 1 ≤ a := by
                by_contra h0; exact absurd (hxm_zero_iff.mpr (by omega)) (by omega)
              rw [hV_ge2 xm (d - 1 - 1) hlo (fun h => by have := h.1; omega), htxm]
              unfold coprimeShiftKVal; dsimp only
              rw [ite_eq_left ⟨ha_pos, le_rfl⟩]; omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hxxm1 : x = xm + 1
          · subst hxxm1
            rcases hH.2.1 rfl with ⟨hh1, hh2⟩
            rw [hh1, hh2]
            have hv2 : coprimeShiftVertClass L d s t a (xm + 1) (d - 1) = 2 := by
              unfold coprimeShiftVertClass; dsimp only; rw [ite_eq_left ⟨rfl, Or.inr rfl⟩]
            have hv1 : coprimeShiftVertClass L d s t a (xm + 1) (d - 1 - 1) = (1 + a) % 2 := by
              rcases hxm with ha0 | ⟨hlo, _⟩
              · have hxm0 : xm = 0 := hxm_zero_iff.mpr ha0
                rw [hxm0]
                unfold coprimeShiftVertClass; dsimp only
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
                omega
              · have ha_pos : 1 ≤ a := by
                  by_contra h0; exact absurd (hxm_zero_iff.mpr (by omega)) (by omega)
                rw [hV_ge2 (xm + 1) (d - 1 - 1) (by omega) (fun h => by have := h.1; omega), htxm1]
                unfold coprimeShiftKVal; dsimp only
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl⟩]; omega
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · rcases hH.2.2 hxxm hxxm1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
            have hv_pair :
                coprimeShiftVertClass L d s t a x (d - 1 - 1) < 2 ∧
                coprimeShiftVertClass L d s t a x (d - 1) < 2 ∧
                coprimeShiftVertClass L d s t a x (d - 1 - 1) ≠
                  coprimeShiftVertClass L d s t a x (d - 1) := by
              by_cases hx0 : x = 0
              · subst hx0
                have hv1 : coprimeShiftVertClass L d s t a 0 (d - 1 - 1) = 0 := by
                  unfold coprimeShiftVertClass; dsimp only
                  rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                    ite_eq_left (by omega)]
                have hv2 : coprimeShiftVertClass L d s t a 0 (d - 1) = 1 := by
                  unfold coprimeShiftVertClass; dsimp only
                  rw [ite_eq_right (fun ⟨_, h1⟩ => by rcases h1 with h1 | h1; exact hxxm h1; exact hxxm1 h1),
                    ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
                rw [hv1, hv2]; omega
              · by_cases hx1 : x = 1
                · subst hx1
                  have hv1 : coprimeShiftVertClass L d s t a 1 (d - 1 - 1) = 1 := by
                    unfold coprimeShiftVertClass; dsimp only
                    rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                      ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
                  have hv2 : coprimeShiftVertClass L d s t a 1 (d - 1) = 0 := by
                    unfold coprimeShiftVertClass; dsimp only
                    rw [ite_eq_right (fun ⟨_, h1⟩ => by rcases h1 with h1 | h1; exact hxxm h1; exact hxxm1 h1),
                      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
                  rw [hv1, hv2]; omega
                · rw [hV_ge2 x (d - 1 - 1) (by omega) (fun h => by have := h.1; omega),
                    hV_ge2 x (d - 1) (by omega)
                      (fun ⟨_, h1⟩ => by rcases h1 with h1 | h1; exact hxxm h1; exact hxxm1 h1)]
                  exact ⟨coprimeShiftKVal_lt_two _ _ _ _ _ _,
                    coprimeShiftKVal_lt_two _ _ _ _ _ _,
                    coprimeShiftKVal_step_y _ _ _ _ _ _ (by omega)⟩
            unfold ValidClassQuad; omega

/-! #### Half-shift boundary coprime colouring (`s` even, `2 * s = L - 1`) -/

private def coprimeHalfShiftHorizClass (L d s x y : ℕ) : ℕ :=
  if y = 0 then twoCutRow (s - 1) 1 x
  else if y < d - 1 then zeroCutRow x
  else if x = L - 1 then 2 else x % 2

private def coprimeHalfShiftKVal (L k y : ℕ) : ℕ :=
  if k = 1 ∨ k = 2 then (1 + (k - 1) + y) % 2
  else if 3 ≤ k ∧ k ≤ L - 3 then (1 + (k - 3) + y) % 2
  else (1 + y) % 2

private def coprimeHalfShiftVertClass (L d x y : ℕ) : ℕ :=
  if y = d - 1 ∧ (x = L - 1 ∨ x = 0) then 2
  else if y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1) then 2
  else if x = 0 then 0
  else if x = 1 then (if y < d - 1 then 1 else 0)
  else coprimeHalfShiftKVal L (((L - 2) * x) % L) y

private lemma coprimeHalfShiftKVal_lt_two (L k y : ℕ) :
    coprimeHalfShiftKVal L k y < 2 := by
  unfold coprimeHalfShiftKVal; split_ifs <;> omega

private lemma coprimeHalfShiftKVal_step_y (L k y : ℕ) (hy : 0 < y) :
    coprimeHalfShiftKVal L k (y - 1) ≠ coprimeHalfShiftKVal L k y := by
  unfold coprimeHalfShiftKVal; split_ifs <;> omega

private lemma coprimeHalfShift_valid_row0 {L d s x : ℕ}
    (hL : 7 ≤ L) (hL2 : L % 2 = 1) (hd : 3 ≤ d) (hd2 : d % 2 = 1)
    (hs_even : s % 2 = 0) (h2s : 2 * s = L - 1) (hx : x < L) :
    ValidClassQuad
      (coprimeHalfShiftHorizClass L d s (if x = 0 then L - 1 else x - 1) 0)
      (coprimeHalfShiftHorizClass L d s x 0)
      (coprimeHalfShiftVertClass L d ((x + (L - s)) % L) (d - 1))
      (coprimeHalfShiftVertClass L d x 0) := by
  have hs4 : 4 ≤ s := by omega
  have hL9 : 9 ≤ L := by omega
  set t := L - 2
  have hst : (s * t) % L = 1 := by
    have h1 : s * (L - 2) = (s - 1) * L + 1 := by
      have : s * (L - 2) + 2 * s = s * L := by
        calc s * (L - 2) + 2 * s = s * ((L - 2) + 2) := by ring
          _ = s * L := by rw [Nat.sub_add_cancel (by omega)]
      have hsub : (s - 1) * L + L = s * L := by
        calc (s - 1) * L + L = ((s - 1) + 1) * L := by ring
          _ = s * L := by rw [Nat.sub_add_cancel (by omega)]
      omega
    change (s * (L - 2)) % L = 1
    rw [h1, mul_comm (s - 1) L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have ht0 : (t * 0) % L = 0 := by simp
  have ht1 : (t * 1) % L = L - 2 := by rw [mul_one, Nat.mod_eq_of_lt (by omega)]
  have hts : (t * s) % L = 1 := by rw [mul_comm]; exact hst
  have htL1 : (t * (L - 1)) % L = 2 := by
    set m := L - 3
    have hmL : L = m + 3 := by omega
    have hmt : t = m + 1 := by omega
    have hm1 : L - 1 = m + 2 := by omega
    have h1 : t * (L - 1) = m * L + 2 := by rw [hmt, hm1, hmL]; ring
    rw [h1, mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have htr0 : (t * (s - 1)) % L = 3 := by
    set k := s - 2
    have hks : s - 1 = k + 1 := by omega
    have hkL : L = 2 * k + 5 := by omega
    have hkt : t = 2 * k + 3 := by omega
    have h1 : t * (s - 1) = k * L + 3 := by rw [hkt, hks, hkL]; ring
    rw [h1, mul_comm k L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hkeq : ∀ u < L, ∀ k < L, (t * u) % L = k ↔ u = (k * s) % L :=
    fun u hu k hk => mul_mod_eq_iff hst hu hk
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = L - 1 ∨ u = 0)) →
      coprimeHalfShiftVertClass L d u y = coprimeHalfShiftKVal L ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeHalfShiftVertClass
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  set x' := (x + (L - s)) % L
  have hx'_lt : x' < L := Nat.mod_lt _ (by omega)
  set k := (t * x) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  have hk'_eq : (t * x') % L = if k = 0 then L - 1 else k - 1 :=
    mul_sub_twist_mod (by omega) (by omega) hst
  have hH := twoCutRow_valid (L := L) (x := x) (r0 := s - 1) (c1 := 1)
    (by omega) hL2 hx (by omega) (by omega)
  have hH_eq : ∀ u, coprimeHalfShiftHorizClass L d s u 0 = twoCutRow (s - 1) 1 u := by
    intro u; unfold coprimeHalfShiftHorizClass; rw [ite_eq_left rfl]
  rw [hH_eq, hH_eq]
  by_cases hx0 : x = 0
  · subst hx0
    rcases hH.1 rfl with ⟨hh1, hh2⟩
    rw [hh1, hh2]
    have hk'val : (t * x') % L = L - 1 := by rw [hk'_eq, ite_eq_left ht0]
    have hx'ge2 : 2 ≤ x' := by
      have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
      have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
      omega
    have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = L - 1 ∨ x' = 0)) := by
      rintro ⟨_, h | h⟩
      · rw [h, htL1] at hk'val; omega
      · rw [h, ht0] at hk'val; omega
    have hv1 : coprimeHalfShiftVertClass L d x' (d - 1) = 1 := by
      rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
      unfold coprimeHalfShiftKVal
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hv2 : coprimeHalfShiftVertClass L d 0 0 = 2 := by
      unfold coprimeHalfShiftVertClass
      rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
    rw [hv1, hv2]; unfold ValidClassQuad; omega
  · by_cases hx1 : x = 1
    · subst hx1
      rcases hH.2.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      have hkt1 : k = L - 2 := ht1
      have hk'val : (t * x') % L = L - 3 := by rw [hk'_eq, ite_eq_right (by omega), hkt1]; omega
      have hx'ge2 : 2 ≤ x' := by
        have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
        have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
        omega
      have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = L - 1 ∨ x' = 0)) := by
        rintro ⟨_, h | h⟩
        · rw [h, htL1] at hk'val; omega
        · rw [h, ht0] at hk'val; omega
      have hv1 : coprimeHalfShiftVertClass L d x' (d - 1) = 0 := by
        rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
        unfold coprimeHalfShiftKVal
        rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl⟩]; omega
      have hv2 : coprimeHalfShiftVertClass L d 1 0 = 2 := by
        unfold coprimeHalfShiftVertClass
        rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
      rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hxr0 : x = s - 1
      · subst hxr0
        rcases hH.2.2.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        have hkr0 : k = 3 := htr0
        have hk'val : (t * x') % L = 2 := by rw [hk'_eq, ite_eq_right (by omega), hkr0]
        have hx'eq : x' = L - 1 := by
          have h1 := (hkeq x' hx'_lt 2 (by omega)).mp hk'val
          have h2 := (hkeq (L - 1) (by omega) 2 (by omega)).mp htL1
          exact h1.trans h2.symm
        have hv1 : coprimeHalfShiftVertClass L d x' (d - 1) = 2 := by
          unfold coprimeHalfShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inl hx'eq⟩]
        have hv2 : coprimeHalfShiftVertClass L d (s - 1) 0 = 1 := by
          rw [hV_ge2 (s - 1) 0 (by omega) (fun h => by have := h.1; omega), htr0]
          unfold coprimeHalfShiftKVal
          rw [ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega⟩]
        rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hxr1 : x = s - 1 + 1
        · subst hxr1
          rcases hH.2.2.2.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hxs : s - 1 + 1 = s := by omega
          have hks : k = 1 := by
            change (t * (s - 1 + 1)) % L = 1; rw [hxs]; exact hts
          have hk'val : (t * x') % L = 0 := by rw [hk'_eq, ite_eq_right (by omega), hks]
          have hx'0 : x' = 0 := by simpa using (hkeq x' hx'_lt 0 (by omega)).mp hk'val
          have hv1 : coprimeHalfShiftVertClass L d x' (d - 1) = 2 := by
            unfold coprimeHalfShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inr hx'0⟩]
          have hv2 : coprimeHalfShiftVertClass L d (s - 1 + 1) 0 = 1 := by
            rw [hV_ge2 (s - 1 + 1) 0 (by omega) (fun h => by have := h.1; omega)]
            change coprimeHalfShiftKVal L k 0 = 1
            rw [hks]; unfold coprimeHalfShiftKVal; rw [ite_eq_left (Or.inl rfl)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · rcases hH.2.2.2.2 hx0 hx1 hxr0 hxr1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have hk_ne0 : k ≠ 0 := by
            intro h; exact hx0 (by simpa using (hkeq x hx 0 (by omega)).mp h)
          have hk_ne1 : k ≠ 1 := by
            intro h
            have h1 := (hkeq x hx 1 (by omega)).mp h
            have h2 := (hkeq s (by omega) 1 (by omega)).mp hts
            exact hxr1 (by omega)
          have hk_ne3 : k ≠ 3 := by
            intro h
            have h1 := (hkeq x hx 3 (by omega)).mp h
            have h2 := (hkeq (s - 1) (by omega) 3 (by omega)).mp htr0
            exact hxr0 (h1.trans h2.symm)
          have hk_neL2 : k ≠ L - 2 := by
            intro h
            have h1 := (hkeq x hx (L - 2) (by omega)).mp h
            have h2 := (hkeq 1 (by omega) (L - 2) (by omega)).mp ht1
            exact hx1 (h1.trans h2.symm)
          have hk'val : (t * x') % L = k - 1 := by rw [hk'_eq, ite_eq_right hk_ne0]
          have hv2 : coprimeHalfShiftVertClass L d x 0 = coprimeHalfShiftKVal L k 0 :=
            hV_ge2 x 0 (by omega) (fun h => by have := h.1; omega)
          have hv_pair :
              coprimeHalfShiftVertClass L d x' (d - 1) < 2 ∧
              coprimeHalfShiftVertClass L d x 0 < 2 ∧
              coprimeHalfShiftVertClass L d x' (d - 1) ≠
                coprimeHalfShiftVertClass L d x 0 := by
            rw [hv2]
            by_cases hkL1 : k = L - 1
            · have hx'1 : x' = 1 := by
                have h0 : (t * x') % L = L - 2 := by rw [hk'val, hkL1]; omega
                have h1 := (hkeq x' hx'_lt (L - 2) (by omega)).mp h0
                have h2 := (hkeq 1 (by omega) (L - 2) (by omega)).mp ht1
                exact h1.trans h2.symm
              have hv1 : coprimeHalfShiftVertClass L d x' (d - 1) = 0 := by
                rw [hx'1]; unfold coprimeHalfShiftVertClass
                rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
              have hkv : coprimeHalfShiftKVal L k 0 = 1 := by
                rw [hkL1]; unfold coprimeHalfShiftKVal
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [hv1, hkv]; omega
            · have hx'ge2 : 2 ≤ x' := by
                have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
                have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
                omega
              have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = L - 1 ∨ x' = 0)) := by
                rintro ⟨_, h | h⟩
                · rw [h, htL1] at hk'val; omega
                · rw [h, ht0] at hk'val; omega
              rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
              unfold coprimeHalfShiftKVal
              by_cases hk2 : k = 2
              · rw [hk2, show (2 : ℕ) - 1 = 1 by rfl, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
                omega
              · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
                  ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
                omega
          unfold ValidClassQuad; omega

private theorem twistedTorus_coprimeHalfShift_has3Ecd {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 7 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs_even : s % 2 = 0) (h2s : 2 * s = L - 1) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  have hs4 : 4 ≤ s := by omega
  have hL9 : 9 ≤ L := by omega
  set t := L - 2
  have htL1 : (t * (L - 1)) % L = 2 := by
    set m := L - 3
    have hmL : L = m + 3 := by omega
    have hmt : t = m + 1 := by omega
    have hm1 : L - 1 = m + 2 := by omega
    have h1 : t * (L - 1) = m * L + 2 := by rw [hmt, hm1, hmL]; ring
    rw [h1, mul_comm m L, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = L - 1 ∨ u = 0)) →
      coprimeHalfShiftVertClass L d u y = coprimeHalfShiftKVal L ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeHalfShiftVertClass
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine has3Ecd_twistedTorus_of_classes (by omega) hd (by omega)
    (coprimeHalfShiftHorizClass L d s) (coprimeHalfShiftVertClass L d) ?_ ?_ ?_
  · intro x _ y _
    unfold coprimeHalfShiftHorizClass
    by_cases hy0 : y = 0
    · rw [ite_eq_left hy0]; exact twoCutRow_lt _ _ _
    · rw [ite_eq_right hy0]
      by_cases hyd : y < d - 1
      · rw [ite_eq_left hyd]; exact zeroCutRow_lt _
      · rw [ite_eq_right hyd]; split_ifs <;> omega
  · intro x _ y _
    unfold coprimeHalfShiftVertClass
    by_cases h1 : y = d - 1 ∧ (x = L - 1 ∨ x = 0)
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1)
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : x = 0
        · rw [ite_eq_left h3]; omega
        · rw [ite_eq_right h3]
          by_cases h4 : x = 1
          · rw [ite_eq_left h4]; split_ifs <;> omega
          · rw [ite_eq_right h4]; unfold coprimeHalfShiftKVal; split_ifs <;> omega
  · intro x hx y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℕ)))]
      exact coprimeHalfShift_valid_row0 hL hL2 hd hd2 hs_even h2s hx
    · -- `0 < y < d`
      rw [ite_eq_left (by omega : 0 < y)]
      by_cases hyd : y < d - 1
      · have hH := zeroCutRow_valid (L := L) (x := x) (by omega) hL2 hx
        have hH_eq : ∀ u, coprimeHalfShiftHorizClass L d s u y = zeroCutRow u := by
          intro u; unfold coprimeHalfShiftHorizClass; rw [ite_eq_right hy0, ite_eq_left hyd]
        rw [hH_eq, hH_eq]
        by_cases hx0 : x = 0
        · subst hx0
          rcases hH.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          by_cases hp : y % 2 = 0
          · have hv1 : coprimeHalfShiftVertClass L d 0 (y - 1) = 0 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl]
            have hv2 : coprimeHalfShiftVertClass L d 0 y = 2 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inl rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : coprimeHalfShiftVertClass L d 0 (y - 1) = 2 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
            have hv2 : coprimeHalfShiftVertClass L d 0 y = 0 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hx1 : x = 1
          · subst hx1
            rcases hH.2.1 rfl with ⟨hh1, hh2⟩
            rw [hh1, hh2]
            by_cases hp : y % 2 = 0
            · have hv1 : coprimeHalfShiftVertClass L d 1 (y - 1) = 1 := by
                unfold coprimeHalfShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
              have hv2 : coprimeHalfShiftVertClass L d 1 y = 2 := by
                unfold coprimeHalfShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inr rfl⟩]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · have hv1 : coprimeHalfShiftVertClass L d 1 (y - 1) = 2 := by
                unfold coprimeHalfShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
              have hv2 : coprimeHalfShiftVertClass L d 1 y = 1 := by
                unfold coprimeHalfShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left hyd]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
          · rcases hH.2.2 (by omega) with ⟨hh1_lt, hh2_lt, hh_ne⟩
            rw [hV_ge2 x (y - 1) (by omega) (fun h => by have := h.1; omega),
              hV_ge2 x y (by omega) (fun h => by have := h.1; omega)]
            have hv1 := coprimeHalfShiftKVal_lt_two L ((t * x) % L) (y - 1)
            have hv2 := coprimeHalfShiftKVal_lt_two L ((t * x) % L) y
            have hvne := coprimeHalfShiftKVal_step_y L ((t * x) % L) y (by omega)
            unfold ValidClassQuad; omega
      · -- Top row `y = d - 1`
        have hyeq : y = d - 1 := by omega
        subst y
        have hH_eq : ∀ u, coprimeHalfShiftHorizClass L d s u (d - 1) =
            (if u = L - 1 then 2 else u % 2) := by
          intro u; unfold coprimeHalfShiftHorizClass; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hH_eq, hH_eq]
        by_cases hx0 : x = 0
        · subst hx0
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega : (0 : ℕ) ≠ L - 1)]
          have hv1 : coprimeHalfShiftVertClass L d 0 (d - 1 - 1) = 0 := by
            unfold coprimeHalfShiftVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl]
          have hv2 : coprimeHalfShiftVertClass L d 0 (d - 1) = 2 := by
            unfold coprimeHalfShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inr rfl⟩]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hx1 : x = 1
          · subst hx1
            rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), show (1 : ℕ) - 1 = 0 by rfl,
              ite_eq_right (by omega : (0 : ℕ) ≠ L - 1), ite_eq_right (by omega : (1 : ℕ) ≠ L - 1)]
            have hv1 : coprimeHalfShiftVertClass L d 1 (d - 1 - 1) = 1 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
            have hv2 : coprimeHalfShiftVertClass L d 1 (d - 1) = 0 := by
              unfold coprimeHalfShiftVertClass
              rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := h.1; omega),
                ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · by_cases hxL1 : x = L - 1
            · subst hxL1
              rw [ite_eq_right (by omega : L - 1 ≠ 0), ite_eq_right (by omega : L - 1 - 1 ≠ L - 1), ite_eq_left rfl]
              have hv1 : coprimeHalfShiftVertClass L d (L - 1) (d - 1 - 1) = 1 := by
                rw [hV_ge2 (L - 1) (d - 1 - 1) (by omega) (fun h => by have := h.1; omega), htL1]
                unfold coprimeHalfShiftKVal; rw [ite_eq_left (Or.inr rfl)]; omega
              have hv2 : coprimeHalfShiftVertClass L d (L - 1) (d - 1) = 2 := by
                unfold coprimeHalfShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inl rfl⟩]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · rw [ite_eq_right hx0, ite_eq_right (by omega : x - 1 ≠ L - 1), ite_eq_right hxL1]
              rw [hV_ge2 x (d - 1 - 1) (by omega) (fun h => by have := h.1; omega),
                hV_ge2 x (d - 1) (by omega) (fun h => by omega)]
              have hv1 := coprimeHalfShiftKVal_lt_two L ((t * x) % L) (d - 1 - 1)
              have hv2 := coprimeHalfShiftKVal_lt_two L ((t * x) % L) (d - 1)
              have hvne := coprimeHalfShiftKVal_step_y L ((t * x) % L) (d - 1) (by omega)
              unfold ValidClassQuad; omega

/-! #### Unit-shift boundary coprime colouring (`s` odd, `t` even, `s * t = L + 1`) -/

private def coprimeUnitShiftHorizClass (L d s x y : ℕ) : ℕ :=
  if y = 0 then twoCutRow (s + 1) 0 x
  else if y < d - 1 then zeroCutRow x
  else cyclicRow L 1 0 x

private def coprimeUnitShiftKVal (t k y : ℕ) : ℕ :=
  if 1 ≤ k ∧ k ≤ t - 1 then (k - 1 + y) % 2
  else if t + 1 ≤ k ∧ k ≤ 2 * t then (k - (t + 1) + y) % 2
  else (k - (2 * t + 1) + y) % 2

private def coprimeUnitShiftVertClass (L d t x y : ℕ) : ℕ :=
  if y = d - 1 ∧ (x = 1 ∨ x = 2) then 2
  else if y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1) then 2
  else if x = 0 then (if y < d - 1 then 0 else 1)
  else if x = 1 then 1
  else coprimeUnitShiftKVal t ((t * x) % L) y

private lemma coprimeUnitShiftKVal_lt_two (t k y : ℕ) :
    coprimeUnitShiftKVal t k y < 2 := by
  unfold coprimeUnitShiftKVal; split_ifs <;> omega

private lemma coprimeUnitShiftKVal_step_y (t k y : ℕ) (hy : 0 < y) :
    coprimeUnitShiftKVal t k (y - 1) ≠ coprimeUnitShiftKVal t k y := by
  unfold coprimeUnitShiftKVal; split_ifs <;> omega

private lemma coprimeUnitShift_valid_row0 {L d s t x : ℕ}
    (hL : 7 ≤ L) (hL2 : L % 2 = 1) (hd : 3 ≤ d) (hd2 : d % 2 = 1)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L) (hs_odd : s % 2 = 1) (ht_even : t % 2 = 0)
    (hst_eq : s * t = L + 1) (hx : x < L) :
    ValidClassQuad
      (coprimeUnitShiftHorizClass L d s (if x = 0 then L - 1 else x - 1) 0)
      (coprimeUnitShiftHorizClass L d s x 0)
      (coprimeUnitShiftVertClass L d t ((x + (L - s)) % L) (d - 1))
      (coprimeUnitShiftVertClass L d t x 0) := by
  have hs3 : 3 ≤ s := by omega
  have ht4 : 4 ≤ t := by
    by_contra hlt
    have hcases : t = 0 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> omega
  have h3t : 3 * t ≤ L + 1 := by
    calc 3 * t ≤ s * t := Nat.mul_le_mul_right t hs3
      _ = L + 1 := hst_eq
  have h2t1 : 2 * t + 1 < L := by omega
  have hst : (s * t) % L = 1 := by
    rw [hst_eq, show L + 1 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have ht0 : (t * 0) % L = 0 := by simp
  have ht1 : (t * 1) % L = t := by rw [mul_one, Nat.mod_eq_of_lt (by omega)]
  have ht2 : (t * 2) % L = 2 * t := by rw [mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hts1 : (t * (s + 1)) % L = t + 1 := by
    have h1 : t * (s + 1) = (t + 1) + L := by
      have : t * s = L + 1 := by rw [mul_comm]; exact hst_eq
      rw [mul_add, mul_one, this]; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hts2 : (t * (s + 2)) % L = 2 * t + 1 := by
    have h1 : t * (s + 2) = (2 * t + 1) + L := by
      have : t * s = L + 1 := by rw [mul_comm]; exact hst_eq
      rw [mul_add, this]; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2t1]
  have hkeq : ∀ u < L, ∀ k < L, (t * u) % L = k ↔ u = (k * s) % L :=
    fun u hu k hk => mul_mod_eq_iff hst hu hk
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = 1 ∨ u = 2)) →
      coprimeUnitShiftVertClass L d t u y = coprimeUnitShiftKVal t ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeUnitShiftVertClass
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  set x' := (x + (L - s)) % L
  have hx'_lt : x' < L := Nat.mod_lt _ (by omega)
  set k := (t * x) % L
  have hk_lt : k < L := Nat.mod_lt _ (by omega)
  have hk'_eq : (t * x') % L = if k = 0 then L - 1 else k - 1 :=
    mul_sub_twist_mod (by omega) (by omega) hst
  have hH := twoCutRow_valid (L := L) (x := x) (r0 := s + 1) (c1 := 0)
    (by omega) hL2 hx (by omega) (by omega)
  have hH_eq : ∀ u, coprimeUnitShiftHorizClass L d s u 0 = twoCutRow (s + 1) 0 u := by
    intro u; unfold coprimeUnitShiftHorizClass; rw [ite_eq_left rfl]
  rw [hH_eq, hH_eq]
  by_cases hx0 : x = 0
  · subst hx0
    rcases hH.1 rfl with ⟨hh1, hh2⟩
    rw [hh1, hh2]
    have hk'val : (t * x') % L = L - 1 := by rw [hk'_eq, ite_eq_left ht0]
    have hx'ge2 : 2 ≤ x' := by
      have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
      have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
      omega
    have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = 1 ∨ x' = 2)) := by
      rintro ⟨_, h | h⟩
      · rw [h, ht1] at hk'val; omega
      · rw [h, ht2] at hk'val; omega
    have hv1 : coprimeUnitShiftVertClass L d t x' (d - 1) = 1 := by
      rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
      unfold coprimeUnitShiftKVal
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hv2 : coprimeUnitShiftVertClass L d t 0 0 = 2 := by
      unfold coprimeUnitShiftVertClass
      rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
    rw [hv1, hv2]; unfold ValidClassQuad; omega
  · by_cases hx1 : x = 1
    · subst hx1
      rcases hH.2.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      have hkt1 : k = t := ht1
      have hk'val : (t * x') % L = t - 1 := by rw [hk'_eq, ite_eq_right (by omega), hkt1]
      have hx'ge2 : 2 ≤ x' := by
        have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
        have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
        omega
      have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = 1 ∨ x' = 2)) := by
        rintro ⟨_, h | h⟩
        · rw [h, ht1] at hk'val; omega
        · rw [h, ht2] at hk'val; omega
      have hv1 : coprimeUnitShiftVertClass L d t x' (d - 1) = 0 := by
        rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
        unfold coprimeUnitShiftKVal
        rw [ite_eq_left ⟨by omega, le_rfl⟩]; omega
      have hv2 : coprimeUnitShiftVertClass L d t 1 0 = 2 := by
        unfold coprimeUnitShiftVertClass
        rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
      rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hxr0 : x = s + 1
      · subst hxr0
        rcases hH.2.2.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        have hk_s1 : k = t + 1 := hts1
        have hk'val : (t * x') % L = t := by rw [hk'_eq, ite_eq_right (by omega), hk_s1]; omega
        have hx'1 : x' = 1 := by
          have h1 := (hkeq x' hx'_lt t (by omega)).mp hk'val
          have h2 := (hkeq 1 (by omega) t (by omega)).mp ht1
          exact h1.trans h2.symm
        have hv1 : coprimeUnitShiftVertClass L d t x' (d - 1) = 2 := by
          unfold coprimeUnitShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inl hx'1⟩]
        have hv2 : coprimeUnitShiftVertClass L d t (s + 1) 0 = 0 := by
          rw [hV_ge2 (s + 1) 0 (by omega) (fun h => by have := h.1; omega), hts1]
          unfold coprimeUnitShiftKVal
          rw [ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega⟩]; omega
        rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hxr1 : x = s + 1 + 1
        · subst hxr1
          rcases hH.2.2.2.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hkval : k = 2 * t + 1 := by
            change (t * (s + 1 + 1)) % L = 2 * t + 1
            rw [show s + 1 + 1 = s + 2 by omega]; exact hts2
          have hk'val : (t * x') % L = 2 * t := by rw [hk'_eq, ite_eq_right (by omega), hkval]; omega
          have hx'2 : x' = 2 := by
            have h1 := (hkeq x' hx'_lt (2 * t) (by omega)).mp hk'val
            have h2 := (hkeq 2 (by omega) (2 * t) (by omega)).mp ht2
            exact h1.trans h2.symm
          have hv1 : coprimeUnitShiftVertClass L d t x' (d - 1) = 2 := by
            unfold coprimeUnitShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inr hx'2⟩]
          have hv2 : coprimeUnitShiftVertClass L d t (s + 1 + 1) 0 = 0 := by
            rw [hV_ge2 (s + 1 + 1) 0 (by omega) (fun h => by have := h.1; omega)]
            change coprimeUnitShiftKVal t k 0 = 0
            rw [hkval]; unfold coprimeUnitShiftKVal
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · rcases hH.2.2.2.2 hx0 hx1 hxr0 hxr1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have hk_ne0 : k ≠ 0 := by
            intro h; exact hx0 (by simpa using (hkeq x hx 0 (by omega)).mp h)
          have hk_net : k ≠ t := by
            intro h
            have h1 := (hkeq x hx t (by omega)).mp h
            have h2 := (hkeq 1 (by omega) t (by omega)).mp ht1
            exact hx1 (h1.trans h2.symm)
          have hk_net1 : k ≠ t + 1 := by
            intro h
            have h1 := (hkeq x hx (t + 1) (by omega)).mp h
            have h2 := (hkeq (s + 1) (by omega) (t + 1) (by omega)).mp hts1
            exact hxr0 (h1.trans h2.symm)
          have hk_ne2t1 : k ≠ 2 * t + 1 := by
            intro h
            have h1 := (hkeq x hx (2 * t + 1) (by omega)).mp h
            have h2 := (hkeq (s + 2) (by omega) (2 * t + 1) (by omega)).mp hts2
            exact hxr1 (by omega)
          have hk'val : (t * x') % L = k - 1 := by rw [hk'_eq, ite_eq_right hk_ne0]
          have hv2 : coprimeUnitShiftVertClass L d t x 0 = coprimeUnitShiftKVal t k 0 :=
            hV_ge2 x 0 (by omega) (fun h => by have := h.1; omega)
          have hv_pair :
              coprimeUnitShiftVertClass L d t x' (d - 1) < 2 ∧
              coprimeUnitShiftVertClass L d t x 0 < 2 ∧
              coprimeUnitShiftVertClass L d t x' (d - 1) ≠
                coprimeUnitShiftVertClass L d t x 0 := by
            rw [hv2]
            by_cases hk1 : k = 1
            · have hx'0 : x' = 0 := by
                have h0 : (t * x') % L = 0 := by rw [hk'val, hk1]
                simpa using (hkeq x' hx'_lt 0 (by omega)).mp h0
              have hv1 : coprimeUnitShiftVertClass L d t x' (d - 1) = 1 := by
                rw [hx'0]; unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left rfl, ite_eq_right (by omega)]
              have hkv : coprimeUnitShiftKVal t k 0 = 0 := by
                rw [hk1]; unfold coprimeUnitShiftKVal; rw [ite_eq_left ⟨le_rfl, by omega⟩]
              rw [hv1, hkv]; omega
            · have hx'ge2 : 2 ≤ x' := by
                have h1 : x' ≠ 0 := by intro h; rw [h, ht0] at hk'val; omega
                have h2 : x' ≠ 1 := by intro h; rw [h, ht1] at hk'val; omega
                omega
              have hx'not : ¬ (d - 1 = d - 1 ∧ (x' = 1 ∨ x' = 2)) := by
                rintro ⟨_, h | h⟩
                · rw [h, ht1] at hk'val; omega
                · rw [h, ht2] at hk'val; omega
              rw [hV_ge2 x' (d - 1) hx'ge2 hx'not, hk'val]
              unfold coprimeUnitShiftKVal
              by_cases h1 : k ≤ t - 1
              · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, h1⟩]; omega
              · by_cases h2 : k ≤ 2 * t
                · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
                    ite_eq_right (by omega), ite_eq_left ⟨by omega, h2⟩]; omega
                · rw [ite_eq_right (by omega), ite_eq_right (by omega),
                    ite_eq_right (by omega), ite_eq_right (by omega)]; omega
          unfold ValidClassQuad; omega

private theorem twistedTorus_coprimeUnitShift_has3Ecd {L d s t : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 7 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L) (hs_odd : s % 2 = 1) (ht_even : t % 2 = 0)
    (hst_eq : s * t = L + 1) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd2 : d % 2 = 1 := odd_mod_two hoddD
  have hs3 : 3 ≤ s := by omega
  have ht4 : 4 ≤ t := by
    by_contra hlt
    have hcases : t = 0 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl <;> omega
  have h3t : 3 * t ≤ L + 1 := by
    calc 3 * t ≤ s * t := Nat.mul_le_mul_right t hs3
      _ = L + 1 := hst_eq
  have h2t1 : 2 * t + 1 < L := by omega
  have ht2 : (t * 2) % L = 2 * t := by rw [mul_comm, Nat.mod_eq_of_lt (by omega)]
  have hV_ge2 : ∀ u y, 2 ≤ u → ¬ (y = d - 1 ∧ (u = 1 ∨ u = 2)) →
      coprimeUnitShiftVertClass L d t u y = coprimeUnitShiftKVal t ((t * u) % L) y := by
    intro u y hu hnot
    unfold coprimeUnitShiftVertClass
    rw [ite_eq_right hnot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine has3Ecd_twistedTorus_of_classes (by omega) hd (by omega)
    (coprimeUnitShiftHorizClass L d s) (coprimeUnitShiftVertClass L d t) ?_ ?_ ?_
  · intro x _ y _
    unfold coprimeUnitShiftHorizClass
    by_cases hy0 : y = 0
    · rw [ite_eq_left hy0]; exact twoCutRow_lt _ _ _
    · rw [ite_eq_right hy0]
      by_cases hyd : y < d - 1
      · rw [ite_eq_left hyd]; exact zeroCutRow_lt _
      · rw [ite_eq_right hyd]; exact cyclicRow_lt _ _ _ _
  · intro x _ y _
    unfold coprimeUnitShiftVertClass
    by_cases h1 : y = d - 1 ∧ (x = 1 ∨ x = 2)
    · rw [ite_eq_left h1]; omega
    · rw [ite_eq_right h1]
      by_cases h2 : y < d - 1 ∧ y % 2 = 0 ∧ (x = 0 ∨ x = 1)
      · rw [ite_eq_left h2]; omega
      · rw [ite_eq_right h2]
        by_cases h3 : x = 0
        · rw [ite_eq_left h3]; split_ifs <;> omega
        · rw [ite_eq_right h3]
          by_cases h4 : x = 1
          · rw [ite_eq_left h4]; omega
          · rw [ite_eq_right h4]; unfold coprimeUnitShiftKVal; split_ifs <;> omega
  · intro x hx y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℕ)))]
      exact coprimeUnitShift_valid_row0 hL hL2 hd hd2 hs2 h2s hs_odd ht_even hst_eq hx
    · -- `0 < y < d`
      rw [ite_eq_left (by omega : 0 < y)]
      by_cases hyd : y < d - 1
      · have hH := zeroCutRow_valid (L := L) (x := x) (by omega) hL2 hx
        have hH_eq : ∀ u, coprimeUnitShiftHorizClass L d s u y = zeroCutRow u := by
          intro u; unfold coprimeUnitShiftHorizClass; rw [ite_eq_right hy0, ite_eq_left hyd]
        rw [hH_eq, hH_eq]
        by_cases hx0 : x = 0
        · subst hx0
          rcases hH.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          by_cases hp : y % 2 = 0
          · have hv1 : coprimeUnitShiftVertClass L d t 0 (y - 1) = 0 := by
              unfold coprimeUnitShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left (by omega)]
            have hv2 : coprimeUnitShiftVertClass L d t 0 y = 2 := by
              unfold coprimeUnitShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inl rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : coprimeUnitShiftVertClass L d t 0 (y - 1) = 2 := by
              unfold coprimeUnitShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨by omega, by omega, Or.inl rfl⟩]
            have hv2 : coprimeUnitShiftVertClass L d t 0 y = 0 := by
              unfold coprimeUnitShiftVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                ite_eq_left hyd]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hx1 : x = 1
          · subst hx1
            rcases hH.2.1 rfl with ⟨hh1, hh2⟩
            rw [hh1, hh2]
            by_cases hp : y % 2 = 0
            · have hv1 : coprimeUnitShiftVertClass L d t 1 (y - 1) = 1 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl]
              have hv2 : coprimeUnitShiftVertClass L d t 1 y = 2 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_left ⟨hyd, hp, Or.inr rfl⟩]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · have hv1 : coprimeUnitShiftVertClass L d t 1 (y - 1) = 2 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, by omega, Or.inr rfl⟩]
              have hv2 : coprimeUnitShiftVertClass L d t 1 y = 1 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_left rfl]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
          · rcases hH.2.2 (by omega) with ⟨hh1_lt, hh2_lt, hh_ne⟩
            rw [hV_ge2 x (y - 1) (by omega) (fun h => by have := h.1; omega),
              hV_ge2 x y (by omega) (fun h => by have := h.1; omega)]
            have hv1 := coprimeUnitShiftKVal_lt_two t ((t * x) % L) (y - 1)
            have hv2 := coprimeUnitShiftKVal_lt_two t ((t * x) % L) y
            have hvne := coprimeUnitShiftKVal_step_y t ((t * x) % L) y (by omega)
            unfold ValidClassQuad; omega
      · -- Top row `y = d - 1`
        have hyeq : y = d - 1 := by omega
        subst y
        have hH := cyclicRow_valid (L := L) (x := x) (x0 := 1) (c0 := 0)
          (by omega) hL2 hx (by omega)
        have hH_eq : ∀ u, coprimeUnitShiftHorizClass L d s u (d - 1) = cyclicRow L 1 0 u := by
          intro u; unfold coprimeUnitShiftHorizClass; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hH_eq, hH_eq]
        by_cases hx1 : x = 1
        · subst hx1
          rcases hH.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hv1 : coprimeUnitShiftVertClass L d t 1 (d - 1 - 1) = 1 := by
            unfold coprimeUnitShiftVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_left rfl]
          have hv2 : coprimeUnitShiftVertClass L d t 1 (d - 1) = 2 := by
            unfold coprimeUnitShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inl rfl⟩]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · by_cases hx2 : x = 2
          · subst hx2
            rcases hH.2.1 rfl with ⟨hh1, hh2⟩
            rw [hh1, hh2]
            have hv1 : coprimeUnitShiftVertClass L d t 2 (d - 1 - 1) = 0 := by
              rw [hV_ge2 2 (d - 1 - 1) le_rfl (fun h => by have := h.1; omega), ht2]
              unfold coprimeUnitShiftKVal
              rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl⟩]; omega
            have hv2 : coprimeUnitShiftVertClass L d t 2 (d - 1) = 2 := by
              unfold coprimeUnitShiftVertClass; rw [ite_eq_left ⟨rfl, Or.inr rfl⟩]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · rcases hH.2.2 hx1 hx2 with ⟨hh1_lt, hh2_lt, hh_ne⟩
            by_cases hx0 : x = 0
            · subst hx0
              have hv1 : coprimeUnitShiftVertClass L d t 0 (d - 1 - 1) = 0 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (by omega), ite_eq_left rfl,
                  ite_eq_left (by omega)]
              have hv2 : coprimeUnitShiftVertClass L d t 0 (d - 1) = 1 := by
                unfold coprimeUnitShiftVertClass
                rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left rfl, ite_eq_right (by omega)]
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · rw [hV_ge2 x (d - 1 - 1) (by omega) (fun h => by have := h.1; omega),
                hV_ge2 x (d - 1) (by omega) (fun h => by omega)]
              have hv1 := coprimeUnitShiftKVal_lt_two t ((t * x) % L) (d - 1 - 1)
              have hv2 := coprimeUnitShiftKVal_lt_two t ((t * x) % L) (d - 1)
              have hvne := coprimeUnitShiftKVal_step_y t ((t * x) % L) (d - 1) (by omega)
              unfold ValidClassQuad; omega

/-! #### Combined coprime-twist theorem -/

/-- Every coprime twisted torus `T(L, d, s)` with odd `L ≥ 7`, odd `d ≥ 3`, `2 ≤ s < L / 2`,
and `Nat.Coprime s L` admits a `3`-ecd. -/
theorem twistedTorus_coprime_has3Ecd {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 7 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L) (hcop : Nat.Coprime s L) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  rcases exists_mul_mod_eq_one (by omega : 2 ≤ L) hcop with ⟨t, ht_pos, ht_lt, hst⟩
  have ht2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one, Nat.mod_eq_of_lt (by omega)] at hst
    omega
  have htL : t ≤ L - 2 := by
    by_contra hgt
    have ht_eq : t = L - 1 := by omega
    have h1 : (s * (L - 1) + s) % L = 0 := by
      rw [show s * (L - 1) + s = L * s by
        calc s * (L - 1) + s = s * ((L - 1) + 1) := by ring
          _ = s * L := by rw [Nat.sub_add_cancel (by omega)]
          _ = L * s := mul_comm s L, Nat.mul_mod_right]
    rw [Nat.add_mod, ← ht_eq, hst, Nat.mod_eq_of_lt (by omega : s < L),
      Nat.mod_eq_of_lt (by omega : 1 + s < L)] at h1
    omega
  by_cases hpar_st : s % 2 = t % 2
  · have hr0 : ((0 + 1) * s) % L = s := by
      rw [show (0 + 1) * s = s by omega, Nat.mod_eq_of_lt (by omega)]
    exact twistedTorus_coprimeShift_has3Ecd hoddL hL hoddD hd hs2 h2s ht2 htL hst
      (a := 0) (by omega) (by omega) (Or.inl rfl)
      (by rw [hr0]; omega) (by rw [hr0]; omega) (by rw [hr0]; omega)
  · by_cases hs_even : s % 2 = 0
    · have ht_odd : t % 2 = 1 := by omega
      by_cases h2s_lt : 2 * s < L - 1
      · have ht3 : 3 ≤ t := by omega
        have htL3 : t ≤ L - 3 := by
          by_contra hgt
          have ht_eq : t = L - 2 := by omega
          have h1 : (s * (L - 2) + 2 * s) % L = 0 := by
            rw [show s * (L - 2) + 2 * s = L * s by
              calc s * (L - 2) + 2 * s = s * ((L - 2) + 2) := by ring
                _ = s * L := by rw [Nat.sub_add_cancel (by omega)]
                _ = L * s := mul_comm s L, Nat.mul_mod_right]
          rw [Nat.add_mod, ← ht_eq, hst, Nat.mod_eq_of_lt (by omega : 2 * s < L),
            Nat.mod_eq_of_lt (by omega : 1 + 2 * s < L)] at h1
          omega
        have hxm1 : (1 * s) % L = s := by rw [one_mul, Nat.mod_eq_of_lt (by omega)]
        have hr01 : ((1 + 1) * s) % L = 2 * s := by
          rw [show (1 + 1) * s = 2 * s by ring, Nat.mod_eq_of_lt (by omega)]
        exact twistedTorus_coprimeShift_has3Ecd hoddL hL hoddD hd hs2 h2s ht2 htL hst
          (a := 1) (by omega) (by omega)
          (Or.inr ⟨by rw [hxm1]; omega, by rw [hxm1]; omega⟩)
          (by rw [hr01]; omega) (by rw [hr01]; omega) (by rw [hr01]; omega)
      · exact twistedTorus_coprimeHalfShift_has3Ecd hoddL hL hoddD hd hs_even (by omega)
    · have hs_odd : s % 2 = 1 := by omega
      have ht_even : t % 2 = 0 := by omega
      by_cases hst_eq : s * t = L + 1
      · exact twistedTorus_coprimeUnitShift_has3Ecd hoddL hL hoddD hd hs2 h2s
          hs_odd ht_even hst_eq
      · -- `a = L / s`
        set a := L / s
        have ha_ge2 : 2 ≤ a := by
          have : 2 * s ≤ L := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr this
        have has_le : a * s ≤ L := Nat.div_mul_le_self L s
        have has_lt : a * s < L := by
          by_contra hge
          have heq : a * s = L := by omega
          have hdvd : s ∣ L := ⟨a, by rw [mul_comm, heq]⟩
          have hgcd : Nat.gcd s L = s := Nat.gcd_eq_left hdvd
          rw [hcop.gcd_eq_one] at hgcd
          omega
        have ha_lt_L : a < L := by
          calc a = a * 1 := (mul_one a).symm
            _ < a * s := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ < L := has_lt
        have hLt_mod : ((L - t) * s) % L = L - 1 := by
          have h1 : ((L - t) * s + 1) % L = 0 := by
            have hsum : (L - t) * s + s * t = L * s := by
              calc (L - t) * s + s * t = ((L - t) + t) * s := by ring
                _ = L * s := by rw [Nat.sub_add_cancel (by omega)]
            calc ((L - t) * s + 1) % L
                = (((L - t) * s) % L + (s * t) % L) % L := by
                    rw [Nat.add_mod, hst, Nat.mod_eq_of_lt (by omega : 1 < L)]
              _ = ((L - t) * s + s * t) % L := (Nat.add_mod _ _ _).symm
              _ = (L * s) % L := by rw [hsum]
              _ = 0 := Nat.mul_mod_right L s
          set r := ((L - t) * s) % L
          have hr_lt : r < L := Nat.mod_lt _ (by omega)
          have h2 : (r + 1) % L = 0 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
          by_cases hr1 : r + 1 < L
          · rw [Nat.mod_eq_of_lt hr1] at h2; omega
          · omega
        have hLt_odd : ((L - t) * s) % 2 = 1 := by
          rw [mul_mod_two_of_odd hs_odd]; omega
        have hLt_ge : 2 * L - 1 ≤ (L - t) * s := by
          have hdiv := Nat.div_add_mod ((L - t) * s) L
          rw [hLt_mod] at hdiv
          by_cases hq : (L - t) * s / L = 0
          · rw [hq, mul_zero, zero_add] at hdiv; omega
          · have hq1 : 1 ≤ (L - t) * s / L := Nat.pos_of_ne_zero hq
            have hmul : L ≤ L * ((L - t) * s / L) := Nat.le_mul_of_pos_right L hq1
            omega
        have hta1 : t + a + 1 < L := by
          have hlt_mul : a * s < (L - t - 1) * s := by
            have hsub : (L - t - 1) * s + s = (L - t) * s := by
              calc (L - t - 1) * s + s = ((L - t - 1) + 1) * s := by ring
                _ = (L - t) * s := by rw [Nat.sub_add_cancel (by omega)]
            omega
          have ha_lt_sub : a < L - t - 1 := by
            by_contra hge
            have : (L - t - 1) * s ≤ a * s := Nat.mul_le_mul_right s (by omega)
            omega
          omega
        have hxm_eq : (a * s) % L = a * s := Nat.mod_eq_of_lt has_lt
        have hxm_hi : a * s ≤ L - 2 := by
          by_contra hgt
          have heq : a * s = L - 1 := by omega
          have hmod_eq : (a * s) % L = ((L - t) * s) % L := by
            rw [hxm_eq, heq, hLt_mod]
          have ha_eq : a = L - t := by
            have h1 := inv_mul_cancel_mod (m := L) hst ha_lt_L
            have h2 := inv_mul_cancel_mod (m := L) hst (by omega : L - t < L)
            calc a = (t * ((a * s) % L)) % L := h1.symm
              _ = (t * (((L - t) * s) % L)) % L := by rw [hmod_eq]
              _ = L - t := h2
          have hodd_as : (a * s) % 2 = 1 := by
            rw [ha_eq, mul_mod_two_of_odd hs_odd]; omega
          omega
        have ha1s_gt : L < (a + 1) * s := by
          have hdiv : s * a + L % s = L := Nat.div_add_mod L s
          have hmod_lt : L % s < s := Nat.mod_lt L (by omega)
          have : (a + 1) * s = s * a + s := by ring
          omega
        have ha1s_lt : (a + 1) * s < 2 * L := by
          have : (a + 1) * s = a * s + s := by ring
          omega
        have hr0_eq : ((a + 1) * s) % L = (a + 1) * s - L := by
          conv_lhs => rw [show (a + 1) * s = ((a + 1) * s - L) + L by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hr0_lo : 2 ≤ ((a + 1) * s) % L := by
          rw [hr0_eq]
          by_contra hlt
          have h1 : (a + 1) * s = L + 1 := by omega
          have hmod1 : ((a + 1) * s) % L = 1 := by
            rw [h1, show L + 1 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have ha1_eq_t : a + 1 = t := by
            have hc1 := inv_mul_cancel_mod (m := L) hst (by omega : a + 1 < L)
            have hc2 := inv_mul_cancel_mod (m := L) hst ht_lt
            calc a + 1 = (t * (((a + 1) * s) % L)) % L := hc1.symm
              _ = (t * ((t * s) % L)) % L := by rw [hmod1, mul_comm t s, hst]
              _ = t := hc2
          have : s * t = L + 1 := by rw [← ha1_eq_t, mul_comm, h1]
          exact hst_eq this
        have hr0_hi : ((a + 1) * s) % L ≤ L - 2 := by
          rw [hr0_eq]
          have : (a + 1) * s = a * s + s := by ring
          omega
        have ha_lt_t : a + 2 ≤ t := by
          have hst_gt : L < s * t := by
            have h4 : 4 ≤ s * t := by
              calc 4 = 2 * 2 := rfl
                _ ≤ s * t := Nat.mul_le_mul hs2 ht2
            by_contra hle
            have hlt : s * t < L := by
              by_contra hge
              have : s * t = L := by omega
              rw [this, Nat.mod_self] at hst; omega
            rw [Nat.mod_eq_of_lt hlt] at hst; omega
          have ha_lt : a < t := by
            by_contra hge
            have : t * s ≤ a * s := Nat.mul_le_mul_right s (by omega)
            rw [mul_comm] at this; omega
          by_contra hgt
          have ht_eq : t = a + 1 := by omega
          have hmod_r0 : (s * t) % L = ((a + 1) * s) % L := by rw [ht_eq, mul_comm]
          rw [hst] at hmod_r0
          omega
        have hpar : (((a + 1) * s) % L + a) % 2 = t % 2 := by
          rw [hr0_eq]
          have h1 : ((a + 1) * s - L) + L = a * s + s := by
            have : (a + 1) * s = a * s + s := by ring
            omega
          have h2 : (a * s) % 2 = a % 2 := mul_mod_two_of_odd hs_odd
          omega
        have h2_le_as : 2 ≤ a * s := by
          calc 2 ≤ 2 * 2 := by omega
            _ ≤ a * s := Nat.mul_le_mul ha_ge2 hs2
        exact twistedTorus_coprimeShift_has3Ecd hoddL hL hoddD hd hs2 h2s ht2 htL hst
          ha_lt_t hta1 (Or.inr ⟨by rw [hxm_eq]; exact h2_le_as, by rw [hxm_eq]; exact hxm_hi⟩)
          hr0_lo hr0_hi hpar

/-! ### Composite twist (`d > gcd s L ≥ 3, 0 < s < L / 2`) -/

private lemma odd_of_dvd_odd {a b : ℕ} (hdvd : a ∣ b) (hb : Odd b) : Odd a := by
  rcases hdvd with ⟨k, rfl⟩
  have h2 : (a * k) % 2 = 1 := odd_mod_two hb
  rw [Nat.mul_mod] at h2
  have ha : a % 2 = 1 := by
    rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h0 | h1
    · rw [h0, zero_mul, Nat.zero_mod] at h2; omega
    · exact h1
  exact ⟨a / 2, by omega⟩

private lemma composite_twist_coords {d₂ q sp tp x : ℕ}
    (hd₂ : 0 < d₂) (hq : 2 ≤ q) (hsp : sp < q) (hsptp : (sp * tp) % q = 1) :
    let L := d₂ * q
    let s := d₂ * sp
    let x' := (x + (L - s)) % L
    x' % d₂ = x % d₂ ∧
    x' / d₂ = (x / d₂ + (q - sp)) % q ∧
    (tp * (x' / d₂)) % q =
      if (tp * (x / d₂)) % q = 0 then q - 1 else (tp * (x / d₂)) % q - 1 := by
  dsimp only
  set L := d₂ * q
  set s := d₂ * sp
  set r := x % d₂
  set u := x / d₂
  set u' := (u + (q - sp)) % q
  have hr_lt : r < d₂ := Nat.mod_lt x hd₂
  have hxr : d₂ * u + r = x := Nat.div_add_mod x d₂
  have hu'_lt : u' < q := Nat.mod_lt _ (by omega)
  have hlin_lt : d₂ * u' + r < L := by
    have hmul : d₂ * (u' + 1) ≤ d₂ * q := Nat.mul_le_mul_left d₂ (by omega)
    rw [mul_add, mul_one] at hmul
    omega
  have hx'_eq : (x + (L - s)) % L = d₂ * u' + r := by
    have hdiv := Nat.div_add_mod (u + (q - sp)) q
    set m := (u + (q - sp)) / q
    have hLs : L - s = d₂ * (q - sp) := by
      have hsum : d₂ * (q - sp) + d₂ * sp = d₂ * q := by
        rw [← mul_add, Nat.sub_add_cancel (le_of_lt hsp)]
      omega
    have hsum : x + (L - s) = (d₂ * u' + r) + L * m := by
      calc x + (L - s)
          = (d₂ * u + r) + d₂ * (q - sp) := by rw [hxr, hLs]
        _ = d₂ * (u + (q - sp)) + r := by ring
        _ = d₂ * (q * m + u') + r := by rw [← hdiv]
        _ = (d₂ * u' + r) + (d₂ * q) * m := by ring
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlin_lt]
  have hmod : (x + (L - s)) % L % d₂ = r := by
    rw [hx'_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hdiv : (x + (L - s)) % L / d₂ = u' := by
    rw [hx'_eq, Nat.mul_add_div hd₂, Nat.div_eq_of_lt hr_lt, add_zero]
  refine ⟨hmod, hdiv, ?_⟩
  rw [hdiv]
  exact mul_sub_twist_mod hq hsp hsptp

private def compositePivotCol (d₂ y : ℕ) : ℕ :=
  if y = 1 ∨ d₂ + 1 ≤ y then 0 else 2 * (y / 2)

private def compositeStartPar (s tp d₂ y : ℕ) : ℕ :=
  if y = 1 ∨ d₂ + 1 ≤ y then 1
  else if y = d₂ - 1 then (s + tp) % 2
  else if y = d₂ then (s + tp + 1) % 2
  else (y + 1) % 2

private def compositeHorizClass (L s tp d₂ x y : ℕ) : ℕ :=
  if y = 0 then twoCutRow s 1 x
  else cyclicRow L (compositePivotCol d₂ y) (compositeStartPar s tp d₂ y) x

private def compositeRemStart (s tp d₂ r : ℕ) : ℕ :=
  if r = d₂ - 1 then (s + tp) % 2 else (if r % 2 = 0 then 1 else 0)

private def compositeVertNon2 (d s d₂ q tp x y : ℕ) : ℕ :=
  let r := x % d₂
  let u := x / d₂
  let k := (tp * u) % q
  if r = 0 then
    if u = 0 then (if 1 ≤ y ∧ y ≤ d₂ then (y - 1) % 2 else 0)
    else if k = tp ∧ d₂ ≤ y then (s + tp + 1 + (y - d₂)) % 2
    else if k = tp ∧ y < d₂ - 1 then (s + (tp - 1) + y) % 2
    else if 1 ≤ k ∧ k < tp then (s + (k - 1) + y) % 2
    else (s + tp + 1 + (k - (tp + 1)) + y) % 2
  else if r = 1 then
    if u = 0 then (if 1 ≤ y ∧ y ≤ d₂ then y % 2 else 1)
    else (1 + (k - 1) + y) % 2
  else
    let y0 := 2 * (r / 2)
    let c0 := compositeRemStart s tp d₂ r
    if u = 0 ∧ y0 + 1 ≤ y then (c0 + (y - (y0 + 1))) % 2
    else if u = 0 ∧ y < y0 then (c0 + (d - (y0 + 1)) + y) % 2
    else (c0 + (d - (y0 + 1)) + (k - 1) + y) % 2

private def compositeVertClass (d s d₂ q tp x y : ℕ) : ℕ :=
  if y = d - 1 ∧ (x = 0 ∨ x = 1) then 2
  else if y < d - 1 ∧ y % 2 = 0 ∧
      ((y = 0 ∨ d₂ + 1 ≤ y) ∧ (x = 0 ∨ x = 1) ∨
       (¬ (y = 0 ∨ d₂ + 1 ≤ y) ∧ (x = y ∨ x = y + 1))) then 2
  else compositeVertNon2 d s d₂ q tp x y

private lemma compositeVertNon2_lt_two (d s d₂ q tp x y : ℕ) :
    compositeVertNon2 d s d₂ q tp x y < 2 := by
  unfold compositeVertNon2; dsimp only; split_ifs <;> omega

private lemma compositeVertClass_eq_non2_of_not_pivot {d s d₂ q tp x y : ℕ}
    (_hd₂ : 3 ≤ d₂) (hd₂_odd : d₂ % 2 = 1) (hd : d₂ + 2 ≤ d)
    (hy_pos : 1 ≤ y) (hy_lt : y < d)
    (hne0 : x ≠ compositePivotCol d₂ y) (hne1 : x ≠ compositePivotCol d₂ y + 1) :
    compositeVertClass d s d₂ q tp x (y - 1) = compositeVertNon2 d s d₂ q tp x (y - 1) ∧
    compositeVertClass d s d₂ q tp x y = compositeVertNon2 d s d₂ q tp x y := by
  have hpiv : compositePivotCol d₂ y = if y = 1 ∨ d₂ + 1 ≤ y then 0 else 2 * (y / 2) := rfl
  constructor
  · unfold compositeVertClass
    rw [ite_eq_right (fun h => by have := h.1; omega)]
    rw [ite_eq_right]
    rintro ⟨_, hev, ⟨hband, hx01⟩ | ⟨hmid, hxy⟩⟩
    · have hy_band : y = 1 ∨ d₂ + 1 ≤ y := by omega
      rw [hpiv, ite_eq_left hy_band] at hne0 hne1
      rcases hx01 with rfl | rfl <;> omega
    · have hy_mid : ¬ (y = 1 ∨ d₂ + 1 ≤ y) := by omega
      rw [hpiv, ite_eq_right hy_mid] at hne0 hne1
      have h2div : 2 * (y / 2) = y - 1 := by omega
      rw [h2div] at hne0 hne1
      rcases hxy with h | h <;> omega
  · unfold compositeVertClass
    rw [ite_eq_right]
    · rw [ite_eq_right]
      rintro ⟨_, hev, ⟨hband, hx01⟩ | ⟨hmid, hxy⟩⟩
      · rw [hpiv, ite_eq_left (by omega : y = 1 ∨ d₂ + 1 ≤ y)] at hne0 hne1
        rcases hx01 with rfl | rfl <;> omega
      · rw [hpiv, ite_eq_right (by omega)] at hne0 hne1
        have h2div : 2 * (y / 2) = y := by omega
        rw [h2div] at hne0 hne1
        rcases hxy with h | h <;> omega
    · rintro ⟨hyd, hx01⟩
      rw [hpiv, ite_eq_left (by omega : y = 1 ∨ d₂ + 1 ≤ y)] at hne0 hne1
      rcases hx01 with rfl | rfl <;> omega

private lemma compositeVertNon2_step_y {L d s d₂ q sp tp x y : ℕ}
    (hd₂ : 3 ≤ d₂) (hd₂_odd : d₂ % 2 = 1) (_hd : d₂ + 2 ≤ d)
    (_hq : 3 ≤ q) (hL : d₂ * q = L)
    (_hsp : 1 ≤ sp) (_hsp_lt : sp < q) (hsptp : (sp * tp) % q = 1)
    (hx : x < L) (hy_pos : 1 ≤ y) (hy_lt : y < d)
    (hne0 : x ≠ compositePivotCol d₂ y) (hne1 : x ≠ compositePivotCol d₂ y + 1) :
    compositeVertNon2 d s d₂ q tp x (y - 1) ≠ compositeVertNon2 d s d₂ q tp x y := by
  have hpiv : compositePivotCol d₂ y = if y = 1 ∨ d₂ + 1 ≤ y then 0 else 2 * (y / 2) := rfl
  have hu_lt : x / d₂ < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm, hL]; exact hx
  have hr_lt : x % d₂ < d₂ := Nat.mod_lt x (by omega)
  have hdiv_mod : d₂ * (x / d₂) + x % d₂ = x := Nat.div_add_mod x d₂
  unfold compositeVertNon2; dsimp only
  by_cases hr0 : x % d₂ = 0
  · rw [ite_eq_left hr0, ite_eq_left hr0]
    by_cases hu0 : x / d₂ = 0
    · rw [ite_eq_left hu0, ite_eq_left hu0]
      have hx0 : x = 0 := by rw [hu0, hr0, mul_zero, zero_add] at hdiv_mod; exact hdiv_mod.symm
      have hmid : ¬ (y = 1 ∨ d₂ + 1 ≤ y) := by
        intro hband; rw [hpiv, ite_eq_left hband] at hne0; omega
      rw [ite_eq_left (by omega : 1 ≤ y - 1 ∧ y - 1 ≤ d₂), ite_eq_left (by omega : 1 ≤ y ∧ y ≤ d₂)]
      omega
    · rw [ite_eq_right hu0, ite_eq_right hu0]
      by_cases hktp : (tp * (x / d₂)) % q = tp
      · have hu1 : x / d₂ = 1 := by
          have h1 := mul_inv_cancel_mod (m := q) hsptp hu_lt
          calc x / d₂ = (sp * ((tp * (x / d₂)) % q)) % q := h1.symm
            _ = (sp * tp) % q := by rw [hktp]
            _ = 1 := hsptp
        have hxd2 : x = d₂ := by rw [hu1, hr0, mul_one, add_zero] at hdiv_mod; exact hdiv_mod.symm
        have hy_ne1 : y ≠ d₂ - 1 := by
          intro hyeq; subst y
          rw [hpiv, ite_eq_right (by omega)] at hne1
          omega
        have hy_ne2 : y ≠ d₂ := by
          intro hyeq; subst y
          rw [hpiv, ite_eq_right (by omega)] at hne1
          omega
        by_cases hyge : d₂ ≤ y
        · rw [ite_eq_left ⟨hktp, by omega⟩, ite_eq_left ⟨hktp, hyge⟩]; omega
        · rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hktp, by omega⟩,
            ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hktp, by omega⟩]
          omega
      · simp only [ite_eq_right (fun h : (tp * (x / d₂)) % q = tp ∧ _ => hktp h.1)]
        by_cases hklt : 1 ≤ (tp * (x / d₂)) % q ∧ (tp * (x / d₂)) % q < tp
        · rw [ite_eq_left hklt, ite_eq_left hklt]; omega
        · rw [ite_eq_right hklt, ite_eq_right hklt]; omega
  · rw [ite_eq_right hr0, ite_eq_right hr0]
    by_cases hr1 : x % d₂ = 1
    · rw [ite_eq_left hr1, ite_eq_left hr1]
      by_cases hu0 : x / d₂ = 0
      · rw [ite_eq_left hu0, ite_eq_left hu0]
        have hx1 : x = 1 := by rw [hu0, hr1, mul_zero, zero_add] at hdiv_mod; exact hdiv_mod.symm
        have hmid : ¬ (y = 1 ∨ d₂ + 1 ≤ y) := by
          intro hband; rw [hpiv, ite_eq_left hband] at hne1; omega
        rw [ite_eq_left (by omega : 1 ≤ y - 1 ∧ y - 1 ≤ d₂), ite_eq_left (by omega : 1 ≤ y ∧ y ≤ d₂)]
        omega
      · rw [ite_eq_right hu0, ite_eq_right hu0]; omega
    · rw [ite_eq_right hr1, ite_eq_right hr1]
      set y0 := 2 * (x % d₂ / 2)
      by_cases hu0 : x / d₂ = 0
      · have hxr : x = x % d₂ := by rw [hu0, mul_zero, zero_add] at hdiv_mod; exact hdiv_mod.symm
        have hy_ne0 : y ≠ y0 := by
          intro hyeq; subst y
          rw [hpiv, ite_eq_right (by omega)] at hne0 hne1
          have h2div : 2 * (y0 / 2) = y0 := by omega
          rw [h2div] at hne0 hne1
          omega
        have hy_ne1 : y ≠ y0 + 1 := by
          intro hyeq; subst y
          rw [hpiv, ite_eq_right (by omega)] at hne0 hne1
          have h2div : 2 * ((y0 + 1) / 2) = y0 := by omega
          rw [h2div] at hne0 hne1
          omega
        by_cases hge : y0 + 1 ≤ y
        · rw [ite_eq_left ⟨hu0, by omega⟩, ite_eq_left ⟨hu0, hge⟩]; omega
        · rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hu0, by omega⟩,
            ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hu0, by omega⟩]
          omega
      · rw [ite_eq_right (fun h => hu0 h.1), ite_eq_right (fun h => hu0 h.1),
          ite_eq_right (fun h => hu0 h.1), ite_eq_right (fun h => hu0 h.1)]
        omega

private lemma composite_valid_row0 {L d s d₂ q sp tp x : ℕ}
    (hL2 : L % 2 = 1) (hd₂ : 3 ≤ d₂) (hd₂_odd : d₂ % 2 = 1)
    (hd_odd : d % 2 = 1) (hd : d₂ + 2 ≤ d)
    (hq : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hL : d₂ * q = L) (hs : d₂ * sp = s)
    (hsp : 1 ≤ sp) (h2sp : 2 * sp < q)
    (htp_pos : 1 ≤ tp) (htp_le : tp ≤ q - 2) (hsptp : (sp * tp) % q = 1)
    (hx : x < L) :
    ValidClassQuad
      (compositeHorizClass L s tp d₂ (if x = 0 then L - 1 else x - 1) 0)
      (compositeHorizClass L s tp d₂ x 0)
      (compositeVertClass d s d₂ q tp ((x + (L - s)) % L) (d - 1))
      (compositeVertClass d s d₂ q tp x 0) := by
  have hL9 : 9 ≤ L := by
    calc 9 = 3 * 3 := rfl
      _ ≤ d₂ * q := Nat.mul_le_mul hd₂ hq
      _ = L := hL
  have hs3 : 3 ≤ s := by
    calc 3 ≤ d₂ * 1 := by omega
      _ ≤ d₂ * sp := Nat.mul_le_mul_left d₂ hsp
      _ = s := hs
  have h2s : 2 * s < L := by
    have : d₂ * (2 * sp) < d₂ * q := Nat.mul_lt_mul_of_pos_left h2sp (by omega)
    rw [show d₂ * (2 * sp) = 2 * (d₂ * sp) by ring, hs, hL] at this
    exact this
  have hH := twoCutRow_valid (L := L) (x := x) (r0 := s) (c1 := 1)
    (by omega) hL2 hx (by omega) (by omega)
  have hH_eq : ∀ u, compositeHorizClass L s tp d₂ u 0 = twoCutRow s 1 u := by
    intro u; unfold compositeHorizClass; rw [ite_eq_left rfl]
  rw [hH_eq, hH_eq]
  set x' := (x + (L - s)) % L
  have hx'_lt : x' < L := Nat.mod_lt _ (by omega)
  have hcoords := composite_twist_coords (d₂ := d₂) (q := q) (sp := sp) (tp := tp) (x := x)
    (by omega) (by omega) (by omega) hsptp
  dsimp only at hcoords
  rw [hL, hs] at hcoords
  rcases hcoords with ⟨hr'_eq, hu'_eq, hk'_eq⟩
  have hr_lt : x % d₂ < d₂ := Nat.mod_lt x (by omega)
  have hu_lt : x / d₂ < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm, hL]; exact hx
  have hk_lt : (tp * (x / d₂)) % q < q := Nat.mod_lt _ (by omega)
  have hdiv_mod : d₂ * (x / d₂) + x % d₂ = x := Nat.div_add_mod x d₂
  have hdiv_mod' : d₂ * (x' / d₂) + x' % d₂ = x' := Nat.div_add_mod x' d₂
  have hu'_lt : x' / d₂ < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm, hL]; exact hx'_lt
  have hkeq : ∀ v < q, ∀ j < q, (tp * v) % q = j ↔ v = (j * sp) % q :=
    fun v hv j hj => mul_mod_eq_iff hsptp hv hj
  have htpsp : (tp * sp) % q = 1 := by rw [mul_comm]; exact hsptp
  have hu_zero_iff : x / d₂ = 0 ↔ (tp * (x / d₂)) % q = 0 := by
    constructor
    · intro h; rw [h, mul_zero, Nat.zero_mod]
    · intro h; simpa using (hkeq (x / d₂) hu_lt 0 (by omega)).mp h
  have hu'_zero_iff : x' / d₂ = 0 ↔ (tp * (x' / d₂)) % q = 0 := by
    constructor
    · intro h; rw [h, mul_zero, Nat.zero_mod]
    · intro h; simpa using (hkeq (x' / d₂) hu'_lt 0 (by omega)).mp h
  have hV_top_ge2 : ∀ w, 2 ≤ w →
      compositeVertClass d s d₂ q tp w (d - 1) = compositeVertNon2 d s d₂ q tp w (d - 1) := by
    intro w hw; unfold compositeVertClass
    rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by have := h.1; omega)]
  have hV_bot_ge2 : ∀ w, 2 ≤ w →
      compositeVertClass d s d₂ q tp w 0 = compositeVertNon2 d s d₂ q tp w 0 := by
    intro w hw; unfold compositeVertClass
    rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right]
    rintro ⟨_, _, ⟨_, hx01⟩ | ⟨hmid, _⟩⟩
    · omega
    · exact hmid (Or.inl rfl)
  by_cases hx0 : x = 0
  · subst hx0
    rcases hH.1 rfl with ⟨hh1, hh2⟩
    rw [hh1, hh2]
    have hr0 : x' % d₂ = 0 := by rw [hr'_eq, Nat.zero_mod]
    have hk'val : (tp * (x' / d₂)) % q = q - 1 := by
      have hk0 : (tp * (0 / d₂)) % q = 0 := by simp
      rw [hk'_eq, ite_eq_left hk0]
    have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
    have hx'ge2 : 2 ≤ x' := by
      have h1 : d₂ ≤ d₂ * (x' / d₂) := by
        calc d₂ = d₂ * 1 := (mul_one d₂).symm
          _ ≤ d₂ * (x' / d₂) := Nat.mul_le_mul_left d₂ (Nat.pos_of_ne_zero hu'_ne0)
      omega
    have hv1 : compositeVertClass d s d₂ q tp x' (d - 1) = (1 + s + 1) % 2 := by
      rw [hV_top_ge2 x' hx'ge2]
      unfold compositeVertNon2; dsimp only
      rw [ite_eq_left hr0, ite_eq_right hu'_ne0, hk'val,
        ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_right (fun h => by have := h.2; omega)]
      omega
    have hv2 : compositeVertClass d s d₂ q tp 0 0 = 2 := by
      unfold compositeVertClass
      rw [ite_eq_right (fun h => by have := h.1; omega),
        ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩]
    rw [hv1, hv2]; unfold ValidClassQuad; omega
  · by_cases hx1 : x = 1
    · subst hx1
      rcases hH.2.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      have hr1 : x' % d₂ = 1 := by rw [hr'_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hu0 : 1 / d₂ = 0 := Nat.div_eq_of_lt (by omega)
      have hk0 : (tp * (1 / d₂)) % q = 0 := hu_zero_iff.mp hu0
      have hk'val : (tp * (x' / d₂)) % q = q - 1 := by rw [hk'_eq, ite_eq_left hk0]
      have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
      have hx'ge2 : 2 ≤ x' := by
        have h1 : d₂ ≤ d₂ * (x' / d₂) := by
          calc d₂ = d₂ * 1 := (mul_one d₂).symm
            _ ≤ d₂ * (x' / d₂) := Nat.mul_le_mul_left d₂ (Nat.pos_of_ne_zero hu'_ne0)
        omega
      have hv1 : compositeVertClass d s d₂ q tp x' (d - 1) = 0 := by
        rw [hV_top_ge2 x' hx'ge2]
        unfold compositeVertNon2; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left hr1, ite_eq_right hu'_ne0, hk'val]; omega
      have hv2 : compositeVertClass d s d₂ q tp 1 0 = 2 := by
        unfold compositeVertClass
        rw [ite_eq_right (fun h => by have := h.1; omega),
          ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩]
      rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hxs : x = s
      · subst x
        rcases hH.2.2.1 rfl with ⟨hh1, hh2⟩
        rw [hh1, hh2]
        have hr0 : s % d₂ = 0 := by rw [← hs, Nat.mul_mod_right]
        have hu_sp : s / d₂ = sp := by rw [← hs, Nat.mul_div_right _ (by omega)]
        have hk1 : (tp * (s / d₂)) % q = 1 := by rw [hu_sp]; exact htpsp
        have hx'0 : x' = 0 := by
          have hr'0 : x' % d₂ = 0 := by rw [hr'_eq]; exact hr0
          have hk'0 : (tp * (x' / d₂)) % q = 0 := by rw [hk'_eq, ite_eq_right (by omega), hk1]
          have hu'0 : x' / d₂ = 0 := hu'_zero_iff.mpr hk'0
          rw [hu'0, hr'0, mul_zero, zero_add] at hdiv_mod'; exact hdiv_mod'.symm
        have hv1 : compositeVertClass d s d₂ q tp x' (d - 1) = 2 := by
          rw [hx'0]; unfold compositeVertClass; rw [ite_eq_left ⟨rfl, Or.inl rfl⟩]
        have hv2 : compositeVertClass d s d₂ q tp s 0 = s % 2 := by
          rw [hV_bot_ge2 s (by omega)]
          unfold compositeVertNon2; dsimp only
          rw [ite_eq_left hr0, ite_eq_right (by omega), hk1]
          by_cases htp1 : tp = 1
          · rw [ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨htp1.symm, by omega⟩]; omega
          · rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.1; omega),
              ite_eq_left ⟨le_rfl, by omega⟩]; omega
        rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hxs1 : x = s + 1
        · subst x
          rcases hH.2.2.2.1 rfl with ⟨hh1, hh2⟩
          rw [hh1, hh2]
          have hr1 : (s + 1) % d₂ = 1 := by
            rw [← hs, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hu_sp : (s + 1) / d₂ = sp := by
            rw [← hs, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          have hk1 : (tp * ((s + 1) / d₂)) % q = 1 := by rw [hu_sp]; exact htpsp
          have hx'1 : x' = 1 := by
            have hr'1 : x' % d₂ = 1 := by rw [hr'_eq]; exact hr1
            have hk'0 : (tp * (x' / d₂)) % q = 0 := by rw [hk'_eq, ite_eq_right (by omega), hk1]
            have hu'0 : x' / d₂ = 0 := hu'_zero_iff.mpr hk'0
            rw [hu'0, hr'1, mul_zero, zero_add] at hdiv_mod'; exact hdiv_mod'.symm
          have hv1 : compositeVertClass d s d₂ q tp x' (d - 1) = 2 := by
            rw [hx'1]; unfold compositeVertClass; rw [ite_eq_left ⟨rfl, Or.inr rfl⟩]
          have hv2 : compositeVertClass d s d₂ q tp (s + 1) 0 = 1 := by
            rw [hV_bot_ge2 (s + 1) (by omega)]
            unfold compositeVertNon2; dsimp only
            rw [ite_eq_right (by omega), ite_eq_left hr1, ite_eq_right (by omega), hk1]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · -- Generic `x ∉ {0, 1, s, s + 1}` at `y = 0`
          rcases hH.2.2.2.2 hx0 hx1 hxs hxs1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
          have hx'ge2 : 2 ≤ x' := by
            by_contra hlt
            have hcases : x' = 0 ∨ x' = 1 := by omega
            rcases hcases with h0 | h1
            · have hr0 : x % d₂ = 0 := by rw [← hr'_eq]; change x' % d₂ = 0; rw [h0, Nat.zero_mod]
              have hk'0 : (tp * (x' / d₂)) % q = 0 := by rw [h0]; simp
              have hk1 : (tp * (x / d₂)) % q = 1 := by
                rw [hk'_eq] at hk'0; split_ifs at hk'0 with hkz <;> omega
              have hu_sp : x / d₂ = sp := by
                have := (hkeq (x / d₂) hu_lt 1 (by omega)).mp hk1
                rw [one_mul, Nat.mod_eq_of_lt (by omega)] at this; exact this
              rw [hu_sp, hs, hr0, add_zero] at hdiv_mod
              exact hxs hdiv_mod.symm
            · have hr1 : x % d₂ = 1 := by
                rw [← hr'_eq]; change x' % d₂ = 1; rw [h1]; exact Nat.mod_eq_of_lt (by omega)
              have hu'0 : x' / d₂ = 0 := by rw [h1]; exact Nat.div_eq_of_lt (by omega)
              have hk'0 : (tp * (x' / d₂)) % q = 0 := hu'_zero_iff.mp hu'0
              have hk1 : (tp * (x / d₂)) % q = 1 := by
                rw [hk'_eq] at hk'0; split_ifs at hk'0 with hkz <;> omega
              have hu_sp : x / d₂ = sp := by
                have := (hkeq (x / d₂) hu_lt 1 (by omega)).mp hk1
                rw [one_mul, Nat.mod_eq_of_lt (by omega)] at this; exact this
              rw [hu_sp, hs, hr1] at hdiv_mod
              exact hxs1 hdiv_mod.symm
          rw [hV_top_ge2 x' hx'ge2, hV_bot_ge2 x (by omega)]
          have hv1_lt := compositeVertNon2_lt_two d s d₂ q tp x' (d - 1)
          have hv2_lt := compositeVertNon2_lt_two d s d₂ q tp x 0
          have hv_ne : compositeVertNon2 d s d₂ q tp x' (d - 1) ≠
              compositeVertNon2 d s d₂ q tp x 0 := by
            unfold compositeVertNon2; dsimp only
            rw [hr'_eq]
            by_cases hr0 : x % d₂ = 0
            · have hu_ne0 : x / d₂ ≠ 0 := by
                intro hu0; rw [hu0, hr0, mul_zero, zero_add] at hdiv_mod; exact hx0 hdiv_mod.symm
              have hk_ne0 : (tp * (x / d₂)) % q ≠ 0 := fun h => hu_ne0 (hu_zero_iff.mpr h)
              have hk_ne1 : (tp * (x / d₂)) % q ≠ 1 := by
                intro h
                have hu_sp : x / d₂ = sp := by
                  have := (hkeq (x / d₂) hu_lt 1 (by omega)).mp h
                  rw [one_mul, Nat.mod_eq_of_lt (by omega)] at this; exact this
                rw [hu_sp, hs, hr0, add_zero] at hdiv_mod
                exact hxs hdiv_mod.symm
              have hk'val : (tp * (x' / d₂)) % q = (tp * (x / d₂)) % q - 1 := by
                rw [hk'_eq, ite_eq_right hk_ne0]
              have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
              rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_right hu'_ne0, ite_eq_right hu_ne0, hk'val]
              set k := (tp * (x / d₂)) % q
              by_cases hktp : k < tp
              · rw [ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, by omega⟩,
                  ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, hktp⟩]; omega
              · by_cases hkeq_tp : k = tp
                · rw [ite_eq_right (fun h => by have := h.1; omega),
                    ite_eq_right (fun h => by have := h.1; omega),
                    ite_eq_left ⟨by omega, by omega⟩,
                    ite_eq_right (fun h => by have := h.2; omega),
                    ite_eq_left ⟨hkeq_tp, by omega⟩]; omega
                · by_cases hktp1 : k = tp + 1
                  · rw [ite_eq_left ⟨by omega, by omega⟩,
                      ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.2; omega)]; omega
                  · rw [ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.2; omega),
                      ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.1; omega),
                      ite_eq_right (fun h => by have := h.2; omega)]; omega
            · by_cases hr1 : x % d₂ = 1
              · have hu_ne0 : x / d₂ ≠ 0 := by
                  intro hu0; rw [hu0, hr1, mul_zero, zero_add] at hdiv_mod; exact hx1 hdiv_mod.symm
                have hk_ne0 : (tp * (x / d₂)) % q ≠ 0 := fun h => hu_ne0 (hu_zero_iff.mpr h)
                have hk_ne1 : (tp * (x / d₂)) % q ≠ 1 := by
                  intro h
                  have hu_sp : x / d₂ = sp := by
                    have := (hkeq (x / d₂) hu_lt 1 (by omega)).mp h
                    rw [one_mul, Nat.mod_eq_of_lt (by omega)] at this; exact this
                  rw [hu_sp, hs, hr1] at hdiv_mod
                  exact hxs1 hdiv_mod.symm
                have hk'val : (tp * (x' / d₂)) % q = (tp * (x / d₂)) % q - 1 := by
                  rw [hk'_eq, ite_eq_right hk_ne0]
                have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
                rw [ite_eq_right hr0, ite_eq_left hr1, ite_eq_right hr0, ite_eq_left hr1, ite_eq_right hu'_ne0, ite_eq_right hu_ne0,
                  hk'val]
                omega
              · -- `2 ≤ x % d₂ < d₂`
                rw [ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr0, ite_eq_right hr1]
                set y0 := 2 * (x % d₂ / 2)
                by_cases hu0 : x / d₂ = 0
                · have hk0 : (tp * (x / d₂)) % q = 0 := hu_zero_iff.mp hu0
                  have hk'val : (tp * (x' / d₂)) % q = q - 1 := by rw [hk'_eq, ite_eq_left hk0]
                  have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
                  rw [ite_eq_right (fun h => hu'_ne0 h.1), ite_eq_right (fun h => hu'_ne0 h.1),
                    ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨hu0, by omega⟩, hk'val]
                  omega
                · have hk_ne0 : (tp * (x / d₂)) % q ≠ 0 := fun h => hu0 (hu_zero_iff.mpr h)
                  have hk'val : (tp * (x' / d₂)) % q = (tp * (x / d₂)) % q - 1 := by
                    rw [hk'_eq, ite_eq_right hk_ne0]
                  by_cases hk1 : (tp * (x / d₂)) % q = 1
                  · have hu'0 : x' / d₂ = 0 := hu'_zero_iff.mpr (by omega)
                    rw [ite_eq_left ⟨hu'0, by omega⟩, ite_eq_right (fun h => hu0 h.1),
                      ite_eq_right (fun h => hu0 h.1), hk1]
                    omega
                  · have hu'_ne0 : x' / d₂ ≠ 0 := fun h => by rw [hu'_zero_iff.mp h] at hk'val; omega
                    rw [ite_eq_right (fun h => hu'_ne0 h.1), ite_eq_right (fun h => hu'_ne0 h.1),
                      ite_eq_right (fun h => hu0 h.1), ite_eq_right (fun h => hu0 h.1), hk'val]
                    omega
          unfold ValidClassQuad; omega

private lemma composite_valid_posRow {L d s d₂ q sp tp x y : ℕ}
    (hL2 : L % 2 = 1) (hd₂ : 3 ≤ d₂) (hd₂_odd : d₂ % 2 = 1)
    (hd_odd : d % 2 = 1) (hd : d₂ + 2 ≤ d)
    (hq : 3 ≤ q) (hL : d₂ * q = L)
    (hsp : 1 ≤ sp) (hsp_lt : sp < q)
    (htp_pos : 1 ≤ tp) (htp_lt : tp < q) (hsptp : (sp * tp) % q = 1)
    (hx : x < L) (hy_pos : 1 ≤ y) (hy_lt : y < d) :
    ValidClassQuad
      (compositeHorizClass L s tp d₂ (if x = 0 then L - 1 else x - 1) y)
      (compositeHorizClass L s tp d₂ x y)
      (compositeVertClass d s d₂ q tp x (y - 1))
      (compositeVertClass d s d₂ q tp x y) := by
  have hL9 : 9 ≤ L := by
    calc 9 = 3 * 3 := rfl
      _ ≤ d₂ * q := Nat.mul_le_mul hd₂ hq
      _ = L := hL
  set x0 := compositePivotCol d₂ y with hx0_def
  set c0 := compositeStartPar s tp d₂ y with hc0_def
  have hx0_lt : x0 + 1 < L := by
    have hle : x0 ≤ d₂ - 1 := by unfold compositePivotCol at hx0_def; split_ifs at hx0_def <;> omega
    have hd2_lt_L : d₂ < L := by
      calc d₂ = d₂ * 1 := (mul_one d₂).symm
        _ < d₂ * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = L := hL
    omega
  have hH := cyclicRow_valid (L := L) (x := x) (x0 := x0) (c0 := c0)
    (by omega) hL2 hx hx0_lt
  have hH_eq : ∀ u, compositeHorizClass L s tp d₂ u y = cyclicRow L x0 c0 u := by
    intro u; unfold compositeHorizClass; rw [ite_eq_right (by omega)]
  rw [hH_eq, hH_eq]
  by_cases hxx0 : x = x0
  · subst hxx0
    rcases hH.1 rfl with ⟨hh1, hh2⟩
    rw [hh1, hh2]
    by_cases hy1 : y = 1
    · subst hy1
      have hx00 : x0 = 0 := rfl
      have hc01 : c0 = 1 := rfl
      rw [hx00, hc01]
      have hv1 : compositeVertClass d s d₂ q tp 0 0 = 2 := by
        unfold compositeVertClass
        rw [ite_eq_right (fun h => by have := h.1; omega),
          ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩]
      have hv2 : compositeVertClass d s d₂ q tp 0 1 = 0 := by
        unfold compositeVertClass
        rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
        unfold compositeVertNon2; dsimp only
        rw [ite_eq_left (by simp), ite_eq_left (by simp), ite_eq_left ⟨le_rfl, by omega⟩]
      rw [hv1, hv2]; unfold ValidClassQuad; omega
    · by_cases hyd2p1 : d₂ + 1 ≤ y
      · have hx00 : x0 = 0 := by unfold compositePivotCol at hx0_def; rw [ite_eq_left (Or.inr hyd2p1)] at hx0_def; exact hx0_def
        have hc01 : c0 = 1 := by unfold compositeStartPar at hc0_def; rw [ite_eq_left (Or.inr hyd2p1)] at hc0_def; exact hc0_def
        rw [hx00, hc01]
        by_cases hy_even : y % 2 = 0
        · have hv2 : compositeVertClass d s d₂ q tp 0 y = 2 := by
            unfold compositeVertClass
            by_cases hyd1 : y = d - 1
            · rw [ite_eq_left ⟨hyd1, Or.inl rfl⟩]
            · rw [ite_eq_right (fun h => hyd1 h.1),
                ite_eq_left ⟨by omega, hy_even, Or.inl ⟨Or.inr hyd2p1, Or.inl rfl⟩⟩]
          have hv1 : compositeVertClass d s d₂ q tp 0 (y - 1) = 0 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
            unfold compositeVertNon2; dsimp only
            rw [ite_eq_left (by simp), ite_eq_left (by simp)]
            by_cases hle : y - 1 ≤ d₂
            · rw [ite_eq_left ⟨by omega, hle⟩]; omega
            · rw [ite_eq_right (fun h => hle h.2)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hv1 : compositeVertClass d s d₂ q tp 0 (y - 1) = 2 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega),
              ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inr (by omega), Or.inl rfl⟩⟩]
          have hv2 : compositeVertClass d s d₂ q tp 0 y = 0 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
            unfold compositeVertNon2; dsimp only
            rw [ite_eq_left (by simp), ite_eq_left (by simp), ite_eq_right (fun h => by have := h.2; omega)]
          rw [hv1, hv2]; unfold ValidClassQuad; omega
      · -- `2 ≤ y ≤ d₂`
        have hx0_mid : x0 = 2 * (y / 2) := by
          unfold compositePivotCol at hx0_def; rw [ite_eq_right (by omega)] at hx0_def; exact hx0_def
        have hr_eq : x0 % d₂ = x0 := Nat.mod_eq_of_lt (by omega)
        have hu_eq : x0 / d₂ = 0 := Nat.div_eq_of_lt (by omega)
        have hy0_eq : 2 * (x0 / 2) = x0 := by omega
        by_cases hy_even : y % 2 = 0
        · have hx0y : x0 = y := by omega
          have hv2 : compositeVertClass d s d₂ q tp x0 y = 2 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega),
              ite_eq_left ⟨by omega, hy_even, Or.inr ⟨by omega, Or.inl hx0y⟩⟩]
          have hv1 : compositeVertClass d s d₂ q tp x0 (y - 1) = (c0 + 1) % 2 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
            unfold compositeVertNon2 compositeRemStart; dsimp only
            rw [hr_eq, hu_eq, ite_eq_right (by omega), ite_eq_right (by omega), hy0_eq,
              ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨rfl, by omega⟩]
            by_cases hyd2m1 : y = d₂ - 1
            · have hc0_eq : c0 = (s + tp) % 2 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_left hyd2m1] at hc0_def; exact hc0_def
              rw [ite_eq_left (by omega), hc0_eq]; omega
            · have hc0_eq : c0 = 1 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_right hyd2m1, ite_eq_right (by omega)] at hc0_def; omega
              rw [ite_eq_right (by omega), ite_eq_left (by omega), hc0_eq]; omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
        · have hx0y : x0 = y - 1 := by omega
          have hv1 : compositeVertClass d s d₂ q tp x0 (y - 1) = 2 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega),
              ite_eq_left ⟨by omega, by omega, Or.inr ⟨by omega, Or.inl hx0y⟩⟩]
          have hv2 : compositeVertClass d s d₂ q tp x0 y = (c0 + 1) % 2 := by
            unfold compositeVertClass
            rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
            unfold compositeVertNon2 compositeRemStart; dsimp only
            rw [hr_eq, hu_eq, ite_eq_right (by omega), ite_eq_right (by omega), hy0_eq,
              ite_eq_left ⟨rfl, by omega⟩]
            by_cases hyd2 : y = d₂
            · have hc0_eq : c0 = (s + tp + 1) % 2 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hyd2] at hc0_def; exact hc0_def
              rw [ite_eq_left (by omega), hc0_eq]; omega
            · have hc0_eq : c0 = 0 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hyd2] at hc0_def; omega
              rw [ite_eq_right (by omega), ite_eq_left (by omega), hc0_eq]; omega
          rw [hv1, hv2]; unfold ValidClassQuad; omega
  · by_cases hxx1 : x = x0 + 1
    · subst hxx1
      rcases hH.2.1 rfl with ⟨hh1, hh2⟩
      rw [hh1, hh2]
      by_cases hy1 : y = 1
      · subst hy1
        have hx00 : x0 = 0 := rfl
        have hc01 : c0 = 1 := rfl
        rw [hx00, hc01]
        have hv1 : compositeVertClass d s d₂ q tp 1 0 = 2 := by
          unfold compositeVertClass
          rw [ite_eq_right (fun h => by have := h.1; omega),
            ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩]
        have hv2 : compositeVertClass d s d₂ q tp 1 1 = 1 := by
          unfold compositeVertClass
          rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
          unfold compositeVertNon2; dsimp only
          rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
            ite_eq_left (Nat.mod_eq_of_lt (by omega)),
            ite_eq_left (Nat.div_eq_of_lt (by omega)), ite_eq_left ⟨le_rfl, by omega⟩]
        rw [hv1, hv2]; unfold ValidClassQuad; omega
      · by_cases hyd2p1 : d₂ + 1 ≤ y
        · have hx00 : x0 = 0 := by unfold compositePivotCol at hx0_def; rw [ite_eq_left (Or.inr hyd2p1)] at hx0_def; exact hx0_def
          have hc01 : c0 = 1 := by unfold compositeStartPar at hc0_def; rw [ite_eq_left (Or.inr hyd2p1)] at hc0_def; exact hc0_def
          rw [hx00, hc01]
          by_cases hy_even : y % 2 = 0
          · have hv2 : compositeVertClass d s d₂ q tp 1 y = 2 := by
              unfold compositeVertClass
              by_cases hyd1 : y = d - 1
              · rw [ite_eq_left ⟨hyd1, Or.inr rfl⟩]
              · rw [ite_eq_right (fun h => hyd1 h.1),
                  ite_eq_left ⟨by omega, hy_even, Or.inl ⟨Or.inr hyd2p1, Or.inr rfl⟩⟩]
            have hv1 : compositeVertClass d s d₂ q tp 1 (y - 1) = 1 := by
              unfold compositeVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
              unfold compositeVertNon2; dsimp only
              rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                ite_eq_left (Nat.mod_eq_of_lt (by omega)),
                ite_eq_left (Nat.div_eq_of_lt (by omega))]
              by_cases hle : y - 1 ≤ d₂
              · rw [ite_eq_left ⟨by omega, hle⟩]; omega
              · rw [ite_eq_right (fun h => hle h.2)]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · have hv1 : compositeVertClass d s d₂ q tp 1 (y - 1) = 2 := by
              unfold compositeVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega),
                ite_eq_left ⟨by omega, by omega, Or.inl ⟨Or.inr (by omega), Or.inr rfl⟩⟩]
            have hv2 : compositeVertClass d s d₂ q tp 1 y = 1 := by
              unfold compositeVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
              unfold compositeVertNon2; dsimp only
              rw [ite_eq_right (by rw [Nat.mod_eq_of_lt (by omega)]; omega),
                ite_eq_left (Nat.mod_eq_of_lt (by omega)),
                ite_eq_left (Nat.div_eq_of_lt (by omega)), ite_eq_right (fun h => by have := h.2; omega)]
            rw [hv1, hv2]; unfold ValidClassQuad; omega
        · -- `2 ≤ y ≤ d₂`, `x = x0 + 1`
          have hx0_mid : x0 = 2 * (y / 2) := by
            unfold compositePivotCol at hx0_def; rw [ite_eq_right (by omega)] at hx0_def; exact hx0_def
          by_cases hyd2m1 : y = d₂ - 1
          · have hx01_d2 : x0 + 1 = d₂ := by omega
            have hc0_eq : c0 = (s + tp) % 2 := by
              unfold compositeStartPar at hc0_def
              rw [ite_eq_right (by omega), ite_eq_left hyd2m1] at hc0_def; exact hc0_def
            rw [hx01_d2, hc0_eq]
            have hv2 : compositeVertClass d s d₂ q tp d₂ y = 2 := by
              unfold compositeVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega),
                ite_eq_left ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩]
            have hv1 : compositeVertClass d s d₂ q tp d₂ (y - 1) = (s + tp) % 2 := by
              unfold compositeVertClass
              rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
              unfold compositeVertNon2; dsimp only
              rw [Nat.mod_self, Nat.div_self (by omega), mul_one, Nat.mod_eq_of_lt htp_lt,
                ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (fun h => by have := h.2; omega),
                ite_eq_left ⟨rfl, by omega⟩]
              omega
            rw [hv1, hv2]; unfold ValidClassQuad; omega
          · by_cases hyd2 : y = d₂
            · have hx01_d2 : x0 + 1 = d₂ := by omega
              have hc0_eq : c0 = (s + tp + 1) % 2 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_right hyd2m1, ite_eq_left hyd2] at hc0_def; exact hc0_def
              rw [hx01_d2, hc0_eq]
              have hv1 : compositeVertClass d s d₂ q tp d₂ (y - 1) = 2 := by
                unfold compositeVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega),
                  ite_eq_left ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩]
              have hv2 : compositeVertClass d s d₂ q tp d₂ y = (s + tp + 1) % 2 := by
                unfold compositeVertClass
                rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
                unfold compositeVertNon2; dsimp only
                rw [Nat.mod_self, Nat.div_self (by omega), mul_one, Nat.mod_eq_of_lt htp_lt,
                  ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩]
                omega
              rw [hv1, hv2]; unfold ValidClassQuad; omega
            · -- `2 ≤ y ≤ d₂ - 2`, so `x0 + 1 ≤ d₂ - 2 < d₂`
              have hr_eq : (x0 + 1) % d₂ = x0 + 1 := Nat.mod_eq_of_lt (by omega)
              have hu_eq : (x0 + 1) / d₂ = 0 := Nat.div_eq_of_lt (by omega)
              have hy0_eq : 2 * ((x0 + 1) / 2) = x0 := by omega
              have hc0_eq : c0 = (y + 1) % 2 := by
                unfold compositeStartPar at hc0_def
                rw [ite_eq_right (by omega), ite_eq_right hyd2m1, ite_eq_right hyd2] at hc0_def; exact hc0_def
              rw [hc0_eq]
              by_cases hy_even : y % 2 = 0
              · have hx0y : x0 = y := by omega
                have hv2 : compositeVertClass d s d₂ q tp (x0 + 1) y = 2 := by
                  unfold compositeVertClass
                  rw [ite_eq_right (fun h => by have := h.1; omega),
                    ite_eq_left ⟨by omega, hy_even, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩]
                have hv1 : compositeVertClass d s d₂ q tp (x0 + 1) (y - 1) = 1 := by
                  unfold compositeVertClass
                  rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
                  unfold compositeVertNon2 compositeRemStart; dsimp only
                  rw [hr_eq, hu_eq, ite_eq_right (by omega), ite_eq_right (by omega), hy0_eq,
                    ite_eq_right (fun h => by have := h.2; omega), ite_eq_left ⟨rfl, by omega⟩,
                    ite_eq_right (by omega), ite_eq_right (by omega)]
                  omega
                rw [hv1, hv2]; unfold ValidClassQuad; omega
              · have hx0y : x0 = y - 1 := by omega
                have hv1 : compositeVertClass d s d₂ q tp (x0 + 1) (y - 1) = 2 := by
                  unfold compositeVertClass
                  rw [ite_eq_right (fun h => by have := h.1; omega),
                    ite_eq_left ⟨by omega, by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩]
                have hv2 : compositeVertClass d s d₂ q tp (x0 + 1) y = 0 := by
                  unfold compositeVertClass
                  rw [ite_eq_right (fun h => by have := h.1; omega), ite_eq_right (fun h => by have := h.2.1; omega)]
                  unfold compositeVertNon2 compositeRemStart; dsimp only
                  rw [hr_eq, hu_eq, ite_eq_right (by omega), ite_eq_right (by omega), hy0_eq,
                    ite_eq_left ⟨rfl, by omega⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
                  omega
                rw [hv1, hv2]; unfold ValidClassQuad; omega
    · -- Generic `x ≠ x0, x ≠ x0 + 1` at `1 ≤ y < d`
      rcases hH.2.2 hxx0 hxx1 with ⟨hh1_lt, hh2_lt, hh_ne⟩
      have ⟨hv1_eq, hv2_eq⟩ := compositeVertClass_eq_non2_of_not_pivot
        (d := d) (s := s) (d₂ := d₂) (q := q) (tp := tp)
        hd₂ hd₂_odd hd hy_pos hy_lt hxx0 hxx1
      rw [hv1_eq, hv2_eq]
      have hv1_lt := compositeVertNon2_lt_two d s d₂ q tp x (y - 1)
      have hv2_lt := compositeVertNon2_lt_two d s d₂ q tp x y
      have hv_ne := compositeVertNon2_step_y (s := s) hd₂ hd₂_odd hd hq hL hsp hsp_lt hsptp
        hx hy_pos hy_lt hxx0 hxx1
      unfold ValidClassQuad; omega

/-- Every composite-twist torus `T(L, d, s)` with odd `L, d`, `3 ≤ gcd s L < d`, `0 < s`,
and `2 * s < L` admits a `3`-ecd. -/
theorem twistedTorus_composite_has3Ecd {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hoddD : Odd d)
    (hd2_ge : 3 ≤ Nat.gcd s L) (hd2_lt : Nat.gcd s L < d)
    (hs_pos : 0 < s) (h2s : 2 * s < L) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  set d₂ := Nat.gcd s L
  set q := L / d₂
  set sp := s / d₂
  have hd₂_dvd_s : d₂ ∣ s := Nat.gcd_dvd_left s L
  have hd₂_dvd_L : d₂ ∣ L := Nat.gcd_dvd_right s L
  have hd₂q : d₂ * q = L := Nat.mul_div_cancel' hd₂_dvd_L
  have hd₂sp : d₂ * sp = s := Nat.mul_div_cancel' hd₂_dvd_s
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  have hd_odd : d % 2 = 1 := odd_mod_two hoddD
  have hd₂_odd : d₂ % 2 = 1 := odd_mod_two (odd_of_dvd_odd hd₂_dvd_L hoddL)
  have hq_odd : q % 2 = 1 := odd_mod_two (odd_of_dvd_odd ⟨d₂, by rw [mul_comm, hd₂q]⟩ hoddL)
  have hsp_pos : 1 ≤ sp :=
    Nat.pos_of_ne_zero fun hsp0 => by rw [hsp0, mul_zero] at hd₂sp; omega
  have h2sp : 2 * sp < q := by
    by_contra hge
    have : d₂ * q ≤ d₂ * (2 * sp) := Nat.mul_le_mul_left d₂ (by omega)
    rw [hd₂q, show d₂ * (2 * sp) = 2 * (d₂ * sp) by ring, hd₂sp] at this
    omega
  have hq3 : 3 ≤ q := by omega
  have hL9 : 9 ≤ L := by
    calc 9 = 3 * 3 := rfl
      _ ≤ d₂ * q := Nat.mul_le_mul hd2_ge hq3
      _ = L := hd₂q
  have hd_ge : d₂ + 2 ≤ d := by omega
  have hcop : Nat.Coprime sp q := Nat.coprime_div_gcd_div_gcd (by omega : 0 < d₂)
  rcases exists_mul_mod_eq_one (by omega : 2 ≤ q) hcop with ⟨tp, htp_pos, htp_lt, hsptp⟩
  have htp_le : tp ≤ q - 2 := by
    by_contra hgt
    have htp_eq : tp = q - 1 := by omega
    have h1 : (sp * (q - 1) + sp) % q = 0 := by
      rw [show sp * (q - 1) + sp = q * sp by
        calc sp * (q - 1) + sp = sp * ((q - 1) + 1) := by ring
          _ = sp * q := by rw [Nat.sub_add_cancel (by omega)]
          _ = q * sp := mul_comm sp q, Nat.mul_mod_right]
    rw [Nat.add_mod, ← htp_eq, hsptp, Nat.mod_eq_of_lt (by omega : sp < q),
      Nat.mod_eq_of_lt (by omega : 1 + sp < q)] at h1
    omega
  refine has3Ecd_twistedTorus_of_classes (by omega) (by omega) (by omega)
    (compositeHorizClass L s tp d₂) (compositeVertClass d s d₂ q tp) ?_ ?_ ?_
  · intro x _ y _
    unfold compositeHorizClass
    by_cases hy0 : y = 0
    · rw [ite_eq_left hy0]; exact twoCutRow_lt _ _ _
    · rw [ite_eq_right hy0]; exact cyclicRow_lt _ _ _ _
  · intro x _ y _
    unfold compositeVertClass
    split_ifs
    · omega
    · omega
    · have := compositeVertNon2_lt_two d s d₂ q tp x y; omega
  · intro x hx y hy
    by_cases hy0 : y = 0
    · subst hy0
      rw [ite_eq_right (by omega : ¬ (0 < (0 : ℕ)))]
      exact composite_valid_row0 hL2 hd2_ge hd₂_odd hd_odd hd_ge hq3 hq_odd
        hd₂q hd₂sp hsp_pos h2sp htp_pos htp_le hsptp hx
    · rw [ite_eq_left (by omega : 0 < y)]
      exact composite_valid_posRow hL2 hd2_ge hd₂_odd hd_odd hd_ge hq3 hd₂q
        hsp_pos (by omega) htp_pos htp_lt hsptp hx (by omega) hy

/-! ### Main non-invertible 4-regular circulant theorem -/

private lemma gcd_sub_right {n b : ℕ} (hb : b ≤ n) : Nat.gcd n (n - b) = Nat.gcd n b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h2 : Nat.gcd n (n - b) ∣ n - (n - b) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    rwa [Nat.sub_sub_self hb] at h2
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

private theorem twistedTorus_halfRange_has3Ecd {L d s : ℕ} [NeZero L] [NeZero d]
    (hoddL : Odd L) (hL : 3 ≤ L) (hoddD : Odd d) (hd : 3 ≤ d)
    (hs2 : 2 ≤ s) (h2s : 2 * s < L) (hgcd_lt : Nat.gcd s L < d) :
    HasKEcd (twistedTorusGraph L d s) 3 := by
  by_cases hcop : Nat.gcd s L = 1
  · by_cases hL5 : L = 5
    · subst hL5
      have hs_eq : s = 2 := by omega
      subst hs_eq
      exact twistedTorus_width5_has3Ecd hoddD hd
    · have hL7 : 7 ≤ L := by
        have hL2 : L % 2 = 1 := odd_mod_two hoddL
        omega
      exact twistedTorus_coprime_has3Ecd hoddL hL7 hoddD hd hs2 h2s hcop
  · have hd2_dvd : Nat.gcd s L ∣ L := Nat.gcd_dvd_right s L
    have hd2_odd : (Nat.gcd s L) % 2 = 1 := odd_mod_two (odd_of_dvd_odd hd2_dvd hoddL)
    have hd2_ge3 : 3 ≤ Nat.gcd s L := by
      have hpos : 0 < Nat.gcd s L := Nat.gcd_pos_of_pos_left L (by omega)
      omega
    exact twistedTorus_composite_has3Ecd hoddL hoddD hd2_ge3 hgcd_lt (by omega) h2s

private theorem circulant4_noninvertible_ordered_has3Ecd {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha0 : 0 < a) (h2a : 2 * a < n) (hb0 : 0 < b) (h2b : 2 * b < n)
    (hne : a ≠ b) (hconn : Nat.gcd n (Nat.gcd a b) = 1)
    (hle : Nat.gcd b n ≤ Nat.gcd a n) (hnotcop : ¬ Nat.Coprime a n) :
    HasKEcd (circulant4 n a b) 3 := by
  set d := Nat.gcd a n
  set L := n / d
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a n
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right a n
  have hdL : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hoddD : Odd d := odd_of_dvd_odd hd_dvd_n hodd
  have hoddL : Odd L := odd_of_dvd_odd ⟨d, by rw [mul_comm, hdL]⟩ hodd
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n ha0
  have hd_ne1 : d ≠ 1 := hnotcop
  have hd3 : 3 ≤ d := by have := odd_mod_two hoddD; omega
  have hd_le_a : d ≤ a := Nat.le_of_dvd ha0 hd_dvd_a
  have hL3 : 3 ≤ L := by
    have hmul : d * 2 < d * L := by
      calc d * 2 = 2 * d := mul_comm d 2
        _ ≤ 2 * a := Nat.mul_le_mul_left 2 hd_le_a
        _ < n := h2a
        _ = d * L := hdL.symm
    have h2lt : 2 < L := by
      by_contra hle2
      have : d * L ≤ d * 2 := Nat.mul_le_mul_left d (by omega)
      omega
    omega
  have : NeZero d := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  have hab_zmod : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hne hval
  have hab_neg_zmod : (a : ZMod n) ≠ -(b : ZMod n) := by
    intro h
    have hsum : ((a + b : ℕ) : ZMod n) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    have hval := congrArg ZMod.val hsum
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : a + b < n), ZMod.val_zero] at hval
    omega
  have hgcd_bn_lt : Nat.gcd b n < d := by
    have hcop_db : Nat.gcd d (Nat.gcd b n) = 1 := by
      have hdvd : Nat.gcd d (Nat.gcd b n) ∣ Nat.gcd n (Nat.gcd a b) := by
        refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_)
        · exact dvd_trans (Nat.gcd_dvd_left _ _) hd_dvd_n
        · exact dvd_trans (Nat.gcd_dvd_left _ _) hd_dvd_a
        · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      rw [hconn] at hdvd
      exact Nat.dvd_one.mp hdvd
    by_contra hge
    have heq : Nat.gcd b n = d := by omega
    rw [heq, Nat.gcd_self] at hcop_db
    omega
  rcases exists_twist_param hodd ha0 (by omega) hb0 (by omega) hconn with
    ⟨s, hs_lt, htwist, hgcd_sL⟩
  change s < L at hs_lt
  change Nat.gcd s L = Nat.gcd b n at hgcd_sL
  have hL2 : L % 2 = 1 := odd_mod_two hoddL
  -- Helper for flipping `b ↦ n - b` and `s ↦ L - s` when `0 < s < L`.
  have hflip : ∀ (_hs_pos : 0 < s),
      HasKEcd (twistedTorusGraph L d (L - s)) 3 → HasKEcd (circulant4 n a b) 3 := by
    intro hs_pos htor
    have hconn' : Nat.gcd n (Nat.gcd a (n - b)) = 1 := by
      calc Nat.gcd n (Nat.gcd a (n - b))
          = Nat.gcd a (Nat.gcd n (n - b)) := by rw [← Nat.gcd_assoc, Nat.gcd_comm n a, Nat.gcd_assoc]
        _ = Nat.gcd a (Nat.gcd n b) := by rw [gcd_sub_right (by omega)]
        _ = Nat.gcd n (Nat.gcd a b) := by rw [← Nat.gcd_assoc, Nat.gcd_comm a n, Nat.gcd_assoc]
        _ = 1 := hconn
    have hcast_nb : ((n - b : ℕ) : ZMod n) = -(b : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hab1' : (a : ZMod n) ≠ ((n - b : ℕ) : ZMod n) := by
      rw [hcast_nb]; exact hab_neg_zmod
    have hab2' : (a : ZMod n) ≠ -((n - b : ℕ) : ZMod n) := by
      rw [hcast_nb, neg_neg]; exact hab_zmod
    have htwist' : (d * (n - b)) % n = ((L - s) * a) % n := by
      have hLa : ((L * a : ℕ) : ZMod n) = 0 := by
        have hda : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
        have hmul : L * a = n * (a / d) := by
          calc L * a = L * (d * (a / d)) := by rw [hda]
            _ = (d * L) * (a / d) := by ring
            _ = n * (a / d) := by rw [hdL]
        rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have hdb_zmod : ((d * b : ℕ) : ZMod n) = ((s * a : ℕ) : ZMod n) := by
        rw [← ZMod.natCast_mod, htwist, ZMod.natCast_mod]
      have hfz : ((d * (n - b) : ℕ) : ZMod n) = (((L - s) * a : ℕ) : ZMod n) := by
        calc ((d * (n - b) : ℕ) : ZMod n)
            = (d : ZMod n) * ((n : ZMod n) - (b : ZMod n)) := by
                rw [Nat.cast_mul, Nat.cast_sub (by omega)]
          _ = -((d * b : ℕ) : ZMod n) := by rw [ZMod.natCast_self, Nat.cast_mul]; ring
          _ = -((s * a : ℕ) : ZMod n) := by rw [hdb_zmod]
          _ = ((L * a : ℕ) : ZMod n) - ((s * a : ℕ) : ZMod n) := by rw [hLa, zero_sub]
          _ = (((L - s) * a : ℕ) : ZMod n) := by
                rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (le_of_lt hs_lt)]; ring
      have hval := congrArg ZMod.val hfz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hval
      exact hval
    have iso := circulant4EquivTwistedTorus (n := n) (a := a) (b := n - b) (s := L - s)
      hodd ha0 (by omega) (by omega) (by omega) hab1' hab2' hconn' hd3 hL3
      (show L - s < n / Nat.gcd a n by change L - s < L; omega) htwist'
    have hres : HasKEcd (circulant4 n a (n - b)) 3 := hasKEcd_of_iso iso.symm htor
    rwa [circulant4_neg_right (by omega)] at hres
  by_cases hs0 : s = 0
  · subst hs0
    have hLd : L < d := by rw [Nat.gcd_zero_left] at hgcd_sL; omega
    have iso := circulant4EquivTwistedTorus (n := n) (a := a) (b := b) (s := 0)
      hodd ha0 (by omega) hb0 (by omega) hab_zmod hab_neg_zmod hconn hd3 hL3 hs_lt htwist
    exact hasKEcd_of_iso iso.symm (twistedTorus_untwisted_has3Ecd hoddL hL3 hoddD hLd)
  · by_cases hs1 : s = 1
    · subst hs1
      exact hflip (by omega) (twistedTorus_unitPred_has3Ecd hoddL hL3 hoddD hd3)
    · by_cases hslast : s = L - 1
      · subst hslast
        have iso := circulant4EquivTwistedTorus (n := n) (a := a) (b := b) (s := L - 1)
          hodd ha0 (by omega) hb0 (by omega) hab_zmod hab_neg_zmod hconn hd3 hL3 hs_lt htwist
        exact hasKEcd_of_iso iso.symm (twistedTorus_unitPred_has3Ecd hoddL hL3 hoddD hd3)
      · by_cases hhalf : 2 * s < L
        · have iso := circulant4EquivTwistedTorus (n := n) (a := a) (b := b) (s := s)
            hodd ha0 (by omega) hb0 (by omega) hab_zmod hab_neg_zmod hconn hd3 hL3 hs_lt htwist
          exact hasKEcd_of_iso iso.symm
            (twistedTorus_halfRange_has3Ecd hoddL hL3 hoddD hd3 (by omega) hhalf
              (by rw [hgcd_sL]; exact hgcd_bn_lt))
        · have hgcd_flip : Nat.gcd (L - s) L = Nat.gcd s L := by
            rw [Nat.gcd_comm (L - s) L, gcd_sub_right (le_of_lt hs_lt), Nat.gcd_comm]
          exact hflip (by omega)
            (twistedTorus_halfRange_has3Ecd hoddL hL3 hoddD hd3 (by omega) (by omega)
              (by rw [hgcd_flip, hgcd_sL]; exact hgcd_bn_lt))

/-- Every connected simple non-invertible 4-regular circulant graph `C_n(a, b)` of odd order
`n ≥ 7` admits a `3`-ecd. -/
theorem circulant4_noninvertible_has3Ecd {n a b : ℕ} [NeZero n]
    (hodd : Odd n) (ha : 0 < a) (hab : a < b) (hb : 2 * b < n)
    (hconn : Nat.gcd n (Nat.gcd a b) = 1)
    (hnoninv : ¬ (Nat.Coprime a n ∧ Nat.Coprime b n)) :
    HasKEcd (circulant4 n a b) 3 := by
  by_cases hle : Nat.gcd b n ≤ Nat.gcd a n
  · have hnotcop : ¬ Nat.Coprime a n := by
      intro hcop
      apply hnoninv
      refine ⟨hcop, ?_⟩
      have ha1 : Nat.gcd a n = 1 := hcop
      have hb_pos : 0 < Nat.gcd b n := Nat.gcd_pos_of_pos_left n (by omega)
      change Nat.gcd b n = 1
      omega
    exact circulant4_noninvertible_ordered_has3Ecd hodd ha (by omega) (by omega) hb
      (by omega) hconn hle hnotcop
  · rw [circulant4_symm]
    have hconn' : Nat.gcd n (Nat.gcd b a) = 1 := by rw [Nat.gcd_comm b a]; exact hconn
    have hnotcop : ¬ Nat.Coprime b n := by
      intro hcop
      have hb1 : Nat.gcd b n = 1 := hcop
      have ha_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_left n ha
      omega
    exact circulant4_noninvertible_ordered_has3Ecd hodd (by omega) hb ha (by omega)
      (by omega) hconn' (by omega) hnotcop

end TruthMines.Results.CirculantEvenCycles
