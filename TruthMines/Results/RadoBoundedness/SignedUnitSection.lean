module

public import TruthMines.Results.RadoBoundedness.SignedSectionArithmetic
public import TruthMines.Results.RadoBoundedness.UnitSections

/-! # A section of the units modulo a prime cube -/

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

/-- Reduction from a prime cube to its square. -/
def reduceSquare (p : ℕ) : (ZMod (p^3))ˣ →* (ZMod (p^2))ˣ :=
  ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3))

def rep {p : ℕ} (u : (ZMod (p^2))ˣ) : ℤ := (u : ZMod (p^2)).val

private lemma rep_not_dvd {p : ℕ} (hp : p.Prime) (u : (ZMod (p^2))ˣ) :
    ¬ (p : ℤ) ∣ rep u := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)
    (a := (u : ZMod (p^2)).val)).mp (by rw [ZMod.natCast_zmod_val]; exact u.isUnit)
  exact fun hd => h (Int.natCast_dvd_natCast.mp hd)

lemma lift_isUnit {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^2))ˣ) :
    IsUnit ((signedLift p ((p : ℤ)^2) K (rep u) : ℤ) : ZMod (p^3)) := by
  let l := signedLift p ((p : ℤ)^2) K (rep u)
  have diff : (p : ℤ) ∣ rep u - l :=
    (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans (signedLift_mod _ _ _ _).dvd
  have hnd : ¬ (p : ℤ) ∣ l := by
    intro h
    apply rep_not_dvd hp u
    simpa using dvd_add diff h
  apply isUnit_intCast_zmod_of_vp_zero hp (a := l)
  · intro hz; exact hnd (hz ▸ dvd_zero _)
  · apply Nat.factorization_eq_zero_of_not_dvd
    exact fun h => hnd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

noncomputable def sectionUnit {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^2))ˣ) :
    (ZMod (p^3))ˣ := (lift_isUnit hp K u).unit

/-- Choose the signed representative of the square residue of a unit. -/
noncomputable def pick {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^3))ˣ) :
    (ZMod (p^3))ˣ := sectionUnit hp K (reduceSquare p u)

private lemma pick_val {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^3))ˣ) :
    ((pick hp K u : (ZMod (p^3))ˣ) : ZMod (p^3)) =
      ((signedLift p ((p : ℤ)^2) K (rep (reduceSquare p u)) : ℤ) : ZMod (p^3)) :=
  (lift_isUnit hp K _).unit_spec

/-- The chosen representative has the same reduction modulo the square. -/
@[simp] theorem reduceSquare_pick {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^3))ˣ) :
    reduceSquare p (pick hp K u) = reduceSquare p u := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply Units.ext
  change ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p^2)) (pick hp K u).val = _
  rw [pick_val, map_intCast]
  have hh := signedLift_mod (p : ℤ) ((p : ℤ)^2) K (rep (reduceSquare p u))
  calc
    _ = ((rep (reduceSquare p u) : ℤ) : ZMod (p^2)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (by exact_mod_cast hh)
    _ = _ := by simp [rep]

/-- The choice depends only on the residue modulo the square. -/
theorem pick_eq_of_reduceSquare_eq {p : ℕ} (hp : p.Prime) (K : ℤ) {u v : (ZMod (p^3))ˣ}
    (h : reduceSquare p u = reduceSquare p v) : pick hp K u = pick hp K v :=
  congrArg (sectionUnit hp K) h

@[simp] theorem pick_pick {p : ℕ} (hp : p.Prime) (K : ℤ) (u : (ZMod (p^3))ˣ) :
    pick hp K (pick hp K u) = pick hp K u :=
  pick_eq_of_reduceSquare_eq hp K (reduceSquare_pick hp K u)

private lemma rep_bounds {p : ℕ} (hp : p.Prime) {K : ℤ} (hK : ¬ (p : ℤ) ∣ K)
    (u : (ZMod (p^2))ˣ) :
    0 < rep u ∧ rep u < (p : ℤ)^2 ∧ ¬ (p : ℤ) ∣ K * rep u := by
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hn := rep_not_dvd hp u
  have hnn : 0 ≤ rep u := by unfold rep; positivity
  have hnon : rep u ≠ 0 := by intro h; exact hn (h ▸ dvd_zero _)
  refine ⟨by omega, ?_, ?_⟩
  · unfold rep
    exact_mod_cast (u : ZMod (p^2)).val_lt
  · intro h
    have absDvd {z : ℤ} : p ∣ z.natAbs ↔ (p : ℤ) ∣ z :=
      Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs
    have hd := absDvd.mpr h
    rw [Int.natAbs_mul, hp.dvd_mul] at hd
    exact hd.elim (fun d => hK (absDvd.mp d)) (fun d => hn (absDvd.mp d))

/-- The two binary sums and the ternary sum are all nonzero on the image of
the signed section. -/
theorem pick_avoids_of_good_modulus {p : ℕ} (hp : p.Prime) (hgood : p = 7 ∨ p = 11 ∨ 13 ≤ p) {K : ℤ} (hK : ¬ (p : ℤ) ∣ K)
    (x y z : (ZMod (p^3))ˣ) :
    let B := -1 + (K : ZMod (p^3)) * (p : ZMod (p^3))^2
    (((pick hp K x).val + (pick hp K z).val) ≠ 0) ∧
    (B * (pick hp K y).val + (pick hp K z).val ≠ 0) ∧
    ((pick hp K x).val + B * (pick hp K y).val + (pick hp K z).val ≠ 0) := by
  dsimp only
  have hpz : (p : ℤ) = 7 ∨ (p : ℤ) = 11 ∨ 13 ≤ (p : ℤ) := by exact_mod_cast hgood
  have h := signedLift_avoids_of_good_modulus hpz (sq_pos_of_pos (by exact_mod_cast hp.pos : 0 < (p : ℤ)))
    (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
    (rep_bounds hp hK (reduceSquare p x)) (rep_bounds hp hK (reduceSquare p y))
    (rep_bounds hp hK (reduceSquare p z))
  have nonzero (t : ℤ) (hn : ¬ (p : ℤ)*p^2 ∣ t) : (t : ZMod (p^3)) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd t (p^3)).mp hz
    apply hn
    convert hd using 1; push_cast; ring
  rw [pick_val hp K x, pick_val hp K y, pick_val hp K z]
  exact ⟨by simpa using nonzero _ h.1, by simpa using nonzero _ h.2.1,
    by simpa using nonzero _ h.2.2⟩

theorem pick_avoids {p : ℕ} (hp : p.Prime) (hlarge : 13 ≤ p) {K : ℤ} (hK : ¬ (p : ℤ) ∣ K)
    (x y z : (ZMod (p^3))ˣ) :
    let B := -1 + (K : ZMod (p^3)) * (p : ZMod (p^3))^2
    (((pick hp K x).val + (pick hp K z).val) ≠ 0) ∧
    (B * (pick hp K y).val + (pick hp K z).val ≠ 0) ∧
    ((pick hp K x).val + B * (pick hp K y).val + (pick hp K z).val ≠ 0) :=
  pick_avoids_of_good_modulus hp (Or.inr (Or.inr hlarge)) hK x y z

theorem pick_add_ne_zero {p : ℕ} (hp : p.Prime) (hlarge : 13 ≤ p) {K : ℤ}
    (hK : ¬ (p : ℤ) ∣ K) (x z : (ZMod (p^3))ˣ) :
    (pick hp K x).val + (pick hp K z).val ≠ 0 :=
  (pick_avoids hp hlarge hK x x z).1

theorem pick_mul_add_ne_zero {p : ℕ} (hp : p.Prime) (hlarge : 13 ≤ p) {K : ℤ}
    (hK : ¬ (p : ℤ) ∣ K) (y z : (ZMod (p^3))ˣ) :
    (-1 + (K : ZMod (p^3)) * (p : ZMod (p^3))^2) * (pick hp K y).val +
      (pick hp K z).val ≠ 0 :=
  (pick_avoids hp hlarge hK y y z).2.1

theorem pick_add_mul_add_ne_zero {p : ℕ} (hp : p.Prime) (hlarge : 13 ≤ p) {K : ℤ}
    (hK : ¬ (p : ℤ) ∣ K) (x y z : (ZMod (p^3))ˣ) :
    (pick hp K x).val + (-1 + (K : ZMod (p^3)) * (p : ZMod (p^3))^2) *
      (pick hp K y).val + (pick hp K z).val ≠ 0 :=
  (pick_avoids hp hlarge hK x y z).2.2

/-- The signed representatives give the sections required by the local colouring. -/
theorem cubeSections_of_signedLift {p : ℕ} (hp : p.Prime) (hgood : p = 7 ∨ p = 11 ∨ 13 ≤ p) :
    CubeSections p := by
  apply cube_sections_of_sections hp
  intro K hK
  refine ⟨⟨pick hp (K : ℤ), reduceSquare_pick hp _, fun h => pick_eq_of_reduceSquare_eq hp _ h, ?_⟩⟩
  intro x y z
  have hkz : ¬ (p : ℤ) ∣ (K : ℤ) := fun h => hK (Int.natCast_dvd_natCast.mp h)
  simpa only [Int.cast_natCast] using pick_avoids_of_good_modulus hp hgood hkz x y z

end TruthMines.RadoBoundedness.SingletonTransversals
