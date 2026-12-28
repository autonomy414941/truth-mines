module

public import Mathlib.Data.ZMod.Units
public import TruthMines.Results.RadoBoundedness.SingletonTransversals

/-!
# Colouring from a section of reduction modulo a prime square

Multiplication by the negative normalized second coefficient moves once around
each fibre of reduction from the prime cube to the square. A section chooses
the unique point of each fibre to receive the third tag.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

private theorem diff_of_same_square {p : ℕ} (hp : p.Prime) {x y : (ZMod (p^3))ˣ}
    (h : ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) x =
      ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) y) :
    ∃ l : ZMod (p^3), (x : ZMod (p^3)) - (y : ZMod (p^3)) = (p : ZMod (p^3))^2*l := by
  let _ : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h' := congrArg Units.val h
  simp only [ZMod.unitsMap_val, ← ZMod.natCast_val] at h'
  let a : ℤ := (x : ZMod (p^3)).val
  let b : ℤ := (y : ZMod (p^3)).val
  have hz : ((a-b : ℤ) : ZMod (p^2)) = 0 := by
    simpa [a,b] using sub_eq_zero.mpr h'
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  refine ⟨k, ?_⟩
  have H := congrArg (Int.cast : ℤ → ZMod (p^3)) hk
  simpa [a,b] using H

/-- The map chooses one representative of each fibre and excludes the three
cancellations involving the last variable. -/
structure Section (p : ℕ) (b : ZMod (p^3)) where
  pick : (ZMod (p^3))ˣ → (ZMod (p^3))ˣ
  reduces : ∀ x, ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) (pick x) =
    ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) x
  constant : ∀ {x y}, ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) x =
    ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3)) y → pick x = pick y
  avoids : ∀ x y z, (pick x : ZMod (p^3)) + pick z ≠ 0 ∧ b * pick y + pick z ≠ 0 ∧
    pick x + b * pick y + pick z ≠ 0

/-- A unit section gives the three tags needed by the eleven-colour construction. -/
theorem tags_of_section {p : ℕ} (hp : p.Prime) (K : (ZMod (p^3))ˣ)
    {b : ZMod (p^3)} (hb : b+1 = (p : ZMod (p^3))^2 * (K : ZMod (p^3))) (hbn : b+1 ≠ 0)
    (S : Section p b) : Nonempty (Tags p b) := by
  classical
  let _ : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d : ZMod (p^3) := (p : ZMod (p^3))^2 * (K : ZMod (p^3))
  have hcube : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnil : d^2=0 := by dsimp [d]; linear_combination (p : ZMod (p^3))*((K : ZMod (p^3))^2)*hcube
  let g : (ZMod (p^3))ˣ := ⟨1-d, 1+d, by linear_combination -hnil, by linear_combination -hnil⟩
  have hg : (g : ZMod (p^3)) = -b := by change 1-d = -b; change b+1=d at hb; linear_combination hb
  have hg1 : g ≠ 1 := by
    intro h
    have H := congrArg Units.val h
    rw [hg] at H
    apply hbn
    change -b = 1 at H
    linear_combination -H
  let π := ZMod.unitsMap (pow_dvd_pow p (by decide : 2 ≤ 3))
  have hgπ : π g = 1 := by
    apply Units.ext
    change ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p^2)) (1-d) = 1
    simp only [d, map_sub, map_one, map_mul, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, sub_zero]
  have hpow (n : ℕ) : (↑(g^n) : ZMod (p^3)) = 1-(n : ZMod (p^3))*d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ g n, Units.val_mul, ih]
      change (1-(n : ZMod (p^3))*d)*(1-d) = 1-((n+1 : ℕ) : ZMod (p^3))*d
      push_cast
      linear_combination (n : ZMod (p^3))*hnil
  have orbit (x : (ZMod (p^3))ˣ) : ∃ n : ℕ, g^n * S.pick x = x := by
    obtain ⟨l,hl⟩ := diff_of_same_square hp (S.reduces x).symm
    let q : ZMod (p^3) := -l * ↑(K⁻¹) * ↑((S.pick x)⁻¹)
    refine ⟨q.val, Units.ext ?_⟩
    rw [Units.val_mul, hpow, ZMod.natCast_zmod_val]
    have hK : ((K⁻¹ : (ZMod (p^3))ˣ) : ZMod (p^3)) * K = 1 := Units.inv_mul K
    have hX : (((S.pick x)⁻¹ : (ZMod (p^3))ˣ) : ZMod (p^3)) * S.pick x = 1 := Units.inv_mul _
    dsimp only [q,d]
    linear_combination -hl + (p : ZMod (p^3))^2*l*↑((S.pick x)⁻¹)*(S.pick x : ZMod (p^3))*hK +
      (p : ZMod (p^3))^2*l*hX
  have stable (x : (ZMod (p^3))ˣ) : S.pick (g*x) = S.pick x := by
    apply S.constant
    change π (g*x) = π x
    rw [map_mul, hgπ, one_mul]
  obtain ⟨C, Cstep, Crare⟩ := cayley_three_coloring_of_rep hg1 S.pick orbit stable
  refine ⟨⟨C, ?_, ?_⟩⟩
  · intro x y hxy hc
    have hx : x = g*y := by
      apply Units.ext
      rw [Units.val_mul, hg, neg_mul]
      exact eq_neg_of_add_eq_zero_left hc
    exact Cstep y (hx ▸ hxy)
  · intro x y z hx hy hz
    simpa only [← Crare x hx, ← Crare y hy, ← Crare z hz] using S.avoids x y z

/-- It suffices to construct a section for each lift of a unit coefficient. -/
theorem cube_sections_of_sections {p : ℕ} (hp : p.Prime)
    (sections : ∀ K : ℕ, ¬ p ∣ K →
      Nonempty (Section p (-1+(K : ZMod (p^3))*(p : ZMod (p^3))^2))) : CubeSections p := by
  let _ : NeZero (p^3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro b hk hn
  obtain ⟨k,hk⟩ := hk
  have hp3 : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have kn : ¬p ∣ k.val := by
    rintro ⟨m,hm⟩
    apply hn
    rw [hk, ← ZMod.natCast_zmod_val k, hm, Nat.cast_mul]
    linear_combination (m : ZMod (p^3))*hp3
  have hunit : IsUnit (k.val : ZMod (p^3)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr kn).symm.pow_right _)
  have hb : b = -1+(k.val : ZMod (p^3))*(p : ZMod (p^3))^2 := by
    rw [ZMod.natCast_zmod_val]
    linear_combination hk
  obtain ⟨S⟩ := sections k.val kn
  rw [← hb] at S
  exact tags_of_section hp hunit.unit (by simpa [hunit.unit_spec] using hk) hn S

end TruthMines.RadoBoundedness.SingletonTransversals
