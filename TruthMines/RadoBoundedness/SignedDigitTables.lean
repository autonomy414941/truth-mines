import TruthMines.RadoBoundedness.AngularBlockSections

/-!
# Signed angular-digit tables

These finite conditions are evaluated by the kernel. Each successful pair
of tables applies to all singleton exponents in the stated range.
-/

set_option autoImplicit false

namespace TruthMines.RadoBoundedness.SingletonTransversals

private def entry (row : List ℤ) (i : ℤ) := row.getD i.toNat 0

private def Checked (p : ℕ) (F G : List ℤ) : Prop :=
  let f := entry F
  let g := entry G
  (∀ i : Fin p, 0 ≤ g i.val+g (p-1-(i.val : ℤ)) ∧ g i.val+g (p-1-(i.val : ℤ)) < p) ∧
  (∀ i : Fin p, i.val ≠ 0 → 0 ≤ f i.val+f (p-(i.val : ℤ)) ∧ f i.val+f (p-(i.val : ℤ)) ≤ p-2) ∧
  (∀ x y z : Fin p, ∀ c : Fin 2, x.val ≠ 0 → y.val ≠ 0 → z.val ≠ 0 →
    (p : ℤ) ∣ (x.val : ℤ)+z.val-y.val → ¬ (p : ℤ) ∣ (y.val : ℤ)+f x.val+f z.val-f y.val+c.val) ∧
  (∀ x y z : Fin p, z.val ≠ 0 → (p : ℤ) ∣ (x.val : ℤ)+z.val-y.val →
    ¬ (p : ℤ) ∣ 1+(y.val : ℤ)+g x.val+f z.val-g y.val) ∧
  (∀ x y z : Fin p, y.val ≠ 0 → (p : ℤ) ∣ (x.val : ℤ)+z.val+1-y.val →
    ¬ (p : ℤ) ∣ (y.val : ℤ)+g x.val+g z.val-f y.val)

private def checkTables (p : ℕ) (F G : List ℤ) : Bool :=
  let pZ : ℤ := p
  let f (i : ℕ) : ℤ := F.getD i 0
  let g (i : ℕ) : ℤ := G.getD i 0
  let rg := List.range p
  (rg.all fun i => let s := g i + g (p - 1 - i); decide (0 ≤ s ∧ s < pZ)) &&
  (rg.all fun i => i == 0 || let s := f i + f (p - i); decide (0 ≤ s ∧ s ≤ pZ - 2)) &&
  (rg.all fun x => rg.all fun z =>
    let y := (x + z) % p
    let okTri := x == 0 || y == 0 || z == 0 ||
      (let a := (y : ℤ) + f x + f z - f y; a % pZ != 0 && (a + 1) % pZ != 0)
    let okSum := z == 0 || (1 + (y : ℤ) + g x + f z - g y) % pZ != 0
    let y' := (x + z + 1) % p
    let okSum' := y' == 0 || ((y' : ℤ) + g x + g z - f y') % pZ != 0
    okTri && okSum && okSum')

private lemma mod_eq_of_dvd_sub {p x y : ℕ} (hy : y < p) (hd : (p : ℤ) ∣ (x : ℤ) - y) :
    y = x % p := by
  have h : (x : ℤ) % (p : ℤ) = (y : ℤ) % (p : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd hd)
  have hy' : (y : ℤ) % (p : ℤ) = y := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hy)
  rw [hy'] at h
  exact_mod_cast h.symm

private lemma checked_of_checkTables {p : ℕ} {F G : List ℤ} (h : checkTables p F G = true) :
    Checked p F G := by
  simp only [checkTables, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have ent (L : List ℤ) (n : ℕ) : entry L (n : ℤ) = L.getD n 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := h1 i.val i.isLt
    have he : ((p : ℤ) - 1 - i.val).toNat = p - 1 - i.val := by omega
    simpa only [entry, Int.toNat_natCast, he] using hi
  · intro i hi0
    have hi := (h2 i.val i.isLt).resolve_left hi0
    have he : ((p : ℤ) - i.val).toNat = p - i.val := by omega
    simpa only [entry, Int.toNat_natCast, he] using hi
  · intro x y z c hx hy hz hd
    have hy_eq : y.val = (x.val + z.val) % p :=
      mod_eq_of_dvd_sub y.isLt (by push_cast; exact hd)
    have hxz : (((((x.val + z.val) % p : ℕ) : ℤ) + F.getD x.val 0 + F.getD z.val 0 -
        F.getD ((x.val + z.val) % p) 0) % (p : ℤ) ≠ 0 ∧
        ((((x.val + z.val) % p : ℕ) : ℤ) + F.getD x.val 0 + F.getD z.val 0 -
        F.getD ((x.val + z.val) % p) 0 + 1) % (p : ℤ) ≠ 0) := by
      rcases (h3 x.val x.isLt z.val z.isLt).1.1 with ((h0 | h0) | h0) | hok
      · exact (hx h0).elim
      · rw [← hy_eq] at h0; exact (hy h0).elim
      · exact (hz h0).elim
      · exact hok
    rw [hy_eq] at *
    intro hdiv
    have hmod := Int.emod_eq_zero_of_dvd hdiv
    fin_cases c
    · exact hxz.1 (by simpa only [ent, Fin.val_zero, Nat.cast_zero, add_zero] using hmod)
    · exact hxz.2 (by simpa only [ent, Fin.val_one, Nat.cast_one] using hmod)
  · intro x y z hz hd
    have hy_eq : y.val = (x.val + z.val) % p :=
      mod_eq_of_dvd_sub y.isLt (by push_cast; exact hd)
    have hxz := (h3 x.val x.isLt z.val z.isLt).1.2.resolve_left hz
    rw [hy_eq] at *
    intro hdiv
    exact hxz (by simpa only [ent] using Int.emod_eq_zero_of_dvd hdiv)
  · intro x y z hy hd
    have hy_eq : y.val = (x.val + z.val + 1) % p :=
      mod_eq_of_dvd_sub y.isLt (by push_cast; exact hd)
    have hxz := (h3 x.val x.isLt z.val z.isLt).2.resolve_left (by rwa [← hy_eq])
    rw [hy_eq] at *
    intro hdiv
    exact hxz (by simpa only [ent] using Int.emod_eq_zero_of_dvd hdiv)

private def rules {p : ℕ} {F G : List ℤ} (hp : 0 < p) (h : Checked p F G) : DigitRules (p : ℤ) := by
  let rep (x : ℤ) (hx : x < p) : Fin p := ⟨x.toNat, by omega⟩
  have val (x : ℤ) (hx : x<p) (hx₀ : 0≤x) : (((rep x hx).val : ℕ) : ℤ)=x := by
    exact Int.toNat_of_nonneg hx₀
  obtain ⟨sym,opp,tri,summand,sum⟩ := h
  refine ⟨entry F,entry G,?_,?_,?_,?_,?_⟩
  · intro i hi hp
    simpa only [val i hp hi] using sym (rep i hp)
  · intro i hi hp
    simpa only [val i hp hi.le] using opp (rep i hp) (by dsimp [rep]; omega)
  · intro x y z δ h₁ h₂ h₃ h₄ h₅ h₆ hsum hδ hδ'
    let c : Fin 2 := ⟨δ.toNat,by omega⟩
    have hc : (c.val : ℤ)=δ := Int.toNat_of_nonneg hδ
    have H := tri (rep x h₂) (rep y h₄) (rep z h₆) c (by dsimp [rep]; omega)
      (by dsimp [rep]; omega) (by dsimp [rep]; omega)
    simpa only [val x h₂ h₁.le,val y h₄ h₃.le,val z h₆ h₅.le,hc,hsum, true_implies] using H
  · intro x y z h₁ h₂ h₃ h₄ h₅ h₆ hsum
    have H := summand (rep x h₂) (rep y h₄) (rep z h₆) (by dsimp [rep]; omega)
    simpa only [val x h₂ h₁,val y h₄ h₃,val z h₆ h₅.le,hsum, true_implies] using H
  · intro x y z h₁ h₂ h₃ h₄ h₅ h₆ hsum
    have H := sum (rep x h₂) (rep y h₄) (rep z h₆) (by dsimp [rep]; omega)
    simpa only [val x h₂ h₁,val y h₄ h₃.le,val z h₆ h₅,hsum, true_implies] using H

private def f7 : List ℤ := [0, 0, 0, 0, 0, 3, 1]
private def g7 : List ℤ := [0, 0, 0, 0, 4, 1, 2]

private theorem check7 : Checked 7 f7 g7 := checked_of_checkTables (by decide)

/-- Angular digit tables at seven for every singleton exponent. -/
def digitRules_seven : DigitRules 7 := rules (p := 7) (by decide) check7

private def f11 : List ℤ := [0, 2, 5, 8, 5, 4, 3, 4, 0, 2, -2]
private def g11 : List ℤ := [3, 1, 4, 1, 1, 0, -1, -1, -4, -1, -3]

private theorem check11 : Checked 11 f11 g11 := checked_of_checkTables (by decide)

private def f13 : List ℤ := [0, 4, 4, 0, 6, 7, 8, -2, -4, 0, 0, -1, -4]
private def g13 : List ℤ := [10, 10, 2, 11, 10, 11, 0, -11, -10, -11, -2, -10, -10]

private theorem check13 : Checked 13 f13 g13 := checked_of_checkTables (by decide)

private def f17 : List ℤ := [0, 6, 2, 7, 2, 8, 2, 9, 1, 13, 0, 11, 5, 1, -7, 4, -1]
private def g17 : List ℤ := [15, 14, 5, 11, 4, 7, 9, 16, 0, -16, -9, -7, -4, -11, -5, -14, -15]

private theorem check17 : Checked 17 f17 g17 := checked_of_checkTables (by decide)

private def f19 : List ℤ := [0, 7, 14, 1, 18, 10, 12, 0, 17, 13, -10, -15, 6, -10, -9, -7, 15, -3, -3]
private def g19 : List ℤ := [12, 1, 18, 12, 8, 12, 11, 11, 18, 0, -18, -11, -11, -12, -8, -12, -18, -1, -12]

private theorem check19 : Checked 19 f19 g19 := checked_of_checkTables (by decide)

/-- The digit restrictions at eleven, thirteen, seventeen and nineteen. -/
theorem digitRules_of_small_prime {p : ℕ} (hp : p=11 ∨ p=13 ∨ p=17 ∨ p=19) :
    Nonempty (DigitRules (p : ℤ)) := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨rules (by decide) check11⟩
  · exact ⟨rules (by decide) check13⟩
  · exact ⟨rules (by decide) check17⟩
  · exact ⟨rules (by decide) check19⟩

/-- Eleven colours suffice for every singleton exponent at these four primes
whenever three times the pair-sum valuation is at most twice that exponent. -/
theorem minColours_le_11_of_singleton_two_thirds {p : ℕ} (hp : p=11 ∨ p=13 ∨ p=17 ∨ p=19)
    {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a+b ≠ 0)
    (hva : vp p a = 0) (hvb : vp p b = 0) (hvc : 0 < vp p c)
    (hscale : 3 * vp p (a+b) ≤ 2 * vp p c) : minColours ![a,b,c] ≤ 11 := by
  obtain ⟨D⟩ := digitRules_of_small_prime hp
  have prime : p.Prime := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact minColours_le_of_avoids ((avoidsColoring_iff_avoidsThree a b c 11).mpr
    (avoids_of_digit_rules prime D ha hb hc hab hva hvb hvc hscale))

end TruthMines.RadoBoundedness.SingletonTransversals
