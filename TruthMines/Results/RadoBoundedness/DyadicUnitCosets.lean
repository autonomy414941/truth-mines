module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Nat.Totient
public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Odd coefficients in a coset of a subgroup excluding minus one

If the three coefficient units lie in one multiplicative coset modulo `2^m`
and that subgroup excludes `-1`, the valuation modulo `m` and one sign bit
suffice. In particular, the modulus 32 uses ten colours.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- A common dyadic coset for the three coefficients gives an avoiding
colouring with two colours for each valuation residue. -/
theorem avoidsThree_of_dyadic_coset {m : ℕ} (hm : 0 < m) {a b c : ℤ}
    (A B C : (ZMod (2^m))ˣ) (ha : (A : ZMod (2^m)) = a)
    (hb : (B : ZMod (2^m)) = b) (hc : (C : ZMod (2^m)) = c)
    (R : Subgroup (ZMod (2^m))ˣ) (hn : (-1 : (ZMod (2^m))ˣ) ∉ R)
    (hB : B/A ∈ R) (hC : C/A ∈ R) : AvoidsThree a b c (2*m) := by
  classical
  let Q := ZMod (2^m)
  let G := Qˣ ⧸ R
  let φ : Qˣ →* G := QuotientGroup.mk' R
  let neg : G := φ (-1)
  have hn' : neg ≠ 1 := fun h => hn ((QuotientGroup.eq_one_iff _).mp h)
  have ho : orderOf neg ∣ 2 := orderOf_dvd_of_pow_eq_one (by
    change (φ (-1))^2 = 1
    rw [← map_pow]; simp)
  have hd : 2 ∣ orderOf neg := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp ho with h | h
    · exact (hn' (orderOf_eq_one_iff.mp h)).elim
    · rw [h]
  obtain ⟨tag,flip⟩ := cayley_two_coloring_of_even_order hd
  have hb' : φ B = φ A := by
    apply div_eq_one.mp
    rw [← map_div φ B A]
    exact (QuotientGroup.eq_one_iff _).mpr hB
  have hc' : φ C = φ A := by
    apply div_eq_one.mp
    rw [← map_div φ C A]
    exact (QuotientGroup.eq_one_iff _).mpr hC
  let v (n : ℕ) := n.factorization 2
  let u (n : ℕ) : Qˣ := natUnitPart (k := m) (by decide : Nat.Prime 2) n
  let f (n : ℕ) := tag (φ (A*u n))
  let col (n : ℕ) : Fin (2*m) := ⟨2*(v n % m)+(f n).val, by
    have := Nat.mod_lt (v n) hm; have := (f n).isLt; omega⟩
  have same {x y : ℕ} (h : col x = col y) : v x % m = v y % m ∧ f x = f y := by
    have H := congrArg Fin.val h
    change 2*(v x % m)+(f x).val = 2*(v y % m)+(f y).val at H
    have := (f x).isLt; have := (f y).isLt
    exact ⟨by omega, Fin.ext (by omega)⟩
  have opp (X Y : Qˣ) (h : tag (φ X) = tag (φ Y)) : (X : Q) + Y ≠ 0 := by
    intro bad
    have eq : X = -1*Y := Units.ext (by simpa using (eq_neg_of_add_eq_zero_left bad))
    rw [eq, map_mul] at h
    exact flip _ h
  let π : Q →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 hm.ne') (ZMod 2)
  have parity (X : Qˣ) : π (X : Q) = 1 := by
    exact (by decide : ∀ t : ZMod 2, IsUnit t → t = 1) _ (X.isUnit.map π)
  have nonzero (X : Qˣ) : (X : Q) ≠ 0 := by
    intro h
    have H := parity X
    rw [h,map_zero] at H
    exact zero_ne_one H
  refine ⟨col,fun x y z hx hy hz hxy hyz eq => ?_⟩
  obtain ⟨rv,tx⟩ := same hxy
  obtain ⟨rw',ty⟩ := same hyz
  let w := min (v x) (min (v y) (v z))
  have wx : w ≤ v x := min_le_left _ _
  have wy : w ≤ v y := (min_le_right _ _).trans (min_le_left _ _)
  have wz : w ≤ v z := (min_le_right _ _).trans (min_le_right _ _)
  have wr : w % m = v x % m := by
    dsimp only [w]; rcases le_total (v y) (v z) with h | h
    · rw [min_eq_left h]; rcases le_total (v x) (v y) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h,rv]
    · rw [min_eq_right h]; rcases le_total (v x) (v z) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h,rv,rw']
  have powval (s : ℕ) (h : w ≤ s) (hr : w % m = s % m) :
      (2 : Q)^(s-w) = if s=w then 1 else 0 := by
    split_ifs with he
    · simp [he]
    · have H : m ∣ s-w := (Nat.modEq_iff_dvd' h).mp hr
      have hg : m ≤ s-w := Nat.le_of_dvd (by omega) H
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hg
      rw [hj,pow_add,show (2 : Q)^m = 0 by exact_mod_cast ZMod.natCast_self (2^m),zero_mul]
  let rem (n : ℕ) := n / 2 ^ v n
  have strip (n : ℕ) (hw : w ≤ v n) : 2^w * (2^(v n-w)*rem n) = n := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hw]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  have E : a * ((2 : ℤ)^(v x-w)*rem x) + b * (2^(v y-w)*rem y) +
      c * (2^(v z-w)*rem z) = 0 := by
    have X := congrArg (Nat.cast : ℕ → ℤ) (strip x wx)
    have Y := congrArg (Nat.cast : ℕ → ℤ) (strip y wy)
    have Z := congrArg (Nat.cast : ℕ → ℤ) (strip z wz)
    push_cast at X Y Z
    rw [← X, ← Y, ← Z] at eq
    apply (mul_eq_zero.mp ?_).resolve_left (show (2 : ℤ)^w ≠ 0 by positivity)
    linear_combination eq
  have H := congrArg (Int.cast : ℤ → Q) E
  dsimp only [Q] at H
  push_cast at H
  have unit (n : ℕ) (hn : 0<n) : (u n : Q) = rem n := natUnitPart_val (k := m) (by decide : Nat.Prime 2) hn
  rw [← ha,← hb,← hc,← unit x hx,← unit y hy,← unit z hz,
    powval _ wx wr,powval _ wy (wr.trans rv),powval _ wz ((wr.trans rv).trans rw')] at H
  have ht : tag (φ (A*u x)) = tag (φ (B*u y)) ∧ tag (φ (B*u y)) = tag (φ (C*u z)) := by
    simpa only [map_mul,hb',hc',f] using And.intro tx ty
  have mn : v x = w ∨ v y = w ∨ v z = w := by dsimp only [w]; omega
  by_cases ex : v x = w <;> by_cases ey : v y = w <;> by_cases ez : v z = w
  all_goals simp [ex,ey,ez] at H
  · have h := congrArg π H
    simp only [map_add, map_zero, ← Units.val_mul, parity] at h
    exact (by decide : (1:ZMod 2)+1+1 ≠ 0) h
  · exact opp _ _ ht.1 H
  · exact opp _ _ (ht.1.trans ht.2) H
  · exact nonzero A H
  · exact opp _ _ ht.2 H
  · exact nonzero B H
  · exact nonzero C H
  · tauto

/-- The common-coset criterion modulo (32) uses ten colours. -/
theorem minColours_le_10_of_dyadic_coset (a : Fin 3 → ℤ) (A : Fin 3 → (ZMod 32)ˣ)
    (ha : ∀ i, (A i : ZMod 32) = a i) (R : Subgroup (ZMod 32)ˣ)
    (hn : (-1 : (ZMod 32)ˣ) ∉ R) (hB : A 1 / A 0 ∈ R) (hC : A 2 / A 0 ∈ R) :
    minColours a ≤ 10 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (avoidsThree_of_dyadic_coset (m := 5) (by decide)
      (A 0) (A 1) (A 2) (ha 0) (ha 1) (ha 2) R hn hB hC))

/-- Two equal odd residues and a third odd residue distinct from their negative
modulo 32 give an avoiding colouring with ten colours. -/
theorem minColours_le_10_of_dyadic_equal (a : Fin 3 → ℤ)
    (ha : IsUnit (a 0 : ZMod 32)) (hc : IsUnit (a 2 : ZMod 32))
    (hab : (a 0 : ZMod 32) = a 1) (hac : (a 2 : ZMod 32) ≠ -a 0) :
    minColours a ≤ 10 := by
  let u := ha.unit
  let v := hc.unit
  let g := v/u
  have hg : g ≠ -1 := by
    intro h
    have eq : v = (-1 : (ZMod 32)ˣ)*u := by
      simpa [g] using congrArg (fun w : (ZMod 32)ˣ => w*u) h
    have H := congrArg Units.val eq
    apply hac
    simpa [u,v,ha.unit_spec,hc.unit_spec] using H
  have hn : (-1 : (ZMod 32)ˣ) ∉ Subgroup.zpowers g := by
    intro h
    obtain ⟨n,hm,hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp h)
    have hk : ∀ t : (ZMod 32)ˣ, ∀ i : Fin 16, t^i.val = -1 → t = -1 := by decide +kernel
    have bound : orderOf g ≤ 16 := by
      have ord := orderOf_le_card (x := g)
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at ord
      exact ord
    exact hg (hk g ⟨n,(Finset.mem_range.mp hm).trans_le bound⟩ hn)
  apply minColours_le_of_avoids (avoidsColoring_of_avoidsThree (a := a) ?_)
  exact avoidsThree_of_dyadic_coset (m := 5) (by decide) u u v ha.unit_spec
    (ha.unit_spec.trans hab) hc.unit_spec (Subgroup.zpowers g) hn
    (by simp) (Subgroup.mem_zpowers g)

end TruthMines.RadoBoundedness
