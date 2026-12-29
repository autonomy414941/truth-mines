module

public import TruthMines.Results.RadoBoundedness.CubicTorusResidues
public import TruthMines.Results.RadoBoundedness.PadicColoring

/-!
# Nine colours from a coefficient ratio of order three

Suppose two coefficients coincide modulo a prime exceeding seven. If the
negative ratio of the third coefficient to either equal coefficient is a
nontrivial cubic root of unity, nine colours suffice. The colouring uses the
leading unit residue independent of its valuation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-- A colouring of the first unit digit that excludes all nonzero zero-padded
solutions lifts to an avoiding colouring of positive integers. -/
theorem avoidsThree_of_first_digit {p M : ℕ} (hp : p.Prime) {a b c : ℤ}
    (f : ZMod p → Fin M)
    (hf : ∀ k : Fin M, ∀ x y z : ZMod p,
      (x = 0 ∨ f x = k) → (y = 0 ∨ f y = k) → (z = 0 ∨ f z = k) →
      (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ZMod p)*x + b*y + c*z ≠ 0) :
    AvoidsThree a b c M := by
  let v (n : ℕ) := n.factorization p
  let u (n : ℕ) := n / p^v n
  let col (n : ℕ) := f (u n)
  refine ⟨col,fun x y z hx hy hz hxy hyz heq => ?_⟩
  let m := min (v x) (min (v y) (v z))
  have mx : m ≤ v x := by dsimp [m]; omega
  have my : m ≤ v y := by dsimp [m]; omega
  have mz : m ≤ v z := by dsimp [m]; omega
  have mm : m = v x ∨ m = v y ∨ m = v z := by dsimp [m]; omega
  let w (n : ℕ) := p^(v n-m)*u n
  have strip (n : ℕ) (hn : m ≤ v n) : p^m*w n = n := by
    dsimp [w]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have reduced : a * w x + b * w y + c * w z = 0 := by
    have sx := congrArg (fun n : ℕ => (n : ℤ)) (strip x mx)
    have sy := congrArg (fun n : ℕ => (n : ℤ)) (strip y my)
    have sz := congrArg (fun n : ℕ => (n : ℤ)) (strip z mz)
    push_cast at sx sy sz
    rw [← sx, ← sy, ← sz] at heq
    have hprod : (p : ℤ)^m * (a*w x+b*w y+c*w z) = 0 := by
      ring_nf at heq ⊢
      exact heq
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have subterm (n : ℕ) (hn : m ≤ v n) :
      (w n : ZMod p) = 0 ∨ f (w n) = col n := by
    by_cases h : m = v n
    · right
      simp [col,w,h]
    · left
      have dvd : p ∣ w n := dvd_mul_of_dvd_left (dvd_pow_self p (by omega : v n - m ≠ 0)) _
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  have nonzero (n : ℕ) (hn : 0 < n) (hv : m = v n) : (w n : ZMod p) ≠ 0 := by
    have hd : ¬ p ∣ u n := Nat.not_dvd_ordCompl hp hn.ne'
    simpa [w,hv,ZMod.natCast_eq_zero_iff] using hd
  have all := hf (col y) (w x) (w y) (w z)
    ((subterm x mx).imp_right (fun h => h.trans hxy)) (subterm y my)
    ((subterm z mz).imp_right (fun h => h.trans hyz.symm))
    (mm.imp (nonzero x hx) (Or.imp (nonzero y hy) (nonzero z hz)))
  exact all (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) reduced)

/-- A nontrivial cubic-root ratio at a prime exceeding seven gives nine
colours. The coefficient hypotheses use integral divisibility. -/
theorem avoidsThree_nine_of_cubic_ratio {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    {a b c : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : (p : ℤ) ∣ a-b)
    (hc : (p : ℤ) ∣ c^2-a*c+a^2) : AvoidsThree a b c 9 := by
  let : Fact p.Prime := ⟨hp⟩
  have nz : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have eqab : (a : ZMod p) = b := by
    apply sub_eq_zero.mp
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hb
  have norm : (c : ZMod p)^2-a*c+a^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
  let L : ZMod p := -c/a
  have hLa : L*a = -c := div_mul_cancel₀ _ nz
  have hL : L^2+L+1 = 0 := by
    have h : (L^2+L+1)*a^2 = 0 := by
      linear_combination (L*a-c+a)*hLa + norm
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ nz)
  obtain ⟨f,hf⟩ := CubicTorus.angular hp hlarge hL
  apply avoidsThree_of_first_digit hp f
  intro k x y z hx hy hz hn heq
  apply hf k x y z hx hy hz hn
  rw [← eqab] at heq
  apply mul_right_cancel₀ nz
  linear_combination heq - z*hLa

theorem minColours_le_nine_of_cubic_ratio {p : ℕ} (hp : p.Prime) (hlarge : 7 < p)
    (a : Fin 3 → ℤ) (ha : ¬ (p : ℤ) ∣ a 0) (hb : (p : ℤ) ∣ a 0-a 1)
    (hc : (p : ℤ) ∣ (a 2)^2-a 0*a 2+(a 0)^2) : minColours a ≤ 9 :=
  minColours_le_of_avoids (avoidsColoring_of_avoidsThree
    (avoidsThree_nine_of_cubic_ratio hp hlarge ha hb hc))

end TruthMines.RadoBoundedness
