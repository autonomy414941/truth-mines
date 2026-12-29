module

public import TruthMines.Results.RadoBoundedness.ValuationBlocks

/-!
# Digit conditions for angular sections

Two functions on a single digit describe the admissible lifts of every
nonzero angle modulo an arbitrary power. A nonzero first digit uses the
first function. Higher digits use the second function. Below the first
nonzero digit all residues are available.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.SingletonTransversals

/-- The one-digit restrictions. The two mixed restrictions allow the
other summand to start at a strictly lower digit than the given one. -/
structure DigitRules (P : ℤ) where
  f : ℤ → ℤ
  g : ℤ → ℤ
  reflected : ∀ i, 0 ≤ i → i < P → 0 ≤ g i + g (P-1-i) ∧ g i + g (P-1-i) < P
  opposite : ∀ i, 0 < i → i < P → 0 ≤ f i + f (P-i) ∧ f i + f (P-i) ≤ P-2
  triple : ∀ x y z δ, 0 < x → x < P → 0 < y → y < P → 0 < z → z < P →
    P ∣ x+z-y → 0 ≤ δ → δ ≤ 1 → ¬ P ∣ y+f x+f z-f y+δ
  upperSummand : ∀ x y z, 0 ≤ x → x < P → 0 ≤ y → y < P → 0 < z → z < P →
    P ∣ x+z-y → ¬ P ∣ 1+y+g x+f z-g y
  upperSum : ∀ x y z, 0 ≤ x → x < P → 0 < y → y < P → 0 ≤ z → z < P →
    P ∣ x+z+1-y → ¬ P ∣ y+g x+g z-f y

def digitsG {P : ℤ} (D : DigitRules P) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n+1, x => D.g (x%P) + P*digitsG D n (x/P)

def digitLift {P : ℤ} (D : DigitRules P) : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 0
  | n+1, x, a =>
    if x%P = 0 then a%P + P*digitLift D n (x/P) (a/P)
    else D.f (x%P) + P*digitsG D n (x/P)

private lemma digit_split {P : ℤ} (hP : 0 < P) (x : ℤ) :
    ∃ l h : ℤ, 0 ≤ l ∧ l < P ∧ x = l + P*h :=
  ⟨x%P,x/P,Int.emod_nonneg _ hP.ne', Int.emod_lt_of_pos _ hP, (Int.emod_add_mul_ediv _ _).symm⟩

private lemma g_split {P : ℤ} (hP : 0 < P) (D : DigitRules P) (n : ℕ) (l h : ℤ)
    (hl : 0 ≤ l) (hu : l < P) : digitsG D (n+1) (l+P*h) = D.g l + P*digitsG D n h := by
  simp only [digitsG, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl hu,
    Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt hl hu, zero_add]

private lemma f_split_nonzero {P : ℤ} (hP : 0 < P) (D : DigitRules P) (n : ℕ) (l h a : ℤ)
    (hl : 0 < l) (hu : l < P) : digitLift D (n+1) (l+P*h) a = D.f l + P*digitsG D n h := by
  simp only [digitLift, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl.le hu,
    Int.add_mul_ediv_left _ _ hP.ne', Int.ediv_eq_zero_of_lt hl.le hu, zero_add, ite_eq_right_iff.mpr (fun h => (hl.ne' h).elim)]

private lemma f_split_zero {P : ℤ} (hP : 0 < P) (D : DigitRules P) (n : ℕ) (h l a : ℤ)
    (hl : 0 ≤ l) (hu : l < P) :
    digitLift D (n+1) (0+P*h) (l+P*a) = l + P*digitLift D n h a := by
  simp only [digitLift, zero_add, Int.mul_emod_right, ite_true, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hl hu, Int.mul_ediv_cancel_left _ hP.ne', Int.add_mul_ediv_left _ _ hP.ne',
    Int.ediv_eq_zero_of_lt hl hu, zero_add]

private lemma peel {P l h : ℤ} {n : ℕ} (ho : P^(n+1) ∣ l+P*h) :
    ∃ k : ℤ, l = P*k ∧ P^n ∣ h+k := by
  obtain ⟨t,ht⟩ := ho
  refine ⟨P^n*t-h, ?_, ⟨t, by ring⟩⟩
  rw [pow_succ] at ht
  linear_combination ht

private lemma nonzero_upper {P h : ℤ} {n : ℕ} (hu : ¬ P^(n+1) ∣ 0+P*h) : ¬ P^n ∣ h := by
  rintro ⟨k,rfl⟩
  exact hu ⟨k, by ring⟩

private lemma zero_digit {P l k : ℤ} (hp : 0 < P) (h₁ : -P < l) (h₂ : l < P)
    (h : l = P*k) : k = 0 := by
  rcases lt_trichotomy k 0 with h' | h' | h'
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 from by omega) hp.le
    nlinarith
  · exact h'
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k from by omega) hp.le
    nlinarith

private lemma next_digit {P l k : ℤ} (hp : 0 < P) (h₁ : 0 < l) (h₂ : l < 2*P)
    (h : l = P*k) : k = 1 := by
  have e := zero_digit (l := l-P) (k := k-1) hp (by omega) (by omega) (by linear_combination h)
  omega

structure LiftRules {P : ℤ} (D : DigitRules P) (n : ℕ) : Prop where
  binary : ∀ x z a b, ¬ P^n ∣ x → P^n ∣ x+z → ¬ P^n ∣ 1+digitLift D n x a+digitLift D n z b
  triple : ∀ x y z a b c δ, ¬ P^n ∣ x → ¬ P^n ∣ y → ¬ P^n ∣ z →
    P^n ∣ x+z-y → 0 ≤ δ → δ ≤ 1 →
    ¬ P^n ∣ y+digitLift D n x a+digitLift D n z c-digitLift D n y b+δ
  upperSummand : ∀ x y z c, ¬ P^n ∣ z → P^n ∣ x+z-y →
    ¬ P^n ∣ 1+y+digitsG D n x+digitLift D n z c-digitsG D n y
  upperSum : ∀ x y z b, ¬ P^n ∣ y → P^n ∣ x+z+1-y →
    ¬ P^n ∣ y+digitsG D n x+digitsG D n z-digitLift D n y b

private lemma binary_step {P : ℤ} (hP : 0 < P) {D : DigitRules P} {n : ℕ} (ih : LiftRules D n)
    (x z a b : ℤ) (hx : ¬ P^(n+1) ∣ x) (hs : P^(n+1) ∣ x+z) :
    ¬ P^(n+1) ∣ 1+digitLift D (n+1) x a+digitLift D (n+1) z b := by
  obtain ⟨x,X,hx₀,hxP,rfl⟩ := digit_split hP x
  obtain ⟨z,Z,hz₀,hzP,rfl⟩ := digit_split hP z
  obtain ⟨k,hk,H⟩ := peel (P := P) (n := n) (l := x+z) (h := X+Z) (by
    convert hs using 1; ring)
  intro fail
  by_cases xe : x=0
  · subst x
    have ke : k=0 := zero_digit hP (by omega) (by omega) hk
    subst k
    have ze : z=0 := by simpa using hk
    subst z
    obtain ⟨a,A,ha₀,haP,rfl⟩ := digit_split hP a
    obtain ⟨b,B,hb₀,hbP,rfl⟩ := digit_split hP b
    rw [f_split_zero hP D n X a A ha₀ haP, f_split_zero hP D n Z b B hb₀ hbP] at fail
    obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := 1+a+b)
      (h := digitLift D n X A + digitLift D n Z B) (by convert fail using 1; ring)
    have le : l=1 := next_digit hP (by omega) (by omega) hl
    subst l
    exact ih.binary X Z A B (nonzero_upper hx) (by simpa using H) (by convert L using 1; ring)
  · have xp : 0<x := by omega
    have ke : k=1 := next_digit hP (by omega) (by omega) hk
    subst k
    have zp : 0<z := by omega
    rw [f_split_nonzero hP D n x X a xp hxP, f_split_nonzero hP D n z Z b zp hzP] at fail
    obtain ⟨l,hl,_⟩ := peel (P := P) (n := n) (l := 1+D.f x+D.f z)
      (h := digitsG D n X + digitsG D n Z) (by convert fail using 1; ring)
    have op := D.opposite x xp hxP
    rw [show P-x=z from by omega] at op
    have le := zero_digit hP (by omega) (by omega) hl
    subst l
    omega

private lemma upperSummand_step {P : ℤ} (hP : 0 < P) {D : DigitRules P} {n : ℕ} (ih : LiftRules D n)
    (x y z c : ℤ) (hz : ¬ P^(n+1) ∣ z) (hs : P^(n+1) ∣ x+z-y) :
    ¬ P^(n+1) ∣ 1+y+digitsG D (n+1) x+digitLift D (n+1) z c-digitsG D (n+1) y := by
  obtain ⟨x,X,hx₀,hxP,rfl⟩ := digit_split hP x
  obtain ⟨y,Y,hy₀,hyP,rfl⟩ := digit_split hP y
  obtain ⟨z,Z,hz₀,hzP,rfl⟩ := digit_split hP z
  obtain ⟨k,hk,H⟩ := peel (P := P) (n := n) (l := x+z-y) (h := X+Z-Y) (by
    convert hs using 1; ring)
  intro fail
  rw [g_split hP D n x X hx₀ hxP, g_split hP D n y Y hy₀ hyP] at fail
  by_cases ze : z=0
  · subst z
    have ke := zero_digit hP (by omega) (by omega) hk
    subst k
    have xe : x=y := by omega
    subst x
    obtain ⟨c,A,hc₀,hcP,rfl⟩ := digit_split hP c
    rw [f_split_zero hP D n Z c A hc₀ hcP] at fail
    obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := 1+y+c)
      (h := Y+digitsG D n X+digitLift D n Z A-digitsG D n Y) (by convert fail using 1; ring)
    have le := next_digit hP (by omega) (by omega) hl
    subst l
    exact ih.upperSummand X Y Z A (nonzero_upper hz) (by simpa using H) (by convert L using 1; ring)
  · have zp : 0<z := by omega
    rw [f_split_nonzero hP D n z Z c zp hzP] at fail
    obtain ⟨l,hl,_⟩ := peel (P := P) (n := n) (l := 1+y+D.g x+D.f z-D.g y)
      (h := Y+digitsG D n X+digitsG D n Z-digitsG D n Y) (by convert fail using 1; ring)
    exact D.upperSummand x y z hx₀ hxP hy₀ hyP zp hzP ⟨k,hk⟩ ⟨l,hl⟩

private lemma upperSum_step {P : ℤ} (hP : 0 < P) {D : DigitRules P} {n : ℕ} (ih : LiftRules D n)
    (x y z b : ℤ) (hy : ¬ P^(n+1) ∣ y) (hs : P^(n+1) ∣ x+z+1-y) :
    ¬ P^(n+1) ∣ y+digitsG D (n+1) x+digitsG D (n+1) z-digitLift D (n+1) y b := by
  obtain ⟨x,X,hx₀,hxP,rfl⟩ := digit_split hP x
  obtain ⟨y,Y,hy₀,hyP,rfl⟩ := digit_split hP y
  obtain ⟨z,Z,hz₀,hzP,rfl⟩ := digit_split hP z
  obtain ⟨k,hk,H⟩ := peel (P := P) (n := n) (l := x+z+1-y) (h := X+Z-Y) (by
    convert hs using 1; ring)
  intro fail
  rw [g_split hP D n x X hx₀ hxP, g_split hP D n z Z hz₀ hzP] at fail
  by_cases ye : y=0
  · subst y
    have ke := next_digit hP (by omega) (by omega) hk
    subst k
    have op := D.reflected x hx₀ hxP
    rw [show P-1-x=z from by omega] at op
    obtain ⟨b,B,hb₀,hbP,rfl⟩ := digit_split hP b
    rw [f_split_zero hP D n Y b B hb₀ hbP] at fail
    obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := D.g x+D.g z-b)
      (h := Y+digitsG D n X+digitsG D n Z-digitLift D n Y B) (by
        convert fail using 1; ring)
    have le := zero_digit hP (by omega) (by omega) hl
    subst l
    exact ih.upperSum X Y Z B (nonzero_upper hy) (by convert H using 1; ring) (by simpa using L)
  · have yp : 0<y := by omega
    rw [f_split_nonzero hP D n y Y b yp hyP] at fail
    obtain ⟨l,hl,_⟩ := peel (P := P) (n := n) (l := y+D.g x+D.g z-D.f y)
      (h := Y+digitsG D n X+digitsG D n Z-digitsG D n Y) (by convert fail using 1; ring)
    exact D.upperSum x y z hx₀ hxP yp hyP hz₀ hzP ⟨k,hk⟩ ⟨l,hl⟩

private lemma triple_high_summand {P : ℤ} (hP : 0 < P) {D : DigitRules P} {n : ℕ}
    (ih : LiftRules D n) (y X Y Z a b c δ : ℤ) (hy : 0 < y) (hyP : y < P)
    (hz : ¬ P^n ∣ Z) (hs : P^n ∣ X+Z-Y) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ¬ P^(n+1) ∣ y+P*Y+digitLift D (n+1) (y+P*X) a+digitLift D (n+1) (0+P*Z) c-
      digitLift D (n+1) (y+P*Y) b+δ := by
  obtain ⟨c,A,hc₀,hcP,rfl⟩ := digit_split hP c
  rw [f_split_nonzero hP D n y X a hy hyP, f_split_nonzero hP D n y Y b hy hyP,
    f_split_zero hP D n Z c A hc₀ hcP]
  intro fail
  obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := y+c+δ)
    (h := Y+digitsG D n X+digitLift D n Z A-digitsG D n Y) (by convert fail using 1; ring)
  have le := next_digit hP (by omega) (by omega) hl
  subst l
  exact ih.upperSummand X Y Z A hz hs (by convert L using 1; ring)

private lemma triple_step {P : ℤ} (hP : 0 < P) {D : DigitRules P} {n : ℕ} (ih : LiftRules D n)
    (x y z a b c δ : ℤ) (hx : ¬ P^(n+1) ∣ x) (hy : ¬ P^(n+1) ∣ y) (hz : ¬ P^(n+1) ∣ z)
    (hs : P^(n+1) ∣ x+z-y) (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    ¬ P^(n+1) ∣ y+digitLift D (n+1) x a+digitLift D (n+1) z c-digitLift D (n+1) y b+δ := by
  obtain ⟨x,X,hx₀,hxP,rfl⟩ := digit_split hP x
  obtain ⟨y,Y,hy₀,hyP,rfl⟩ := digit_split hP y
  obtain ⟨z,Z,hz₀,hzP,rfl⟩ := digit_split hP z
  obtain ⟨k,hk,H⟩ := peel (P := P) (n := n) (l := x+z-y) (h := X+Z-Y) (by
    convert hs using 1; ring)
  intro fail
  by_cases ye : y = 0
  · subst y
    obtain ⟨b,B,hb₀,hbP,rfl⟩ := digit_split hP b
    rw [f_split_zero hP D n Y b B hb₀ hbP] at fail
    by_cases xe : x = 0
    · subst x
      have ke := zero_digit hP (by omega) (by omega) hk
      subst k
      have ze : z=0 := by omega
      subst z
      obtain ⟨a,A,ha₀,haP,rfl⟩ := digit_split hP a
      obtain ⟨c,T,hc₀,hcP,rfl⟩ := digit_split hP c
      rw [f_split_zero hP D n X a A ha₀ haP, f_split_zero hP D n Z c T hc₀ hcP] at fail
      obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := a+c-b+δ)
        (h := Y+digitLift D n X A+digitLift D n Z T-digitLift D n Y B) (by convert fail using 1; ring)
      have hr : l=0 ∨ l=1 := by
        by_cases h : a+c-b+δ > 0
        · exact .inr (next_digit hP h (by omega) hl)
        · exact .inl (zero_digit hP (by omega) (by omega) hl)
      exact ih.triple X Y Z A B T l (nonzero_upper hx) (nonzero_upper hy) (nonzero_upper hz)
        (by simpa using H) (by omega) (by omega) L
    · have xp : 0<x := by omega
      have ke := next_digit hP (by omega) (by omega) hk
      subst k
      have zp : 0<z := by omega
      rw [f_split_nonzero hP D n x X a xp hxP, f_split_nonzero hP D n z Z c zp hzP] at fail
      obtain ⟨l,hl,L⟩ := peel (P := P) (n := n) (l := D.f x+D.f z-b+δ)
        (h := Y+digitsG D n X+digitsG D n Z-digitLift D n Y B) (by convert fail using 1; ring)
      have op := D.opposite x xp hxP
      rw [show P-x=z from by omega] at op
      have le := zero_digit hP (by omega) (by omega) hl
      subst l
      exact ih.upperSum X Y Z B (nonzero_upper hy) (by convert H using 1; ring) (by simpa using L)
  · have yp : 0<y := by omega
    by_cases xe : x=0
    · subst x
      have ke := zero_digit hP (by omega) (by omega) hk
      subst k
      have ze : z=y := by omega
      subst z
      exact triple_high_summand hP ih y Z Y X c b a δ yp hyP (nonzero_upper hx)
        (by convert H using 1; ring) hd hd' (by convert fail using 1; ring)
    by_cases ze : z=0
    · subst z
      have ke := zero_digit hP (by omega) (by omega) hk
      subst k
      have xe : x=y := by omega
      subst x
      exact triple_high_summand hP ih y X Y Z a b c δ yp hyP (nonzero_upper hz)
        (by simpa using H) hd hd' fail
    have xp : 0<x := by omega
    have zp : 0<z := by omega
    rw [f_split_nonzero hP D n x X a xp hxP, f_split_nonzero hP D n z Z c zp hzP,
      f_split_nonzero hP D n y Y b yp hyP] at fail
    obtain ⟨l,hl,_⟩ := peel (P := P) (n := n) (l := y+D.f x+D.f z-D.f y+δ)
      (h := Y+digitsG D n X+digitsG D n Z-digitsG D n Y) (by convert fail using 1; ring)
    exact D.triple x y z δ xp hxP yp hyP zp hzP ⟨k,hk⟩ hd hd' ⟨l,hl⟩

theorem lift_rules {P : ℤ} (hP : 0 < P) (D : DigitRules P) (n : ℕ) : LiftRules D n := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih => exact ⟨binary_step hP ih, triple_step hP ih, upperSummand_step hP ih, upperSum_step hP ih⟩

lemma adjacent_lifts {P : ℤ} (hP : 0 < P) (D : DigitRules P) (n : ℕ) (x a b : ℤ)
    (hx : ¬ P^n ∣ x) : ¬ P^n ∣ x + digitLift D n x a - digitLift D n x b := by
  induction n generalizing x a b with
  | zero => simp at hx
  | succ n ih =>
    obtain ⟨x,X,hx₀,hxP,rfl⟩ := digit_split hP x
    by_cases xe : x=0
    · subst x
      obtain ⟨a,A,ha₀,haP,rfl⟩ := digit_split hP a
      obtain ⟨b,B,hb₀,hbP,rfl⟩ := digit_split hP b
      rw [f_split_zero hP D n X a A ha₀ haP, f_split_zero hP D n X b B hb₀ hbP]
      intro fail
      obtain ⟨k,hk,H⟩ := peel (P := P) (n := n) (l := a-b)
        (h := X+digitLift D n X A-digitLift D n X B) (by convert fail using 1; ring)
      have ke := zero_digit hP (by omega) (by omega) hk
      subst k
      exact ih X A B (nonzero_upper hx) (by simpa using H)
    · have xp : 0 < x := by omega
      rw [f_split_nonzero hP D n x X a xp hxP, f_split_nonzero hP D n x X b xp hxP]
      simpa using hx

lemma coset_lift {p : ℕ} (hp : p.Prime) (D : DigitRules (p : ℤ)) (n : ℕ) (r a : ℤ) :
    ∃ j : ℤ, (p : ℤ)^n ∣ a-digitLift D n r a-r*j := by
  have hP : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  induction n generalizing r a with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    by_cases hr : (p : ℤ) ∣ r
    · obtain ⟨R,rfl⟩ := hr
      obtain ⟨a,A,ha₀,haP,rfl⟩ := digit_split hP a
      obtain ⟨j,k,hk⟩ := ih R A
      refine ⟨j, k, ?_⟩
      rw [← zero_add ((p : ℤ)*R), f_split_zero hP D n R a A ha₀ haP]
      linear_combination (p : ℤ)*hk
    · have hcop : IsCoprime (p : ℤ) r := by
        apply Int.isCoprime_iff_gcd_eq_one.mpr
        apply hp.coprime_iff_not_dvd.mpr
        exact fun h => hr (Int.natCast_dvd.mpr h)
      obtain ⟨v,w,hw⟩ := hcop.pow_left (m := n+1)
      let L := a-digitLift D (n+1) r a
      exact ⟨w*L, v*L, by dsimp [L]; linear_combination -(a-digitLift D (n+1) r a)*hw⟩

/-- The integer conditions on the angular digits for a section of thickness
determined by the common divisor of the angle and the modulus. -/
structure AngularLifts (q : ℤ) (width : ℤ := q) where
  lift : ℤ → ℤ → ℤ
  hits : ∀ r a, ∃ j : ℤ, q ∣ a-lift r a-r*j
  adjacent : ∀ r a b, ¬ width ∣ r → ¬ q ∣ r+lift r a-lift r b
  binary : ∀ x z a b, ¬ width ∣ x → q ∣ x+z → ¬ q ∣ 1+lift x a+lift z b
  triple : ∀ x y z a b c δ, ¬ width ∣ x → ¬ width ∣ y → ¬ width ∣ z → q ∣ x+z-y → 0 ≤ δ → δ ≤ 1 →
    ¬ q ∣ y+lift x a+lift z c-lift y b+δ

/-- A pair of one-digit functions gives angular lifts at every prime power. -/
def DigitRules.angularLifts {p : ℕ} (hp : p.Prime) (D : DigitRules (p : ℤ)) (n : ℕ) :
    AngularLifts ((p : ℤ)^n) := by
  have hP : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have H := lift_rules hP D n
  exact ⟨digitLift D n, coset_lift hp D n, adjacent_lifts hP D n, H.binary, H.triple⟩

end TruthMines.RadoBoundedness.SingletonTransversals
