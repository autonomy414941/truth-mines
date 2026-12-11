import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Core Definitions and Non-Weakening Reductions for the Perfect Cuboid Problem

Formalizes Euler bricks, primitive Euler bricks, perfect cuboids, and rational perfect cuboids,
together with:
- Euler's reciprocal brick duality `(a, b, c) ↦ (b * c, a * c, a * b)`;
- the non-weakening equivalence between rational perfect cuboids and primitive integer perfect
  cuboids (`exists_rationalPerfectCuboid_iff_primitive`);
- the face-diagonal / space-diagonal Pythagorean relations (`perfectCuboid_diagonal_identities`);
- certified witnesses for Halcke's smallest Euler brick `(44, 117, 240)` and Euler's face cuboid
  `(104, 153, 672)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCuboid

/-- A natural number is a perfect square. -/
def IsNatSquare (n : ℕ) : Prop :=
  ∃ d : ℕ, n = d * d

theorem isNatSquare_iff_sq (n : ℕ) : IsNatSquare n ↔ ∃ d : ℕ, n = d ^ 2 := by
  simp only [IsNatSquare, sq]

theorem isNatSquare_mul {m n : ℕ} (hm : IsNatSquare m) (hn : IsNatSquare n) :
    IsNatSquare (m * n) := by
  rcases hm with ⟨a, rfl⟩
  rcases hn with ⟨b, rfl⟩
  exact ⟨a * b, by ring⟩

theorem isNatSquare_sq (d : ℕ) : IsNatSquare (d ^ 2) :=
  ⟨d, sq d⟩

theorem isNatSquare_of_dvd_sq {m n : ℕ} (hm : 0 < m) (hdvd : m ^ 2 ∣ n) (hsq : IsNatSquare n) :
    IsNatSquare (n / m ^ 2) := by
  rcases hsq with ⟨d, rfl⟩
  have hmd : m ^ 2 ∣ d ^ 2 := by simpa [sq] using hdvd
  have hm_dvd_d : m ∣ d := (Nat.pow_dvd_pow_iff two_ne_zero).mp hmd
  rcases hm_dvd_d with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hmul : (m * k) * (m * k) = m ^ 2 * (k * k) := by ring
  rw [hmul, Nat.mul_div_right _ hm2]

/-- Three natural numbers are coprime as a triple. -/
def IsPrimitiveTriple (a b c : ℕ) : Prop :=
  Nat.gcd a (Nat.gcd b c) = 1

/-- An Euler brick: positive integer edges `(a, b, c)` whose three face diagonals are integers. -/
def IsEulerBrick (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧
    IsNatSquare (a ^ 2 + b ^ 2) ∧
    IsNatSquare (a ^ 2 + c ^ 2) ∧
    IsNatSquare (b ^ 2 + c ^ 2)

/-- A perfect cuboid: an Euler brick whose space diagonal is also an integer. -/
def IsPerfectCuboid (a b c : ℕ) : Prop :=
  IsEulerBrick a b c ∧ IsNatSquare (a ^ 2 + b ^ 2 + c ^ 2)

/-- A primitive perfect cuboid: a perfect cuboid with `gcd(a, b, c) = 1`. -/
def IsPrimitivePerfectCuboid (a b c : ℕ) : Prop :=
  IsPerfectCuboid a b c ∧ IsPrimitiveTriple a b c

/-- A rational perfect cuboid: positive rational edges `(x, y, z)` with rational face and space
diagonals. -/
def IsRationalPerfectCuboid (x y z : ℚ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧
    (∃ d : ℚ, x ^ 2 + y ^ 2 = d ^ 2) ∧
    (∃ d : ℚ, x ^ 2 + z ^ 2 = d ^ 2) ∧
    (∃ d : ℚ, y ^ 2 + z ^ 2 = d ^ 2) ∧
    (∃ g : ℚ, x ^ 2 + y ^ 2 + z ^ 2 = g ^ 2)

/-- Existence of at least one perfect cuboid. -/
def ExistsPerfectCuboid : Prop :=
  ∃ a b c : ℕ, IsPerfectCuboid a b c

/-- The Perfect Cuboid Conjecture: no perfect cuboid exists. -/
def PerfectCuboidConjecture : Prop :=
  ¬ ExistsPerfectCuboid

theorem isEulerBrick_scale {a b c k : ℕ} (hk : 0 < k) (h : IsEulerBrick a b c) :
    IsEulerBrick (k * a) (k * b) (k * c) := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc⟩
  refine ⟨Nat.mul_pos hk ha, Nat.mul_pos hk hb, Nat.mul_pos hk hc, ?_, ?_, ?_⟩
  · have hmul : (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [hmul]
    exact isNatSquare_mul (isNatSquare_sq k) hab
  · have hmul : (k * a) ^ 2 + (k * c) ^ 2 = k ^ 2 * (a ^ 2 + c ^ 2) := by ring
    rw [hmul]
    exact isNatSquare_mul (isNatSquare_sq k) hac
  · have hmul : (k * b) ^ 2 + (k * c) ^ 2 = k ^ 2 * (b ^ 2 + c ^ 2) := by ring
    rw [hmul]
    exact isNatSquare_mul (isNatSquare_sq k) hbc

theorem isPerfectCuboid_scale {a b c k : ℕ} (hk : 0 < k) (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid (k * a) (k * b) (k * c) := by
  refine ⟨isEulerBrick_scale hk h.1, ?_⟩
  have hmul : (k * a) ^ 2 + (k * b) ^ 2 + (k * c) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [hmul]
  exact isNatSquare_mul (isNatSquare_sq k) h.2

theorem isEulerBrick_swap_ab {a b c : ℕ} (h : IsEulerBrick a b c) :
    IsEulerBrick b a c := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc⟩
  refine ⟨hb, ha, hc, ?_, hbc, hac⟩
  simpa [add_comm] using hab

theorem isEulerBrick_swap_bc {a b c : ℕ} (h : IsEulerBrick a b c) :
    IsEulerBrick a c b := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc⟩
  refine ⟨ha, hc, hb, hac, hab, ?_⟩
  simpa [add_comm] using hbc

theorem isPerfectCuboid_swap_ab {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid b a c := by
  refine ⟨isEulerBrick_swap_ab h.1, ?_⟩
  have heq : b ^ 2 + a ^ 2 + c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ring
  rw [heq]
  exact h.2

theorem isPerfectCuboid_swap_bc {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    IsPerfectCuboid a c b := by
  refine ⟨isEulerBrick_swap_bc h.1, ?_⟩
  have heq : a ^ 2 + c ^ 2 + b ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by ring
  rw [heq]
  exact h.2

theorem isPrimitiveTriple_swap_ab {a b c : ℕ} (h : IsPrimitiveTriple a b c) :
    IsPrimitiveTriple b a c := by
  unfold IsPrimitiveTriple at *
  have h1 : Nat.gcd b (Nat.gcd a c) = Nat.gcd a (Nat.gcd b c) := by
    rw [Nat.gcd_left_comm]
  rw [h1, h]

theorem isPrimitiveTriple_swap_bc {a b c : ℕ} (h : IsPrimitiveTriple a b c) :
    IsPrimitiveTriple a c b := by
  unfold IsPrimitiveTriple at *
  rw [Nat.gcd_comm c b, h]

/-- Euler's reciprocal duality: if `(a, b, c)` is an Euler brick, then `(b * c, a * c, a * b)`
is also an Euler brick. -/
theorem isEulerBrick_reciprocal_dual {a b c : ℕ} (h : IsEulerBrick a b c) :
    IsEulerBrick (b * c) (a * c) (a * b) := by
  rcases h with ⟨ha, hb, hc, hab, hac, hbc⟩
  refine ⟨Nat.mul_pos hb hc, Nat.mul_pos ha hc, Nat.mul_pos ha hb, ?_, ?_, ?_⟩
  · have heq : (b * c) ^ 2 + (a * c) ^ 2 = c ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [heq]
    exact isNatSquare_mul (isNatSquare_sq c) hab
  · have heq : (b * c) ^ 2 + (a * b) ^ 2 = b ^ 2 * (a ^ 2 + c ^ 2) := by ring
    rw [heq]
    exact isNatSquare_mul (isNatSquare_sq b) hac
  · have heq : (a * c) ^ 2 + (a * b) ^ 2 = a ^ 2 * (b ^ 2 + c ^ 2) := by ring
    rw [heq]
    exact isNatSquare_mul (isNatSquare_sq a) hbc

/-- Pythagorean identities linking the face diagonals `dab, dac, dbc` and space diagonal `g`
of any perfect cuboid. -/
theorem perfectCuboid_diagonal_identities {a b c dab dac dbc g : ℕ}
    (hab : a ^ 2 + b ^ 2 = dab ^ 2) (hac : a ^ 2 + c ^ 2 = dac ^ 2)
    (hbc : b ^ 2 + c ^ 2 = dbc ^ 2) (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2) :
    dab ^ 2 + c ^ 2 = g ^ 2 ∧
    dac ^ 2 + b ^ 2 = g ^ 2 ∧
    dbc ^ 2 + a ^ 2 = g ^ 2 ∧
    dab ^ 2 + dac ^ 2 + dbc ^ 2 = 2 * g ^ 2 := by
  omega

private theorem rat_den_eq_one_of_sq_eq_int {q : ℚ} {n : ℤ} (hq : q ^ 2 = (n : ℚ)) :
    q.den = 1 := by
  have hmul : q.num ^ 2 = n * (q.den : ℤ) ^ 2 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (n : ℚ) := by rwa [hq_eq]
    have h2 : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
      field_simp at h1
      linarith
    exact_mod_cast h2
  have hnat : q.num.natAbs ^ 2 = n.natAbs * q.den ^ 2 := by
    have h := congrArg Int.natAbs hmul
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) :=
    (q.reduced.symm.pow 2 2)
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 * 1 := by
    refine ⟨n.natAbs, ?_⟩
    linarith
  have hdvd_one : q.den ^ 2 ∣ 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hden_sq : q.den ^ 2 = 1 := Nat.dvd_one.mp hdvd_one
  exact Nat.eq_one_of_mul_eq_one_left (by rw [← sq]; exact hden_sq)

private theorem isNatSquare_of_rat_sq_add {a b : ℕ} (hq : ∃ d : ℚ, (a : ℚ) ^ 2 + (b : ℚ) ^ 2 = d ^ 2) :
    IsNatSquare (a ^ 2 + b ^ 2) := by
  rcases hq with ⟨d, hd⟩
  have hd2 : d ^ 2 = (((a ^ 2 + b ^ 2 : ℕ) : ℤ) : ℚ) := by
    push_cast
    linarith
  have hden : d.den = 1 := rat_den_eq_one_of_sq_eq_int hd2
  have hnum : d.num ^ 2 = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) := by
    have hq_eq : (d.num : ℚ) / (d.den : ℚ) = d := Rat.num_div_den d
    rw [hden] at hq_eq
    simp only [Nat.cast_one, div_one] at hq_eq
    have hq2 : ((d.num : ℚ) ^ 2) = (((a ^ 2 + b ^ 2 : ℕ) : ℤ) : ℚ) := by
      rw [hq_eq]
      exact hd2
    exact_mod_cast hq2
  refine ⟨d.num.natAbs, ?_⟩
  have hab : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (d.num.natAbs : ℤ) * (d.num.natAbs : ℤ) := by
    rw [← hnum, sq]; exact (Int.natAbs_mul_self).symm
  exact_mod_cast hab

private theorem isNatSquare_of_rat_sq_add_three {a b c : ℕ}
    (hq : ∃ g : ℚ, (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = g ^ 2) :
    IsNatSquare (a ^ 2 + b ^ 2 + c ^ 2) := by
  rcases hq with ⟨g, hg⟩
  have hg2 : g ^ 2 = (((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ℤ) : ℚ) := by
    push_cast
    linarith
  have hden : g.den = 1 := rat_den_eq_one_of_sq_eq_int hg2
  have hnum : g.num ^ 2 = ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ℤ) := by
    have hq_eq : (g.num : ℚ) / (g.den : ℚ) = g := Rat.num_div_den g
    rw [hden] at hq_eq
    simp only [Nat.cast_one, div_one] at hq_eq
    have hq2 : ((g.num : ℚ) ^ 2) = (((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ℤ) : ℚ) := by
      rw [hq_eq]
      exact hg2
    exact_mod_cast hq2
  refine ⟨g.num.natAbs, ?_⟩
  have habc : ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ℤ) = (g.num.natAbs : ℤ) * (g.num.natAbs : ℤ) := by
    rw [← hnum, sq]; exact (Int.natAbs_mul_self).symm
  exact_mod_cast habc

private theorem isPerfectCuboid_of_rat_mul_den {x y z : ℚ} (h : IsRationalPerfectCuboid x y z) :
    ∃ a b c : ℕ, IsPerfectCuboid a b c := by
  rcases h with ⟨hx, hy, hz, hab, hac, hbc, hg⟩
  let D : ℕ := x.den * y.den * z.den
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos x.pos y.pos) z.pos
  let a : ℕ := (x.num * (y.den * z.den : ℕ)).natAbs
  let b : ℕ := (y.num * (x.den * z.den : ℕ)).natAbs
  let c : ℕ := (z.num * (x.den * y.den : ℕ)).natAbs
  have ha_pos : 0 < a := by
    have hxnum : 0 < x.num := Rat.num_pos.mpr hx
    have hmul : 0 < x.num * ((y.den * z.den : ℕ) : ℤ) :=
      Int.mul_pos hxnum (Int.natCast_pos.mpr (Nat.mul_pos y.pos z.pos))
    exact Int.natAbs_pos.mpr (ne_of_gt hmul)
  have hb_pos : 0 < b := by
    have hynum : 0 < y.num := Rat.num_pos.mpr hy
    have hmul : 0 < y.num * ((x.den * z.den : ℕ) : ℤ) :=
      Int.mul_pos hynum (Int.natCast_pos.mpr (Nat.mul_pos x.pos z.pos))
    exact Int.natAbs_pos.mpr (ne_of_gt hmul)
  have hc_pos : 0 < c := by
    have hznum : 0 < z.num := Rat.num_pos.mpr hz
    have hmul : 0 < z.num * ((x.den * y.den : ℕ) : ℤ) :=
      Int.mul_pos hznum (Int.natCast_pos.mpr (Nat.mul_pos x.pos y.pos))
    exact Int.natAbs_pos.mpr (ne_of_gt hmul)
  have ha_rat : (a : ℚ) = (D : ℚ) * x := by
    have hxnum : 0 ≤ x.num := le_of_lt (Rat.num_pos.mpr hx)
    have hprod : 0 ≤ x.num * ((y.den * z.den : ℕ) : ℤ) :=
      mul_nonneg hxnum (Int.natCast_nonneg _)
    have hna : (a : ℤ) = x.num * ((y.den * z.den : ℕ) : ℤ) := Int.natAbs_of_nonneg hprod
    have hnaq : (a : ℚ) = (x.num : ℚ) * ((y.den : ℚ) * (z.den : ℚ)) := by
      exact_mod_cast hna
    have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    rw [hnaq]
    conv_rhs => rw [hx_eq]
    dsimp [D]
    push_cast
    field_simp
  have hb_rat : (b : ℚ) = (D : ℚ) * y := by
    have hynum : 0 ≤ y.num := le_of_lt (Rat.num_pos.mpr hy)
    have hprod : 0 ≤ y.num * ((x.den * z.den : ℕ) : ℤ) :=
      mul_nonneg hynum (Int.natCast_nonneg _)
    have hnb : (b : ℤ) = y.num * ((x.den * z.den : ℕ) : ℤ) := Int.natAbs_of_nonneg hprod
    have hnbq : (b : ℚ) = (y.num : ℚ) * ((x.den : ℚ) * (z.den : ℚ)) := by
      exact_mod_cast hnb
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hden_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    rw [hnbq]
    conv_rhs => rw [hy_eq]
    dsimp [D]
    push_cast
    field_simp
  have hc_rat : (c : ℚ) = (D : ℚ) * z := by
    have hznum : 0 ≤ z.num := le_of_lt (Rat.num_pos.mpr hz)
    have hprod : 0 ≤ z.num * ((x.den * y.den : ℕ) : ℤ) :=
      mul_nonneg hznum (Int.natCast_nonneg _)
    have hnc : (c : ℤ) = z.num * ((x.den * y.den : ℕ) : ℤ) := Int.natAbs_of_nonneg hprod
    have hncq : (c : ℚ) = (z.num : ℚ) * ((x.den : ℚ) * (y.den : ℚ)) := by
      exact_mod_cast hnc
    have hz_eq : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
    have hden_ne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    rw [hncq]
    conv_rhs => rw [hz_eq]
    dsimp [D]
    push_cast
    field_simp
  refine ⟨a, b, c, ⟨ha_pos, hb_pos, hc_pos, ?_, ?_, ?_⟩, ?_⟩
  · apply isNatSquare_of_rat_sq_add
    rcases hab with ⟨d, hd⟩
    refine ⟨(D : ℚ) * d, ?_⟩
    rw [ha_rat, hb_rat]
    linear_combination (D : ℚ) ^ 2 * hd
  · apply isNatSquare_of_rat_sq_add
    rcases hac with ⟨d, hd⟩
    refine ⟨(D : ℚ) * d, ?_⟩
    rw [ha_rat, hc_rat]
    linear_combination (D : ℚ) ^ 2 * hd
  · apply isNatSquare_of_rat_sq_add
    rcases hbc with ⟨d, hd⟩
    refine ⟨(D : ℚ) * d, ?_⟩
    rw [hb_rat, hc_rat]
    linear_combination (D : ℚ) ^ 2 * hd
  · apply isNatSquare_of_rat_sq_add_three
    rcases hg with ⟨g, hg'⟩
    refine ⟨(D : ℚ) * g, ?_⟩
    rw [ha_rat, hb_rat, hc_rat]
    linear_combination (D : ℚ) ^ 2 * hg'

private theorem isPrimitivePerfectCuboid_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    ∃ a' b' c' : ℕ, IsPrimitivePerfectCuboid a' b' c' := by
  let g : ℕ := Nat.gcd a (Nat.gcd b c)
  have ha_pos : 0 < a := h.1.1
  have hb_pos : 0 < b := h.1.2.1
  have hc_pos : 0 < c := h.1.2.2.1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha_pos
  have hga : g ∣ a := Nat.gcd_dvd_left a _
  have hgbc : g ∣ Nat.gcd b c := Nat.gcd_dvd_right a _
  have hgb : g ∣ b := dvd_trans hgbc (Nat.gcd_dvd_left b c)
  have hgc : g ∣ c := dvd_trans hgbc (Nat.gcd_dvd_right b c)
  rcases hga with ⟨a', ha'⟩
  rcases hgb with ⟨b', hb'⟩
  rcases hgc with ⟨c', hc'⟩
  have ha'_pos : 0 < a' := by
    by_contra h0
    have h0' : a' = 0 := by omega
    rw [h0', mul_zero] at ha'
    omega
  have hb'_pos : 0 < b' := by
    by_contra h0
    have h0' : b' = 0 := by omega
    rw [h0', mul_zero] at hb'
    omega
  have hc'_pos : 0 < c' := by
    by_contra h0
    have h0' : c' = 0 := by omega
    rw [h0', mul_zero] at hc'
    omega
  have hg2_ab : g ^ 2 ∣ a ^ 2 + b ^ 2 := by
    rw [ha', hb']
    refine ⟨a' ^ 2 + b' ^ 2, ?_⟩
    ring
  have hg2_ac : g ^ 2 ∣ a ^ 2 + c ^ 2 := by
    rw [ha', hc']
    refine ⟨a' ^ 2 + c' ^ 2, ?_⟩
    ring
  have hg2_bc : g ^ 2 ∣ b ^ 2 + c ^ 2 := by
    rw [hb', hc']
    refine ⟨b' ^ 2 + c' ^ 2, ?_⟩
    ring
  have hg2_abc : g ^ 2 ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [ha', hb', hc']
    refine ⟨a' ^ 2 + b' ^ 2 + c' ^ 2, ?_⟩
    ring
  have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
  have hab_div : a' ^ 2 + b' ^ 2 = (a ^ 2 + b ^ 2) / g ^ 2 := by
    have hmul : a ^ 2 + b ^ 2 = g ^ 2 * (a' ^ 2 + b' ^ 2) := by rw [ha', hb']; ring
    rw [hmul, Nat.mul_div_right _ hg2_pos]
  have hac_div : a' ^ 2 + c' ^ 2 = (a ^ 2 + c ^ 2) / g ^ 2 := by
    have hmul : a ^ 2 + c ^ 2 = g ^ 2 * (a' ^ 2 + c' ^ 2) := by rw [ha', hc']; ring
    rw [hmul, Nat.mul_div_right _ hg2_pos]
  have hbc_div : b' ^ 2 + c' ^ 2 = (b ^ 2 + c ^ 2) / g ^ 2 := by
    have hmul : b ^ 2 + c ^ 2 = g ^ 2 * (b' ^ 2 + c' ^ 2) := by rw [hb', hc']; ring
    rw [hmul, Nat.mul_div_right _ hg2_pos]
  have habc_div : a' ^ 2 + b' ^ 2 + c' ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) / g ^ 2 := by
    have hmul : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2) := by
      rw [ha', hb', hc']; ring
    rw [hmul, Nat.mul_div_right _ hg2_pos]
  have hprim : IsPrimitiveTriple a' b' c' := by
    unfold IsPrimitiveTriple
    have hmul_gcd : g * Nat.gcd a' (Nat.gcd b' c') = g := by
      calc
        g * Nat.gcd a' (Nat.gcd b' c')
          = Nat.gcd (g * a') (g * Nat.gcd b' c') := (Nat.gcd_mul_left g a' _).symm
        _ = Nat.gcd (g * a') (Nat.gcd (g * b') (g * c')) := by rw [Nat.gcd_mul_left g b' c']
        _ = g := by rw [← ha', ← hb', ← hc']
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul_gcd)
  refine ⟨a', b', c', ⟨⟨ha'_pos, hb'_pos, hc'_pos, ?_, ?_, ?_⟩, ?_⟩, hprim⟩
  · rw [hab_div]; exact isNatSquare_of_dvd_sq hg_pos hg2_ab h.1.2.2.2.1
  · rw [hac_div]; exact isNatSquare_of_dvd_sq hg_pos hg2_ac h.1.2.2.2.2.1
  · rw [hbc_div]; exact isNatSquare_of_dvd_sq hg_pos hg2_bc h.1.2.2.2.2.2
  · rw [habc_div]; exact isNatSquare_of_dvd_sq hg_pos hg2_abc h.2

/-- **Non-Weakening Rational-to-Primitive Equivalence**: A rational perfect cuboid exists if and
only if a primitive integer perfect cuboid exists. -/
theorem exists_rationalPerfectCuboid_iff_primitive :
    (∃ x y z : ℚ, IsRationalPerfectCuboid x y z) ↔
      (∃ a b c : ℕ, IsPrimitivePerfectCuboid a b c) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    rcases isPerfectCuboid_of_rat_mul_den h with ⟨a, b, c, hpc⟩
    exact isPrimitivePerfectCuboid_of_isPerfectCuboid hpc
  · rintro ⟨a, b, c, ⟨⟨ha, hb, hc, hab, hac, hbc⟩, hg⟩, _⟩
    refine ⟨a, b, c, Nat.cast_pos.mpr ha, Nat.cast_pos.mpr hb, Nat.cast_pos.mpr hc, ?_, ?_, ?_, ?_⟩
    · rcases hab with ⟨d, hd⟩; exact ⟨d, by exact_mod_cast (by simpa [sq] using hd)⟩
    · rcases hac with ⟨d, hd⟩; exact ⟨d, by exact_mod_cast (by simpa [sq] using hd)⟩
    · rcases hbc with ⟨d, hd⟩; exact ⟨d, by exact_mod_cast (by simpa [sq] using hd)⟩
    · rcases hg with ⟨g, hg'⟩; exact ⟨g, by exact_mod_cast (by simpa [sq] using hg')⟩

/-- Halcke's smallest primitive Euler brick `(44, 117, 240)` is an Euler brick but not a perfect
cuboid (`44^2 + 117^2 + 240^2 = 73225`, strictly between `270^2` and `271^2`). -/
theorem halcke_euler_brick :
    IsEulerBrick 44 117 240 ∧ IsPrimitiveTriple 44 117 240 ∧ ¬ IsPerfectCuboid 44 117 240 := by
  refine ⟨⟨by omega, by omega, by omega, ⟨125, by norm_num⟩, ⟨244, by norm_num⟩, ⟨267, by norm_num⟩⟩,
    ?_, ?_⟩
  · unfold IsPrimitiveTriple; decide
  · rintro ⟨_, ⟨g, hg⟩⟩
    have hg_sq : g * g = 73225 := by omega
    have hlo : 270 < g := by nlinarith
    have hhi : g < 271 := by nlinarith
    omega

/-- Euler's almost-perfect face cuboid `(104, 153, 672)`: all three edges, two face diagonals
(`185`, `680`), and the space diagonal (`697`) are integers, while `153^2 + 672^2 = 474993`
lies strictly between `689^2` and `690^2`. -/
theorem euler_face_cuboid :
    IsNatSquare (104 ^ 2 + 153 ^ 2) ∧
    IsNatSquare (104 ^ 2 + 672 ^ 2) ∧
    IsNatSquare (104 ^ 2 + 153 ^ 2 + 672 ^ 2) ∧
    ¬ IsNatSquare (153 ^ 2 + 672 ^ 2) := by
  refine ⟨⟨185, by norm_num⟩, ⟨680, by norm_num⟩, ⟨697, by norm_num⟩, ?_⟩
  rintro ⟨d, hd⟩
  have hd_sq : d * d = 474993 := by omega
  have hlo : 689 < d := by nlinarith
  have hhi : d < 690 := by nlinarith
  omega

end TruthMines.PerfectCuboid
