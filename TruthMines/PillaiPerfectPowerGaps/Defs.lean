import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

set_option autoImplicit false

namespace TruthMines.PillaiPerfectPowerGaps

/-!
# Pillai's Conjecture on Differences of Perfect Powers: Formulations and Core Equivalences

S. S. Pillai (1931, 1936, 1945) conjectured that in the sequence of perfect powers
`4, 8, 9, 16, 25, 27, 32, 36, ...` (`a^x` with `a ≥ 2, x ≥ 2`, OEIS A001597), consecutive gaps
tend to infinity—equivalently, for every fixed integer `c ≥ 1`, the exponential Diophantine
equation `a^x - b^y = c` (written `b^y + c = a^x` without truncated subtraction) admits only
finitely many integer solutions with `a ≥ 2, b ≥ 2, x ≥ 2, y ≥ 2`.
-/

/-- A natural number `M` is a nontrivial perfect power (OEIS A001597, excluding `1`) if
`M = a^x` for integers `a ≥ 2` and `x ≥ 2`. -/
def IsPerfectPower (M : ℕ) : Prop :=
  ∃ a x : ℕ, 2 ≤ a ∧ 2 ≤ x ∧ a ^ x = M

/-- A 4-tuple `(a, b, x, y)` is a Pillai tuple solution for gap `c` if `a, b, x, y ≥ 2` and
`b^y + c = a^x` (avoiding `ℕ` truncated subtraction). -/
def IsPillaiTuple (c : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (a, b, x, y) := t
  2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ x ∧ 2 ≤ y ∧ b ^ y + c = a ^ x

/-- The set of all Pillai 4-tuple solutions `(a, b, x, y)` for a fixed gap `c`. -/
def pillaiTupleSet (c : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  { t | IsPillaiTuple c t }

/-- The set of all perfect-power pairs `(M, N)` separated by exact gap `c` (`N + c = M`). -/
def pillaiPowerPairSet (c : ℕ) : Set (ℕ × ℕ) :=
  { p | IsPerfectPower p.1 ∧ IsPerfectPower p.2 ∧ p.2 + c = p.1 }

/-- **Pillai's Conjecture (4-tuple formulation, 1936)**:
For every positive integer `c ≥ 1`, `b^y + c = a^x` has only finitely many solutions in integers
`a, b, x, y ≥ 2`. -/
def PillaiTupleConjecture : Prop :=
  ∀ c : ℕ, 1 ≤ c → (pillaiTupleSet c).Finite

/-- **Pillai's Conjecture (perfect-power pair formulation, 1945)**:
For every positive integer `c ≥ 1`, only finitely many pairs of perfect powers `(M, N)` satisfy
`N + c = M`. -/
def PillaiPowerPairConjecture : Prop :=
  ∀ c : ℕ, 1 ≤ c → (pillaiPowerPairSet c).Finite

/-- **Pillai's Conjecture (diverging perfect-power gaps formulation)**:
For every gap bound `C ≥ 1`, only finitely many pairs of distinct perfect powers `(M, N)` have
`N < M` and `M - N ≤ C`. -/
def PerfectPowerGapsTendToInfinity : Prop :=
  ∀ C : ℕ, 1 ≤ C →
    { p : ℕ × ℕ | IsPerfectPower p.1 ∧ IsPerfectPower p.2 ∧ p.2 < p.1 ∧ p.1 - p.2 ≤ C }.Finite

/-- Elementary bound `x < 2^x` for all `x : ℕ`, bounding exponents of a fixed perfect power. -/
theorem lt_two_pow_self : ∀ x : ℕ, x < 2 ^ x
  | 0 => by decide
  | x + 1 => by
      have ih := lt_two_pow_self x
      rw [Nat.pow_succ]
      omega

/-- Helper: `{x : ℕ | x ≤ B}` is finite via `Finset.range (B + 1)`. -/
theorem finite_nat_le (B : ℕ) : { x : ℕ | x ≤ B }.Finite := by
  refine (Finset.range (B + 1)).finite_toSet.subset ?_
  intro x hx
  have hx' : x ≤ B := hx
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hx'))

/-- Helper: Cartesian product of two finite sets is finite. -/
theorem finite_prod_of_finite {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) : (s ×ˢ t).Finite := by
  refine (hs.biUnion fun a _ => ht.image fun b => (a, b)).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact Set.mem_iUnion₂.mpr ⟨a, ha, b, hb, rfl⟩

/-- Helper: any 4-tuple box `a, b, x, y ≤ B` in `ℕ × ℕ × ℕ × ℕ` is finite. -/
theorem finite_quad_box (B : ℕ) :
    { t : ℕ × ℕ × ℕ × ℕ | t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2.1 ≤ B ∧ t.2.2.2 ≤ B }.Finite := by
  have h1 := finite_nat_le B
  have h2 := finite_prod_of_finite h1 h1
  have h3 := finite_prod_of_finite h1 h2
  have h4 := finite_prod_of_finite h1 h3
  refine h4.subset ?_
  rintro ⟨a, b, x, y⟩ ⟨h_a, h_b, h_x, h_y⟩
  exact ⟨h_a, h_b, h_x, h_y⟩

/-- Any fixed integer `M` admits at most finitely many representations `M = a^x` with
`a ≥ 2, x ≥ 2` (specifically `a ≤ M` and `x ≤ M`). -/
theorem representations_of_perfectPower_finite (M : ℕ) :
    { p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ^ p.2 = M }.Finite := by
  have h1 := finite_nat_le M
  refine (finite_prod_of_finite h1 h1).subset ?_
  rintro ⟨a, x⟩ ⟨ha, hx, hpow⟩
  dsimp only at ha hx hpow
  have hx_le : x ≤ M := hpow ▸ le_trans (Nat.le_of_lt (lt_two_pow_self x)) (Nat.pow_le_pow_left ha x)
  have ha_le : a ≤ M := by
    calc
      a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ x := Nat.pow_le_pow_right (by omega) (by omega)
      _ = M := hpow
  exact ⟨ha_le, hx_le⟩

/-- **Equivalence 1**: For every fixed `c : ℕ`, finiteness of Pillai 4-tuples `(a, b, x, y)` is
equivalent to finiteness of perfect-power pairs `(M, N)` with `N + c = M`. -/
theorem pillaiTupleSet_finite_iff_powerPairSet_finite (c : ℕ) :
    (pillaiTupleSet c).Finite ↔ (pillaiPowerPairSet c).Finite := by
  constructor
  · intro hfin
    let proj : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ := fun ⟨a, b, x, y⟩ => (a ^ x, b ^ y)
    refine (hfin.image proj).subset ?_
    rintro ⟨M, N⟩ ⟨⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, rfl⟩, hsum⟩
    exact ⟨(a, b, x, y), ⟨ha, hb, hx, hy, hsum⟩, rfl⟩
  · intro hfin
    let fiber : ℕ × ℕ → Set (ℕ × ℕ × ℕ × ℕ) := fun ⟨M, N⟩ =>
      { t | 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2.1 ∧ 2 ≤ t.2.2.2 ∧
            t.1 ^ t.2.2.1 = M ∧ t.2.1 ^ t.2.2.2 = N }
    have hfib_fin : ∀ p ∈ pillaiPowerPairSet c, (fiber p).Finite := by
      rintro ⟨M, N⟩ _
      let equivMap : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ :=
        fun ⟨⟨a, x⟩, ⟨b, y⟩⟩ => (a, b, x, y)
      have hprod := finite_prod_of_finite
        (representations_of_perfectPower_finite M)
        (representations_of_perfectPower_finite N)
      refine (hprod.image equivMap).subset ?_
      rintro ⟨a, b, x, y⟩ ⟨ha, hb, hx, hy, hM, hN⟩
      exact ⟨((a, x), (b, y)), ⟨⟨ha, hx, hM⟩, ⟨hb, hy, hN⟩⟩, rfl⟩
    refine (hfin.biUnion hfib_fin).subset ?_
    rintro ⟨a, b, x, y⟩ ⟨ha, hb, hx, hy, hsum⟩
    refine Set.mem_iUnion₂.mpr ⟨(a ^ x, b ^ y), ?_, ?_⟩
    · exact ⟨⟨a, x, ha, hx, rfl⟩, ⟨b, y, hb, hy, rfl⟩, hsum⟩
    · exact ⟨ha, hb, hx, hy, rfl, rfl⟩

/-- Non-weakening equivalence between Pillai's 4-tuple and perfect-power pair conjectures. -/
theorem pillaiTupleConjecture_iff_powerPairConjecture :
    PillaiTupleConjecture ↔ PillaiPowerPairConjecture :=
  ⟨fun h c hc => (pillaiTupleSet_finite_iff_powerPairSet_finite c).mp (h c hc),
   fun h c hc => (pillaiTupleSet_finite_iff_powerPairSet_finite c).mpr (h c hc)⟩

/-- **Equivalence 2**: Pillai's fixed-gap conjecture holds for all `c ≥ 1` if and only if
consecutive gaps between perfect powers tend to infinity. -/
theorem pillaiPowerPairConjecture_iff_gapsTendToInfinity :
    PillaiPowerPairConjecture ↔ PerfectPowerGapsTendToInfinity := by
  constructor
  · intro hpair C _
    have hIcc_fin : { c : ℕ | 1 ≤ c ∧ c ≤ C }.Finite :=
      (finite_nat_le C).subset fun _ h => h.2
    have hbi : (⋃ c ∈ { c : ℕ | 1 ≤ c ∧ c ≤ C }, pillaiPowerPairSet c).Finite :=
      hIcc_fin.biUnion fun c hc => hpair c hc.1
    refine hbi.subset ?_
    rintro ⟨M, N⟩ ⟨hM, hN, hlt, hle⟩
    refine Set.mem_iUnion₂.mpr ⟨M - N, ⟨by omega, hle⟩, hM, hN, by omega⟩
  · intro hgaps c hc
    refine (hgaps c hc).subset ?_
    rintro ⟨M, N⟩ ⟨hM, hN, hsum⟩
    exact ⟨hM, hN, by omega, by omega⟩

/-- Full three-way equivalence: `PillaiTupleConjecture ↔ PerfectPowerGapsTendToInfinity`. -/
theorem pillaiTupleConjecture_iff_gapsTendToInfinity :
    PillaiTupleConjecture ↔ PerfectPowerGapsTendToInfinity :=
  pillaiTupleConjecture_iff_powerPairConjecture.trans
    pillaiPowerPairConjecture_iff_gapsTendToInfinity

/-- **Prime-Exponent Reduction**: every Pillai solution `(a, b, x, y)` reduces to a Pillai solution
`(A, B, p, q)` with `p` and `q` prime and `A^p = a^x`, `B^q = b^y`. -/
theorem exists_prime_exponent_reduction {c a b x y : ℕ}
    (hsol : IsPillaiTuple c (a, b, x, y)) :
    ∃ A B p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      IsPillaiTuple c (A, B, p, q) ∧ A ^ p = a ^ x ∧ B ^ q = b ^ y := by
  rcases hsol with ⟨ha, hb, hx, hy, hsum⟩
  set p := x.minFac
  set q := y.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hpx : p ∣ x := Nat.minFac_dvd x
  have hqy : q ∣ y := Nat.minFac_dvd y
  have hx_eq : (x / p) * p = x := Nat.div_mul_cancel hpx
  have hy_eq : (y / q) * q = y := Nat.div_mul_cancel hqy
  have hxp_pos : 1 ≤ x / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpx) hp.pos
  have hyq_pos : 1 ≤ y / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqy) hq.pos
  set A := a ^ (x / p)
  set B := b ^ (y / q)
  have hA_ge : 2 ≤ A := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ a ^ 1 := Nat.pow_le_pow_left ha 1
      _ ≤ a ^ (x / p) := Nat.pow_le_pow_right (by omega) hxp_pos
  have hB_ge : 2 ≤ B := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ b ^ 1 := Nat.pow_le_pow_left hb 1
      _ ≤ b ^ (y / q) := Nat.pow_le_pow_right (by omega) hyq_pos
  have hAp : A ^ p = a ^ x := by rw [← pow_mul, hx_eq]
  have hBq : B ^ q = b ^ y := by rw [← pow_mul, hy_eq]
  refine ⟨A, B, p, q, hp, hq, ⟨hA_ge, hB_ge, hp.two_le, hq.two_le, ?_⟩, hAp, hBq⟩
  rw [hAp, hBq, hsum]

/-- **Unconditional Even-Exponent Height Bound**: whenever `2 ∣ x` and `2 ∣ y` in `b^y + c = a^x`
with `c ≥ 1`, difference-of-squares factorization `(a^(x/2) - b^(y/2)) * (a^(x/2) + b^(y/2)) = c`
forces `2 * a^(x/2) ≤ c + 1` and `4 * a^x ≤ (c + 1)^2`. -/
theorem pillai_even_exponents_height_bound {c a b x y : ℕ}
    (hc : 1 ≤ c) (h2x : 2 ∣ x) (h2y : 2 ∣ y) (hsum : b ^ y + c = a ^ x) :
    2 * a ^ (x / 2) ≤ c + 1 ∧ 4 * a ^ x ≤ (c + 1) ^ 2 := by
  set X := a ^ (x / 2)
  set Y := b ^ (y / 2)
  have hX2 : X ^ 2 = a ^ x := by
    dsimp [X]; rw [← pow_mul, Nat.div_mul_cancel h2x]
  have hY2 : Y ^ 2 = b ^ y := by
    dsimp [Y]; rw [← pow_mul, Nat.div_mul_cancel h2y]
  have hYX : Y < X := by
    by_contra hge
    have hle : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
    omega
  have hfac : (X - Y) * (X + Y) = c := by
    have hsub : X ^ 2 - Y ^ 2 = c := by omega
    rw [Nat.sq_sub_sq, mul_comm] at hsub
    exact hsub
  have h2X : 2 * X ≤ c + 1 := by
    rcases eq_or_lt_of_le (show 1 ≤ X - Y by omega) with heq1 | hgt1
    · have hXY1 : X - Y = 1 := heq1.symm
      rw [hXY1, one_mul] at hfac
      omega
    · have hge2 : 2 ≤ X - Y := hgt1
      have hmul2 : 2 * (X + Y) ≤ c := by
        rw [← hfac]
        exact Nat.mul_le_mul_right (X + Y) hge2
      omega
  refine ⟨h2X, ?_⟩
  calc
    4 * a ^ x = (2 * X) ^ 2 := by rw [← hX2]; ring
    _ ≤ (c + 1) ^ 2 := Nat.pow_le_pow_left h2X 2

/-- **Unconditional Finiteness of the Even-Exponent Pillai Locus**: for every `c ≥ 1`, the set of
all Pillai 4-tuples `(a, b, x, y)` with `2 ∣ x` and `2 ∣ y` is finite. -/
theorem pillai_even_exponents_finite (c : ℕ) (hc : 1 ≤ c) :
    { t ∈ pillaiTupleSet c | 2 ∣ t.2.2.1 ∧ 2 ∣ t.2.2.2 }.Finite := by
  set B := (c + 1) ^ 2
  refine (finite_quad_box B).subset ?_
  rintro ⟨a, b, x, y⟩ ⟨⟨ha, hb, hx, hy, hsum⟩, h2x, h2y⟩
  have h4ax : 4 * a ^ x ≤ B := (pillai_even_exponents_height_bound hc h2x h2y hsum).2
  have hax_le : a ^ x ≤ B := by omega
  have hby_le : b ^ y ≤ B := by omega
  have hx_le : x ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self x))
    (le_trans (Nat.pow_le_pow_left ha x) hax_le)
  have hy_le : y ≤ B := le_trans (Nat.le_of_lt (lt_two_pow_self y))
    (le_trans (Nat.pow_le_pow_left hb y) hby_le)
  have ha_le : a ≤ B := le_trans (by
    calc a = a ^ 1 := (pow_one a).symm
         _ ≤ a ^ x := Nat.pow_le_pow_right (by omega) (by omega)) hax_le
  have hb_le : b ≤ B := le_trans (by
    calc b = b ^ 1 := (pow_one b).symm
         _ ≤ b ^ y := Nat.pow_le_pow_right (by omega) (by omega)) hby_le
  exact ⟨ha_le, hb_le, hx_le, hy_le⟩

/-- **Unbounded Gap Multiplicity Across `c`**: although `pillaiPowerPairSet c` is conjectured
finite for each fixed `c ≥ 1`, there is no uniform upper bound across `c`: for every `m : ℕ`,
at `c = 2^(2*m + 3)` there exists a `Finset (ℕ × ℕ)` of cardinality `m` contained in
`pillaiPowerPairSet c`. -/
theorem exists_finset_subset_pillaiPowerPairSet_card_eq (m : ℕ) :
    ∃ (c : ℕ) (F : Finset (ℕ × ℕ)),
      1 ≤ c ∧ F.card = m ∧ (↑F : Set (ℕ × ℕ)) ⊆ pillaiPowerPairSet c := by
  classical
  set c := 2 ^ (2 * m + 3)
  let pairOf : ℕ → ℕ × ℕ := fun k =>
    ((2 ^ (2 * m + 1 - k) + 2 ^ k) ^ 2, (2 ^ (2 * m + 1 - k) - 2 ^ k) ^ 2)
  have hinj : Set.InjOn pairOf ↑(Finset.range m) := by
    intro i hi j hj heq
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hfst : (2 ^ (2 * m + 1 - i) + 2 ^ i) ^ 2 = (2 ^ (2 * m + 1 - j) + 2 ^ j) ^ 2 :=
      congrArg Prod.fst heq
    have hbase_eq : 2 ^ (2 * m + 1 - i) + 2 ^ i = 2 ^ (2 * m + 1 - j) + 2 ^ j :=
      (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hfst
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hj hi heq.symm hj_lt hi_lt hfst.symm hbase_eq.symm (Ne.symm hne)
        (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
    have hbig : 2 ^ (2 * m + 1 - j) + 2 ^ j < 2 ^ (2 * m + 1 - i) := by
      have he1 : 2 * m + 1 - j + 1 ≤ 2 * m + 1 - i := by omega
      have he2 : j < 2 * m + 1 - j := by omega
      have hp2 : 2 ^ j < 2 ^ (2 * m + 1 - j) := Nat.pow_lt_pow_right (by decide) he2
      have hp1 : 2 * 2 ^ (2 * m + 1 - j) ≤ 2 ^ (2 * m + 1 - i) := by
        calc
          2 * 2 ^ (2 * m + 1 - j) = 2 ^ (2 * m + 1 - j + 1) := by rw [Nat.pow_succ, mul_comm]
          _ ≤ 2 ^ (2 * m + 1 - i) := Nat.pow_le_pow_right (by decide) he1
      omega
    have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  refine ⟨c, (Finset.range m).image pairOf, Nat.one_le_two_pow,
    by rw [Finset.card_image_of_injOn hinj, Finset.card_range], ?_⟩
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, hk_rng, rfl⟩
  have hk : k < m := Finset.mem_range.mp hk_rng
  set U := 2 ^ (2 * m + 1 - k)
  set V := 2 ^ k
  have h4V_le_U : 4 * V ≤ U := by
    have hexp : k + 2 ≤ 2 * m + 1 - k := by omega
    calc
      4 * V = 2 ^ (k + 2) := by dsimp [V]; rw [pow_add]; ring
      _ ≤ U := Nat.pow_le_pow_right (by decide) hexp
  have hV_pos : 1 ≤ V := Nat.one_le_two_pow
  refine ⟨⟨U + V, 2, by omega, le_refl 2, rfl⟩,
          ⟨U - V, 2, by omega, le_refl 2, rfl⟩, ?_⟩
  have hUV_mul : 4 * U * V = c := by
    dsimp [U, V, c]
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_add, ← pow_add]
    congr 1
    omega
  change (U - V) ^ 2 + c = (U + V) ^ 2
  rw [← hUV_mul]
  have hVU : V ≤ U := by omega
  zify [hVU]
  ring

end TruthMines.PillaiPerfectPowerGaps
