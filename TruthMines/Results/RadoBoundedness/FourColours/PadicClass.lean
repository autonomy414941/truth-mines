module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import TruthMines.Results.RadoBoundedness.PadicColoring
public import TruthMines.Results.RadoBoundedness.FourColours.Basic

/-!
# Colourings by `p`-adic Classes: a Checkable Certificate

Fix a prime `p`, a period `m ≥ 1` and a precision `k ≥ 1`. The class of a positive integer `n` is
`(v_p(n) mod m, (n / p ^ v_p(n)) mod p ^ k)`, and a table gives each class one of four colours.
`padicCheck` is a `Bool`-valued test on the table. `padicColour_not_monochromatic` proves that
under a table passing it no positive solution of `a x + b y = c z` is monochromatic, and
`fourGood_of_padicCheck` restates this as `FourGood a b c`.

Why finitely many cases suffice. Write `a = p ^ va * a'`, `x = p ^ vx * ux` and so on, with
`a'`, `ux`, … prime to `p`. In a solution, the least of `va + vx`, `vb + vy`, `vc + vz` is attained
at least twice (`padic_three_cases`). After division by that power of `p`, the equation reads
`a' ux + b' uy = p ^ d * c' uz` or one of its two analogues with `p ^ d` on another term. Modulo
`p ^ k`, two of the unit parts then determine the third, the class of the least valuation runs over
one period, and `d` matters only through `d mod m` and `p ^ d mod p ^ k`, so `d < k + m` covers
every case (`exists_gap_rep`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

/-! ## The colouring and the test -/

/-- Colour, in `{0, 1, 2, 3}`, of the class `(v, u)`. The table has `P` entries for each valuation
class; entries at residues `u` divisible by `p` are never used. -/
def tblColour (P : ℕ) (tbl : List ℕ) (v u : ℕ) : ℕ := tbl.getD (v * P + u) 0 % 4

/-- The colour of `n` under the class system `(p, m, k)` and the table `tbl`. -/
def padicColour (p m k : ℕ) (tbl : List ℕ) (n : ℕ) : ℕ :=
  tblColour (p ^ k) tbl (vp p (n : ℤ) % m) (n / p ^ vp p (n : ℤ) % p ^ k)

lemma padicColour_lt (p m k : ℕ) (tbl : List ℕ) (n : ℕ) : padicColour p m k tbl n < 4 :=
  Nat.mod_lt _ (by norm_num)

/-- The three classes `(vx, ux)`, `(vy, uy)`, `(vz, uz)` are not all of one colour, or one of the
residues `ux`, `uy`, `uz` is divisible by `p`. -/
def triOK (p P : ℕ) (tbl : List ℕ) (vx ux vy uy vz uz : ℕ) : Bool :=
  ux % p == 0 || uy % p == 0 || uz % p == 0 ||
    !(tblColour P tbl vx ux == tblColour P tbl vy uy &&
      tblColour P tbl vy uy == tblColour P tbl vz uz)

/-- The main loop of the test. `r` is the least term valuation modulo `m`, `d` the gap of the
third term above it, and `u`, `w` are two of the unit parts modulo `p ^ k`. The three lines treat
the third term being `c z`, `b y` and `a x`. -/
def padicCore (p m k va a' vb b' vc c' binv cinv : ℕ) (tbl : List ℕ) : Bool :=
  (List.range m).all fun r => (List.range (k + m)).all fun d =>
  (List.range (p ^ k)).all fun u => (List.range (p ^ k)).all fun w =>
    triOK p (p ^ k) tbl ((r + (m - 1) * va) % m) u ((r + (m - 1) * vb) % m)
        (binv * (p ^ d * c' * w + (p ^ k - 1) * a' * u) % p ^ k) ((r + d + (m - 1) * vc) % m) w &&
    triOK p (p ^ k) tbl ((r + (m - 1) * va) % m) u ((r + d + (m - 1) * vb) % m) w
        ((r + (m - 1) * vc) % m) (cinv * (a' * u + p ^ d * b' * w) % p ^ k) &&
    triOK p (p ^ k) tbl ((r + d + (m - 1) * va) % m) u ((r + (m - 1) * vb) % m) w
        ((r + (m - 1) * vc) % m) (cinv * (p ^ d * a' * u + b' * w) % p ^ k)

/-- The test for the equation `a x + b y = c z` with `a = p ^ va * a'`, `b = p ^ vb * b'`,
`c = p ^ vc * c'`. `binv` and `cinv` are inverses of `b'` and `c'` modulo `p ^ k`. -/
def padicCheck (a b c p m k va a' vb b' vc c' binv cinv : ℕ) (tbl : List ℕ) : Bool :=
  decide (a = p ^ va * a') && decide (b = p ^ vb * b') && decide (c = p ^ vc * c') &&
  decide (0 < m) && decide (a' % p ≠ 0) && decide (b' % p ≠ 0) && decide (c' % p ≠ 0) &&
  decide (b' * binv % p ^ k = 1) && decide (c' * cinv % p ^ k = 1) &&
  padicCore p m k va a' vb b' vc c' binv cinv tbl

private lemma triOK_spec {p P : ℕ} {tbl : List ℕ} {vx ux vy uy vz uz : ℕ}
    (h : triOK p P tbl vx ux vy uy vz uz = true) (hx : ux % p ≠ 0) (hy : uy % p ≠ 0)
    (hz : uz % p ≠ 0) (h1 : tblColour P tbl vx ux = tblColour P tbl vy uy)
    (h2 : tblColour P tbl vy uy = tblColour P tbl vz uz) : False := by
  simp [triOK, hx, hy, hz, h1, h2] at h

private lemma padicCore_spec {p m k va a' vb b' vc c' binv cinv : ℕ} {tbl : List ℕ}
    (h : padicCore p m k va a' vb b' vc c' binv cinv tbl = true) {r d u w : ℕ}
    (hr : r < m) (hd : d < k + m) (hu : u < p ^ k) (hw : w < p ^ k) :
    (triOK p (p ^ k) tbl ((r + (m - 1) * va) % m) u ((r + (m - 1) * vb) % m)
        (binv * (p ^ d * c' * w + (p ^ k - 1) * a' * u) % p ^ k) ((r + d + (m - 1) * vc) % m) w
          = true ∧
      triOK p (p ^ k) tbl ((r + (m - 1) * va) % m) u ((r + d + (m - 1) * vb) % m) w
        ((r + (m - 1) * vc) % m) (cinv * (a' * u + p ^ d * b' * w) % p ^ k) = true) ∧
      triOK p (p ^ k) tbl ((r + d + (m - 1) * va) % m) u ((r + (m - 1) * vb) % m) w
        ((r + (m - 1) * vc) % m) (cinv * (p ^ d * a' * u + b' * w) % p ^ k) = true := by
  simp only [padicCore, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  exact h r hr d hd u hu w hw

private lemma padicCheck_spec {a b c p m k va a' vb b' vc c' binv cinv : ℕ} {tbl : List ℕ}
    (h : padicCheck a b c p m k va a' vb b' vc c' binv cinv tbl = true) :
    a = p ^ va * a' ∧ b = p ^ vb * b' ∧ c = p ^ vc * c' ∧ 0 < m ∧ a' % p ≠ 0 ∧ b' % p ≠ 0 ∧
      c' % p ≠ 0 ∧ b' * binv % p ^ k = 1 ∧ c' * cinv % p ^ k = 1 ∧
      padicCore p m k va a' vb b' vc c' binv cinv tbl = true := by
  simpa only [padicCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h

/-! ## Arithmetic lemmas -/

/-- In `p ^ tA * UA + p ^ tB * UB = p ^ tC * UC` with `UA`, `UB`, `UC` prime to `p`, the least
exponent occurs at least twice. -/
lemma padic_three_cases {p : ℕ} (hp : p.Prime) {tA tB tC UA UB UC : ℕ}
    (hA : ¬ p ∣ UA) (hB : ¬ p ∣ UB) (hC : ¬ p ∣ UC)
    (h : p ^ tA * UA + p ^ tB * UB = p ^ tC * UC) :
    (∃ d, tC = tA + d ∧ tB = tA ∧ UA + UB = p ^ d * UC) ∨
    (∃ d, tB = tA + d ∧ tC = tA ∧ UA + p ^ d * UB = UC) ∨
    (∃ d, tA = tB + d ∧ tC = tB ∧ p ^ d * UA + UB = UC) := by
  have hdvd : ∀ {i : ℕ} (U : ℕ), 0 < i → p ∣ p ^ i * U := fun U hi =>
    Dvd.dvd.mul_right (dvd_pow_self p hi.ne') U
  by_cases h1 : tA ≤ tB ∧ tA ≤ tC
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1.2
    have h' : UA + p ^ i * UB = p ^ j * UC := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos tA)
      calc p ^ tA * (UA + p ^ i * UB) = p ^ tA * UA + p ^ (tA + i) * UB := by ring
        _ = p ^ (tA + j) * UC := h
        _ = p ^ tA * (p ^ j * UC) := by ring
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl ⟨j, rfl, rfl, by simpa using h'⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr (Or.inl ⟨i, rfl, rfl, by simpa using h'⟩)
    · exfalso
      apply hA
      have h3 : p ∣ p ^ i * UB + UA := by rw [add_comm, h']; exact hdvd UC hj
      exact (Nat.dvd_add_right (hdvd UB hi)).mp h3
  by_cases h2 : tB ≤ tA ∧ tB ≤ tC
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2.2
    have h' : p ^ i * UA + UB = p ^ j * UC := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos tB)
      calc p ^ tB * (p ^ i * UA + UB) = p ^ (tB + i) * UA + p ^ tB * UB := by ring
        _ = p ^ (tB + j) * UC := h
        _ = p ^ tB * (p ^ j * UC) := by ring
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inl ⟨j, rfl, rfl, by simpa using h'⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr (Or.inr ⟨i, rfl, rfl, by simpa using h'⟩)
    · exfalso
      apply hB
      have h3 : p ∣ p ^ i * UA + UB := by rw [h']; exact hdvd UC hj
      exact (Nat.dvd_add_right (hdvd UA hi)).mp h3
  · have h3 : tC ≤ tA ∧ tC ≤ tB := by omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3.2
    have h' : p ^ i * UA + p ^ j * UB = UC := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos tC)
      calc p ^ tC * (p ^ i * UA + p ^ j * UB)
          = p ^ (tC + i) * UA + p ^ (tC + j) * UB := by ring
        _ = p ^ tC * UC := h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Or.inr (Or.inl ⟨j, rfl, rfl, by simpa using h'⟩)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr (Or.inr ⟨i, rfl, rfl, by simpa using h'⟩)
    · exfalso
      apply hC
      rw [← h']
      exact dvd_add (hdvd UA hi) (hdvd UB hj)

/-- Every gap `d` has a representative below `k + m` with the same residue modulo `m` and the
same power of `p` modulo `p ^ k`. -/
private lemma exists_gap_rep (p : ℕ) {m : ℕ} (k d : ℕ) (hm : 0 < m) :
    ∃ d', d' < k + m ∧ d' % m = d % m ∧ p ^ d' % p ^ k = p ^ d % p ^ k := by
  by_cases h : d < k + m
  · exact ⟨d, h, rfl, rfl⟩
  · refine ⟨k + (d - k) % m, ?_, ?_, ?_⟩
    · have := Nat.mod_lt (d - k) hm
      omega
    · rw [Nat.add_mod_mod]
      congr 1
      omega
    · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (Nat.le_add_right k _)),
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow p (by omega))]

/-- The valuation class of a variable, from the term valuation `t + d = vc + vz`. -/
private lemma shift_mod_gap {m vc vz t d d' : ℕ} (hm : 0 < m) (h : vc + vz = t + d)
    (hd : d' % m = d % m) : (t % m + d' + (m - 1) * vc) % m = vz % m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have e1 : (t % (n + 1) + d' + (n + 1 - 1) * vc) % (n + 1) = (t + d + n * vc) % (n + 1) := by
    rw [Nat.add_sub_cancel]
    exact Nat.ModEq.add_right _ (Nat.ModEq.add (Nat.mod_modEq t (n + 1)) hd)
  have e2 : t + d + n * vc = vz + (n + 1) * vc := by rw [← h]; ring
  rw [e1, e2, Nat.add_mul_mod_self_left]

private lemma shift_mod {m va vx t : ℕ} (hm : 0 < m) (h : va + vx = t) :
    (t % m + (m - 1) * va) % m = vx % m := by
  simpa using shift_mod_gap (d := 0) (d' := 0) hm (by simpa using h) rfl

private lemma unit_mod_ne_zero {p k u : ℕ} (hk : k ≠ 0) (hu : ¬ p ∣ u) : u % p ^ k % p ≠ 0 := by
  rw [Nat.mod_mod_of_dvd u (dvd_pow_self p hk)]
  exact fun h => hu (Nat.dvd_of_mod_eq_zero h)

/-- The unit part of `y` modulo `P`, when the terms `a x` and `b y` have the least valuation. -/
private lemma unit_of_low {P a' b' c' binv q q' ux uy uz : ℕ} (hP : 0 < P)
    (hb : b' * binv % P = 1) (hq : q' % P = q % P) (h : a' * ux + b' * uy = q * c' * uz) :
    binv * (q' * c' * (uz % P) + (P - 1) * a' * (ux % P)) % P = uy % P := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have hb' : (b' : ZMod P) * binv = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod P) hb
    simpa using this
  have hq' : (q' : ZMod P) = q := (ZMod.natCast_eq_natCast_iff' q' q P).mpr hq
  have h' : (a' : ZMod P) * ux + b' * uy = q * c' * uz := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) h
  have hP1 : ((P - 1 : ℕ) : ZMod P) = -1 := by
    have h1 : 1 ≤ P := hP
    rw [Nat.cast_sub h1]
    simp
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod, hP1]
  linear_combination (binv * c' * uz : ZMod P) * hq' - (binv : ZMod P) * h' + (uy : ZMod P) * hb'

/-- The unit part of `z` modulo `P`, when the terms `a x` and `c z` have the least valuation. -/
private lemma unit_of_high_right {P a' b' c' cinv q q' ux uy uz : ℕ}
    (hc : c' * cinv % P = 1) (hq : q' % P = q % P) (h : a' * ux + q * b' * uy = c' * uz) :
    cinv * (a' * (ux % P) + q' * b' * (uy % P)) % P = uz % P := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have hc' : (c' : ZMod P) * cinv = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod P) hc
    simpa using this
  have hq' : (q' : ZMod P) = q := (ZMod.natCast_eq_natCast_iff' q' q P).mpr hq
  have h' : (a' : ZMod P) * ux + q * b' * uy = c' * uz := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) h
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]
  linear_combination (cinv : ZMod P) * h' + (cinv * b' * uy : ZMod P) * hq' + (uz : ZMod P) * hc'

/-- The unit part of `z` modulo `P`, when the terms `b y` and `c z` have the least valuation. -/
private lemma unit_of_high_left {P a' b' c' cinv q q' ux uy uz : ℕ}
    (hc : c' * cinv % P = 1) (hq : q' % P = q % P) (h : q * a' * ux + b' * uy = c' * uz) :
    cinv * (q' * a' * (ux % P) + b' * (uy % P)) % P = uz % P := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have hc' : (c' : ZMod P) * cinv = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod P) hc
    simpa using this
  have hq' : (q' : ZMod P) = q := (ZMod.natCast_eq_natCast_iff' q' q P).mpr hq
  have h' : (q : ZMod P) * a' * ux + b' * uy = c' * uz := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod P) h
  simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_mod]
  linear_combination (cinv : ZMod P) * h' + (cinv * a' * ux : ZMod P) * hq' + (uz : ZMod P) * hc'

/-! ## Soundness -/

/-- **Soundness of `p`-adic class certificates.** If the table passes `padicCheck`, then no
positive solution of `a x + b y = c z` has its three values in one colour class of
`padicColour p m k tbl`. -/
theorem padicColour_not_monochromatic {a b c p m k va a' vb b' vc c' binv cinv : ℕ}
    {tbl : List ℕ} (hp : p.Prime)
    (h : padicCheck a b c p m k va a' vb b' vc c' binv cinv tbl = true) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : padicColour p m k tbl x = padicColour p m k tbl y)
    (hyz : padicColour p m k tbl y = padicColour p m k tbl z) : a * x + b * y ≠ c * z := by
  intro heq
  obtain ⟨rfl, rfl, rfl, hm, ha, hb, hc, hbinv, hcinv, hcore⟩ := padicCheck_spec h
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hbinv
    omega
  have hP : 0 < p ^ k := pow_pos hp.pos k
  have ha' : ¬ p ∣ a' := fun hd => ha (Nat.mod_eq_zero_of_dvd hd)
  have hb' : ¬ p ∣ b' := fun hd => hb (Nat.mod_eq_zero_of_dvd hd)
  have hc' : ¬ p ∣ c' := fun hd => hc (Nat.mod_eq_zero_of_dvd hd)
  have key : ∀ n : ℕ, 0 < n → ∃ v u, n = p ^ v * u ∧ ¬ p ∣ u ∧
      padicColour p m k tbl n = tblColour (p ^ k) tbl (v % m) (u % p ^ k) := by
    intro n hn
    refine ⟨n.factorization p, n / p ^ n.factorization p,
      (Nat.ordProj_mul_ordCompl_eq_self n p).symm, Nat.not_dvd_ordCompl hp hn.ne', ?_⟩
    simp only [padicColour, vp_natCast]
  obtain ⟨vx, ux, rfl, hux, hcx⟩ := key x hx
  obtain ⟨vy, uy, rfl, huy, hcy⟩ := key y hy
  obtain ⟨vz, uz, rfl, huz, hcz⟩ := key z hz
  rw [hcx, hcy] at hxy
  rw [hcy, hcz] at hyz
  have hnat : p ^ (va + vx) * (a' * ux) + p ^ (vb + vy) * (b' * uy)
      = p ^ (vc + vz) * (c' * uz) := by
    calc p ^ (va + vx) * (a' * ux) + p ^ (vb + vy) * (b' * uy)
        = p ^ va * a' * (p ^ vx * ux) + p ^ vb * b' * (p ^ vy * uy) := by ring
      _ = p ^ vc * c' * (p ^ vz * uz) := heq
      _ = p ^ (vc + vz) * (c' * uz) := by ring
  have hUA : ¬ p ∣ a' * ux := fun hd => (hp.dvd_mul.mp hd).elim ha' hux
  have hUB : ¬ p ∣ b' * uy := fun hd => (hp.dvd_mul.mp hd).elim hb' huy
  have hUC : ¬ p ∣ c' * uz := fun hd => (hp.dvd_mul.mp hd).elim hc' huz
  have mx := unit_mod_ne_zero hk hux
  have my := unit_mod_ne_zero hk huy
  have mz := unit_mod_ne_zero hk huz
  rcases padic_three_cases hp hUA hUB hUC hnat with
    ⟨d, hC, hB, hU⟩ | ⟨d, hB, hC, hU⟩ | ⟨d, hA, hC, hU⟩
  · obtain ⟨d', hd'lt, hd'm, hd'p⟩ := exists_gap_rep p k d hm
    have h3 := (padicCore_spec hcore (r := (va + vx) % m) (d := d') (u := ux % p ^ k)
      (w := uz % p ^ k) (Nat.mod_lt _ hm) hd'lt (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)).1.1
    rw [shift_mod hm (rfl : va + vx = va + vx), shift_mod hm hB, shift_mod_gap hm hC hd'm,
      unit_of_low hP hbinv hd'p (by rw [hU]; ring)] at h3
    exact triOK_spec h3 mx my mz hxy hyz
  · obtain ⟨d', hd'lt, hd'm, hd'p⟩ := exists_gap_rep p k d hm
    have h3 := (padicCore_spec hcore (r := (va + vx) % m) (d := d') (u := ux % p ^ k)
      (w := uy % p ^ k) (Nat.mod_lt _ hm) hd'lt (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)).1.2
    rw [shift_mod hm (rfl : va + vx = va + vx), shift_mod hm hC, shift_mod_gap hm hB hd'm,
      unit_of_high_right hcinv hd'p (by rw [← hU]; ring)] at h3
    exact triOK_spec h3 mx my mz hxy hyz
  · obtain ⟨d', hd'lt, hd'm, hd'p⟩ := exists_gap_rep p k d hm
    have h3 := (padicCore_spec hcore (r := (vb + vy) % m) (d := d') (u := ux % p ^ k)
      (w := uy % p ^ k) (Nat.mod_lt _ hm) hd'lt (Nat.mod_lt _ hP) (Nat.mod_lt _ hP)).2
    rw [shift_mod hm (rfl : vb + vy = vb + vy), shift_mod hm hC, shift_mod_gap hm hA hd'm,
      unit_of_high_left hcinv hd'p (by rw [← hU]; ring)] at h3
    exact triOK_spec h3 mx my mz hxy hyz

/-- A table that passes `padicCheck` gives a 4-colouring of `ℕ` without a monochromatic positive
solution of `a x + b y = c z`. -/
theorem fourGood_of_padicCheck {a b c : ℕ} (p m k va a' vb b' vc c' binv cinv : ℕ)
    (tbl : List ℕ) (hp : p.Prime)
    (h : padicCheck a b c p m k va a' vb b' vc c' binv cinv tbl = true) : FourGood a b c := by
  refine ⟨fun n => ⟨padicColour p m k tbl n, padicColour_lt p m k tbl n⟩, ?_⟩
  intro x y z hx hy hz hxy hyz heq
  refine padicColour_not_monochromatic hp h hx hy hz (congrArg Fin.val hxy)
    (congrArg Fin.val hyz) ?_
  have hint : ((a * x + b * y : ℕ) : ℤ) = ((c * z : ℕ) : ℤ) := by
    push_cast
    linear_combination heq
  exact_mod_cast hint

end TruthMines.RadoBoundedness
