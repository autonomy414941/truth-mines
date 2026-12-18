module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.NumberTheory.LucasPrimality
public import TruthMines.Core.Combinatorics.VanDerWaerden.BitWindows

/-!
# Interval Palette Inflation, Van der Waerden Thresholds, and Character Blocks

Shared combinatorics and finite-field character foundations for multicolour van der Waerden lower
bounds (Kim, arXiv:2610.32000, Theorem 2.1 and §5):

* `Avoids`, `Forces`, `Avoids.lt_of_forces`, `Polychromatic`, `Polychromatic.mono`,
  `Polychromatic.inflate`: zero-based AP-avoiding interval colourings, positive-index forcing, and
  interval palette inflation by periodic polychromatic labellings.
* `exists_forcing_length`, `W`, `forces_W`, `lt_W_iff`, `Polychromatic.mul_lt_W_of_avoids`,
  `Polychromatic.mul_lt_W`, `Polychromatic.cubic_pair_lt_W`: uniform forcing threshold `W r k`
  via Mathlib's Hales–Jewett theorem and palette-inflation lower-bound combinators.
* `Generator`, `certify`, `Generator.power`, `Windows.progression`, `Windows.normalize`:
  Lucas-primality primitive-root certification and discrete-logarithm dilation of covered windows.
* `label`, `label_of_bit`, `label_zero`, `plain`, `twistLabel`, `twistLabel_hits`, `twist_block`,
  `binary_base`: residue-row decoding, plain and additive-twist character blocks, and one-endpoint
  flipped binary base intervals.
-/

@[expose] public section

namespace TruthMines.Core.Combinatorics.VanDerWaerden

/-- A colouring of `[0, n)` without monochromatic `k`-term progressions. -/
def Avoids (r n : Nat) (k : Nat := 17) : Prop :=
  ∃ f : Nat → Fin r, ∀ a d : Nat, 0 < d → a + (k - 1) * d < n →
    ¬ ∀ i < k, f (a + i * d) = f a

/-- The standard positive-index forcing property for `W(r, k)`. -/
def Forces (r n : Nat) (k : Nat := 17) : Prop :=
  ∀ f : Nat → Fin r, ∃ a d : Nat, 0 < a ∧ 0 < d ∧ a + (k - 1) * d ≤ n ∧
    ∀ i < k, f (a + i * d) = f a

theorem Avoids.lt_of_forces {r n m k : Nat} (a : Avoids r n k) (b : Forces r m k) :
    n < m := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨x, d, hx, hd, he, same⟩ := b (fun j => f (j - 1))
  apply Nat.lt_of_not_ge
  intro h
  apply hf (x - 1) d hd (by omega)
  intro i hi
  rw [show x - 1 + i * d = x + i * d - 1 by omega]
  exact same i hi

/-- A periodic labelling meeting every colour on each progression whose step is nonzero modulo the
period `q`. -/
def Polychromatic (q h : Nat) (k : Nat := 17) : Prop :=
  ∃ m : Nat → Fin h, (∀ a, m a = m (a % q)) ∧
    ∀ a d, d % q ≠ 0 → ∀ c : Fin h, ∃ i < k, m (a + i * d) = c

/-- Monotonicity of `Polychromatic q h k` in the progression length `k`. -/
theorem Polychromatic.mono {q h j k : Nat} (poly : Polychromatic q h j) (hjk : j ≤ k) :
    Polychromatic q h k := by
  obtain ⟨m, hm, hit⟩ := poly
  refine ⟨m, hm, fun a d hd c => ?_⟩
  obtain ⟨i, hi, e⟩ := hit a d hd c
  exact ⟨i, Nat.lt_of_lt_of_le hi hjk, e⟩

private def skip (width group x : Nat) : Nat :=
  if x < group * width then x else x + width

private theorem skip_inj {w g x y : Nat} (e : skip w g x = skip w g y) : x = y := by
  unfold skip at e
  split at e <;> split at e <;> omega

private theorem skip_misses (w g x : Nat) (hw : 0 < w) : skip w g x / w ≠ g := by
  unfold skip
  split
  · exact Nat.ne_of_lt ((Nat.div_lt_iff_lt_mul hw).mpr ‹_›)
  · have := (Nat.le_div_iff_mul_le hw).mpr (show (g + 1) * w ≤ x + w by
      rw [Nat.succ_mul]
      omega)
    omega

/-- Inflate an `s`-colour avoiding interval of length `n` by a period-`q` polychromatic labelling
omitting consecutive colour blocks of width `w`. -/
theorem Polychromatic.inflate {q h s n r k : Nat} (poly : Polychromatic q h k)
    (base : Avoids s n k) (w : Nat) (hq : 0 < q) (hw : 0 < w)
    (hr : r ≤ h * w) (hs : s + w ≤ r) : Avoids r (q * n) k := by
  obtain ⟨m, hm, hit⟩ := poly
  obtain ⟨f, hf⟩ := base
  let g : Nat → Fin r := fun x =>
    ⟨skip w (m x).val (f (x / q)).val, by
      have := (f (x / q)).isLt
      unfold skip
      split <;> omega⟩
  refine ⟨g, ?_⟩
  intro a d hd bound same
  by_cases z : d % q = 0
  · obtain ⟨u, rfl⟩ := Nat.dvd_of_mod_eq_zero z
    have hu : 0 < u := Nat.pos_of_mul_pos_left hd
    rw [Nat.mul_left_comm (k - 1) q] at bound
    have lt := (Nat.div_lt_iff_lt_mul hq).mpr
      (show a + q * ((k - 1) * u) < n * q by rw [Nat.mul_comm n]; exact bound)
    rw [Nat.add_mul_div_left _ _ hq] at lt
    apply hf (a / q) u hu lt
    intro i hi
    have e := congrArg Fin.val (same i hi)
    change skip w (m (a + i * (q * u))).val (f ((a + i * (q * u)) / q)).val =
      skip w (m a).val (f (a / q)).val at e
    rw [Nat.mul_left_comm i q, Nat.add_mul_div_left _ _ hq, hm (a + q * (i * u)),
      Nat.add_mul_mod_self_left, ← hm a] at e
    exact Fin.ext (skip_inj e)
  · let c : Fin h := ⟨(g a).val / w, (Nat.div_lt_iff_lt_mul hw).mpr
      (Nat.lt_of_lt_of_le (g a).isLt hr)⟩
    obtain ⟨i, hi, e⟩ := hit a d z c
    have eq := congrArg Fin.val (same i hi)
    have miss := skip_misses w (m (a + i * d)).val (f ((a + i * d) / q)).val hw
    change (g (a + i * d)).val / w ≠ (m (a + i * d)).val at miss
    rw [eq, e] at miss
    exact miss rfl

/-- Uniform finite forcing horizon for `Forces r n k`, derived by projecting a Hales–Jewett
combinatorial line to `1 + ∑ j, (v j).val`. -/
theorem exists_forcing_length (r : ℕ) (k : ℕ := 17) : ∃ n, Forces r n k := by
  cases k with
  | zero => exact ⟨1, fun _ => ⟨1, 1, by decide, by decide, by decide, by simp⟩⟩
  | succ k =>
    obtain ⟨ι, _, hj⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension (Fin (k + 1)) (Fin r)
    refine ⟨1 + ∑ _ : ι, k, ?_⟩
    intro f
    obtain ⟨l, _, hl⟩ := hj (fun v => f (1 + ∑ j, (v j).val))
    let a := 1 + ∑ j, (l 0 j).val
    let d := ∑ j, if l.idxFun j = none then 1 else (0 : ℕ)
    have hd : 0 < d := by
      obtain ⟨j, hj⟩ := l.proper
      exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨j, Finset.mem_univ _, by simp [hj]⟩
    have term (x : Fin (k + 1)) : a + x.val * d = 1 + ∑ j, (l x j).val := by
      unfold a d
      rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      cases h : l.idxFun j <;> simp [h]
    refine ⟨a, d, by unfold a; omega, hd, ?_, ?_⟩
    · have last : a + k * d = 1 + ∑ j, (l (Fin.last k) j).val := term (Fin.last k)
      change a + k * d ≤ _
      rw [last]
      exact Nat.add_le_add_left
        (Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (l (Fin.last k) j).isLt) 1
    · intro i hi
      have e : a + i * d = 1 + ∑ j, (l ⟨i, hi⟩ j).val := term ⟨i, hi⟩
      rw [e]
      exact (hl ⟨i, hi⟩).trans (hl 0).symm

open Classical in
/-- The van der Waerden number `W(r, k)` (number of colours `r` first, progression length `k`). -/
noncomputable def W (r : ℕ) (k : ℕ := 17) : ℕ :=
  Nat.find (exists_forcing_length r k)

theorem forces_W (r : ℕ) (k : ℕ := 17) : Forces r (W r k) k := by
  classical
  exact Nat.find_spec (exists_forcing_length r k)

theorem lt_W_iff {n r k : ℕ} : n < W r k ↔ Avoids r n k := by
  classical
  refine ⟨fun hn => ?_, fun h => h.lt_of_forces (forces_W r k)⟩
  have neg := Nat.find_min (exists_forcing_length r k) hn
  unfold Forces at neg
  obtain ⟨f, hf⟩ := not_forall.mp neg
  refine ⟨fun j => f (j + 1), ?_⟩
  intro a d hd he same
  apply hf
  refine ⟨a + 1, d, by omega, hd, by omega, ?_⟩
  intro i hi
  rw [show a + 1 + i * d = a + i * d + 1 by omega]
  exact same i hi

/-- One-colour palette inflation from an avoiding witness at length `n` to `q * n < W (r + 1) k`. -/
theorem Polychromatic.mul_lt_W_of_avoids {q r n k : ℕ} (block : Polychromatic q (r + 1) k)
    (hq : 0 < q) (base : Avoids r n k) : q * n < W (r + 1) k :=
  lt_W_iff.mpr (block.inflate base 1 hq (by decide) (by omega) (by omega))

/-- One-colour palette inflation from `n < W r k` to `q * n < W (r + 1) k`. -/
theorem Polychromatic.mul_lt_W {q r n k : ℕ} (block : Polychromatic q (r + 1) k)
    (hq : 0 < q) (base : n < W r k) : q * n < W (r + 1) k :=
  block.mul_lt_W_of_avoids hq (lt_W_iff.mp base)

/-- Two-colour cubic palette inflation from `n < W 4 k` to `q * n < W 6 k`. -/
theorem Polychromatic.cubic_pair_lt_W {q n k : ℕ} (block : Polychromatic q 3 k)
    (hq : 0 < q) (base : n < W 4 k) : q * n < W 6 k :=
  lt_W_iff.mpr (block.inflate (lt_W_iff.mp base) 2 hq (by decide) (by decide) (by decide))

/-- Certified primitive root `u` modulo a prime `p`. -/
structure Generator (p : ℕ) (u : ℕ := 2) : Prop where
  pos : 0 < u
  large : u < p
  prime : p.Prime
  full : orderOf (u : ZMod p) = p - 1

/-- Certify both `p.Prime` and `orderOf (u : ZMod p) = p - 1` via Mathlib's `lucas_primality` and
`orderOf_eq_of_pow_and_pow_div_prime`. -/
theorem certify {p u : ℕ} (hp : 0 < u ∧ u < p) (e : u ^ (p - 1) % p = 1)
    (test : (p - 1).primeFactorsList.all (fun q => u ^ ((p - 1) / q) % p != 1) = true) :
    Generator p u := by
  have : Fact (1 < p) := ⟨by omega⟩
  have : NeZero p := ⟨by omega⟩
  have val (n : ℕ) : ((u : ZMod p) ^ n).val = u ^ n % p := by
    rw [← ZMod.val_natCast, Nat.cast_pow]
  have one : (u : ZMod p) ^ (p - 1) = 1 := by
    apply ZMod.val_injective p
    rw [val, e, ZMod.val_one]
  have proper (q : ℕ) (hq : q.Prime) (hd : q ∣ p - 1) : (u : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
    intro eq
    have mem := (Nat.mem_primeFactorsList (by omega : p - 1 ≠ 0)).2 ⟨hq, hd⟩
    have ne := List.all_eq_true.mp test q mem
    rw [← val, eq, ZMod.val_one] at ne
    contradiction
  exact ⟨hp.1, hp.2, lucas_primality p (u : ZMod p) one proper,
    orderOf_eq_of_pow_and_pow_div_prime (by omega) one proper⟩

section CharacterBlocks

variable {p h b k u : ℕ} {w : ℕ → ℕ}

theorem Generator.power (g : Generator p u) (d : ZMod p) (hd : d ≠ 0) :
    ∃ n : ℕ, (u : ZMod p) ^ n = d := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hne : (u : ZMod p) ≠ 0 := by
    have := g.large
    intro e
    have v := congrArg ZMod.val e
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt this, ZMod.val_zero] at v
    exact g.pos.ne' v
  let unit := Units.mk0 (u : ZMod p) hne
  have top : Subgroup.zpowers unit = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card, (Nat.prime_iff_card_units p).mp g.prime,
      ← orderOf_injective (Units.coeHom _) Units.val_injective unit]
    exact g.full
  have mem : Units.mk0 d hd ∈ Submonoid.powers unit := by
    rw [mem_powers_iff_mem_zpowers, top]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff ..).mp mem
  refine ⟨n, ?_⟩
  simpa [unit] using congrArg Units.val hn

private theorem Windows.dilate_pow (win : Windows p h b w k u) (hu : u < p) [NeZero p]
    {z : ZMod p} {c : ℕ} (hc : c < h) (m : ℕ) (h0 : (w c).testBit z.val) :
    (w ((c + m) % h)).testBit (((u : ZMod p) ^ m * z).val) := by
  have hpos : 0 < h := Nat.zero_lt_of_lt hc
  induction m with
  | zero =>
    simpa [Nat.mod_eq_of_lt hc] using h0
  | succ m ih =>
    have next := win.dilate _ (Nat.mod_lt (c + m) hpos) _ (ZMod.val_lt _) ih
    rw [Nat.mod_add_mod, Nat.add_assoc] at next
    rwa [pow_succ', mul_assoc, ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hu]

/-- At every step coprime to `p`, every starting label `c < h` is hit at slope `t < b` away from
residue zero. -/
theorem Windows.progression (win : Windows p h b w k u) (g : Generator p u)
    (a d : ℕ) (hd : d % p ≠ 0) (t : ℕ) (ht : t < b) (c : ℕ) (hc : c < h) :
    ∃ i < k, (a + i * d) % p ≠ 0 ∧ (w ((c + i * t) % h)).testBit ((a + i * d) % p) := by
  have : Fact p.Prime := ⟨g.prime⟩
  have hpos : 0 < h := by omega
  have dn : (d : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    rw [← ZMod.val_natCast, eq, ZMod.val_zero]
  obtain ⟨n, hn⟩ := g.power _ dn
  let x : ZMod p := a / (d : ZMod p)
  let c₀ := (c + h - n % h) % h
  obtain ⟨i, hi, hit₀⟩ := win.cover c₀ (Nat.mod_lt _ hpos) t ht x.val x.val_lt
  have hval : (x + i).val = (x.val + i) % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
  have hit := win.dilate_pow g.large (z := x + i) (Nat.mod_lt (c₀ + i * t) hpos) n
    (hval.symm ▸ hit₀)
  have hidx : ((c₀ + i * t) % h + n) % h = (c + i * t) % h := by
    have : NeZero h := ⟨hpos.ne'⟩
    have hle : n % h ≤ c + h := le_trans (Nat.mod_lt n hpos).le (Nat.le_add_left h c)
    have hz : ((((c₀ + i * t) % h + n) : ℕ) : ZMod h) = ((c + i * t : ℕ) : ZMod h) := by
      dsimp [c₀]
      simp only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self]
      ring
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hz
  have he : ((u : ZMod p) ^ n * (x + i)).val = (a + i * d) % p := by
    rw [hn, mul_add, mul_div_cancel₀ _ dn, mul_comm (d : ZMod p), ← Nat.cast_mul,
      ← Nat.cast_add, ZMod.val_natCast]
  rw [hidx, he] at hit
  refine ⟨i, hi, ?_, hit⟩
  intro z
  rw [z, win.unused _ (Nat.mod_lt _ hpos)] at hit
  contradiction

open Classical in
/-- Decode the unique active row index `< h` at residue `x`, defaulting to `0`. -/
noncomputable def label (h : ℕ) (pos : 0 < h) (w : ℕ → ℕ) (x : ℕ) : Fin h :=
  if e : ∃ c : Fin h, (w c.val).testBit x then e.choose else ⟨0, pos⟩

theorem label_of_bit
    (unique : ∀ c < h, ∀ j < h, ∀ x, (w c).testBit x → (w j).testBit x → c = j)
    (pos : 0 < h)
    {c x : ℕ} (hc : c < h) (bit : (w c).testBit x) :
    (label h pos w x).val = c := by
  have e : ∃ j : Fin h, (w j.val).testBit x := ⟨⟨c, hc⟩, bit⟩
  rw [label, dite_eq_left e]
  exact unique _ e.choose.isLt c hc x e.choose_spec bit

theorem label_zero (win : Windows p h b w k u) (pos : 0 < h) :
    label h pos w 0 = ⟨0, pos⟩ := by
  have empty : ¬ ∃ j : Fin h, (w j.val).testBit 0 := by
    rintro ⟨j, hit⟩
    rw [win.unused _ j.isLt] at hit
    contradiction
  rw [label, dite_eq_right empty]

/-- Whole-window discrete-logarithm dilation for multi-prime CRT combinations. -/
theorem Windows.normalize (hh : 0 < h) (win : Windows p h b w k u) (g : Generator p u)
    (a d : ℕ) (hd : d % p ≠ 0) :
    ∃ x n : ℕ, ∀ i j : ℕ, j < h → (w j).testBit ((x + i) % p) →
      a + i * d ≠ 0 ∧ (label h hh w ((a + i * d) % p)).val = (j + n) % h := by
  have : Fact p.Prime := ⟨g.prime⟩
  have dn : (d : ZMod p) ≠ 0 := by
    intro eq
    apply hd
    rw [← ZMod.val_natCast, eq, ZMod.val_zero]
  obtain ⟨n, hn⟩ := g.power _ dn
  let x : ZMod p := a / (d : ZMod p)
  refine ⟨x.val, n, ?_⟩
  intro i j hj bit
  have hval : (x + i).val = (x.val + i) % p := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.cast_add, ZMod.val_natCast]
  have hit := win.dilate_pow g.large (z := x + i) hj n (hval.symm ▸ bit)
  rw [hn, mul_add, mul_div_cancel₀ _ dn, mul_comm (d : ZMod p), ← Nat.cast_mul,
    ← Nat.cast_add, ZMod.val_natCast] at hit
  have lt := Nat.mod_lt (j + n) hh
  refine ⟨?_, label_of_bit win.unique hh lt hit⟩
  intro eq
  rw [eq, Nat.zero_mod, win.unused _ lt] at hit
  contradiction

/-- Plain period-`p` character block from a slope-1 `Windows p h 1` certificate. -/
theorem plain (win : Windows p h 1 w k u) (g : Generator p u) (pos : 0 < h) :
    Polychromatic p h k := by
  refine ⟨fun a => label h pos w (a % p), fun a => by simp only [Nat.mod_mod], ?_⟩
  intro a d hd c
  obtain ⟨i, hi, _, hit⟩ := win.progression g a d hd 0 (by decide) c.val c.isLt
  rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt c.isLt] at hit
  exact ⟨i, hi, Fin.ext (label_of_bit win.unique pos c.isLt hit)⟩

/-- Character label modulo `p` twisted by subtracting the argument modulo `h`. -/
noncomputable def twistLabel (p h : ℕ) (hh : 0 < h) (w : ℕ → ℕ) (a : ℕ) : Fin h :=
  have : NeZero h := ⟨hh.ne'⟩
  ⟨(((label h hh w (a % p)).val : ZMod h) - (a : ZMod h)).val, ZMod.val_lt _⟩

/-- Every progression of nonzero step modulo `h * p` hits every label of `twistLabel` within
`k` terms when `h` is a prime coprime to `p` with `h ≤ k` and all `h` slopes pass `Windows`. -/
theorem twistLabel_hits (win : Windows p h h w k u) (g : Generator p u) (hh : h.Prime)
    (co : h.Coprime p) (le : h ≤ k) (a d : ℕ) (hd : d % (h * p) ≠ 0) (c : Fin h) :
    ∃ i < k, twistLabel p h hh.pos w (a + i * d) = c := by
  have : Fact h.Prime := ⟨hh⟩
  let m := fun n => (label h hh.pos w (n % p)).val
  let f := fun n => (m n : ZMod h) - (n : ZMod h)
  suffices hit : ∃ i < k, f (a + i * d) = (c.val : ZMod h) by
    obtain ⟨i, hi, e⟩ := hit
    exact ⟨i, hi, Fin.ext ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt c.isLt))⟩
  by_cases z : d % p = 0
  · have dn : (d : ZMod h) ≠ 0 := by
      intro e
      have dh : d % h = 0 := by rw [← ZMod.val_natCast, e, ZMod.val_zero]
      exact hd (Nat.mod_eq_zero_of_dvd (co.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mod_eq_zero dh) (Nat.dvd_of_mod_eq_zero z)))
    let i : ZMod h := (f a - c.val) / d
    have fixed : m (a + i.val * d) = m a := by
      unfold m
      rw [Nat.add_mod, Nat.mul_mod, z, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    refine ⟨i.val, Nat.lt_of_lt_of_le i.val_lt le, ?_⟩
    unfold f
    rw [fixed, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ← sub_sub,
      show i * d = f a - c.val from div_mul_cancel₀ _ dn]
    exact sub_sub_cancel (f a) _
  · obtain ⟨i, hi, _, bit⟩ := win.progression g a d z (d % h) (Nat.mod_lt _ hh.pos)
      ((c.val + a) % h) (Nat.mod_lt _ hh.pos)
    refine ⟨i, hi, ?_⟩
    unfold f m
    rw [label_of_bit win.unique hh.pos (Nat.mod_lt _ hh.pos) bit, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, add_assoc, add_sub_cancel_right]

/-- Period-`(h * p)` additive-twist character block (`cubic_block` at `h = 3, p = 5557` and
`quintic_27` at `h = 5, p = 631`). -/
theorem twist_block (win : Windows p h h w k u) (g : Generator p u) (hh : h.Prime)
    (co : h.Coprime p) (le : h ≤ k) : Polychromatic (h * p) h k := by
  have : NeZero h := ⟨hh.ne_zero⟩
  refine ⟨twistLabel p h hh.pos w, ?_, twistLabel_hits win g hh co le⟩
  intro a
  apply Fin.ext
  have e :
      (((label h hh.pos w ((a % (h * p)) % p)).val : ZMod h) - ((a % (h * p) : ℕ) : ZMod h)) =
        (((label h hh.pos w (a % p)).val : ZMod h) - (a : ZMod h)) := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left p h),
      ← ZMod.natCast_mod (a % (h * p)) h, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right h p),
      ZMod.natCast_mod]
  exact congrArg ZMod.val e.symm

/-- Binary character interval of length `(k - 1) * p + 1` with a single flipped entry at `p` to
rule out the progression of step `p`. -/
theorem binary_base (win : Windows p 2 1 w k u) (g : Generator p u) (hk : 2 ≤ k) :
    Avoids 2 ((k - 1) * p + 1) k := by
  let f : ℕ → Fin 2 := fun x => if x = p then 1 else label 2 (by decide) w (x % p)
  refine ⟨f, ?_⟩
  intro a d hd bound same
  by_cases z : d % p = 0
  · have le := Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero z)
    have da : d = p := le.antisymm' (Nat.le_of_mul_le_mul_left
      (by omega : (k - 1) * d ≤ (k - 1) * p) (by omega : 0 < k - 1))
    have aa : a = 0 := by rw [da] at bound; omega
    have eq := same 1 (by omega)
    rw [da, aa, Nat.one_mul, Nat.zero_add] at eq
    have hp := g.large
    simp only [f, ite_eq_left, ite_eq_right (by omega : 0 ≠ p), Nat.zero_mod, label_zero win] at eq
    exact (by decide : (1 : Fin 2) ≠ ⟨0, by decide⟩) eq
  · let c := 1 - (f a).val
    have lt : c < 2 := by dsimp [c]; omega
    obtain ⟨i, hi, nz, bit⟩ := win.progression g a d z 0 (by decide) c lt
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt lt] at bit
    have ne : a + i * d ≠ p := by
      intro eq
      exact nz (by rw [eq, Nat.mod_self])
    have e : (f (a + i * d)).val = c := by
      unfold f
      rw [ite_eq_right ne]
      exact label_of_bit win.unique (by decide) lt bit
    rw [same i hi] at e
    dsimp [c] at e
    omega

end CharacterBlocks

end TruthMines.Core.Combinatorics.VanDerWaerden
