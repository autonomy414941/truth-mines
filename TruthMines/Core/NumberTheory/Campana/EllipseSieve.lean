module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Diagonal ellipse quadrant geometry and coprime Möbius coset sieving

Shared geometric and lattice-sieve foundations for Campana orbifold point counting:
* Positive diagonal coefficient triples `Form` (`a X² + b Y² = c Z²`) and their positive-quadrant
  lattice discs, residue-class submeshes, and area constant `Form.area`;
* Signed coordinate lifts `signed` and quadrant pairs `Signs`;
* Coprime-restricted Möbius density `density m = ∑' d, μ(d)/d²` (`gcd(d, m) = 1`) with uniform
  positivity `0 < density m` (via `1/4 ≤ density m`), and the abstract coset primitive-vector
  error bound `coset_primitive_error` specialized to `Form.primitive_error`.
-/

open Filter Finset Real ArithmeticFunction Topology

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.Campana

/-! ## Signed coordinate lifts -/

/-- Lift a natural coordinate `x` to `±x : ℤ` according to a sign bit. -/
def signed (b : Bool) (x : ℕ) : ℤ := if b then -(x : ℤ) else x

lemma abs_signed (b : Bool) (x : ℕ) : (signed b x).natAbs = x := by
  cases b <;> simp [signed]

lemma signed_inj {x : ℕ} (h : 0 < x) {b c : Bool} (he : signed b x = signed c x) : b = c := by
  cases b <;> cases c <;> simp [signed] at he ⊢ <;> omega

lemma signed_abs (x : ℤ) : signed (decide (x < 0)) x.natAbs = x := by
  simp only [signed, decide_eq_true_eq]
  split <;> omega

/-- Quadrant sign pair `(b₁, b₂) : Bool × Bool`. -/
abbrev Signs := Bool × Bool

/-! ## Positive diagonal coefficient triples and quadrant ellipse cells -/

/-- Positive integer coefficient triple `(a, b, c)`. -/
structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
deriving DecidableEq

@[ext]
lemma Form.ext {f g : Form} (ha : f.a = g.a) (hb : f.b = g.b) (hc : f.c = g.c) : f = g := by
  cases f; cases g; congr

/-- Residue-class pair in `(ℤ / mℤ)²`. -/
abbrev ClassPair (m : ℕ) := ZMod m × ZMod m

/-- Reduction of a natural lattice vector modulo `m`. -/
def residue (m : ℕ) (u : ℕ × ℕ) : ClassPair m := (u.1, u.2)

/-- Möbius divisor-sum indicator `∑_{d ∣ n} μ(d) = [n = 1]` in `ℝ`. -/
lemma mobius_indicator {n : ℕ} :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have he : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  exact_mod_cast he

/-- Division by a coprime scalar `d` in `ZMod m`. -/
lemma div_residue {m d : ℕ} {a b : ZMod m} (hc : Nat.Coprime d m) :
    (d : ZMod m) * a = b ↔ a = (d : ZMod m)⁻¹ * b := by
  have hd := (ZMod.isUnit_iff_coprime d m).mpr hc
  constructor
  · intro h
    rw [← h, ← mul_assoc, ZMod.inv_mul_of_unit _ hd, one_mul]
  · intro h
    rw [h, ← mul_assoc, ZMod.mul_inv_of_unit _ hd, one_mul]

/-! ## Coprime-restricted Möbius lattice density and coset sieve error -/

/-- Coprime-restricted Möbius weight `μ(d) / d²` for `gcd(d, m) = 1`. -/
def factor (m d : ℕ) : ℝ :=
  if Nat.Coprime d m then (moebius d : ℝ) / d ^ 2 else 0

/-- Primitive lattice density `∑_{gcd(d, m) = 1} μ(d) / d²`. -/
def density (m : ℕ) : ℝ := ∑' d : ℕ, factor m d

lemma factor_bound (m d : ℕ) : |factor m d| ≤ 1 / (d : ℝ) ^ 2 := by
  unfold factor
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
    gcongr
    exact_mod_cast abs_moebius_le_one (n := d)
  · rw [abs_zero]
    positivity

lemma factor_summable (m : ℕ) : Summable (factor m) := by
  apply Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Real.norm_eq_abs] using factor_bound m

lemma lower_partial (m n : ℕ) (hn : 3 ≤ n) :
    1 / 4 + 1 / ((n : ℝ) - 1) ≤ ∑ d ∈ range n, factor m d := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := (abs_le.mp (factor_bound m 2)).1
    have e₀ : factor m 0 = 0 := by simp [factor]
    have e₁ : factor m 1 = 1 := by simp [factor]
    norm_num [Finset.sum_range_succ, e₀, e₁] at h ⊢
    linarith
  | succ n hn ih =>
    rw [sum_range_succ, Nat.cast_succ, add_sub_cancel_right]
    have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : 1 / (n : ℝ) + 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) := by
      have h₀ : 0 < (n : ℝ) - 1 := by linarith
      have h₁ : 0 < (n : ℝ) := by linarith
      field_simp
      nlinarith
    linarith [(abs_le.mp (factor_bound m n)).1]

lemma density_pos (m : ℕ) : 0 < density m := by
  apply lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4)
  apply ge_of_tendsto (factor_summable m).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hp : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (lower_partial m n hn)
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))

/-- Sieve error constant `4 * ζ(3/2)` arising from `∑_{d ≥ 1} d^{-3/2}`. -/
def sieveCost : ℝ := 4 * ∑' d : ℕ, 1 / (d : ℝ) ^ (3 / 2 : ℝ)

lemma sieveCost_nonneg : 0 ≤ sieveCost := by
  unfold sieveCost
  positivity

namespace Form

/-- Product weight `a * b * c` of a coefficient triple. -/
def weight (f : Form) : ℕ := f.a * f.b * f.c

lemma weight_pos (f : Form) : 0 < f.weight :=
  Nat.mul_pos (Nat.mul_pos f.ha f.hb) f.hc

lemma weight_dvd (f : Form) : f.a ∣ f.weight ∧ f.b ∣ f.weight ∧ f.c ∣ f.weight :=
  ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    dvd_mul_left _ _⟩

section Quadrant

variable (f : Form) {r s : ℝ} {w : ℕ × ℕ}

/-- Binary diagonal quadratic form `a x² + b y²`. -/
def quad (x y : ℕ) : ℕ := f.a * x ^ 2 + f.b * y ^ 2

lemma quad_scale (d x y : ℕ) : f.quad (d * x) (d * y) = d ^ 2 * f.quad x y := by
  unfold quad
  ring

lemma quad_mono {x y u v : ℕ} (hx : x ≤ u) (hy : y ≤ v) : f.quad x y ≤ f.quad u v := by
  unfold quad
  gcongr

lemma bounds (hr : 0 ≤ r) (h : (f.quad w.1 w.2 : ℝ) ≤ r ^ 2) :
    (w.1 : ℝ) ≤ r ∧ (w.2 : ℝ) ≤ r := by
  have hx : w.1 ^ 2 ≤ f.quad w.1 w.2 := by
    have := Nat.mul_le_mul_right (w.1 ^ 2) f.ha
    unfold quad; omega
  have hy : w.2 ^ 2 ≤ f.quad w.1 w.2 := by
    have := Nat.mul_le_mul_right (w.2 ^ 2) f.hb
    unfold quad; omega
  constructor
  · apply le_of_sq_le_sq _ hr
    exact le_trans (by exact_mod_cast hx) h
  · apply le_of_sq_le_sq _ hr
    exact le_trans (by exact_mod_cast hy) h

/-- Nonnegative lattice points in `{a x² + b y² ≤ r²}`. -/
def grid (r : ℝ) : Finset (ℕ × ℕ) :=
  ((range (⌊r⌋₊ + 1)) ×ˢ (range (⌊r⌋₊ + 1))).filter
    fun w => (f.quad w.1 w.2 : ℝ) ≤ r ^ 2

/-- Strictly positive lattice points in `{a x² + b y² ≤ r²}`. -/
def disc (r : ℝ) : Finset (ℕ × ℕ) :=
  (f.grid r).filter fun w => 0 < w.1 ∧ 0 < w.2

lemma mem_grid (hr : 0 ≤ r) : w ∈ f.grid r ↔ (f.quad w.1 w.2 : ℝ) ≤ r ^ 2 := by
  rw [grid, mem_filter, and_iff_right_of_imp]
  intro h
  obtain ⟨hx, hy⟩ := f.bounds hr h
  exact mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hx)),
      mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hy))⟩

lemma mem_disc (hr : 0 ≤ r) :
    w ∈ f.disc r ↔ (f.quad w.1 w.2 : ℝ) ≤ r ^ 2 ∧ 0 < w.1 ∧ 0 < w.2 := by
  rw [disc, mem_filter, f.mem_grid hr]

lemma disc_mono (hr : 0 ≤ r) (hrs : r ≤ s) : f.disc r ⊆ f.disc s := by
  intro w hw
  obtain ⟨h, hx, hy⟩ := (f.mem_disc hr).mp hw
  exact (f.mem_disc (hr.trans hrs)).mpr ⟨h.trans (by gcongr), hx, hy⟩

lemma grid_diff (hr : 0 ≤ r) : (#(f.grid r) : ℝ) ≤ #(f.disc r) + 2 * (r + 1) := by
  let t := range (⌊r⌋₊ + 1)
  have hs : f.grid r ⊆ f.disc r ∪ (({0} ×ˢ t) ∪ (t ×ˢ {0})) := by
    intro w hw
    have ht := (mem_filter.mp hw).1
    rw [disc, mem_union, mem_filter, mem_union]
    have hm : w.1 ∈ t ∧ w.2 ∈ t := mem_product.mp ht
    by_cases h : w.1 = 0
    · exact .inr (.inl (mem_product.mpr ⟨mem_singleton.mpr h, hm.2⟩))
    by_cases h' : w.2 = 0
    · exact .inr (.inr (mem_product.mpr ⟨hm.1, mem_singleton.mpr h'⟩))
    exact .inl ⟨hw, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero h'⟩
  have h := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [t, card_product, card_singleton, card_range, mul_one, one_mul] at h
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  linarith [Nat.floor_le hr]

lemma card_disc (hr : 0 ≤ r) : (#(f.disc r) : ℝ) ≤ r ^ 2 := by
  have hs : f.disc r ⊆ Icc 1 ⌊r⌋₊ ×ˢ Icc 1 ⌊r⌋₊ := by
    intro w hw
    obtain ⟨h, hx, hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨hu, hv⟩ := f.bounds hr h
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨hx, Nat.le_floor hu⟩, mem_Icc.mpr ⟨hy, Nat.le_floor hv⟩⟩
  have h := card_le_card hs
  simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h
  rw [sq]
  exact le_trans (by exact_mod_cast h : (#(f.disc r) : ℝ) ≤ ⌊r⌋₊ * (⌊r⌋₊ : ℝ))
    (mul_self_le_mul_self (by positivity) (Nat.floor_le hr))

end Quadrant

section CellsAndArea

variable (f : Form) {r s : ℝ}

/-- Positive-quadrant ellipse points lying in residue class `z` modulo `m`. -/
def cell {m : ℕ} (r : ℝ) (z : ClassPair m) : Finset (ℕ × ℕ) :=
  (f.disc r).filter fun w => residue m w = z

private lemma corner {m : ℕ} (a : ZMod m) {u : ℕ} (hu : 0 < u) [NeZero m] :
    0 < m * u - (-a).val ∧ ((m * u - (-a).val : ℕ) : ZMod m) = a ∧ (-a).val ≤ m * u := by
  have h : (-a).val < m * u :=
    (ZMod.val_lt _).trans_le (Nat.le_mul_of_pos_right _ hu)
  exact ⟨by omega, by rw [Nat.cast_sub h.le]; simp, h.le⟩

lemma cell_lower {m : ℕ} [NeZero m] (hr : 0 ≤ r) (z : ClassPair m) :
    #(f.disc r) ≤ #(f.cell (m * r) z) := by
  have hm := NeZero.pos m
  apply card_le_card_of_injOn
    (fun w => (m * w.1 - (-z.1).val, m * w.2 - (-z.2).val))
  · intro w hw
    obtain ⟨h, hx, hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨h₁, e₁, _⟩ := corner z.1 hx
    obtain ⟨h₂, e₂, _⟩ := corner z.2 hy
    refine mem_filter.mpr
      ⟨(f.mem_disc (by positivity)).mpr ⟨?_, h₁, h₂⟩, Prod.ext e₁ e₂⟩
    refine le_trans
      (Nat.cast_le.mpr (f.quad_mono (Nat.sub_le _ _) (Nat.sub_le _ _))) ?_
    rw [f.quad_scale, mul_pow, Nat.cast_mul, Nat.cast_pow]
    gcongr
  · intro w hw u hu h
    obtain ⟨_, hx, hy⟩ := (f.mem_disc hr).mp hw
    obtain ⟨_, hx', hy'⟩ := (f.mem_disc hr).mp hu
    change (_, _) = (_, _) at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have := (corner z.1 hx).2.2
    have := (corner z.2 hy).2.2
    have := (corner z.1 hx').2.2
    have := (corner z.2 hy').2.2
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm (by omega))
      (Nat.eq_of_mul_eq_mul_left hm (by omega))

lemma cell_upper {m : ℕ} [NeZero m] (hr : 0 ≤ r) (z : ClassPair m) :
    #(f.cell (m * r) z) ≤ #(f.grid r) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  apply card_le_card_of_injOn (fun w => (w.1 / m, w.2 / m))
  · intro w hw
    have h := ((f.mem_disc (mul_nonneg hm.le hr)).mp (mem_filter.mp hw).1).1
    apply (f.mem_grid hr).mpr
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
    rw [← Nat.cast_pow, ← Nat.cast_mul, ← f.quad_scale, Nat.cast_pow, ← mul_pow]
    exact le_trans
      (Nat.cast_le.mpr (f.quad_mono (Nat.mul_div_le _ _) (Nat.mul_div_le _ _))) h
  · intro w hw u hu h
    have he := (mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    have h₁ := congrArg ZMod.val hx
    have h₂ := congrArg ZMod.val hy
    rw [ZMod.val_natCast, ZMod.val_natCast] at h₁ h₂
    obtain ⟨ex, ey⟩ := Prod.mk.inj h
    exact Prod.ext (by rw [← Nat.mod_add_div w.1 m, h₁, ex, Nat.mod_add_div])
      (by rw [← Nat.mod_add_div w.2 m, h₂, ey, Nat.mod_add_div])

lemma mesh (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k) :
    k ^ 2 * #(f.disc r) ≤ #(f.disc (k * r)) ∧
      #(f.disc (k * r)) ≤ k ^ 2 * #(f.grid r) := by
  have : NeZero k := ⟨hk.ne'⟩
  have h : #(f.disc (k * r)) = ∑ z : ClassPair k, #(f.cell (k * r) z) :=
    card_eq_sum_card_fiberwise (f := residue k) (fun _ _ => mem_univ _)
  rw [h]
  constructor
  · simpa only [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
      using sum_le_sum (s := univ)
        (fun z (_ : z ∈ (univ : Finset (ClassPair k))) => f.cell_lower hr z)
  · simpa only [sum_const, card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul, sq]
      using sum_le_sum (s := univ)
        (fun z (_ : z ∈ (univ : Finset (ClassPair k))) => f.cell_upper hr z)

lemma compare_discs (hr : 0 < r) (hs : 0 < s) :
    (#(f.disc r) : ℝ) / r ^ 2 ≤ #(f.grid s) / (s ^ 2 : ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l := (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const hs)
  have u := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_mul_const hr)
  have hl := ((l.mul_const s).pow 2).const_mul (#(f.disc r) : ℝ)
  have hu := ((u.mul_const r).pow 2).const_mul (#(f.grid s) : ℝ)
  simp only [one_mul, Function.comp_def, id_eq] at hl hu
  apply le_of_tendsto_of_tendsto hl hu
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_id.atTop_mul_const hs).eventually (eventually_ge_atTop 1)] with x hx hxs
  change 1 ≤ x * s at hxs
  have hk : 0 < ⌊x * s⌋₊ := Nat.floor_pos.mpr hxs
  have hm : 0 < ⌈x * r⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hkm : (⌊x * s⌋₊ : ℝ) * r ≤ ⌈x * r⌉₊ * (s : ℝ) := by
    calc
      _ ≤ (x * s) * r := by gcongr; exact Nat.floor_le (by positivity)
      _ = x * r * s := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have h := (f.mesh hr.le _ hk).1.trans
    ((card_le_card (f.disc_mono (by positivity) hkm)).trans (f.mesh hs.le _ hm).2)
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  rw [show (⌊x * s⌋₊ : ℝ) / (x * s) * s = ⌊x * s⌋₊ / x by field_simp,
      show (⌈x * r⌉₊ : ℝ) / (x * r) * r = ⌈x * r⌉₊ / x by field_simp, div_pow, div_pow,
      ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_comm] using h'

/-- Quadrant ellipse area constant `sup_{r > 0} #(f.disc r) / r²`. -/
def area : ℝ := ⨆ r : {x : ℝ // 0 < x}, (#(f.disc r.val) : ℝ) / r.val ^ 2

lemma area_upper (hr : 0 < r) : f.area ≤ #(f.grid r) / (r ^ 2 : ℝ) :=
  ciSup_le (fun _ => f.compare_discs (by exact Subtype.property _) hr)

lemma area_le_one : f.area ≤ 1 :=
  ciSup_le fun r => div_le_one_of_le₀ (f.card_disc r.property.le) (sq_nonneg _)

lemma area_lower (hr : 0 < r) : (#(f.disc r) : ℝ) / r ^ 2 ≤ f.area := by
  refine le_ciSup (f := fun s : {x : ℝ // 0 < x} => (#(f.disc s.val) : ℝ) / s.val ^ 2)
    ?_ ⟨r, hr⟩
  exact ⟨1, by rintro _ ⟨s, rfl⟩; exact div_le_one_of_le₀ (f.card_disc s.property.le) (sq_nonneg _)⟩

lemma area_pos : 0 < f.area := by
  let r : ℝ := f.a + (f.b : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  have hw : (1, 1) ∈ f.disc r := by
    rw [f.mem_disc hr.le]
    refine ⟨?_, by decide, by decide⟩
    simp only [quad, one_pow, mul_one, Nat.cast_add]
    unfold r
    nlinarith [Nat.cast_nonneg (α := ℝ) f.a, Nat.cast_nonneg (α := ℝ) f.b]
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast card_pos.mpr ⟨_, hw⟩) (by positivity))
    (f.area_lower hr)

lemma cell_discrepancy {m : ℕ} [NeZero m] (hr : 0 < r) (z : ClassPair m) :
    |(#(f.cell r z) : ℝ) - f.area * (r / m) ^ 2| ≤ 2 * (r + 1) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : 0 < r / m := by positivity
  have h₁ := f.cell_lower hd.le z
  have h₂ := f.cell_upper hd.le z
  rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)] at h₁ h₂
  have h₃ := (div_le_iff₀ (by positivity)).mp (f.area_lower hd)
  have h₄ := (le_div_iff₀ (by positivity)).mp (f.area_upper hd)
  have h₅ := f.grid_diff hd.le
  have h₆ := div_le_self hr.le hm
  have h₇ := (Nat.cast_le (α := ℝ)).mpr h₁
  have h₈ := (Nat.cast_le (α := ℝ)).mpr h₂
  rw [abs_le]
  constructor <;> linarith

end CellsAndArea

section SieveAndScale

variable (f : Form) {r : ℝ} {m d : ℕ} (z : ClassPair m)

/-- Coprime lattice pairs in `f.cell r z`. -/
def primitive (r : ℝ) (z : ClassPair m) : Finset (ℕ × ℕ) :=
  (f.cell r z).filter fun w => Nat.Coprime w.1 w.2

/-- Common-multiple lattice pairs `(d ∣ w.1 ∧ d ∣ w.2)` in `f.cell r z`. -/
def multiples (r : ℝ) (z : ClassPair m) (d : ℕ) : Finset (ℕ × ℕ) :=
  (f.cell r z).filter fun w => d ∣ w.1 ∧ d ∣ w.2

lemma multiples_bound (hr : 0 ≤ r) {d : ℕ} (h : (f.multiples r z d).Nonempty) :
    0 < d ∧ (d : ℝ) ≤ r := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hw, hd, _⟩ := mem_filter.mp hw
  obtain ⟨hq, hx, _⟩ := (f.mem_disc hr).mp (mem_filter.mp hw).1
  exact ⟨Nat.pos_of_dvd_of_pos hd hx,
    le_trans (Nat.cast_le.mpr (Nat.le_of_dvd hx hd)) (f.bounds hr hq).1⟩

lemma sieve (hr : 0 ≤ r) :
    (#(f.primitive r z) : ℝ) = ∑' d : ℕ, (moebius d : ℝ) * #(f.multiples r z d) := by
  let t := range (⌊r⌋₊ + 1)
  rw [tsum_eq_sum (s := t)]
  · have hs (w : ℕ × ℕ) (hw : w ∈ f.cell r z) :
        ∑ d ∈ t, (if d ∣ w.1 ∧ d ∣ w.2 then (moebius d : ℝ) else 0) =
          if Nat.Coprime w.1 w.2 then (1 : ℝ) else 0 := by
      have hx := ((f.mem_disc hr).mp (mem_filter.mp hw).1).2.1
      have h₀ : Nat.gcd w.1 w.2 ≠ 0 := (Nat.gcd_pos_of_pos_left _ hx).ne'
      simp only [← sum_filter, Nat.coprime_iff_gcd_eq_one, ← mobius_indicator]
      have he : t.filter (fun d => d ∣ w.1 ∧ d ∣ w.2) = (Nat.gcd w.1 w.2).divisors := by
        ext d
        rw [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, and_iff_left h₀,
          and_iff_right_of_imp]
        intro hd
        have h := (f.multiples_bound z hr (d := d) ⟨w, mem_filter.mpr ⟨hw, hd⟩⟩).2
        exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h))
      rw [he]
    rw [primitive, ← sum_boole]
    refine (sum_congr rfl fun w hw => (hs w hw).symm).trans ?_
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, multiples]
  · intro d hd
    have hh : f.multiples r z d = ∅ := by
      by_contra! h
      have := (f.multiples_bound z hr h).2
      exact hd (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor this)))
    simp [hh]

lemma unit_of_multiple (hz : IsCoprime z.1 z.2) {d : ℕ}
    (h : (f.multiples r z d).Nonempty) : Nat.Coprime d m := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨hw, ⟨u, hu⟩, ⟨v, hv⟩⟩ := mem_filter.mp hw
  have he := (mem_filter.mp hw).2
  obtain ⟨a, b, hab⟩ := hz
  rw [← he] at hab
  simp only [residue, hu, hv, Nat.cast_mul] at hab
  apply (ZMod.isUnit_iff_coprime d m).mp
  exact isUnit_of_dvd_one ⟨a * u + b * v, hab.symm.trans (by ring)⟩

/-- Rescale a residue class modulo `m` by `(d : ZMod m)⁻¹`. -/
def reduceClass (d : ℕ) (z : ClassPair m) : ClassPair m :=
  ((d : ZMod m)⁻¹ * z.1, (d : ZMod m)⁻¹ * z.2)

lemma scale_mem (hr : 0 ≤ r) (hd : 0 < d) (hc : Nat.Coprime d m) (x y : ℕ) :
    (d * x, d * y) ∈ f.cell r z ↔ (x, y) ∈ f.cell (r / d) (reduceClass d z) := by
  have hp : 0 < (d : ℝ) := by positivity
  simp only [cell, mem_filter, f.mem_disc hr, f.mem_disc (div_nonneg hr hp.le),
    Nat.mul_pos_iff_of_pos_left hd, residue, reduceClass, Prod.ext_iff,
    div_residue hc, f.quad_scale, Nat.cast_mul, Nat.cast_pow, div_pow,
    le_div_iff₀ (sq_pos_of_pos hp), mul_comm ((d : ℝ) ^ 2)]

lemma multiples_eq (hr : 0 ≤ r) (hd : 0 < d) (hc : Nat.Coprime d m) :
    #(f.multiples r z d) = #(f.cell (r / d) (reduceClass d z)) := by
  symm
  apply card_bij (fun w _ => (d * w.1, d * w.2))
  · intro w hw
    exact mem_filter.mpr
      ⟨(f.scale_mem z hr hd hc _ _).mpr hw, dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro w _ u _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd h₁) (Nat.eq_of_mul_eq_mul_left hd h₂)
  · rintro ⟨x, y⟩ h
    obtain ⟨h, ⟨u, hu⟩, ⟨v, hv⟩⟩ := mem_filter.mp h
    change x = _ at hu
    change y = _ at hv
    subst x y
    exact ⟨(u, v), (f.scale_mem z hr hd hc u v).mp h, rfl⟩

lemma refined_cell [NeZero m] (hr : 0 < r) :
    |(#(f.cell r z) : ℝ) - f.area * (r / m) ^ 2| ≤ 4 * r ^ (3 / 2 : ℝ) := by
  rcases le_total 1 r with h | h
  · refine (f.cell_discrepancy hr z).trans ?_
    have h' := Real.self_le_rpow_of_one_le h (by norm_num : (1 : ℝ) ≤ 3 / 2)
    linarith
  · have hl : (#(f.cell r z) : ℝ) ≤ r ^ 2 :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (f.card_disc hr.le)
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
    have hu : f.area * (r / m) ^ 2 ≤ r ^ 2 :=
      (mul_le_of_le_one_left (by positivity) f.area_le_one).trans
        (by gcongr; exact div_le_self hr.le hm)
    have hr' : r ^ 2 ≤ r ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr h (by norm_num)
    have h₀ := mul_nonneg f.area_pos.le (sq_nonneg (r / (m : ℝ)))
    rw [abs_le]
    constructor <;> linarith [sq_nonneg r, Nat.cast_nonneg (α := ℝ) #(f.cell r z)]

end SieveAndScale

end Form

/-! ## Unified coset primitive-vector discrepancy -/

/-- Termwise Möbius-rescaled coset discrepancy bound for divisor `d`. -/
lemma coset_scale_error {m : ℕ} {X A K : ℝ}
    (multCount : ℕ → ℕ) (cellCount : ClassPair m → ℝ → ℕ)
    (z : ClassPair m) (hX : 0 < X) (hK : 0 ≤ K)
    (hmult_eq : ∀ d : ℕ, 0 < d → Nat.Coprime d m →
      multCount d = cellCount (Form.reduceClass d z) (X / d))
    (hmult_zero : ∀ d : ℕ, ¬ Nat.Coprime d m → multCount d = 0)
    (hcell : ∀ (w : ClassPair m) {Y : ℝ}, 0 < Y →
      |(cellCount w Y : ℝ) - A * (Y / m) ^ 2| ≤ K * Y ^ (3 / 2 : ℝ))
    (d : ℕ) :
    ‖(moebius d : ℝ) * multCount d - factor m d * (A * (X / m) ^ 2)‖ ≤
      K * X ^ (3 / 2 : ℝ) * (1 / (d : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  by_cases hd : d = 0
  · subst d
    simp [factor, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  by_cases hc : Nat.Coprime d m
  · have hd' := Nat.pos_of_ne_zero hd
    rw [hmult_eq d hd' hc, factor, ite_eq_left hc]
    have hh := hcell (Form.reduceClass d z) (show 0 < X / d by positivity)
    rw [show (moebius d : ℝ) / d ^ 2 * (A * (X / m) ^ 2) =
        (moebius d : ℝ) * (A * (X / d / m) ^ 2) by ring, ← mul_sub, abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
    · exact_mod_cast abs_moebius_le_one (n := d)
    · rw [Real.div_rpow hX.le (by positivity)] at hh
      exact hh.trans_eq (by ring)
  · rw [hmult_zero d hc, Nat.cast_zero, mul_zero, factor, ite_eq_right hc,
      zero_mul, sub_zero, abs_zero]
    positivity

/-- Summed Möbius coset sieve discrepancy bound for primitive lattice vectors. -/
theorem coset_primitive_error {m : ℕ} {X A K primCount : ℝ}
    (multCount : ℕ → ℕ) (cellCount : ClassPair m → ℝ → ℕ)
    (z : ClassPair m) (hX : 0 < X) (hK : 0 ≤ K)
    (hsieve : HasSum (fun d : ℕ => (moebius d : ℝ) * multCount d) primCount)
    (hmult_eq : ∀ d : ℕ, 0 < d → Nat.Coprime d m →
      multCount d = cellCount (Form.reduceClass d z) (X / d))
    (hmult_zero : ∀ d : ℕ, ¬ Nat.Coprime d m → multCount d = 0)
    (hcell : ∀ (w : ClassPair m) {Y : ℝ}, 0 < Y →
      |(cellCount w Y : ℝ) - A * (Y / m) ^ 2| ≤ K * Y ^ (3 / 2 : ℝ)) :
    |primCount - density m * (A * (X / m) ^ 2)| ≤
      (K / 4) * sieveCost * X ^ (3 / 2 : ℝ) := by
  have h₂ := (factor_summable m).hasSum.mul_right (A * (X / m) ^ 2)
  have h₃ := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
    (K * X ^ (3 / 2 : ℝ))
  have hs := hsieve.sub h₂
  rw [density, ← hs.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans ?_
  refine (hs.summable.norm.tsum_le_tsum
    (coset_scale_error multCount cellCount z hX hK hmult_eq hmult_zero hcell) h₃).trans ?_
  rw [tsum_mul_left, sieveCost]
  exact le_of_eq (by ring)

namespace Form

variable (f : Form) {r : ℝ} {m : ℕ} [NeZero m] (z : ClassPair m)

theorem primitive_error (hr : 0 < r) (hz : IsCoprime z.1 z.2) :
    |(#(f.primitive r z) : ℝ) - density m * (f.area * (r / m) ^ 2)| ≤
      sieveCost * r ^ (3 / 2 : ℝ) := by
  have hsum : Summable (fun d : ℕ => (moebius d : ℝ) * #(f.multiples r z d)) := by
    refine summable_of_ne_finset_zero (s := range (⌊r⌋₊ + 1)) ?_
    intro d hd
    have hh : f.multiples r z d = ∅ := by
      by_contra! h
      have := (f.multiples_bound z hr.le h).2
      exact hd (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor this)))
    simp [hh]
  have hsieve : HasSum (fun d : ℕ => (moebius d : ℝ) * #(f.multiples r z d))
      (#(f.primitive r z) : ℝ) := by
    rw [f.sieve z hr.le]
    exact hsum.hasSum
  have he := coset_primitive_error (K := 4)
    (fun d => #(f.multiples r z d)) (fun w Y => #(f.cell Y w))
    z hr (by norm_num) hsieve
    (fun _ hd hc => f.multiples_eq z hr.le hd hc)
    (fun d hc => card_eq_zero.mpr <| by
      by_contra h
      exact hc (f.unit_of_multiple z hz (nonempty_iff_ne_empty.mpr h)))
    (fun w _ hY => f.refined_cell w hY)
  simpa using he

end Form

end TruthMines.Core.NumberTheory.Campana
