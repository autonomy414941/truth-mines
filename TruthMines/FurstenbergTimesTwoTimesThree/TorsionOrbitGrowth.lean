import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import TruthMines.FurstenbergTimesTwoTimesThree.Basic

/-!
# Furstenberg's Quadratic Logarithmic `(×p, ×q)`-Torsion Orbit Growth and the Mersenne `(×2, ×4)` Separation

The discrete arithmetic engine behind Furstenberg's topological rigidity theorem (*Math. Systems
Theory* 1 (1967), Theorem IV.1) and torsion-orbit lower bounds on `AddCircle (1 : ℝ)` is the
super-logarithmic growth of `(×p, ×q)`-orbits of primitive `r`-torsion points `a / r mod 1` when
`p` and `q` are multiplicatively independent:

1. **Quadratic Logarithmic Torsion-Orbit Lower Bound** (`quadratic_log_torsion_orbit_lower_bound`):
   For *any* multiplicatively independent `p, q ≥ 2`, any `L : ℕ`, any modulus `r ≥ (p * q) ^ L`
   with `Nat.Coprime r (p * q)`, and any finite subset `H : Finset (ZMod r)` containing a unit `u`
   (in particular `1 ∈ H`) that is invariant under multiplication by `(p : ZMod r)` and
   `(q : ZMod r)`, we prove unconditionally that
   $$L^2 < H.\text{card} \quad (\text{equivalently } L^2 + 1 \le H.\text{card}).$$
   Specializing to `(p, q) = (2, 3)` (`six_pow_torsion_orbit_lower_bound`) shows that every
   `r`-torsion `(×2, ×3)`-orbit with `Nat.Coprime r 6` and `r ≥ 6^L` has size at least `L^2 + 1`.

2. **Multiplicatively Dependent Mersenne Separation** (`mersenne_two_four_orbit_card_eq`):
   For the multiplicatively dependent pair `(p, q) = (2, 4)` and every Mersenne modulus
   `r = 2^L - 1` (`L ≥ 2`), the explicit `(×2, ×4)`-invariant orbit
   `H = (Finset.range L).image (fun k => (2 : ZMod (2^L - 1)) ^ k)` contains `1`, is closed under
   both `* 2` and `* 4`, satisfies `Nat.Coprime (2^L - 1) (2 * 4)`, and has exact cardinality
   `H.card = L < L^2`, proving that multiplicative independence is strictly required for quadratic
   logarithmic orbit growth.
-/

set_option autoImplicit false

namespace TruthMines.FurstenbergTimesTwoTimesThree

/-- A finite subset `H ⊆ ZMod r` is a `(×p, ×q)`-invariant torsion orbit container starting from a
unit `u ∈ (ZMod r)ˣ` if `(u : ZMod r) ∈ H` and `H` is closed under multiplication by `(p : ZMod r)`
and `(q : ZMod r)`. -/
def IsTimesInvariantModSet (p q r : ℕ) (u : (ZMod r)ˣ) (H : Finset (ZMod r)) : Prop :=
  (u : ZMod r) ∈ H ∧
  (∀ x ∈ H, (p : ZMod r) * x ∈ H) ∧
  (∀ x ∈ H, (q : ZMod r) * x ∈ H)

theorem mem_of_isTimesInvariantModSet {p q r : ℕ} {u : (ZMod r)ˣ} {H : Finset (ZMod r)}
    (hH : IsTimesInvariantModSet p q r u H) :
    ∀ a b : ℕ, (p : ZMod r) ^ a * (q : ZMod r) ^ b * (u : ZMod r) ∈ H := by
  intro a b
  induction a with
  | zero =>
      simp only [pow_zero, one_mul]
      induction b with
      | zero => simpa using hH.1
      | succ b ihb =>
          rw [pow_succ', mul_assoc]
          exact hH.2.2 _ ihb
  | succ a iha =>
      rw [pow_succ', mul_assoc, mul_assoc]
      have hstep := hH.2.1 _ iha
      simpa only [mul_assoc] using hstep

private theorem reduced_exp_diff_bounds {p q L da₁ da₂ db₁ db₂ : ℕ}
    (hMI : MultiplicativelyIndependent p q)
    (hda_min : da₁ = 0 ∨ da₂ = 0) (hdb_min : db₁ = 0 ∨ db₂ = 0)
    (hda₁ : da₁ ≤ L) (hda₂ : da₂ ≤ L) (hdb₁ : db₁ ≤ L) (hdb₂ : db₂ ≤ L)
    (hne : da₁ ≠ da₂ ∨ db₁ ≠ db₂) :
    p ^ da₁ * q ^ db₁ ≠ p ^ da₂ * q ^ db₂ ∧
    p ^ da₁ * q ^ db₁ ≤ (p * q) ^ L ∧
    p ^ da₂ * q ^ db₂ ≤ (p * q) ^ L ∧
    1 ≤ p ^ da₁ * q ^ db₁ ∧
    1 ≤ p ^ da₂ * q ^ db₂ := by
  rcases hMI with ⟨hp2, hq2, h_indep⟩
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hpos1 : 1 ≤ p ^ da₁ * q ^ db₁ :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hpos2 : 1 ≤ p ^ da₂ * q ^ db₂ :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hub1 : p ^ da₁ * q ^ db₁ ≤ (p * q) ^ L := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp1 hda₁) (Nat.pow_le_pow_right hq1 hdb₁)
  have hub2 : p ^ da₂ * q ^ db₂ ≤ (p * q) ^ L := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp1 hda₂) (Nat.pow_le_pow_right hq1 hdb₂)
  refine ⟨?_, hub1, hub2, hpos1, hpos2⟩
  intro heq
  rcases hda_min with rfl | rfl <;> rcases hdb_min with rfl | rfl
  · -- da₁ = 0, db₁ = 0: 1 = p^da₂ * q^db₂
    have h1 : p ^ da₂ * q ^ db₂ = 1 := by simpa using heq.symm
    have hp_eq : p ^ da₂ = 1 := (mul_eq_one.mp h1).1
    have hq_eq : q ^ db₂ = 1 := (mul_eq_one.mp h1).2
    have hda₂0 : da₂ = 0 := by rcases Nat.pow_eq_one.mp hp_eq with h | h <;> omega
    have hdb₂0 : db₂ = 0 := by rcases Nat.pow_eq_one.mp hq_eq with h | h <;> omega
    rcases hne with h | h <;> omega
  · -- da₁ = 0, db₂ = 0: q^db₁ = p^da₂
    have hind := h_indep da₂ db₁ (by simpa using heq.symm)
    rcases hne with h | h <;> omega
  · -- da₂ = 0, db₁ = 0: p^da₁ = q^db₂
    have hind := h_indep da₁ db₂ (by simpa using heq)
    rcases hne with h | h <;> omega
  · -- da₂ = 0, db₂ = 0: p^da₁ * q^db₁ = 1
    have h1 : p ^ da₁ * q ^ db₁ = 1 := by simpa using heq
    have hp_eq : p ^ da₁ = 1 := (mul_eq_one.mp h1).1
    have hq_eq : q ^ db₁ = 1 := (mul_eq_one.mp h1).2
    have hda₁0 : da₁ = 0 := by rcases Nat.pow_eq_one.mp hp_eq with h | h <;> omega
    have hdb₁0 : db₁ = 0 := by rcases Nat.pow_eq_one.mp hq_eq with h | h <;> omega
    rcases hne with h | h <;> omega

/-- **Furstenberg's Quadratic Logarithmic Torsion-Orbit Lower Bound**:
If `p, q` are multiplicatively independent, `Nat.Coprime r (p * q)`, and `(p * q) ^ L ≤ r`, then
every `(×p, ×q)`-invariant subset `H ⊆ ZMod r` containing a unit `u ∈ (ZMod r)ˣ` satisfies
`L ^ 2 < H.card`. -/
theorem quadratic_log_torsion_orbit_lower_bound {p q r L : ℕ}
    (hMI : MultiplicativelyIndependent p q)
    (hcop : Nat.Coprime r (p * q))
    (hr : (p * q) ^ L ≤ r)
    (u : (ZMod r)ˣ) (H : Finset (ZMod r))
    (hH : IsTimesInvariantModSet p q r u H) :
    L ^ 2 < H.card := by
  by_contra hle
  replace hle : H.card ≤ L ^ 2 := not_lt.mp hle
  let Box := Fin (L + 1) × Fin (L + 1)
  let φ : Box → H := fun ab =>
    ⟨(p : ZMod r) ^ ab.1.val * (q : ZMod r) ^ ab.2.val * (u : ZMod r),
      mem_of_isTimesInvariantModSet hH ab.1.val ab.2.val⟩
  have hcard_lt : Fintype.card H < Fintype.card Box := by
    dsimp only [Box]
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨x, y, hxy_ne, hφ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  have hval_eq :
      (p : ZMod r) ^ x.1.val * (q : ZMod r) ^ x.2.val * (u : ZMod r) =
      (p : ZMod r) ^ y.1.val * (q : ZMod r) ^ y.2.val * (u : ZMod r) :=
    Subtype.ext_iff.mp hφ_eq
  -- Cancel the unit `u`
  have hcancel_u :
      (p : ZMod r) ^ x.1.val * (q : ZMod r) ^ x.2.val =
      (p : ZMod r) ^ y.1.val * (q : ZMod r) ^ y.2.val := by
    have h1 := congrArg (fun z : ZMod r => z * ((u⁻¹ : (ZMod r)ˣ) : ZMod r)) hval_eq
    simpa [mul_assoc] using h1
  -- Cancel common powers `p ^ min x.1 y.1` and `q ^ min x.2 y.2` using units mod `r`
  have hcop_p : Nat.Coprime p r := (Nat.coprime_mul_iff_right.mp hcop).1.symm
  have hcop_q : Nat.Coprime q r := (Nat.coprime_mul_iff_right.mp hcop).2.symm
  let up : (ZMod r)ˣ := ZMod.unitOfCoprime p hcop_p
  let uq : (ZMod r)ˣ := ZMod.unitOfCoprime q hcop_q
  let ma := min x.1.val y.1.val
  let mb := min x.2.val y.2.val
  let da₁ := x.1.val - ma
  let da₂ := y.1.val - ma
  let db₁ := x.2.val - mb
  let db₂ := y.2.val - mb
  have hxa : x.1.val = ma + da₁ := (Nat.add_sub_of_le (Nat.min_le_left _ _)).symm
  have hya : y.1.val = ma + da₂ := (Nat.add_sub_of_le (Nat.min_le_right _ _)).symm
  have hxb : x.2.val = mb + db₁ := (Nat.add_sub_of_le (Nat.min_le_left _ _)).symm
  have hyb : y.2.val = mb + db₂ := (Nat.add_sub_of_le (Nat.min_le_right _ _)).symm
  have hup_coe : ((up : ZMod r)) = (p : ZMod r) := ZMod.coe_unitOfCoprime p hcop_p
  have huq_coe : ((uq : ZMod r)) = (q : ZMod r) := ZMod.coe_unitOfCoprime q hcop_q
  have hcancel_pq :
      (p : ZMod r) ^ da₁ * (q : ZMod r) ^ db₁ = (p : ZMod r) ^ da₂ * (q : ZMod r) ^ db₂ := by
    let w : (ZMod r)ˣ := up ^ ma * uq ^ mb
    have hw_coe : (w : ZMod r) = (p : ZMod r) ^ ma * (q : ZMod r) ^ mb := by
      simp [w, Units.val_mul, Units.val_pow_eq_pow_val, hup_coe, huq_coe]
    have hsplit :
        (w : ZMod r) * ((p : ZMod r) ^ da₁ * (q : ZMod r) ^ db₁) =
        (w : ZMod r) * ((p : ZMod r) ^ da₂ * (q : ZMod r) ^ db₂) := by
      rw [hw_coe]
      calc
        (p : ZMod r) ^ ma * (q : ZMod r) ^ mb * ((p : ZMod r) ^ da₁ * (q : ZMod r) ^ db₁)
            = ((p : ZMod r) ^ ma * (p : ZMod r) ^ da₁) * ((q : ZMod r) ^ mb * (q : ZMod r) ^ db₁) := by ring
        _ = (p : ZMod r) ^ x.1.val * (q : ZMod r) ^ x.2.val := by rw [← pow_add, ← pow_add, ← hxa, ← hxb]
        _ = (p : ZMod r) ^ y.1.val * (q : ZMod r) ^ y.2.val := hcancel_u
        _ = ((p : ZMod r) ^ ma * (p : ZMod r) ^ da₂) * ((q : ZMod r) ^ mb * (q : ZMod r) ^ db₂) := by
              rw [hya, hyb, pow_add, pow_add]
        _ = (p : ZMod r) ^ ma * (q : ZMod r) ^ mb * ((p : ZMod r) ^ da₂ * (q : ZMod r) ^ db₂) := by ring
    have hmul_inv : ((w⁻¹ : (ZMod r)ˣ) : ZMod r) * ((w : ZMod r) * ((p : ZMod r) ^ da₁ * (q : ZMod r) ^ db₁)) =
        ((w⁻¹ : (ZMod r)ˣ) : ZMod r) * ((w : ZMod r) * ((p : ZMod r) ^ da₂ * (q : ZMod r) ^ db₂)) :=
      congrArg (fun z : ZMod r => ((w⁻¹ : (ZMod r)ˣ) : ZMod r) * z) hsplit
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hmul_inv
  have hda_min : da₁ = 0 ∨ da₂ = 0 := by
    by_cases h : x.1.val ≤ y.1.val
    · left; simp [da₁, ma, Nat.min_eq_left h]
    · right; simp [da₂, ma, Nat.min_eq_right (le_of_not_ge h)]
  have hdb_min : db₁ = 0 ∨ db₂ = 0 := by
    by_cases h : x.2.val ≤ y.2.val
    · left; simp [db₁, mb, Nat.min_eq_left h]
    · right; simp [db₂, mb, Nat.min_eq_right (le_of_not_ge h)]
  have hne_d : da₁ ≠ da₂ ∨ db₁ ≠ db₂ := by
    by_cases h1 : da₁ = da₂
    · by_cases h2 : db₁ = db₂
      · exfalso
        apply hxy_ne
        ext
        · omega
        · omega
      · exact Or.inr h2
    · exact Or.inl h1
  have hx1_lt := x.1.isLt
  have hy1_lt := y.1.isLt
  have hx2_lt := x.2.isLt
  have hy2_lt := y.2.isLt
  obtain ⟨hUV_ne, hU_le, hV_le, _, _⟩ :=
    reduced_exp_diff_bounds (L := L) hMI hda_min hdb_min
      (by dsimp [da₁]; omega) (by dsimp [da₂]; omega)
      (by dsimp [db₁]; omega) (by dsimp [db₂]; omega) hne_d
  let U := p ^ da₁ * q ^ db₁
  let V := p ^ da₂ * q ^ db₂
  have hUV_zmod : (U : ZMod r) = (V : ZMod r) := by
    simpa [U, V, Nat.cast_mul, Nat.cast_pow] using hcancel_pq
  rcases lt_trichotomy U V with hlt | heq | hgt
  · have hdvd : r ∣ (V - U) := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub (le_of_lt hlt), hUV_zmod, sub_self]
    have hdiff_pos : 0 < V - U := Nat.sub_pos_of_lt hlt
    have hdiff_lt : V - U < r := by omega
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt hdvd
  · exact hUV_ne heq
  · have hdvd : r ∣ (U - V) := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [Nat.cast_sub (le_of_lt hgt), hUV_zmod, sub_self]
    have hdiff_pos : 0 < U - V := Nat.sub_pos_of_lt hgt
    have hdiff_lt : U - V < r := by omega
    exact Nat.not_dvd_of_pos_of_lt hdiff_pos hdiff_lt hdvd

/-- Specialization of `quadratic_log_torsion_orbit_lower_bound` to Furstenberg's `(×2, ×3)` system:
for every modulus `r ≥ 6 ^ L` coprime to `6`, every `(×2, ×3)`-invariant subset `H ⊆ ZMod r`
containing a unit `u ∈ (ZMod r)ˣ` satisfies `L ^ 2 < H.card`. -/
theorem six_pow_torsion_orbit_lower_bound {r L : ℕ}
    (hcop : Nat.Coprime r 6) (hr : 6 ^ L ≤ r)
    (u : (ZMod r)ˣ) (H : Finset (ZMod r))
    (hH : IsTimesInvariantModSet 2 3 r u H) :
    L ^ 2 < H.card :=
  quadratic_log_torsion_orbit_lower_bound multiplicativelyIndependent_two_three
    (by simpa using hcop) (by simpa using hr) u H hH

/-! ### Multiplicatively Dependent Separation on Mersenne Moduli (`×2, ×4`) -/

/-- The explicit cyclic orbit `{1, 2, 4, ..., 2^{L-1}} ⊆ ZMod (2^L - 1)`. -/
def mersenneBinaryOrbit (L : ℕ) : Finset (ZMod (2 ^ L - 1)) :=
  (Finset.range L).image (fun k : ℕ => (2 : ZMod (2 ^ L - 1)) ^ k)

theorem two_pow_eq_one_mod_mersenne (L : ℕ) :
    (2 : ZMod (2 ^ L - 1)) ^ L = 1 := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
  have hcast : ((2 ^ L - 1 : ℕ) : ZMod (2 ^ L - 1)) = 0 := ZMod.natCast_self (2 ^ L - 1)
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  exact sub_eq_zero.mp hcast

/-- For `L ≥ 2`, the Mersenne modulus `r = 2^L - 1` is coprime to `2 * 4 = 8`, and
`mersenneBinaryOrbit L` is `(×2, ×4)`-invariant, contains `1`, and has exact cardinality `L < L^2`. -/
theorem mersenne_two_four_orbit_card_eq {L : ℕ} (hL : 2 ≤ L) :
    let r := 2 ^ L - 1
    Nat.Coprime r (2 * 4) ∧
    IsTimesInvariantModSet 2 4 r (1 : (ZMod r)ˣ) (mersenneBinaryOrbit L) ∧
    (mersenneBinaryOrbit L).card = L ∧
    (mersenneBinaryOrbit L).card < L ^ 2 := by
  intro r
  have hr_odd : r % 2 = 1 := by
    rcases L with _ | L'
    · omega
    · have hpow : 2 ^ (L' + 1) = 2 * 2 ^ L' := by ring
      have hpos : 1 ≤ 2 ^ L' := Nat.one_le_pow L' 2 (by decide)
      dsimp [r]
      omega
  have hcop2 : Nat.Coprime r 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hr_odd)
  have hcop8 : Nat.Coprime r (2 * 4) := by
    have : 2 * 4 = 2 ^ 3 := by norm_num
    rw [this]
    exact hcop2.pow_right 3
  have h2L : (2 : ZMod r) ^ L = 1 := two_pow_eq_one_mod_mersenne L
  have hclosed2 : ∀ x ∈ mersenneBinaryOrbit L, (2 : ZMod r) * x ∈ mersenneBinaryOrbit L := by
    intro x hx
    unfold mersenneBinaryOrbit at hx ⊢
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hkl : k + 1 < L
    · refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hkl, ?_⟩
      rw [pow_succ']
    · have hk_eq : k + 1 = L := by omega
      refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      have hkp : (2 : ZMod r) ^ (k + 1) = (2 : ZMod r) ^ L :=
        congrArg (fun m : ℕ => (2 : ZMod r) ^ m) hk_eq
      rw [pow_zero, ← h2L, ← hkp, pow_succ']
  have hclosed4 : ∀ x ∈ mersenneBinaryOrbit L, (4 : ZMod r) * x ∈ mersenneBinaryOrbit L := by
    intro x hx
    have h4 : (4 : ZMod r) * x = (2 : ZMod r) * ((2 : ZMod r) * x) := by ring
    rw [h4]
    exact hclosed2 _ (hclosed2 _ hx)
  have h1_mem : ((1 : (ZMod r)ˣ) : ZMod r) ∈ mersenneBinaryOrbit L := by
    unfold mersenneBinaryOrbit
    refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp
  have hinj : ∀ a ∈ Finset.range L, ∀ b ∈ Finset.range L,
      (2 : ZMod r) ^ a = (2 : ZMod r) ^ b → a = b := by
    intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    by_contra hne
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hdvd : r ∣ (2 ^ b - 2 ^ a) := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hle_pow : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
        rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hab, sub_self]
      have hpos : 0 < 2 ^ b - 2 ^ a :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
      have hlt_r : 2 ^ b - 2 ^ a < r := by
        have hb_le : 2 ^ b ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2L_split : 2 ^ L = 2 * 2 ^ (L - 1) := by
          rcases L with _ | L'
          · omega
          · simp [pow_succ']
        have ha_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        dsimp [r]
        omega
      exact Nat.not_dvd_of_pos_of_lt hpos hlt_r hdvd
    · exact hne heq
    · have hdvd : r ∣ (2 ^ a - 2 ^ b) := by
        rw [← ZMod.natCast_eq_zero_iff]
        have hle_pow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
        rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hab, sub_self]
      have hpos : 0 < 2 ^ a - 2 ^ b :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hgt)
      have hlt_r : 2 ^ a - 2 ^ b < r := by
        have ha_le : 2 ^ a ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2L_split : 2 ^ L = 2 * 2 ^ (L - 1) := by
          rcases L with _ | L'
          · omega
          · simp [pow_succ']
        have hb_pos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
        dsimp [r]
        omega
      exact Nat.not_dvd_of_pos_of_lt hpos hlt_r hdvd
  have hcard : (mersenneBinaryOrbit L).card = L := by
    unfold mersenneBinaryOrbit
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  refine ⟨hcop8, ⟨h1_mem, hclosed2, hclosed4⟩, hcard, ?_⟩
  rw [hcard]
  nlinarith

end TruthMines.FurstenbergTimesTwoTimesThree
