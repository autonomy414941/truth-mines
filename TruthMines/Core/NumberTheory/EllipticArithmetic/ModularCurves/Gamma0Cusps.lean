module

public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.Data.ZMod.Units

/-!
# Cusps of the Hecke congruence subgroups

The Γ₀(N)-orbit type is Mathlib's actual cusp-orbit quotient. The
coordinate at a rational cusp is transported from infinity by an integral
special linear matrix. We compute both the orbits and the real periods in
these coordinates, including the level-one and infinity cases.
-/

@[expose] public section

open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup ModularGroup CongruenceSubgroup OnePoint
open scoped MatrixGroups

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Mathlib's actual orbits of parabolic fixed points for the real image of Γ₀(N). -/
abbrev Gamma0Cusps (N : ℕ) :=
  CuspOrbits (Gamma0 N : Subgroup (GL (Fin 2) ℝ))

/-- The cusp represented by the first column of the integral matrix 'g'. -/
noncomputable def gamma0Cusp (N : ℕ) [NeZero N] (g : SL(2, ℤ)) : Gamma0Cusps N :=
  cosetToCuspOrbit (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ⟦g⁻¹⟧

/-- The possible reduced denominator divisors of the level. -/
abbrev Gamma0CuspDivisor (N : ℕ) := {d : ℕ // d ∈ N.divisors}

/-- The modulus for the numerator at a cusp with denominator divisor d. -/
abbrev gamma0CuspLabelModulus (N d : ℕ) := Nat.gcd d (N / d)

/-- The standard labels for Γ₀(N)-cusps: a denominator divisor and a unit residue. -/
def Gamma0CuspLabels (N : ℕ) :=
  Σ d : Gamma0CuspDivisor N, (ZMod (gamma0CuspLabelModulus N d.val))ˣ

/-- Lower-left entry of a transport between two integral cusp coordinates. -/
theorem cuspTransport_lowerLeft (g h : SL(2, ℤ)) (t : ℤ) :
    (h * T ^ t * g⁻¹ : SL(2, ℤ)) 1 0 =
      h 1 0 * g 1 1 - g 1 0 * h 1 1 - t * g 1 0 * h 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Lower-left entry of a translation in the coordinate at a single cusp. -/
theorem cuspTranslation_lowerLeft (g : SL(2, ℤ)) (t : ℤ) :
    (g * T ^ t * g⁻¹ : SL(2, ℤ)) 1 0 = -t * (g 1 0)^2 := by
  rw [cuspTransport_lowerLeft]
  ring

/-- Membership in Γ₀(N) of a translation in the actual cusp coordinate. -/
theorem cuspTranslation_mem_iff (N : ℕ) (g : SL(2, ℤ)) (t : ℤ) :
    g * T ^ t * g⁻¹ ∈ Gamma0 N ↔ (N : ℤ) ∣ t * (g 1 0)^2 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, cuspTranslation_lowerLeft, neg_mul]
  exact dvd_neg

/-- The exact integral width formula for the cusp represented by a matrix. -/
def gamma0CuspWidth (N : ℕ) (g : SL(2, ℤ)) : ℤ :=
  (N : ℤ) / (Int.gcd (N : ℤ) ((g 1 0)^2) : ℤ)

theorem gamma0CuspWidth_mem_iff (N : ℕ) [NeZero N] (g : SL(2, ℤ)) (t : ℤ) :
    g * T ^ t * g⁻¹ ∈ Gamma0 N ↔ gamma0CuspWidth N g ∣ t := by
  rw [cuspTranslation_mem_iff]
  let a : ℤ := N
  let b : ℤ := (g 1 0)^2
  let d : ℤ := Int.gcd a b
  change a ∣ t * b ↔ a / d ∣ t
  have haze : a ≠ 0 := by
    change (N : ℤ) ≠ 0
    exact_mod_cast (NeZero.ne N)
  have hdNat : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b haze
  have hd : d ≠ 0 := by
    change (Int.gcd a b : ℤ) ≠ 0
    exact_mod_cast hdNat.ne'
  have hA : (a / d) * d = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  have hB : (b / d) * d = b := Int.ediv_mul_cancel (Int.gcd_dvd_right a b)
  have hc : Int.gcd (a / d) (b / d) = 1 := Int.gcd_ediv_gcd_ediv_gcd hdNat
  constructor
  · rintro ⟨k, hk⟩
    apply Int.dvd_of_dvd_mul_left_of_gcd_one _ hc
    refine ⟨k, mul_right_cancel₀ hd ?_⟩
    calc
      (t * (b / d)) * d = t * ((b / d) * d) := by ring
      _ = t * b := congrArg (t * ·) hB
      _ = a * k := hk
      _ = ((a / d) * d) * k := congrArg (· * k) hA.symm
      _ = ((a / d) * k) * d := by ring
  · rintro ⟨k, hk⟩
    refine ⟨k * (b / d), ?_⟩
    calc
      t * b = ((a / d) * k) * b := congrArg (· * b) hk
      _ = ((a / d) * k) * ((b / d) * d) := congrArg (((a / d) * k) * ·) hB.symm
      _ = ((a / d) * d) * (k * (b / d)) := by ring
      _ = a * (k * (b / d)) := congrArg (· * (k * (b / d))) hA

theorem gamma0CuspWidth_pos (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    0 < gamma0CuspWidth N g := by
  let a : ℤ := N
  let b : ℤ := (g 1 0)^2
  let d : ℤ := Int.gcd a b
  change 0 < a / d
  have ha : 0 < a := by
    change 0 < (N : ℤ)
    exact_mod_cast (NeZero.pos N)
  have hd : 0 ≤ d := by
    change 0 ≤ (Int.gcd a b : ℤ)
    exact_mod_cast (Nat.zero_le (Int.gcd a b))
  have hmul : (a / d) * d = a := Int.ediv_mul_cancel (Int.gcd_dvd_left a b)
  exact pos_of_mul_pos_left (hmul.symm ▸ ha) hd

/-- The classical Γ₀(N) cusp-width theorem: the formula is the least positive
integer translation carrying this cusp coordinate back to Γ₀(N). -/
theorem gamma0CuspWidth_isLeast (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    IsLeast {t : ℤ | 0 < t ∧ g * T ^ t * g⁻¹ ∈ Gamma0 N} (gamma0CuspWidth N g) := by
  refine ⟨⟨gamma0CuspWidth_pos N g, (gamma0CuspWidth_mem_iff N g _).2 dvd_rfl⟩, ?_⟩
  intro t ht
  exact Int.le_of_dvd ht.1 ((gamma0CuspWidth_mem_iff N g t).1 ht.2)

/-- Real Γ₀(N) transported to the coordinate at the cusp represented by g. -/
def gamma0CuspCoordinate (N : ℕ) (g : SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ) :=
  (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).map (MulAut.conj (mapGL ℝ g)⁻¹).toMonoidHom

private theorem realUpperRight_eq_T_zpow (t : ℤ) :
    upperRightHom (t : ℝ) = mapGL ℝ (T ^ t) := by
  simp only [upperRightHom_apply, Units.ext_iff, mapGL_coe_matrix, map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_T_zpow]

private theorem mem_coordinate_iff (N : ℕ) (g : SL(2, ℤ)) (x : GL (Fin 2) ℝ) :
    x ∈ gamma0CuspCoordinate N g ↔ mapGL ℝ g * x * (mapGL ℝ g)⁻¹ ∈
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  simp only [gamma0CuspCoordinate, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp [mul_assoc]⟩
  · rintro ⟨y, hy, hz⟩
    refine ⟨mapGL ℝ y, ⟨y, hy, rfl⟩, ?_⟩
    rw [hz]
    simp [mul_assoc]

/-- Mathlib's real strict periods at a Γ₀(N) cusp are the integer
multiples of the classical width. -/
theorem gamma0Cusp_strictPeriods (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (gamma0CuspCoordinate N g).strictPeriods =
      AddSubgroup.zmultiples (gamma0CuspWidth N g : ℝ) := by
  ext x
  rw [Subgroup.mem_strictPeriods_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · intro hx
    have h := (mem_coordinate_iff N g _).1 hx
    obtain ⟨z, hz, he⟩ := h
    let k := g⁻¹ * z * g
    have hk : mapGL ℝ k = upperRightHom x := by
      simp [k, he, mul_assoc]
    have hxInt : ((k 0 1 : ℤ) : ℝ) = x := by
      simpa [upperRightHom_apply] using congrArg (fun m : GL (Fin 2) ℝ => m.val 0 1) hk
    have hkT : k = T ^ (k 0 1 : ℤ) :=
      mapGL_injective (S := ℝ) (hk.trans (hxInt ▸ realUpperRight_eq_T_zpow (k 0 1)))
    have hzT : g * T ^ (k 0 1 : ℤ) * g⁻¹ = z := by
      rw [← hkT]
      simp [k, mul_assoc]
    have hm : g * T ^ (k 0 1 : ℤ) * g⁻¹ ∈ Gamma0 N := hzT ▸ hz
    obtain ⟨m, hm⟩ := (gamma0CuspWidth_mem_iff N g _).1 hm
    refine ⟨m, ?_⟩
    rw [← hxInt, hm, zsmul_eq_mul', Int.cast_mul]
  · rintro ⟨m, rfl⟩
    rw [mem_coordinate_iff, zsmul_eq_mul', ← Int.cast_mul, realUpperRight_eq_T_zpow]
    exact ⟨g * T ^ (gamma0CuspWidth N g * m) * g⁻¹,
      (gamma0CuspWidth_mem_iff N g _).2 ⟨m, rfl⟩, by simp⟩

/-- Mathlib's analytic strict width in the integral cusp coordinate. -/
theorem gamma0Cusp_strictWidthInfty (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (gamma0CuspCoordinate N g).strictWidthInfty = (gamma0CuspWidth N g : ℝ) := by
  have h := gamma0Cusp_strictPeriods N g
  have : DiscreteTopology (gamma0CuspCoordinate N g).strictPeriods := by
    rw [h]
    infer_instance
  have hpos : 0 < (gamma0CuspWidth N g : ℝ) := by exact_mod_cast gamma0CuspWidth_pos N g
  rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty, Eq.comm,
    AddSubgroup.zmultiples_eq_zmultiples_iff
      (not_isOfFinAddOrder_of_isAddTorsionFree hpos.ne')] at h
  rcases h with h | h
  · exact h.symm
  · linarith [(gamma0CuspCoordinate N g).strictWidthInfty_nonneg]

/-- All Γ₀(N)-cusps are regular, so the ordinary and strict widths agree. -/
theorem gamma0Cusp_widthInfty (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (gamma0CuspCoordinate N g).widthInfty = (gamma0CuspWidth N g : ℝ) := by
  have hn : -1 ∈ gamma0CuspCoordinate N g := by
    rw [mem_coordinate_iff, mul_neg, neg_mul, mul_one, mul_inv_cancel]
    refine ⟨-1, by simp [Gamma0_mem], ?_⟩
    simp only [Units.ext_iff, mapGL_coe_matrix, map_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [Subgroup.widthInfty, Subgroup.adjoinNegOne_eq_self_iff.mpr hn, gamma0Cusp_strictWidthInfty]

private theorem gamma0_cusp_eq_iff_action (N : ℕ) [NeZero N] (g h : SL(2, ℤ)) :
    gamma0Cusp N h = gamma0Cusp N g ↔
      ∃ γ ∈ Gamma0 N, (mapGL ℝ γ) • (mapGL ℝ g • (∞ : OnePoint ℝ)) = mapGL ℝ h • ∞ := by
  simp only [gamma0Cusp, cosetToCuspOrbit_apply_mk, inv_inv, Quotient.eq,
    MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨_, ⟨γ, hγ, rfl⟩⟩, he⟩
    refine ⟨γ, hγ, ?_⟩
    exact congrArg Subtype.val he
  · rintro ⟨γ, hγ, he⟩
    refine ⟨⟨mapGL ℝ γ, ⟨γ, hγ, rfl⟩⟩, ?_⟩
    exact Subtype.ext he

private theorem sl2_fix_infty_iff (g : SL(2, ℤ)) :
    (mapGL ℝ g) • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
  rw [OnePoint.smul_infty_eq_self_iff]
  simp

private theorem sl2_fix_infty_to_translation (g : SL(2, ℤ)) (hg : g 1 0 = 0) :
    ∃ t : ℤ, g = T ^ t ∨ g = -(T ^ t) := by
  have hd : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hg, mul_zero, sub_zero] using det_coe g
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨g 0 1, Or.inl ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h0, h1, hg]
  · refine ⟨-(g 0 1), Or.inr ?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coe_T_zpow, h0, h1, hg]

/-- Integral transport of representatives for Mathlib's actual cusp quotient. -/
theorem gamma0_cusp_eq_iff_transport (N : ℕ) [NeZero N] (g h : SL(2, ℤ)) :
    gamma0Cusp N h = gamma0Cusp N g ↔ ∃ t : ℤ, h * T ^ t * g⁻¹ ∈ Gamma0 N := by
  rw [gamma0_cusp_eq_iff_action]
  constructor
  · rintro ⟨γ, hγ, hg⟩
    let k := h⁻¹ * γ * g
    have hfix : mapGL ℝ k • (∞ : OnePoint ℝ) = ∞ := by
      simp only [k, map_mul, map_inv, mul_smul, hg, inv_smul_smul]
    have hk : h * k * g⁻¹ = γ := by simp [k, mul_assoc]
    rcases sl2_fix_infty_to_translation k ((sl2_fix_infty_iff k).mp hfix) with ⟨t, he | he⟩
    · refine ⟨t, ?_⟩
      rw [he] at hk
      rwa [hk]
    · refine ⟨t, ?_⟩
      rw [he, mul_neg, neg_mul] at hk
      rw [← hk] at hγ
      simpa [Gamma0_mem] using hγ
  · rintro ⟨t, ht⟩
    refine ⟨_, ht, ?_⟩
    have hm : (h * T ^ t * g⁻¹) * g = h * T ^ t := by simp [mul_assoc]
    rw [← mul_smul, ← map_mul, hm, map_mul, mul_smul]
    congr 1
    exact (sl2_fix_infty_iff _).2 (by simp [coe_T_zpow])

private theorem int_dvd_sub_mul_iff_gcd (a b c : ℤ) :
    (∃ t : ℤ, a ∣ c - t * b) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨t, k, hk⟩
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have hc : c = a*k + t*b := by omega
    rw [hc]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  · rintro ⟨m, hm⟩
    refine ⟨m * Int.gcdB a b, m * Int.gcdA a b, ?_⟩
    rw [hm, Int.gcd_eq_gcd_ab]
    ring

/-- Congruence criterion for two arbitrary representatives of cusps of Γ₀(N). -/
theorem gamma0_cusp_eq_iff_gcd (N : ℕ) [NeZero N] (g h : SL(2, ℤ)) :
    gamma0Cusp N h = gamma0Cusp N g ↔
      (Int.gcd (N : ℤ) (g 1 0 * h 1 0) : ℤ) ∣ h 1 0 * g 1 1 - g 1 0 * h 1 1 := by
  rw [gamma0_cusp_eq_iff_transport, ← int_dvd_sub_mul_iff_gcd]
  simp_rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, cuspTransport_lowerLeft, mul_assoc]



private theorem det_entries (g : SL(2, ℤ)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using det_coe g

private theorem gcd_column_product (N : ℕ) [NeZero N] (x y : ℤ)
    {d : ℕ} (hx : Int.gcd x N = d) (hy : Int.gcd y N = d) :
    Int.gcd (N : ℤ) (x * y) = d * Nat.gcd d (N / d) := by
  have hx' : Nat.gcd x.natAbs N = d := by simpa [Int.gcd_eq_natAbs] using hx
  have hy' : Nat.gcd y.natAbs N = d := by simpa [Int.gcd_eq_natAbs] using hy
  have hdN : d ∣ N := hx' ▸ Nat.gcd_dvd_right _ _
  have hdX : d ∣ x.natAbs := hx' ▸ Nat.gcd_dvd_left _ _
  have hdY : d ∣ y.natAbs := hy' ▸ Nat.gcd_dvd_left _ _
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdN (NeZero.pos N)
  let m := N / d
  let u := x.natAbs / d
  let v := y.natAbs / d
  have hu : u.Coprime m := by
    dsimp [u, m]
    rw [← hx']
    exact Nat.coprime_div_gcd_div_gcd (hx'.symm ▸ hd)
  have hv : v.Coprime m := by
    dsimp [v, m]
    rw [← hy']
    exact Nat.coprime_div_gcd_div_gcd (hy'.symm ▸ hd)
  have hN : d * m = N := Nat.mul_div_cancel' hdN
  have hX : d * u = x.natAbs := Nat.mul_div_cancel' hdX
  have hY : d * v = y.natAbs := Nat.mul_div_cancel' hdY
  have hp : x.natAbs * y.natAbs = d * ((u * v) * d) := by
    calc
      x.natAbs * y.natAbs = (d * u) * (d * v) := by rw [hX, hY]
      _ = _ := by ring
  calc
    Int.gcd (N : ℤ) (x * y) = Nat.gcd N (x.natAbs * y.natAbs) := by
      simp [Int.gcd_eq_natAbs, Int.natAbs_mul]
    _ = Nat.gcd (d * m) (d * ((u * v) * d)) := congrArg₂ Nat.gcd hN.symm hp
    _ = d * Nat.gcd m ((u * v) * d) := Nat.gcd_mul_left _ _ _
    _ = _ := by
      rw [Nat.gcd_comm m ((u * v) * d), Nat.Coprime.gcd_mul_left_cancel d (hu.mul_left hv)]

private theorem gcd_column_div (N : ℕ) [NeZero N] (x : ℤ)
    {d : ℕ} (hx : Int.gcd x N = d) :
    Int.gcd (x / (d : ℤ)) (N / d : ℕ) = 1 := by
  have hpos : 0 < Int.gcd x (N : ℤ) := Int.gcd_pos_of_ne_zero_right x (by exact_mod_cast NeZero.ne N)
  rw [Int.natCast_ediv, ← hx]
  exact Int.gcd_ediv_gcd_ediv_gcd hpos

private theorem gcd_column_cofactor (N : ℕ) [NeZero N] (x : ℤ)
    {d : ℕ} (hx : Int.gcd x N = d) :
    (d : ℤ) * (x / (d : ℤ)) = x := by
  rw [mul_comm, ← hx]
  exact Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

private theorem gcd_column_determinant_zmod (d m : ℕ) {g : SL(2, ℤ)}
    (hm : m ∣ d) (hd : (d : ℤ) ∣ g 1 0) :
    (g 0 0 : ZMod m) * (g 1 1 : ZMod m) = 1 := by
  have hz : (g 1 0 : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Int.natCast_dvd_natCast.2 hm).trans hd)
  have E := congrArg (fun z : ℤ => (z : ZMod m)) (det_entries g)
  simpa [hz] using E

private theorem mul_sub_units_iff (d : ℕ) (g h : SL(2, ℤ)) (u v : ℤ)
    (eg : (g 0 0 : ZMod d) * (g 1 1 : ZMod d) = 1)
    (eh : (h 0 0 : ZMod d) * (h 1 1 : ZMod d) = 1) :
    (d : ℤ) ∣ v * g 1 1 - u * h 1 1 ↔
      ((g 0 0 * u : ℤ) : ZMod d) = ((h 0 0 * v : ℤ) : ZMod d) := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp only [Int.cast_mul]
  constructor
  · intro H
    calc
      (g 0 0 : ZMod d) * u = ((g 0 0 : ZMod d) * u) * ((h 0 0 : ZMod d) * h 1 1) := by rw [eh, mul_one]
      _ = (g 0 0 : ZMod d) * h 0 0 * ((u : ZMod d) * h 1 1) := by ring
      _ = (g 0 0 : ZMod d) * h 0 0 * ((v : ZMod d) * g 1 1) := by rw [H]
      _ = ((g 0 0 : ZMod d) * g 1 1) * ((h 0 0 : ZMod d) * v) := by ring
      _ = (h 0 0 : ZMod d) * v := by rw [eg, one_mul]
  · intro H
    calc
      (u : ZMod d) * h 1 1 = ((g 0 0 : ZMod d) * u) * ((g 1 1 : ZMod d) * h 1 1) := by
        rw [mul_mul_mul_comm, eg, one_mul]
      _ = ((h 0 0 : ZMod d) * v) * ((g 1 1 : ZMod d) * h 1 1) := by rw [H]
      _ = ((h 0 0 : ZMod d) * h 1 1) * ((v : ZMod d) * g 1 1) := by ring
      _ = (v : ZMod d) * g 1 1 := by rw [eh, one_mul]

/-- The positive divisor measuring the denominator of an integral cusp column. -/
def gamma0MatrixDenom (N : ℕ) (g : SL(2, ℤ)) : ℕ := Int.gcd (g 1 0) (N : ℤ)

private theorem matrixDenom_dvd_level (N : ℕ) (g : SL(2, ℤ)) :
    gamma0MatrixDenom N g ∣ N := by
  simpa [gamma0MatrixDenom] using Int.gcd_dvd_natAbs_right (g 1 0) (N : ℤ)

private theorem matrixDenom_dvd_column (N : ℕ) (g : SL(2, ℤ)) :
    (gamma0MatrixDenom N g : ℤ) ∣ g 1 0 := Int.gcd_dvd_left _ _

private theorem matrixDenom_dvd_of_eq (N : ℕ) [NeZero N] (g h : SL(2, ℤ))
    (he : gamma0Cusp N h = gamma0Cusp N g) :
    gamma0MatrixDenom N g ∣ gamma0MatrixDenom N h := by
  let d := gamma0MatrixDenom N g
  have hdN : (d : ℤ) ∣ N := Int.natCast_dvd_natCast.2 (matrixDenom_dvd_level N g)
  have hdg : (d : ℤ) ∣ g 1 0 := matrixDenom_dvd_column N g
  have hdgcd : d ∣ Int.gcd (N : ℤ) (g 1 0 * h 1 0) :=
    Int.dvd_gcd hdN (dvd_mul_of_dvd_left hdg _)
  have hq := (Int.natCast_dvd_natCast.2 hdgcd).trans ((gamma0_cusp_eq_iff_gcd N g h).1 he)
  have hs : (d : ℤ) ∣ h 1 0 * g 1 1 := by
    simpa only [sub_add_cancel] using dvd_add hq (dvd_mul_of_dvd_left hdg (h 1 1))
  have ht : h 1 0 = (h 1 0 * g 1 1) * g 0 0 - (g 1 0 * g 0 1) * h 1 0 := by
    calc
      h 1 0 = h 1 0 * 1 := by simp
      _ = h 1 0 * (g 0 0 * g 1 1 - g 0 1 * g 1 0) := by rw [det_entries]
      _ = _ := by ring
  apply Int.dvd_gcd _ hdN
  rw [ht]
  exact dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdg _) _)

theorem gamma0MatrixDenom_eq_of_cusp_eq (N : ℕ) [NeZero N] (g h : SL(2, ℤ))
    (he : gamma0Cusp N h = gamma0Cusp N g) :
    gamma0MatrixDenom N g = gamma0MatrixDenom N h :=
  Nat.dvd_antisymm (matrixDenom_dvd_of_eq N g h he) (matrixDenom_dvd_of_eq N h g he.symm)

private def matrixDivisor (N : ℕ) [NeZero N] (g : SL(2, ℤ)) : Gamma0CuspDivisor N :=
  ⟨gamma0MatrixDenom N g, Nat.mem_divisors.mpr ⟨matrixDenom_dvd_level N g, NeZero.ne N⟩⟩

private def numeratorLabel (N : ℕ) (g : SL(2, ℤ)) : ℤ :=
  g 0 0 * (g 1 0 / (gamma0MatrixDenom N g : ℤ))

private theorem matching_label_residue_iff (N : ℕ) [NeZero N] (g h : SL(2, ℤ))
    {d : ℕ} (hg : gamma0MatrixDenom N g = d) (hh : gamma0MatrixDenom N h = d) :
    gamma0Cusp N h = gamma0Cusp N g ↔
      (numeratorLabel N g : ZMod (gamma0CuspLabelModulus N d)) =
        (numeratorLabel N h : ZMod (gamma0CuspLabelModulus N d)) := by
  let q := gamma0CuspLabelModulus N d
  let u := g 1 0 / (d : ℤ)
  let v := h 1 0 / (d : ℤ)
  unfold numeratorLabel
  rw [hg, hh]
  change _ ↔ ((g 0 0 * u : ℤ) : ZMod q) = ((h 0 0 * v : ℤ) : ZMod q)
  have hg0 : (d : ℤ) * u = g 1 0 := gcd_column_cofactor N _ hg
  have hh0 : (d : ℤ) * v = h 1 0 := gcd_column_cofactor N _ hh
  have hg1 : (d : ℤ) ∣ g 1 0 := hg ▸ matrixDenom_dvd_column N g
  have hh1 : (d : ℤ) ∣ h 1 0 := hh ▸ matrixDenom_dvd_column N h
  have hq : q ∣ d := Nat.gcd_dvd_left _ _
  have hdN : d ∣ N := hg ▸ matrixDenom_dvd_level N g
  have hd0 : (d : ℤ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos hdN (NeZero.pos N)).ne'
  have hc : h 1 0 * g 1 1 - g 1 0 * h 1 1 = (d : ℤ) * (v * g 1 1 - u * h 1 1) := by
    calc
      h 1 0 * g 1 1 - g 1 0 * h 1 1 = ((d : ℤ) * v) * g 1 1 - ((d : ℤ) * u) * h 1 1 := by rw [hh0, hg0]
      _ = _ := by ring
  rw [gamma0_cusp_eq_iff_gcd, gcd_column_product N _ _ hg hh, hc, Nat.cast_mul,
    mul_dvd_mul_iff_left hd0]
  exact mul_sub_units_iff q g h u v (gcd_column_determinant_zmod d q hq hg1)
    (gcd_column_determinant_zmod d q hq hh1)

private theorem numerator_coprime_denom (N : ℕ) (g : SL(2, ℤ)) :
    IsCoprime (g 0 0) (gamma0MatrixDenom N g : ℤ) := by
  have hc : IsCoprime (g 0 0) (g 1 0) := ⟨g 1 1, -g 0 1, by
    calc
      g 1 1 * g 0 0 + (-g 0 1) * g 1 0 = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by ring
      _ = 1 := det_entries g⟩
  exact hc.of_isCoprime_of_dvd_right (matrixDenom_dvd_column N g)

private theorem numeratorLabel_coprime (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    IsCoprime (numeratorLabel N g) (gamma0CuspLabelModulus N (gamma0MatrixDenom N g) : ℤ) := by
  let d := gamma0MatrixDenom N g
  let q := gamma0CuspLabelModulus N d
  have h₁ : IsCoprime (g 0 0) (d : ℤ) := numerator_coprime_denom N g
  have h₂ : IsCoprime (g 1 0 / (d : ℤ)) (N / d : ℕ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (gcd_column_div N _ rfl)
  change IsCoprime (g 0 0 * (g 1 0 / (d : ℤ))) (q : ℤ)
  exact (h₁.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _))).mul_left
    (h₂.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)))

private def assembleLabel (N : ℕ) (d : Gamma0CuspDivisor N) (x : ℤ)
    (hx : IsCoprime x (gamma0CuspLabelModulus N d.val : ℤ)) : Gamma0CuspLabels N :=
  ⟨d, ZMod.unitOfIsCoprime x hx⟩

private def matrixLabel (N : ℕ) [NeZero N] (g : SL(2, ℤ)) : Gamma0CuspLabels N :=
  assembleLabel N (matrixDivisor N g) (numeratorLabel N g) (numeratorLabel_coprime N g)

private theorem assembleLabel_eq_iff (N : ℕ) {d e : Gamma0CuspDivisor N} {x y : ℤ}
    {hx : IsCoprime x (gamma0CuspLabelModulus N d.val : ℤ)}
    {hy : IsCoprime y (gamma0CuspLabelModulus N e.val : ℤ)} (hde : d.val = e.val) :
    assembleLabel N d x hx = assembleLabel N e y hy ↔
      (x : ZMod (gamma0CuspLabelModulus N d.val)) = (y : ZMod (gamma0CuspLabelModulus N d.val)) := by
  have he : d = e := Subtype.ext hde
  subst e
  constructor
  · intro hu
    unfold assembleLabel at hu
    change (@Sigma.mk (Gamma0CuspDivisor N) (fun k => (ZMod (gamma0CuspLabelModulus N k.val))ˣ)
      d (ZMod.unitOfIsCoprime x hx)) =
      ⟨d, ZMod.unitOfIsCoprime y hy⟩ at hu
    have huv : ZMod.unitOfIsCoprime x hx = ZMod.unitOfIsCoprime y hy :=
      eq_of_heq (Sigma.mk.inj_iff.mp hu).2
    exact congrArg (fun u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ => (u : ZMod (gamma0CuspLabelModulus N d.val))) huv
  · intro huv
    exact congrArg (fun u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ => (⟨d, u⟩ : Gamma0CuspLabels N))
      (Units.ext huv)

private theorem matrixLabel_eq_iff (N : ℕ) [NeZero N] (g h : SL(2, ℤ)) :
    matrixLabel N g = matrixLabel N h ↔ gamma0Cusp N h = gamma0Cusp N g := by
  constructor
  · intro he
    have hd : gamma0MatrixDenom N g = gamma0MatrixDenom N h :=
      congrArg (fun l : Gamma0CuspLabels N => l.1.val) he
    apply (matching_label_residue_iff N g h rfl hd.symm).2
    exact (assembleLabel_eq_iff N (d := matrixDivisor N g) (e := matrixDivisor N h) hd).1 he
  · intro he
    have hd := gamma0MatrixDenom_eq_of_cusp_eq N g h he
    apply (assembleLabel_eq_iff N (d := matrixDivisor N g) (e := matrixDivisor N h) hd).2
    exact (matching_label_residue_iff N g h rfl hd.symm).1 he


private theorem matrixLabel_normalized (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    (d : Gamma0CuspDivisor N) (hc : g 1 0 = (d.val : ℤ)) :
    ∃ u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ,
      matrixLabel N g = ⟨d, u⟩ ∧ (u : ZMod (gamma0CuspLabelModulus N d.val)) = (g 0 0 : ℤ) := by
  have hdN := (Nat.mem_divisors.mp d.property).1
  have hdpos := Nat.pos_of_dvd_of_pos hdN (NeZero.pos N)
  have hd0 : (d.val : ℤ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hD : gamma0MatrixDenom N g = d.val := by
    rw [gamma0MatrixDenom, hc, Int.gcd_natCast_natCast, Nat.gcd_eq_left hdN]
  have hnum : numeratorLabel N g = g 0 0 := by
    rw [numeratorLabel, hD, hc, Int.ediv_self hd0, mul_one]
  have hx : IsCoprime (g 0 0) (gamma0CuspLabelModulus N d.val : ℤ) := by
    simpa only [hD, hnum] using numeratorLabel_coprime N g
  refine ⟨ZMod.unitOfIsCoprime _ hx, ?_, rfl⟩
  exact (assembleLabel_eq_iff N (d := matrixDivisor N g) (e := d) hD).2 (by rw [hnum])

private theorem matrixLabel_exists_normalized (N : ℕ) [NeZero N] (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) :
    ∃ a : ℕ, a < d.val ∧ Nat.Coprime a d.val ∧
      (u : ZMod (gamma0CuspLabelModulus N d.val)) = (a : ℕ) ∧ ∃ g : SL(2, ℤ),
      g 0 0 = (a : ℤ) ∧ g 1 0 = (d.val : ℤ) ∧ matrixLabel N g = ⟨d, u⟩ := by
  have hdN := (Nat.mem_divisors.mp d.property).1
  let _ : NeZero d.val := ⟨(Nat.pos_of_dvd_of_pos hdN (NeZero.pos N)).ne'⟩
  have hdiv : gamma0CuspLabelModulus N d.val ∣ d.val := Nat.gcd_dvd_left _ _
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hdiv u
  let a : ℕ := (w : ZMod d.val).val
  have ha : Nat.Coprime a d.val := ZMod.val_coe_unit_coprime w
  obtain ⟨g, hg0, hg1⟩ := ha.isCoprime.exists_SL2_col 0
  obtain ⟨v, hv, hv0⟩ := matrixLabel_normalized N g d hg1
  have hwm := congrArg
    (fun q : (ZMod (gamma0CuspLabelModulus N d.val))ˣ => (q : ZMod (gamma0CuspLabelModulus N d.val))) hw
  change (ZMod.castHom hdiv (ZMod (gamma0CuspLabelModulus N d.val))) (w : ZMod d.val) = _ at hwm
  have hwm' := congrArg (ZMod.castHom hdiv (ZMod (gamma0CuspLabelModulus N d.val)))
    (ZMod.natCast_zmod_val (w : ZMod d.val))
  rw [map_natCast, hwm] at hwm'
  have hvu : v = u := Units.ext (by
    rw [hv0, hg0]
    simpa [a] using hwm')
  exact ⟨a, ZMod.val_lt _, ha, by simpa [a] using hwm'.symm, g, hg0, hg1,
    hv.trans (by rw [hvu])⟩

private theorem matrixLabel_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (matrixLabel N) := by
  rintro ⟨d, u⟩
  obtain ⟨_, _, _, _, g, _, _, hg⟩ := matrixLabel_exists_normalized N d u
  exact ⟨g, hg⟩

theorem gamma0Cusp_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (gamma0Cusp N) := by
  intro y
  obtain ⟨z, rfl⟩ := (surjective_cosetToCuspOrbit
    (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) y
  refine Quotient.inductionOn z ?_
  intro g
  exact ⟨g⁻¹, by simp [gamma0Cusp]⟩

/-- The standard cusp label on Mathlib's actual orbit quotient. -/
@[no_expose] noncomputable def gamma0CuspLabel (N : ℕ) [NeZero N] (x : Gamma0Cusps N) :
    Gamma0CuspLabels N :=
  matrixLabel N ((gamma0Cusp_surjective N x).choose)

private theorem gamma0CuspLabel_matrix (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    gamma0CuspLabel N (gamma0Cusp N g) = matrixLabel N g := by
  unfold gamma0CuspLabel
  exact (matrixLabel_eq_iff N _ _).2 ((gamma0Cusp_surjective N (gamma0Cusp N g)).choose_spec).symm

/-- Classification of Γ₀(N) cusp orbits by a denominator divisor of N and an
invertible numerator class modulo gcd(d,N/d). -/
@[no_expose] noncomputable def gamma0CuspEquiv (N : ℕ) [NeZero N] : Gamma0Cusps N ≃ Gamma0CuspLabels N := by
  apply Equiv.ofBijective (gamma0CuspLabel N)
  constructor
  · intro x y h
    obtain ⟨g, rfl⟩ := gamma0Cusp_surjective N x
    obtain ⟨k, rfl⟩ := gamma0Cusp_surjective N y
    rw [gamma0CuspLabel_matrix, gamma0CuspLabel_matrix] at h
    exact ((matrixLabel_eq_iff N g k).1 h).symm
  · intro y
    obtain ⟨g, hg⟩ := matrixLabel_surjective N y
    exact ⟨gamma0Cusp N g, (gamma0CuspLabel_matrix N g).trans hg⟩

/-- The classification determines the denominator of every representative
and the numerator residue of any representative with normalized denominator. -/
theorem gamma0CuspClassification (N : ℕ) [NeZero N] :
    ∃ e : Gamma0Cusps N ≃ Gamma0CuspLabels N,
      (∀ g : SL(2, ℤ), (e (gamma0Cusp N g)).1.val = Nat.gcd (g 1 0).natAbs N) ∧
      (∀ (g : SL(2, ℤ)) (d : Gamma0CuspDivisor N), g 1 0 = (d.val : ℤ) →
        ∃ u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ,
          e (gamma0Cusp N g) = ⟨d, u⟩ ∧
            (u : ZMod (gamma0CuspLabelModulus N d.val)) = (g 0 0 : ℤ)) := by
  refine ⟨gamma0CuspEquiv N, ?_, ?_⟩
  · intro g
    change (gamma0CuspLabel N (gamma0Cusp N g)).1.val = _
    rw [gamma0CuspLabel_matrix]
    change Int.gcd (g 1 0) (N : ℤ) = _
    simp [Int.gcd_eq_natAbs]
  · intro g d hc
    change ∃ u, gamma0CuspLabel N (gamma0Cusp N g) = ⟨d, u⟩ ∧ _
    rw [gamma0CuspLabel_matrix]
    exact matrixLabel_normalized N g d hc

/-- The full label of an arbitrary integral matrix representative. -/
theorem gamma0CuspEquiv_label (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    ∃ (d : Gamma0CuspDivisor N) (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ),
      d.val = gamma0MatrixDenom N g ∧
        gamma0CuspEquiv N (gamma0Cusp N g) = ⟨d, u⟩ ∧
        (u : ZMod (gamma0CuspLabelModulus N d.val)) =
          (g 0 0 * (g 1 0 / (d.val : ℤ)) : ℤ) := by
  let d := matrixDivisor N g
  let u := ZMod.unitOfIsCoprime _ (numeratorLabel_coprime N g)
  refine ⟨d, u, rfl, ?_, rfl⟩
  exact gamma0CuspLabel_matrix N g

/-- Every cusp label has a primitive representative with the prescribed
denominator and a numerator in its least nonnegative range. -/
theorem gamma0CuspEquiv_exists_normalized (N : ℕ) [NeZero N] (d : Gamma0CuspDivisor N)
    (u : (ZMod (gamma0CuspLabelModulus N d.val))ˣ) :
    ∃ a : ℕ, a < d.val ∧ Nat.Coprime a d.val ∧
      (u : ZMod (gamma0CuspLabelModulus N d.val)) = (a : ℕ) ∧ ∃ g : SL(2, ℤ),
      g 0 0 = (a : ℤ) ∧ g 1 0 = (d.val : ℤ) ∧
        gamma0Cusp N g = (gamma0CuspEquiv N).symm ⟨d, u⟩ := by
  obtain ⟨a, ha, hcop, hu, g, hg0, hg1, hlabel⟩ := matrixLabel_exists_normalized N d u
  refine ⟨a, ha, hcop, hu, g, hg0, hg1, (gamma0CuspEquiv N).injective ?_⟩
  have h1 : gamma0CuspEquiv N (gamma0Cusp N g) = (⟨d, u⟩ : Gamma0CuspLabels N) :=
    (gamma0CuspLabel_matrix N g).trans hlabel
  have h2 : gamma0CuspEquiv N ((gamma0CuspEquiv N).symm ⟨d, u⟩) =
      (⟨d, u⟩ : Gamma0CuspLabels N) :=
    (gamma0CuspEquiv N).apply_symm_apply (⟨d, u⟩ : Gamma0CuspLabels N)
  exact h1.trans h2.symm

/-- The classical arithmetic count of the actual Γ₀(N) cusp orbits. -/
theorem gamma0Cusp_card (N : ℕ) [NeZero N] :
    Nat.card (Gamma0Cusps N) = ∑ d ∈ N.divisors, (gamma0CuspLabelModulus N d).totient := by
  classical
  let instNZ (d : Gamma0CuspDivisor N) : NeZero (gamma0CuspLabelModulus N d.val) :=
    ⟨(Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos
      (Nat.mem_divisors.mp d.property).1 (NeZero.pos N))).ne'⟩
  let _ : Fintype (Gamma0CuspLabels N) := inferInstanceAs
    (Fintype (Σ d : Gamma0CuspDivisor N, (ZMod (gamma0CuspLabelModulus N d.val))ˣ))
  rw [Nat.card_congr (gamma0CuspEquiv N), Nat.card_eq_fintype_card]
  change Fintype.card (Σ d : Gamma0CuspDivisor N, (ZMod (gamma0CuspLabelModulus N d.val))ˣ) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ d : Gamma0CuspDivisor N, (gamma0CuspLabelModulus N d.val).totient := by
      apply Finset.sum_congr rfl
      intro d _
      exact ZMod.card_units_eq_totient (gamma0CuspLabelModulus N d.val)
    _ = _ := Finset.sum_coe_sort N.divisors (fun d => (gamma0CuspLabelModulus N d).totient)

/-- The width is determined by the denominator divisor in the cusp classification. -/
theorem gamma0CuspWidth_eq_of_denom (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    {d : ℕ} (hd : gamma0MatrixDenom N g = d) :
    gamma0CuspWidth N g = (N : ℤ) / ((d * Nat.gcd d (N / d) : ℕ) : ℤ) := by
  rw [gamma0CuspWidth, pow_two, gcd_column_product N (g 1 0) (g 1 0) hd hd]

/-- The width is independent of the choice of integral cusp representative. -/
theorem gamma0CuspWidth_eq_of_cusp_eq (N : ℕ) [NeZero N] (g h : SL(2, ℤ))
    (he : gamma0Cusp N g = gamma0Cusp N h) : gamma0CuspWidth N g = gamma0CuspWidth N h := by
  rw [gamma0CuspWidth_eq_of_denom N g (gamma0MatrixDenom_eq_of_cusp_eq N g h he.symm),
    gamma0CuspWidth_eq_of_denom N h rfl]


/-- The analytic cusp width is well-defined on the actual cusp orbits. -/
theorem gamma0Cusp_widthInfty_eq_of_cusp_eq (N : ℕ) [NeZero N] (g h : SL(2, ℤ))
    (he : gamma0Cusp N g = gamma0Cusp N h) :
    (gamma0CuspCoordinate N g).widthInfty = (gamma0CuspCoordinate N h).widthInfty := by
  rw [gamma0Cusp_widthInfty, gamma0Cusp_widthInfty, gamma0CuspWidth_eq_of_cusp_eq N g h he]

/-- The boundary map from individual modular cusps to Γ₀(N) cusp orbits.
The source is the common cusp point type of the arithmetic groups. -/
noncomputable def gamma0CuspOrbitOfPoint (N : ℕ) [NeZero N]
    (x : {p : OnePoint ℝ // IsCusp p 𝒮ℒ}) : Gamma0Cusps N :=
  ⟦⟨x.val, (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ))).mpr x.property⟩⟧

/-- The cusp boundary map agrees with the coset model on integral coordinates. -/
theorem gamma0CuspOrbitOfPoint_matrix (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    gamma0CuspOrbitOfPoint N
        ⟨mapGL ℝ g • ∞, isCusp_SL2Z_iff'.mpr ⟨g, rfl⟩⟩ = gamma0Cusp N g := by
  simp [gamma0CuspOrbitOfPoint, gamma0Cusp, cosetToCuspOrbit_apply_mk]

/-- The cusp boundary map is invariant under Γ₀(N) on the individual cusps. -/
theorem gamma0CuspOrbitOfPoint_smul (N : ℕ) [NeZero N] (g : SL(2, ℤ))
    (hg : g ∈ Gamma0 N) (x : {p : OnePoint ℝ // IsCusp p 𝒮ℒ}) :
    gamma0CuspOrbitOfPoint N ⟨mapGL ℝ g • x.val, x.property.smul_of_mem ⟨g, rfl⟩⟩ =
      gamma0CuspOrbitOfPoint N x := by
  apply Quotient.sound
  change MulAction.orbitRel (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
    (cuspsSubMulAction (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) _ _
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨⟨mapGL ℝ g, ⟨g, hg, rfl⟩⟩, Subtype.ext rfl⟩

/-- The canonical integer width on Mathlib's actual cusp quotient, read
directly from the denominator label without selecting a matrix. -/
noncomputable def gamma0OrbitWidth (N : ℕ) [NeZero N] (x : Gamma0Cusps N) : ℕ :=
  let d := (gamma0CuspEquiv N x).1.val
  N / (d * Nat.gcd d (N / d))

theorem gamma0OrbitWidth_matrix (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (gamma0OrbitWidth N (gamma0Cusp N g) : ℤ) = gamma0CuspWidth N g := by
  obtain ⟨d, u, hd, hu, _⟩ := gamma0CuspEquiv_label N g
  unfold gamma0OrbitWidth
  rw [hu, gamma0CuspWidth_eq_of_denom N g hd.symm]
  exact Int.natCast_ediv _ _

theorem gamma0OrbitWidth_pos (N : ℕ) [NeZero N] (x : Gamma0Cusps N) :
    0 < gamma0OrbitWidth N x := by
  obtain ⟨g, rfl⟩ := gamma0Cusp_surjective N x
  exact_mod_cast (gamma0OrbitWidth_matrix N g).symm ▸ gamma0CuspWidth_pos N g

/-- The canonical width computes the actual real analytic width in every
integral coordinate representing the cusp orbit. -/
theorem gamma0Cusp_widthInfty_eq_orbitWidth (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    (gamma0CuspCoordinate N g).widthInfty = (gamma0OrbitWidth N (gamma0Cusp N g) : ℝ) := by
  rw [gamma0Cusp_widthInfty]
  exact_mod_cast (gamma0OrbitWidth_matrix N g).symm

#print axioms gamma0CuspOrbitOfPoint_smul
#print axioms gamma0Cusp_widthInfty_eq_orbitWidth
#print axioms gamma0CuspClassification
#print axioms gamma0CuspEquiv_label
#print axioms gamma0Cusp_card
#print axioms gamma0Cusp_widthInfty
#print axioms gamma0Cusp_widthInfty_eq_of_cusp_eq

end TruthMines.Core.NumberTheory.EllipticArithmetic
