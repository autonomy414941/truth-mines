module

public import TruthMines.StrongBsdAndTamagawa.AnalyticLAndContinuation
public import TruthMines.UniversalBsdRegulatorAndPeriods.UniversalRegulatorAndHeightTranscendence

/-!
# Dual Isogeny Height Scaling, Lattice-Index Regulator Laws, Algebraic Rank-Parity Obstructions, and Complete Vélu `2`-Isogeny Descent

Develops the archimedean height, BSD regulator, Kummer `2`-isogeny descent, and finite-field Euler
factor invariance foundations across rational isogenies for `TruthMines.StrongBsdAndTamagawa`
(`0 sorry`):

* `DualIsogenyPair`: degree-`d` dual rational isogeny pair `(φ, φ̂)` between `W₁, W₂ : WeierstrassCurve ℚ`
  with `φ̂ ∘ φ = [d]`, `φ ∘ φ̂ = [d]`, and logarithmic naive-height growth bounds, closed under
  duality (`symm`), composition (`trans`), and rational Weierstrass `VariableChange`s
  (`variableChange`).
* `neronTateHeight_hom`, `neronTateHeight_dual`, `neronTatePairing_hom_hom`, and
  `neronTatePairing_adjoint`: exact degree scaling `ĥ_{W₂}(φ(P)) = d · ĥ_{W₁}(P)` and pairing
  adjointness `⟨φ(P), Q⟩_{W₂} = ⟨P, φ̂(Q)⟩_{W₁}`.
* `rank_eq_and_bsdRegulator_scaling_of_dualIsogenyPair`: unconditional Mordell–Weil rank equality
  `r₁ = r₂` modulo torsion and exact Cassels–Tate lattice-index regulator formulas
  `(det M_A)² · Reg(W₂/ℚ) = d^{r₁} · Reg(W₁/ℚ)` and
  `|det M_A| · Reg(W₂/ℚ) = |det M_B| · Reg(W₁/ℚ)` with `|det M_A| · |det M_B| = d^{r₁}`.
* `not_bsdRegulator_eq_of_prime_dualIsogenyPair_odd_rank`,
  `bsdRegulator_eq_iff_half_index_of_prime_dualIsogenyPair`, and
  `bsdRegulator_eq_and_transcendental_of_rank_two_cross_basis`: unconditional algebraic rank-parity
  obstruction forbidding `Reg(W₁/ℚ) = Reg(W₂/ℚ)` across any prime-`p` isogeny in odd Mordell–Weil
  rank (requiring zero BSD, modularity, or analytic-continuation hypotheses), necessary and
  sufficient half-index criterion `r = 2m` with `|det M_A| = |det M_B| = p^m`, and exact equality,
  positivity, transcendence over `ℚ`, and `(Ω, π, Reg)` algebraic independence for rank-`2`
  cross-isogeny bases `![P, φ̂(Q)]` and `![Q, φ(P)]`.
* `twoIsogenyCurve`, `twoIsogenyCodomain`, `twoIsogenyHom`, `dualTwoIsogenyHom`,
  `twoIsogenyKummerHom`, `ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom`, and
  `twoIsogenyDualPair`: complete Vélu `2`-isogeny group homomorphism, dual `2`-isogeny, exact
  Kummer connecting sequence `0 → {0, T₁} → E₁(K) → E₂(K) → Kˣ / (Kˣ)²` over every field `K` of
  characteristic `≠ 2`, and `DualIsogenyPair` instantiation over `ℚ`.
* `card_twoIsogenyCodomain_point_eq` and `localPolynomial_twoIsogeny_eq_of_good_odd`: universal
  finite-field point-count equality `#E₂(F) = #E₁(F)` over every finite field `F` of
  characteristic `≠ 2` and equality of local Hasse–Weil Euler polynomials at all good odd primes.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Dual Rational Isogeny Pairs and Canonical Néron–Tate Height Scaling -/

/-- A degree-`d` dual rational isogeny pair between `W₁, W₂ : WeierstrassCurve ℚ`:
consists of additive group homomorphisms `hom : W₁(ℚ) →+ W₂(ℚ)` and `dual : W₂(ℚ) →+ W₁(ℚ)`
satisfying `dual ∘ hom = [d]`, `hom ∘ dual = [d]`, and standard degree-`d` logarithmic naive-height
upper bounds `h_naive(hom P) ≤ d · h_naive(P) + C₁` and `h_naive(dual Q) ≤ d · h_naive(Q) + C₂`. -/
structure DualIsogenyPair (W₁ W₂ : WeierstrassCurve ℚ) (d : ℕ) where
  deg_pos : 0 < d
  hom : W₁.toAffine.Point →+ W₂.toAffine.Point
  dual : W₂.toAffine.Point →+ W₁.toAffine.Point
  dual_comp_hom : ∀ P : W₁.toAffine.Point, dual (hom P) = d • P
  hom_comp_dual : ∀ Q : W₂.toAffine.Point, hom (dual Q) = d • Q
  naiveHeight_hom_le : ∃ C₁ : ℝ, ∀ P : W₁.toAffine.Point,
    Point.naiveHeight (hom P) ≤ (d : ℝ) * Point.naiveHeight P + C₁
  naiveHeight_dual_le : ∃ C₂ : ℝ, ∀ Q : W₂.toAffine.Point,
    Point.naiveHeight (dual Q) ≤ (d : ℝ) * Point.naiveHeight Q + C₂

/-- Swap `hom` and `dual` in a `DualIsogenyPair`. -/
def DualIsogenyPair.symm {W₁ W₂ : WeierstrassCurve ℚ} {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) : DualIsogenyPair W₂ W₁ d where
  deg_pos := Φ.deg_pos
  hom := Φ.dual
  dual := Φ.hom
  dual_comp_hom := Φ.hom_comp_dual
  hom_comp_dual := Φ.dual_comp_hom
  naiveHeight_hom_le := Φ.naiveHeight_dual_le
  naiveHeight_dual_le := Φ.naiveHeight_hom_le

/-- Compose two `DualIsogenyPair`s of degrees `d₁` and `d₂` into one of degree `d₁ * d₂`. -/
def DualIsogenyPair.trans {W₁ W₂ W₃ : WeierstrassCurve ℚ} {d₁ d₂ : ℕ}
    (Φ₁ : DualIsogenyPair W₁ W₂ d₁) (Φ₂ : DualIsogenyPair W₂ W₃ d₂) :
    DualIsogenyPair W₁ W₃ (d₁ * d₂) where
  deg_pos := mul_pos Φ₁.deg_pos Φ₂.deg_pos
  hom := Φ₂.hom.comp Φ₁.hom
  dual := Φ₁.dual.comp Φ₂.dual
  dual_comp_hom P := by
    change Φ₁.dual (Φ₂.dual (Φ₂.hom (Φ₁.hom P))) = (d₁ * d₂) • P
    rw [Φ₂.dual_comp_hom, map_nsmul, Φ₁.dual_comp_hom, mul_comm, mul_smul]
  hom_comp_dual Q := by
    change Φ₂.hom (Φ₁.hom (Φ₁.dual (Φ₂.dual Q))) = (d₁ * d₂) • Q
    rw [Φ₁.hom_comp_dual, map_nsmul, Φ₂.hom_comp_dual, mul_smul]
  naiveHeight_hom_le := by
    obtain ⟨C₁, hC₁⟩ := Φ₁.naiveHeight_hom_le
    obtain ⟨C₂, hC₂⟩ := Φ₂.naiveHeight_hom_le
    refine ⟨(d₂ : ℝ) * C₁ + C₂, fun P ↦ ?_⟩
    dsimp only [AddMonoidHom.comp_apply]
    have h2 := hC₂ (Φ₁.hom P)
    have h1 := mul_le_mul_of_nonneg_left (hC₁ P) (Nat.cast_nonneg d₂)
    push_cast
    linarith
  naiveHeight_dual_le := by
    obtain ⟨C₁, hC₁⟩ := Φ₁.naiveHeight_dual_le
    obtain ⟨C₂, hC₂⟩ := Φ₂.naiveHeight_dual_le
    refine ⟨(d₁ : ℝ) * C₂ + C₁, fun Q ↦ ?_⟩
    dsimp only [AddMonoidHom.comp_apply]
    have h1 := hC₁ (Φ₂.dual Q)
    have h2 := mul_le_mul_of_nonneg_left (hC₂ Q) (Nat.cast_nonneg d₁)
    push_cast
    linarith

private theorem neronTateHeight_le_of_naiveHeight_le
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (d : ℕ)
    (hbound : ∃ C : ℝ, ∀ P : W₁.toAffine.Point,
      Point.naiveHeight (f P) ≤ (d : ℝ) * Point.naiveHeight P + C)
    (P : W₁.toAffine.Point) :
    neronTateHeight W₂ (f P) ≤ (d : ℝ) * neronTateHeight W₁ P := by
  obtain ⟨C, hC⟩ := hbound
  have ht₁ : Tendsto
      (fun n : ℕ ↦ (d : ℝ) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n * Point.naiveHeight ((2 ^ n) • P)) +
        ((1 / 2 : ℝ) * C) * (1 / 4 : ℝ) ^ n)
      atTop (𝓝 ((d : ℝ) * neronTateHeight W₁ P + ((1 / 2 : ℝ) * C) * 0)) :=
    ((tendsto_neronTateHeight W₁ P).const_mul (d : ℝ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul
        ((1 / 2 : ℝ) * C))
  rw [mul_zero, add_zero] at ht₁
  have ht₂ := tendsto_neronTateHeight W₂ (f P)
  refine le_of_tendsto_of_tendsto ht₂ ht₁ (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hmap : (2 ^ n) • f P = f ((2 ^ n) • P) := (map_nsmul f (2 ^ n) P).symm
  rw [hmap]
  have hw_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n :=
    mul_nonneg (by norm_num) (pow_nonneg (by norm_num) n)
  have hmul := mul_le_mul_of_nonneg_left (hC ((2 ^ n) • P)) hw_nonneg
  linarith

/-- **Canonical Néron–Tate Height Degree Scaling**:
For every `Φ : DualIsogenyPair W₁ W₂ d` (`[W₁.IsElliptic]`, `[W₂.IsElliptic]`) and every
`P : W₁.toAffine.Point`, `neronTateHeight W₂ (Φ.hom P) = (d : ℝ) * neronTateHeight W₁ P`. -/
theorem DualIsogenyPair.neronTateHeight_hom
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (P : W₁.toAffine.Point) :
    neronTateHeight W₂ (Φ.hom P) = (d : ℝ) * neronTateHeight W₁ P := by
  have hle₁ : neronTateHeight W₂ (Φ.hom P) ≤ (d : ℝ) * neronTateHeight W₁ P :=
    neronTateHeight_le_of_naiveHeight_le Φ.hom d Φ.naiveHeight_hom_le P
  have hle₂ : neronTateHeight W₁ (Φ.dual (Φ.hom P)) ≤
      (d : ℝ) * neronTateHeight W₂ (Φ.hom P) :=
    neronTateHeight_le_of_naiveHeight_le Φ.dual d Φ.naiveHeight_dual_le (Φ.hom P)
  rw [Φ.dual_comp_hom, neronTateHeight_nsmul] at hle₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Φ.deg_pos
  have hge₁ : (d : ℝ) * neronTateHeight W₁ P ≤ neronTateHeight W₂ (Φ.hom P) := by
    apply le_of_mul_le_mul_left _ hd_pos
    simpa [sq, mul_assoc] using hle₂
  exact le_antisymm hle₁ hge₁

/-- **Dual Canonical Néron–Tate Height Degree Scaling**:
`neronTateHeight W₁ (Φ.dual Q) = (d : ℝ) * neronTateHeight W₂ Q`. -/
theorem DualIsogenyPair.neronTateHeight_dual
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (Q : W₂.toAffine.Point) :
    neronTateHeight W₁ (Φ.dual Q) = (d : ℝ) * neronTateHeight W₂ Q :=
  Φ.symm.neronTateHeight_hom Q

/-- Transport a `DualIsogenyPair W₁ W₂ d` across arbitrary rational Weierstrass variable changes
`C₁, C₂ : VariableChange ℚ`. -/
def DualIsogenyPair.variableChange
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (C₁ C₂ : VariableChange ℚ)
    [(C₁ • W₁).IsElliptic] [(C₂ • W₂).IsElliptic] :
    DualIsogenyPair (C₁ • W₁) (C₂ • W₂) d where
  deg_pos := Φ.deg_pos
  hom := (variableChangePointEquiv C₂ W₂).symm.toAddMonoidHom.comp
    (Φ.hom.comp (variableChangePointEquiv C₁ W₁).toAddMonoidHom)
  dual := (variableChangePointEquiv C₁ W₁).symm.toAddMonoidHom.comp
    (Φ.dual.comp (variableChangePointEquiv C₂ W₂).toAddMonoidHom)
  dual_comp_hom P' := by
    change (variableChangePointEquiv C₁ W₁).symm
      (Φ.dual (variableChangePointEquiv C₂ W₂ ((variableChangePointEquiv C₂ W₂).symm
        (Φ.hom (variableChangePointEquiv C₁ W₁ P'))))) = d • P'
    rw [AddEquiv.apply_symm_apply, Φ.dual_comp_hom, map_nsmul, AddEquiv.symm_apply_apply]
  hom_comp_dual Q' := by
    change (variableChangePointEquiv C₂ W₂).symm
      (Φ.hom (variableChangePointEquiv C₁ W₁ ((variableChangePointEquiv C₁ W₁).symm
        (Φ.dual (variableChangePointEquiv C₂ W₂ Q'))))) = d • Q'
    rw [AddEquiv.apply_symm_apply, Φ.hom_comp_dual, map_nsmul, AddEquiv.symm_apply_apply]
  naiveHeight_hom_le := by
    obtain ⟨K₁, _, hK₁⟩ := exists_naiveHeight_sub_two_neronTateHeight_le (C₁ • W₁)
    obtain ⟨K₂, _, hK₂⟩ := exists_naiveHeight_sub_two_neronTateHeight_le (C₂ • W₂)
    refine ⟨(d : ℝ) * K₁ + K₂, fun P' ↦ ?_⟩
    set Q' : (C₂ • W₂).toAffine.Point :=
      (variableChangePointEquiv C₂ W₂).symm (Φ.hom (variableChangePointEquiv C₁ W₁ P'))
    change Point.naiveHeight Q' ≤ (d : ℝ) * Point.naiveHeight P' + ((d : ℝ) * K₁ + K₂)
    have h1 : 2 * neronTateHeight (C₁ • W₁) P' ≤ Point.naiveHeight P' + K₁ := by
      have h := (neg_le_of_abs_le (hK₁ P'))
      linarith
    have h2 : Point.naiveHeight Q' ≤ 2 * neronTateHeight (C₂ • W₂) Q' + K₂ := by
      have h := (le_of_abs_le (hK₂ Q'))
      linarith
    have hnt : neronTateHeight (C₂ • W₂) Q' = (d : ℝ) * neronTateHeight (C₁ • W₁) P' := by
      rw [← neronTateHeight_variableChange C₂ W₂ Q']
      dsimp [Q']
      rw [AddEquiv.apply_symm_apply, Φ.neronTateHeight_hom,
        neronTateHeight_variableChange C₁ W₁ P']
    have hmul := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    linarith
  naiveHeight_dual_le := by
    obtain ⟨K₁, _, hK₁⟩ := exists_naiveHeight_sub_two_neronTateHeight_le (C₁ • W₁)
    obtain ⟨K₂, _, hK₂⟩ := exists_naiveHeight_sub_two_neronTateHeight_le (C₂ • W₂)
    refine ⟨(d : ℝ) * K₂ + K₁, fun Q' ↦ ?_⟩
    set P' : (C₁ • W₁).toAffine.Point :=
      (variableChangePointEquiv C₁ W₁).symm (Φ.dual (variableChangePointEquiv C₂ W₂ Q'))
    change Point.naiveHeight P' ≤ (d : ℝ) * Point.naiveHeight Q' + ((d : ℝ) * K₂ + K₁)
    have h2 : 2 * neronTateHeight (C₂ • W₂) Q' ≤ Point.naiveHeight Q' + K₂ := by
      have h := (neg_le_of_abs_le (hK₂ Q'))
      linarith
    have h1 : Point.naiveHeight P' ≤ 2 * neronTateHeight (C₁ • W₁) P' + K₁ := by
      have h := (le_of_abs_le (hK₁ P'))
      linarith
    have hnt : neronTateHeight (C₁ • W₁) P' = (d : ℝ) * neronTateHeight (C₂ • W₂) Q' := by
      rw [← neronTateHeight_variableChange C₁ W₁ P']
      dsimp [P']
      rw [AddEquiv.apply_symm_apply, Φ.neronTateHeight_dual,
        neronTateHeight_variableChange C₂ W₂ Q']
    have hmul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
    linarith

/-! ## Section 2: Néron–Tate Pairing Adjointness, Rank Equality, and Lattice-Index Regulator Law -/

/-- `⟨Φ.hom P, Φ.hom P'⟩_{W₂} = d · ⟨P, P'⟩_{W₁}`. -/
theorem DualIsogenyPair.neronTatePairing_hom_hom
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (P P' : W₁.toAffine.Point) :
    neronTatePairing W₂ (Φ.hom P) (Φ.hom P') = (d : ℝ) * neronTatePairing W₁ P P' := by
  unfold neronTatePairing
  rw [← map_add Φ.hom P P', Φ.neronTateHeight_hom, Φ.neronTateHeight_hom, Φ.neronTateHeight_hom]
  ring

/-- `⟨Φ.dual Q, Φ.dual Q'⟩_{W₁} = d · ⟨Q, Q'⟩_{W₂}`. -/
theorem DualIsogenyPair.neronTatePairing_dual_dual
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (Q Q' : W₂.toAffine.Point) :
    neronTatePairing W₁ (Φ.dual Q) (Φ.dual Q') = (d : ℝ) * neronTatePairing W₂ Q Q' :=
  Φ.symm.neronTatePairing_hom_hom Q Q'

/-- **Néron–Tate Pairing Adjointness Across Dual Isogenies**:
`⟨Φ.hom P, Q⟩_{W₂} = ⟨P, Φ.dual Q⟩_{W₁}` for all `P ∈ W₁(ℚ)` and `Q ∈ W₂(ℚ)`. -/
theorem DualIsogenyPair.neronTatePairing_adjoint
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d) (P : W₁.toAffine.Point) (Q : W₂.toAffine.Point) :
    neronTatePairing W₂ (Φ.hom P) Q = neronTatePairing W₁ P (Φ.dual Q) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Φ.deg_pos.ne'
  apply mul_left_cancel₀ hd_ne
  calc (d : ℝ) * neronTatePairing W₂ (Φ.hom P) Q
      = neronTatePairing W₂ (Φ.hom P) ((d : ℤ) • Q) := by
          rw [neronTatePairing_zsmul_right, Int.cast_natCast]
    _ = neronTatePairing W₂ (Φ.hom P) (Φ.hom (Φ.dual Q)) := by
          rw [natCast_zsmul, Φ.hom_comp_dual]
    _ = (d : ℝ) * neronTatePairing W₁ P (Φ.dual Q) :=
          Φ.neronTatePairing_hom_hom P (Φ.dual Q)

private theorem isOfFinAddOrder_map_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {x : G} (hx : IsOfFinAddOrder x) : IsOfFinAddOrder (f x) := by
  obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, by rw [← map_nsmul, hm0, map_zero]⟩

private theorem neronTatePairing_torsion_left' (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {T : W.toAffine.Point} (hT : IsOfFinAddOrder T) (Q : W.toAffine.Point) :
    neronTatePairing W T Q = 0 := by
  obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT
  have h1 : (m : ℝ) * neronTatePairing W T Q = 0 := by
    have h_zsmul := neronTatePairing_zsmul_left W (m : ℤ) T Q
    rw [natCast_zsmul, hm0, neronTatePairing_zero_left, Int.cast_natCast] at h_zsmul
    exact h_zsmul.symm
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')

private theorem natAbs_cast_sq_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
  have hZ : ((z.natAbs : ℤ) ^ 2) = z ^ 2 := by
    rcases Int.natAbs_eq z with h | h
    · conv_rhs => rw [h]
    · conv_rhs => rw [h]
      ring
  have hR := congrArg (Int.cast (R := ℝ)) hZ
  rw [Int.cast_pow, Int.cast_pow, Int.cast_natCast] at hR
  exact hR

private theorem neronTatePairing_torsion_add_sum_left' (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} (P : Fin r → W.toAffine.Point)
    {T : W.toAffine.Point} (hT : IsOfFinAddOrder T) (c : Fin r → ℤ) (R : W.toAffine.Point) :
    neronTatePairing W (T + ∑ i : Fin r, c i • P i) R =
      ∑ i : Fin r, (c i : ℝ) * neronTatePairing W (P i) R := by
  rw [neronTatePairing_add_left, neronTatePairing_torsion_left' W hT, zero_add]
  induction r with
  | zero => simp [neronTatePairing_zero_left]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, neronTatePairing_add_left,
      ih (fun i ↦ P i.castSucc) (fun i ↦ c i.castSucc), neronTatePairing_zsmul_left]

/-- **Mordell–Weil Rank Equality and Cassels–Tate Lattice-Index Regulator Law Across Isogenies**:
Given `Φ : DualIsogenyPair W₁ W₂ d` (`[W₁.IsElliptic]`, `[W₂.IsElliptic]`) and Mordell–Weil bases
modulo torsion `P₁ : Fin r₁ → W₁.toAffine.Point` and `P₂ : Fin r₂ → W₂.toAffine.Point`, the
Mordell–Weil ranks coincide (`r₁ = r₂`) and there exist full-rank lattice transition matrices
`M_A, M_B : Matrix (Fin r₁) (Fin r₁) ℤ` (expressing `Φ.hom (P₁ i)` in `P₂` and `Φ.dual (P₂ j)` in
`P₁` modulo torsion) satisfying:
1. `M_B * M_A = (d : ℤ) • 1` and `M_A * M_B = (d : ℤ) • 1`;
2. `M_A.det.natAbs * M_B.det.natAbs = d ^ r₁` (`0 < M_A.det.natAbs`, `0 < M_B.det.natAbs`);
3. `(M_A.det : ℝ) ^ 2 * bsdRegulator W₂ P₂ = (d : ℝ) ^ r₁ * bsdRegulator W₁ P₁`; and
4. `(M_A.det.natAbs : ℝ) * bsdRegulator W₂ P₂ = (M_B.det.natAbs : ℝ) * bsdRegulator W₁ P₁`. -/
theorem rank_eq_and_bsdRegulator_scaling_of_dualIsogenyPair
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d)
    {r₁ r₂ : ℕ} {P₁ : Fin r₁ → W₁.toAffine.Point} {P₂ : Fin r₂ → W₂.toAffine.Point}
    (hP₁ : IsMordellWeilBasisModTorsion W₁ P₁)
    (hP₂ : IsMordellWeilBasisModTorsion W₂ P₂) :
    ∃ h_rank : r₁ = r₂,
      ∃ (M_A M_B : Matrix (Fin r₁) (Fin r₁) ℤ),
        M_B * M_A = (d : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ) ∧
        M_A * M_B = (d : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ) ∧
        M_A.det.natAbs * M_B.det.natAbs = d ^ r₁ ∧
        0 < M_A.det.natAbs ∧
        0 < M_B.det.natAbs ∧
        (M_A.det : ℝ) ^ 2 * bsdRegulator W₂ (P₂ ∘ Fin.cast h_rank) =
          (d : ℝ) ^ r₁ * bsdRegulator W₁ P₁ ∧
        (M_A.det.natAbs : ℝ) * bsdRegulator W₂ (P₂ ∘ Fin.cast h_rank) =
          (M_B.det.natAbs : ℝ) * bsdRegulator W₁ P₁ := by
  have helper_prod : ∀ {E₁ E₂ : WeierstrassCurve ℚ} {m₁ m₂ : ℕ}
      (Ψ : DualIsogenyPair E₁ E₂ d)
      {U : Fin m₁ → E₁.toAffine.Point} {V : Fin m₂ → E₂.toAffine.Point},
      LinearIndependent ℤ U →
      ∀ (T_V : Fin m₁ → E₂.toAffine.Point) (A : Fin m₁ → Fin m₂ → ℤ)
        (T_U : Fin m₂ → E₁.toAffine.Point) (B : Fin m₂ → Fin m₁ → ℤ),
      (∀ i, IsOfFinAddOrder (T_V i)) →
      (∀ i, Ψ.hom (U i) = T_V i + ∑ j : Fin m₂, A i j • V j) →
      (∀ j, IsOfFinAddOrder (T_U j)) →
      (∀ j, Ψ.dual (V j) = T_U j + ∑ i : Fin m₁, B j i • U i) →
      Matrix.of (fun i j ↦ B j i) * Matrix.of (fun j i ↦ A i j) =
        (d : ℤ) • (1 : Matrix (Fin m₁) (Fin m₁) ℤ) := by
    intro E₁ E₂ m₁ m₂ Ψ U V hU T_V A T_U B hTV hA hTU hB
    ext i₀ i₁
    have hdU : (d : ℤ) • U i₁ =
        (Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) +
          ∑ i : Fin m₁, (∑ j : Fin m₂, B j i * A i₁ j) • U i := by
      calc (d : ℤ) • U i₁
          = d • U i₁ := natCast_zsmul _ _
        _ = Ψ.dual (Ψ.hom (U i₁)) := (Ψ.dual_comp_hom (U i₁)).symm
        _ = Ψ.dual (T_V i₁ + ∑ j : Fin m₂, A i₁ j • V j) := by rw [hA i₁]
        _ = Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • (T_U j + ∑ i : Fin m₁, B j i • U i) := by
              rw [map_add, map_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, hB j]
        _ = (Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) +
              ∑ j : Fin m₂, ∑ i : Fin m₁, (A i₁ j * B j i) • U i := by
              rw [Finset.sum_congr rfl fun j _ ↦ smul_add (A i₁ j) (T_U j) _,
                Finset.sum_add_distrib, ← add_assoc]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        _ = (Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) +
              ∑ i : Fin m₁, (∑ j : Fin m₂, B j i * A i₁ j) • U i := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_smul]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hT_comb : IsOfFinAddOrder (Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) := by
      refine (isOfFinAddOrder_map_addMonoidHom Ψ.dual (hTV i₁)).add ?_
      have hsum_tors : ∀ s : Finset (Fin m₂),
          IsOfFinAddOrder (∑ j ∈ s, A i₁ j • T_U j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty]
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, Nat.one_pos, smul_zero 1⟩
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj]
          refine IsOfFinAddOrder.add ?_ ih
          obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hTU j)
          refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm_pos, ?_⟩
          rw [← natCast_zsmul, smul_comm, natCast_zsmul, hm0, smul_zero]
      exact hsum_tors Finset.univ
    obtain ⟨m, hm_pos, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hT_comb
    let δ : Fin m₁ → ℤ := fun i ↦ if i = i₁ then (d : ℤ) else 0
    have hm_eq : ((m : ℤ) * (d : ℤ)) • U i₁ =
        ∑ i : Fin m₁, (m : ℤ) • ((∑ j : Fin m₂, B j i * A i₁ j) • U i) := by
      calc ((m : ℤ) * (d : ℤ)) • U i₁
          = (m : ℤ) • ((d : ℤ) • U i₁) := mul_smul _ _ _
        _ = (m : ℤ) • ((Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) +
              ∑ i : Fin m₁, (∑ j : Fin m₂, B j i * A i₁ j) • U i) :=
            congrArg (fun X ↦ (m : ℤ) • X) hdU
        _ = (m : ℤ) • (Ψ.dual (T_V i₁) + ∑ j : Fin m₂, A i₁ j • T_U j) +
              (m : ℤ) • ∑ i : Fin m₁, (∑ j : Fin m₂, B j i * A i₁ j) • U i :=
            zsmul_add _ _ _
        _ = ∑ i : Fin m₁, (m : ℤ) • ((∑ j : Fin m₂, B j i * A i₁ j) • U i) := by
            rw [natCast_zsmul, hm0, zero_add, Finset.smul_sum]
    have hlin : ∑ i : Fin m₁,
        ((m : ℤ) * ((∑ j : Fin m₂, B j i * A i₁ j) - δ i)) • U i = 0 := by
      have h_lhs : ((m : ℤ) * (d : ℤ)) • U i₁ = ∑ i : Fin m₁, ((m : ℤ) * δ i) • U i := by
        rw [Finset.sum_eq_single i₁]
        · simp [δ]
        · intro i _ hne; simp [δ, hne]
        · intro hnot; exact (hnot (Finset.mem_univ i₁)).elim
      have hsub := sub_eq_zero.mpr hm_eq.symm
      rw [h_lhs, ← Finset.sum_sub_distrib] at hsub
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsub
      rw [mul_sub, sub_smul, smul_smul]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hU _ hlin i₀
    have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
    have hdiff0 := (mul_eq_zero.mp hcoeff0).resolve_left hm_ne
    have hval : ∑ j : Fin m₂, B j i₀ * A i₁ j = δ i₀ := sub_eq_zero.mp hdiff0
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, δ] using hval
  choose T₂ A hT₂_tors hA_eq using fun i : Fin r₁ ↦ hP₂.2 (Φ.hom (P₁ i))
  choose T₁ B hT₁_tors hB_eq using fun j : Fin r₂ ↦ hP₁.2 (Φ.dual (P₂ j))
  let M_A₀ : Matrix (Fin r₂) (Fin r₁) ℤ := Matrix.of (fun j i ↦ A i j)
  let M_B₀ : Matrix (Fin r₁) (Fin r₂) ℤ := Matrix.of (fun i j ↦ B j i)
  have hBA₀ : M_B₀ * M_A₀ = (d : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ) :=
    helper_prod Φ hP₁.1 T₂ A T₁ B hT₂_tors hA_eq hT₁_tors hB_eq
  have hAB₀ : M_A₀ * M_B₀ = (d : ℤ) • (1 : Matrix (Fin r₂) (Fin r₂) ℤ) :=
    helper_prod Φ.symm hP₂.1 T₁ B T₂ A hT₁_tors hB_eq hT₂_tors hA_eq
  have hr_eq : r₁ = r₂ := by
    have htr1 := congrArg Matrix.trace hBA₀
    have htr2 := congrArg Matrix.trace hAB₀
    rw [Matrix.trace_mul_comm M_A₀ M_B₀] at htr2
    have htr_int : Matrix.trace ((d : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ)) =
        Matrix.trace ((d : ℤ) • (1 : Matrix (Fin r₂) (Fin r₂) ℤ)) := htr1.symm.trans htr2
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr_int
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Φ.deg_pos.ne'
    exact Int.ofNat.inj (mul_left_cancel₀ hd_ne htr_int)
  subst hr_eq
  have hdet : M_A₀.det * M_B₀.det = (d : ℤ) ^ r₁ := by
    have hd := congrArg Matrix.det hAB₀
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hd
    exact hd
  refine ⟨rfl, M_A₀, M_B₀, hBA₀, hAB₀, ?_, ?_, ?_, ?_, ?_⟩
  · have habs := congrArg Int.natAbs hdet
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  · have hd_pow_ne : ((d : ℤ) ^ r₁) ≠ 0 :=
      pow_ne_zero r₁ (Int.natCast_ne_zero.mpr Φ.deg_pos.ne')
    have hMA_ne : M_A₀.det ≠ 0 := fun h0 ↦ hd_pow_ne (by rw [← hdet, h0, zero_mul])
    exact Int.natAbs_pos.mpr hMA_ne
  · have hd_pow_ne : ((d : ℤ) ^ r₁) ≠ 0 :=
      pow_ne_zero r₁ (Int.natCast_ne_zero.mpr Φ.deg_pos.ne')
    have hMB_ne : M_B₀.det ≠ 0 := fun h0 ↦ hd_pow_ne (by rw [← hdet, h0, mul_zero])
    exact Int.natAbs_pos.mpr hMB_ne
  · have hcast_P₂ : P₂ ∘ Fin.cast rfl = P₂ := rfl
    rw [hcast_P₂]
    let M_AR : Matrix (Fin r₁) (Fin r₁) ℝ := M_A₀.map (Int.cast : ℤ → ℝ)
    have hdet_MAR : M_AR.det = (M_A₀.det : ℝ) := by
      dsimp [M_AR]
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M_A₀).symm
    have hgram₁ : bsdHeightMatrix W₂ (fun i ↦ Φ.hom (P₁ i)) =
        (d : ℝ) • bsdHeightMatrix W₁ P₁ := by
      ext i₁ i₂
      simp [bsdHeightMatrix, Φ.neronTatePairing_hom_hom]
    have hgram₂ : bsdHeightMatrix W₂ (fun i ↦ Φ.hom (P₁ i)) =
        M_AR.transpose * bsdHeightMatrix W₂ P₂ * M_AR := by
      ext i₁ i₂
      change neronTatePairing W₂ (Φ.hom (P₁ i₁)) (Φ.hom (P₁ i₂)) = _
      rw [hA_eq i₁,
        neronTatePairing_torsion_add_sum_left' W₂ P₂ (hT₂_tors i₁) (A i₁) (Φ.hom (P₁ i₂))]
      have h_inner : ∀ j₁ : Fin r₁,
          neronTatePairing W₂ (P₂ j₁) (Φ.hom (P₁ i₂)) =
            ∑ j₂ : Fin r₁, (A i₂ j₂ : ℝ) * neronTatePairing W₂ (P₂ j₁) (P₂ j₂) := by
        intro j₁
        rw [neronTatePairing_comm W₂ (P₂ j₁) (Φ.hom (P₁ i₂)), hA_eq i₂,
          neronTatePairing_torsion_add_sum_left' W₂ P₂ (hT₂_tors i₂) (A i₂) (P₂ j₁)]
        refine Finset.sum_congr rfl fun j₂ _ ↦ by
          rw [neronTatePairing_comm W₂ (P₂ j₂) (P₂ j₁)]
      simp only [h_inner, Matrix.mul_apply, Matrix.transpose_apply, bsdHeightMatrix, M_AR,
        Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [M_A₀]
      simp only [Matrix.of_apply]
      ring
    have hdet_eq := congrArg Matrix.det (hgram₂.symm.trans hgram₁)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_MAR,
      Matrix.det_smul, Fintype.card_fin] at hdet_eq
    unfold bsdRegulator
    linarith
  · have hcast_P₂ : P₂ ∘ Fin.cast rfl = P₂ := rfl
    rw [hcast_P₂]
    have hnat : M_A₀.det.natAbs * M_B₀.det.natAbs = d ^ r₁ := by
      have habs := congrArg Int.natAbs hdet
      simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
    have hMA_ne : (M_A₀.det.natAbs : ℝ) ≠ 0 := by
      have hd_pow_ne : ((d : ℤ) ^ r₁) ≠ 0 :=
        pow_ne_zero r₁ (Int.natCast_ne_zero.mpr Φ.deg_pos.ne')
      have hne : M_A₀.det ≠ 0 := fun h0 ↦ hd_pow_ne (by rw [← hdet, h0, zero_mul])
      exact Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    have hsq_eq : ((M_A₀.det.natAbs : ℕ) : ℝ) ^ 2 = (M_A₀.det : ℝ) ^ 2 :=
      natAbs_cast_sq_real M_A₀.det
    let M_AR : Matrix (Fin r₁) (Fin r₁) ℝ := M_A₀.map (Int.cast : ℤ → ℝ)
    have hdet_MAR : M_AR.det = (M_A₀.det : ℝ) := by
      dsimp [M_AR]
      simpa using (RingHom.map_det (Int.castRingHom ℝ) M_A₀).symm
    have hgram₁ : bsdHeightMatrix W₂ (fun i ↦ Φ.hom (P₁ i)) =
        (d : ℝ) • bsdHeightMatrix W₁ P₁ := by
      ext i₁ i₂
      simp [bsdHeightMatrix, Φ.neronTatePairing_hom_hom]
    have hgram₂ : bsdHeightMatrix W₂ (fun i ↦ Φ.hom (P₁ i)) =
        M_AR.transpose * bsdHeightMatrix W₂ P₂ * M_AR := by
      ext i₁ i₂
      change neronTatePairing W₂ (Φ.hom (P₁ i₁)) (Φ.hom (P₁ i₂)) = _
      rw [hA_eq i₁,
        neronTatePairing_torsion_add_sum_left' W₂ P₂ (hT₂_tors i₁) (A i₁) (Φ.hom (P₁ i₂))]
      have h_inner : ∀ j₁ : Fin r₁,
          neronTatePairing W₂ (P₂ j₁) (Φ.hom (P₁ i₂)) =
            ∑ j₂ : Fin r₁, (A i₂ j₂ : ℝ) * neronTatePairing W₂ (P₂ j₁) (P₂ j₂) := by
        intro j₁
        rw [neronTatePairing_comm W₂ (P₂ j₁) (Φ.hom (P₁ i₂)), hA_eq i₂,
          neronTatePairing_torsion_add_sum_left' W₂ P₂ (hT₂_tors i₂) (A i₂) (P₂ j₁)]
        refine Finset.sum_congr rfl fun j₂ _ ↦ by
          rw [neronTatePairing_comm W₂ (P₂ j₂) (P₂ j₁)]
      simp only [h_inner, Matrix.mul_apply, Matrix.transpose_apply, bsdHeightMatrix, M_AR,
        Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      dsimp only [M_A₀]
      simp only [Matrix.of_apply]
      ring
    have hdet_eq := congrArg Matrix.det (hgram₂.symm.trans hgram₁)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet_MAR,
      Matrix.det_smul, Fintype.card_fin] at hdet_eq
    have hpow_R : ((d : ℝ) ^ r₁) = (M_A₀.det.natAbs : ℝ) * (M_B₀.det.natAbs : ℝ) := by
      have hnat_R : ((M_A₀.det.natAbs * M_B₀.det.natAbs : ℕ) : ℝ) = ((d ^ r₁ : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      simpa using hnat_R.symm
    apply mul_left_cancel₀ hMA_ne
    unfold bsdRegulator
    calc (M_A₀.det.natAbs : ℝ) * ((M_A₀.det.natAbs : ℝ) * (bsdHeightMatrix W₂ P₂).det)
        = ((M_A₀.det.natAbs : ℝ) ^ 2) * (bsdHeightMatrix W₂ P₂).det := by ring
      _ = (M_A₀.det : ℝ) * (bsdHeightMatrix W₂ P₂).det * (M_A₀.det : ℝ) := by
          rw [hsq_eq]; ring
      _ = (d : ℝ) ^ r₁ * (bsdHeightMatrix W₁ P₁).det := hdet_eq
      _ = (M_A₀.det.natAbs : ℝ) * ((M_B₀.det.natAbs : ℝ) * (bsdHeightMatrix W₁ P₁).det) := by
          rw [hpow_R]; ring

/-! ## Section 3: Unconditional Odd-Rank Regulator Obstruction, Half-Index Criterion, and Rank-`2` Cross-Basis Transcendence -/

private theorem nat_sq_ne_prime_pow_odd {p : ℕ} (hp : p.Prime) :
    ∀ (k a : ℕ), a ^ 2 ≠ p ^ (2 * k + 1)
  | 0, a, h => by
    rw [Nat.mul_zero, zero_add, pow_one] at h
    have hdvd2 : p ∣ a ^ 2 := ⟨1, by rw [h, mul_one]⟩
    have hdvd : p ∣ a := hp.dvd_of_dvd_pow hdvd2
    obtain ⟨c, rfl⟩ := hdvd
    have hc : p * (p * c ^ 2) = p * 1 := by linarith [show (p * c) ^ 2 = p * (p * c ^ 2) by ring]
    have h1 : p * c ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left hp.pos hc
    exact hp.not_dvd_one ⟨c ^ 2, h1.symm⟩
  | k + 1, a, h => by
    have hp_dvd_rhs : p ∣ p ^ (2 * (k + 1) + 1) := dvd_pow_self p (by omega)
    have hdvd2 : p ∣ a ^ 2 := h.symm ▸ hp_dvd_rhs
    have hdvd : p ∣ a := hp.dvd_of_dvd_pow hdvd2
    obtain ⟨c, rfl⟩ := hdvd
    have hpow : p ^ (2 * (k + 1) + 1) = p ^ 2 * p ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    have hc : p ^ 2 * c ^ 2 = p ^ 2 * p ^ (2 * k + 1) := by
      calc p ^ 2 * c ^ 2 = (p * c) ^ 2 := by ring
        _ = p ^ (2 * (k + 1) + 1) := h
        _ = p ^ 2 * p ^ (2 * k + 1) := hpow
    exact nat_sq_ne_prime_pow_odd hp k c
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hc)

private theorem nat_sq_eq_prime_pow_iff {p r a : ℕ} (hp : p.Prime) :
    a ^ 2 = p ^ r ↔ ∃ m : ℕ, r = 2 * m ∧ a = p ^ m := by
  constructor
  · intro h
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · refine ⟨m, rfl, ?_⟩
      have hsq : a ^ 2 = (p ^ m) ^ 2 := by
        rw [h, ← pow_mul, mul_comm]
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    · exact (nat_sq_ne_prime_pow_odd hp m a h).elim
  · rintro ⟨m, rfl, rfl⟩
    rw [← pow_mul, mul_comm]

/-- **Unconditional Algebraic Odd-Rank Regulator Obstruction Across Prime Isogenies**:
Let `W₁, W₂ : WeierstrassCurve ℚ` (`[W₁.IsElliptic]`, `[W₂.IsElliptic]`) be linked by a prime-degree
rational isogeny `Φ : DualIsogenyPair W₁ W₂ p` (`p.Prime`), with Mordell–Weil bases modulo torsion
`P₁ : Fin r₁ → W₁.toAffine.Point` and `P₂ : Fin r₂ → W₂.toAffine.Point`.
If the algebraic Mordell–Weil rank `r₁` is odd (`Odd r₁`), then unconditionally (with **zero**
BSD, modularity, or analytic-continuation hypotheses)
`bsdRegulator W₁ P₁ ≠ bsdRegulator W₂ P₂`. -/
theorem not_bsdRegulator_eq_of_prime_dualIsogenyPair_odd_rank
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {p : ℕ} (hp : p.Prime)
    (Φ : DualIsogenyPair W₁ W₂ p)
    {r₁ r₂ : ℕ} {P₁ : Fin r₁ → W₁.toAffine.Point} {P₂ : Fin r₂ → W₂.toAffine.Point}
    (hP₁ : IsMordellWeilBasisModTorsion W₁ P₁)
    (hP₂ : IsMordellWeilBasisModTorsion W₂ P₂)
    (hodd : Odd r₁) :
    bsdRegulator W₁ P₁ ≠ bsdRegulator W₂ P₂ := by
  intro hreg_eq
  obtain ⟨h_rank, M_A, _, _, _, _, _, _, hreg_scale, _⟩ :=
    rank_eq_and_bsdRegulator_scaling_of_dualIsogenyPair Φ hP₁ hP₂
  subst h_rank
  have hcast : P₂ ∘ Fin.cast rfl = P₂ := rfl
  rw [hcast, ← hreg_eq] at hreg_scale
  have hreg_pos : 0 < bsdRegulator W₁ P₁ := bsdRegulator_pos W₁ hP₁.1
  have hsq_R : (M_A.det : ℝ) ^ 2 = (p : ℝ) ^ r₁ :=
    mul_right_cancel₀ hreg_pos.ne' hreg_scale
  have hsq_nat : M_A.det.natAbs ^ 2 = p ^ r₁ := by
    have hR : (((M_A.det.natAbs ^ 2 : ℕ) : ℝ)) = ((p ^ r₁ : ℕ) : ℝ) := by
      push_cast
      exact (natAbs_cast_sq_real M_A.det).trans hsq_R
    exact Nat.cast_injective hR
  obtain ⟨k, rfl⟩ := hodd
  exact nat_sq_ne_prime_pow_odd hp k M_A.det.natAbs hsq_nat

/-- **Exact Half-Index Criterion for BSD Regulator Equality Across Prime Isogenies**:
Across a prime-degree rational isogeny `Φ : DualIsogenyPair W₁ W₂ p` (`p.Prime`), two Mordell–Weil
bases modulo torsion `P₁ : Fin r₁ → W₁.toAffine.Point` and `P₂ : Fin r₂ → W₂.toAffine.Point` have
equal BSD regulators `bsdRegulator W₁ P₁ = bsdRegulator W₂ P₂` if and only if `r₁ = r₂ = 2 * m` is
even and the forward and dual lattice transition matrices `M_A, M_B` both have exact half-power
index `M_A.det.natAbs = p ^ m` and `M_B.det.natAbs = p ^ m`. -/
theorem bsdRegulator_eq_iff_half_index_of_prime_dualIsogenyPair
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {p : ℕ} (hp : p.Prime)
    (Φ : DualIsogenyPair W₁ W₂ p)
    {r₁ r₂ : ℕ} {P₁ : Fin r₁ → W₁.toAffine.Point} {P₂ : Fin r₂ → W₂.toAffine.Point}
    (hP₁ : IsMordellWeilBasisModTorsion W₁ P₁)
    (hP₂ : IsMordellWeilBasisModTorsion W₂ P₂) :
    bsdRegulator W₁ P₁ = bsdRegulator W₂ P₂ ↔
      ∃ (h_rank : r₁ = r₂) (m : ℕ) (M_A M_B : Matrix (Fin r₁) (Fin r₁) ℤ),
        r₁ = 2 * m ∧
        M_B * M_A = (p : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ) ∧
        M_A * M_B = (p : ℤ) • (1 : Matrix (Fin r₁) (Fin r₁) ℤ) ∧
        M_A.det.natAbs = p ^ m ∧
        M_B.det.natAbs = p ^ m ∧
        (M_A.det : ℝ) ^ 2 * bsdRegulator W₂ (P₂ ∘ Fin.cast h_rank) =
          (p : ℝ) ^ r₁ * bsdRegulator W₁ P₁ := by
  constructor
  · intro hreg_eq
    obtain ⟨h_rank, M_A, M_B, hBA, hAB, hprod, _, _, hscale, _⟩ :=
      rank_eq_and_bsdRegulator_scaling_of_dualIsogenyPair Φ hP₁ hP₂
    subst h_rank
    have hcast : P₂ ∘ Fin.cast rfl = P₂ := rfl
    have hreg_pos : 0 < bsdRegulator W₁ P₁ := bsdRegulator_pos W₁ hP₁.1
    have hsq_R : (M_A.det : ℝ) ^ 2 = (p : ℝ) ^ r₁ := by
      have hs := hscale
      rw [hcast, ← hreg_eq] at hs
      exact mul_right_cancel₀ hreg_pos.ne' hs
    have hsq_nat : M_A.det.natAbs ^ 2 = p ^ r₁ := by
      have hR : (((M_A.det.natAbs ^ 2 : ℕ) : ℝ)) = ((p ^ r₁ : ℕ) : ℝ) := by
        push_cast
        exact (natAbs_cast_sq_real M_A.det).trans hsq_R
      exact Nat.cast_injective hR
    obtain ⟨m, hr_even, hMA_abs⟩ := (nat_sq_eq_prime_pow_iff hp).mp hsq_nat
    have hMB_abs : M_B.det.natAbs = p ^ m := by
      have hp_pow_pos : 0 < p ^ m := pow_pos hp.pos m
      have hr_pow : p ^ r₁ = p ^ m * p ^ m := by rw [hr_even, two_mul, pow_add]
      apply Nat.eq_of_mul_eq_mul_left hp_pow_pos
      calc p ^ m * M_B.det.natAbs
          = M_A.det.natAbs * M_B.det.natAbs := by rw [hMA_abs]
        _ = p ^ r₁ := hprod
        _ = p ^ m * p ^ m := hr_pow
    exact ⟨rfl, m, M_A, M_B, hr_even, hBA, hAB, hMA_abs, hMB_abs, hscale⟩
  · rintro ⟨h_rank, m, M_A, _, hr_even, _, _, hMA_abs, _, hscale⟩
    subst h_rank
    have hcast : P₂ ∘ Fin.cast rfl = P₂ := rfl
    rw [hcast] at hscale
    have hsq_R : (M_A.det : ℝ) ^ 2 = (p : ℝ) ^ r₁ := by
      calc (M_A.det : ℝ) ^ 2
          = ((M_A.det.natAbs : ℕ) : ℝ) ^ 2 := (natAbs_cast_sq_real M_A.det).symm
        _ = ((p ^ m : ℕ) : ℝ) ^ 2 := by rw [hMA_abs]
        _ = (p : ℝ) ^ r₁ := by push_cast; rw [← pow_mul, mul_comm, ← hr_even]
    rw [hsq_R] at hscale
    have hp_pow_ne : ((p : ℝ) ^ r₁) ≠ 0 :=
      pow_ne_zero r₁ (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact (mul_left_cancel₀ hp_pow_ne hscale).symm

/-- **Rank-`2` Cross-Isogeny Basis Regulator Equality, Positivity, and Transcendence**:
For any `Φ : DualIsogenyPair W₁ W₂ d` (`[W₁.IsElliptic]`, `[W₂.IsElliptic]`), `P : W₁.toAffine.Point`,
and `Q : W₂.toAffine.Point`:
1. `![P, Φ.dual Q]` is `ℤ`-linearly independent on `W₁` iff `![Q, Φ.hom P]` is `ℤ`-linearly
   independent on `W₂`;
2. `bsdRegulator W₁ ![P, Φ.dual Q] = bsdRegulator W₂ ![Q, Φ.hom P] =
    (d : ℝ) * ⟨P, P⟩_{W₁} * ⟨Q, Q⟩_{W₂} - ⟨Φ.hom P, Q⟩_{W₂}²`; and
3. whenever `LinearIndependent ℤ ![P, Φ.dual Q]`, this common BSD regulator is strictly positive,
   **transcendental over `ℚ`**, and jointly algebraically independent with `(realPeriod W₁, π)` and
   with `(realPeriod W₂, π)` over `ℚ`. -/
theorem bsdRegulator_eq_and_transcendental_of_rank_two_cross_basis
    {W₁ W₂ : WeierstrassCurve ℚ} [W₁.IsElliptic] [W₂.IsElliptic] {d : ℕ}
    (Φ : DualIsogenyPair W₁ W₂ d)
    (P : W₁.toAffine.Point) (Q : W₂.toAffine.Point) :
    (LinearIndependent ℤ ![P, Φ.dual Q] ↔ LinearIndependent ℤ ![Q, Φ.hom P]) ∧
    bsdRegulator W₁ ![P, Φ.dual Q] =
      (d : ℝ) * neronTatePairing W₁ P P * neronTatePairing W₂ Q Q -
        (neronTatePairing W₂ (Φ.hom P) Q) ^ 2 ∧
    bsdRegulator W₁ ![P, Φ.dual Q] = bsdRegulator W₂ ![Q, Φ.hom P] ∧
    (LinearIndependent ℤ ![P, Φ.dual Q] →
      0 < bsdRegulator W₁ ![P, Φ.dual Q] ∧
      Transcendental ℚ (bsdRegulator W₁ ![P, Φ.dual Q]) ∧
      AlgebraicIndependent ℚ ![realPeriod W₁, Real.pi, bsdRegulator W₁ ![P, Φ.dual Q]] ∧
      AlgebraicIndependent ℚ ![realPeriod W₂, Real.pi, bsdRegulator W₂ ![Q, Φ.hom P]]) := by
  have hli_imp : ∀ {E₁ E₂ : WeierstrassCurve ℚ} (Ψ : DualIsogenyPair E₁ E₂ d)
      (U : E₁.toAffine.Point) (V : E₂.toAffine.Point),
      LinearIndependent ℤ ![U, Ψ.dual V] → LinearIndependent ℤ ![V, Ψ.hom U] := by
    intro E₁ E₂ Ψ U V hUV
    rw [Fintype.linearIndependent_iff] at hUV ⊢
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hmap := congrArg Ψ.dual hc
    rw [map_add, map_zsmul, map_zsmul, Ψ.dual_comp_hom, ← natCast_zsmul, smul_smul, map_zero] at hmap
    let g : Fin 2 → ℤ := ![c 1 * (d : ℤ), c 0]
    have hg0 : ∑ i : Fin 2, g i • (![U, Ψ.dual V] i) = 0 := by
      rw [Fin.sum_univ_two]
      dsimp [g]
      rw [add_comm]
      exact hmap
    have h0 : c 0 = 0 := hUV g hg0 1
    have h1d : c 1 * (d : ℤ) = 0 := hUV g hg0 0
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr Ψ.deg_pos.ne'
    have h1 : c 1 = 0 := (mul_eq_zero.mp h1d).resolve_right hd_ne
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hli_iff : LinearIndependent ℤ ![P, Φ.dual Q] ↔ LinearIndependent ℤ ![Q, Φ.hom P] :=
    ⟨hli_imp Φ P Q, hli_imp Φ.symm Q P⟩
  have hreg₁ : bsdRegulator W₁ ![P, Φ.dual Q] =
      (d : ℝ) * neronTatePairing W₁ P P * neronTatePairing W₂ Q Q -
        (neronTatePairing W₂ (Φ.hom P) Q) ^ 2 := by
    unfold bsdRegulator
    rw [Matrix.det_fin_two]
    simp only [bsdHeightMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Φ.neronTatePairing_adjoint P Q, neronTatePairing_comm W₁ (Φ.dual Q) P,
      ← Φ.neronTatePairing_adjoint P Q, Φ.neronTatePairing_dual_dual Q Q]
    ring
  have hreg₂ : bsdRegulator W₂ ![Q, Φ.hom P] =
      (d : ℝ) * neronTatePairing W₁ P P * neronTatePairing W₂ Q Q -
        (neronTatePairing W₂ (Φ.hom P) Q) ^ 2 := by
    unfold bsdRegulator
    rw [Matrix.det_fin_two]
    simp only [bsdHeightMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [neronTatePairing_comm W₂ Q (Φ.hom P), Φ.neronTatePairing_hom_hom P P]
    ring
  refine ⟨hli_iff, hreg₁, hreg₁.trans hreg₂.symm, fun hli₁ ↦ ?_⟩
  have hli₂ : LinearIndependent ℤ ![Q, Φ.hom P] := hli_iff.mp hli₁
  exact ⟨bsdRegulator_pos W₁ hli₁,
    transcendental_bsdRegulator W₁ (by decide : 0 < 2) hli₁,
    algebraicIndependent_realPeriod_pi_bsdRegulator W₁ (by decide : 0 < 2) hli₁,
    algebraicIndependent_realPeriod_pi_bsdRegulator W₂ (by decide : 0 < 2) hli₂⟩

/-! ## Section 4: Complete Vélu `2`-Isogeny Homomorphism, Kummer Exact Sequence, and `DualIsogenyPair` -/

section TwoIsogenyOverField

/-- Weierstrass curve `E_{a, b} : y² = x³ + a x² + b x` with distinguished `2`-torsion point
`T = (0, 0)`. -/
def twoIsogenyCurve (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve K where
  a₁ := 0
  a₂ := a
  a₃ := 0
  a₄ := b
  a₆ := 0

/-- Vélu `2`-isogeny codomain `E'_{a, b} : Y² = X³ - 2 a X² + (a² - 4 b) X`. -/
abbrev twoIsogenyCodomain (K : Type*) [CommRing K] (a b : K) : WeierstrassCurve K :=
  twoIsogenyCurve K (-2 * a) (a ^ 2 - 4 * b)

@[simp] theorem twoIsogenyCurve_a₁ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₁ = 0 := rfl
@[simp] theorem twoIsogenyCurve_a₂ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₂ = a := rfl
@[simp] theorem twoIsogenyCurve_a₃ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₃ = 0 := rfl
@[simp] theorem twoIsogenyCurve_a₄ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₄ = b := rfl
@[simp] theorem twoIsogenyCurve_a₆ (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).a₆ = 0 := rfl

theorem twoIsogenyCurve_delta (K : Type*) [CommRing K] (a b : K) :
    (twoIsogenyCurve K a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp only [twoIsogenyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem twoIsogenyCurve_isElliptic {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).IsElliptic := by
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ : (twoIsogenyCurve K a b).Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hdisc
  exact ⟨Units.mk0 _ hΔ, rfl⟩

theorem twoIsogenyCodomain_isElliptic {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).IsElliptic := by
  refine twoIsogenyCurve_isElliptic h2 hdisc ?_
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [hid]
  exact mul_ne_zero h16 hb

theorem twoIsogenyCurve_equation_iff (K : Type*) [CommRing K] (a b x y : K) :
    (twoIsogenyCurve K a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [twoIsogenyCurve]
  constructor <;> intro h <;> linear_combination h

theorem twoIsogenyCurve_nonsingular_iff {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) (x y : K) :
    (twoIsogenyCurve K a b).toAffine.Nonsingular x y ↔
      y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, twoIsogenyCurve_equation_iff]
  simp only [twoIsogenyCurve]
  refine ⟨fun h ↦ h.1, fun heq ↦ ⟨heq, ?_⟩⟩
  by_cases hy : y = 0
  · left
    intro hdx
    have hG : 3 * x ^ 2 + 2 * a * x + b = 0 := by linear_combination -hdx
    have hF0 : x * (x ^ 2 + a * x + b) = 0 := by
      rw [hy, zero_pow (by decide : 2 ≠ 0)] at heq
      linear_combination -heq
    rcases mul_eq_zero.mp hF0 with rfl | hF
    · simp at hG; exact hb hG
    · have hres : (3 * (x ^ 2 + a * x + b) - (3 * x ^ 2 + 2 * a * x + b)) *
          (3 * (x ^ 2 + a * x + b) - (3 * x ^ 2 + 2 * a * x + b) + a ^ 2 - 4 * b) -
          a ^ 2 * (x ^ 2 + a * x + b) = b * (a ^ 2 - 4 * b) := by ring
      rw [hF, hG] at hres
      have h0 : b * (a ^ 2 - 4 * b) = 0 := by linear_combination -hres
      exact mul_ne_zero hb hdisc h0
  · right
    intro hy_eq
    have : (2 : K) * y = 0 := by linear_combination hy_eq
    exact mul_ne_zero h2 hy this

@[simp]
theorem twoIsogenyCurve_negY (K : Type*) [CommRing K] (a b x y : K) :
    (twoIsogenyCurve K a b).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, twoIsogenyCurve]

/-- The distinguished rational `2`-torsion point `T = (0, 0)` on `twoIsogenyCurve K a b`. -/
def twoIsogenyOrigin {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point :=
  Point.some 0 0 ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc 0 0).mpr (by ring))

theorem twoIsogenyPoint_eq_origin_of_x_eq_zero {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x = 0) :
    (Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) =
      twoIsogenyOrigin h2 hb hdisc := by
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  subst hx
  have hy : y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
  subst hy
  rfl

theorem twoIsogenyOrigin_add_self {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyOrigin h2 hb hdisc + twoIsogenyOrigin h2 hb hdisc = 0 := by
  dsimp [twoIsogenyOrigin]
  exact Point.add_of_Y_eq rfl (by simp)

/-- Vélu `2`-isogeny `X`-coordinate `X(x) = x + a + b / x`. -/
def twoIsogenyX {K : Type*} [Field K] (a b x : K) : K :=
  x + a + b / x

/-- Vélu `2`-isogeny `Y`-coordinate `Y(x, y) = y * (1 - b / x ^ 2)`. -/
def twoIsogenyY {K : Type*} [Field K] (b x y : K) : K :=
  y * (1 - b / x ^ 2)

theorem twoIsogenyCodomain_nonsingular_of_point {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hx : x ≠ 0) (heq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    (twoIsogenyCodomain K a b).toAffine.Nonsingular
      (twoIsogenyX a b x) (twoIsogenyY b x y) := by
  have hb' : a ^ 2 - 4 * b ≠ 0 := hdisc
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  rw [twoIsogenyCurve_nonsingular_iff h2 hb' hdisc']
  dsimp [twoIsogenyX, twoIsogenyY]
  field_simp [hx]
  rw [heq]
  ring

/-- Underlying map of the Vélu `2`-isogeny `E_{a, b}(K) → E'_{a, b}(K)`. -/
def twoIsogenyFun {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point → (twoIsogenyCodomain K a b).toAffine.Point
  | 0 => 0
  | Point.some x y hns =>
      if hx : x = 0 then 0
      else Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
        (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx
          ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns))

@[simp]
theorem twoIsogenyFun_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyFun h2 hb hdisc 0 = 0 := rfl

@[simp]
theorem twoIsogenyFun_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    twoIsogenyFun h2 hb hdisc (twoIsogenyOrigin h2 hb hdisc) = 0 := by
  simp [twoIsogenyOrigin, twoIsogenyFun]

theorem twoIsogenyFun_some_of_ne_zero {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    twoIsogenyFun h2 hb hdisc (Point.some x y hns) =
      Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
        (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx
          ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns)) := by
  simp [twoIsogenyFun, hx]

theorem twoIsogenyFun_neg {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (-P) = -twoIsogenyFun h2 hb hdisc P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenyFun h2 hb hdisc (-0) = -twoIsogenyFun h2 hb hdisc 0
    simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx]
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hnegT, twoIsogenyFun_origin, neg_zero]
    · have hns_neg : (twoIsogenyCurve K a b).toAffine.Nonsingular x (-y) := by
        simpa [twoIsogenyCurve_negY] using
          ((twoIsogenyCurve K a b).toAffine.nonsingular_neg x y).mpr hns
      have hnegP : -(Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) =
          Point.some x (-y) hns_neg := by
        rw [Point.neg_some]
        simp only [twoIsogenyCurve_negY]
      rw [hnegP, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns_neg hx,
        twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx, Point.neg_some]
      simp only [twoIsogenyCurve_negY, Point.some.injEq, true_and]
      dsimp [twoIsogenyY]
      ring

private theorem add_origin_coords {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    {x y : K} (hns : (twoIsogenyCurve K a b).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ hns' : (twoIsogenyCurve K a b).toAffine.Nonsingular (b / x) (-y * b / x ^ 2),
      (Point.some x y hns : (twoIsogenyCurve K a b).toAffine.Point) +
        twoIsogenyOrigin h2 hb hdisc = Point.some (b / x) (-y * b / x ^ 2) hns' := by
  set E := (twoIsogenyCurve K a b).toAffine
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  have hns0 : E.Nonsingular 0 0 :=
    (twoIsogenyCurve_nonsingular_iff h2 hb hdisc 0 0).mpr (by ring)
  have hadd := Point.add_of_X_ne (W := E) (h₁ := hns) (h₂ := hns0) hx
  let ℓ := E.slope x 0 y 0
  have hℓ : ℓ = y / x := by
    dsimp [ℓ]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    field_simp [hx]
    ring
  have hx' : E.addX x 0 ℓ = b / x := by
    simp only [WeierstrassCurve.Affine.addX, E, twoIsogenyCurve, hℓ]
    field_simp [hx]
    linear_combination heq
  have hy' : E.addY x 0 y ℓ = -y * b / x ^ 2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hx', hℓ,
      twoIsogenyCurve_negY]
    field_simp [hx]
    ring
  have hns' : E.Nonsingular (b / x) (-y * b / x ^ 2) := by
    rw [← hx', ← hy']
    exact E.nonsingular_add hns hns0 (fun h ↦ hx h.1)
  refine ⟨hns', ?_⟩
  change Point.some x y hns + Point.some 0 0 hns0 = _
  rw [hadd]
  simp only [Point.some.injEq]
  exact ⟨hx', hy'⟩

theorem twoIsogenyFun_add_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenyFun h2 hb hdisc P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenyFun h2 hb hdisc (0 + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenyFun h2 hb hdisc 0
    rw [zero_add, twoIsogenyFun_origin, twoIsogenyFun_zero]
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx,
        twoIsogenyOrigin_add_self, twoIsogenyFun_zero, twoIsogenyFun_origin]
    · obtain ⟨hns', hsum⟩ := add_origin_coords h2 hb hdisc hns hx
      have hbx_ne : b / x ≠ 0 := div_ne_zero hb hx
      rw [hsum, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns' hbx_ne,
        twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
      simp only [Point.some.injEq]
      dsimp [twoIsogenyX, twoIsogenyY]
      constructor
      · field_simp [hx, hb]; ring
      · field_simp [hx, hb]; ring

private theorem vieta_twoIsogenyCurve {K : Type*} [Field K] [DecidableEq K] {a b x₁ x₂ y₁ y₂ : K}
    (h₁ : (twoIsogenyCurve K a b).toAffine.Equation x₁ y₁)
    (h₂ : (twoIsogenyCurve K a b).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (twoIsogenyCurve K a b).toAffine.negY x₂ y₂)) :
    let E := (twoIsogenyCurve K a b).toAffine
    let ℓ := E.slope x₁ x₂ y₁ y₂
    let m := y₁ - ℓ * x₁
    let x₃ := E.addX x₁ x₂ ℓ
    x₁ + x₂ + x₃ = ℓ ^ 2 - a ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m ∧
      x₁ * x₂ * x₃ = m ^ 2 := by
  let E := (twoIsogenyCurve K a b).toAffine
  let ℓ := E.slope x₁ x₂ y₁ y₂
  let m := y₁ - ℓ * x₁
  let x₃ := E.addX x₁ x₂ ℓ
  have hsum : x₁ + x₂ + x₃ = ℓ ^ 2 - a := by
    dsimp [x₃, WeierstrassCurve.Affine.addX, E, twoIsogenyCurve]
    ring
  have h0 := congrArg (Polynomial.eval 0) (E.addPolynomial_slope h₁ h₂ hxy)
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at h0
  simp only [Cubic.toPoly, eval_neg, eval_add, eval_sub, eval_mul, eval_pow,
    eval_C, eval_X] at h0
  have hprod : x₁ * x₂ * x₃ = m ^ 2 := by
    dsimp [E, ℓ, m, x₃, twoIsogenyCurve] at h0 ⊢
    linear_combination -h0
  have hd0 := congrArg (Polynomial.eval 0) (E.derivative_addPolynomial_slope h₁ h₂ hxy)
  rw [WeierstrassCurve.Affine.addPolynomial_eq] at hd0
  simp only [Cubic.toPoly, derivative_add, derivative_neg, derivative_mul,
    derivative_pow, derivative_C, derivative_X, eval_neg, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, eval_one, eval_zero] at hd0
  have hsym2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m := by
    dsimp [E, ℓ, m, x₃, twoIsogenyCurve] at hd0 ⊢
    linear_combination hd0
  exact ⟨hsum, hsym2, hprod⟩

private theorem collinear_image_line_identity {K : Type*} [Field K] {a b ℓ m x : K}
    (hx : x ≠ 0) (hm : m ≠ 0)
    (heq : (ℓ * x + m) ^ 2 = x ^ 3 + a * x ^ 2 + b * x) :
    twoIsogenyY b x (ℓ * x + m) =
      ((ℓ * m - b) / m) * twoIsogenyX a b x + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
  dsimp [twoIsogenyX, twoIsogenyY]
  field_simp [hx, hm]
  linear_combination -b * heq

theorem twoIsogenyFun_double {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + P) =
      twoIsogenyFun h2 hb hdisc P + twoIsogenyFun h2 hb hdisc P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT; rw [twoIsogenyOrigin_add_self, twoIsogenyFun_zero, twoIsogenyFun_origin, add_zero]
  by_cases h2P0 : P + P = 0
  · have hPneg : P = -P := eq_neg_of_add_eq_zero_left h2P0
    have hφneg : twoIsogenyFun h2 hb hdisc P = -twoIsogenyFun h2 hb hdisc P := by
      conv_lhs => rw [hPneg, twoIsogenyFun_neg]
    rw [h2P0, twoIsogenyFun_zero, eq_comm, add_eq_zero_iff_eq_neg]
    exact hφneg
  by_cases h2PT : P + P = twoIsogenyOrigin h2 hb hdisc
  · have hPT_neg : P = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc P = (P + P) + (-P) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [h2PT, add_comm]
    have hφneg : twoIsogenyFun h2 hb hdisc P = -twoIsogenyFun h2 hb hdisc P := by
      calc twoIsogenyFun h2 hb hdisc P
          = twoIsogenyFun h2 hb hdisc (-P + twoIsogenyOrigin h2 hb hdisc) := by
              conv_lhs => rw [hPT_neg]
        _ = -twoIsogenyFun h2 hb hdisc P := by
              rw [twoIsogenyFun_add_origin, twoIsogenyFun_neg]
    rw [h2PT, twoIsogenyFun_origin, eq_comm, add_eq_zero_iff_eq_neg]
    exact hφneg
  rcases P with _ | ⟨x, y, hns⟩
  · exact (hP0 rfl).elim
  have hx : x ≠ 0 := fun hx0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  let E₂ := (twoIsogenyCodomain K a b).toAffine
  have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
  have hy_neg : y ≠ E₁.negY x y := fun hy0 ↦ h2P0 (Point.add_of_Y_eq rfl hy0)
  have hy : y ≠ 0 := by
    rw [twoIsogenyCurve_negY] at hy_neg
    intro hy0; exact hy_neg (by rw [hy0, neg_zero])
  let ℓ := E₁.slope x x y y
  let m := y - ℓ * x
  let x₃ := E₁.addX x x ℓ
  let y₃ := E₁.addY x x y ℓ
  have h2P_eq : (Point.some x y hns : E₁.Point) + Point.some x y hns =
      Point.some x₃ y₃ (E₁.nonsingular_add hns hns (fun h ↦ hy_neg h.2)) :=
    Point.add_self_of_Y_ne hy_neg
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ h2PT <| by
    rw [h2P_eq]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨hv_sum, hv_sym2, hv_prod⟩ :=
    vieta_twoIsogenyCurve hns.1 hns.1 (fun h ↦ hy_neg h.2)
  change x + x + x₃ = ℓ ^ 2 - a at hv_sum
  change x * x + x * x₃ + x * x₃ = b - 2 * ℓ * m at hv_sym2
  change x * x * x₃ = m ^ 2 at hv_prod
  have hm : m ≠ 0 := by
    intro hm0
    have : x * x * x₃ = 0 := by rw [hv_prod, hm0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_ne_zero (mul_ne_zero hx hx) hx₃ this
  have hℓ_val : ℓ = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
    dsimp [ℓ, E₁]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
    dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    congr 1 <;> ring
  have hm_val : 2 * y * m = -x * (x ^ 2 - b) := by
    dsimp [m]; rw [hℓ_val]; field_simp [h2, hy]; linear_combination 2 * heq
  have hxb_ne : x ^ 2 - b ≠ 0 := by
    intro hxb0
    have : 2 * y * m = 0 := by rw [hm_val, hxb0, mul_zero]
    exact mul_ne_zero (mul_ne_zero h2 hy) hm this
  let X₁ := twoIsogenyX a b x
  let Y₁ := twoIsogenyY b x y
  have hY₁_ne : Y₁ ≠ 0 := by
    dsimp [Y₁, twoIsogenyY]
    have h1 : 1 - b / x ^ 2 = (x ^ 2 - b) / x ^ 2 := by field_simp [hx]
    rw [h1]
    exact mul_ne_zero hy (div_ne_zero hxb_ne (pow_ne_zero 2 hx))
  have hY₁_neg : Y₁ ≠ E₂.negY X₁ Y₁ := by
    dsimp [E₂, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
    intro h
    have : (2 : K) * Y₁ = 0 := by linear_combination h
    exact mul_ne_zero h2 hY₁_ne this
  let L := (ℓ * m - b) / m
  have hL_eq : E₂.slope X₁ X₁ Y₁ Y₁ = L := by
    dsimp [E₂]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hY₁_neg]
    dsimp [E₂, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY,
      twoIsogenyCodomain, twoIsogenyCurve, X₁, Y₁, twoIsogenyX, twoIsogenyY]
    have h2y_ne : 2 * y ≠ 0 := mul_ne_zero h2 hy
    have hL_sub : L = ℓ - b / m := by dsimp [L]; field_simp [hm]
    have hm_inv : b / m = -2 * y * b / (x * (x ^ 2 - b)) := by
      have hx_xb_ne : x * (x ^ 2 - b) ≠ 0 := mul_ne_zero hx hxb_ne
      rw [div_eq_div_iff hm hx_xb_ne]
      linear_combination b * hm_val
    rw [hL_sub, hm_inv, hℓ_val]
    have hden_eq : y * (1 - b / x ^ 2) - (-(y * (1 - b / x ^ 2)) - 0 * (x + a + b / x) - 0) =
        (2 * y * (x ^ 2 - b)) / x ^ 2 := by
      field_simp [hx]; ring
    rw [hden_eq]
    have h2yxb : 2 * y * (x ^ 2 - b) ≠ 0 := mul_ne_zero h2y_ne hxb_ne
    have hxxb : x * (x ^ 2 - b) ≠ 0 := mul_ne_zero hx hxb_ne
    field_simp [h2y_ne, hx, h2yxb, hxxb]
    ring_nf
    rw [heq]
    ring
  have hX₃_eq : twoIsogenyX a b x₃ = E₂.addX X₁ X₁ L := by
    have hsum_X : X₁ + X₁ + twoIsogenyX a b x₃ = L ^ 2 - (-2 * a) := by
      dsimp [X₁, twoIsogenyX, L]
      have hsym_div : (x * x + x * x₃ + x * x₃) / (x * x * x₃) = (b - 2 * ℓ * m) / m ^ 2 := by
        rw [hv_sym2, hv_prod]
      have hfrac : b / x + b / x + b / x₃ = b * ((x * x + x * x₃ + x * x₃) / (x * x * x₃)) := by
        field_simp [hx, hx₃]; ring
      calc (x + a + b / x) + (x + a + b / x) + (x₃ + a + b / x₃)
          = (x + x + x₃) + 3 * a + (b / x + b / x + b / x₃) := by ring
        _ = (ℓ ^ 2 - a) + 3 * a + b * ((b - 2 * ℓ * m) / m ^ 2) := by
              rw [hv_sum, hfrac, hsym_div]
        _ = ((ℓ * m - b) / m) ^ 2 - (-2 * a) := by field_simp [hm]; ring
    change twoIsogenyX a b x₃ = L ^ 2 + 0 * L - (-2 * a) - X₁ - X₁
    linear_combination hsum_X
  have hy₁_line : y = ℓ * x + m := by dsimp [m]; ring
  have hy₃_neg_eq : -y₃ = ℓ * x₃ + m := by
    dsimp [y₃, m, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, E₁, twoIsogenyCurve]
    change -( -(ℓ * (x₃ - x) + y) - 0 * x₃ - 0) = ℓ * x₃ + (y - ℓ * x)
    ring
  have hns₃ := E₁.nonsingular_add hns hns (fun h ↦ hy_neg h.2)
  have heq₃ : (ℓ * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by
    rw [← hy₃_neg_eq, neg_sq]
    exact (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₃ y₃).mp hns₃
  have hY₁_line : Y₁ = L * X₁ + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
    dsimp [Y₁]
    conv_lhs => rw [hy₁_line]
    exact collinear_image_line_identity hx hm (hy₁_line ▸ heq)
  have hY₃_line : twoIsogenyY b x₃ (-y₃) =
      L * twoIsogenyX a b x₃ + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m := by
    rw [hy₃_neg_eq]
    exact collinear_image_line_identity hx₃ hm heq₃
  have hY₃_eq : twoIsogenyY b x₃ y₃ = E₂.addY X₁ X₁ Y₁ L := by
    have hnegY₃ : twoIsogenyY b x₃ y₃ = -twoIsogenyY b x₃ (-y₃) := by
      dsimp [twoIsogenyY]; ring
    rw [hnegY₃, hY₃_line, hX₃_eq]
    change -(L * E₂.addX X₁ X₁ L + (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m) =
      -(L * (E₂.addX X₁ X₁ L - X₁) + Y₁) - 0 * E₂.addX X₁ X₁ L - 0
    linear_combination hY₁_line
  rw [h2P_eq, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₃ hx₃,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx, Point.add_self_of_Y_ne hY₁_neg]
  simp only [Point.some.injEq]
  rw [hL_eq]
  exact ⟨hX₃_eq, hY₃_eq⟩

theorem twoIsogenyFun_add {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenyFun h2 hb hdisc (P + Q) =
      twoIsogenyFun h2 hb hdisc P + twoIsogenyFun h2 hb hdisc Q := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  by_cases hQ0 : Q = 0
  · subst hQ0; simp
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT
    rw [add_comm, twoIsogenyFun_add_origin, twoIsogenyFun_origin, zero_add]
  by_cases hQT : Q = twoIsogenyOrigin h2 hb hdisc
  · subst hQT
    rw [twoIsogenyFun_add_origin, twoIsogenyFun_origin, add_zero]
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, twoIsogenyFun_zero, twoIsogenyFun_neg, add_neg_cancel]
  by_cases hPQT : P + Q = twoIsogenyOrigin h2 hb hdisc
  · have hQeq : Q = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc Q = -P + (P + Q) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [hPQT]
    rw [hPQT, hQeq, twoIsogenyFun_origin, twoIsogenyFun_add_origin,
      twoIsogenyFun_neg, add_neg_cancel]
  by_cases hQP : Q = P
  · rw [hQP]; exact twoIsogenyFun_double h2 hb hdisc P
  by_cases hQPT : Q = P + twoIsogenyOrigin h2 hb hdisc
  · rw [hQPT]
    have hassoc : P + (P + twoIsogenyOrigin h2 hb hdisc) =
        (P + P) + twoIsogenyOrigin h2 hb hdisc := by abel
    rw [hassoc, twoIsogenyFun_add_origin, twoIsogenyFun_add_origin, twoIsogenyFun_double]
  rcases P with _ | ⟨x₁, y₁, hns₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hns₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₁ h0)
  have hx₂ : x₂ ≠ 0 := fun h0 ↦ hQT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₂ h0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  let E₂ := (twoIsogenyCodomain K a b).toAffine
  have heq₁ := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₁ y₁).mp hns₁
  have heq₂ := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₂ y₂).mp hns₂
  have hx₁₂ : x₁ ≠ x₂ := by
    intro hxeq
    subst hxeq
    have hy_sq : y₁ ^ 2 = y₂ ^ 2 := heq₁.trans heq₂.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyeq | hyneg
    · subst hyeq; exact hQP rfl
    · refine hPQ0 (Point.add_of_Y_eq rfl ?_)
      rw [twoIsogenyCurve_negY, hyneg]
  have hxprod_ne_b : x₁ * x₂ - b ≠ 0 := by
    intro hprod0
    have hxb : x₂ = b / x₁ := by
      rw [eq_div_iff hx₁]
      linear_combination hprod0
    obtain ⟨hnsT, hPT_sum⟩ := add_origin_coords h2 hb hdisc hns₁ hx₁
    have heqT := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc (b / x₁) (-y₁ * b / x₁ ^ 2)).mp hnsT
    have hy_sq : y₂ ^ 2 = (-y₁ * b / x₁ ^ 2) ^ 2 := by
      rw [hxb] at heq₂
      exact heq₂.trans heqT.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyeq | hyneg
    · refine hQPT ?_
      rw [hPT_sum]
      simp only [Point.some.injEq]
      exact ⟨hxb, hyeq⟩
    · refine hPQT ?_
      have hQ_neg : (Point.some x₂ y₂ hns₂ : E₁.Point) =
          -(Point.some (b / x₁) (-y₁ * b / x₁ ^ 2) hnsT) := by
        rw [Point.neg_some]
        simp only [E₁, twoIsogenyCurve_negY, Point.some.injEq]
        exact ⟨hxb, by linear_combination hyneg⟩
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hQ_neg, ← hPT_sum, neg_add, add_neg_cancel_left, hnegT]
  let ℓ := E₁.slope x₁ x₂ y₁ y₂
  let m := y₁ - ℓ * x₁
  let x₃ := E₁.addX x₁ x₂ ℓ
  let y₃ := E₁.addY x₁ x₂ y₁ ℓ
  have hPQ_eq : (Point.some x₁ y₁ hns₁ : E₁.Point) + Point.some x₂ y₂ hns₂ =
      Point.some x₃ y₃ (E₁.nonsingular_add hns₁ hns₂ (fun h ↦ hx₁₂ h.1)) :=
    Point.add_of_X_ne hx₁₂
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ hPQT <| by
    rw [hPQ_eq]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨hv_sum, hv_sym2, hv_prod⟩ :=
    vieta_twoIsogenyCurve hns₁.1 hns₂.1 (fun h ↦ hx₁₂ h.1)
  change x₁ + x₂ + x₃ = ℓ ^ 2 - a at hv_sum
  change x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = b - 2 * ℓ * m at hv_sym2
  change x₁ * x₂ * x₃ = m ^ 2 at hv_prod
  have hm : m ≠ 0 := by
    intro hm0
    have : x₁ * x₂ * x₃ = 0 := by rw [hv_prod, hm0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ this
  let X₁ := twoIsogenyX a b x₁
  let Y₁ := twoIsogenyY b x₁ y₁
  let X₂ := twoIsogenyX a b x₂
  let Y₂ := twoIsogenyY b x₂ y₂
  have hX₁₂ : X₁ ≠ X₂ := by
    intro hXeq
    have hdiff : X₁ - X₂ = (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) := by
      dsimp [X₁, X₂, twoIsogenyX]
      field_simp [hx₁, hx₂]
      ring
    have h0 : (x₁ - x₂) * (x₁ * x₂ - b) / (x₁ * x₂) = 0 := by rw [← hdiff, hXeq, sub_self]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁₂) hxprod_ne_b) (mul_ne_zero hx₁ hx₂) h0
  let L := (ℓ * m - b) / m
  let M := (m ^ 2 - a * ℓ * m + b * ℓ ^ 2) / m
  have hy₁_line : y₁ = ℓ * x₁ + m := by dsimp [m]; ring
  have hy₂_line : y₂ = ℓ * x₂ + m := by
    dsimp [m, ℓ, E₁]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx₁₂]
    field_simp [sub_ne_zero.mpr hx₁₂]
    ring
  have hy₃_neg_line : -y₃ = ℓ * x₃ + m := by
    dsimp [y₃, m, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.negY, E₁, twoIsogenyCurve]
    change -( -(ℓ * (x₃ - x₁) + y₁) - 0 * x₃ - 0) = ℓ * x₃ + (y₁ - ℓ * x₁)
    ring
  have hns₃ := E₁.nonsingular_add hns₁ hns₂ (fun h ↦ hx₁₂ h.1)
  have heq₃ : (ℓ * x₃ + m) ^ 2 = x₃ ^ 3 + a * x₃ ^ 2 + b * x₃ := by
    rw [← hy₃_neg_line, neg_sq]
    exact (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x₃ y₃).mp hns₃
  have hY₁_line : Y₁ = L * X₁ + M := by
    dsimp [Y₁, L, M]
    conv_lhs => rw [hy₁_line]
    exact collinear_image_line_identity hx₁ hm (hy₁_line ▸ heq₁)
  have hY₂_line : Y₂ = L * X₂ + M := by
    dsimp [Y₂, L, M]
    conv_lhs => rw [hy₂_line]
    exact collinear_image_line_identity hx₂ hm (hy₂_line ▸ heq₂)
  have hY₃_line : twoIsogenyY b x₃ (-y₃) = L * twoIsogenyX a b x₃ + M := by
    dsimp [L, M]
    rw [hy₃_neg_line]
    exact collinear_image_line_identity hx₃ hm heq₃
  have hL_eq : E₂.slope X₁ X₂ Y₁ Y₂ = L := by
    dsimp [E₂]
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX₁₂, hY₁_line, hY₂_line]
    field_simp [sub_ne_zero.mpr hX₁₂]
    ring
  have hX₃_eq : twoIsogenyX a b x₃ = E₂.addX X₁ X₂ L := by
    have hsum_X : X₁ + X₂ + twoIsogenyX a b x₃ = L ^ 2 - (-2 * a) := by
      dsimp [X₁, X₂, twoIsogenyX, L]
      have hsym_div : (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) / (x₁ * x₂ * x₃) = (b - 2 * ℓ * m) / m ^ 2 := by
        rw [hv_sym2, hv_prod]
      have hfrac : b / x₁ + b / x₂ + b / x₃ =
          b * ((x₁ * x₂ + x₁ * x₃ + x₂ * x₃) / (x₁ * x₂ * x₃)) := by
        field_simp [hx₁, hx₂, hx₃]; ring
      calc (x₁ + a + b / x₁) + (x₂ + a + b / x₂) + (x₃ + a + b / x₃)
          = (x₁ + x₂ + x₃) + 3 * a + (b / x₁ + b / x₂ + b / x₃) := by ring
        _ = (ℓ ^ 2 - a) + 3 * a + b * ((b - 2 * ℓ * m) / m ^ 2) := by
              rw [hv_sum, hfrac, hsym_div]
        _ = ((ℓ * m - b) / m) ^ 2 - (-2 * a) := by field_simp [hm]; ring
    change twoIsogenyX a b x₃ = L ^ 2 + 0 * L - (-2 * a) - X₁ - X₂
    linear_combination hsum_X
  have hY₃_eq : twoIsogenyY b x₃ y₃ = E₂.addY X₁ X₂ Y₁ L := by
    have hnegY₃ : twoIsogenyY b x₃ y₃ = -twoIsogenyY b x₃ (-y₃) := by
      dsimp [twoIsogenyY]; ring
    rw [hnegY₃, hY₃_line, hX₃_eq]
    change -(L * E₂.addX X₁ X₂ L + M) =
      -(L * (E₂.addX X₁ X₂ L - X₁) + Y₁) - 0 * E₂.addX X₁ X₂ L - 0
    linear_combination hY₁_line
  rw [hPQ_eq, twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₃ hx₃,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₁ hx₁,
    twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns₂ hx₂, Point.add_of_X_ne hX₁₂]
  simp only [Point.some.injEq]
  rw [hL_eq]
  exact ⟨hX₃_eq, hY₃_eq⟩

/-- **Vélu `2`-Isogeny Additive Group Homomorphism Over Arbitrary Fields of Characteristic `≠ 2`**:
`φ : E_{a, b}(K) →+ E'_{a, b}(K)`. -/
def twoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point →+ (twoIsogenyCodomain K a b).toAffine.Point where
  toFun := twoIsogenyFun h2 hb hdisc
  map_zero' := rfl
  map_add' := twoIsogenyFun_add h2 hb hdisc

/-- The kernel of `twoIsogenyHom` is `{0, (0, 0)}`. -/
theorem mem_ker_twoIsogenyHom_iff {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    P ∈ (twoIsogenyHom h2 hb hdisc).ker ↔ P = 0 ∨ P = twoIsogenyOrigin h2 hb hdisc := by
  constructor
  · intro hker
    change twoIsogenyFun h2 hb hdisc P = 0 at hker
    rcases P with _ | ⟨x, y, hns⟩
    · exact Or.inl rfl
    · by_cases hx : x = 0
      · exact Or.inr (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx)
      · rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx] at hker
        exact nomatch hker
  · rintro (rfl | rfl)
    · exact map_zero _
    · exact twoIsogenyFun_origin h2 hb hdisc

def twoIsogenyHalfChange {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    VariableChange K :=
  ⟨(Units.mk0 (2 : K) h2)⁻¹, 0, 0, 0⟩

theorem twoIsogenyHalfChange_smul {K : Type*} [Field K] {a b : K}
    (h2 : (2 : K) ≠ 0) :
    twoIsogenyHalfChange h2 • twoIsogenyCurve K a b =
      twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b) := by
  ext
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₁]
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₂]; ring
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₃]
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₄]; ring
  · simp [twoIsogenyHalfChange, twoIsogenyCurve, variableChange_a₆]

def affinePointEquivOfEq {K : Type*} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

theorem affinePointEquivOfEq_some {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K}
    (h : W₁ = W₂) {x y : K} (hns : W₁.toAffine.Nonsingular x y) :
    affinePointEquivOfEq h (Point.some x y hns) = Point.some x y (h ▸ hns) := by
  subst h; rfl

/-- **Dual Vélu `2`-Isogeny Additive Group Homomorphism** `φ̂ : E'_{a, b}(K) →+ E_{a, b}(K)`,
defined cleanly as `(X', Y') ↦ (X' / 4, Y' / 8)` composed with `twoIsogenyHom` on `E'_{a, b}`. -/
def dualTwoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).toAffine.Point →+ (twoIsogenyCurve K a b).toAffine.Point :=
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)).toAddMonoidHom.comp
    ((affinePointEquivOfEq (twoIsogenyHalfChange_smul (a := a) (b := b) h2).symm).toAddMonoidHom.comp
      (twoIsogenyHom h2 hdisc hdisc'))

/-- `φ̂(φ(P)) = 2 • P` for all `P ∈ E_{a, b}(K)`. -/
theorem dualTwoIsogenyHom_comp_twoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    dualTwoIsogenyHom h2 hb hdisc (twoIsogenyHom h2 hb hdisc P) = (2 : ℕ) • P := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  rcases P with _ | ⟨x, y, hns⟩
  · change dualTwoIsogenyHom h2 hb hdisc (twoIsogenyHom h2 hb hdisc 0) = (2 : ℕ) • 0
    simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx, two_nsmul,
        twoIsogenyOrigin_add_self]
      have horig0 : twoIsogenyHom h2 hb hdisc (twoIsogenyOrigin h2 hb hdisc) = 0 :=
        twoIsogenyFun_origin h2 hb hdisc
      rw [horig0, map_zero]
    · let E₁ := (twoIsogenyCurve K a b).toAffine
      have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
      by_cases hy : y = 0
      · have h2P0 : (2 : ℕ) • (Point.some x y hns : E₁.Point) = 0 := by
          rw [two_nsmul]
          refine Point.add_of_Y_eq rfl ?_
          rw [twoIsogenyCurve_negY, hy, neg_zero]
        have hX0 : twoIsogenyX a b x = 0 := by
          have hcub : x * (x ^ 2 + a * x + b) = 0 := by
            have h0 : x ^ 3 + a * x ^ 2 + b * x = 0 := by rw [← heq, hy, zero_pow (by decide : 2 ≠ 0)]
            linear_combination h0
          have hquad : x ^ 2 + a * x + b = 0 := (mul_eq_zero.mp hcub).resolve_left hx
          dsimp [twoIsogenyX]
          have hfrac : x + a + b / x = (x ^ 2 + a * x + b) / x := by field_simp [hx]
          rw [hfrac, hquad, zero_div]
        rw [h2P0]
        have hhom_eq : twoIsogenyHom h2 hb hdisc (Point.some x y hns) =
            twoIsogenyOrigin h2 hdisc hdisc' := by
          change twoIsogenyFun h2 hb hdisc (Point.some x y hns) = _
          rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
          exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc hdisc' _ hX0
        rw [hhom_eq]
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have horig2 : twoIsogenyHom h2 hdisc hdisc' (twoIsogenyOrigin h2 hdisc hdisc') = 0 :=
          twoIsogenyFun_origin h2 hdisc hdisc'
        rw [horig2, map_zero, map_zero]
      · have hX_eq : twoIsogenyX a b x = y ^ 2 / x ^ 2 := by
          dsimp [twoIsogenyX]
          field_simp [hx]
          linear_combination -heq
        have hX_ne : twoIsogenyX a b x ≠ 0 := by
          rw [hX_eq]; exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hy_neg : y ≠ E₁.negY x y := by
          rw [twoIsogenyCurve_negY]
          intro h
          have : (2 : K) * y = 0 := by linear_combination h
          exact mul_ne_zero h2 hy this
        rw [two_nsmul, Point.add_self_of_Y_ne hy_neg]
        have hhom_some : twoIsogenyHom h2 hb hdisc (Point.some x y hns) =
            Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq) :=
          twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx
        rw [hhom_some]
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        have hhom2_some : twoIsogenyHom h2 hdisc hdisc'
            (Point.some (twoIsogenyX a b x) (twoIsogenyY b x y)
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq)) =
            Point.some (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
              (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y))
              (twoIsogenyCodomain_nonsingular_of_point h2 hdisc hdisc' hX_ne
                ((twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' _ _).mp
                  (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq))) :=
          twoIsogenyFun_some_of_ne_zero h2 hdisc hdisc'
            (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx heq) hX_ne
        rw [hhom2_some, affinePointEquivOfEq_some]
        change Point.some
          (variableChangeX (twoIsogenyHalfChange h2)
            (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x)))
          (variableChangeY (twoIsogenyHalfChange h2)
            (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
            (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y))) _ = _
        simp only [Point.some.injEq]
        have hslope : E₁.slope x x y y = (3 * x ^ 2 + 2 * a * x + b) / (2 * y) := by
          dsimp [E₁]
          rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
          dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.negY, twoIsogenyCurve]
          congr 1 <;> ring
        have haddX_val : E₁.addX x x (E₁.slope x x y y) = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
          rw [hslope]
          dsimp [E₁, WeierstrassCurve.toAffine, WeierstrassCurve.Affine.addX, twoIsogenyCurve]
          have h4 : (4 : K) ≠ 0 := by
            have : (4 : K) = (2 : K) ^ 2 := by norm_num
            rw [this]; exact pow_ne_zero 2 h2
          have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 (pow_ne_zero 2 hy)
          have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
          field_simp [h2y, h4y2]
          rw [heq]
          ring
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = (2 : K) ^ 2 := by norm_num
          rw [this]; exact pow_ne_zero 2 h2
        have h8 : (8 : K) ≠ 0 := by
          have : (8 : K) = (2 : K) ^ 3 := by norm_num
          rw [this]; exact pow_ne_zero 3 h2
        constructor
        · rw [haddX_val, hX_eq]
          simp only [variableChangeX, twoIsogenyHalfChange, twoIsogenyX,
            Units.val_inv_eq_inv_val, Units.val_mk0]
          calc 2⁻¹ ^ 2 * (y ^ 2 / x ^ 2 + -2 * a + (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2)) + 0
              = ((y ^ 2) ^ 2 - 2 * a * x ^ 2 * y ^ 2 + (a ^ 2 - 4 * b) * x ^ 4) /
                  (4 * x ^ 2 * y ^ 2) := by
                field_simp [h2, h4, hx, hy]
                ring
            _ = (x ^ 2 - b) ^ 2 / (4 * y ^ 2) := by
                have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
                have h4y2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero h4 hy2_ne
                have h4x2y2 : 4 * x ^ 2 * y ^ 2 ≠ 0 :=
                  mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hx)) hy2_ne
                rw [div_eq_div_iff h4x2y2 h4y2, heq]
                ring
        · change variableChangeY (twoIsogenyHalfChange h2)
              (twoIsogenyX (-2 * a) (a ^ 2 - 4 * b) (twoIsogenyX a b x))
              (twoIsogenyY (a ^ 2 - 4 * b) (twoIsogenyX a b x) (twoIsogenyY b x y)) =
            -((E₁.slope x x y y) * (E₁.addX x x (E₁.slope x x y y) - x) + y) -
              0 * E₁.addX x x (E₁.slope x x y y) - 0
          rw [haddX_val, hslope, hX_eq]
          simp only [variableChangeY, twoIsogenyHalfChange, twoIsogenyX, twoIsogenyY,
            Units.val_inv_eq_inv_val, Units.val_mk0]
          calc 2⁻¹ ^ 3 * (y * (1 - b / x ^ 2) * (1 - (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2) ^ 2)) +
                2⁻¹ ^ 2 * 0 * (y ^ 2 / x ^ 2 + -2 * a + (a ^ 2 - 4 * b) / (y ^ 2 / x ^ 2)) +
                0
              = ((x ^ 2 - b) * ((y ^ 2) ^ 2 - (a ^ 2 - 4 * b) * x ^ 4)) /
                  (8 * x ^ 2 * y ^ 3) := by
                field_simp [h2, h8, hx, hy]
                ring
            _ = (-((3 * x ^ 2 + 2 * a * x + b) * ((x ^ 2 - b) ^ 2 - 4 * x * y ^ 2) +
                  8 * (y ^ 2) ^ 2)) / (8 * y ^ 3) := by
                have hy3_ne : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
                have h8y3 : 8 * y ^ 3 ≠ 0 := mul_ne_zero h8 hy3_ne
                have h8x2y3 : 8 * x ^ 2 * y ^ 3 ≠ 0 :=
                  mul_ne_zero (mul_ne_zero h8 (pow_ne_zero 2 hx)) hy3_ne
                rw [div_eq_div_iff h8x2y3 h8y3, heq]
                ring
            _ = -((3 * x ^ 2 + 2 * a * x + b) / (2 * y) * ((x ^ 2 - b) ^ 2 / (4 * y ^ 2) - x) +
                  y) - 0 * ((x ^ 2 - b) ^ 2 / (4 * y ^ 2)) - 0 := by
                field_simp [h2, h4, h8, hy]
                ring

/-- `φ(φ̂(Q)) = 2 • Q` for all `Q ∈ E'_{a, b}(K)`. -/
theorem twoIsogenyHom_comp_dualTwoIsogenyHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (Q : (twoIsogenyCodomain K a b).toAffine.Point) :
    twoIsogenyHom h2 hb hdisc (dualTwoIsogenyHom h2 hb hdisc Q) = (2 : ℕ) • Q := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  have hcomm : ∀ R : (twoIsogenyCodomain K (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point,
      twoIsogenyHom h2 hb hdisc
        (variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
          (affinePointEquivOfEq (twoIsogenyHalfChange_smul h2).symm R)) =
      dualTwoIsogenyHom h2 hdisc hdisc' R := by
    intro R
    have hdisc'' : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) ≠ 0 := by
      have hid : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
          (2 : K) ^ 4 * (a ^ 2 - 4 * b) := by ring
      rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hdisc
    rcases R with _ | ⟨X', Y', hns'⟩
    · change twoIsogenyHom h2 hb hdisc
        (variableChangePointEquiv _ _ (affinePointEquivOfEq _ 0)) =
        dualTwoIsogenyHom h2 hdisc hdisc' 0
      rw [map_zero, map_zero, map_zero, map_zero]
    · by_cases hX' : X' = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc' hdisc'' hns' hX']
        have hrhs0 : dualTwoIsogenyHom h2 hdisc hdisc' (twoIsogenyOrigin h2 hdisc' hdisc'') = 0 := by
          unfold dualTwoIsogenyHom
          simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
          have horig : twoIsogenyHom h2 hdisc' hdisc'' (twoIsogenyOrigin h2 hdisc' hdisc'') = 0 :=
            twoIsogenyFun_origin h2 hdisc' hdisc''
          rw [horig, map_zero, map_zero]
        rw [hrhs0]
        have hvc_some : ∀ {C : VariableChange K} {W : WeierstrassCurve K} {u v : K}
            (hns_uv : (C • W).toAffine.Nonsingular u v),
            variableChangePointEquiv C W (Point.some u v hns_uv) =
              Point.some (variableChangeX C u) (variableChangeY C u v)
                ((variableChange_nonsingular_iff C W u v).mp hns_uv) := fun _ ↦ rfl
        let P₀ : (twoIsogenyCurve K a b).toAffine.Point :=
          variableChangePointEquiv (twoIsogenyHalfChange h2) (twoIsogenyCurve K a b)
            (affinePointEquivOfEq (twoIsogenyHalfChange_smul h2).symm
              (twoIsogenyOrigin h2 hdisc' hdisc''))
        have hP₀ : P₀ = twoIsogenyOrigin h2 hb hdisc := by
          dsimp [P₀, twoIsogenyOrigin]
          rw [affinePointEquivOfEq_some, hvc_some]
          simp [variableChangeX, variableChangeY, twoIsogenyHalfChange]
        change twoIsogenyHom h2 hb hdisc P₀ = 0
        rw [hP₀]
        exact twoIsogenyFun_origin h2 hb hdisc
      · have hvc_some : ∀ {C : VariableChange K} {W : WeierstrassCurve K} {u v : K}
            (hns_uv : (C • W).toAffine.Nonsingular u v),
            variableChangePointEquiv C W (Point.some u v hns_uv) =
              Point.some (variableChangeX C u) (variableChangeY C u v)
                ((variableChange_nonsingular_iff C W u v).mp hns_uv) := fun _ ↦ rfl
        have hx_scaled_ne : variableChangeX (twoIsogenyHalfChange h2) X' ≠ 0 := by
          simp only [variableChangeX, twoIsogenyHalfChange, Units.val_inv_eq_inv_val,
            Units.val_mk0, add_zero]
          exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h2)) hX'
        unfold dualTwoIsogenyHom
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [affinePointEquivOfEq_some, hvc_some]
        have hhom_R : twoIsogenyHom h2 hdisc' hdisc'' (Point.some X' Y' hns') =
            Point.some (twoIsogenyX (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) X')
              (twoIsogenyY ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) X' Y')
              (twoIsogenyCodomain_nonsingular_of_point h2 hdisc' hdisc'' hX'
                ((twoIsogenyCurve_nonsingular_iff h2 hdisc' hdisc'' X' Y').mp hns')) :=
          twoIsogenyFun_some_of_ne_zero h2 hdisc' hdisc'' hns' hX'
        rw [hhom_R, affinePointEquivOfEq_some, hvc_some]
        let hns_sc := (variableChange_nonsingular_iff (twoIsogenyHalfChange h2)
          (twoIsogenyCurve K a b) X' Y').mp ((twoIsogenyHalfChange_smul h2).symm ▸ hns')
        have hhom_L : twoIsogenyHom h2 hb hdisc
            (Point.some (variableChangeX (twoIsogenyHalfChange h2) X')
              (variableChangeY (twoIsogenyHalfChange h2) X' Y') hns_sc) =
            Point.some
              (twoIsogenyX a b (variableChangeX (twoIsogenyHalfChange h2) X'))
              (twoIsogenyY b (variableChangeX (twoIsogenyHalfChange h2) X')
                (variableChangeY (twoIsogenyHalfChange h2) X' Y'))
              (twoIsogenyCodomain_nonsingular_of_point h2 hb hdisc hx_scaled_ne
                ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc _ _).mp hns_sc)) :=
          twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns_sc hx_scaled_ne
        rw [hhom_L]
        simp only [Point.some.injEq, variableChangeX, variableChangeY, twoIsogenyHalfChange,
          Units.val_inv_eq_inv_val, Units.val_mk0, twoIsogenyX, twoIsogenyY]
        constructor
        · field_simp [h2, hX']; ring
        · field_simp [h2, hX']; ring
  unfold dualTwoIsogenyHom
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hcomm (twoIsogenyHom h2 hdisc hdisc' Q)]
  exact dualTwoIsogenyHom_comp_twoIsogenyHom h2 hdisc hdisc' Q

/-- Subgroup `(Kˣ)²` of squares in `Kˣ`. -/
def isogenySquareSubgroup (K : Type*) [Field K] : Subgroup Kˣ where
  carrier := {u : Kˣ | ∃ v : Kˣ, v ^ 2 = u}
  one_mem' := ⟨1, one_pow 2⟩
  mul_mem' := by
    rintro _ _ ⟨v₁, rfl⟩ ⟨v₂, rfl⟩
    exact ⟨v₁ * v₂, mul_pow v₁ v₂ 2⟩
  inv_mem' := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v⁻¹, inv_pow v 2⟩

instance instNormalIsogenySquareSubgroup (K : Type*) [Field K] :
    (isogenySquareSubgroup K).Normal :=
  Subgroup.normal_of_isMulCommutative _

/-- Multiplicative square-class group `Kˣ / (Kˣ)²`. -/
abbrev IsogenySquareClass (K : Type*) [Field K] : Type _ :=
  Kˣ ⧸ isogenySquareSubgroup K

/-- Square class `[x] ∈ Kˣ / (Kˣ)²` of `x ≠ 0`. -/
def isogenySquareClassOf {K : Type*} [Field K] (x : K) (hx : x ≠ 0) : IsogenySquareClass K :=
  QuotientGroup.mk (Units.mk0 x hx)

theorem isogenySquareClass_mul_self {K : Type*} [Field K] (c : IsogenySquareClass K) :
    c * c = 1 := by
  induction c using QuotientGroup.induction_on with
  | H u =>
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact ⟨u, sq u⟩

theorem isogenySquareClassOf_mul {K : Type*} [Field K] {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    isogenySquareClassOf (x * y) (mul_ne_zero hx hy) =
      isogenySquareClassOf x hx * isogenySquareClassOf y hy := by
  dsimp [isogenySquareClassOf]
  rw [← QuotientGroup.mk_mul]
  congr 1
  ext
  rfl

theorem isogenySquareClassOf_sq {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    isogenySquareClassOf (x ^ 2) (pow_ne_zero 2 hx) = 1 := by
  dsimp [isogenySquareClassOf]
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 x hx, by ext; simp [sq]⟩

theorem isogenySquareClassOf_eq_one_iff {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    isogenySquareClassOf x hx = 1 ↔ ∃ u : K, u ^ 2 = x := by
  dsimp [isogenySquareClassOf]
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(v : K), by simpa using congrArg Units.val hv⟩
  · rintro ⟨u, hu⟩
    have hu_ne : u ≠ 0 := fun h0 ↦ hx (by rw [← hu, h0, zero_pow (by decide : 2 ≠ 0)])
    exact ⟨Units.mk0 u hu_ne, Units.ext (by simpa using hu)⟩

theorem isogenySquareClass_mul_comm {K : Type*} [Field K] (c₁ c₂ : IsogenySquareClass K) :
    c₁ * c₂ = c₂ * c₁ := by
  induction c₁ using QuotientGroup.induction_on with
  | H u₁ =>
    induction c₂ using QuotientGroup.induction_on with
    | H u₂ =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm]

private theorem isogenySquareClassOf_eq_mul_of_triple_sq {K : Type*} [Field K]
    {x₁ x₂ x₃ w : K} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (h₃ : x₃ ≠ 0)
    (hsq : x₁ * x₂ * x₃ = w ^ 2) :
    isogenySquareClassOf x₃ h₃ = isogenySquareClassOf x₁ h₁ * isogenySquareClassOf x₂ h₂ := by
  have hw : w ≠ 0 := fun hw0 ↦
    mul_ne_zero (mul_ne_zero h₁ h₂) h₃ (by rw [hsq, hw0, zero_pow (by decide : 2 ≠ 0)])
  have hprod : isogenySquareClassOf x₁ h₁ * isogenySquareClassOf x₂ h₂ *
      isogenySquareClassOf x₃ h₃ = 1 := by
    rw [← isogenySquareClassOf_mul h₁ h₂, ← isogenySquareClassOf_mul (mul_ne_zero h₁ h₂) h₃]
    have heq : isogenySquareClassOf (x₁ * x₂ * x₃) (mul_ne_zero (mul_ne_zero h₁ h₂) h₃) =
        isogenySquareClassOf (w ^ 2) (pow_ne_zero 2 hw) :=
      congrArg QuotientGroup.mk (Units.ext hsq)
    rw [heq, isogenySquareClassOf_sq hw]
  set c₁₂ := isogenySquareClassOf x₁ h₁ * isogenySquareClassOf x₂ h₂
  set c₃ := isogenySquareClassOf x₃ h₃
  calc c₃ = (c₁₂ * c₁₂) * c₃ := by rw [isogenySquareClass_mul_self, one_mul]
    _ = c₁₂ * (c₁₂ * c₃) := mul_assoc c₁₂ c₁₂ c₃
    _ = c₁₂ * 1 := by rw [hprod]
    _ = c₁₂ := mul_one c₁₂

/-- Underlying Kummer map `δ_{a, b} : E_{a, b}(K) → Kˣ / (Kˣ)²` (`0 ↦ 1`, `(0, 0) ↦ [b]`,
`(x, y) ↦ [x]` for `x ≠ 0`). -/
def twoIsogenySelfKummerFun {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    (twoIsogenyCurve K a b).toAffine.Point → IsogenySquareClass K
  | 0 => 1
  | Point.some x _ _ =>
      if hx : x = 0 then isogenySquareClassOf b hb
      else isogenySquareClassOf x hx

@[simp]
theorem twoIsogenySelfKummerFun_zero {K : Type*} [Field K] {a b : K} (hb : b ≠ 0) :
    twoIsogenySelfKummerFun (a := a) hb 0 = 1 := rfl

private theorem twoIsogenySelfKummerFun_neg {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun hb (-P) = twoIsogenySelfKummerFun hb P := by
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenySelfKummerFun hb (-0) = twoIsogenySelfKummerFun hb 0; simp
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx]
      have hnegT : -twoIsogenyOrigin h2 hb hdisc = twoIsogenyOrigin h2 hb hdisc :=
        neg_eq_iff_add_eq_zero.mpr (twoIsogenyOrigin_add_self h2 hb hdisc)
      rw [hnegT]
    · rw [Point.neg_some]
      simp [twoIsogenySelfKummerFun, hx]

private theorem twoIsogenySelfKummerFun_add_origin {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun hb (P + twoIsogenyOrigin h2 hb hdisc) =
      twoIsogenySelfKummerFun hb P * twoIsogenySelfKummerFun hb (twoIsogenyOrigin h2 hb hdisc) := by
  have hT : twoIsogenySelfKummerFun hb (twoIsogenyOrigin h2 hb hdisc) =
      isogenySquareClassOf b hb := by
    simp [twoIsogenyOrigin, twoIsogenySelfKummerFun]
  rcases P with _ | ⟨x, y, hns⟩
  · change twoIsogenySelfKummerFun hb (0 + _) = twoIsogenySelfKummerFun hb 0 * _
    rw [zero_add, twoIsogenySelfKummerFun_zero, one_mul]
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx,
        twoIsogenyOrigin_add_self, isogenySquareClass_mul_self]
      rfl
    · obtain ⟨hns', hsum⟩ := add_origin_coords h2 hb hdisc hns hx
      have hbx : b / x ≠ 0 := div_ne_zero hb hx
      rw [hsum, hT]
      simp only [twoIsogenySelfKummerFun, hx, hbx, ↓reduceDIte]
      refine isogenySquareClassOf_eq_mul_of_triple_sq hx hb hbx (w := b) ?_
      field_simp [hx]

private theorem twoIsogenySelfKummerFun_add {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0)
    (P Q : (twoIsogenyCurve K a b).toAffine.Point) :
    twoIsogenySelfKummerFun hb (P + Q) =
      twoIsogenySelfKummerFun hb P * twoIsogenySelfKummerFun hb Q := by
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add, twoIsogenySelfKummerFun_zero, one_mul]
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [add_zero, twoIsogenySelfKummerFun_zero, mul_one]
  by_cases hPT : P = twoIsogenyOrigin h2 hb hdisc
  · subst hPT
    rw [add_comm, twoIsogenySelfKummerFun_add_origin, isogenySquareClass_mul_comm]
  by_cases hQT : Q = twoIsogenyOrigin h2 hb hdisc
  · subst hQT
    exact twoIsogenySelfKummerFun_add_origin h2 hb hdisc P
  by_cases hPQ0 : P + Q = 0
  · have hQneg : Q = -P := eq_neg_of_add_eq_zero_right hPQ0
    rw [hPQ0, hQneg, twoIsogenySelfKummerFun_neg h2 hb hdisc, isogenySquareClass_mul_self]
    rfl
  by_cases hPQT : P + Q = twoIsogenyOrigin h2 hb hdisc
  · have hQeq : Q = -P + twoIsogenyOrigin h2 hb hdisc := by
      calc Q = -P + (P + Q) := by abel
        _ = -P + twoIsogenyOrigin h2 hb hdisc := by rw [hPQT]
    rw [hPQT, hQeq, twoIsogenySelfKummerFun_add_origin,
      twoIsogenySelfKummerFun_neg h2 hb hdisc, ← mul_assoc, isogenySquareClass_mul_self, one_mul]
  rcases P with _ | ⟨x₁, y₁, hns₁⟩
  · exact (hP0 rfl).elim
  rcases Q with _ | ⟨x₂, y₂, hns₂⟩
  · exact (hQ0 rfl).elim
  have hx₁ : x₁ ≠ 0 := fun h0 ↦ hPT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₁ h0)
  have hx₂ : x₂ ≠ 0 := fun h0 ↦ hQT (twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns₂ h0)
  let E₁ := (twoIsogenyCurve K a b).toAffine
  have hxy : ¬(x₁ = x₂ ∧ y₁ = E₁.negY x₂ y₂) := fun ⟨hx_eq, hy_eq⟩ ↦
    hPQ0 (Point.add_of_Y_eq hx_eq hy_eq)
  let ℓ := E₁.slope x₁ x₂ y₁ y₂
  let x₃ := E₁.addX x₁ x₂ ℓ
  let y₃ := E₁.addY x₁ x₂ y₁ ℓ
  have hPQ_some : (Point.some x₁ y₁ hns₁ : E₁.Point) + Point.some x₂ y₂ hns₂ =
      Point.some x₃ y₃ (E₁.nonsingular_add hns₁ hns₂ hxy) := by
    by_cases hx_eq : x₁ = x₂
    · subst hx_eq
      have hy_ne : y₁ ≠ E₁.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
      have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 rfl hy_ne
      subst hy_eq
      exact Point.add_self_of_Y_ne hy_ne
    · exact Point.add_of_X_ne hx_eq
  have hx₃ : x₃ ≠ 0 := fun hx₃0 ↦ hPQT <| by
    rw [hPQ_some]
    exact twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc _ hx₃0
  obtain ⟨_, _, hv_prod⟩ := vieta_twoIsogenyCurve hns₁.1 hns₂.1 hxy
  rw [hPQ_some]
  simp only [twoIsogenySelfKummerFun, hx₁, hx₂, hx₃, ↓reduceDIte]
  exact isogenySquareClassOf_eq_mul_of_triple_sq hx₁ hx₂ hx₃ hv_prod

/-- **Kummer Connecting Homomorphism `δ_φ : E'_{a, b}(K) →+ Additive (Kˣ / (Kˣ)²)`** for the
Vélu `2`-isogeny `twoIsogenyHom : E_{a, b}(K) →+ E'_{a, b}(K)`. -/
def twoIsogenyKummerHom {K : Type*} [Field K] [DecidableEq K] {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyCodomain K a b).toAffine.Point →+ Additive (IsogenySquareClass K) where
  toFun Q := Additive.ofMul (twoIsogenySelfKummerFun hdisc Q)
  map_zero' := rfl
  map_add' P Q := by
    have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
      have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
      rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
    change Additive.ofMul (twoIsogenySelfKummerFun hdisc (P + Q)) =
      Additive.ofMul (twoIsogenySelfKummerFun hdisc P * twoIsogenySelfKummerFun hdisc Q)
    rw [twoIsogenySelfKummerFun_add h2 hdisc hdisc']

/-- **Exactness of the `2`-Isogeny Kummer Sequence Over Arbitrary Fields `char ≠ 2`**:
`ker(δ_φ) = range(φ)` (`(twoIsogenyKummerHom h2 hb hdisc).ker = (twoIsogenyHom h2 hb hdisc).range`). -/
theorem ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom {K : Type*} [Field K] [DecidableEq K]
    {a b : K}
    (h2 : (2 : K) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    (twoIsogenyKummerHom h2 hb hdisc).ker = (twoIsogenyHom h2 hb hdisc).range := by
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : K) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  ext Q
  simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro hker
    change twoIsogenySelfKummerFun hdisc Q = 1 at hker
    rcases Q with _ | ⟨X, Y, hnsQ⟩
    · exact ⟨0, map_zero _⟩
    · have heqQ := (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hnsQ
      by_cases hX : X = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hdisc hdisc' hnsQ hX] at hker ⊢
        simp only [twoIsogenyOrigin, twoIsogenySelfKummerFun, ↓reduceDIte] at hker
        obtain ⟨w, hw⟩ := (isogenySquareClassOf_eq_one_iff hdisc).mp hker
        let x : K := (-a + w) / 2
        have hx_quad : x ^ 2 + a * x + b = 0 := by
          dsimp [x]; field_simp [h2]; linear_combination hw
        have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0] at hx_quad; simpa using hx_quad)
        have hnsP : (twoIsogenyCurve K a b).toAffine.Nonsingular x 0 :=
          (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x 0).mpr (by
            calc (0 : K) ^ 2 = x * 0 := by ring
              _ = x * (x ^ 2 + a * x + b) := by rw [hx_quad]
              _ = x ^ 3 + a * x ^ 2 + b * x := by ring)
        refine ⟨Point.some x 0 hnsP, ?_⟩
        change twoIsogenyFun h2 hb hdisc (Point.some x 0 hnsP) = twoIsogenyOrigin h2 hdisc hdisc'
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hnsP hx_ne]
        dsimp [twoIsogenyOrigin]
        simp only [Point.some.injEq, twoIsogenyX, twoIsogenyY, zero_mul, and_true]
        field_simp [hx_ne]
        linear_combination hx_quad
      · simp only [twoIsogenySelfKummerFun, hX, ↓reduceDIte] at hker
        obtain ⟨u, hu⟩ := (isogenySquareClassOf_eq_one_iff hX).mp hker
        have hu_ne : u ≠ 0 := fun hu0 ↦ hX (by rw [← hu, hu0, zero_pow (by decide : 2 ≠ 0)])
        let x : K := (u ^ 2 - a + Y / u) / 2
        let y : K := u * x
        have hX_sub : Y ^ 2 = u ^ 2 * ((u ^ 2 - a) ^ 2 - 4 * b) := by
          calc Y ^ 2 = X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X := heqQ
            _ = u ^ 2 * ((u ^ 2 - a) ^ 2 - 4 * b) := by rw [← hu]; ring
        have hx_prod : x * ((u ^ 2 - a - Y / u) / 2) = b := by
          dsimp [x]
          field_simp [h2, hu_ne]
          linear_combination -hX_sub
        have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0, zero_mul] at hx_prod; exact hx_prod.symm)
        have hbx : b / x = (u ^ 2 - a - Y / u) / 2 := by
          rw [div_eq_iff hx_ne]
          linear_combination -hx_prod
        have hX_recover : x + a + b / x = X := by
          rw [hbx, ← hu]
          dsimp [x]
          field_simp [h2]; ring
        have hy_eq : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
          have hu2 : u ^ 2 = x + a + b / x := hX_recover.symm ▸ hu
          dsimp [y]
          calc (u * x) ^ 2 = u ^ 2 * x ^ 2 := by ring
            _ = (x + a + b / x) * x ^ 2 := by rw [hu2]
            _ = x ^ 3 + a * x ^ 2 + b * x := by field_simp [hx_ne]
        have hnsP : (twoIsogenyCurve K a b).toAffine.Nonsingular x y :=
          (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy_eq
        refine ⟨Point.some x y hnsP, ?_⟩
        change twoIsogenyFun h2 hb hdisc (Point.some x y hnsP) = Point.some X Y hnsQ
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hnsP hx_ne]
        simp only [Point.some.injEq, twoIsogenyX, twoIsogenyY]
        refine ⟨hX_recover, ?_⟩
        have h1 : y * (1 - b / x ^ 2) = u * (x - b / x) := by
          dsimp [y]; field_simp [hx_ne]
        rw [h1, hbx]
        dsimp [x]
        field_simp [h2, hu_ne]
        ring
  · rintro ⟨P, rfl⟩
    change twoIsogenySelfKummerFun hdisc (twoIsogenyFun h2 hb hdisc P) = 1
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · by_cases hx : x = 0
      · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2 hb hdisc hns hx, twoIsogenyFun_origin]
        rfl
      · have heq := (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns
        rw [twoIsogenyFun_some_of_ne_zero h2 hb hdisc hns hx]
        by_cases hX0 : twoIsogenyX a b x = 0
        · simp only [twoIsogenySelfKummerFun, hX0, ↓reduceDIte, isogenySquareClassOf_eq_one_iff]
          refine ⟨2 * x + a, ?_⟩
          have hquad : x ^ 2 + a * x + b = 0 := by
            dsimp [twoIsogenyX] at hX0
            have hmul := congrArg (fun z ↦ x * z) hX0
            field_simp [hx] at hmul
            linear_combination hmul
          linear_combination 4 * hquad
        · simp only [twoIsogenySelfKummerFun, hX0, ↓reduceDIte, isogenySquareClassOf_eq_one_iff]
          refine ⟨y / x, ?_⟩
          dsimp [twoIsogenyX]
          field_simp [hx]
          linear_combination heq

end TwoIsogenyOverField

/-! ### Rational Naive-Height Bound and `DualIsogenyPair` Instantiation Over `ℚ` -/

private theorem rat_num_den_coprime (q : ℚ) : IsCoprime q.num (q.den : ℤ) := by
  have h1 : IsCoprime (q.num.natAbs : ℤ) (q.den : ℤ) := q.reduced.isCoprime
  rcases Int.natAbs_eq q.num with h | h
  · rwa [h]
  · rw [h]; exact h1.neg_left

/-- Explicit logarithmic naive-height upper bound
`Point.naiveHeight (twoIsogenyHom ... P) ≤ 2 * Point.naiveHeight P + C` over `ℚ`. -/
theorem naiveHeight_twoIsogenyHom_le {a b : ℚ}
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    ∃ C : ℝ, ∀ P : (twoIsogenyCurve ℚ a b).toAffine.Point,
      Point.naiveHeight (twoIsogenyHom (by norm_num : (2 : ℚ) ≠ 0) hb hdisc P) ≤
        (2 : ℝ) * Point.naiveHeight P + C := by
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  set M_den : ℕ := a.den * b.den
  have hM_pos : 0 < M_den := mul_pos a.den_pos b.den_pos
  set A_int : ℤ := a.num * (b.den : ℤ)
  set B_int : ℤ := b.num * (a.den : ℤ)
  set K₀ : ℕ := M_den + A_int.natAbs + B_int.natAbs + 1
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨Real.log (K₀ : ℝ), fun P ↦ ?_⟩
  have hC_nonneg : 0 ≤ Real.log (K₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hK₀_pos)
  rcases P with _ | ⟨x, y, hns⟩
  · change Point.naiveHeight (twoIsogenyFun h2q hb hdisc 0) ≤
      (2 : ℝ) * Point.naiveHeight (0 : (twoIsogenyCurve ℚ a b).toAffine.Point) + _
    rw [twoIsogenyFun_zero, naiveHeight_zero_point, naiveHeight_zero_point]
    linarith
  · by_cases hx : x = 0
    · rw [twoIsogenyPoint_eq_origin_of_x_eq_zero h2q hb hdisc hns hx]
      have horig0 : twoIsogenyHom h2q hb hdisc (twoIsogenyOrigin h2q hb hdisc) = 0 :=
        twoIsogenyFun_origin h2q hb hdisc
      rw [horig0, naiveHeight_zero_point]
      have hnn := naiveHeight_nonneg_point (twoIsogenyCurve ℚ a b)
        (twoIsogenyOrigin h2q hb hdisc)
      linarith
    · change Point.naiveHeight (twoIsogenyFun h2q hb hdisc (Point.some x y hns)) ≤ _
      rw [twoIsogenyFun_some_of_ne_zero h2q hb hdisc hns hx,
        naiveHeight_some_point, naiveHeight_some_point]
      set H : ℕ := max x.num.natAbs x.den
      have hH_pos : 0 < H := lt_of_lt_of_le x.den_pos (le_max_right _ _)
      have hxn_ne : x.num ≠ 0 := fun h0 ↦ hx (Rat.num_eq_zero.mp h0)
      set N : ℤ := (M_den : ℤ) * x.num ^ 2 + A_int * x.num * (x.den : ℤ) +
        B_int * (x.den : ℤ) ^ 2
      set D : ℤ := (M_den : ℤ) * x.num * (x.den : ℤ)
      have hD_ne : D ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hM_pos.ne') hxn_ne)
          (Nat.cast_ne_zero.mpr x.den_nz)
      set X : ℚ := twoIsogenyX a b x
      have hX_frac : X = (N : ℚ) / (D : ℚ) := by
        have ha : a = (a.num : ℚ) / (a.den : ℚ) := a.num_div_den.symm
        have hb_eq : b = (b.num : ℚ) / (b.den : ℚ) := b.num_div_den.symm
        have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
        have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
        have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
        have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
        have hxn_q : (x.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hxn_ne
        dsimp [X, twoIsogenyX, N, D, M_den, A_int, B_int]
        conv_lhs => rw [ha, hb_eq, hx_eq]
        push_cast
        field_simp [had, hbd, hxd, hxn_q]
      have hcross : X.num * D = N * (X.den : ℤ) := by
        have hD_q : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
        have hXd_q : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
        have hq : (X.num : ℚ) / (X.den : ℚ) = (N : ℚ) / (D : ℚ) :=
          X.num_div_den.trans hX_frac
        exact_mod_cast (div_eq_div_iff hXd_q hD_q).mp hq
      have hXd_dvd : X.den ∣ D.natAbs := by
        have hdvdZ : (X.den : ℤ) ∣ X.num * D := ⟨N, by linarith⟩
        have hdvdD : (X.den : ℤ) ∣ D := (rat_num_den_coprime X).symm.dvd_of_dvd_mul_left hdvdZ
        exact Int.natCast_dvd.mp hdvdD
      have hD_abs_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD_ne
      have hXd_le : X.den ≤ D.natAbs := Nat.le_of_dvd hD_abs_pos hXd_dvd
      have hXn_le : X.num.natAbs ≤ N.natAbs := by
        have habs : X.num.natAbs * D.natAbs = N.natAbs * X.den := by
          have h := congrArg Int.natAbs hcross
          simpa [Int.natAbs_mul] using h
        have hmul_le : X.num.natAbs * X.den ≤ X.num.natAbs * D.natAbs :=
          Nat.mul_le_mul_left _ hXd_le
        rw [habs] at hmul_le
        exact Nat.le_of_mul_le_mul_right hmul_le X.den_pos
      have hD_le : D.natAbs ≤ M_den * H ^ 2 := by
        dsimp [D]
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        calc M_den * x.num.natAbs * x.den
            ≤ M_den * H * H :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M_den (le_max_left _ _)) (le_max_right _ _)
          _ = M_den * H ^ 2 := by ring
      have hN_le : N.natAbs ≤ (M_den + A_int.natAbs + B_int.natAbs) * H ^ 2 := by
        dsimp [N]
        have h1 := Int.natAbs_add_le ((M_den : ℤ) * x.num ^ 2 + A_int * x.num * (x.den : ℤ))
          (B_int * (x.den : ℤ) ^ 2)
        have h2 := Int.natAbs_add_le ((M_den : ℤ) * x.num ^ 2) (A_int * x.num * (x.den : ℤ))
        have ht1 : ((M_den : ℤ) * x.num ^ 2).natAbs ≤ M_den * H ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left M_den (Nat.pow_le_pow_left (le_max_left _ _) 2)
        have ht2 : (A_int * x.num * (x.den : ℤ)).natAbs ≤ A_int.natAbs * H ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_natCast]
          calc A_int.natAbs * x.num.natAbs * x.den
              ≤ A_int.natAbs * H * H :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_right _ _)
            _ = A_int.natAbs * H ^ 2 := by ring
        have ht3 : (B_int * (x.den : ℤ) ^ 2).natAbs ≤ B_int.natAbs * H ^ 2 := by
          simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) 2)
        calc ((M_den : ℤ) * x.num ^ 2 + A_int * x.num * (x.den : ℤ) +
              B_int * (x.den : ℤ) ^ 2).natAbs
            ≤ M_den * H ^ 2 + A_int.natAbs * H ^ 2 + B_int.natAbs * H ^ 2 := by omega
          _ = (M_den + A_int.natAbs + B_int.natAbs) * H ^ 2 := by ring
      have hmax_le : max X.num.natAbs X.den ≤ K₀ * H ^ 2 := by
        refine max_le ?_ ?_
        · refine hXn_le.trans (hN_le.trans (Nat.mul_le_mul_right (H ^ 2) ?_))
          dsimp [K₀]; omega
        · refine hXd_le.trans (hD_le.trans (Nat.mul_le_mul_right (H ^ 2) ?_))
          dsimp [K₀]; omega
      have hHX_pos : 0 < max X.num.natAbs X.den := lt_of_lt_of_le X.den_pos (le_max_right _ _)
      calc Real.log ((max X.num.natAbs X.den : ℕ) : ℝ)
          ≤ Real.log (((K₀ * H ^ 2 : ℕ) : ℝ)) :=
            Real.log_le_log (by exact_mod_cast hHX_pos) (by exact_mod_cast hmax_le)
        _ = Real.log ((H : ℝ) ^ 2 * (K₀ : ℝ)) := by push_cast; ring_nf
        _ = Real.log ((H : ℝ) ^ 2) + Real.log (K₀ : ℝ) :=
            Real.log_mul (pow_ne_zero 2 (by exact_mod_cast hH_pos.ne'))
              (by exact_mod_cast hK₀_pos.ne')
        _ = (2 : ℝ) * Real.log (H : ℝ) + Real.log (K₀ : ℝ) := by
            rw [Real.log_pow]; push_cast; ring

/-- **Rational Vélu `2`-Isogeny `DualIsogenyPair` Over `ℚ`**:
Packages `(twoIsogenyHom, dualTwoIsogenyHom)` as a `DualIsogenyPair` of degree `2` between
`twoIsogenyCurve ℚ a b` and `twoIsogenyCodomain ℚ a b`. -/
def twoIsogenyDualPair {a b : ℚ} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    DualIsogenyPair (twoIsogenyCurve ℚ a b) (twoIsogenyCodomain ℚ a b) 2 where
  deg_pos := by decide
  hom := twoIsogenyHom (by norm_num) hb hdisc
  dual := dualTwoIsogenyHom (by norm_num) hb hdisc
  dual_comp_hom := dualTwoIsogenyHom_comp_twoIsogenyHom (by norm_num) hb hdisc
  hom_comp_dual := twoIsogenyHom_comp_dualTwoIsogenyHom (by norm_num) hb hdisc
  naiveHeight_hom_le := naiveHeight_twoIsogenyHom_le hb hdisc
  naiveHeight_dual_le := by
    have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
      have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
      rw [hid]; exact mul_ne_zero (by norm_num) hb
    obtain ⟨C₁, hC₁⟩ := naiveHeight_twoIsogenyHom_le (a := -2 * a) (b := a ^ 2 - 4 * b) hdisc hdisc'
    refine ⟨C₁ + Real.log 5, fun Q ↦ ?_⟩
    have h5_nonneg : (0 : ℝ) ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    set R := twoIsogenyHom (by norm_num : (2 : ℚ) ≠ 0) hdisc hdisc' Q
    have hR_bound : Point.naiveHeight R ≤ (2 : ℝ) * Point.naiveHeight Q + C₁ := hC₁ Q
    have hscale_bound : Point.naiveHeight (dualTwoIsogenyHom (by norm_num : (2 : ℚ) ≠ 0) hb hdisc Q) ≤
        Point.naiveHeight R + Real.log 5 := by
      unfold dualTwoIsogenyHom
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      change Point.naiveHeight (variableChangePointEquiv _ _ (affinePointEquivOfEq _ R)) ≤ _
      rcases R with _ | ⟨X', Y', hnsR⟩
      · change Point.naiveHeight (variableChangePointEquiv _ _ (affinePointEquivOfEq _ 0)) ≤
          Point.naiveHeight (0 : (twoIsogenyCodomain ℚ (-2 * a) (a ^ 2 - 4 * b)).toAffine.Point) +
            Real.log 5
        rw [map_zero, map_zero, naiveHeight_zero_point, naiveHeight_zero_point]
        linarith
      · rw [affinePointEquivOfEq_some]
        change Point.naiveHeight (Point.some (variableChangeX _ X') (variableChangeY _ X' Y') _) ≤ _
        rw [naiveHeight_some_point, naiveHeight_some_point]
        have hX'_eq : variableChangeX (twoIsogenyHalfChange (K := ℚ) (by norm_num)) X' =
            (X'.num : ℚ) / ((4 * X'.den : ℕ) : ℚ) := by
          simp only [variableChangeX, twoIsogenyHalfChange, Units.val_inv_eq_inv_val,
            Units.val_mk0, add_zero]
          conv_lhs => rw [← X'.num_div_den]
          push_cast
          ring
        set Z : ℚ := variableChangeX (twoIsogenyHalfChange (K := ℚ) (by norm_num)) X'
        have hcross : Z.num * ((4 * X'.den : ℕ) : ℤ) = X'.num * (Z.den : ℤ) := by
          have h4d : ((4 * X'.den : ℕ) : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (mul_pos (by decide) X'.den_pos).ne'
          have hZd : (Z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Z.den_nz
          exact_mod_cast (div_eq_div_iff hZd h4d).mp (Z.num_div_den.trans hX'_eq)
        have hZd_dvd : Z.den ∣ 4 * X'.den := by
          have hdvdZ : (Z.den : ℤ) ∣ Z.num * ((4 * X'.den : ℕ) : ℤ) := ⟨X'.num, by linarith⟩
          exact Int.ofNat_dvd.mp ((rat_num_den_coprime Z).symm.dvd_of_dvd_mul_left hdvdZ)
        have hZd_le : Z.den ≤ 4 * X'.den :=
          Nat.le_of_dvd (mul_pos (by decide) X'.den_pos) hZd_dvd
        have hZn_le : Z.num.natAbs ≤ X'.num.natAbs := by
          have habs : Z.num.natAbs * (4 * X'.den) = X'.num.natAbs * Z.den := by
            have h := congrArg Int.natAbs hcross
            simpa [Int.natAbs_mul] using h
          have hmul_le : Z.num.natAbs * Z.den ≤ Z.num.natAbs * (4 * X'.den) :=
            Nat.mul_le_mul_left _ hZd_le
          rw [habs] at hmul_le
          exact Nat.le_of_mul_le_mul_right hmul_le Z.den_pos
        set HX' : ℕ := max X'.num.natAbs X'.den
        have hHX'_pos : 0 < HX' := lt_of_lt_of_le X'.den_pos (le_max_right _ _)
        have hle1 : X'.num.natAbs ≤ HX' := le_max_left _ _
        have hle2 : X'.den ≤ HX' := le_max_right _ _
        have hmax_le : max Z.num.natAbs Z.den ≤ 5 * HX' := by
          refine max_le ?_ ?_
          · omega
          · omega
        have hHZ_pos : 0 < max Z.num.natAbs Z.den := lt_of_lt_of_le Z.den_pos (le_max_right _ _)
        calc Real.log ((max Z.num.natAbs Z.den : ℕ) : ℝ)
            ≤ Real.log (((5 * HX' : ℕ) : ℝ)) :=
              Real.log_le_log (by exact_mod_cast hHZ_pos) (by exact_mod_cast hmax_le)
          _ = Real.log ((HX' : ℝ) * 5) := by push_cast; ring_nf
          _ = Real.log (HX' : ℝ) + Real.log 5 :=
              Real.log_mul (by exact_mod_cast hHX'_pos.ne') (by norm_num)
    push_cast
    linarith

/-! ## Section 5: Finite-Field Point-Count Equality and Kummer Surjectivity Over Finite Fields -/

section FiniteFieldTwoIsogeny

private def sqRootCount {F : Type*} [Field F] [Fintype F] (z : F) : ℕ :=
  Fintype.card {u : F // u ^ 2 = z}

private def quadCharInt {F : Type*} [Field F] [Fintype F] (z : F) : ℤ :=
  (sqRootCount z : ℤ) - 1

private theorem sqRootCount_zero {F : Type*} [Field F] [Fintype F] :
    sqRootCount (0 : F) = 1 := by
  dsimp [sqRootCount]
  have heq : {u : F // u ^ 2 = 0} ≃ ({0} : Set F) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, sq_eq_zero_iff.mp hu⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, by rw [Set.mem_singleton_iff.mp hu]; ring⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq]
  exact Fintype.card_unique

private theorem sqRootCount_of_sq_ne_zero {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) {s : F} (hs : s ≠ 0) :
    sqRootCount (s ^ 2) = 2 := by
  classical
  dsimp [sqRootCount]
  have hne : s ≠ -s := by
    intro h
    have : (2 : F) * s = 0 := by linear_combination h
    exact mul_ne_zero h2 hs this
  have hset : ∀ u : F, u ∈ ({s, -s} : Finset F) ↔ u ^ 2 = s ^ 2 := by
    intro u
    simp only [Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]
  rw [Fintype.card_of_subtype ({s, -s} : Finset F) hset, Finset.card_pair hne]

private theorem sqRootCount_mul_sq {F : Type*} [Field F] [Fintype F]
    {s : F} (hs : s ≠ 0) (z : F) :
    sqRootCount (s ^ 2 * z) = sqRootCount z := by
  dsimp [sqRootCount]
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u / s, by field_simp [hs]; linear_combination hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨s * v, by linear_combination s ^ 2 * hv⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (div_mul_cancel₀ u hs |> fun h ↦ by
        calc s * (u / s) = (u / s) * s := mul_comm _ _
          _ = u := h)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (mul_div_cancel_left₀ v hs) }

private theorem natCard_isogenySquareClass_of_finite {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) : Nat.card (IsogenySquareClass F) = 2 := by
  classical
  let _ := Fintype.ofFinite Fˣ
  let sqHom : Fˣ →* Fˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := one_pow 2
      map_mul' := fun u v ↦ mul_pow u v 2 }
  have hrange : sqHom.range = isogenySquareSubgroup F := by
    ext u; simp [sqHom, isogenySquareSubgroup]
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hne : (1 : Fˣ) ≠ (-1 : Fˣ) := by
      intro h
      have hv : (1 : F) = -1 := congrArg Units.val h
      exact h2 (by linear_combination hv)
    have hker_set : (sqHom.ker : Set Fˣ) = ({1, -1} : Finset Fˣ) := by
      ext u
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff, sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
      constructor
      · intro hu
        have hval : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu
        rcases sq_eq_one_iff.mp hval with h1 | hm1
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext hm1)
      · rintro (rfl | rfl) <;> ext <;> simp
    have hcard_eq : Nat.card sqHom.ker = Nat.card (({1, -1} : Finset Fˣ) : Set Fˣ) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hker_set x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  have h1 := Subgroup.card_mul_index (isogenySquareSubgroup F)
  unfold Subgroup.index at h1
  have h2_iso : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card Fˣ := by
    have heq := Subgroup.card_mul_index sqHom.ker
    unfold Subgroup.index at heq
    have hq : Nat.card (Fˣ ⧸ sqHom.ker) = Nat.card sqHom.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [hrange, hker_card] at h2_iso
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2_iso.symm)

private theorem quadCharInt_mul {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (u v : F) :
    quadCharInt (u * v) = quadCharInt u * quadCharInt v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [quadCharInt, sqRootCount_zero]
  by_cases hv0 : v = 0
  · subst hv0; simp [quadCharInt, sqRootCount_zero]
  by_cases husq : ∃ s : F, s ^ 2 = u
  · obtain ⟨s, rfl⟩ := husq
    have hs : s ≠ 0 := fun h0 ↦ hu0 (by rw [h0]; ring)
    rw [quadCharInt, sqRootCount_mul_sq hs v, quadCharInt, sqRootCount_of_sq_ne_zero h2 hs]
    norm_num
    rfl
  by_cases hvsq : ∃ t : F, t ^ 2 = v
  · obtain ⟨t, rfl⟩ := hvsq
    have ht : t ≠ 0 := fun h0 ↦ hv0 (by rw [h0]; ring)
    rw [mul_comm u (t ^ 2)]
    unfold quadCharInt
    rw [sqRootCount_mul_sq ht u, sqRootCount_of_sq_ne_zero h2 ht]
    norm_num
  have hnu : sqRootCount u = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨s, hs⟩ ↦ husq ⟨s, hs⟩⟩
  have hnv : sqRootCount v = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨t, ht⟩ ↦ hvsq ⟨t, ht⟩⟩
  have huv_sq : ∃ r : F, r ^ 2 = u * v := by
    have hcard2 : Nat.card (IsogenySquareClass F) = 2 := natCard_isogenySquareClass_of_finite h2
    let _ : Fintype (IsogenySquareClass F) := Fintype.ofFinite _
    have hfcard2 : Fintype.card (IsogenySquareClass F) = 2 := by
      rwa [← Nat.card_eq_fintype_card]
    let cu := isogenySquareClassOf u hu0
    let cv := isogenySquareClassOf v hv0
    have hcu_ne1 : cu ≠ 1 := fun h1 ↦ husq ((isogenySquareClassOf_eq_one_iff hu0).mp h1)
    have hcv_ne1 : cv ≠ 1 := fun h1 ↦ hvsq ((isogenySquareClassOf_eq_one_iff hv0).mp h1)
    have hcu_eq_cv : cu = cv := by
      by_contra hne
      have hcard3 : ({1, cu, cv} : Finset (IsogenySquareClass F)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hcu_ne1.symm, hcv_ne1.symm]
      have hle2 : ({1, cu, cv} : Finset (IsogenySquareClass F)).card ≤ 2 :=
        (Finset.card_le_univ _).trans hfcard2.le
      omega
    have hprod1 : isogenySquareClassOf (u * v) (mul_ne_zero hu0 hv0) = 1 := by
      rw [isogenySquareClassOf_mul]
      change cu * cv = 1
      rw [← hcu_eq_cv, isogenySquareClass_mul_self]
    exact (isogenySquareClassOf_eq_one_iff (mul_ne_zero hu0 hv0)).mp hprod1
  obtain ⟨r, hr⟩ := huv_sq
  have hr_ne : r ≠ 0 := fun h0 ↦ mul_ne_zero hu0 hv0 (by rw [← hr, h0]; ring)
  rw [← hr, quadCharInt, sqRootCount_of_sq_ne_zero h2 hr_ne, quadCharInt, hnu, quadCharInt, hnv]
  norm_num

private theorem sum_sqRootCount_eq_card {F : Type*} [Field F] [Fintype F] :
    ∑ z : F, sqRootCount z = Fintype.card F := by
  classical
  have hbij : (Σ z : F, {u : F // u ^ 2 = z}) ≃ F :=
    { toFun := fun ⟨_, u, _⟩ ↦ u
      invFun := fun u ↦ ⟨u ^ 2, u, rfl⟩
      left_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  simpa [sqRootCount, Fintype.card_sigma] using Fintype.card_congr hbij

private theorem sum_quadCharInt_eq_zero {F : Type*} [Field F] [Fintype F] :
    ∑ z : F, quadCharInt z = 0 := by
  dsimp [quadCharInt]
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_sqRootCount_eq_card]
  simp

private theorem card_twoIsogenyCurve_point_eq_sum {F : Type*} [Field F] [Fintype F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (twoIsogenyCurve F a b).toAffine.Point =
      1 + ∑ x : F, sqRootCount (x ^ 3 + a * x ^ 2 + b * x) := by
  classical
  let E := (twoIsogenyCurve F a b).toAffine
  let Carrier := Unit ⊕ (Σ x : F, {y : F // y ^ 2 = x ^ 3 + a * x ^ 2 + b * x})
  have hequiv : E.Point ≃ Carrier :=
    { toFun := fun P ↦ match P with
        | 0 => Sum.inl ()
        | Point.some x y hns =>
            Sum.inr ⟨x, y, (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns⟩
      invFun := fun c ↦ match c with
        | Sum.inl () => 0
        | Sum.inr ⟨x, y, hy⟩ =>
            Point.some x y ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy)
      left_inv := fun P ↦ by rcases P with _ | ⟨x, y, hns⟩ <;> rfl
      right_inv := fun c ↦ by rcases c with ⟨⟨⟩⟩ | ⟨x, y, hy⟩ <;> rfl }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unique, Fintype.card_sigma]
  rfl

/-- **Finite-Field Point-Count Equality Across Vélu `2`-Isogenies**:
Over every finite field `F` (`[Field F] [Finite F]`) with `(2 : F) ≠ 0`, `b ≠ 0`, and
`a ^ 2 - 4 * b ≠ 0`, the `2`-isogenous elliptic curves `twoIsogenyCodomain F a b` and
`twoIsogenyCurve F a b` have the exact same number of `F`-rational points:
`Nat.card (twoIsogenyCodomain F a b).toAffine.Point =
  Nat.card (twoIsogenyCurve F a b).toAffine.Point`. -/
theorem card_twoIsogenyCodomain_point_eq {F : Type*} [Field F] [Finite F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (twoIsogenyCodomain F a b).toAffine.Point =
      Nat.card (twoIsogenyCurve F a b).toAffine.Point := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : F) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  have hc₁ := card_twoIsogenyCurve_point_eq_sum h2 hb hdisc
  have hc₂ := card_twoIsogenyCurve_point_eq_sum h2 hdisc hdisc'
  let f : {x : F // x ≠ 0} → F := fun x ↦ twoIsogenyX a b x.1
  let Q₂ : F → F := fun X ↦ X ^ 2 + (-2 * a) * X + (a ^ 2 - 4 * b)
  have hfiber_card : ∀ X : F,
      Fintype.card {x : {x : F // x ≠ 0} // f x = X} = sqRootCount (Q₂ X) := by
    intro X
    dsimp [sqRootCount]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨x, hx⟩, hfx⟩ ↦
          ⟨2 * x + (a - X), by
            have hquad : x ^ 2 + (a - X) * x + b = 0 := by
              dsimp [f, twoIsogenyX] at hfx
              have hm := congrArg (fun z ↦ x * z) (sub_eq_zero.mpr hfx)
              field_simp [hx] at hm
              linear_combination hm
            dsimp [Q₂]
            linear_combination 4 * hquad⟩
        invFun := fun ⟨w, hw⟩ ↦
          let x : F := (w - (a - X)) / 2
          have hquad : x ^ 2 + (a - X) * x + b = 0 := by
            dsimp [x]; field_simp [h2]; dsimp [Q₂] at hw; linear_combination hw
          have hx_ne : x ≠ 0 := fun hx0 ↦ hb (by rw [hx0] at hquad; simpa using hquad)
          ⟨⟨x, hx_ne⟩, by
            dsimp [f, twoIsogenyX]
            rw [← sub_eq_zero]
            field_simp [hx_ne]
            linear_combination hquad⟩
        left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          dsimp
          field_simp [h2]; ring
        right_inv := fun ⟨w, _⟩ ↦ by
          apply Subtype.ext
          dsimp
          field_simp [h2]; ring }
  have hsum_Q₂ : ∑ X : F, (sqRootCount (Q₂ X) : ℤ) = (Fintype.card F : ℤ) - 1 := by
    have hpart : ∑ X : F, Fintype.card {x : {x : F // x ≠ 0} // f x = X} =
        Fintype.card {x : F // x ≠ 0} := by
      have hbij : (Σ X : F, {x : {x : F // x ≠ 0} // f x = X}) ≃ {x : F // x ≠ 0} :=
        { toFun := fun ⟨_, x, _⟩ ↦ x
          invFun := fun x ↦ ⟨f x, x, rfl⟩
          left_inv := fun ⟨_, _, h⟩ ↦ by subst h; rfl
          right_inv := fun _ ↦ rfl }
      simpa [Fintype.card_sigma] using Fintype.card_congr hbij
    have hcard_nz : Fintype.card {x : F // x ≠ 0} + 1 = Fintype.card F := by
      have hopt : Option {x : F // x ≠ 0} ≃ F :=
        { toFun := fun o ↦ match o with | none => 0 | some x => x.1
          invFun := fun x ↦ if hx : x = 0 then none else some ⟨x, hx⟩
          left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2]
          right_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx] }
      simpa [Fintype.card_option] using Fintype.card_congr hopt
    have hnat : ∑ X : F, sqRootCount (Q₂ X) = Fintype.card {x : F // x ≠ 0} := by
      rw [← hpart]
      exact Finset.sum_congr rfl fun X _ ↦ (hfiber_card X).symm
    have hZ := congrArg (Nat.cast (R := ℤ)) hnat
    rw [Nat.cast_sum] at hZ
    have hcardZ := congrArg (Nat.cast (R := ℤ)) hcard_nz
    push_cast at hcardZ
    linarith
  have hsum_chi_Q₂ : ∑ X : F, quadCharInt (Q₂ X) = -1 := by
    dsimp [quadCharInt]
    rw [Finset.sum_sub_distrib, hsum_Q₂]
    simp
  have hE₁_Z : (Nat.card (twoIsogenyCurve F a b).toAffine.Point : ℤ) =
      2 + ∑ x : {x : F // x ≠ 0}, (sqRootCount (f x) : ℤ) := by
    rw [hc₁]
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0_term : (sqRootCount ((0 : F) ^ 3 + a * 0 ^ 2 + b * 0) : ℤ) = 1 := by
      simp [sqRootCount_zero]
    have hnz_sum : ∑ x ∈ Finset.univ.erase (0 : F),
        (sqRootCount (x ^ 3 + a * x ^ 2 + b * x) : ℤ) =
        ∑ x : {x : F // x ≠ 0}, (sqRootCount (f x) : ℤ) := by
      symm
      refine Finset.sum_bij (fun (x : {x : F // x ≠ 0}) _ ↦ x.1)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨x, hx⟩ _ ↦ ?_)
      have hfac : x ^ 3 + a * x ^ 2 + b * x = x ^ 2 * twoIsogenyX a b x := by
        dsimp [twoIsogenyX]; field_simp [hx]
      dsimp [f]
      rw [hfac, sqRootCount_mul_sq hx]
    rw [h0_term, hnz_sum]
    ring
  have hfiber_sum : ∑ x : {x : F // x ≠ 0}, (sqRootCount (f x) : ℤ) =
      ∑ X : F, (sqRootCount X : ℤ) * (sqRootCount (Q₂ X) : ℤ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    have hconst : ∑ x ∈ Finset.univ.filter (fun x : {x : F // x ≠ 0} ↦ f x = X),
        (sqRootCount (f x) : ℤ) =
        ∑ x ∈ Finset.univ.filter (fun x : {x : F // x ≠ 0} ↦ f x = X),
          (sqRootCount X : ℤ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [← hfiber_card X, Fintype.card_of_subtype (Finset.univ.filter fun x ↦ f x = X)
      (fun x ↦ by simp)]
  have hprod_expand : ∑ X : F, (sqRootCount X : ℤ) * (sqRootCount (Q₂ X) : ℤ) =
      (Fintype.card F : ℤ) - 1 + ∑ X : F, quadCharInt (X * Q₂ X) := by
    have hterm : ∀ X : F, (sqRootCount X : ℤ) * (sqRootCount (Q₂ X) : ℤ) =
        1 + quadCharInt X + quadCharInt (Q₂ X) + quadCharInt (X * Q₂ X) := by
      intro X
      have hm := quadCharInt_mul h2 X (Q₂ X)
      have h1 : (sqRootCount X : ℤ) = 1 + quadCharInt X := by dsimp [quadCharInt]; ring
      have h2' : (sqRootCount (Q₂ X) : ℤ) = 1 + quadCharInt (Q₂ X) := by dsimp [quadCharInt]; ring
      rw [h1, h2', hm]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [sum_quadCharInt_eq_zero, hsum_chi_Q₂]
    simp
    ring
  have hE₂_Z : (Nat.card (twoIsogenyCodomain F a b).toAffine.Point : ℤ) =
      1 + (Fintype.card F : ℤ) + ∑ X : F, quadCharInt (X * Q₂ X) := by
    rw [hc₂]
    push_cast
    have hterm2 : ∀ X : F,
        (sqRootCount (X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X) : ℤ) =
          1 + quadCharInt (X * Q₂ X) := by
      intro X
      have hfac : X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X = X * Q₂ X := by
        dsimp [Q₂]; ring
      rw [hfac]
      dsimp [quadCharInt]; ring
    simp_rw [hterm2, Finset.sum_add_distrib]
    simp
    ring
  have hZ_eq : (Nat.card (twoIsogenyCodomain F a b).toAffine.Point : ℤ) =
      (Nat.card (twoIsogenyCurve F a b).toAffine.Point : ℤ) := by
    rw [hE₁_Z, hfiber_sum, hprod_expand, hE₂_Z]
    ring
  exact Int.ofNat.inj hZ_eq

/-- Over every finite field `F` (`[Field F] [Finite F]`) with `(2 : F) ≠ 0`, `b ≠ 0`, and
`a ^ 2 - 4 * b ≠ 0`, the `2`-isogeny Kummer connecting homomorphism
`twoIsogenyKummerHom h2 hb hdisc` is surjective onto `Additive (Fˣ / (Fˣ)²)`. -/
theorem twoIsogenyKummerHom_surjective_of_finite {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {a b : F} (h2 : (2 : F) ≠ 0) (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Function.Surjective (twoIsogenyKummerHom h2 hb hdisc) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hfinE₁ : Finite (twoIsogenyCurve F a b).toAffine.Point := by
    let Carrier := Unit ⊕ (Σ x : F, {y : F // y ^ 2 = x ^ 3 + a * x ^ 2 + b * x})
    refine Finite.of_equiv Carrier
      { toFun := fun c ↦ match c with
          | Sum.inl () => 0
          | Sum.inr ⟨x, y, hy⟩ =>
              Point.some x y ((twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mpr hy)
        invFun := fun P ↦ match P with
          | 0 => Sum.inl ()
          | Point.some x y hns =>
              Sum.inr ⟨x, y, (twoIsogenyCurve_nonsingular_iff h2 hb hdisc x y).mp hns⟩
        left_inv := fun c ↦ by rcases c with ⟨⟨⟩⟩ | ⟨x, y, hy⟩ <;> rfl
        right_inv := fun P ↦ by rcases P with _ | ⟨x, y, hns⟩ <;> rfl }
  have hdisc' : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
    have hid : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = (2 : F) ^ 4 * b := by ring
    rw [hid]; exact mul_ne_zero (pow_ne_zero 4 h2) hb
  have hfinE₂ : Finite (twoIsogenyCodomain F a b).toAffine.Point := by
    let Carrier := Unit ⊕ (Σ X : F, {Y : F // Y ^ 2 = X ^ 3 + (-2 * a) * X ^ 2 + (a ^ 2 - 4 * b) * X})
    refine Finite.of_equiv Carrier
      { toFun := fun c ↦ match c with
          | Sum.inl () => 0
          | Sum.inr ⟨X, Y, hY⟩ =>
              Point.some X Y ((twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mpr hY)
        invFun := fun Q ↦ match Q with
          | 0 => Sum.inl ()
          | Point.some X Y hns =>
              Sum.inr ⟨X, Y, (twoIsogenyCurve_nonsingular_iff h2 hdisc hdisc' X Y).mp hns⟩
        left_inv := fun c ↦ by rcases c with ⟨⟨⟩⟩ | ⟨X, Y, hY⟩ <;> rfl
        right_inv := fun Q ↦ by rcases Q with _ | ⟨X, Y, hns⟩ <;> rfl }
  let φ := twoIsogenyHom h2 hb hdisc
  let δ := twoIsogenyKummerHom h2 hb hdisc
  have hker_φ : Nat.card φ.ker = 2 := by
    have hne : (0 : (twoIsogenyCurve F a b).toAffine.Point) ≠ twoIsogenyOrigin h2 hb hdisc := by
      dsimp [twoIsogenyOrigin]; exact fun h ↦ nomatch h
    let S : Finset (twoIsogenyCurve F a b).toAffine.Point := {0, twoIsogenyOrigin h2 hb hdisc}
    have hset : (φ.ker : Set (twoIsogenyCurve F a b).toAffine.Point) =
        (↑S : Set (twoIsogenyCurve F a b).toAffine.Point) := by
      ext P
      simp [S, φ, mem_ker_twoIsogenyHom_iff h2 hb hdisc]
    have hcard_eq : Nat.card φ.ker =
        Nat.card (↑S : Set (twoIsogenyCurve F a b).toAffine.Point) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp hset x)
    rw [hcard_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair hne]
  have hφ_iso : Nat.card φ.range * Nat.card φ.ker =
      Nat.card (twoIsogenyCurve F a b).toAffine.Point := by
    have heq := AddSubgroup.card_mul_index φ.ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (_ ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  have hδ_iso : Nat.card δ.range * Nat.card δ.ker =
      Nat.card (twoIsogenyCodomain F a b).toAffine.Point := by
    have heq := AddSubgroup.card_mul_index δ.ker
    unfold AddSubgroup.index at heq
    have hq : Nat.card (_ ⧸ δ.ker) = Nat.card δ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv
    rw [hq, mul_comm] at heq
    exact heq
  rw [ker_twoIsogenyKummerHom_eq_range_twoIsogenyHom h2 hb hdisc,
    card_twoIsogenyCodomain_point_eq h2 hb hdisc, ← hφ_iso, hker_φ] at hδ_iso
  have hrange_card : Nat.card δ.range = 2 := by
    have hpos : 0 < Nat.card φ.range := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hpos
    linarith
  have hcod_card : Nat.card (Additive (IsogenySquareClass F)) = 2 := by
    rw [Nat.card_congr Additive.toMul]
    exact natCard_isogenySquareClass_of_finite h2
  have htop : δ.range = ⊤ :=
    AddSubgroup.eq_top_of_card_eq _ (hrange_card.trans hcod_card.symm)
  intro c
  have hmem : c ∈ δ.range := by rw [htop]; trivial
  exact hmem

end FiniteFieldTwoIsogeny

section DVRTwoIsogenyLocalEulerFactor

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WithZero

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [Finite (IsLocalRing.ResidueField R)] in
private theorem minimal_good_reduction_and_card_of_residue_delta_ne_zero
    (I : WeierstrassCurve R)
    (hΔ_res : IsLocalRing.residue R I.Δ ≠ 0) :
    ((I.baseChange K).minimal R).HasGoodReduction R ∧
      Nat.card (((I.baseChange K).minimal R).reduction R).toAffine.Point =
        Nat.card (I.map (IsLocalRing.residue R)).toAffine.Point := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let W : WeierstrassCurve K := I.baseChange K
  have hIntW : WeierstrassCurve.IsIntegral R W := ⟨⟨I, rfl⟩⟩
  have hΔ_not_mem : I.Δ ∉ (IsDiscreteValuationRing.maximalIdeal R).asIdeal := by
    change I.Δ ∉ IsLocalRing.maximalIdeal R
    intro hmem
    exact hΔ_res (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hv_WΔ : v W.Δ = 1 := by
    have hmapΔ : W.Δ = algebraMap R K I.Δ := by
      dsimp [W]; exact WeierstrassCurve.map_Δ I (algebraMap R K)
    rw [hmapΔ]
    have hle : v (algebraMap R K I.Δ) ≤ 1 :=
      IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ I.Δ
    have hnot_lt : ¬ v (algebraMap R K I.Δ) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact hΔ_not_mem
    exact le_antisymm hle (not_lt.mp hnot_lt)
  let M := W.minimal R
  let C : VariableChange K := (W.exists_isMinimal R).choose
  have hM_eq : C • W = M := rfl
  have hIntM : WeierstrassCurve.IsIntegral R M := inferInstance
  have hMinM : WeierstrassCurve.IsMinimal R M := inferInstance
  have hv_MΔ_le : v M.Δ ≤ 1 := by
    obtain ⟨d, hd⟩ := WeierstrassCurve.Δ_integral_of_isIntegral R M
    rw [← hd]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ d
  have hv_W_le_M : valuation_Δ_aux R ((1 : VariableChange K) • M) ≥
      valuation_Δ_aux R (C⁻¹ • M) := by
    have hCinv : C⁻¹ • M = W := by rw [← hM_eq, inv_smul_smul]
    have hIntInv : WeierstrassCurve.IsIntegral R (C⁻¹ • M) := hCinv.symm ▸ hIntW
    by_contra hnot
    have hlt : valuation_Δ_aux R ((1 : VariableChange K) • M) < valuation_Δ_aux R (C⁻¹ • M) :=
      lt_of_not_ge hnot
    exact hlt.ne (le_antisymm hlt.le (hMinM.val_Δ_maximal.2 hIntInv hlt.le))
  rw [one_smul, show C⁻¹ • M = W by rw [← hM_eq, inv_smul_smul]] at hv_W_le_M
  have hv_MΔ_ge : v W.Δ ≤ v M.Δ := by
    have hval_le : (valuation_Δ_aux R W).1 ≤ (valuation_Δ_aux R M).1 := hv_W_le_M
    rwa [valuation_Δ_aux_eq_of_isIntegral R W, valuation_Δ_aux_eq_of_isIntegral R M] at hval_le
  have hv_MΔ : v M.Δ = 1 := le_antisymm hv_MΔ_le (hv_WΔ ▸ hv_MΔ_ge)
  have hgood : M.HasGoodReduction R :=
    (WeierstrassCurve.hasGoodReduction_iff (R := R) (W := M)).mpr ⟨inferInstance, hv_MΔ⟩
  have hval_u12 : (v (C.u : K))⁻¹ ^ 12 = 1 := by
    have hΔ_rel : M.Δ = (↑C.u⁻¹ : K) ^ 12 * W.Δ := by rw [← hM_eq, variableChange_Δ]
    have hv_eq := hv_MΔ
    rw [hΔ_rel, Valuation.map_mul, Valuation.map_pow, Units.val_inv_eq_inv_val,
      map_inv₀, hv_WΔ, mul_one] at hv_eq
    exact hv_eq
  have hval_u_ne0 : v (C.u : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr C.u.ne_zero
  have hval_u_eq1 : v (C.u : K) = 1 := by
    rcases lt_trichotomy (v (C.u : K)) 1 with hlt | heq | hgt
    · have hgt_inv : (1 : ℤᵐ⁰) < (v (C.u : K))⁻¹ :=
        one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hval_u_ne0, hlt⟩
      exact absurd hval_u12 (one_lt_pow' hgt_inv (by decide : 12 ≠ 0)).ne'
    · exact heq
    · have hlt_inv : (v (C.u : K))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      have hpow_lt : (v (C.u : K))⁻¹ ^ 12 < 1 ^ 12 :=
        pow_lt_pow_left₀ hlt_inv zero_le (by decide : 12 ≠ 0)
      rw [one_pow] at hpow_lt
      exact absurd hval_u12 hpow_lt.ne
  obtain ⟨u₀, hu₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hval_u_eq1.le
  have hinv1 : v (↑C.u⁻¹ : K) ≤ 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hval_u_eq1, inv_one]
  obtain ⟨v₀, hv₀⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hinv1
  have huv : u₀ * v₀ = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, hu₀, hv₀, Units.mul_inv]
  let u_unit : Rˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  obtain ⟨CR, hCR⟩ :=
    WeierstrassCurve.variableChange_integral_of_u_integral hM_eq (u := u_unit) hu₀
  have hIM : CR • I = M.integralModel R := by
    have hinj := IsFractionRing.injective R K
    have heq_map : (CR • I).baseChange K = (M.integralModel R).baseChange K := by
      calc (CR • I).baseChange K
          = (CR.map (algebraMap R K)) • (I.map (algebraMap R K)) :=
              (WeierstrassCurve.map_variableChange I CR (algebraMap R K)).symm
        _ = CR.baseChange K • W := rfl
        _ = M := by rw [hCR, hM_eq]
        _ = (M.integralModel R).baseChange K := (baseChange_integralModel_eq R M).symm
    ext <;> apply hinj
    · exact congrArg WeierstrassCurve.a₁ heq_map
    · exact congrArg WeierstrassCurve.a₂ heq_map
    · exact congrArg WeierstrassCurve.a₃ heq_map
    · exact congrArg WeierstrassCurve.a₄ heq_map
    · exact congrArg WeierstrassCurve.a₆ heq_map
  have hred : (CR.map (IsLocalRing.residue R)) • (I.map (IsLocalRing.residue R)) =
      M.reduction R := by
    dsimp [WeierstrassCurve.reduction]
    rw [WeierstrassCurve.map_variableChange I CR (IsLocalRing.residue R), hIM]
  refine ⟨hgood, ?_⟩
  rw [← hred]
  exact Nat.card_congr
    (variableChangePointEquiv (CR.map (IsLocalRing.residue R))
      (I.map (IsLocalRing.residue R))).toEquiv

/-- **Local Hasse–Weil Euler Polynomial Invariance Across Vélu `2`-Isogenies at Good Odd Primes**:
Over any discrete valuation ring `R` with finite residue field `F = ResidueField R` of
characteristic `≠ 2`, if `a₀, b₀ ∈ R` satisfy `b̄₀ ≠ 0` and `ā₀² - 4 b̄₀ ≠ 0` in `F`, then
`twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)` and
`twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)` have identical minimal local Hasse–Weil
polynomials and Euler factors over `R`. -/
theorem localPolynomial_twoIsogeny_eq_of_good_odd {a₀ b₀ : R}
    (h2 : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (hb : IsLocalRing.residue R b₀ ≠ 0)
    (hdisc : (IsLocalRing.residue R a₀) ^ 2 - 4 * IsLocalRing.residue R b₀ ≠ 0) :
    (twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R =
      (twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀)).localPolynomial R := by
  let I₁ : WeierstrassCurve R := twoIsogenyCurve R a₀ b₀
  let I₂ : WeierstrassCurve R := twoIsogenyCodomain R a₀ b₀
  have h16 : (16 : IsLocalRing.ResidueField R) ≠ 0 := by
    have : (16 : IsLocalRing.ResidueField R) = (2 : IsLocalRing.ResidueField R) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ₁_res : IsLocalRing.residue R I₁.Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    simp only [map_mul, map_pow, map_sub, map_ofNat]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hb)) hdisc
  have hΔ₂_res : IsLocalRing.residue R I₂.Δ ≠ 0 := by
    rw [twoIsogenyCurve_delta]
    simp only [map_mul, map_pow, map_sub, map_neg, map_ofNat]
    have hid : (-2 * IsLocalRing.residue R a₀) ^ 2 -
        4 * ((IsLocalRing.residue R a₀) ^ 2 - 4 * IsLocalRing.residue R b₀) =
        16 * IsLocalRing.residue R b₀ := by ring
    rw [hid]
    exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hdisc)) (mul_ne_zero h16 hb)
  obtain ⟨hgood₁, hcard₁⟩ :=
    minimal_good_reduction_and_card_of_residue_delta_ne_zero R (K := K) I₁ hΔ₁_res
  obtain ⟨hgood₂, hcard₂⟩ :=
    minimal_good_reduction_and_card_of_residue_delta_ne_zero R (K := K) I₂ hΔ₂_res
  have hW₁ : I₁.baseChange K = twoIsogenyCurve K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₁, WeierstrassCurve.baseChange, twoIsogenyCurve]
  have hW₂ : I₂.baseChange K = twoIsogenyCodomain K (algebraMap R K a₀) (algebraMap R K b₀) := by
    ext <;> simp [I₂, WeierstrassCurve.baseChange, twoIsogenyCurve, map_ofNat]
  have hred₁ : I₁.map (IsLocalRing.residue R) =
      twoIsogenyCurve (IsLocalRing.ResidueField R)
        (IsLocalRing.residue R a₀) (IsLocalRing.residue R b₀) := by
    ext <;> simp [I₁, twoIsogenyCurve]
  have hred₂ : I₂.map (IsLocalRing.residue R) =
      twoIsogenyCodomain (IsLocalRing.ResidueField R)
        (IsLocalRing.residue R a₀) (IsLocalRing.residue R b₀) := by
    ext <;> simp [I₂, twoIsogenyCurve, map_ofNat]
  rw [← hW₁, ← hW₂]
  unfold WeierstrassCurve.localPolynomial
  simp only [hgood₂, hgood₁, ↓reduceIte, hcard₂, hcard₁, hred₂, hred₁,
    card_twoIsogenyCodomain_point_eq h2 hb hdisc]

end DVRTwoIsogenyLocalEulerFactor

end TruthMines.StrongBsdAndTamagawa

end
