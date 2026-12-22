module

public import TruthMines.SelfDualConverseSharpness.LocalField
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Tate Local Harmonic Analysis, Functional Equation, and Positive-Depth Gauss Sums

For a finite extension `M / ℚ_p` inside `Qpbar p` equipped with a level-one additive character
`ψ : AddChar M ℂ`, we construct from first principles:

1. Finite quotients `IdealQuot M a b` (`𝒫_M^a / 𝒫_M^b` for `a ≤ b`) of cardinality `q_M^{b - a}`,
   where `q_M = Nat.card (res M)`.
2. The Bruhat-Schwartz space `IsBruhatSchwartz M` (`C_c^∞(M, ℂ)`), the self-dual additive Haar
   integral `haarIntegral M` (`vol(𝒪_M) = q_M^{1/2}`, `vol(𝒫_M^1) = q_M^{-1/2}`), the Fourier
   transform `fourierTransform M ψ`, and the Fourier inversion theorem
   `fourierTransform M ψ (fourierTransform M ψ Φ) z = Φ (-z)`.
3. Smooth multiplicative quasi-characters `SmoothChar M`, Tate local zeta integrals
   `tateZeta M X Φ θ` (`X = q_M^{-s}`), and for ramified smooth characters (`θ.IsRamified`):
   Tate's Local Functional Equation (`tate_functional_equation`)
   `tateZeta M (dualX M X) (fourierTransform M ψ Φ) θ⁻¹ =
      tateGammaRam M ψ X θ * tateZeta M X Φ θ`,
   local reciprocity (`tateGammaRam_reciprocity`)
   `tateGammaRam M ψ X θ * tateGammaRam M ψ (dualX M X) θ⁻¹ = θ(-1)` (hence
   non-vanishing `tateGammaRam M ψ X θ ≠ 0`), and Moy's positive-depth Gauss-sum formula
   (`[AS26, Proposition 2.4]`) together with its reciprocal-corrected ratio consequence
   (`tateGammaRam_mul_rep_eq_of_agree`; note `[AS26, Corollary 2.5]` prints the reciprocal
   `χ₁(c)/χ₂(c)` of the `χ₁(c)⁻¹ / χ₂(c)⁻¹ = χ₂(c)/χ₁(c)` ratio implied by Proposition 2.4).
-/

@[expose] public section
noncomputable section

namespace TruthMines.SelfDualConverseSharpness

open IntermediateField IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Residue cardinality and fractional ideal quotients -/

section IdealQuotients

variable (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]

instance finite_res_qp : Finite (res ℚ_[p]) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Finite.of_equiv (ZMod p) (resQpEquiv p).symm.toEquiv

instance finite_res : Finite (res M) :=
  Module.finite_of_finite (res ℚ_[p])

/-- Cardinality `q_M = |k_M|` of the residue field of `M`. -/
def resCard : ℕ :=
  Nat.card (res M)

theorem one_lt_resCard : 1 < resCard M :=
  @Finite.one_lt_card (res M) (finite_res M) inferInstance

theorem resCard_pos : 0 < resCard M :=
  Nat.zero_lt_of_lt (one_lt_resCard M)

theorem resCard_ne_zero : (resCard M : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (resCard_pos M).ne'

theorem resCard_real_pos : (0 : ℝ) < (resCard M : ℝ) :=
  Nat.cast_pos.mpr (resCard_pos M)

/-- Fractional ideal `𝒫_M^k = {x ∈ M | ‖x‖ ≤ ‖ϖ_M‖^k}` as an additive subgroup of `M`. -/
def idealPow (k : ℤ) : AddSubgroup M where
  carrier := {x : M | ‖x‖ ≤ unifNorm M ^ k}
  zero_mem' := by
    change ‖(0 : M)‖ ≤ unifNorm M ^ k
    rw [norm_zero]
    exact (zpow_pos (unifNorm_pos M) k).le
  add_mem' {x y} hx hy :=
    (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖-x‖ ≤ unifNorm M ^ k
    rwa [norm_neg]

@[simp]
theorem mem_idealPow_iff {k : ℤ} {x : M} :
    x ∈ idealPow M k ↔ ‖x‖ ≤ unifNorm M ^ k := Iff.rfl

theorem idealPow_antitone {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    idealPow M k₂ ≤ idealPow M k₁ := fun _ hx =>
  hx.trans ((zpow_unifNorm_anti_iff M).mpr hk)

theorem mem_idealPow_zero_iff {x : M} :
    x ∈ idealPow M 0 ↔ ‖x‖ ≤ 1 := by
  rw [mem_idealPow_iff, zpow_zero]

theorem mem_idealPow_one_iff {x : M} :
    x ∈ idealPow M 1 ↔ ‖x‖ < 1 := by
  rw [mem_idealPow_iff, zpow_one]
  by_cases hx : x = 0
  · simp [hx, (unifNorm_pos M).le]
  · let u : Mˣ := Units.mk0 x hx
    have hnorm : ‖x‖ = unifNorm M ^ ordInt M u := norm_eq_unifNorm_zpow M u
    constructor
    · intro hle
      exact lt_of_le_of_lt hle (unifNorm_lt_one M)
    · intro hlt
      have hpos : (1 : ℤ) ≤ ordInt M u := (ordInt_pos_iff M u).mpr hlt
      rw [hnorm]
      exact ((zpow_unifNorm_anti_iff M).mpr hpos).trans_eq (zpow_one _)

theorem mem_idealPow_iff_ordInt {k : ℤ} {x : M} (hx : x ≠ 0) :
    x ∈ idealPow M k ↔ k ≤ ordInt M (Units.mk0 x hx) := by
  rw [mem_idealPow_iff,
    show ‖x‖ = unifNorm M ^ ordInt M (Units.mk0 x hx) from
      norm_eq_unifNorm_zpow M (Units.mk0 x hx),
    zpow_unifNorm_anti_iff]

theorem not_mem_idealPow_succ_of_ordInt {k : ℤ} {u : Mˣ} (hu : ordInt M u = k) :
    (u : M) ∈ idealPow M k ∧ (u : M) ∉ idealPow M (k + 1) := by
  have h1 : (u : M) ∈ idealPow M k := by
    rw [mem_idealPow_iff_ordInt M u.ne_zero]
    have heq : Units.mk0 (u : M) u.ne_zero = u := Units.ext rfl
    rw [heq, hu]
  have h2 : (u : M) ∉ idealPow M (k + 1) := by
    rw [mem_idealPow_iff_ordInt M u.ne_zero]
    have heq : Units.mk0 (u : M) u.ne_zero = u := Units.ext rfl
    rw [heq, hu]
    omega
  exact ⟨h1, h2⟩

theorem mul_mem_idealPow {k₁ k₂ : ℤ} {x y : M}
    (hx : x ∈ idealPow M k₁) (hy : y ∈ idealPow M k₂) :
    x * y ∈ idealPow M (k₁ + k₂) := by
  rw [mem_idealPow_iff] at hx hy ⊢
  rw [norm_mul, zpow_add₀ (unifNorm_ne_zero M)]
  exact mul_le_mul hx hy (norm_nonneg _) (zpow_pos (unifNorm_pos M) k₁).le

/-- Surjective additive homomorphism `𝒫_M^k →+ res M` sending `x ↦ residue (ϖ_M^{-k} x)`. -/
def idealPowStepHom (k : ℤ) : idealPow M k →+ res M where
  toFun x :=
    residue (integers M)
      ⟨((unifUnit M : M) ^ (-k)) * (x : M), by
        rw [mem_integers, norm_mul, norm_zpow, norm_val_unifUnit]
        calc
          unifNorm M ^ (-k) * ‖(x : M)‖ ≤ unifNorm M ^ (-k) * unifNorm M ^ k :=
            mul_le_mul_of_nonneg_left x.2 (zpow_pos (unifNorm_pos M) (-k)).le
          _ = 1 := by rw [← zpow_add₀ (unifNorm_ne_zero M), neg_add_cancel, zpow_zero]⟩
  map_zero' := by
    convert map_zero (residue (integers M))
    ext
    simp
  map_add' x y := by
    rw [← map_add]
    congr 1
    apply Subtype.ext
    change ((unifUnit M : M) ^ (-k)) * ((x : M) + (y : M)) =
      ((unifUnit M : M) ^ (-k)) * (x : M) + ((unifUnit M : M) ^ (-k)) * (y : M)
    ring

theorem idealPowStepHom_surjective (k : ℤ) :
    Function.Surjective (idealPowStepHom M k) := by
  intro r
  obtain ⟨a, rfl⟩ := residue_surjective r
  have hmem : ((unifUnit M : M) ^ k) * (a : M) ∈ idealPow M k := by
    rw [mem_idealPow_iff, norm_mul, norm_zpow, norm_val_unifUnit]
    exact (mul_le_mul_of_nonneg_left a.2 (zpow_pos (unifNorm_pos M) k).le).trans_eq (mul_one _)
  refine ⟨⟨((unifUnit M : M) ^ k) * (a : M), hmem⟩, ?_⟩
  change residue (integers M) ⟨((unifUnit M : M) ^ (-k)) * (((unifUnit M : M) ^ k) * (a : M)), _⟩ =
    residue (integers M) a
  apply congrArg (residue (integers M))
  apply Subtype.ext
  change ((unifUnit M : M) ^ (-k)) * (((unifUnit M : M) ^ k) * (a : M)) = (a : M)
  rw [← mul_assoc, ← zpow_add₀ (unifUnit M).ne_zero, neg_add_cancel, zpow_zero, one_mul]

theorem ker_idealPowStepHom (k : ℤ) :
    (idealPowStepHom M k).ker = (idealPow M (k + 1)).addSubgroupOf (idealPow M k) := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  change residue (integers M) ⟨((unifUnit M : M) ^ (-k)) * (x : M), _⟩ = 0 ↔
    (x : M) ∈ idealPow M (k + 1)
  rw [residue_eq_zero_iff_norm]
  change ‖((unifUnit M : M) ^ (-k)) * (x : M)‖ < 1 ↔ (x : M) ∈ idealPow M (k + 1)
  rw [ ← mem_idealPow_one_iff M, mem_idealPow_iff, mem_idealPow_iff,
    norm_mul, norm_zpow, norm_val_unifUnit, zpow_one]
  have hpos : 0 < unifNorm M ^ (-k) := zpow_pos (unifNorm_pos M) (-k)
  have hpos' : 0 < unifNorm M ^ k := zpow_pos (unifNorm_pos M) k
  constructor
  · intro h
    calc
      ‖(x : M)‖ = unifNorm M ^ k * (unifNorm M ^ (-k) * ‖(x : M)‖) := by
        rw [← mul_assoc, ← zpow_add₀ (unifNorm_ne_zero M), add_neg_cancel, zpow_zero, one_mul]
      _ ≤ unifNorm M ^ k * unifNorm M := mul_le_mul_of_nonneg_left h hpos'.le
      _ = unifNorm M ^ (k + 1) := by rw [zpow_add_one₀ (unifNorm_ne_zero M)]
  · intro h
    calc
      unifNorm M ^ (-k) * ‖(x : M)‖ ≤ unifNorm M ^ (-k) * unifNorm M ^ (k + 1) :=
        mul_le_mul_of_nonneg_left h hpos.le
      _ = unifNorm M := by
        rw [← zpow_add₀ (unifNorm_ne_zero M), show -k + (k + 1) = 1 by omega, zpow_one]

theorem relIndex_idealPow_succ (k : ℤ) :
    (idealPow M (k + 1)).relIndex (idealPow M k) = resCard M := by
  change Nat.card (idealPow M k ⧸ (idealPow M (k + 1)).addSubgroupOf (idealPow M k)) =
    Nat.card (res M)
  rw [← ker_idealPowStepHom M k]
  exact Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (idealPowStepHom M k)
      (idealPowStepHom_surjective M k)).toEquiv

theorem relIndex_idealPow_add_nat (k : ℤ) (n : ℕ) :
    (idealPow M (k + (n : ℤ))).relIndex (idealPow M k) = resCard M ^ n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero]
    change Nat.card (idealPow M k ⧸ (idealPow M k).addSubgroupOf (idealPow M k)) = 1
    have : Unique (idealPow M k ⧸ (idealPow M k).addSubgroupOf (idealPow M k)) :=
      { default := 0
        uniq := fun q => by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep q
          change ((x : idealPow M k) :
            idealPow M k ⧸ (idealPow M k).addSubgroupOf (idealPow M k)) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact x.2 }
    exact Nat.card_unique
  | succ n ih =>
    have h1 : idealPow M (k + ((n + 1 : ℕ) : ℤ)) ≤ idealPow M (k + (n : ℤ)) :=
      idealPow_antitone M (by omega)
    have h2 : idealPow M (k + (n : ℤ)) ≤ idealPow M k :=
      idealPow_antitone M (by omega)
    rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ h1 h2, ih,
      show k + ((n + 1 : ℕ) : ℤ) = (k + (n : ℤ)) + 1 by push_cast; ring,
      relIndex_idealPow_succ M (k + (n : ℤ)), pow_succ']

/-- Finite quotient group `𝒫_M^a / 𝒫_M^b` (`a ≤ b`). -/
abbrev IdealQuot (a b : ℤ) : Type :=
  idealPow M a ⧸ (idealPow M b).addSubgroupOf (idealPow M a)

theorem card_idealQuot {a b : ℤ} (hab : a ≤ b) :
    Nat.card (IdealQuot M a b) = resCard M ^ (b - a).toNat := by
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  change (idealPow M b).relIndex (idealPow M a) = resCard M ^ (b - a).toNat
  conv_lhs => rw [hb]
  exact relIndex_idealPow_add_nat M a (b - a).toNat

theorem finite_idealQuot {a b : ℤ} (hab : a ≤ b) :
    Finite (IdealQuot M a b) :=
  Nat.finite_of_card_ne_zero <| by
    rw [card_idealQuot M hab]
    exact pow_ne_zero _ (resCard_pos M).ne'

set_option warn.classDefReducibility false in
/-- Canonical `Fintype` structure on `IdealQuot M a b` when `a ≤ b`. -/
def fintypeIdealQuot {a b : ℤ} (hab : a ≤ b) : Fintype (IdealQuot M a b) :=
  @Fintype.ofFinite _ (finite_idealQuot M hab)

omit [Fact (Nat.Prime p)] in
private theorem abstract_sub_mem_of_quot_eq {G : Type*} [AddCommGroup G]
    (A B : AddSubgroup G) (x y : A)
    (h : (QuotientAddGroup.mk x : A ⧸ B.addSubgroupOf A) = QuotientAddGroup.mk y) :
    -(x : G) + (y : G) ∈ B := by
  have h0 : ((-x + y : A) : A ⧸ B.addSubgroupOf A) = 0 := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, h, neg_add_cancel]
  rwa [QuotientAddGroup.eq_zero_iff] at h0

omit [Fact (Nat.Prime p)] in
private theorem abstract_quot_eq_of_sub_mem {G : Type*} [AddCommGroup G]
    (A B : AddSubgroup G) (x y : A)
    (h : -(x : G) + (y : G) ∈ B) :
    (QuotientAddGroup.mk x : A ⧸ B.addSubgroupOf A) = QuotientAddGroup.mk y := by
  have h' : -x + y ∈ B.addSubgroupOf A := h
  have h0 : ((-x + y : A) : A ⧸ B.addSubgroupOf A) = 0 := by
    rwa [QuotientAddGroup.eq_zero_iff]
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg] at h0
  exact neg_add_eq_zero.mp h0

theorem sub_mem_of_quot_eq (a b : ℤ) (x y : idealPow M a)
    (h : (QuotientAddGroup.mk x : IdealQuot M a b) = QuotientAddGroup.mk y) :
    -(x : M) + (y : M) ∈ idealPow M b :=
  abstract_sub_mem_of_quot_eq (idealPow M a) (idealPow M b) x y h

theorem quot_eq_of_sub_mem (a b : ℤ) (x y : idealPow M a)
    (h : -(x : M) + (y : M) ∈ idealPow M b) :
    (QuotientAddGroup.mk x : IdealQuot M a b) = QuotientAddGroup.mk y :=
  abstract_quot_eq_of_sub_mem (idealPow M a) (idealPow M b) x y h

theorem mk_out_idealQuot {a b : ℤ} (q : IdealQuot M a b) :
    (QuotientAddGroup.mk (Quotient.out q : idealPow M a) : IdealQuot M a b) = q :=
  Quotient.out_eq q

theorem card_elems_fintypeIdealQuot {a b : ℤ} (hab : a ≤ b) :
    (fintypeIdealQuot M hab).elems.card = resCard M ^ (b - a).toNat := by
  change @Fintype.card (IdealQuot M a b) (fintypeIdealQuot M hab) = _
  rw [← @Nat.card_eq_fintype_card (IdealQuot M a b) (fintypeIdealQuot M hab)]
  exact card_idealQuot M hab

end IdealQuotients

/-! ### 2. Bruhat-Schwartz space, self-dual Haar integral, and Fourier inversion -/

section BruhatSchwartz

variable (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]

/-- An integer window `(a, b)` is adapted to `Φ : M → ℂ` if `a ≤ b`, `Φ` vanishes outside
`𝒫_M^a`, and `Φ` is invariant under translation by `𝒫_M^b`. -/
def IsAdaptedWindow (Φ : M → ℂ) (a b : ℤ) : Prop :=
  a ≤ b ∧ (∀ x : M, x ∉ idealPow M a → Φ x = 0) ∧
    (∀ x : M, ∀ y ∈ idealPow M b, Φ (x + y) = Φ x)

/-- `Φ : M → ℂ` belongs to the Bruhat-Schwartz space `C_c^∞(M, ℂ)` if it admits an adapted
integer window `(a, b)`. -/
def IsBruhatSchwartz (Φ : M → ℂ) : Prop :=
  ∃ a b : ℤ, IsAdaptedWindow M Φ a b

theorem IsAdaptedWindow.isBruhatSchwartz {Φ : M → ℂ} {a b : ℤ}
    (h : IsAdaptedWindow M Φ a b) : IsBruhatSchwartz M Φ :=
  ⟨a, b, h⟩

theorem IsAdaptedWindow.mono {Φ : M → ℂ} {a b a' b' : ℤ}
    (h : IsAdaptedWindow M Φ a b) (ha : a' ≤ a) (hb : b ≤ b') :
    IsAdaptedWindow M Φ a' b' :=
  ⟨ha.trans (h.1.trans hb),
    fun x hx => h.2.1 x (fun hxa => hx (idealPow_antitone M ha hxa)),
    fun x y hy => h.2.2 x y (idealPow_antitone M hb hy)⟩

/-- Positive square root `q_M^{1/2} ∈ ℂ` of `q_M = resCard M`. -/
def qHalf : ℂ :=
  ((resCard M : ℝ).sqrt : ℂ)

theorem qHalf_sq : (qHalf M) ^ 2 = (resCard M : ℂ) := by
  dsimp [qHalf]
  norm_cast
  exact Real.sq_sqrt (resCard_real_pos M).le

theorem qHalf_ne_zero : qHalf M ≠ 0 := by
  dsimp [qHalf]
  exact_mod_cast (Real.sqrt_pos.mpr (resCard_real_pos M)).ne'

/-- Self-dual additive Haar volume `vol(𝒫_M^b) = q_M^{1/2 - b}` for a level-one additive
character (`vol(𝒪_M) = q_M^{1/2}`, `vol(𝒫_M^1) = q_M^{-1/2}`). -/
def haarVol (b : ℤ) : ℂ :=
  qHalf M * (resCard M : ℂ) ^ (-b)

theorem haarVol_ne_zero (b : ℤ) : haarVol M b ≠ 0 :=
  mul_ne_zero (qHalf_ne_zero M) (zpow_ne_zero (-b) (resCard_ne_zero M))

theorem haarVol_sub (b k : ℤ) :
    haarVol M (b - k) = (resCard M : ℂ) ^ k * haarVol M b := by
  dsimp [haarVol]
  rw [show -(b - k) = k + (-b) by omega, zpow_add₀ (resCard_ne_zero M)]
  ring

theorem pow_mul_haarVol_of_le {b b' : ℤ} (hb : b ≤ b') :
    ((resCard M ^ (b' - b).toNat : ℕ) : ℂ) * haarVol M b' = haarVol M b := by
  have heq : b = b' - ((b' - b).toNat : ℤ) := by omega
  conv_rhs => rw [heq, haarVol_sub M b' ((b' - b).toNat : ℤ)]
  rw [zpow_natCast, Nat.cast_pow]

theorem haarVol_mul_dual (b : ℤ) :
    haarVol M b * haarVol M (1 - b) = 1 := by
  dsimp [haarVol]
  have hmul : (qHalf M * (resCard M : ℂ) ^ (-b)) * (qHalf M * (resCard M : ℂ) ^ (-(1 - b))) =
      (qHalf M) ^ 2 * ((resCard M : ℂ) ^ (-b) * (resCard M : ℂ) ^ (b - 1)) := by
    rw [show -(1 - b) = b - 1 by omega]
    ring
  rw [hmul, qHalf_sq M, ← zpow_add₀ (resCard_ne_zero M),
    show -b + (b - 1) = -1 by omega, zpow_neg_one, mul_inv_cancel₀ (resCard_ne_zero M)]

/-- Descent of `Φ` to the quotient `IdealQuot M a b` on an adapted window `(a, b)`. -/
def windowEval (Φ : M → ℂ) {a b : ℤ} (h : IsAdaptedWindow M Φ a b) :
    IdealQuot M a b → ℂ :=
  Quotient.lift (fun x : idealPow M a => Φ (x : M)) fun x y hxy => by
    have hsub : -x + y ∈ (idealPow M b).addSubgroupOf (idealPow M a) :=
      QuotientAddGroup.eq.mp (Quotient.sound hxy)
    have hsubM : -(x : M) + (y : M) ∈ idealPow M b := hsub
    have hy_eq : (y : M) = (x : M) + (-(x : M) + (y : M)) := by abel
    rw [hy_eq, h.2.2 (x : M) (-(x : M) + (y : M)) hsubM]

@[simp]
theorem windowEval_mk (Φ : M → ℂ) {a b : ℤ} (h : IsAdaptedWindow M Φ a b)
    (x : idealPow M a) :
    windowEval M Φ h (QuotientAddGroup.mk x) = Φ (x : M) := rfl

/-- Finite Riemann-Haar sum of `Φ` on an adapted window `(a, b)`. -/
def windowIntegral (Φ : M → ℂ) {a b : ℤ} (h : IsAdaptedWindow M Φ a b) : ℂ :=
  haarVol M b * ∑ q ∈ (fintypeIdealQuot M h.1).elems, windowEval M Φ h q

private theorem windowIntegral_refine_left {Φ : M → ℂ} {a' a b : ℤ}
    (ha : a' ≤ a) (h : IsAdaptedWindow M Φ a b) (h' : IsAdaptedWindow M Φ a' b) :
    windowIntegral M Φ h = windowIntegral M Φ h' := by
  classical
  dsimp [windowIntegral]
  congr 1
  let ι : IdealQuot M a b → IdealQuot M a' b :=
    Quotient.lift
      (fun x : idealPow M a =>
        QuotientAddGroup.mk (⟨(x : M), idealPow_antitone M ha x.2⟩ : idealPow M a'))
      (fun x y hxy => by
        have hsub : -x + y ∈ (idealPow M b).addSubgroupOf (idealPow M a) :=
          QuotientAddGroup.eq.mp (Quotient.sound hxy)
        exact QuotientAddGroup.eq.mpr hsub)
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    change (QuotientAddGroup.mk _ : IdealQuot M a b) = QuotientAddGroup.mk _
    have hsub := QuotientAddGroup.eq.mp hq
    exact QuotientAddGroup.eq.mpr hsub
  let s_a := (fintypeIdealQuot M h.1).elems
  let s_a' := (fintypeIdealQuot M h'.1).elems
  have h_img : ∑ q ∈ s_a, windowEval M Φ h q = ∑ q' ∈ s_a.image ι, windowEval M Φ h' q' := by
    rw [Finset.sum_image (fun x _ y _ hxy => hι_inj hxy)]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  rw [h_img]
  refine Finset.sum_subset (fun q' _ => @Fintype.complete _ (fintypeIdealQuot M h'.1) q') ?_
  intro q' _ hnot
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q'
  change Φ (z : M) = 0
  apply h.2.1 (z : M)
  intro hza
  exact hnot (Finset.mem_image.mpr
    ⟨QuotientAddGroup.mk ⟨(z : M), hza⟩,
      @Fintype.complete _ (fintypeIdealQuot M h.1) _,
      rfl⟩)

private theorem windowIntegral_refine_right {Φ : M → ℂ} {a b b' : ℤ}
    (hb : b ≤ b') (h : IsAdaptedWindow M Φ a b) (h' : IsAdaptedWindow M Φ a b') :
    windowIntegral M Φ h = windowIntegral M Φ h' := by
  classical
  let π : IdealQuot M a b' →+ IdealQuot M a b :=
    QuotientAddGroup.lift ((idealPow M b').addSubgroupOf (idealPow M a))
      (QuotientAddGroup.mk' ((idealPow M b).addSubgroupOf (idealPow M a)))
      (fun x hx => by
        rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact idealPow_antitone M hb hx)
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  let s_b := (fintypeIdealQuot M h.1).elems
  let s_b' := (fintypeIdealQuot M h'.1).elems
  have hfiber_card : ∀ q : IdealQuot M a b,
      (s_b'.filter (fun q' => π q' = q)).card = (s_b'.filter (fun q' => π q' = 0)).card := by
    intro q
    obtain ⟨q₀, rfl⟩ := hπ_surj q
    refine Finset.card_bij (fun q' _ => q' - q₀) ?_ ?_ ?_
    · intro q' hq'
      rw [Finset.mem_filter] at hq' ⊢
      refine ⟨@Fintype.complete _ (fintypeIdealQuot M h'.1) _, ?_⟩
      rw [map_sub, hq'.2, sub_self]
    · intro q₁ _ q₂ _ h12
      exact sub_left_injective h12
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨z + q₀, Finset.mem_filter.mpr
        ⟨@Fintype.complete _ (fintypeIdealQuot M h'.1) _, by rw [map_add, hz.2, zero_add]⟩,
        add_sub_cancel_right z q₀⟩
  have hker_card : (s_b'.filter (fun q' => π q' = 0)).card = resCard M ^ (b' - b).toNat := by
    have htotal : ∑ q ∈ s_b, (s_b'.filter (fun q' => π q' = q)).card = s_b'.card :=
      (Finset.card_eq_sum_card_fiberwise (f := π)
        (fun q' _ => @Fintype.complete _ (fintypeIdealQuot M h.1) (π q'))).symm
    rw [Finset.sum_congr rfl (fun q _ => hfiber_card q), Finset.sum_const, smul_eq_mul,
      card_elems_fintypeIdealQuot M h.1, card_elems_fintypeIdealQuot M h'.1] at htotal
    have hab : a ≤ b := h.1
    have hexp : (b' - a).toNat = (b - a).toNat + (b' - b).toNat := by omega
    rw [hexp, pow_add] at htotal
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (resCard_pos M) _) htotal
  have hsum_rel :
      ∑ q' ∈ s_b', windowEval M Φ h' q' =
        ((resCard M ^ (b' - b).toNat : ℕ) : ℂ) * ∑ q ∈ s_b, windowEval M Φ h q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π)
      (fun q' _ => @Fintype.complete _ (fintypeIdealQuot M h.1) (π q')), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hval_eq : ∀ q' ∈ s_b'.filter (fun q' => π q' = q),
        windowEval M Φ h' q' = windowEval M Φ h q := by
      intro q' hq'
      have hπq : π q' = q := (Finset.mem_filter.mp hq').2
      subst hπq
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q'
      rfl
    rw [Finset.sum_congr rfl hval_eq, Finset.sum_const, nsmul_eq_mul,
      hfiber_card q, hker_card]
  dsimp [windowIntegral]
  rw [hsum_rel, ← mul_assoc, mul_comm (haarVol M b'), pow_mul_haarVol_of_le M hb]

theorem windowIntegral_eq {Φ : M → ℂ} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : IsAdaptedWindow M Φ a₁ b₁) (h₂ : IsAdaptedWindow M Φ a₂ b₂) :
    windowIntegral M Φ h₁ = windowIntegral M Φ h₂ := by
  let a := min a₁ a₂
  let b := max b₁ b₂
  have h1_mid : IsAdaptedWindow M Φ a b₁ := h₁.mono M (min_le_left _ _) le_rfl
  have h_common : IsAdaptedWindow M Φ a b := h1_mid.mono M le_rfl (le_max_left _ _)
  have h2_mid : IsAdaptedWindow M Φ a b₂ := h₂.mono M (min_le_right _ _) le_rfl
  calc
    windowIntegral M Φ h₁ = windowIntegral M Φ h1_mid :=
      windowIntegral_refine_left M (min_le_left _ _) h₁ h1_mid
    _ = windowIntegral M Φ h_common :=
      windowIntegral_refine_right M (le_max_left _ _) h1_mid h_common
    _ = windowIntegral M Φ h2_mid :=
      (windowIntegral_refine_right M (le_max_right _ _) h2_mid h_common).symm
    _ = windowIntegral M Φ h₂ :=
      (windowIntegral_refine_left M (min_le_right _ _) h₂ h2_mid).symm

/-- Self-dual additive Haar integral on `C_c^∞(M, ℂ)` (zero outside `IsBruhatSchwartz M`). -/
def haarIntegral (Φ : M → ℂ) : ℂ :=
  open Classical in
  if h : IsBruhatSchwartz M Φ then
    windowIntegral M Φ (Classical.choose_spec (Classical.choose_spec h))
  else 0

theorem haarIntegral_eq_windowIntegral {Φ : M → ℂ} {a b : ℤ}
    (h : IsAdaptedWindow M Φ a b) :
    haarIntegral M Φ = windowIntegral M Φ h := by
  have hBS : IsBruhatSchwartz M Φ := ⟨a, b, h⟩
  unfold haarIntegral
  simp only [hBS, ↓reduceDIte]
  exact windowIntegral_eq M _ h

theorem isAdaptedWindow_zero (a b : ℤ) (hab : a ≤ b) :
    IsAdaptedWindow M (fun _ => (0 : ℂ)) a b :=
  ⟨hab, fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp]
theorem haarIntegral_zero : haarIntegral M (fun _ => (0 : ℂ)) = 0 := by
  rw [haarIntegral_eq_windowIntegral M (isAdaptedWindow_zero M 0 0 le_rfl)]
  dsimp [windowIntegral]
  have hz : ∀ q ∈ (fintypeIdealQuot M (le_rfl : (0 : ℤ) ≤ 0)).elems,
      windowEval M (fun _ => (0 : ℂ)) (isAdaptedWindow_zero M 0 0 le_rfl) q = 0 := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  rw [Finset.sum_eq_zero hz, mul_zero]

theorem IsAdaptedWindow.add {Φ Ψ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) (hΨ : IsAdaptedWindow M Ψ a b) :
    IsAdaptedWindow M (fun x => Φ x + Ψ x) a b :=
  ⟨hΦ.1,
    fun x hx => by simp [hΦ.2.1 x hx, hΨ.2.1 x hx],
    fun x y hy => by simp [hΦ.2.2 x y hy, hΨ.2.2 x y hy]⟩

theorem IsAdaptedWindow.const_mul (c : ℂ) {Φ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) :
    IsAdaptedWindow M (fun x => c * Φ x) a b :=
  ⟨hΦ.1,
    fun x hx => by simp [hΦ.2.1 x hx],
    fun x y hy => by simp [hΦ.2.2 x y hy]⟩

theorem IsAdaptedWindow.sub {Φ Ψ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) (hΨ : IsAdaptedWindow M Ψ a b) :
    IsAdaptedWindow M (fun x => Φ x - Ψ x) a b :=
  ⟨hΦ.1,
    fun x hx => by simp [hΦ.2.1 x hx, hΨ.2.1 x hx],
    fun x y hy => by simp [hΦ.2.2 x y hy, hΨ.2.2 x y hy]⟩

theorem IsBruhatSchwartz.add {Φ Ψ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) (hΨ : IsBruhatSchwartz M Ψ) :
    IsBruhatSchwartz M (fun x => Φ x + Ψ x) := by
  obtain ⟨a₁, b₁, h₁⟩ := hΦ
  obtain ⟨a₂, b₂, h₂⟩ := hΨ
  exact ⟨min a₁ a₂, max b₁ b₂,
    (h₁.mono M (min_le_left _ _) (le_max_left _ _)).add M
      (h₂.mono M (min_le_right _ _) (le_max_right _ _))⟩

theorem IsBruhatSchwartz.const_mul (c : ℂ) {Φ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) :
    IsBruhatSchwartz M (fun x => c * Φ x) := by
  obtain ⟨a, b, h⟩ := hΦ
  exact ⟨a, b, h.const_mul M c⟩

theorem IsBruhatSchwartz.sub {Φ Ψ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) (hΨ : IsBruhatSchwartz M Ψ) :
    IsBruhatSchwartz M (fun x => Φ x - Ψ x) := by
  obtain ⟨a₁, b₁, h₁⟩ := hΦ
  obtain ⟨a₂, b₂, h₂⟩ := hΨ
  exact ⟨min a₁ a₂, max b₁ b₂,
    (h₁.mono M (min_le_left _ _) (le_max_left _ _)).sub M
      (h₂.mono M (min_le_right _ _) (le_max_right _ _))⟩

theorem haarIntegral_add {Φ Ψ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) (hΨ : IsBruhatSchwartz M Ψ) :
    haarIntegral M (fun x => Φ x + Ψ x) = haarIntegral M Φ + haarIntegral M Ψ := by
  obtain ⟨a₁, b₁, h₁⟩ := hΦ
  obtain ⟨a₂, b₂, h₂⟩ := hΨ
  let a := min a₁ a₂
  let b := max b₁ b₂
  have h₁' := h₁.mono M (min_le_left a₁ a₂) (le_max_left b₁ b₂)
  have h₂' := h₂.mono M (min_le_right a₁ a₂) (le_max_right b₁ b₂)
  rw [haarIntegral_eq_windowIntegral M (h₁'.add M h₂'),
    haarIntegral_eq_windowIntegral M h₁', haarIntegral_eq_windowIntegral M h₂']
  dsimp [windowIntegral]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (haarVol M b * ·) (Finset.sum_congr rfl fun q _ => ?_)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rfl

theorem haarIntegral_const_mul (c : ℂ) {Φ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) :
    haarIntegral M (fun x => c * Φ x) = c * haarIntegral M Φ := by
  obtain ⟨a, b, h⟩ := hΦ
  rw [haarIntegral_eq_windowIntegral M (h.const_mul M c), haarIntegral_eq_windowIntegral M h]
  dsimp [windowIntegral]
  have hsum : ∑ q ∈ (fintypeIdealQuot M h.1).elems, windowEval M (fun x => c * Φ x)
      (h.const_mul M c) q =
      c * ∑ q ∈ (fintypeIdealQuot M h.1).elems, windowEval M Φ h q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl
  rw [hsum]
  ring

theorem haarIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℂ)
    (hf : ∀ i ∈ s, IsBruhatSchwartz M (f i)) :
    (IsBruhatSchwartz M fun x => ∑ i ∈ s, f i x) ∧
      haarIntegral M (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, haarIntegral M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨0, 0, isAdaptedWindow_zero M 0 0 le_rfl⟩, ?_⟩
    simp
  | @insert i₀ s hi₀ ih =>
    have hf₀ : IsBruhatSchwartz M (f i₀) := hf i₀ (Finset.mem_insert_self i₀ s)
    have hfs : ∀ i ∈ s, IsBruhatSchwartz M (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨hBS_s, hInt_s⟩ := ih hfs
    have heq : (fun x => ∑ i ∈ insert i₀ s, f i x) =
        (fun x => f i₀ x + ∑ i ∈ s, f i x) := by
      ext x
      exact Finset.sum_insert hi₀
    rw [heq, Finset.sum_insert hi₀]
    exact ⟨hf₀.add M hBS_s, by rw [haarIntegral_add M hf₀ hBS_s, hInt_s]⟩

theorem exists_mem_idealPow (x : M) : ∃ a : ℤ, x ∈ idealPow M a := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨ordInt M (Units.mk0 x hx), (mem_idealPow_iff_ordInt M hx).mpr le_rfl⟩

/-- Additive translation invariance of `haarIntegral`. -/
theorem haarIntegral_add_right {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (x₀ : M) :
    IsBruhatSchwartz M (fun x => Φ (x + x₀)) ∧
      haarIntegral M (fun x => Φ (x + x₀)) = haarIntegral M Φ := by
  obtain ⟨a₁, b, h₁⟩ := hΦ
  obtain ⟨a₀, ha₀⟩ := exists_mem_idealPow M x₀
  let a := min a₁ a₀
  have h : IsAdaptedWindow M Φ a b := h₁.mono M (min_le_left _ _) le_rfl
  have hx₀ : x₀ ∈ idealPow M a := idealPow_antitone M (min_le_right _ _) ha₀
  have htr : IsAdaptedWindow M (fun x => Φ (x + x₀)) a b := by
    refine ⟨h.1, fun x hx => h.2.1 (x + x₀) ?_, fun x y hy => ?_⟩
    · intro hsum
      have hx_mem : x = (x + x₀) - x₀ := by abel
      exact hx (hx_mem ▸ (idealPow M a).sub_mem hsum hx₀)
    · dsimp only
      rw [show x + y + x₀ = (x + x₀) + y by abel]
      exact h.2.2 (x + x₀) y hy
  refine ⟨⟨a, b, htr⟩, ?_⟩
  rw [haarIntegral_eq_windowIntegral M htr, haarIntegral_eq_windowIntegral M h]
  dsimp [windowIntegral]
  congr 1
  let q₀ : IdealQuot M a b := QuotientAddGroup.mk ⟨x₀, hx₀⟩
  refine Finset.sum_bij (fun q _ => q + q₀) ?_ ?_ ?_ ?_
  · intro q _
    exact @Fintype.complete _ (fintypeIdealQuot M h.1) _
  · intro q₁ _ q₂ _ h12
    exact add_left_injective q₀ h12
  · intro q _
    exact ⟨q - q₀, @Fintype.complete _ (fintypeIdealQuot M h.1) _, sub_add_cancel q q₀⟩
  · intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl

/-- Additive inversion invariance `∫ Φ(-x) dx = ∫ Φ(x) dx`. -/
theorem haarIntegral_neg {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) :
    IsBruhatSchwartz M (fun x => Φ (-x)) ∧
      haarIntegral M (fun x => Φ (-x)) = haarIntegral M Φ := by
  obtain ⟨a, b, h⟩ := hΦ
  have hneg : IsAdaptedWindow M (fun x => Φ (-x)) a b := by
    refine ⟨h.1, fun x hx => h.2.1 (-x) (fun hnx => hx (by simpa using (idealPow M a).neg_mem hnx)),
      fun x y hy => ?_⟩
    dsimp only
    rw [neg_add]
    exact h.2.2 (-x) (-y) ((idealPow M b).neg_mem hy)
  refine ⟨⟨a, b, hneg⟩, ?_⟩
  rw [haarIntegral_eq_windowIntegral M hneg, haarIntegral_eq_windowIntegral M h]
  dsimp [windowIntegral]
  congr 1
  refine Finset.sum_bij (fun q _ => -q) ?_ ?_ ?_ ?_
  · intro q _; exact @Fintype.complete _ (fintypeIdealQuot M h.1) _
  · intro q₁ _ q₂ _ h12; exact neg_injective h12
  · intro q _; exact ⟨-q, @Fintype.complete _ (fintypeIdealQuot M h.1) _, neg_neg q⟩
  · intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl

/-- Multiplicative scaling `∫ Φ(c x) dx = q_M^{ord_M(c)} ∫ Φ(x) dx` for `c ∈ Mˣ`. -/
theorem haarIntegral_mul_left {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (c : Mˣ) :
    IsBruhatSchwartz M (fun x => Φ ((c : M) * x)) ∧
      haarIntegral M (fun x => Φ ((c : M) * x)) =
        (resCard M : ℂ) ^ (ordInt M c) * haarIntegral M Φ := by
  obtain ⟨a, b, h⟩ := hΦ
  let k := ordInt M c
  have hc_norm : ‖(c : M)‖ = unifNorm M ^ k := norm_eq_unifNorm_zpow M c
  have hmem_iff : ∀ (r : ℤ) (x : M), (c : M) * x ∈ idealPow M r ↔ x ∈ idealPow M (r - k) := by
    intro r x
    rw [mem_idealPow_iff, mem_idealPow_iff, norm_mul, hc_norm]
    have hpos : 0 < unifNorm M ^ k := zpow_pos (unifNorm_pos M) k
    constructor
    · intro hle
      calc
        ‖x‖ = unifNorm M ^ (-k) * (unifNorm M ^ k * ‖x‖) := by
          rw [← mul_assoc, ← zpow_add₀ (unifNorm_ne_zero M), neg_add_cancel, zpow_zero, one_mul]
        _ ≤ unifNorm M ^ (-k) * unifNorm M ^ r :=
          mul_le_mul_of_nonneg_left hle (zpow_pos (unifNorm_pos M) (-k)).le
        _ = unifNorm M ^ (r - k) := by
          rw [← zpow_add₀ (unifNorm_ne_zero M), show -k + r = r - k by omega]
    · intro hle
      calc
        unifNorm M ^ k * ‖x‖ ≤ unifNorm M ^ k * unifNorm M ^ (r - k) :=
          mul_le_mul_of_nonneg_left hle hpos.le
        _ = unifNorm M ^ r := by
          rw [← zpow_add₀ (unifNorm_ne_zero M), show k + (r - k) = r by omega]
  have hmul : IsAdaptedWindow M (fun x => Φ ((c : M) * x)) (a - k) (b - k) := by
    refine ⟨by linarith [h.1],
      fun x hx => h.2.1 ((c : M) * x) (fun hcx => hx ((hmem_iff a x).mp hcx)),
      fun x y hy => ?_⟩
    dsimp only
    rw [mul_add]
    exact h.2.2 ((c : M) * x) ((c : M) * y) ((hmem_iff b y).mpr hy)
  refine ⟨⟨a - k, b - k, hmul⟩, ?_⟩
  rw [haarIntegral_eq_windowIntegral M hmul, haarIntegral_eq_windowIntegral M h]
  dsimp [windowIntegral]
  rw [haarVol_sub M b k, mul_assoc]
  congr 2
  let μ_hom : idealPow M (a - k) →+ IdealQuot M a b :=
    { toFun := fun x =>
        QuotientAddGroup.mk ⟨(c : M) * (x : M), (hmem_iff a (x : M)).mpr x.2⟩
      map_zero' := by
        rw [QuotientAddGroup.eq_zero_iff]
        change (c : M) * (0 : M) ∈ idealPow M b
        rw [mul_zero]
        exact (idealPow M b).zero_mem
      map_add' := fun x y => by
        rw [← QuotientAddGroup.mk_add]
        congr 1
        apply Subtype.ext
        change (c : M) * ((x : M) + (y : M)) = (c : M) * (x : M) + (c : M) * (y : M)
        ring }
  let μ : IdealQuot M (a - k) (b - k) →+ IdealQuot M a b :=
    QuotientAddGroup.lift ((idealPow M (b - k)).addSubgroupOf (idealPow M (a - k))) μ_hom
      (fun x hx => by
        rw [AddMonoidHom.mem_ker]
        change (QuotientAddGroup.mk
          (⟨(c : M) * (x : M), (hmem_iff a (x : M)).mpr x.2⟩ : idealPow M a) :
            IdealQuot M a b) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact (hmem_iff b (x : M)).mpr hx)
  refine Finset.sum_bij (fun q _ => μ q) ?_ ?_ ?_ ?_
  · intro q _; exact @Fintype.complete _ (fintypeIdealQuot M h.1) _
  · intro q₁ _ q₂ _ h12
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
    have hsub : -((c : M) * (x₁ : M)) + (c : M) * (x₂ : M) ∈ idealPow M b :=
      sub_mem_of_quot_eq M a b
        ⟨(c : M) * (x₁ : M), (hmem_iff a (x₁ : M)).mpr x₁.2⟩
        ⟨(c : M) * (x₂ : M), (hmem_iff a (x₂ : M)).mpr x₂.2⟩ h12
    rw [show -((c : M) * (x₁ : M)) + (c : M) * (x₂ : M) = (c : M) * (-(x₁ : M) + (x₂ : M)) by ring]
      at hsub
    exact quot_eq_of_sub_mem M (a - k) (b - k) x₁ x₂ ((hmem_iff b _).mp hsub)
  · intro q _
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    have hy_inv : ((c⁻¹ : Mˣ) : M) * (y : M) ∈ idealPow M (a - k) := by
      apply (hmem_iff a _).mp
      rw [← mul_assoc, Units.mul_inv, one_mul]
      exact y.2
    refine ⟨QuotientAddGroup.mk (⟨((c⁻¹ : Mˣ) : M) * (y : M), hy_inv⟩ : idealPow M (a - k)),
      @Fintype.complete _ (fintypeIdealQuot M hmul.1) _, ?_⟩
    change QuotientAddGroup.mk (⟨(c : M) * (((c⁻¹ : Mˣ) : M) * (y : M)), _⟩ : idealPow M a) =
      QuotientAddGroup.mk y
    congr 1
    apply Subtype.ext
    change (c : M) * (((c⁻¹ : Mˣ) : M) * (y : M)) = (y : M)
    rw [← mul_assoc, Units.mul_inv, one_mul]
  · intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rfl

/-- Indicator function `1_{x₀ + 𝒫_M^k} : M → ℂ` of an additive fractional-ideal coset. -/
def indCoset (x₀ : M) (k : ℤ) (x : M) : ℂ :=
  open Classical in
  if x - x₀ ∈ idealPow M k then 1 else 0

theorem isAdaptedWindow_indCoset_zero (k : ℤ) :
    IsAdaptedWindow M (indCoset M 0 k) k k := by
  classical
  refine ⟨le_rfl, fun x hx => ?_, fun x y hy => ?_⟩
  · simp [indCoset, hx]
  · dsimp [indCoset]
    simp only [sub_zero]
    have hiff : x + y ∈ idealPow M k ↔ x ∈ idealPow M k :=
      ⟨fun hxy => by simpa using (idealPow M k).sub_mem hxy hy,
        fun hx => (idealPow M k).add_mem hx hy⟩
    by_cases hx : x ∈ idealPow M k <;> simp [hx, hiff.mpr, mt hiff.mp]

theorem isBruhatSchwartz_indCoset (x₀ : M) (k : ℤ) :
    IsBruhatSchwartz M (indCoset M x₀ k) := by
  have heq : indCoset M x₀ k = fun x => indCoset M 0 k (x + (-x₀)) := by
    ext x
    simp [indCoset, sub_eq_add_neg]
  rw [heq]
  exact (haarIntegral_add_right M ⟨k, k, isAdaptedWindow_indCoset_zero M k⟩ (-x₀)).1

@[simp]
theorem haarIntegral_indCoset (x₀ : M) (k : ℤ) :
    haarIntegral M (indCoset M x₀ k) = haarVol M k := by
  have heq : indCoset M x₀ k = fun x => indCoset M 0 k (x + (-x₀)) := by
    ext x
    simp [indCoset, sub_eq_add_neg]
  rw [heq, (haarIntegral_add_right M ⟨k, k, isAdaptedWindow_indCoset_zero M k⟩ (-x₀)).2,
    haarIntegral_eq_windowIntegral M (isAdaptedWindow_indCoset_zero M k)]
  dsimp [windowIntegral]
  have hval : ∀ q ∈ (fintypeIdealQuot M (le_rfl : k ≤ k)).elems,
      windowEval M (indCoset M 0 k) (isAdaptedWindow_indCoset_zero M k) q = 1 := by
    intro q _
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change indCoset M 0 k (x : M) = 1
    classical
    simp [indCoset, x.2]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_elems_fintypeIdealQuot M (le_rfl : k ≤ k)]
  simp

/-- Finite coset expansion of any `Φ` on an adapted window `(a, b)`. -/
theorem eq_sum_indCoset_of_adapted {Φ : M → ℂ} {a b : ℤ}
    (h : IsAdaptedWindow M Φ a b) (x : M) :
    Φ x = ∑ q ∈ (fintypeIdealQuot M h.1).elems,
      windowEval M Φ h q * indCoset M ((Quotient.out q : idealPow M a) : M) b x := by
  classical
  by_cases hxa : x ∈ idealPow M a
  · let q_x : IdealQuot M a b := QuotientAddGroup.mk ⟨x, hxa⟩
    have hmem : q_x ∈ (fintypeIdealQuot M h.1).elems :=
      @Fintype.complete _ (fintypeIdealQuot M h.1) q_x
    rw [Finset.sum_eq_single q_x]
    · have hout : (QuotientAddGroup.mk (Quotient.out q_x : idealPow M a) : IdealQuot M a b) =
          QuotientAddGroup.mk ⟨x, hxa⟩ := mk_out_idealQuot M q_x
      have hsub : -((Quotient.out q_x : idealPow M a) : M) + x ∈ idealPow M b :=
        sub_mem_of_quot_eq M a b (Quotient.out q_x) ⟨x, hxa⟩ hout
      have hdiff : x - ((Quotient.out q_x : idealPow M a) : M) ∈ idealPow M b := by
        have heq_s : x - ((Quotient.out q_x : idealPow M a) : M) =
            -((Quotient.out q_x : idealPow M a) : M) + x := by abel
        rwa [heq_s]
      have heval : windowEval M Φ h q_x = Φ x := rfl
      rw [heval]
      dsimp [indCoset]
      simp only [hdiff, ↓reduceIte, mul_one]
    · intro q _ hne
      dsimp [indCoset]
      by_cases hdiff : x - ((Quotient.out q : idealPow M a) : M) ∈ idealPow M b
      · exfalso
        apply hne
        have hsub : -((Quotient.out q : idealPow M a) : M) + x ∈ idealPow M b := by
          have heq_s : -((Quotient.out q : idealPow M a) : M) + x =
              x - ((Quotient.out q : idealPow M a) : M) := by abel
          rwa [heq_s]
        have hmk : (QuotientAddGroup.mk (Quotient.out q : idealPow M a) : IdealQuot M a b) =
            QuotientAddGroup.mk ⟨x, hxa⟩ := quot_eq_of_sub_mem M a b (Quotient.out q) ⟨x, hxa⟩ hsub
        rw [mk_out_idealQuot M q] at hmk
        exact hmk
      · simp only [hdiff, ↓reduceIte, mul_zero]
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [h.2.1 x hxa]
    symm
    refine Finset.sum_eq_zero fun q _ => ?_
    dsimp [indCoset]
    have hdiff : x - ((Quotient.out q : idealPow M a) : M) ∉ idealPow M b := by
      intro hd
      apply hxa
      have hx_eq : x = ((Quotient.out q : idealPow M a) : M) +
          (x - ((Quotient.out q : idealPow M a) : M)) := by abel
      rw [hx_eq]
      exact (idealPow M a).add_mem (Quotient.out q).2 (idealPow_antitone M h.1 hd)
    simp only [hdiff, ↓reduceIte, mul_zero]

/-- Orthogonality of a level-one additive character `ψ` on `𝒫_M^k`. -/
theorem haarIntegral_idealPow_psi {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (k : ℤ) (y : M) :
    IsBruhatSchwartz M (fun z => indCoset M 0 k z * ψ (z * y)) ∧
      haarIntegral M (fun z => indCoset M 0 k z * ψ (z * y)) =
        indCoset M 0 (1 - k) y * haarVol M k := by
  classical
  -- First find b ≥ k such that z ↦ ψ (z * y) is invariant under 𝒫_M^b
  obtain ⟨ay, hay⟩ := exists_mem_idealPow M y
  let b := max k (1 - ay)
  have hadapt : IsAdaptedWindow M (fun z => indCoset M 0 k z * ψ (z * y)) k b := by
    refine ⟨le_max_left _ _, fun z hz => by simp [indCoset, hz], fun z w hw => ?_⟩
    have hwk : w ∈ idealPow M k := idealPow_antitone M (le_max_left _ _) hw
    have hcos : indCoset M 0 k (z + w) = indCoset M 0 k z :=
      (isAdaptedWindow_indCoset_zero M k).2.2 z w hwk
    have hwy : w * y ∈ idealPow M 1 := by
      have hw1 : w ∈ idealPow M (1 - ay) := idealPow_antitone M (le_max_right _ _) hw
      simpa [show (1 - ay) + ay = 1 by omega] using mul_mem_idealPow M hw1 hay
    have hψw : ψ (w * y) = 1 := hψ.1 (w * y) ((mem_idealPow_one_iff M).mp hwy)
    dsimp only
    rw [hcos, add_mul, AddChar.map_add_eq_mul, hψw, mul_one]
  refine ⟨⟨k, b, hadapt⟩, ?_⟩
  by_cases hy : y ∈ idealPow M (1 - k)
  · have heq : (fun z => indCoset M 0 k z * ψ (z * y)) = indCoset M 0 k := by
      ext z
      by_cases hz : z ∈ idealPow M k
      · have hzy : z * y ∈ idealPow M 1 := by
          simpa [show k + (1 - k) = 1 by omega] using mul_mem_idealPow M hz hy
        rw [hψ.1 (z * y) ((mem_idealPow_one_iff M).mp hzy), mul_one]
      · simp [indCoset, hz]
    rw [heq, haarIntegral_indCoset M 0 k]
    simp [indCoset, hy]
  · have hy_ne : y ≠ 0 := by
      rintro rfl
      exact hy (idealPow M (1 - k)).zero_mem
    have hord_y : ordInt M (Units.mk0 y hy_ne) ≤ -k := by
      have hnot := (mem_idealPow_iff_ordInt M hy_ne).not.mp hy
      omega
    obtain ⟨w₀, hw₀_le, hw₀_ne⟩ := hψ.2
    let z₀ : M := w₀ * y⁻¹
    have hz₀_mem : z₀ ∈ idealPow M k := by
      rw [mem_idealPow_iff]
      change ‖w₀ * y⁻¹‖ ≤ unifNorm M ^ k
      rw [norm_mul, norm_inv,
        show ‖y‖ = unifNorm M ^ ordInt M (Units.mk0 y hy_ne) from
          norm_eq_unifNorm_zpow M (Units.mk0 y hy_ne),
        ← zpow_neg]
      have hpow_le : unifNorm M ^ (-ordInt M (Units.mk0 y hy_ne)) ≤ unifNorm M ^ k :=
        (zpow_unifNorm_anti_iff M).mpr (by omega)
      calc
        ‖w₀‖ * unifNorm M ^ (-ordInt M (Units.mk0 y hy_ne))
          ≤ 1 * unifNorm M ^ k :=
            mul_le_mul hw₀_le hpow_le (zpow_pos (unifNorm_pos M) _).le zero_le_one
        _ = unifNorm M ^ k := one_mul _
    have hz₀y : z₀ * y = w₀ := inv_mul_cancel_right₀ hy_ne w₀
    have hshift :
        (fun z => indCoset M 0 k (z + z₀) * ψ ((z + z₀) * y)) =
          (fun z => ψ w₀ * (indCoset M 0 k z * ψ (z * y))) := by
      ext z
      rw [(isAdaptedWindow_indCoset_zero M k).2.2 z z₀ hz₀_mem,
        add_mul, AddChar.map_add_eq_mul, hz₀y]
      ring
    have hI := (haarIntegral_add_right M ⟨k, b, hadapt⟩ z₀).2
    rw [hshift, haarIntegral_const_mul M (ψ w₀) ⟨k, b, hadapt⟩] at hI
    have hzero : haarIntegral M (fun z => indCoset M 0 k z * ψ (z * y)) = 0 := by
      have hsub : (ψ w₀ - 1) * haarIntegral M (fun z => indCoset M 0 k z * ψ (z * y)) = 0 := by
        linear_combination hI
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hw₀_ne)
    rw [hzero]
    simp [indCoset, hy]

/-- Local Fourier transform `𝓕_{ψ}(Φ)(y) = ∫_M Φ(x) ψ(x y) dx` on `M`. -/
def fourierTransform (ψ : AddChar M ℂ) (Φ : M → ℂ) (y : M) : ℂ :=
  haarIntegral M (fun x => Φ x * ψ (x * y))

theorem fourierTransform_add (ψ : AddChar M ℂ) (hψ : IsLevelOneChar M ψ)
    {Φ Ψ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (hΨ : IsBruhatSchwartz M Ψ)
    (hBS_Φ : ∀ y : M, IsBruhatSchwartz M (fun x => Φ x * ψ (x * y)))
    (hBS_Ψ : ∀ y : M, IsBruhatSchwartz M (fun x => Ψ x * ψ (x * y))) (y : M) :
    fourierTransform M ψ (fun x => Φ x + Ψ x) y =
      fourierTransform M ψ Φ y + fourierTransform M ψ Ψ y := by
  let _ := hψ; let _ := hΦ; let _ := hΨ
  dsimp [fourierTransform]
  have heq : (fun x => (Φ x + Ψ x) * ψ (x * y)) =
      (fun x => Φ x * ψ (x * y) + Ψ x * ψ (x * y)) := by
    ext x; ring
  rw [heq]
  exact haarIntegral_add M (hBS_Φ y) (hBS_Ψ y)

theorem isBruhatSchwartz_mul_psi {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (y : M) :
    IsBruhatSchwartz M (fun x => Φ x * ψ (x * y)) := by
  obtain ⟨a, b, h⟩ := hΦ
  obtain ⟨ay, hay⟩ := exists_mem_idealPow M y
  let b' := max b (1 - ay)
  refine ⟨a, b', le_trans h.1 (le_max_left _ _),
    fun x hx => by simp [h.2.1 x hx], fun x w hw => ?_⟩
  have hwb : w ∈ idealPow M b := idealPow_antitone M (le_max_left _ _) hw
  have hw1 : w ∈ idealPow M (1 - ay) := idealPow_antitone M (le_max_right _ _) hw
  have hwy : w * y ∈ idealPow M 1 := by
    simpa [show (1 - ay) + ay = 1 by omega] using mul_mem_idealPow M hw1 hay
  dsimp only
  rw [h.2.2 x w hwb, add_mul, AddChar.map_add_eq_mul,
    hψ.1 (w * y) ((mem_idealPow_one_iff M).mp hwy), mul_one]

theorem fourierTransform_const_mul {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : ℂ) {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (y : M) :
    fourierTransform M ψ (fun x => c * Φ x) y = c * fourierTransform M ψ Φ y := by
  dsimp [fourierTransform]
  have heq : (fun x => c * Φ x * ψ (x * y)) = (fun x => c * (Φ x * ψ (x * y))) := by
    ext x; ring
  rw [heq]
  exact haarIntegral_const_mul M c (isBruhatSchwartz_mul_psi M hψ hΦ y)

theorem fourierTransform_sum {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {ι : Type*} (s : Finset ι) (f : ι → M → ℂ)
    (hf : ∀ i ∈ s, IsBruhatSchwartz M (f i)) (y : M) :
    fourierTransform M ψ (fun x => ∑ i ∈ s, f i x) y =
      ∑ i ∈ s, fourierTransform M ψ (f i) y := by
  dsimp [fourierTransform]
  have heq : (fun x => (∑ i ∈ s, f i x) * ψ (x * y)) =
      (fun x => ∑ i ∈ s, f i x * ψ (x * y)) := by
    ext x
    exact Finset.sum_mul s (fun i => f i x) (ψ (x * y))
  rw [heq]
  exact (haarIntegral_sum M s (fun i x => f i x * ψ (x * y))
    (fun i hi => isBruhatSchwartz_mul_psi M hψ (hf i hi) y)).2

/-- Fourier transform of an additive coset indicator `1_{x₀ + 𝒫_M^k}`. -/
theorem fourierTransform_indCoset {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (x₀ : M) (k : ℤ) (y : M) :
    fourierTransform M ψ (indCoset M x₀ k) y =
      haarVol M k * ψ (x₀ * y) * indCoset M 0 (1 - k) y := by
  dsimp [fourierTransform]
  have hBS := isBruhatSchwartz_mul_psi M hψ (isBruhatSchwartz_indCoset M x₀ k) y
  rw [← (haarIntegral_add_right M hBS x₀).2]
  have heq : (fun x => indCoset M x₀ k (x + x₀) * ψ ((x + x₀) * y)) =
      (fun x => ψ (x₀ * y) * (indCoset M 0 k x * ψ (x * y))) := by
    ext x
    have hcos : indCoset M x₀ k (x + x₀) = indCoset M 0 k x := by
      simp [indCoset]
    rw [hcos, add_mul, AddChar.map_add_eq_mul]
    ring
  rw [heq, haarIntegral_const_mul M (ψ (x₀ * y)) (haarIntegral_idealPow_psi M hψ k y).1,
    (haarIntegral_idealPow_psi M hψ k y).2]
  ring

theorem isBruhatSchwartz_fourierTransform_indCoset {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (x₀ : M) (k : ℤ) :
    IsBruhatSchwartz M (fourierTransform M ψ (indCoset M x₀ k)) := by
  obtain ⟨a₀, ha₀⟩ := exists_mem_idealPow M x₀
  let a' := 1 - k
  let b' := max (1 - k) (1 - a₀)
  refine ⟨a', b', le_max_left _ _, ?_, ?_⟩
  · intro y hy
    rw [fourierTransform_indCoset M hψ x₀ k y]
    classical
    dsimp [indCoset]
    have hy' : y ∉ idealPow M (1 - k) := hy
    simp only [sub_zero, hy', ↓reduceIte, mul_zero]
  · intro y w hw
    rw [fourierTransform_indCoset M hψ x₀ k (y + w), fourierTransform_indCoset M hψ x₀ k y]
    have hw1k : w ∈ idealPow M (1 - k) := idealPow_antitone M (le_max_left _ _) hw
    have hw1a : w ∈ idealPow M (1 - a₀) := idealPow_antitone M (le_max_right _ _) hw
    have hx₀w : x₀ * w ∈ idealPow M 1 := by
      simpa [show a₀ + (1 - a₀) = 1 by omega] using mul_mem_idealPow M ha₀ hw1a
    rw [(isAdaptedWindow_indCoset_zero M (1 - k)).2.2 y w hw1k,
      mul_add, AddChar.map_add_eq_mul, hψ.1 (x₀ * w) ((mem_idealPow_one_iff M).mp hx₀w), mul_one]

/-- The Fourier transform maps `C_c^∞(M, ℂ)` into `C_c^∞(M, ℂ)`. -/
theorem isBruhatSchwartz_fourierTransform {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) :
    IsBruhatSchwartz M (fourierTransform M ψ Φ) := by
  obtain ⟨a, b, h⟩ := hΦ
  let s := (fintypeIdealQuot M h.1).elems
  let term (q : IdealQuot M a b) (x : M) : ℂ :=
    windowEval M Φ h q * indCoset M ((Quotient.out q : idealPow M a) : M) b x
  have hterm : ∀ q ∈ s, IsBruhatSchwartz M (term q) := fun q _ =>
    (isBruhatSchwartz_indCoset M _ b).const_mul M _
  have hΦ_eq : Φ = fun x => ∑ q ∈ s, term q x := funext (eq_sum_indCoset_of_adapted M h)
  have hFT_eq : fourierTransform M ψ Φ =
      fun y => ∑ q ∈ s, windowEval M Φ h q *
        fourierTransform M ψ (indCoset M ((Quotient.out q : idealPow M a) : M) b) y := by
    ext y
    conv_lhs => rw [hΦ_eq]
    rw [fourierTransform_sum M hψ s term hterm y]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact fourierTransform_const_mul M hψ _ (isBruhatSchwartz_indCoset M _ b) y
  rw [hFT_eq]
  exact (haarIntegral_sum M s
    (fun q y => windowEval M Φ h q *
      fourierTransform M ψ (indCoset M ((Quotient.out q : idealPow M a) : M) b) y)
    (fun q _ => (isBruhatSchwartz_fourierTransform_indCoset M hψ _ b).const_mul M _)).1

/-- **Fourier Inversion Theorem** on `C_c^∞(M, ℂ)` for our self-dual Haar measure:
`𝓕_ψ(𝓕_ψ(Φ))(z) = Φ(-z)` for every `Φ ∈ C_c^∞(M, ℂ)` and `z ∈ M`. -/
theorem fourierTransform_fourierTransform {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) (z : M) :
    fourierTransform M ψ (fourierTransform M ψ Φ) z = Φ (-z) := by
  have hsingle : ∀ (x₀ : M) (b : ℤ),
      fourierTransform M ψ (fourierTransform M ψ (indCoset M x₀ b)) z =
        indCoset M x₀ b (-z) := by
    intro x₀ b
    dsimp [fourierTransform]
    have heq : (fun y => haarIntegral M (fun x => indCoset M x₀ b x * ψ (x * y)) * ψ (y * z)) =
        (fun y => haarVol M b * (indCoset M 0 (1 - b) y * ψ (y * (x₀ + z)))) := by
      ext y
      change fourierTransform M ψ (indCoset M x₀ b) y * ψ (y * z) = _
      rw [fourierTransform_indCoset M hψ x₀ b y,
        show x₀ * y = y * x₀ from mul_comm x₀ y, mul_add, AddChar.map_add_eq_mul]
      ring
    rw [heq, haarIntegral_const_mul M (haarVol M b)
      (haarIntegral_idealPow_psi M hψ (1 - b) (x₀ + z)).1,
      (haarIntegral_idealPow_psi M hψ (1 - b) (x₀ + z)).2]
    have hvol : haarVol M b * (indCoset M 0 (1 - (1 - b)) (x₀ + z) * haarVol M (1 - b)) =
        (haarVol M b * haarVol M (1 - b)) * indCoset M 0 b (x₀ + z) := by
      rw [show 1 - (1 - b) = b by omega]
      ring
    rw [hvol, haarVol_mul_dual M b, one_mul]
    classical
    dsimp [indCoset]
    simp only [sub_zero]
    have hiff : x₀ + z ∈ idealPow M b ↔ -z - x₀ ∈ idealPow M b := by
      constructor
      · intro hxz
        have hneg := (idealPow M b).neg_mem hxz
        simpa [sub_eq_add_neg, add_comm] using hneg
      · intro hnz
        have hneg := (idealPow M b).neg_mem hnz
        simpa [sub_eq_add_neg, add_comm] using hneg
    by_cases hxz : x₀ + z ∈ idealPow M b
    · have h1 := hiff.mp hxz
      simp only [hxz, h1, ↓reduceIte]
    · have h1 := mt hiff.mpr hxz
      simp only [hxz, h1, ↓reduceIte]
  obtain ⟨a, b, h⟩ := hΦ
  let s := (fintypeIdealQuot M h.1).elems
  let term (q : IdealQuot M a b) (x : M) : ℂ :=
    windowEval M Φ h q * indCoset M ((Quotient.out q : idealPow M a) : M) b x
  have hterm : ∀ q ∈ s, IsBruhatSchwartz M (term q) := fun q _ =>
    (isBruhatSchwartz_indCoset M _ b).const_mul M _
  have hΦ_eq : Φ = fun x => ∑ q ∈ s, term q x := funext (eq_sum_indCoset_of_adapted M h)
  have hFT_eq : fourierTransform M ψ Φ =
      fun y => ∑ q ∈ s, windowEval M Φ h q *
        fourierTransform M ψ (indCoset M ((Quotient.out q : idealPow M a) : M) b) y := by
    ext y
    conv_lhs => rw [hΦ_eq]
    rw [fourierTransform_sum M hψ s term hterm y]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact fourierTransform_const_mul M hψ _ (isBruhatSchwartz_indCoset M _ b) y
  rw [hFT_eq, fourierTransform_sum M hψ s
    (fun q y => windowEval M Φ h q *
      fourierTransform M ψ (indCoset M ((Quotient.out q : idealPow M a) : M) b) y)
    (fun q _ => (isBruhatSchwartz_fourierTransform_indCoset M hψ _ b).const_mul M _) z]
  conv_rhs => rw [hΦ_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [fourierTransform_const_mul M hψ _
    (isBruhatSchwartz_fourierTransform_indCoset M hψ _ b) z, hsingle]

end BruhatSchwartz

/-! ### 3. Smooth quasi-characters, Tate local functional equation, and Gauss sums -/

section TateFunctionalEquation

variable (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]

/-- Smooth multiplicative quasi-character `θ : Mˣ →* ℂˣ` (trivial on `1 + 𝒫_M^m` for some
`m ≥ 1`). -/
structure SmoothChar where
  toHom : Mˣ →* ℂˣ
  smooth' : ∃ m : ℕ, 1 ≤ m ∧ ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → toHom u = 1

namespace SmoothChar

variable {M}

@[ext]
theorem ext {θ₁ θ₂ : SmoothChar M} (h : θ₁.toHom = θ₂.toHom) : θ₁ = θ₂ := by
  cases θ₁; cases θ₂; cases h; rfl

instance : One (SmoothChar M) where
  one :=
    { toHom := 1
      smooth' := ⟨1, le_rfl, fun _ _ => rfl⟩ }

instance : Mul (SmoothChar M) where
  mul θ₁ θ₂ :=
    { toHom := θ₁.toHom * θ₂.toHom
      smooth' := by
        obtain ⟨m₁, hm₁, h₁⟩ := θ₁.smooth'
        obtain ⟨m₂, hm₂, h₂⟩ := θ₂.smooth'
        refine ⟨max m₁ m₂, le_trans hm₁ (le_max_left _ _), fun u hu => ?_⟩
        change θ₁.toHom u * θ₂.toHom u = 1
        have hu₁ : (u : M) - 1 ∈ idealPow M (m₁ : ℤ) :=
          idealPow_antitone M (Int.ofNat_le.mpr (le_max_left _ _)) hu
        have hu₂ : (u : M) - 1 ∈ idealPow M (m₂ : ℤ) :=
          idealPow_antitone M (Int.ofNat_le.mpr (le_max_right _ _)) hu
        rw [h₁ u hu₁, h₂ u hu₂, mul_one] }

instance : Inv (SmoothChar M) where
  inv θ :=
    { toHom := θ.toHom⁻¹
      smooth' := by
        obtain ⟨m, hm, h⟩ := θ.smooth'
        refine ⟨m, hm, fun u hu => ?_⟩
        change (θ.toHom u)⁻¹ = 1
        rw [h u hu, inv_one] }

instance : CommGroup (SmoothChar M) where
  mul_assoc a b c := ext (MonoidHom.ext fun u => mul_assoc (a.toHom u) (b.toHom u) (c.toHom u))
  one_mul a := ext (MonoidHom.ext fun u => one_mul (a.toHom u))
  mul_one a := ext (MonoidHom.ext fun u => mul_one (a.toHom u))
  inv_mul_cancel a := ext (MonoidHom.ext fun u => inv_mul_cancel (a.toHom u))
  mul_comm a b := ext (MonoidHom.ext fun u => mul_comm (a.toHom u) (b.toHom u))

/-- Extend `θ : SmoothChar M` by `0` at `0 ∈ M` for integration over `M`. -/
def evalM (θ : SmoothChar M) (x : M) : ℂ :=
  open Classical in
  if hx : x = 0 then 0 else ((θ.toHom (Units.mk0 x hx) : ℂˣ) : ℂ)

@[simp]
theorem evalM_zero (θ : SmoothChar M) : θ.evalM 0 = 0 := by
  simp [evalM]

@[simp]
theorem evalM_unit (θ : SmoothChar M) (u : Mˣ) :
    θ.evalM (u : M) = ((θ.toHom u : ℂˣ) : ℂ) := by
  classical
  dsimp [evalM]
  have hne : (u : M) ≠ 0 := u.ne_zero
  simp only [hne, ↓reduceDIte]
  have heq : Units.mk0 (u : M) u.ne_zero = u := Units.ext rfl
  rw [heq]

theorem evalM_mul (θ : SmoothChar M) (x y : M) :
    θ.evalM (x * y) = θ.evalM x * θ.evalM y := by
  classical
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      dsimp [evalM]
      simp only [hxy, hx, hy, ↓reduceDIte]
      have hmk : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
      rw [hmk, map_mul, Units.val_mul]

@[simp]
theorem evalM_inv_unit (θ : SmoothChar M) (u : Mˣ) :
    (θ⁻¹).evalM (u : M) = (((θ.toHom u)⁻¹ : ℂˣ) : ℂ) :=
  evalM_unit (θ⁻¹) u

/-- `θ : SmoothChar M` is ramified if it is non-trivial on `𝒪_Mˣ = unitGroup0 M`. -/
def IsRamified (θ : SmoothChar M) : Prop :=
  ∃ u ∈ unitGroup0 M, θ.toHom u ≠ 1

theorem IsRamified.inv {θ : SmoothChar M} (h : θ.IsRamified) : (θ⁻¹).IsRamified := by
  obtain ⟨u, hu, hne⟩ := h
  refine ⟨u, hu, ?_⟩
  change (θ.toHom u)⁻¹ ≠ 1
  exact inv_ne_one.mpr hne

end SmoothChar

/-- Valuation shell indicator `1_{S_k}(x) = 1_{𝒫_M^k}(x) - 1_{𝒫_M^{k+1}}(x)`. -/
def indShell (k : ℤ) (x : M) : ℂ :=
  indCoset M 0 k x - indCoset M 0 (k + 1) x

theorem indShell_eq_one_of_mem {k : ℤ} {x : M}
    (h1 : x ∈ idealPow M k) (h2 : x ∉ idealPow M (k + 1)) :
    indShell M k x = 1 := by
  classical
  simp [indShell, indCoset, h1, h2]

theorem indShell_eq_zero_of_not_mem {k : ℤ} {x : M} (h1 : x ∉ idealPow M k) :
    indShell M k x = 0 := by
  have h2 : x ∉ idealPow M (k + 1) := fun h => h1 (idealPow_antitone M (by omega) h)
  classical
  simp [indShell, indCoset, h1, h2]

theorem indShell_eq_zero_of_mem_succ {k : ℤ} {x : M} (h2 : x ∈ idealPow M (k + 1)) :
    indShell M k x = 0 := by
  have h1 : x ∈ idealPow M k := idealPow_antitone M (by omega) h2
  classical
  simp [indShell, indCoset, h1, h2]

theorem indShell_ne_zero_iff {k : ℤ} {x : M} :
    indShell M k x ≠ 0 ↔ x ∈ idealPow M k ∧ x ∉ idealPow M (k + 1) := by
  constructor
  · intro hne
    by_cases h1 : x ∈ idealPow M k
    · by_cases h2 : x ∈ idealPow M (k + 1)
      · exact False.elim (hne (indShell_eq_zero_of_mem_succ M h2))
      · exact ⟨h1, h2⟩
    · exact False.elim (hne (indShell_eq_zero_of_not_mem M h1))
  · rintro ⟨h1, h2⟩
    rw [indShell_eq_one_of_mem M h1 h2]
    exact one_ne_zero

theorem ordInt_eq_of_indShell_ne_zero {k : ℤ} {x : M} (h : indShell M k x ≠ 0) :
    ∃ hx : x ≠ 0, ordInt M (Units.mk0 x hx) = k := by
  obtain ⟨h1, h2⟩ := (indShell_ne_zero_iff M).mp h
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (idealPow M (k + 1)).zero_mem
  refine ⟨hx, ?_⟩
  have hge : k ≤ ordInt M (Units.mk0 x hx) := (mem_idealPow_iff_ordInt M hx).mp h1
  have hlt : ¬ k + 1 ≤ ordInt M (Units.mk0 x hx) := (mem_idealPow_iff_ordInt M hx).not.mp h2
  omega

theorem indShell_add_of_mem_succ {k : ℤ} (x : M) {w : M} (hw : w ∈ idealPow M (k + 1)) :
    indShell M k (x + w) = indShell M k x := by
  have hwk : w ∈ idealPow M k := idealPow_antitone M (by omega) hw
  dsimp [indShell]
  rw [(isAdaptedWindow_indCoset_zero M k).2.2 x w hwk,
    (isAdaptedWindow_indCoset_zero M (k + 1)).2.2 x w hw]

theorem indShell_mul_unit (k : ℤ) (c : Mˣ) (x : M) :
    indShell M (k + ordInt M c) ((c : M) * x) = indShell M k x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [mul_zero, indShell_eq_zero_of_mem_succ M (idealPow M _).zero_mem,
      indShell_eq_zero_of_mem_succ M (idealPow M _).zero_mem]
  · let ux : Mˣ := Units.mk0 x hx0
    have hcx0 : (c : M) * x ≠ 0 := mul_ne_zero c.ne_zero hx0
    have hmk : Units.mk0 ((c : M) * x) hcx0 = c * ux := Units.ext rfl
    by_cases hord : ordInt M ux = k
    · obtain ⟨h1, h2⟩ := not_mem_idealPow_succ_of_ordInt M hord
      have hord_cx : ordInt M (c * ux) = k + ordInt M c := by
        rw [ordInt_mul, hord, add_comm]
      obtain ⟨hc1, hc2⟩ := not_mem_idealPow_succ_of_ordInt M hord_cx
      change indShell M (k + ordInt M c) (((c * ux : Mˣ) : M)) = indShell M k ((ux : Mˣ) : M)
      rw [indShell_eq_one_of_mem M hc1 hc2, indShell_eq_one_of_mem M h1 h2]
    · have h_not_shell : indShell M k x = 0 := by
        by_contra hne
        obtain ⟨hx', hord'⟩ := ordInt_eq_of_indShell_ne_zero M hne
        have heq : Units.mk0 x hx' = ux := Units.ext rfl
        exact hord (heq ▸ hord')
      have h_not_cx : indShell M (k + ordInt M c) ((c : M) * x) = 0 := by
        by_contra hne
        obtain ⟨hcx', hord_cx'⟩ := ordInt_eq_of_indShell_ne_zero M hne
        have heq : Units.mk0 ((c : M) * x) hcx' = c * ux := Units.ext rfl
        rw [heq, ordInt_mul] at hord_cx'
        exact hord (by omega)
      rw [h_not_cx, h_not_shell]

theorem isAdaptedWindow_shell_char_of_level {Φ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) (θ : SmoothChar M)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → θ.toHom u = 1) (k : ℤ) :
    IsAdaptedWindow M (fun x => indShell M k x * Φ x * θ.evalM x)
      k (max (k + (m : ℤ)) b) := by
  refine ⟨le_trans (by omega) (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [indShell_eq_zero_of_not_mem M hx, zero_mul, zero_mul]
  · intro x w hw
    have hw_km : w ∈ idealPow M (k + (m : ℤ)) := idealPow_antitone M (le_max_left _ _) hw
    have hw_k1 : w ∈ idealPow M (k + 1) := idealPow_antitone M (by omega) hw_km
    have hw_b : w ∈ idealPow M b := idealPow_antitone M (le_max_right _ _) hw
    dsimp only
    rw [indShell_add_of_mem_succ M x hw_k1, hΦ.2.2 x w hw_b]
    by_cases hs : indShell M k x = 0
    · simp [hs]
    · obtain ⟨hx, hord⟩ := ordInt_eq_of_indShell_ne_zero M hs
      let ux : Mˣ := Units.mk0 x hx
      let y : M := ((ux⁻¹ : Mˣ) : M) * w
      have hy_m : y ∈ idealPow M (m : ℤ) := by
        have hinv : ((ux⁻¹ : Mˣ) : M) ∈ idealPow M (-k) := by
          rw [mem_idealPow_iff_ordInt M (ux⁻¹).ne_zero]
          have heq : Units.mk0 ((ux⁻¹ : Mˣ) : M) (ux⁻¹).ne_zero = ux⁻¹ := Units.ext rfl
          rw [heq, ordInt_inv, hord]
        have hmul := mul_mem_idealPow M hinv hw_km
        rwa [show -k + (k + (m : ℤ)) = (m : ℤ) by omega] at hmul
      have hy_1 : y ∈ idealPow M 1 := idealPow_antitone M (by omega) hy_m
      have hy_lt1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp hy_1
      have h1y_ne : (1 : M) + y ≠ 0 := by
        intro h0
        have hy_neg1 : y = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hy_neg1, norm_neg, norm_one] at hy_lt1
        exact lt_irrefl _ hy_lt1
      let uy : Mˣ := Units.mk0 (1 + y) h1y_ne
      have huy_sub : (uy : M) - 1 ∈ idealPow M (m : ℤ) := by
        change (1 + y) - 1 ∈ idealPow M (m : ℤ)
        simpa using hy_m
      have hθ_uy : θ.evalM (1 + y) = 1 := by
        change θ.evalM (uy : M) = 1
        rw [θ.evalM_unit uy, hm uy huy_sub, Units.val_one]
      have hxw : x + w = x * (1 + y) := by
        change (ux : M) + w = (ux : M) * (1 + ((ux⁻¹ : Mˣ) : M) * w)
        rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hxw, θ.evalM_mul, hθ_uy, mul_one]

theorem isBruhatSchwartz_shell_char {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ)
    (θ : SmoothChar M) (k : ℤ) :
    IsBruhatSchwartz M (fun x => indShell M k x * Φ x * θ.evalM x) := by
  obtain ⟨a, b, h⟩ := hΦ
  obtain ⟨m, hm1, hm⟩ := θ.smooth'
  exact ⟨k, max (k + (m : ℤ)) b, isAdaptedWindow_shell_char_of_level M h θ hm1 hm k⟩

/-- Multiplicative shell integral `q_M^k ∫_{S_k} Φ(x) θ(x) dx`. -/
def shellIntegral (Φ : M → ℂ) (θ : SmoothChar M) (k : ℤ) : ℂ :=
  (resCard M : ℂ) ^ k * haarIntegral M (fun x => indShell M k x * Φ x * θ.evalM x)

theorem shellIntegral_eq_zero_of_lt {Φ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) (θ : SmoothChar M) {k : ℤ} (hk : k < a) :
    shellIntegral M Φ θ k = 0 := by
  dsimp [shellIntegral]
  have heq : (fun x => indShell M k x * Φ x * θ.evalM x) = fun _ => (0 : ℂ) := by
    ext x
    by_cases hs : indShell M k x = 0
    · simp [hs]
    · obtain ⟨_, hnot_k1⟩ := (indShell_ne_zero_iff M).mp hs
      have hnot_a : x ∉ idealPow M a :=
        fun hxa => hnot_k1 (idealPow_antitone M (by omega) hxa)
      simp [hΦ.2.1 x hnot_a]
  rw [heq, haarIntegral_zero, mul_zero]

theorem haarIntegral_unitShell_ramified {θ : SmoothChar M} (hram : θ.IsRamified) :
    haarIntegral M (fun u => indShell M 0 u * θ.evalM u) = 0 := by
  obtain ⟨u₀, hu₀, hθ₀⟩ := hram
  have hord₀ : ordInt M u₀ = 0 := (ordInt_eq_zero_iff M u₀).mpr hu₀
  have heq_f : (fun u => indShell M 0 u * θ.evalM u) =
      (fun u => indShell M 0 u * indCoset M 0 0 u * θ.evalM u) := by
    ext u
    by_cases hs : indShell M 0 u = 0
    · simp [hs]
    · obtain ⟨h0, _⟩ := (indShell_ne_zero_iff M).mp hs
      classical
      simp [indCoset, h0]
  have hBS : IsBruhatSchwartz M (fun u => indShell M 0 u * θ.evalM u) := by
    rw [heq_f]
    exact isBruhatSchwartz_shell_char M (isBruhatSchwartz_indCoset M 0 0) θ 0
  have hscale := (haarIntegral_mul_left M hBS u₀).2
  rw [hord₀, zpow_zero, one_mul] at hscale
  have hmul_fn : (fun u => indShell M 0 ((u₀ : M) * u) * θ.evalM ((u₀ : M) * u)) =
      (fun u => ((θ.toHom u₀ : ℂˣ) : ℂ) * (indShell M 0 u * θ.evalM u)) := by
    ext u
    have hsh := indShell_mul_unit M 0 u₀ u
    rw [hord₀, add_zero] at hsh
    rw [hsh, θ.evalM_mul, θ.evalM_unit u₀]
    ring
  rw [hmul_fn, haarIntegral_const_mul M ((θ.toHom u₀ : ℂˣ) : ℂ) hBS] at hscale
  have hsub : (((θ.toHom u₀ : ℂˣ) : ℂ) - 1) *
      haarIntegral M (fun u => indShell M 0 u * θ.evalM u) = 0 := by
    linear_combination hscale
  have hne : ((θ.toHom u₀ : ℂˣ) : ℂ) - 1 ≠ 0 := by
    intro h0
    apply hθ₀
    exact Units.ext (sub_eq_zero.mp h0)
  exact (mul_eq_zero.mp hsub).resolve_left hne

theorem shellIntegral_eq_zero_of_ge {Φ : M → ℂ} {a b : ℤ}
    (hΦ : IsAdaptedWindow M Φ a b) {θ : SmoothChar M} (hram : θ.IsRamified)
    {k : ℤ} (hk : b ≤ k) :
    shellIntegral M Φ θ k = 0 := by
  dsimp [shellIntegral]
  have heq : (fun x => indShell M k x * Φ x * θ.evalM x) =
      (fun x => Φ 0 * (indShell M k x * θ.evalM x)) := by
    ext x
    by_cases hs : indShell M k x = 0
    · simp [hs]
    · obtain ⟨h1, _⟩ := (indShell_ne_zero_iff M).mp hs
      have hxb : x ∈ idealPow M b := idealPow_antitone M hk h1
      have hΦx : Φ x = Φ 0 := by simpa using hΦ.2.2 0 x hxb
      rw [hΦx]
      ring
  have hBS_unit : IsBruhatSchwartz M (fun u => indShell M 0 u * θ.evalM u) := by
    have heq0 : (fun u => indShell M 0 u * θ.evalM u) =
        (fun u => indShell M 0 u * indCoset M 0 0 u * θ.evalM u) := by
      ext u
      by_cases hs : indShell M 0 u = 0
      · simp [hs]
      · obtain ⟨h0, _⟩ := (indShell_ne_zero_iff M).mp hs
        classical
        simp [indCoset, h0]
    rw [heq0]
    exact isBruhatSchwartz_shell_char M (isBruhatSchwartz_indCoset M 0 0) θ 0
  let πk : Mˣ := (unifUnit M) ^ k
  have hord_πk : ordInt M πk = k := by
    change ordInt M ((unifUnit M) ^ k) = k
    rw [ordInt_zpow, ordInt_unifUnit, mul_one]
  have hBS_k : IsBruhatSchwartz M (fun x => indShell M k x * θ.evalM x) := by
    have heqk : (fun x => indShell M k x * θ.evalM x) =
        (fun x => indShell M k x * indCoset M 0 k x * θ.evalM x) := by
      ext x
      by_cases hs : indShell M k x = 0
      · simp [hs]
      · obtain ⟨h1, _⟩ := (indShell_ne_zero_iff M).mp hs
        classical
        simp [indCoset, h1]
    rw [heqk]
    exact isBruhatSchwartz_shell_char M (isBruhatSchwartz_indCoset M 0 k) θ k
  have hscale := (haarIntegral_mul_left M hBS_k πk).2
  have hmul_fn : (fun u => indShell M k ((πk : M) * u) * θ.evalM ((πk : M) * u)) =
      (fun u => ((θ.toHom πk : ℂˣ) : ℂ) * (indShell M 0 u * θ.evalM u)) := by
    ext u
    have hsh := indShell_mul_unit M 0 πk u
    rw [hord_πk, zero_add] at hsh
    rw [hsh, θ.evalM_mul, θ.evalM_unit πk]
    ring
  rw [hmul_fn, haarIntegral_const_mul M ((θ.toHom πk : ℂˣ) : ℂ) hBS_unit,
    haarIntegral_unitShell_ramified M hram, mul_zero, hord_πk] at hscale
  have hk0 : haarIntegral M (fun x => indShell M k x * θ.evalM x) = 0 :=
    (mul_eq_zero.mp hscale.symm).resolve_left (zpow_ne_zero k (resCard_ne_zero M))
  rw [heq, haarIntegral_const_mul M (Φ 0) hBS_k, hk0, mul_zero, mul_zero]

/-- Tate's local zeta integral `Z(X, Φ, θ)` in the algebraic variable `X = q_M^{-s} ∈ ℂˣ`. -/
def tateZeta (X : ℂˣ) (Φ : M → ℂ) (θ : SmoothChar M) : ℂ :=
  ∑ᶠ k : ℤ, ((X : ℂ) ^ k) * shellIntegral M Φ θ k

theorem tateZeta_eq_sum_Ico {X : ℂˣ} {Φ : M → ℂ} {θ : SmoothChar M}
    (hram : θ.IsRamified) {a b : ℤ} (hΦ : IsAdaptedWindow M Φ a b) :
    tateZeta M X Φ θ = ∑ k ∈ Finset.Ico a b, ((X : ℂ) ^ k) * shellIntegral M Φ θ k := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  rw [Finset.coe_Ico, Set.mem_Ico]
  constructor
  · by_contra! hlt
    exact hk (by rw [shellIntegral_eq_zero_of_lt M hΦ θ hlt, mul_zero])
  · by_contra! hge
    exact hk (by rw [shellIntegral_eq_zero_of_ge M hΦ hram hge, mul_zero])

theorem tateZeta_indCoset_zero {X : ℂˣ} {θ : SmoothChar M} (hram : θ.IsRamified) (k : ℤ) :
    tateZeta M X (indCoset M 0 k) θ = 0 := by
  rw [tateZeta_eq_sum_Ico M hram (isAdaptedWindow_indCoset_zero M k)]
  simp

theorem tateZeta_add {X : ℂˣ} {Φ Ψ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) (hΨ : IsBruhatSchwartz M Ψ)
    {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateZeta M X (fun x => Φ x + Ψ x) θ = tateZeta M X Φ θ + tateZeta M X Ψ θ := by
  obtain ⟨a₁, b₁, h₁⟩ := hΦ
  obtain ⟨a₂, b₂, h₂⟩ := hΨ
  let a := min a₁ a₂
  let b := max b₁ b₂
  have h₁' := h₁.mono M (min_le_left a₁ a₂) (le_max_left b₁ b₂)
  have h₂' := h₂.mono M (min_le_right a₁ a₂) (le_max_right b₁ b₂)
  rw [tateZeta_eq_sum_Ico M hram (h₁'.add M h₂'),
    tateZeta_eq_sum_Ico M hram h₁', tateZeta_eq_sum_Ico M hram h₂', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [shellIntegral]
  have heq : (fun x => indShell M k x * (Φ x + Ψ x) * θ.evalM x) =
      (fun x => indShell M k x * Φ x * θ.evalM x + indShell M k x * Ψ x * θ.evalM x) := by
    ext x; ring
  rw [heq, haarIntegral_add M (isBruhatSchwartz_shell_char M ⟨a, b, h₁'⟩ θ k)
    (isBruhatSchwartz_shell_char M ⟨a, b, h₂'⟩ θ k)]
  ring

theorem tateZeta_const_mul {X : ℂˣ} (c : ℂ) {Φ : M → ℂ}
    (hΦ : IsBruhatSchwartz M Φ) {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateZeta M X (fun x => c * Φ x) θ = c * tateZeta M X Φ θ := by
  obtain ⟨a, b, h⟩ := hΦ
  rw [tateZeta_eq_sum_Ico M hram (h.const_mul M c),
    tateZeta_eq_sum_Ico M hram h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [shellIntegral]
  have heq : (fun x => indShell M k x * (c * Φ x) * θ.evalM x) =
      (fun x => c * (indShell M k x * Φ x * θ.evalM x)) := by
    ext x; ring
  rw [heq, haarIntegral_const_mul M c (isBruhatSchwartz_shell_char M ⟨a, b, h⟩ θ k)]
  ring

theorem tateZeta_sum {X : ℂˣ} {ι : Type*} (s : Finset ι) (f : ι → M → ℂ)
    (hf : ∀ i ∈ s, IsBruhatSchwartz M (f i))
    {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateZeta M X (fun x => ∑ i ∈ s, f i x) θ = ∑ i ∈ s, tateZeta M X (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun x : M => ∑ i ∈ (∅ : Finset ι), f i x) = fun _ => (0 : ℂ) := by
      ext x; simp
    rw [hzero, Finset.sum_empty,
      tateZeta_eq_sum_Ico M hram (isAdaptedWindow_zero M 0 0 le_rfl)]
    simp
  | @insert i₀ s hi₀ ih =>
    have hf₀ := hf i₀ (Finset.mem_insert_self i₀ s)
    have hfs : ∀ i ∈ s, IsBruhatSchwartz M (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hBS_s := (haarIntegral_sum M s f hfs).1
    have heq : (fun x => ∑ i ∈ insert i₀ s, f i x) =
        (fun x => f i₀ x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert hi₀
    rw [heq, Finset.sum_insert hi₀, tateZeta_add M hf₀ hBS_s hram, ih hfs]

theorem tateZeta_neg {X : ℂˣ} {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ)
    {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateZeta M X (fun x => Φ (-x)) θ = ((θ.toHom (-1) : ℂˣ) : ℂ) * tateZeta M X Φ θ := by
  obtain ⟨a, b, h⟩ := hΦ
  have hneg : IsAdaptedWindow M (fun x => Φ (-x)) a b :=
    ⟨h.1, fun x hx => h.2.1 (-x) (fun hnx => hx (by simpa using (idealPow M a).neg_mem hnx)),
      fun x y hy => by dsimp only; rw [neg_add]; exact h.2.2 (-x) (-y) ((idealPow M b).neg_mem hy)⟩
  rw [tateZeta_eq_sum_Ico M hram hneg, tateZeta_eq_sum_Ico M hram h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [shellIntegral]
  have hBS_k := isBruhatSchwartz_shell_char M ⟨a, b, h⟩ θ k
  rw [← (haarIntegral_neg M hBS_k).2]
  have heq : (fun x => indShell M k x * Φ (-x) * θ.evalM x) =
      (fun x => ((θ.toHom (-1) : ℂˣ) : ℂ) * (indShell M k (-x) * Φ (-x) * θ.evalM (-x))) := by
    ext x
    have hsh : indShell M k (-x) = indShell M k x := by
      have hm := indShell_mul_unit M k (-1 : Mˣ) x
      have hord : ordInt M (-1 : Mˣ) = 0 :=
        (ordInt_eq_zero_iff M (-1 : Mˣ)).mpr (by simp)
      rw [hord, add_zero] at hm
      simpa using hm
    have hθ : θ.evalM x = ((θ.toHom (-1) : ℂˣ) : ℂ) * θ.evalM (-x) := by
      have hm := θ.evalM_mul ((-1 : Mˣ) : M) (-x)
      rw [θ.evalM_unit (-1 : Mˣ)] at hm
      simpa using hm
    rw [hsh, hθ]
    ring
  rw [heq, haarIntegral_const_mul M ((θ.toHom (-1) : ℂˣ) : ℂ) (haarIntegral_neg M hBS_k).1]
  ring

/-- Dual algebraic Tate variable `dualX M X = (q_M * X)⁻¹` (`q_M^{-(1 - s)}`). -/
def dualX (X : ℂˣ) : ℂˣ :=
  (Units.mk0 (resCard M : ℂ) (resCard_ne_zero M))⁻¹ * X⁻¹

@[simp]
theorem val_dualX (X : ℂˣ) : ((dualX M X : ℂˣ) : ℂ) = (resCard M : ℂ)⁻¹ * (X : ℂ)⁻¹ := by
  simp [dualX]

@[simp]
theorem dualX_dualX (X : ℂˣ) : dualX M (dualX M X) = X := by
  apply Units.ext
  rw [val_dualX, val_dualX, mul_inv, inv_inv, inv_inv]
  calc
    (resCard M : ℂ)⁻¹ * ((resCard M : ℂ) * (X : ℂ))
      = ((resCard M : ℂ)⁻¹ * (resCard M : ℂ)) * (X : ℂ) := by ring
    _ = (X : ℂ) := by rw [inv_mul_cancel₀ (resCard_ne_zero M), one_mul]

/-- Shell kernel `I_l(θ, ψ) = ∫_{S_l} ψ(w) θ⁻¹(w) dw` governing the ramified Tate local factor. -/
def psiShellIntegral (ψ : AddChar M ℂ) (θ : SmoothChar M) (l : ℤ) : ℂ :=
  haarIntegral M (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w)

theorem isBruhatSchwartz_psiShell (ψ : AddChar M ℂ) (hψ : IsLevelOneChar M ψ)
    (θ : SmoothChar M) (l : ℤ) :
    IsBruhatSchwartz M (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w) := by
  obtain ⟨m, hm1, hm⟩ := (θ⁻¹).smooth'
  refine ⟨l, max (l + (m : ℤ)) 1, ?_⟩
  have hψ_adapt : IsAdaptedWindow M (fun w => indCoset M 0 l w * ψ w) l (max l 1) := by
    refine ⟨le_max_left _ _, fun w hw => by simp [indCoset, hw], fun w z hz => ?_⟩
    have hzl : z ∈ idealPow M l := idealPow_antitone M (le_max_left _ _) hz
    have hz1 : z ∈ idealPow M 1 := idealPow_antitone M (le_max_right _ _) hz
    dsimp only
    rw [(isAdaptedWindow_indCoset_zero M l).2.2 w z hzl, AddChar.map_add_eq_mul,
      hψ.1 z ((mem_idealPow_one_iff M).mp hz1), mul_one]
  have hmain := isAdaptedWindow_shell_char_of_level M hψ_adapt (θ⁻¹) hm1 hm l
  have heq : (fun w => indShell M l w * (indCoset M 0 l w * ψ w) * (θ⁻¹).evalM w) =
      (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w) := by
    ext w
    by_cases hs : indShell M l w = 0
    · simp [hs]
    · obtain ⟨h1, _⟩ := (indShell_ne_zero_iff M).mp hs
      classical
      simp [indCoset, h1, mul_assoc]
  rw [← heq]
  exact hmain.mono M le_rfl (max_le (le_max_left _ _) (max_le (by omega) (le_max_right _ _)))

theorem psiShellIntegral_eq_zero_of_pos {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {θ : SmoothChar M} (hram : θ.IsRamified) {l : ℤ} (hl : 1 ≤ l) :
    psiShellIntegral M ψ θ l = 0 := by
  dsimp [psiShellIntegral]
  have heq : (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w) =
      (fun w => indShell M l w * indCoset M 0 1 w * (θ⁻¹).evalM w) := by
    ext w
    by_cases hs : indShell M l w = 0
    · simp [hs]
    · obtain ⟨h1, _⟩ := (indShell_ne_zero_iff M).mp hs
      have hw1 : w ∈ idealPow M 1 := idealPow_antitone M hl h1
      rw [hψ.1 w ((mem_idealPow_one_iff M).mp hw1)]
      classical
      simp [indCoset, hw1]
  rw [heq]
  have hsh0 := shellIntegral_eq_zero_of_ge M (isAdaptedWindow_indCoset_zero M 1) hram.inv hl
  exact (mul_eq_zero.mp hsh0).resolve_left (zpow_ne_zero l (resCard_ne_zero M))

theorem psiShellIntegral_eq_zero_of_le_neg {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    {θ : SmoothChar M} {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → θ.toHom u = 1)
    {l : ℤ} (hl : l ≤ -(m : ℤ)) :
    psiShellIntegral M ψ θ l = 0 := by
  obtain ⟨y₀, hy₀_le, hy₀_ne⟩ := hψ.2
  have hy₀_mem0 : y₀ ∈ idealPow M 0 := (mem_idealPow_zero_iff M).mpr hy₀_le
  have hy₀_mem_l1 : y₀ ∈ idealPow M (l + 1) := idealPow_antitone M (by omega) hy₀_mem0
  have hBS := isBruhatSchwartz_psiShell M ψ hψ θ l
  have htr := (haarIntegral_add_right M hBS y₀).2
  have heq : (fun w => indShell M l (w + y₀) * ψ (w + y₀) * (θ⁻¹).evalM (w + y₀)) =
      (fun w => ψ y₀ * (indShell M l w * ψ w * (θ⁻¹).evalM w)) := by
    ext w
    rw [indShell_add_of_mem_succ M w hy₀_mem_l1, AddChar.map_add_eq_mul]
    by_cases hs : indShell M l w = 0
    · simp [hs]
    · obtain ⟨hw, hord⟩ := ordInt_eq_of_indShell_ne_zero M hs
      let uw : Mˣ := Units.mk0 w hw
      let z : M := ((uw⁻¹ : Mˣ) : M) * y₀
      have hz_m : z ∈ idealPow M (m : ℤ) := by
        have hinv : ((uw⁻¹ : Mˣ) : M) ∈ idealPow M (-l) := by
          rw [mem_idealPow_iff_ordInt M (uw⁻¹).ne_zero]
          have heq' : Units.mk0 ((uw⁻¹ : Mˣ) : M) (uw⁻¹).ne_zero = uw⁻¹ := Units.ext rfl
          rw [heq', ordInt_inv, hord]
        have hmul := mul_mem_idealPow M hinv hy₀_mem0
        rw [add_zero] at hmul
        exact idealPow_antitone M (by omega) hmul
      have hz_lt1 : ‖z‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hz_m)
      have h1z_ne : (1 : M) + z ≠ 0 := by
        intro h0
        have hz_neg1 : z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hz_neg1, norm_neg, norm_one] at hz_lt1
        exact lt_irrefl _ hz_lt1
      let uz : Mˣ := Units.mk0 (1 + z) h1z_ne
      have huz_sub : (uz : M) - 1 ∈ idealPow M (m : ℤ) := by
        change (1 + z) - 1 ∈ idealPow M (m : ℤ)
        simpa using hz_m
      have hθz : (θ⁻¹).evalM (1 + z) = 1 := by
        change (θ⁻¹).evalM (uz : M) = 1
        rw [SmoothChar.evalM_inv_unit, hm uz huz_sub, inv_one, Units.val_one]
      have hwy : w + y₀ = w * (1 + z) := by
        change (uw : M) + y₀ = (uw : M) * (1 + ((uw⁻¹ : Mˣ) : M) * y₀)
        rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hwy, (θ⁻¹).evalM_mul, hθz, mul_one]
      ring
  rw [heq, haarIntegral_const_mul M (ψ y₀) hBS] at htr
  dsimp [psiShellIntegral]
  have hsub : (ψ y₀ - 1) * haarIntegral M (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w) = 0 := by
    linear_combination htr
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hy₀_ne)

/-- Ramified Tate local factor `γ_ram(X, θ, ψ)` (`= ε(s, θ, ψ)` for `X = q_M^{-s}`). -/
def tateGammaRam (ψ : AddChar M ℂ) (X : ℂˣ) (θ : SmoothChar M) : ℂ :=
  ∑ᶠ l : ℤ, ((X : ℂ) ^ (-l)) * psiShellIntegral M ψ θ l

theorem tateGammaRam_eq_sum_Icc {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} (hram : θ.IsRamified)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → θ.toHom u = 1) :
    tateGammaRam M ψ X θ =
      ∑ l ∈ Finset.Icc (1 - (m : ℤ)) 0, ((X : ℂ) ^ (-l)) * psiShellIntegral M ψ θ l := by
  apply finsum_eq_sum_of_support_subset
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_Icc, Set.mem_Icc]
  constructor
  · by_contra! hlt
    exact hl (by rw [psiShellIntegral_eq_zero_of_le_neg M hψ hm1 hm (by omega), mul_zero])
  · by_contra! hgt
    exact hl (by rw [psiShellIntegral_eq_zero_of_pos M hψ hram (by omega), mul_zero])

private theorem tateZeta_indCoset_away_zero (X : ℂˣ) {θ : SmoothChar M}
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → θ.toHom u = 1)
    (u₀ : Mˣ) {N : ℤ} (hN : ordInt M u₀ + (m : ℤ) ≤ N) :
    tateZeta M X (indCoset M (u₀ : M) N) θ =
      ((X : ℂ) ^ (ordInt M u₀)) * ((resCard M : ℂ) ^ (ordInt M u₀)) *
        ((θ.toHom u₀ : ℂˣ) : ℂ) * haarVol M N := by
  let k := ordInt M u₀
  have h_only_k : ∀ j : ℤ, j ≠ k → shellIntegral M (indCoset M (u₀ : M) N) θ j = 0 := by
    intro j hj
    dsimp [shellIntegral]
    have heq : (fun x => indShell M j x * indCoset M (u₀ : M) N x * θ.evalM x) =
        fun _ => (0 : ℂ) := by
      ext x
      by_cases hcos : x - (u₀ : M) ∈ idealPow M N
      · have hxk1 : x - (u₀ : M) ∈ idealPow M (k + 1) :=
          idealPow_antitone M (by omega) hcos
        have hx_eq : x = (u₀ : M) + (x - (u₀ : M)) := by abel
        obtain ⟨hu1, hu2⟩ := not_mem_idealPow_succ_of_ordInt M (rfl : ordInt M u₀ = k)
        have hsh_k : indShell M k x = 1 := by
          rw [hx_eq, indShell_add_of_mem_succ M (u₀ : M) hxk1]
          exact indShell_eq_one_of_mem M hu1 hu2
        obtain ⟨hx0, hord_x⟩ := ordInt_eq_of_indShell_ne_zero M (hsh_k.trans_ne one_ne_zero)
        have hsh_j : indShell M j x = 0 := by
          by_contra hne
          obtain ⟨hx0', hord_j⟩ := ordInt_eq_of_indShell_ne_zero M hne
          have heq_u : Units.mk0 x hx0' = Units.mk0 x hx0 := Units.ext rfl
          exact hj (hord_j.symm.trans (heq_u ▸ hord_x))
        simp [hsh_j]
      · classical
        simp [indCoset, hcos]
    rw [heq, haarIntegral_zero, mul_zero]
  have h_at_k : shellIntegral M (indCoset M (u₀ : M) N) θ k =
      ((resCard M : ℂ) ^ k) * ((θ.toHom u₀ : ℂˣ) : ℂ) * haarVol M N := by
    dsimp [shellIntegral]
    have heq : (fun x => indShell M k x * indCoset M (u₀ : M) N x * θ.evalM x) =
        (fun x => ((θ.toHom u₀ : ℂˣ) : ℂ) * indCoset M (u₀ : M) N x) := by
      ext x
      by_cases hcos : x - (u₀ : M) ∈ idealPow M N
      · have hxk1 : x - (u₀ : M) ∈ idealPow M (k + 1) :=
          idealPow_antitone M (by omega) hcos
        have hx_eq : x = (u₀ : M) + (x - (u₀ : M)) := by abel
        obtain ⟨hu1, hu2⟩ := not_mem_idealPow_succ_of_ordInt M (rfl : ordInt M u₀ = k)
        have hsh_k : indShell M k x = 1 := by
          rw [hx_eq, indShell_add_of_mem_succ M (u₀ : M) hxk1]
          exact indShell_eq_one_of_mem M hu1 hu2
        let y : M := ((u₀⁻¹ : Mˣ) : M) * (x - (u₀ : M))
        have hy_m : y ∈ idealPow M (m : ℤ) := by
          have hinv : ((u₀⁻¹ : Mˣ) : M) ∈ idealPow M (-k) := by
            rw [mem_idealPow_iff_ordInt M (u₀⁻¹).ne_zero]
            have heq' : Units.mk0 ((u₀⁻¹ : Mˣ) : M) (u₀⁻¹).ne_zero = u₀⁻¹ := Units.ext rfl
            rw [heq', ordInt_inv]
          have hmul := mul_mem_idealPow M hinv hcos
          exact idealPow_antitone M (by omega) hmul
        have hy_lt1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hy_m)
        have h1y_ne : (1 : M) + y ≠ 0 := by
          intro h0
          have hy_neg1 : y = -1 := eq_neg_of_add_eq_zero_right h0
          rw [hy_neg1, norm_neg, norm_one] at hy_lt1
          exact lt_irrefl _ hy_lt1
        let uy : Mˣ := Units.mk0 (1 + y) h1y_ne
        have huy_sub : (uy : M) - 1 ∈ idealPow M (m : ℤ) := by
          change (1 + y) - 1 ∈ idealPow M (m : ℤ)
          simpa using hy_m
        have hθy : θ.evalM (1 + y) = 1 := by
          change θ.evalM (uy : M) = 1
          rw [θ.evalM_unit uy, hm uy huy_sub, Units.val_one]
        have hx_mul : x = (u₀ : M) * (1 + y) := by
          change x = (u₀ : M) * (1 + ((u₀⁻¹ : Mˣ) : M) * (x - (u₀ : M)))
          rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
          abel
        rw [hsh_k, one_mul, hx_mul, θ.evalM_mul, θ.evalM_unit u₀, hθy, mul_one, mul_comm]
      · classical
        simp [indCoset, hcos]
    rw [heq, haarIntegral_const_mul M ((θ.toHom u₀ : ℂˣ) : ℂ)
      (isBruhatSchwartz_indCoset M (u₀ : M) N), haarIntegral_indCoset]
    ring
  dsimp [tateZeta]
  rw [finsum_eq_single _ k (fun j hj => by rw [h_only_k j hj, mul_zero]), h_at_k]
  ring

private theorem tate_functional_equation_indCoset {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} (hram : θ.IsRamified)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → θ.toHom u = 1)
    (u₀ : Mˣ) {N : ℤ} (hN : ordInt M u₀ + (m : ℤ) < N) :
    tateZeta M (dualX M X) (fourierTransform M ψ (indCoset M (u₀ : M) N)) (θ⁻¹) =
      tateGammaRam M ψ X θ * tateZeta M X (indCoset M (u₀ : M) N) θ := by
  let k := ordInt M u₀
  have hRHS_Z := tateZeta_indCoset_away_zero M X hm1 hm u₀ hN.le
  have hFT_eq : fourierTransform M ψ (indCoset M (u₀ : M) N) =
      fun y => haarVol M N * (ψ ((u₀ : M) * y) * indCoset M 0 (1 - N) y) := by
    ext y
    rw [fourierTransform_indCoset M hψ (u₀ : M) N y]
    ring
  have hAdapt : IsAdaptedWindow M (fun y => ψ ((u₀ : M) * y) * indCoset M 0 (1 - N) y)
      (1 - N) (max (1 - N) (1 - k)) := by
    refine ⟨le_max_left _ _, fun y hy => by simp [indCoset, hy], fun y w hw => ?_⟩
    have hw1N : w ∈ idealPow M (1 - N) := idealPow_antitone M (le_max_left _ _) hw
    have hw1k : w ∈ idealPow M (1 - k) := idealPow_antitone M (le_max_right _ _) hw
    have hu₀_mem : (u₀ : M) ∈ idealPow M k := (not_mem_idealPow_succ_of_ordInt M rfl).1
    have huw : (u₀ : M) * w ∈ idealPow M 1 := by
      simpa [show k + (1 - k) = 1 by omega] using mul_mem_idealPow M hu₀_mem hw1k
    dsimp only
    rw [(isAdaptedWindow_indCoset_zero M (1 - N)).2.2 y w hw1N,
      mul_add, AddChar.map_add_eq_mul, hψ.1 _ ((mem_idealPow_one_iff M).mp huw), mul_one]
  rw [hFT_eq, tateZeta_const_mul M (haarVol M N) ⟨_, _, hAdapt⟩ hram.inv,
    tateZeta_eq_sum_Ico M hram.inv hAdapt]
  have hb_eq : max (1 - N) (1 - k) = 1 - k := max_eq_right (by omega)
  rw [hb_eq]
  -- Evaluate each shell integral for `1 - N ≤ j < 1 - k` by substituting `y = u₀⁻¹ * w` (`l = j + k`)
  have hshell_j : ∀ j ∈ Finset.Ico (1 - N) (1 - k),
      (((dualX M X : ℂˣ) : ℂ) ^ j) *
        shellIntegral M (fun y => ψ ((u₀ : M) * y) * indCoset M 0 (1 - N) y) (θ⁻¹) j =
        ((X : ℂ) ^ k) * ((resCard M : ℂ) ^ k) * ((θ.toHom u₀ : ℂˣ) : ℂ) *
          (((X : ℂ) ^ (-(j + k))) * psiShellIntegral M ψ θ (j + k)) := by
    intro j hj
    have hj_ge : 1 - N ≤ j := (Finset.mem_Ico.mp hj).1
    dsimp [shellIntegral]
    have heq_j : (fun y => indShell M j y * (ψ ((u₀ : M) * y) * indCoset M 0 (1 - N) y) *
        (θ⁻¹).evalM y) =
        (fun y => indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y) := by
      ext y
      by_cases hs : indShell M j y = 0
      · simp [hs]
      · obtain ⟨h1, _⟩ := (indShell_ne_zero_iff M).mp hs
        have hy1N : y ∈ idealPow M (1 - N) := idealPow_antitone M hj_ge h1
        classical
        simp [indCoset, hy1N]
    rw [heq_j]
    let l := j + k
    have hBS_l := isBruhatSchwartz_psiShell M ψ hψ θ l
    have hscale := (haarIntegral_mul_left M hBS_l u₀).2
    have hfn_l : (fun y => indShell M l ((u₀ : M) * y) * ψ ((u₀ : M) * y) *
        (θ⁻¹).evalM ((u₀ : M) * y)) =
        (fun y => (((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) *
          (indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y)) := by
      ext y
      have hsh : indShell M l ((u₀ : M) * y) = indShell M j y :=
        indShell_mul_unit M j u₀ y
      rw [hsh, (θ⁻¹).evalM_mul, SmoothChar.evalM_inv_unit]
      ring
    have hBS_j : IsBruhatSchwartz M
        (fun y => indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y) := by
      rw [← heq_j]
      exact isBruhatSchwartz_shell_char M ⟨_, _, hAdapt⟩ (θ⁻¹) j
    rw [hfn_l, haarIntegral_const_mul M (((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) hBS_j] at hscale
    have hI_j : haarIntegral M (fun y => indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y) =
        ((θ.toHom u₀ : ℂˣ) : ℂ) * ((resCard M : ℂ) ^ k) * psiShellIntegral M ψ θ l := by
      dsimp [psiShellIntegral]
      calc
        haarIntegral M (fun y => indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y)
          = ((θ.toHom u₀ : ℂˣ) : ℂ) *
              ((((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) *
                haarIntegral M (fun y => indShell M j y * ψ ((u₀ : M) * y) * (θ⁻¹).evalM y)) := by
              rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        _ = ((θ.toHom u₀ : ℂˣ) : ℂ) * ((resCard M : ℂ) ^ k) *
              haarIntegral M (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w) := by
              rw [hscale]
              ring
    rw [hI_j, val_dualX, mul_zpow, inv_zpow, inv_zpow]
    have hq_cancel : ((resCard M : ℂ) ^ j)⁻¹ * (resCard M : ℂ) ^ j = 1 :=
      inv_mul_cancel₀ (zpow_ne_zero j (resCard_ne_zero M))
    have hX_split : ((X : ℂ) ^ j)⁻¹ = ((X : ℂ) ^ k) * ((X : ℂ) ^ (-(j + k))) := by
      rw [← zpow_neg, ← zpow_add₀ X.ne_zero, show k + -(j + k) = -j by omega]
    calc
      (((resCard M : ℂ) ^ j)⁻¹ * ((X : ℂ) ^ j)⁻¹) *
          ((resCard M : ℂ) ^ j *
            (((θ.toHom u₀ : ℂˣ) : ℂ) * (resCard M : ℂ) ^ k * psiShellIntegral M ψ θ l))
        = (((resCard M : ℂ) ^ j)⁻¹ * (resCard M : ℂ) ^ j) * ((X : ℂ) ^ j)⁻¹ *
            ((resCard M : ℂ) ^ k) * ((θ.toHom u₀ : ℂˣ) : ℂ) * psiShellIntegral M ψ θ l := by
            ring
      _ = ((X : ℂ) ^ k) * ((resCard M : ℂ) ^ k) * ((θ.toHom u₀ : ℂˣ) : ℂ) *
            (((X : ℂ) ^ (-(j + k))) * psiShellIntegral M ψ θ (j + k)) := by
            rw [hq_cancel, one_mul, hX_split]
            dsimp [l]
            ring
  rw [Finset.sum_congr rfl hshell_j, ← Finset.mul_sum]
  have hsum_shift :
      ∑ j ∈ Finset.Ico (1 - N) (1 - k), ((X : ℂ) ^ (-(j + k))) * psiShellIntegral M ψ θ (j + k) =
        tateGammaRam M ψ X θ := by
    rw [tateGammaRam_eq_sum_Icc M hψ X hram hm1 hm]
    have hbij : ∑ j ∈ Finset.Ico (1 - N) (1 - k),
        ((X : ℂ) ^ (-(j + k))) * psiShellIntegral M ψ θ (j + k) =
        ∑ l ∈ Finset.Icc (1 - N + k) 0, ((X : ℂ) ^ (-l)) * psiShellIntegral M ψ θ l := by
      refine Finset.sum_bij (fun j _ => j + k) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ _ j₂ _ h12; omega
      · intro l hl
        rw [Finset.mem_Icc] at hl
        refine ⟨l - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    symm
    refine Finset.sum_subset (fun l hl => ?_) (fun l hl hnot => ?_)
    · rw [Finset.mem_Icc] at hl ⊢
      omega
    · rw [Finset.mem_Icc] at hl hnot
      have hle_m : l ≤ -(m : ℤ) := by omega
      rw [psiShellIntegral_eq_zero_of_le_neg M hψ hm1 hm hle_m, mul_zero]
  rw [hsum_shift, hRHS_Z]
  ring

/-- **Tate's Local Functional Equation** for all ramified smooth quasi-characters `θ` of `Mˣ`
and all test functions `Φ ∈ C_c^∞(M, ℂ)`:
`Z((q_M X)⁻¹, 𝓕_ψ(Φ), θ⁻¹) = γ_ram(X, θ, ψ) * Z(X, Φ, θ)`. -/
theorem tate_functional_equation {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} (hram : θ.IsRamified)
    {Φ : M → ℂ} (hΦ : IsBruhatSchwartz M Φ) :
    tateZeta M (dualX M X) (fourierTransform M ψ Φ) (θ⁻¹) =
      tateGammaRam M ψ X θ * tateZeta M X Φ θ := by
  classical
  obtain ⟨a, b, h⟩ := hΦ
  obtain ⟨m, hm1, hm⟩ := θ.smooth'
  -- Subtract central ball `Φ 0 * indCoset M 0 b` so the remainder `Φ₀` vanishes on `𝒫_M^b`
  let Φ₀ : M → ℂ := fun x => Φ x - Φ 0 * indCoset M 0 b x
  have hAdapt_b : IsAdaptedWindow M (indCoset M 0 b) a b :=
    (isAdaptedWindow_indCoset_zero M b).mono M h.1 le_rfl
  have hAdapt₀ : IsAdaptedWindow M Φ₀ a b := h.sub M (hAdapt_b.const_mul M (Φ 0))
  have hΦ_split : Φ = fun x => Φ₀ x + Φ 0 * indCoset M 0 b x := by
    ext x; dsimp [Φ₀]; ring
  have hZ_ball : tateZeta M X (fun x => Φ 0 * indCoset M 0 b x) θ = 0 := by
    rw [tateZeta_const_mul M (Φ 0) (isBruhatSchwartz_indCoset M 0 b) hram,
      tateZeta_indCoset_zero M hram b, mul_zero]
  have hFT_ball : tateZeta M (dualX M X)
      (fourierTransform M ψ (fun x => Φ 0 * indCoset M 0 b x)) (θ⁻¹) = 0 := by
    have heq : fourierTransform M ψ (fun x => Φ 0 * indCoset M 0 b x) =
        fun y => (Φ 0 * haarVol M b) * indCoset M 0 (1 - b) y := by
      ext y
      rw [fourierTransform_const_mul M hψ (Φ 0) (isBruhatSchwartz_indCoset M 0 b) y,
        fourierTransform_indCoset M hψ 0 b y, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_assoc]
    rw [heq, tateZeta_const_mul M (Φ 0 * haarVol M b) (isBruhatSchwartz_indCoset M 0 (1 - b))
      hram.inv, tateZeta_indCoset_zero M hram.inv (1 - b), mul_zero]
  have hFT_split : fourierTransform M ψ Φ =
      fun y => fourierTransform M ψ Φ₀ y +
        fourierTransform M ψ (fun x => Φ 0 * indCoset M 0 b x) y := by
    ext y
    conv_lhs => rw [hΦ_split]
    exact fourierTransform_add M ψ hψ ⟨a, b, hAdapt₀⟩
      ((isBruhatSchwartz_indCoset M 0 b).const_mul M (Φ 0))
      (isBruhatSchwartz_mul_psi M hψ ⟨a, b, hAdapt₀⟩)
      (isBruhatSchwartz_mul_psi M hψ ((isBruhatSchwartz_indCoset M 0 b).const_mul M (Φ 0))) y
  rw [hFT_split, tateZeta_add M (isBruhatSchwartz_fourierTransform M hψ ⟨a, b, hAdapt₀⟩)
      (isBruhatSchwartz_fourierTransform M hψ
        ((isBruhatSchwartz_indCoset M 0 b).const_mul M (Φ 0))) hram.inv,
    hFT_ball, add_zero]
  conv_rhs =>
    rw [hΦ_split, tateZeta_add M ⟨a, b, hAdapt₀⟩
      ((isBruhatSchwartz_indCoset M 0 b).const_mul M (Φ 0)) hram, hZ_ball, add_zero]
  -- Expand `Φ₀` on `(a, N)` where `N = b + m + 1`; every non-zero term has `x_q ∉ 𝒫_M^b`
  let N : ℤ := b + (m : ℤ) + 1
  have hAdaptN : IsAdaptedWindow M Φ₀ a N := hAdapt₀.mono M le_rfl (by omega)
  let s := (fintypeIdealQuot M hAdaptN.1).elems
  let s_nz := s.filter (fun q => ((Quotient.out q : idealPow M a) : M) ∉ idealPow M b)
  have hΦ₀_vanish : ∀ x ∈ idealPow M b, Φ₀ x = 0 := by
    intro x hxb
    dsimp [Φ₀, indCoset]
    have hx0 : Φ x = Φ 0 := by simpa using h.2.2 0 x hxb
    simp only [hx0, sub_zero, hxb, ↓reduceIte, mul_one, sub_self]
  have hΦ₀_sum : Φ₀ = fun x => ∑ q ∈ s_nz,
      windowEval M Φ₀ hAdaptN q * indCoset M ((Quotient.out q : idealPow M a) : M) N x := by
    ext x
    rw [eq_sum_indCoset_of_adapted M hAdaptN x]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ s) fun q hqs hnot => ?_
    rw [Finset.mem_filter] at hnot
    have hmem_b : ((Quotient.out q : idealPow M a) : M) ∈ idealPow M b := by
      by_contra hnb
      exact hnot ⟨hqs, hnb⟩
    have hev : windowEval M Φ₀ hAdaptN q = Φ₀ ((Quotient.out q : idealPow M a) : M) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    rw [hev, hΦ₀_vanish _ hmem_b, zero_mul]
  let term (q : IdealQuot M a N) (x : M) : ℂ :=
    windowEval M Φ₀ hAdaptN q * indCoset M ((Quotient.out q : idealPow M a) : M) N x
  have hterm_BS : ∀ q ∈ s_nz, IsBruhatSchwartz M (term q) := fun q _ =>
    (isBruhatSchwartz_indCoset M _ N).const_mul M _
  have hFT₀ : fourierTransform M ψ Φ₀ =
      fun y => ∑ q ∈ s_nz, fourierTransform M ψ (term q) y := by
    ext y
    conv_lhs => rw [hΦ₀_sum]
    exact fourierTransform_sum M hψ s_nz term hterm_BS y
  rw [hFT₀, tateZeta_sum M s_nz (fun q => fourierTransform M ψ (term q))
    (fun q hq => isBruhatSchwartz_fourierTransform M hψ (hterm_BS q hq)) hram.inv]
  conv_rhs => rw [hΦ₀_sum, tateZeta_sum M s_nz term hterm_BS hram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hnot_b : ((Quotient.out q : idealPow M a) : M) ∉ idealPow M b :=
    (Finset.mem_filter.mp hq).2
  have hx_ne : ((Quotient.out q : idealPow M a) : M) ≠ 0 := by
    intro h0
    exact hnot_b (h0 ▸ (idealPow M b).zero_mem)
  let u_q : Mˣ := Units.mk0 ((Quotient.out q : idealPow M a) : M) hx_ne
  have hord_lt : ordInt M u_q < b := by
    have := (mem_idealPow_iff_ordInt M hx_ne).not.mp hnot_b
    dsimp only [u_q]
    omega
  have hN_gt : ordInt M u_q + (m : ℤ) < N := by
    dsimp only [N]
    omega
  have hFT_term : fourierTransform M ψ (term q) =
      fun y => windowEval M Φ₀ hAdaptN q *
        fourierTransform M ψ (indCoset M (u_q : M) N) y := by
    ext y
    exact fourierTransform_const_mul M hψ _ (isBruhatSchwartz_indCoset M (u_q : M) N) y
  rw [hFT_term,
    tateZeta_const_mul M (windowEval M Φ₀ hAdaptN q)
      (isBruhatSchwartz_fourierTransform M hψ (isBruhatSchwartz_indCoset M (u_q : M) N)) hram.inv,
    tate_functional_equation_indCoset M hψ X hram hm1 hm u_q hN_gt]
  dsimp [term]
  change windowEval M Φ₀ hAdaptN q *
      (tateGammaRam M ψ X θ * tateZeta M X (indCoset M (u_q : M) N) θ) =
    tateGammaRam M ψ X θ *
      tateZeta M X (fun x => windowEval M Φ₀ hAdaptN q * indCoset M (u_q : M) N x) θ
  rw [tateZeta_const_mul M (windowEval M Φ₀ hAdaptN q) (isBruhatSchwartz_indCoset M (u_q : M) N)
    hram]
  ring

/-- **Tate Local Reciprocity**: `γ_ram(X, θ, ψ) * γ_ram((q_M X)⁻¹, θ⁻¹, ψ) = θ(-1)`. -/
theorem tateGammaRam_reciprocity {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateGammaRam M ψ X θ * tateGammaRam M ψ (dualX M X) (θ⁻¹) =
      ((θ.toHom (-1) : ℂˣ) : ℂ) := by
  obtain ⟨m, hm1, hm⟩ := θ.smooth'
  let N : ℤ := (m : ℤ)
  let Φ : M → ℂ := indCoset M ((1 : Mˣ) : M) N
  have hBS_Φ : IsBruhatSchwartz M Φ := isBruhatSchwartz_indCoset M ((1 : Mˣ) : M) N
  have hord1 : ordInt M (1 : Mˣ) = 0 := (ordInt_eq_zero_iff M 1).mpr (by simp)
  have hZ_Φ : tateZeta M X Φ θ = haarVol M N := by
    rw [tateZeta_indCoset_away_zero M X hm1 hm (1 : Mˣ) (by omega), hord1]
    simp
  have hZ_ne : tateZeta M X Φ θ ≠ 0 := hZ_Φ.trans_ne (haarVol_ne_zero M N)
  have h1 := tate_functional_equation M hψ X hram hBS_Φ
  have h2 := tate_functional_equation M hψ (dualX M X) hram.inv
    (isBruhatSchwartz_fourierTransform M hψ hBS_Φ)
  rw [dualX_dualX, show (θ⁻¹)⁻¹ = θ from inv_inv θ] at h2
  have hFI : fourierTransform M ψ (fourierTransform M ψ Φ) = fun z => Φ (-z) :=
    funext (fourierTransform_fourierTransform M hψ hBS_Φ)
  rw [hFI, tateZeta_neg M hBS_Φ hram, h1] at h2
  apply mul_right_cancel₀ hZ_ne
  linear_combination -h2

/-- Every ramified Tate local factor is non-vanishing on `ℂˣ`. -/
theorem tateGammaRam_ne_zero {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateGammaRam M ψ X θ ≠ 0 := by
  intro h0
  have hrec := tateGammaRam_reciprocity M hψ X hram
  rw [h0, zero_mul] at hrec
  exact (θ.toHom (-1)).ne_zero hrec.symm

/-! ### 4. Moy's positive-depth Gauss-sum formula (`[AS26, Prop. 2.4]`) and ratio consequence -/

/-- `c : Mˣ` represents `θ : SmoothChar M` at positive integer depth `n ≥ 1` with respect to `ψ`:
1. `θ` is trivial on `1 + 𝒫_M^{n + 1}` and non-trivial on `1 + 𝒫_M^n`;
2. `ord_M(c) = -n`;
3. `θ(1 + y) = ψ(c y)` for all `y ∈ 𝒫_M^{\lfloor n/2 \rfloor + 1}`. -/
def RepresentsAtIntDepth (ψ : AddChar M ℂ) (θ : SmoothChar M) (n : ℕ) (c : Mˣ) : Prop :=
  1 ≤ n ∧
  (∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((n + 1 : ℕ) : ℤ) → θ.toHom u = 1) ∧
  (∃ u : Mˣ, (u : M) - 1 ∈ idealPow M (n : ℤ) ∧ θ.toHom u ≠ 1) ∧
  ordInt M c = -(n : ℤ) ∧
  (∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((n / 2 + 1 : ℕ) : ℤ) →
    ((θ.toHom u : ℂˣ) : ℂ) = ψ ((c : M) * ((u : M) - 1)))

theorem RepresentsAtIntDepth.isRamified {ψ : AddChar M ℂ} {θ : SmoothChar M}
    {n : ℕ} {c : Mˣ} (h : RepresentsAtIntDepth M ψ θ n c) :
    θ.IsRamified := by
  obtain ⟨hn1, _, ⟨u, hu_mem, hu_ne⟩, _, _⟩ := h
  refine ⟨u, ?_, hu_ne⟩
  have hu1 : (u : M) - 1 ∈ idealPow M 1 :=
    idealPow_antitone M (by omega) hu_mem
  exact norm_one_of_norm_sub_one_lt ((mem_idealPow_one_iff M).mp hu1)

/-- Normalized positive-depth Gauss sum `G(θ, c, ψ)` (`[AS26, §2.2, p. 9]`):
`[J : H]^{-1/2} ∑_{[y] ∈ 𝒫_M^{\lceil n/2 \rceil} / 𝒫_M^{\lfloor n/2 \rfloor + 1}} θ(1 + y)⁻¹ ψ(c y)`,
which collapses to `1` whenever `n = e(M | F) d(θ)` is odd. -/
def moyGaussSum (ψ : AddChar M ℂ) (θ : SmoothChar M) (n : ℕ) (c : Mˣ) : ℂ :=
  open Classical in
  let a : ℤ := (((n + 1) / 2 : ℕ) : ℤ)
  let b : ℤ := ((n / 2 + 1 : ℕ) : ℤ)
  have hab : a ≤ b := by omega
  let fn : M → ℂ := fun y =>
    if hy : (1 : M) + y = 0 then 0
    else (((θ.toHom (Units.mk0 (1 + y) hy))⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y)
  (qHalf M) ^ (-(b - a)) *
    ∑ q ∈ (fintypeIdealQuot M hab).elems,
      fn ((Quotient.out q : idealPow M a) : M)

/-- Single-shell collapse: for `θ` represented at positive integer depth `n ≥ 1`,
`γ_ram(X, θ, ψ) = X^n * I_{-n}(θ, ψ)`. -/
theorem tateGammaRam_eq_single_shell {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} {n : ℕ} {c : Mˣ}
    (hrep : RepresentsAtIntDepth M ψ θ n c) :
    tateGammaRam M ψ X θ = ((X : ℂ) ^ (n : ℤ)) * psiShellIntegral M ψ θ (-(n : ℤ)) := by
  have hram : θ.IsRamified := RepresentsAtIntDepth.isRamified M hrep
  obtain ⟨hn1, htriv, ⟨u₀, hu₀_n, hu₀_ne⟩, _, _⟩ := hrep
  rw [tateGammaRam_eq_sum_Icc M hψ X hram (by omega : 1 ≤ n + 1) htriv]
  have hmem : -(n : ℤ) ∈ Finset.Icc (1 - ((n + 1 : ℕ) : ℤ)) 0 := by
    rw [Finset.mem_Icc]
    omega
  rw [Finset.sum_eq_single (-(n : ℤ))]
  · rw [neg_neg]
  · intro l hl hne
    rw [Finset.mem_Icc] at hl
    have hl_ge : 1 - (n : ℤ) ≤ l := by omega
    -- Show `psiShellIntegral M ψ θ l = 0` by multiplying by `u₀ ∈ 1 + 𝒫_M^n`
    have hu₀_0 : u₀ ∈ unitGroup0 M :=
      norm_one_of_norm_sub_one_lt
        ((mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hu₀_n))
    have hord_u₀ : ordInt M u₀ = 0 := (ordInt_eq_zero_iff M u₀).mpr hu₀_0
    have hBS := isBruhatSchwartz_psiShell M ψ hψ θ l
    have hscale := (haarIntegral_mul_left M hBS u₀).2
    rw [hord_u₀, zpow_zero, one_mul] at hscale
    have hfn : (fun w => indShell M l ((u₀ : M) * w) * ψ ((u₀ : M) * w) *
        (θ⁻¹).evalM ((u₀ : M) * w)) =
        (fun w => (((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) *
          (indShell M l w * ψ w * (θ⁻¹).evalM w)) := by
      ext w
      have hsh := indShell_mul_unit M l u₀ w
      rw [hord_u₀, add_zero] at hsh
      rw [hsh]
      by_cases hs : indShell M l w = 0
      · simp [hs]
      · obtain ⟨hw1, _⟩ := (indShell_ne_zero_iff M).mp hs
        have hdiff : ((u₀ : M) - 1) * w ∈ idealPow M 1 :=
          idealPow_antitone M (by omega) (mul_mem_idealPow M hu₀_n hw1)
        have hψ_eq : ψ ((u₀ : M) * w) = ψ w := by
          have hadd : (u₀ : M) * w = w + ((u₀ : M) - 1) * w := by ring
          rw [hadd, AddChar.map_add_eq_mul, hψ.1 _ ((mem_idealPow_one_iff M).mp hdiff), mul_one]
        rw [hψ_eq, (θ⁻¹).evalM_mul, SmoothChar.evalM_inv_unit]
        ring
    rw [hfn, haarIntegral_const_mul M (((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) hBS] at hscale
    have hsub : ((((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) - 1) * psiShellIntegral M ψ θ l = 0 := by
      dsimp [psiShellIntegral]
      linear_combination hscale
    have hc_ne : (((θ.toHom u₀)⁻¹ : ℂˣ) : ℂ) - 1 ≠ 0 := by
      intro h0
      apply hu₀_ne
      have hinv1 : (θ.toHom u₀)⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0)
      exact inv_eq_one.mp hinv1
    rw [(mul_eq_zero.mp hsub).resolve_left hc_ne, mul_zero]
  · intro hnot
    exact False.elim (hnot hmem)

/-- **`[AS26, Proposition 2.4]` (Moy's Positive-Depth Gauss-Sum Formula)**:
For any quasi-character `θ : SmoothChar M` represented at positive integer depth `n ≥ 1` by
`c ∈ Mˣ`,
`γ_ram(X, θ, ψ) = X^n * θ(c)⁻¹ * ψ(c) * (q_M^{1/2})^n * G(θ, c, ψ)`. -/
theorem tateGammaRam_eq_moyGaussSum {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ : SmoothChar M} {n : ℕ} {c : Mˣ}
    (hrep : RepresentsAtIntDepth M ψ θ n c) :
    tateGammaRam M ψ X θ =
      ((X : ℂ) ^ (n : ℤ)) * (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) * ψ (c : M) *
        ((qHalf M) ^ (n : ℤ)) * moyGaussSum M ψ θ n c := by
  classical
  rw [tateGammaRam_eq_single_shell M hψ X hrep]
  obtain ⟨hn1, htriv, _, hord_c, hchar_rep⟩ := hrep
  -- Step 1: substitute `w = c * u` in `psiShellIntegral M ψ θ (-n)`
  have hBS_n := isBruhatSchwartz_psiShell M ψ hψ θ (-(n : ℤ))
  have hscale_c := (haarIntegral_mul_left M hBS_n c).2
  let f₀ : M → ℂ := fun u => indShell M 0 u * ψ ((c : M) * u) * (θ⁻¹).evalM u
  have hf₀_adapt : IsAdaptedWindow M f₀ 0 ((n + 1 : ℕ) : ℤ) := by
    refine ⟨by omega,
      fun u hu => by dsimp only [f₀]; rw [indShell_eq_zero_of_not_mem M hu, zero_mul, zero_mul],
      fun u z hz => ?_⟩
    have hz01 : z ∈ idealPow M ((0 : ℤ) + 1) := idealPow_antitone M (by omega) hz
    dsimp only [f₀]
    rw [indShell_add_of_mem_succ M u hz01]
    have hc_mem : (c : M) ∈ idealPow M (-(n : ℤ)) := (not_mem_idealPow_succ_of_ordInt M hord_c).1
    have hcz : (c : M) * z ∈ idealPow M 1 := by
      simpa [show -(n : ℤ) + ((n + 1 : ℕ) : ℤ) = 1 by omega] using mul_mem_idealPow M hc_mem hz
    rw [mul_add, AddChar.map_add_eq_mul, hψ.1 _ ((mem_idealPow_one_iff M).mp hcz), mul_one]
    by_cases hs : indShell M 0 u = 0
    · simp [hs]
    · obtain ⟨hu_ne, hord_u⟩ := ordInt_eq_of_indShell_ne_zero M hs
      let uu : Mˣ := Units.mk0 u hu_ne
      let y : M := ((uu⁻¹ : Mˣ) : M) * z
      have hy_n1 : y ∈ idealPow M ((n + 1 : ℕ) : ℤ) := by
        have hinv : ((uu⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
          rw [mem_idealPow_iff_ordInt M (uu⁻¹).ne_zero]
          have heq' : Units.mk0 ((uu⁻¹ : Mˣ) : M) (uu⁻¹).ne_zero = uu⁻¹ := Units.ext rfl
          rw [heq', ordInt_inv, hord_u, neg_zero]
        have hmul := mul_mem_idealPow M hinv hz
        rwa [zero_add] at hmul
      have hy_lt1 : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hy_n1)
      have h1y_ne : (1 : M) + y ≠ 0 := by
        intro h0
        have hy_neg1 : y = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hy_neg1, norm_neg, norm_one] at hy_lt1
        exact lt_irrefl _ hy_lt1
      let uy : Mˣ := Units.mk0 (1 + y) h1y_ne
      have huy_sub : (uy : M) - 1 ∈ idealPow M ((n + 1 : ℕ) : ℤ) := by
        change (1 + y) - 1 ∈ idealPow M ((n + 1 : ℕ) : ℤ)
        simpa using hy_n1
      have hθy : (θ⁻¹).evalM (1 + y) = 1 := by
        change (θ⁻¹).evalM (uy : M) = 1
        rw [SmoothChar.evalM_inv_unit, htriv uy huy_sub, inv_one, Units.val_one]
      have huz : u + z = u * (1 + y) := by
        change (uu : M) + z = (uu : M) * (1 + ((uu⁻¹ : Mˣ) : M) * z)
        rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
      rw [huz, (θ⁻¹).evalM_mul, hθy, mul_one]
  have hfn_c : (fun u => indShell M (-(n : ℤ)) ((c : M) * u) * ψ ((c : M) * u) *
      (θ⁻¹).evalM ((c : M) * u)) =
      (fun u => (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) * f₀ u) := by
    ext u
    have hsh := indShell_mul_unit M 0 c u
    rw [hord_c, zero_add] at hsh
    rw [hsh, (θ⁻¹).evalM_mul, SmoothChar.evalM_inv_unit]
    dsimp [f₀]
    ring
  rw [hfn_c, haarIntegral_const_mul M (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) ⟨_, _, hf₀_adapt⟩,
    hord_c] at hscale_c
  have hI_neg_n : psiShellIntegral M ψ θ (-(n : ℤ)) =
      ((resCard M : ℂ) ^ (n : ℤ)) * (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) * haarIntegral M f₀ := by
    dsimp [psiShellIntegral]
    calc
      haarIntegral M (fun w => indShell M (-(n : ℤ)) w * ψ w * (θ⁻¹).evalM w)
        = ((resCard M : ℂ) ^ (n : ℤ)) *
            (((resCard M : ℂ) ^ (-(n : ℤ))) *
              haarIntegral M (fun w => indShell M (-(n : ℤ)) w * ψ w * (θ⁻¹).evalM w)) := by
            rw [← mul_assoc, ← zpow_add₀ (resCard_ne_zero M), add_neg_cancel, zpow_zero, one_mul]
      _ = ((resCard M : ℂ) ^ (n : ℤ)) * (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) * haarIntegral M f₀ := by
            rw [← hscale_c]
            ring
  rw [hI_neg_n]
  -- Step 2: evaluate `haarIntegral M f₀` by stationary phase over cosets of `𝒫_M^h` (`h = n/2 + 1`)
  let a : ℤ := (((n + 1) / 2 : ℕ) : ℤ)
  let h : ℤ := ((n / 2 + 1 : ℕ) : ℤ)
  have h0h : (0 : ℤ) ≤ h := by omega
  have hah : a ≤ h := by omega
  have h1a : (1 : ℤ) ≤ a := by omega
  -- Decompose `1` on `𝒪_M` into cosets `u_q + 𝒫_M^h` (`q ∈ IdealQuot M 0 h`)
  have hf₀_cosets : f₀ = fun u => ∑ q ∈ (fintypeIdealQuot M h0h).elems,
      (fun x => f₀ x * indCoset M ((Quotient.out q : idealPow M 0) : M) h x) u := by
    ext u
    by_cases hu0 : u ∈ idealPow M 0
    · have h1 := eq_sum_indCoset_of_adapted M (isAdaptedWindow_indCoset_zero M 0 |>.mono M le_rfl h0h) u
      have h1_val : indCoset M 0 0 u = 1 := by simp [indCoset, hu0]
      rw [h1_val] at h1
      conv_lhs => rw [← mul_one (f₀ u), h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hev : windowEval M (indCoset M 0 0)
          ((isAdaptedWindow_indCoset_zero M 0).mono M le_rfl h0h) q = 1 := by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change indCoset M 0 0 (x : M) = 1
        simp [indCoset, x.2]
      rw [hev, one_mul]
    · have hf0_z : f₀ u = 0 := by
        dsimp [f₀]
        rw [indShell_eq_zero_of_not_mem M hu0, zero_mul, zero_mul]
      rw [hf0_z]
      symm
      refine Finset.sum_eq_zero fun q _ => ?_
      dsimp only
      rw [hf0_z, zero_mul]
  let piece (q : IdealQuot M 0 h) (x : M) : ℂ :=
    f₀ x * indCoset M ((Quotient.out q : idealPow M 0) : M) h x
  have hpiece_BS : ∀ q ∈ (fintypeIdealQuot M h0h).elems, IsBruhatSchwartz M (piece q) := by
    intro q _
    obtain ⟨a₂, b₂, h₂⟩ := isBruhatSchwartz_indCoset M ((Quotient.out q : idealPow M 0) : M) h
    let A := min 0 a₂
    let B := max ((n + 1 : ℕ) : ℤ) b₂
    have h1' := hf₀_adapt.mono M (min_le_left 0 a₂) (le_max_left ((n + 1 : ℕ) : ℤ) b₂)
    have h2' := h₂.mono M (min_le_right 0 a₂) (le_max_right ((n + 1 : ℕ) : ℤ) b₂)
    exact ⟨A, B, le_trans h1'.1 le_rfl,
      fun x hx => by simp [piece, h1'.2.1 x hx],
      fun x y hy => by simp [piece, h1'.2.2 x y hy, h2'.2.2 x y hy]⟩
  -- Evaluate `haarIntegral M (piece q)` explicitly!
  have hpiece_eval : ∀ q : IdealQuot M 0 h,
      haarIntegral M (piece q) =
        if hsub : ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a then
          haarVol M h * ψ (c : M) *
            (if hy : (1 : M) + (((Quotient.out q : idealPow M 0) : M) - 1) = 0 then 0
             else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
               ψ ((c : M) * (((Quotient.out q : idealPow M 0) : M) - 1)))
        else 0 := by
    intro q
    let u₀ : M := ((Quotient.out q : idealPow M 0) : M)
    have hBS_q := hpiece_BS q (@Fintype.complete _ (fintypeIdealQuot M h0h) q)
    rw [← (haarIntegral_add_right M hBS_q u₀).2]
    by_cases hu₀_1 : u₀ ∈ idealPow M 1
    · -- Coset lies inside `𝒫_M^1`, where `indShell M 0 = 0`, AND `u₀ - 1 ∉ 𝒫_M^a`
      have hnot_a : u₀ - 1 ∉ idealPow M a := by
        intro ha_mem
        have ha1 : u₀ - 1 ∈ idealPow M 1 := idealPow_antitone M h1a ha_mem
        have h1_mem : (-1 : M) ∈ idealPow M 1 := by
          have := (idealPow M 1).sub_mem ha1 hu₀_1
          simpa using this
        have hlt := (mem_idealPow_one_iff M).mp h1_mem
        rw [norm_neg, norm_one] at hlt
        exact lt_irrefl _ hlt
      have hnot_a' : ((Quotient.out q : idealPow M 0) : M) - 1 ∉ idealPow M a := hnot_a
      simp only [hnot_a', ↓reduceDIte]
      have hzero_fn : (fun z => piece q (z + u₀)) = fun _ => (0 : ℂ) := by
        ext z
        dsimp [piece, f₀, indCoset, u₀]
        by_cases hz : z ∈ idealPow M h
        · have hzu : z + ((Quotient.out q : idealPow M 0) : M) ∈ idealPow M 1 :=
            (idealPow M 1).add_mem (idealPow_antitone M (by omega) hz) hu₀_1
          rw [indShell_eq_zero_of_mem_succ M (by simpa using hzu)]
          simp
        · rw [show z + ((Quotient.out q : idealPow M 0) : M) -
              ((Quotient.out q : idealPow M 0) : M) = z by abel]
          simp only [hz, ↓reduceIte, mul_zero]
      rw [hzero_fn, haarIntegral_zero]
    · -- `u₀ ∈ 𝒪_M \ 𝒫_M^1`, so `u₀ ∈ S_0` (`‖u₀‖ = 1`)
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        exact hu₀_1 (h0 ▸ (idealPow M 1).zero_mem)
      let uu₀ : Mˣ := Units.mk0 u₀ hu₀_ne
      have hord_u₀ : ordInt M uu₀ = 0 := by
        have hge : 0 ≤ ordInt M uu₀ := (mem_idealPow_iff_ordInt M hu₀_ne).mp (Quotient.out q).2
        have hlt : ¬ 1 ≤ ordInt M uu₀ := (mem_idealPow_iff_ordInt M hu₀_ne).not.mp hu₀_1
        omega
      have hpiece_shift : (fun z => piece q (z + u₀)) =
          (fun z => (ψ ((c : M) * u₀) * (((θ.toHom uu₀)⁻¹ : ℂˣ) : ℂ)) *
            (indCoset M 0 h z * ψ (z * ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))))) := by
        ext z
        by_cases hz : z ∈ idealPow M h
        · have hz1 : z ∈ idealPow M 1 := idealPow_antitone M (by omega) hz
          have hsh : indShell M 0 (z + u₀) = 1 := by
            rw [add_comm, indShell_add_of_mem_succ M u₀ (by simpa using hz1)]
            exact indShell_eq_one_of_mem M (Quotient.out q).2 hu₀_1
          let y : M := ((uu₀⁻¹ : Mˣ) : M) * z
          have hy_h : y ∈ idealPow M h := by
            have hinv : ((uu₀⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
              rw [mem_idealPow_iff_ordInt M (uu₀⁻¹).ne_zero]
              have heq' : Units.mk0 ((uu₀⁻¹ : Mˣ) : M) (uu₀⁻¹).ne_zero = uu₀⁻¹ := Units.ext rfl
              rw [heq', ordInt_inv, hord_u₀, neg_zero]
            have hmul := mul_mem_idealPow M hinv hz
            rwa [zero_add] at hmul
          have hy_lt1 : ‖y‖ < 1 :=
            (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hy_h)
          have h1y_ne : (1 : M) + y ≠ 0 := by
            intro h0
            have hy_neg1 : y = -1 := eq_neg_of_add_eq_zero_right h0
            rw [hy_neg1, norm_neg, norm_one] at hy_lt1
            exact lt_irrefl _ hy_lt1
          let uy : Mˣ := Units.mk0 (1 + y) h1y_ne
          have huy_sub : (uy : M) - 1 ∈ idealPow M h := by
            change (1 + y) - 1 ∈ idealPow M h
            simpa using hy_h
          have hθ_rep : ((θ.toHom uy : ℂˣ) : ℂ) = ψ ((c : M) * y) := by
            simpa [uy] using hchar_rep uy huy_sub
          have hθ_inv_rep : (((θ.toHom uy)⁻¹ : ℂˣ) : ℂ) = ψ (-((c : M) * y)) := by
            have hmul1 : (((θ.toHom uy)⁻¹ : ℂˣ) : ℂ) * ((θ.toHom uy : ℂˣ) : ℂ) = 1 := by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hmul2 : ψ (-((c : M) * y)) * ψ ((c : M) * y) = 1 := by
              rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
            rw [hθ_rep] at hmul1
            exact mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at hmul2; exact zero_ne_one hmul2)
              (hmul1.trans hmul2.symm)
          have hzu_mul : z + u₀ = (uu₀ : M) * (uy : M) := by
            change z + (uu₀ : M) = (uu₀ : M) * (1 + ((uu₀⁻¹ : Mˣ) : M) * z)
            rw [mul_add, mul_one, ← mul_assoc, Units.mul_inv, one_mul, add_comm]
          have hcos_z : indCoset M u₀ h (z + u₀) = 1 := by
            dsimp [indCoset]
            rw [show (z + u₀) - u₀ = z by abel]
            simp only [hz, ↓reduceIte]
          have hcos_0 : indCoset M 0 h z = 1 := by
            dsimp [indCoset]
            simp only [sub_zero, hz, ↓reduceIte]
          dsimp [piece, f₀]
          rw [hsh, one_mul, hcos_z, mul_one, hcos_0, one_mul,
            hzu_mul, (θ⁻¹).evalM_mul, SmoothChar.evalM_inv_unit, SmoothChar.evalM_inv_unit,
            hθ_inv_rep, ← hzu_mul]
          have hψ_combine : ψ ((c : M) * (z + u₀)) * ψ (-((c : M) * y)) =
              ψ ((c : M) * u₀) * ψ (z * ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1
            dsimp [y]
            ring
          calc
            ψ ((c : M) * (z + u₀)) *
                ((((θ.toHom uu₀)⁻¹ : ℂˣ) : ℂ) * ψ (-((c : M) * y)))
              = (ψ ((c : M) * (z + u₀)) * ψ (-((c : M) * y))) * (((θ.toHom uu₀)⁻¹ : ℂˣ) : ℂ) := by
                ring
            _ = (ψ ((c : M) * u₀) * (((θ.toHom uu₀)⁻¹ : ℂˣ) : ℂ)) *
                ψ (z * ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))) := by
                rw [hψ_combine]
                ring
        · have hcos_z : indCoset M u₀ h (z + u₀) = 0 := by
            dsimp [indCoset]
            rw [show (z + u₀) - u₀ = z by abel]
            simp only [hz, ↓reduceIte]
          have hcos_0 : indCoset M 0 h z = 0 := by
            dsimp [indCoset]
            simp only [sub_zero, hz, ↓reduceIte]
          dsimp [piece]
          rw [hcos_z, hcos_0]
          ring
      rw [hpiece_shift, haarIntegral_const_mul M _
        (haarIntegral_idealPow_psi M hψ h ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))).1,
        (haarIntegral_idealPow_psi M hψ h ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))).2]
      -- Check equivalence `(c : M) * (1 - uu₀⁻¹) ∈ idealPow M (1 - h) ↔ u₀ - 1 ∈ idealPow M a`
      have ha_eq : (1 - h) + (n : ℤ) = a := by
        dsimp [h, a]
        omega
      have hcond_iff : (c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)) ∈ idealPow M (1 - h) ↔
          u₀ - 1 ∈ idealPow M a := by
        constructor
        · intro hcm
          have hcinv : ((c⁻¹ : Mˣ) : M) ∈ idealPow M (n : ℤ) := by
            rw [mem_idealPow_iff_ordInt M (c⁻¹).ne_zero]
            have heq' : Units.mk0 ((c⁻¹ : Mˣ) : M) (c⁻¹).ne_zero = c⁻¹ := Units.ext rfl
            rw [heq', ordInt_inv, hord_c, neg_neg]
          have h1 := mul_mem_idealPow M (Quotient.out q).2 (mul_mem_idealPow M hcinv hcm)
          have hprod : u₀ * (((c⁻¹ : Mˣ) : M) * ((c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)))) = u₀ - 1 := by
            rw [← mul_assoc ((c⁻¹ : Mˣ) : M), Units.inv_mul, one_mul]
            change (uu₀ : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)) = u₀ - 1
            rw [mul_sub, mul_one, Units.mul_inv]
            rfl
          rw [hprod, zero_add, add_comm (n : ℤ), ha_eq] at h1
          exact h1
        · intro hua
          have hc_mem : (c : M) ∈ idealPow M (-(n : ℤ)) :=
            (not_mem_idealPow_succ_of_ordInt M hord_c).1
          have huinv : ((uu₀⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
            rw [mem_idealPow_iff_ordInt M (uu₀⁻¹).ne_zero]
            have heq' : Units.mk0 ((uu₀⁻¹ : Mˣ) : M) (uu₀⁻¹).ne_zero = uu₀⁻¹ := Units.ext rfl
            rw [heq', ordInt_inv, hord_u₀, neg_zero]
          have h1 := mul_mem_idealPow M hc_mem (mul_mem_idealPow M huinv hua)
          have hprod : (c : M) * (((uu₀⁻¹ : Mˣ) : M) * (u₀ - 1)) =
              (c : M) * (1 - ((uu₀⁻¹ : Mˣ) : M)) := by
            congr 1
            change ((uu₀⁻¹ : Mˣ) : M) * ((uu₀ : M) - 1) = 1 - ((uu₀⁻¹ : Mˣ) : M)
            rw [mul_sub, mul_one, Units.inv_mul]
          rw [hprod, zero_add, show -(n : ℤ) + a = 1 - h by omega] at h1
          exact h1
      by_cases hua : u₀ - 1 ∈ idealPow M a
      · have hcm := hcond_iff.mpr hua
        have hua' : ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a := hua
        simp only [hua', ↓reduceDIte]
        dsimp [indCoset]
        simp only [sub_zero, hcm, ↓reduceIte, one_mul]
        have h1u_ne : (1 : M) + (u₀ - 1) ≠ 0 := by simpa using hu₀_ne
        have h1u_ne' : (1 : M) + (((Quotient.out q : idealPow M 0) : M) - 1) ≠ 0 := h1u_ne
        simp only [h1u_ne', ↓reduceDIte]
        have hmk_eq : Units.mk0 (1 + (((Quotient.out q : idealPow M 0) : M) - 1)) h1u_ne' = uu₀ := by
          apply Units.ext
          change (1 : M) + (u₀ - 1) = u₀
          abel
        rw [hmk_eq]
        have hψ_split : ψ ((c : M) * u₀) = ψ (c : M) * ψ ((c : M) * (u₀ - 1)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [hψ_split]
        dsimp only [u₀]
        ring
      · have hcm := mt hcond_iff.mp hua
        have hua' : ((Quotient.out q : idealPow M 0) : M) - 1 ∉ idealPow M a := hua
        simp only [hua', ↓reduceDIte]
        dsimp [indCoset]
        simp only [sub_zero, hcm, ↓reduceIte, zero_mul, mul_zero]
  -- Bijection between `{q ∈ IdealQuot M 0 h | out q - 1 ∈ 𝒫_M^a}` and `IdealQuot M a h`
  have hsum_f₀ : haarIntegral M f₀ =
      haarVol M h * ψ (c : M) *
        ∑ r ∈ (fintypeIdealQuot M hah).elems,
          (if hy : (1 : M) + ((Quotient.out r : idealPow M a) : M) = 0 then 0
           else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
             ψ ((c : M) * ((Quotient.out r : idealPow M a) : M))) := by
    conv_lhs => rw [hf₀_cosets]
    rw [(haarIntegral_sum M (fintypeIdealQuot M h0h).elems piece hpiece_BS).2,
      Finset.sum_congr rfl (fun q _ => hpiece_eval q)]
    let s0 := (fintypeIdealQuot M h0h).elems
    let s_filt := s0.filter (fun q => ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a)
    have hfilt : ∑ q ∈ s0,
        (if hsub : ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a then
          haarVol M h * ψ (c : M) *
            (if hy : (1 : M) + (((Quotient.out q : idealPow M 0) : M) - 1) = 0 then 0
             else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
               ψ ((c : M) * (((Quotient.out q : idealPow M 0) : M) - 1)))
         else 0) =
        haarVol M h * ψ (c : M) * ∑ q ∈ s_filt,
          (if hy : (1 : M) + (((Quotient.out q : idealPow M 0) : M) - 1) = 0 then 0
           else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
             ψ ((c : M) * (((Quotient.out q : idealPow M 0) : M) - 1))) := by
      rw [Finset.mul_sum]
      symm
      refine (Finset.sum_congr rfl fun q hq => ?_).trans
        (Finset.sum_subset (Finset.filter_subset _ s0) fun q hq0 hnot => ?_)
      · have hqa : ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a :=
          (Finset.mem_filter.mp hq).2
        simp only [hqa, ↓reduceDIte]
      · have hnot_a : ((Quotient.out q : idealPow M 0) : M) - 1 ∉ idealPow M a :=
          fun ha_m => hnot (Finset.mem_filter.mpr ⟨hq0, ha_m⟩)
        simp only [hnot_a, ↓reduceDIte]
    rw [hfilt]
    congr 1
    -- Map `r : IdealQuot M a h` to `mk ⟨1 + out r, _⟩ : IdealQuot M 0 h`
    have h1_mem0 : (1 : M) ∈ idealPow M 0 := (mem_idealPow_zero_iff M).mpr (by simp)
    let φ_map (r : IdealQuot M a h) : IdealQuot M 0 h :=
      QuotientAddGroup.mk
        ⟨1 + ((Quotient.out r : idealPow M a) : M),
          (idealPow M 0).add_mem h1_mem0 (idealPow_antitone M (by omega) (Quotient.out r).2)⟩
    symm
    refine Finset.sum_bij (fun r _ => φ_map r) ?_ ?_ ?_ ?_
    · intro r _
      rw [Finset.mem_filter]
      refine ⟨@Fintype.complete _ (fintypeIdealQuot M h0h) _, ?_⟩
      have hout :
          (QuotientAddGroup.mk (Quotient.out (φ_map r) : idealPow M 0) : IdealQuot M 0 h) =
            QuotientAddGroup.mk ⟨1 + ((Quotient.out r : idealPow M a) : M), _⟩ :=
        mk_out_idealQuot M (φ_map r)
      have hdiff_h : -((Quotient.out (φ_map r) : idealPow M 0) : M) +
          (1 + ((Quotient.out r : idealPow M a) : M)) ∈ idealPow M h :=
        sub_mem_of_quot_eq M 0 h (Quotient.out (φ_map r))
          ⟨1 + ((Quotient.out r : idealPow M a) : M), _⟩ hout
      have heq_sub : ((Quotient.out (φ_map r) : idealPow M 0) : M) - 1 =
          ((Quotient.out r : idealPow M a) : M) -
            (-((Quotient.out (φ_map r) : idealPow M 0) : M) +
              (1 + ((Quotient.out r : idealPow M a) : M))) := by abel
      rw [heq_sub]
      exact (idealPow M a).sub_mem (Quotient.out r).2 (idealPow_antitone M hah hdiff_h)
    · intro r₁ _ r₂ _ h12
      have hdiff : -(1 + ((Quotient.out r₁ : idealPow M a) : M)) +
          (1 + ((Quotient.out r₂ : idealPow M a) : M)) ∈ idealPow M h :=
        sub_mem_of_quot_eq M 0 h
          ⟨1 + ((Quotient.out r₁ : idealPow M a) : M), _⟩
          ⟨1 + ((Quotient.out r₂ : idealPow M a) : M), _⟩ h12
      have hsimp : -(1 + ((Quotient.out r₁ : idealPow M a) : M)) +
          (1 + ((Quotient.out r₂ : idealPow M a) : M)) =
          -((Quotient.out r₁ : idealPow M a) : M) + ((Quotient.out r₂ : idealPow M a) : M) := by
        abel
      rw [hsimp] at hdiff
      have hmk : (QuotientAddGroup.mk (Quotient.out r₁ : idealPow M a) : IdealQuot M a h) =
          QuotientAddGroup.mk (Quotient.out r₂ : idealPow M a) :=
        quot_eq_of_sub_mem M a h (Quotient.out r₁) (Quotient.out r₂) hdiff
      rwa [mk_out_idealQuot M r₁, mk_out_idealQuot M r₂] at hmk
    · intro q hq
      have hqa : ((Quotient.out q : idealPow M 0) : M) - 1 ∈ idealPow M a :=
        (Finset.mem_filter.mp hq).2
      let r : IdealQuot M a h := QuotientAddGroup.mk ⟨_, hqa⟩
      refine ⟨r, @Fintype.complete _ (fintypeIdealQuot M hah) r, ?_⟩
      have hr_out : (QuotientAddGroup.mk (Quotient.out r : idealPow M a) : IdealQuot M a h) =
          QuotientAddGroup.mk ⟨((Quotient.out q : idealPow M 0) : M) - 1, hqa⟩ :=
        mk_out_idealQuot M r
      have hdiff_r : -((Quotient.out r : idealPow M a) : M) +
          (((Quotient.out q : idealPow M 0) : M) - 1) ∈ idealPow M h :=
        sub_mem_of_quot_eq M a h (Quotient.out r) ⟨_, hqa⟩ hr_out
      have hmk0 : φ_map r =
          (QuotientAddGroup.mk (Quotient.out q : idealPow M 0) : IdealQuot M 0 h) := by
        apply quot_eq_of_sub_mem M 0 h ⟨1 + ((Quotient.out r : idealPow M a) : M), _⟩
          (Quotient.out q)
        have hrew : -(1 + ((Quotient.out r : idealPow M a) : M)) +
            ((Quotient.out q : idealPow M 0) : M) =
            -((Quotient.out r : idealPow M a) : M) +
              (((Quotient.out q : idealPow M 0) : M) - 1) := by abel
        rwa [hrew]
      rwa [mk_out_idealQuot M q] at hmk0
    · intro r _
      -- Show the summand `θ(1 + y)⁻¹ ψ(c y)` is invariant under `y ↦ y + δ` (`δ ∈ 𝒫_M^h`)!
      let y₁ : M := ((Quotient.out r : idealPow M a) : M)
      let y₂ : M := ((Quotient.out (φ_map r) : idealPow M 0) : M) - 1
      have hout :
          (QuotientAddGroup.mk (Quotient.out (φ_map r) : idealPow M 0) : IdealQuot M 0 h) =
            QuotientAddGroup.mk ⟨1 + y₁, _⟩ :=
        mk_out_idealQuot M (φ_map r)
      have hδ_neg : -((Quotient.out (φ_map r) : idealPow M 0) : M) + (1 + y₁) ∈ idealPow M h :=
        sub_mem_of_quot_eq M 0 h (Quotient.out (φ_map r)) ⟨1 + y₁, _⟩ hout
      have hy₁_lt : ‖y₁‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M h1a (Quotient.out r).2)
      have h1y₁_ne : (1 : M) + y₁ ≠ 0 := by
        intro h0
        have : y₁ = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one] at hy₁_lt
        exact lt_irrefl _ hy₁_lt
      have hy₂_mem_a : y₂ ∈ idealPow M a := by
        have heq_y₂ : y₂ = y₁ - (-((Quotient.out (φ_map r) : idealPow M 0) : M) + (1 + y₁)) := by
          dsimp [y₁, y₂]; abel
        rw [heq_y₂]
        exact (idealPow M a).sub_mem (Quotient.out r).2 (idealPow_antitone M hah hδ_neg)
      have hy₂_lt : ‖y₂‖ < 1 := (mem_idealPow_one_iff M).mp (idealPow_antitone M h1a hy₂_mem_a)
      have h1y₂_ne : (1 : M) + y₂ ≠ 0 := by
        intro h0
        have : y₂ = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one] at hy₂_lt
        exact lt_irrefl _ hy₂_lt
      have h1y₁_ne' : (1 : M) + ((Quotient.out r : idealPow M a) : M) ≠ 0 := h1y₁_ne
      have h1y₂_ne' : (1 : M) + (((Quotient.out (φ_map r) : idealPow M 0) : M) - 1) ≠ 0 := h1y₂_ne
      simp only [h1y₁_ne', h1y₂_ne', ↓reduceDIte]
      let u₁ : Mˣ := Units.mk0 (1 + y₁) h1y₁_ne
      let u₂ : Mˣ := Units.mk0 (1 + y₂) h1y₂_ne
      -- Show `(u₁⁻¹ * u₂ : Mˣ) - 1 ∈ idealPow M h`, so `θ(u₂) = θ(u₁) * ψ(c * (y₂ - y₁))`!
      have hord_u₁ : ordInt M u₁ = 0 := by
        apply (ordInt_eq_zero_iff M u₁).mpr
        exact norm_one_of_norm_sub_one_lt (by change ‖(1 + y₁) - 1‖ < 1; simpa using hy₁_lt)
      have hu₁_inv0 : ((u₁⁻¹ : Mˣ) : M) ∈ idealPow M 0 := by
        rw [mem_idealPow_iff_ordInt M (u₁⁻¹).ne_zero]
        have heq' : Units.mk0 ((u₁⁻¹ : Mˣ) : M) (u₁⁻¹).ne_zero = u₁⁻¹ := Units.ext rfl
        rw [heq', ordInt_inv, hord_u₁, neg_zero]
      have hy_diff_h : y₂ - y₁ ∈ idealPow M h := by
        have heq_d : y₂ - y₁ = -(-((Quotient.out (φ_map r) : idealPow M 0) : M) + (1 + y₁)) := by
          dsimp [y₁, y₂]; abel
        rw [heq_d]
        exact (idealPow M h).neg_mem hδ_neg
      have heq_q_val : (((u₁⁻¹ * u₂ : Mˣ) : M)) - 1 = ((u₁⁻¹ : Mˣ) : M) * (y₂ - y₁) := by
        have hy_diff_u : y₂ - y₁ = (u₂ : M) - (u₁ : M) := by
          change y₂ - y₁ = (1 + y₂) - (1 + y₁)
          abel
        rw [hy_diff_u, mul_sub, Units.inv_mul]
        rfl
      have hquot_sub_h : (((u₁⁻¹ * u₂ : Mˣ) : M)) - 1 ∈ idealPow M h := by
        rw [heq_q_val]
        have hmul := mul_mem_idealPow M hu₁_inv0 hy_diff_h
        rwa [zero_add] at hmul
      have hθ_rel : ((θ.toHom (u₁⁻¹ * u₂) : ℂˣ) : ℂ) =
          ψ ((c : M) * ((((u₁⁻¹ * u₂ : Mˣ) : M)) - 1)) :=
        hchar_rep (u₁⁻¹ * u₂) hquot_sub_h
      -- Notice `(u₁⁻¹ - 1) * (y₂ - y₁) ∈ 𝒫_M^{a + h} = 𝒫_M^{n + 1}`, so `ψ(c * u₁⁻¹ * (y₂ - y₁)) = ψ(c * (y₂ - y₁))`!
      have hu₁_inv_sub_a : ((u₁⁻¹ : Mˣ) : M) - 1 ∈ idealPow M a := by
        have heq_i : ((u₁⁻¹ : Mˣ) : M) - 1 = -(((u₁⁻¹ : Mˣ) : M) * y₁) := by
          have : ((u₁⁻¹ : Mˣ) : M) * (1 + y₁) = 1 := Units.inv_mul u₁
          linear_combination this
        rw [heq_i]
        have hmul := mul_mem_idealPow M hu₁_inv0 (Quotient.out r).2
        rw [zero_add] at hmul
        exact (idealPow M a).neg_mem hmul
      have hrem_1 : (c : M) * ((((u₁⁻¹ : Mˣ) : M) - 1) * (y₂ - y₁)) ∈ idealPow M 1 := by
        have hc_mem : (c : M) ∈ idealPow M (-(n : ℤ)) :=
          (not_mem_idealPow_succ_of_ordInt M hord_c).1
        have h3 := mul_mem_idealPow M hc_mem (mul_mem_idealPow M hu₁_inv_sub_a hy_diff_h)
        exact idealPow_antitone M (by dsimp [a, h]; omega) h3
      have hψ_rem : ψ ((c : M) * ((((u₁⁻¹ * u₂ : Mˣ) : M)) - 1)) = ψ ((c : M) * (y₂ - y₁)) := by
        have hsplit : (c : M) * ((((u₁⁻¹ * u₂ : Mˣ) : M)) - 1) =
            (c : M) * (y₂ - y₁) + (c : M) * ((((u₁⁻¹ : Mˣ) : M) - 1) * (y₂ - y₁)) := by
          rw [heq_q_val]
          ring
        rw [hsplit, AddChar.map_add_eq_mul, hψ.1 _ ((mem_idealPow_one_iff M).mp hrem_1), mul_one]
      rw [hψ_rem, map_mul, map_inv, Units.val_mul] at hθ_rel
      -- Now `((θ u₁)⁻¹ : ℂ) * θ u₂ = ψ(c * (y₂ - y₁))`, hence `(θ u₁)⁻¹ * ψ(c y₁) = (θ u₂)⁻¹ * ψ(c y₂)`!
      have hθ₂_eq : ((θ.toHom u₂ : ℂˣ) : ℂ) =
          ((θ.toHom u₁ : ℂˣ) : ℂ) * ψ ((c : M) * (y₂ - y₁)) := by
        calc
          ((θ.toHom u₂ : ℂˣ) : ℂ)
            = ((θ.toHom u₁ : ℂˣ) : ℂ) * ((((θ.toHom u₁)⁻¹ : ℂˣ) : ℂ) * ((θ.toHom u₂ : ℂˣ) : ℂ)) := by
                rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
          _ = ((θ.toHom u₁ : ℂˣ) : ℂ) * ψ ((c : M) * (y₂ - y₁)) := by rw [hθ_rel]
      have hcross : (((θ.toHom u₁)⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y₁) * ((θ.toHom u₂ : ℂˣ) : ℂ) =
          ((((θ.toHom u₂)⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y₂)) * ((θ.toHom u₂ : ℂˣ) : ℂ) := by
        have hR : ((((θ.toHom u₂)⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y₂)) * ((θ.toHom u₂ : ℂˣ) : ℂ) =
            ψ ((c : M) * y₂) := by
          rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        have hL : (((θ.toHom u₁)⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y₁) * ((θ.toHom u₂ : ℂˣ) : ℂ) =
            ψ ((c : M) * y₂) := by
          rw [hθ₂_eq]
          have h1 : (((θ.toHom u₁)⁻¹ : ℂˣ) : ℂ) * ψ ((c : M) * y₁) *
              (((θ.toHom u₁ : ℂˣ) : ℂ) * ψ ((c : M) * (y₂ - y₁))) =
              ((((θ.toHom u₁)⁻¹ : ℂˣ) : ℂ) * ((θ.toHom u₁ : ℂˣ) : ℂ)) *
                (ψ ((c : M) * y₁) * ψ ((c : M) * (y₂ - y₁))) := by ring
          rw [h1, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
            ← AddChar.map_add_eq_mul, show (c : M) * y₁ + (c : M) * (y₂ - y₁) = (c : M) * y₂ by ring]
        rw [hL, hR]
      exact mul_right_cancel₀ (θ.toHom u₂).ne_zero hcross
  rw [hsum_f₀]
  dsimp [moyGaussSum]
  -- Match the `q_M` / `qHalf M` power: `q_M^n * haarVol M h = (qHalf M)^n * (qHalf M)^{-(h - a)}`!
  have hq_eq : (resCard M : ℂ) = (qHalf M) ^ (2 : ℤ) := by
    rw [zpow_two, ← sq, qHalf_sq M]
  have hvol_match : ((resCard M : ℂ) ^ (n : ℤ)) * haarVol M h =
      ((qHalf M) ^ (n : ℤ)) * ((qHalf M) ^ (-(h - a))) := by
    dsimp [haarVol]
    rw [hq_eq, ← zpow_mul, ← zpow_mul]
    calc
      (qHalf M) ^ (2 * (n : ℤ)) * (qHalf M * (qHalf M) ^ (2 * (-h)))
        = (qHalf M) ^ (1 : ℤ) * ((qHalf M) ^ (2 * (n : ℤ)) * (qHalf M) ^ (2 * (-h))) := by
            rw [zpow_one]; ring
      _ = (qHalf M) ^ ((1 : ℤ) + (2 * (n : ℤ) + 2 * (-h))) := by
            rw [← zpow_add₀ (qHalf_ne_zero M), ← zpow_add₀ (qHalf_ne_zero M)]
      _ = (qHalf M) ^ ((n : ℤ) + (-(h - a))) := by
            congr 1; dsimp [a, h]; omega
      _ = ((qHalf M) ^ (n : ℤ)) * ((qHalf M) ^ (-(h - a))) :=
            zpow_add₀ (qHalf_ne_zero M) _ _
  calc
    (X : ℂ) ^ (n : ℤ) *
        ((resCard M : ℂ) ^ (n : ℤ) * (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) *
          (haarVol M h * ψ (c : M) *
            ∑ r ∈ (fintypeIdealQuot M hah).elems,
              (if hy : (1 : M) + ((Quotient.out r : idealPow M a) : M) = 0 then 0
               else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
                 ψ ((c : M) * ((Quotient.out r : idealPow M a) : M)))))
      = ((X : ℂ) ^ (n : ℤ)) * (((θ.toHom c)⁻¹ : ℂˣ) : ℂ) * ψ (c : M) *
          (((resCard M : ℂ) ^ (n : ℤ)) * haarVol M h) *
            ∑ r ∈ (fintypeIdealQuot M hah).elems,
              (if hy : (1 : M) + ((Quotient.out r : idealPow M a) : M) = 0 then 0
               else (((θ.toHom (Units.mk0 _ hy))⁻¹ : ℂˣ) : ℂ) *
                 ψ ((c : M) * ((Quotient.out r : idealPow M a) : M))) := by ring
    _ = _ := by
      rw [hvol_match]
      dsimp [a, h]
      ring

/-- **Moy Positive-Depth Ratio Formula (corrected consequence of `[AS26, Proposition 2.4]`)**:
If `θ₁, θ₂ : SmoothChar M` are both represented at positive integer depth `n ≥ 1` by the same
element `c ∈ Mˣ` and coincide on `1 + 𝒫_M^{\lceil n/2 \rceil}`, then
`γ_ram(X, θ₁, ψ) / γ_ram(X, θ₂, ψ) = θ₂(c) / θ₁(c)`
(equivalently `θ₁(c) * γ_ram(X, θ₁, ψ) = θ₂(c) * γ_ram(X, θ₂, ψ)`).
Note on `[AS26, Corollary 2.5]`: `[AS26, Proposition 2.4]` (proved above as
`tateGammaRam_eq_moyGaussSum`) carries the inverse character factor `θ(c)⁻¹`, so dividing `γ(θ₁)`
by `γ(θ₂)` yields `θ₁(c)⁻¹ / θ₂(c)⁻¹ = θ₂(c) / θ₁(c)`, whereas `[AS26, Corollary 2.5]` prints
the reciprocal `χ₁(c) / χ₂(c)`. -/
theorem tateGammaRam_mul_rep_eq_of_agree {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (X : ℂˣ) {θ₁ θ₂ : SmoothChar M} {n : ℕ} {c : Mˣ}
    (hrep₁ : RepresentsAtIntDepth M ψ θ₁ n c)
    (hrep₂ : RepresentsAtIntDepth M ψ θ₂ n c)
    (hagree : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M ((((n + 1) / 2 : ℕ) : ℤ)) →
      θ₁.toHom u = θ₂.toHom u) :
    ((θ₁.toHom c : ℂˣ) : ℂ) * tateGammaRam M ψ X θ₁ =
      ((θ₂.toHom c : ℂˣ) : ℂ) * tateGammaRam M ψ X θ₂ := by
  have hG_eq : moyGaussSum M ψ θ₁ n c = moyGaussSum M ψ θ₂ n c := by
    dsimp [moyGaussSum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hy : (1 : M) + ((Quotient.out r : idealPow M ((((n + 1) / 2 : ℕ) : ℤ))) : M) = 0
    · simp only [hy, ↓reduceDIte]
    · simp only [hy, ↓reduceDIte]
      have hsub :
          (Units.mk0 (1 + ((Quotient.out r : idealPow M ((((n + 1) / 2 : ℕ) : ℤ))) : M)) hy : M) - 1 ∈
            idealPow M ((((n + 1) / 2 : ℕ) : ℤ)) := by
        change (1 + ((Quotient.out r : idealPow M ((((n + 1) / 2 : ℕ) : ℤ))) : M)) - 1 ∈ _
        simp [(Quotient.out r).2]
      rw [hagree _ hsub]
  rw [tateGammaRam_eq_moyGaussSum M hψ X hrep₁,
    tateGammaRam_eq_moyGaussSum M hψ X hrep₂, hG_eq]
  have hc₁ : ((θ₁.toHom c : ℂˣ) : ℂ) * (((θ₁.toHom c)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hc₂ : ((θ₂.toHom c : ℂˣ) : ℂ) * (((θ₂.toHom c)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    ((θ₁.toHom c : ℂˣ) : ℂ) *
        ((X : ℂ) ^ (n : ℤ) * (((θ₁.toHom c)⁻¹ : ℂˣ) : ℂ) * ψ (c : M) *
          (qHalf M) ^ (n : ℤ) * moyGaussSum M ψ θ₂ n c)
      = (((θ₁.toHom c : ℂˣ) : ℂ) * (((θ₁.toHom c)⁻¹ : ℂˣ) : ℂ)) *
          ((X : ℂ) ^ (n : ℤ) * ψ (c : M) * (qHalf M) ^ (n : ℤ) * moyGaussSum M ψ θ₂ n c) := by
          ring
    _ = (((θ₂.toHom c : ℂˣ) : ℂ) * (((θ₂.toHom c)⁻¹ : ℂˣ) : ℂ)) *
          ((X : ℂ) ^ (n : ℤ) * ψ (c : M) * (qHalf M) ^ (n : ℤ) * moyGaussSum M ψ θ₂ n c) := by
          rw [hc₁, hc₂]
    _ = ((θ₂.toHom c : ℂˣ) : ℂ) *
          ((X : ℂ) ^ (n : ℤ) * (((θ₂.toHom c)⁻¹ : ℂˣ) : ℂ) * ψ (c : M) *
            (qHalf M) ^ (n : ℤ) * moyGaussSum M ψ θ₂ n c) := by
          ring

/-- Complex-parameter Tate local `γ`-factor `γ_Tate(s, θ, ψ_M)` (`s ∈ ℂ`).
For ramified characters (`θ.IsRamified`), this evaluates to `tateGammaRam M ψ (q_M^{-s}) θ`,
which is validated by the proved Tate zeta-integral functional equation above
(`tate_functional_equation`) and is the sole branch used by all ratio and counterexample theorems
(where every relevant compositum character is proved ramified). The unramified `else` branch
provides the standard closed-form expression
`q_M^{s - 1/2} θ(ϖ_M)⁻¹ (1 - θ(ϖ_M) q_M^{-s}) / (1 - θ(ϖ_M)⁻¹ q_M^{s - 1})`
for completeness, without formalizing the unramified zeta functional equation here. -/
def tateGamma (ψ : AddChar M ℂ) (s : ℂ) (θ : SmoothChar M) : ℂ :=
  open Classical in
  let X_val : ℂ := (resCard M : ℂ) ^ (-s)
  have hX_ne : X_val ≠ 0 := by
    dsimp [X_val]
    rw [Complex.cpow_def_of_ne_zero (resCard_ne_zero M)]
    exact Complex.exp_ne_zero _
  let X : ℂˣ := Units.mk0 X_val hX_ne
  if θ.IsRamified then
    tateGammaRam M ψ X θ
  else
    let z : ℂ := ((θ.toHom (unifUnit M) : ℂˣ) : ℂ) * X_val
    (qHalf M)⁻¹ * z⁻¹ * (1 - z) / (1 - (resCard M : ℂ)⁻¹ * z⁻¹)

theorem tateGamma_of_isRamified (ψ : AddChar M ℂ) (s : ℂ)
    {θ : SmoothChar M} (hram : θ.IsRamified) :
    tateGamma M ψ s θ =
      tateGammaRam M ψ
        (Units.mk0 ((resCard M : ℂ) ^ (-s)) (by
          rw [Complex.cpow_def_of_ne_zero (resCard_ne_zero M)]
          exact Complex.exp_ne_zero _))
        θ := by
  unfold tateGamma
  simp only [hram, ↓reduceIte]

end TateFunctionalEquation

end TruthMines.SelfDualConverseSharpness
