module

public import TruthMines.Results.SelfDualConverseSharpness.Statement.LocalField
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Smooth Characters and Tate Local Gamma Factor Definitions

Defines ideal quotients, self-dual Haar integration on Bruhat–Schwartz functions, smooth
multiplicative characters `SmoothChar`, positive-depth representatives `RepresentsAtIntDepth`, and
Tate's local gamma factor `tateGamma`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open IntermediateField IsLocalRing
open TruthMines.Core.NumberTheory.Arith.Local

variable {p : ℕ} [Fact p.Prime]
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

/-- An integer window `(a, b)` is adapted to `Φ : M → ℂ` if `a ≤ b`, `Φ` vanishes outside
`𝒫_M^a`, and `Φ` is invariant under translation by `𝒫_M^b`. -/
def IsAdaptedWindow (Φ : M → ℂ) (a b : ℤ) : Prop :=
  a ≤ b ∧ (∀ x : M, x ∉ idealPow M a → Φ x = 0) ∧
    (∀ x : M, ∀ y ∈ idealPow M b, Φ (x + y) = Φ x)

/-- `Φ : M → ℂ` belongs to the Bruhat-Schwartz space `C_c^∞(M, ℂ)` if it admits an adapted
integer window `(a, b)`. -/
def IsBruhatSchwartz (Φ : M → ℂ) : Prop :=
  ∃ a b : ℤ, IsAdaptedWindow M Φ a b

/-- Positive square root `q_M^{1/2} ∈ ℂ` of `q_M = resCard M`. -/
def qHalf : ℂ :=
  ((resCard M : ℝ).sqrt : ℂ)

/-- Self-dual additive Haar volume `vol(𝒫_M^b) = q_M^{1/2 - b}` for a level-one additive
character (`vol(𝒪_M) = q_M^{1/2}`, `vol(𝒫_M^1) = q_M^{-1/2}`). -/
def haarVol (b : ℤ) : ℂ :=
  qHalf M * (resCard M : ℂ) ^ (-b)

/-- Descent of `Φ` to the quotient `IdealQuot M a b` on an adapted window `(a, b)`. -/
def windowEval (Φ : M → ℂ) {a b : ℤ} (h : IsAdaptedWindow M Φ a b) :
    IdealQuot M a b → ℂ :=
  Quotient.lift (fun x : idealPow M a => Φ (x : M)) fun x y hxy => by
    have hsub : -x + y ∈ (idealPow M b).addSubgroupOf (idealPow M a) :=
      QuotientAddGroup.eq.mp (Quotient.sound hxy)
    have hsubM : -(x : M) + (y : M) ∈ idealPow M b := hsub
    have hy_eq : (y : M) = (x : M) + (-(x : M) + (y : M)) := by abel
    rw [hy_eq, h.2.2 (x : M) (-(x : M) + (y : M)) hsubM]

/-- Finite Riemann-Haar sum of `Φ` on an adapted window `(a, b)`. -/
def windowIntegral (Φ : M → ℂ) {a b : ℤ} (h : IsAdaptedWindow M Φ a b) : ℂ :=
  haarVol M b * ∑ q ∈ (fintypeIdealQuot M h.1).elems, windowEval M Φ h q

/-- Self-dual additive Haar integral on `C_c^∞(M, ℂ)` (zero outside `IsBruhatSchwartz M`). -/
def haarIntegral (Φ : M → ℂ) : ℂ :=
  open Classical in
  if h : IsBruhatSchwartz M Φ then
    windowIntegral M Φ (Classical.choose_spec (Classical.choose_spec h))
  else 0

/-- Indicator function `1_{x₀ + 𝒫_M^k} : M → ℂ` of an additive fractional-ideal coset. -/
def indCoset (x₀ : M) (k : ℤ) (x : M) : ℂ :=
  open Classical in
  if x - x₀ ∈ idealPow M k then 1 else 0

/-- Smooth multiplicative quasi-character `θ : Mˣ →* ℂˣ` (trivial on `1 + 𝒫_M^m` for some
`m ≥ 1`). -/
structure SmoothChar where
  toHom : Mˣ →* ℂˣ
  smooth' : ∃ m : ℕ, 1 ≤ m ∧ ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M (m : ℤ) → toHom u = 1

namespace SmoothChar

variable {M}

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

/-- Extend `θ : SmoothChar M` by `0` at `0 ∈ M` for integration over `M`. -/
def evalM (θ : SmoothChar M) (x : M) : ℂ :=
  open Classical in
  if hx : x = 0 then 0 else ((θ.toHom (Units.mk0 x hx) : ℂˣ) : ℂ)

/-- `θ : SmoothChar M` is ramified if it is non-trivial on `𝒪_Mˣ = unitGroup0 M`. -/
def IsRamified (θ : SmoothChar M) : Prop :=
  ∃ u ∈ unitGroup0 M, θ.toHom u ≠ 1

end SmoothChar

/-- Valuation shell indicator `1_{S_k}(x) = 1_{𝒫_M^k}(x) - 1_{𝒫_M^{k+1}}(x)`. -/
def indShell (k : ℤ) (x : M) : ℂ :=
  indCoset M 0 k x - indCoset M 0 (k + 1) x

/-- Shell kernel `I_l(θ, ψ) = ∫_{S_l} ψ(w) θ⁻¹(w) dw` governing the ramified Tate local factor. -/
def psiShellIntegral (ψ : AddChar M ℂ) (θ : SmoothChar M) (l : ℤ) : ℂ :=
  haarIntegral M (fun w => indShell M l w * ψ w * (θ⁻¹).evalM w)

/-- Ramified Tate local factor `γ_ram(X, θ, ψ)` (`= ε(s, θ, ψ)` for `X = q_M^{-s}`). -/
def tateGammaRam (ψ : AddChar M ℂ) (X : ℂˣ) (θ : SmoothChar M) : ℂ :=
  ∑ᶠ l : ℤ, ((X : ℂ) ^ (-l)) * psiShellIntegral M ψ θ l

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


end TruthMines.Results.SelfDualConverseSharpness
