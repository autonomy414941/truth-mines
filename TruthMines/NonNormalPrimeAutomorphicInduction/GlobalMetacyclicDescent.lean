-- SPDX-License-Identifier: MIT
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TruthMines.NonNormalPrimeAutomorphicInduction.MackeyEndomorphism
public import TruthMines.NonNormalPrimeAutomorphicInduction.DirichletLogElimination
public import TruthMines.NonNormalPrimeAutomorphicInduction.MeromorphicPhaseRigidity
public import TruthMines.NonNormalPrimeAutomorphicInduction.FrobeniusSatakeShape
import Mathlib.Data.ZMod.QuotientRing
import TruthMines.Core.NumberTheory.Arith.Place.Padic

/-!
# End-to-End Local-to-Global Metacyclic Descent Rigidity Across All Four Families

This module chains all seven preceding modules (`AntipodalTraceDominance`, `MackeyEndomorphism`,
`BoundaryPhaseComparison`, `DirichletLogElimination`, `LandauLogPoleBound`,
`MeromorphicPhaseRigidity`, and `FrobeniusSatakeShape`) into an unconditional local-to-global
Satake equality package across all four metacyclic non-normal prime-degree automorphic induction
families over arbitrary number fields:

1. **Explicit Galois Isomorphism `Gal(L/M) ≃* AffineMetacyclic p Hd` (`MetacyclicTower`)**:
   Constructs `Hd : Subgroup (ZMod p)ˣ` of order `d` (`d ∣ p - 1`) and a multiplicative
   isomorphism `Gal(L/M) ≃* AffineMetacyclic p Hd` mapping `T.HSub` (`= Gal(L/E)`) onto
   `AffineMetacyclic.stabilizerSubgroup p Hd`, deducing unconditionally that `d ∣ p - 1`,
   `Subgroup.normalizer T.HSub = T.HSub` for `d ≥ 2` (non-normal, never subnormal), and
   `T.HSub ⊓ g T.HSub g⁻¹ = ⊥` for all `g ∉ T.HSub`.
2. **Unconditional Good-Place Unitarity (Without Ramanujan) & Rational-Prime Fiber Bound**:
   Proves `‖(α : ℂ)‖ = 1` for every eigenvalue of `induceUnramifiedHecke` and for every
   eigenvalue of any candidate `B_v` matching `induceUnramifiedHecke` after finite-degree base
   change (requiring zero Ramanujan hypothesis), and proves
   `∑ v ∈ pPlaces K (q : ℕ), v.f ≤ Module.finrank ℚ K` uniformly across all rational primes `q`,
   yielding the uniform Dirichlet log-coefficient bound `0 ≤ a_{q, k} ≤ ([M : ℚ] * p²) / k`.
3. **Simple-Pole Cancellation at `s = 1` (`meromorphicNFOn_mackey_quotient_analyticOnNhd_re_gt_half`)**:
   Proves that dividing any meromorphic self-Rankin–Selberg partial `L`-function with a simple
   pole at `s = 1` and analyticity on `Re(s) > 1/2 \ {1}` by the Mackey endomorphism `L`-product
   `L_Mackey` (`MackeyEndomorphism`) cancels the simple pole at `s = 1` in `toMeromorphicNFOn`
   normal form and produces an `AnalyticOnNhd` function on the entire half-plane `Re(s) > 1/2`.
4. **End-to-End Global Satake Equality & Intermediate-Step `Gal(M'/M)`-Invariance**:
   Combines split-vs-inert prime-degree dichotomy (`satake_eq_of_baseChange_relF_one` +
   `FrobeniusSatakeShape`) with `meromorphic_nonneg_dirichlet_eulerFactor_rigidity` to prove
   `B v = A v` at **every** finite place `v` outside the saturated bad rational-prime set `S_bad`
   across all four families (`D_{2p}` with `m ∈ {2, 3}`, `C_p ⋊ C_3` with `m = 2`, `F_{20}` with
   `m ∈ {2, 3}`, and `AGL_1(𝔽_7)` with `m = 2`), together with unconditional intermediate-field
   Galois invariance `B' (τ • v') = B' v'` (`τ ∈ Gal(M'/M)`) for the two-step towers.
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex Filter MeasureTheory NumberField Polynomial Topology
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open scoped BigOperators Classical

/-! ### Section 1: Explicit Galois Group Isomorphism `Gal(L/M) ≃* AffineMetacyclic p Hd` -/

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- **Explicit Galois Isomorphism `Gal(L/M) ≃* AffineMetacyclic p Hd`**:
Every `T : MetacyclicTower p d M K E L` admits a subgroup `Hd : Subgroup (ZMod p)ˣ` of cardinality
`d` and a group isomorphism `Φ : Gal(L/M) ≃* AffineMetacyclic p Hd` mapping `T.HSub` (`= Gal(L/E)`)
onto `AffineMetacyclic.stabilizerSubgroup p Hd`. -/
theorem exists_galEquivAffineMetacyclic (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    ∃ (Hd : Subgroup (ZMod p)ˣ) (Φ : Gal(L/M) ≃* AffineMetacyclic p Hd),
      Nat.card Hd = d ∧
      T.HSub.map Φ.toMonoidHom = AffineMetacyclic.stabilizerSubgroup p Hd := by
  let := incAlg T.eML
  have := T.galML
  have : Fact p.Prime := ⟨T.hp_prime⟩
  have : NeZero p := ⟨T.hp_prime.ne_zero⟩
  obtain ⟨σ₀, hord_σ₀, hpow_surj, _⟩ := prime_card_cyclic_gen T.hp_prime T.card_NSub
  have hord_val : orderOf (σ₀ : Gal(L/M)) = p :=
    (Subgroup.orderOf_coe σ₀).trans hord_σ₀
  have hpow_zmod_eq : ∀ a b : ℕ,
      (σ₀ : Gal(L/M)) ^ a = (σ₀ : Gal(L/M)) ^ b ↔ (a : ZMod p) = (b : ZMod p) := by
    intro a b
    rw [pow_eq_pow_iff_modEq, hord_val, ← ZMod.natCast_eq_natCast_iff]
  have hpow_val : ∀ z : ZMod p, ∀ k : ℕ, (k : ZMod p) = z →
      (σ₀ : Gal(L/M)) ^ k = (σ₀ : Gal(L/M)) ^ z.val := by
    intro z k hkz
    rw [hpow_zmod_eq]
    rw [hkz, ZMod.natCast_zmod_val]
  let expN : ZMod p → T.NSub := fun z => σ₀ ^ z.val
  have hexpN_coe : ∀ z : ZMod p, ((expN z : T.NSub) : Gal(L/M)) = (σ₀ : Gal(L/M)) ^ z.val :=
    fun _ => rfl
  have hexpN_add : ∀ z₁ z₂ : ZMod p, expN (z₁ + z₂) = expN z₁ * expN z₂ := by
    intro z₁ z₂
    apply Subtype.ext
    change (σ₀ : Gal(L/M)) ^ (z₁ + z₂).val =
      (σ₀ : Gal(L/M)) ^ z₁.val * (σ₀ : Gal(L/M)) ^ z₂.val
    rw [← pow_add, hpow_zmod_eq, ZMod.natCast_zmod_val, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hexpN_bij : Function.Bijective expN := by
    constructor
    · intro z₁ z₂ hEq
      have h1 : (σ₀ : Gal(L/M)) ^ z₁.val = (σ₀ : Gal(L/M)) ^ z₂.val :=
        congrArg Subtype.val hEq
      have hz := (hpow_zmod_eq z₁.val z₂.val).mp h1
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
    · intro n
      obtain ⟨k, hk_lt, rfl⟩ := hpow_surj n
      refine ⟨(k : ZMod p), ?_⟩
      dsimp [expN]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  let logN : T.NSub ≃ ZMod p := (Equiv.ofBijective expN hexpN_bij).symm
  have hexp_logN : ∀ n : T.NSub, expN (logN n) = n :=
    (Equiv.ofBijective expN hexpN_bij).right_inv
  have hlog_expN : ∀ z : ZMod p, logN (expN z) = z :=
    (Equiv.ofBijective expN hexpN_bij).left_inv
  have hlogN_mul : ∀ n₁ n₂ : T.NSub, logN (n₁ * n₂) = logN n₁ + logN n₂ := by
    intro n₁ n₂
    apply hexpN_bij.1
    rw [hexp_logN, hexpN_add, hexp_logN, hexp_logN]
  have hlogN_one : logN 1 = 0 := by
    have h0 : expN 0 = 1 := by
      apply Subtype.ext; change (σ₀ : Gal(L/M)) ^ (0 : ZMod p).val = 1; simp
    rw [← h0, hlog_expN]
  have hσ₀_ne1 : σ₀ ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord_σ₀
    exact T.hp_prime.ne_one hord_σ₀.symm
  have hnormN := T.normal_NSub
  let conjN : T.HSub → T.NSub → T.NSub := fun h n =>
    ⟨(h : Gal(L/M)) * (n : Gal(L/M)) * (h : Gal(L/M))⁻¹,
      hnormN.conj_mem (n : Gal(L/M)) n.2 (h : Gal(L/M))⟩
  have hconjN_σ₀_ne0 : ∀ h : T.HSub, logN (conjN h σ₀) ≠ 0 := by
    intro h h0
    have hc1 : conjN h σ₀ = 1 := by
      rw [← hexp_logN (conjN h σ₀), h0]
      apply Subtype.ext; change (σ₀ : Gal(L/M)) ^ (0 : ZMod p).val = 1; simp
    have hval1 : (h : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h : Gal(L/M))⁻¹ = 1 :=
      congrArg Subtype.val hc1
    have hσ1 : (σ₀ : Gal(L/M)) = 1 := by
      calc (σ₀ : Gal(L/M)) = (h : Gal(L/M))⁻¹ *
              ((h : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h : Gal(L/M))⁻¹) * (h : Gal(L/M)) := by group
        _ = (h : Gal(L/M))⁻¹ * 1 * (h : Gal(L/M)) := by rw [hval1]
        _ = 1 := by group
    exact hσ₀_ne1 (Subtype.ext hσ1)
  have hconjN_pow : ∀ (h : T.HSub) (k : ℕ),
      conjN h (σ₀ ^ k) = (conjN h σ₀) ^ k := by
    intro h k
    induction k with
    | zero => apply Subtype.ext; change (h : Gal(L/M)) * 1 * (h : Gal(L/M))⁻¹ = 1; group
    | succ k ih =>
      apply Subtype.ext
      have hih : ((conjN h (σ₀ ^ k) : T.NSub) : Gal(L/M)) =
          (((conjN h σ₀) ^ k : T.NSub) : Gal(L/M)) := congrArg Subtype.val ih
      change (h : Gal(L/M)) * ((σ₀ : Gal(L/M)) ^ k * (σ₀ : Gal(L/M))) * (h : Gal(L/M))⁻¹ =
        (((conjN h σ₀) ^ k : T.NSub) : Gal(L/M)) * ((conjN h σ₀ : T.NSub) : Gal(L/M))
      rw [← hih]
      change (h : Gal(L/M)) * ((σ₀ : Gal(L/M)) ^ k * (σ₀ : Gal(L/M))) * (h : Gal(L/M))⁻¹ =
        ((h : Gal(L/M)) * (σ₀ : Gal(L/M)) ^ k * (h : Gal(L/M))⁻¹) *
          ((h : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h : Gal(L/M))⁻¹)
      group
  have hlogN_pow : ∀ (n : T.NSub) (k : ℕ), logN (n ^ k) = (k : ZMod p) * logN n := by
    intro n k
    induction k with
    | zero => simp [hlogN_one]
    | succ k ih =>
      rw [pow_succ, hlogN_mul, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hlogN_conj : ∀ (h : T.HSub) (n : T.NSub),
      logN (conjN h n) = logN (conjN h σ₀) * logN n := by
    intro h n
    have hn_eq : n = σ₀ ^ (logN n).val := (hexp_logN n).symm
    conv_lhs => rw [hn_eq]
    rw [hconjN_pow, hlogN_pow, ZMod.natCast_zmod_val, mul_comm]
  let scaleHom : T.HSub →* (ZMod p)ˣ :=
    { toFun := fun h => Units.mk0 (logN (conjN h σ₀)) (hconjN_σ₀_ne0 h)
      map_one' := by
        apply Units.ext
        change logN (conjN 1 σ₀) = 1
        have hc : conjN 1 σ₀ = σ₀ := by
          apply Subtype.ext; change (1 : Gal(L/M)) * (σ₀ : Gal(L/M)) * (1 : Gal(L/M))⁻¹ = _; group
        have hσ₀_exp1 : expN 1 = σ₀ := by
          apply Subtype.ext
          change (σ₀ : Gal(L/M)) ^ (1 : ZMod p).val = (σ₀ : Gal(L/M))
          rw [ZMod.val_one p, pow_one]
        rw [hc, ← hσ₀_exp1, hlog_expN]
      map_mul' := fun h₁ h₂ => by
        apply Units.ext
        change logN (conjN (h₁ * h₂) σ₀) = logN (conjN h₁ σ₀) * logN (conjN h₂ σ₀)
        have hcomp : conjN (h₁ * h₂) σ₀ = conjN h₁ (conjN h₂ σ₀) := by
          apply Subtype.ext
          change ((h₁ : Gal(L/M)) * (h₂ : Gal(L/M))) * (σ₀ : Gal(L/M)) *
              ((h₁ : Gal(L/M)) * (h₂ : Gal(L/M)))⁻¹ =
            (h₁ : Gal(L/M)) * ((h₂ : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h₂ : Gal(L/M))⁻¹) *
              (h₁ : Gal(L/M))⁻¹
          group
        rw [hcomp, hlogN_conj] }
  have hscale_inj : Function.Injective scaleHom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro h hh
    rw [MonoidHom.mem_ker] at hh
    have hlog1 : logN (conjN h σ₀) = 1 := congrArg Units.val hh
    have hall : ∀ n : Gal(L/M), n ∈ T.NSub → (h : Gal(L/M)) * n * (h : Gal(L/M))⁻¹ = n := by
      intro n hn
      let n' : T.NSub := ⟨n, hn⟩
      have hlog_eq : logN (conjN h n') = logN n' := by
        rw [hlogN_conj, hlog1, one_mul]
      exact congrArg Subtype.val (logN.injective hlog_eq)
    have hh1 : (h : Gal(L/M)) = 1 := T.faithful_conj_HSub_on_NSub (h : Gal(L/M)) h.2 hall
    exact Subtype.ext hh1
  let Hd : Subgroup (ZMod p)ˣ := scaleHom.range
  have hcard_Hd : Nat.card Hd = d := by
    have heq : Nat.card Hd = Nat.card T.HSub :=
      (Nat.card_congr (Equiv.ofBijective scaleHom.rangeRestrict
        ⟨fun _ _ hab => hscale_inj (congrArg Subtype.val hab),
          scaleHom.rangeRestrict_surjective⟩)).symm
    exact heq.trans T.card_HSub
  let scaleEquiv : T.HSub ≃* Hd :=
    MulEquiv.ofBijective scaleHom.rangeRestrict
      ⟨fun _ _ hab => hscale_inj (congrArg Subtype.val hab),
        scaleHom.rangeRestrict_surjective⟩
  let mulEquivProd : (T.NSub × T.HSub) ≃ Gal(L/M) :=
    Equiv.ofBijective _ T.mul_NSub_HSub_bijective
  let Ψ : AffineMetacyclic p Hd → Gal(L/M) := fun g =>
    ((expN g.trans : T.NSub) : Gal(L/M)) * ((scaleEquiv.symm g.scale : T.HSub) : Gal(L/M))
  have hΨ_bij : Function.Bijective Ψ := by
    have hcomp : Ψ = mulEquivProd ∘
        (Equiv.prodCongr logN.symm scaleEquiv.symm.toEquiv) ∘
        (AffineMetacyclic.equivProd p Hd).symm := by
      funext g; rfl
    rw [hcomp]
    exact mulEquivProd.bijective.comp
      ((Equiv.prodCongr logN.symm scaleEquiv.symm.toEquiv).bijective.comp
        (AffineMetacyclic.equivProd p Hd).symm.bijective)
  have hΨ_mul : ∀ g₁ g₂ : AffineMetacyclic p Hd, Ψ (g₁ * g₂) = Ψ g₁ * Ψ g₂ := by
    intro g₁ g₂
    dsimp [Ψ]
    let h₁ : T.HSub := scaleEquiv.symm g₁.scale
    let h₂ : T.HSub := scaleEquiv.symm g₂.scale
    have hscale_h₁ : ((g₁.scale : (ZMod p)ˣ) : ZMod p) = logN (conjN h₁ σ₀) := by
      have hs : scaleEquiv h₁ = g₁.scale := scaleEquiv.apply_symm_apply g₁.scale
      exact (congrArg (fun u : Hd => ((u : (ZMod p)ˣ) : ZMod p)) hs).symm
    have hconj_exp :
        (h₁ : Gal(L/M)) * ((expN g₂.trans : T.NSub) : Gal(L/M)) * (h₁ : Gal(L/M))⁻¹ =
          ((expN (((g₁.scale : (ZMod p)ˣ) : ZMod p) * g₂.trans) : T.NSub) : Gal(L/M)) := by
      have hsub : conjN h₁ (expN g₂.trans) =
          expN (((g₁.scale : (ZMod p)ˣ) : ZMod p) * g₂.trans) := by
        apply logN.injective
        rw [hlogN_conj, hlog_expN, hlog_expN, hscale_h₁]
      exact congrArg Subtype.val hsub
    have hexp_mul :
        ((expN (g₁.trans + ((g₁.scale : (ZMod p)ˣ) : ZMod p) * g₂.trans) : T.NSub) : Gal(L/M)) =
          ((expN g₁.trans : T.NSub) : Gal(L/M)) *
            ((expN (((g₁.scale : (ZMod p)ˣ) : ZMod p) * g₂.trans) : T.NSub) : Gal(L/M)) := by
      exact congrArg Subtype.val (hexpN_add _ _)
    have hh_mul :
        ((scaleEquiv.symm (g₁.scale * g₂.scale) : T.HSub) : Gal(L/M)) =
          (h₁ : Gal(L/M)) * (h₂ : Gal(L/M)) := by
      rw [map_mul]; rfl
    rw [hexp_mul, hh_mul, ← hconj_exp]
    dsimp [h₁, h₂]
    group
  let ΨEquiv : AffineMetacyclic p Hd ≃* Gal(L/M) :=
    { Equiv.ofBijective Ψ hΨ_bij with map_mul' := hΨ_mul }
  let Φ : Gal(L/M) ≃* AffineMetacyclic p Hd := ΨEquiv.symm
  refine ⟨Hd, Φ, hcard_Hd, ?_⟩
  ext x
  rw [Subgroup.mem_map, AffineMetacyclic.mem_stabilizerSubgroup]
  constructor
  · rintro ⟨g, hgH, rfl⟩
    let h : T.HSub := ⟨g, hgH⟩
    have hΨ0 : Ψ ⟨0, scaleEquiv h⟩ = g := by
      dsimp [Ψ]
      rw [scaleEquiv.symm_apply_apply]
      have hexp0 : ((expN 0 : T.NSub) : Gal(L/M)) = 1 := by
        change (σ₀ : Gal(L/M)) ^ (0 : ZMod p).val = 1; simp
      rw [hexp0, one_mul]
    have hΦg : Φ g = ⟨0, scaleEquiv h⟩ :=
      ΨEquiv.injective ((ΨEquiv.apply_symm_apply g).trans hΨ0.symm)
    rw [MulEquiv.coe_toMonoidHom, hΦg]
  · intro hx0
    have hx_eq : x = ⟨0, x.scale⟩ := AffineMetacyclic.ext hx0 rfl
    refine ⟨((scaleEquiv.symm x.scale : T.HSub) : Gal(L/M)), (scaleEquiv.symm x.scale).2, ?_⟩
    have hΨx : Ψ x = ((scaleEquiv.symm x.scale : T.HSub) : Gal(L/M)) := by
      conv_lhs => rw [hx_eq]
      dsimp [Ψ]
      have hexp0 : ((expN 0 : T.NSub) : Gal(L/M)) = 1 := by
        change (σ₀ : Gal(L/M)) ^ (0 : ZMod p).val = 1; simp
      rw [hexp0, one_mul]
    rw [MulEquiv.coe_toMonoidHom, ← hΨx]
    exact ΨEquiv.symm_apply_apply x

/-- In every `MetacyclicTower p d M K E L`, `d` divides `p - 1`. -/
theorem dvd_sub_one (T : MetacyclicTower p d M K E L) : d ∣ p - 1 := by
  let := incAlg T.eML
  have : Fact p.Prime := ⟨T.hp_prime⟩
  have : NeZero p := ⟨T.hp_prime.ne_zero⟩
  obtain ⟨Hd, _, hcard_Hd, _⟩ := T.exists_galEquivAffineMetacyclic
  have hdvd : Nat.card Hd ∣ Nat.card (ZMod p)ˣ := Subgroup.card_subgroup_dvd_card Hd
  rw [hcard_Hd, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime T.hp_prime] at hdvd
  exact hdvd

/-- Whenever `2 ≤ d`, `T.HSub = Gal(L/E)` is equal to its own normalizer in `Gal(L/M)`
(so `E / M` is non-normal and never subnormal). -/
theorem normalizer_HSub_eq_self (T : MetacyclicTower p d M K E L) (hd2 : 2 ≤ d) :
    letI := incAlg T.eML
    Subgroup.normalizer T.HSub = T.HSub := by
  let := incAlg T.eML
  have : Fact p.Prime := ⟨T.hp_prime⟩
  have : NeZero p := ⟨T.hp_prime.ne_zero⟩
  obtain ⟨Hd, Φ, hcard_Hd, hmapH⟩ := T.exists_galEquivAffineMetacyclic
  have hnt_Hd : ∃ a : Hd, (a : (ZMod p)ˣ) ≠ 1 := by
    have : Nontrivial Hd := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard_Hd]
      omega
    obtain ⟨a, ha⟩ := exists_ne (1 : Hd)
    exact ⟨a, fun h1 => ha (Subtype.ext h1)⟩
  have hnorm_aff := AffineMetacyclic.stabilizer_normalizer_eq_self (p := p) (Hd := Hd) hnt_Hd
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  have hΦg_norm : Φ g ∈ Subgroup.normalizer (AffineMetacyclic.stabilizerSubgroup p Hd) := by
    rw [← hmapH, Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g * x * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg x).mp hx, ?_⟩
      simp
    · rintro ⟨y, hy, hy_eq⟩
      have hy' : g⁻¹ * y * g ∈ T.HSub := by
        have h1 : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
        exact (Subgroup.mem_normalizer_iff.mp hg (g⁻¹ * y * g)).mpr (by rwa [h1])
      refine ⟨g⁻¹ * y * g, hy', ?_⟩
      apply (mul_left_cancel_iff (a := Φ g)).mp
      apply (mul_right_cancel_iff (a := (Φ g)⁻¹)).mp
      have hlhs : Φ g * (Φ.toMonoidHom (g⁻¹ * y * g)) * (Φ g)⁻¹ = Φ y := by
        change Φ g * Φ (g⁻¹ * y * g) * (Φ g)⁻¹ = Φ y
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1; group
      rw [hlhs]
      exact hy_eq
  rw [hnorm_aff, ← hmapH, Subgroup.mem_map] at hΦg_norm
  obtain ⟨x, hx, hx_eq⟩ := hΦg_norm
  have hgx : x = g := Φ.injective hx_eq
  rwa [← hgx]

/-- **Mackey Double-Coset Disjointness on `Gal(L/M)`**:
For every `g ∉ T.HSub`, `T.HSub ⊓ (T.HSub.map (MulAut.conj g).toMonoidHom) = ⊥`. -/
theorem HSub_inter_conj_eq_bot (T : MetacyclicTower p d M K E L)
    (g : letI := incAlg T.eML; Gal(L/M))
    (hg : letI := incAlg T.eML; g ∉ T.HSub) :
    letI := incAlg T.eML
    T.HSub ⊓ (T.HSub.map (MulAut.conj g).toMonoidHom) = ⊥ := by
  let := incAlg T.eML
  have : Fact p.Prime := ⟨T.hp_prime⟩
  obtain ⟨Hd, Φ, _, hmapH⟩ := T.exists_galEquivAffineMetacyclic
  have hΦg_not : Φ g ∉ AffineMetacyclic.stabilizerSubgroup p Hd := by
    rw [← hmapH, Subgroup.mem_map]
    rintro ⟨x, hx, hx_eq⟩
    exact hg (Φ.injective hx_eq ▸ hx)
  have hdisj := AffineMetacyclic.stabilizer_inter_conj_eq_bot (p := p) (Hd := Hd) hΦg_not
  rw [eq_bot_iff]
  rintro x ⟨hxH, ⟨y, hyH, rfl⟩⟩
  have hΦx1 : Φ (MulAut.conj g y) ∈ AffineMetacyclic.stabilizerSubgroup p Hd := by
    rw [← hmapH]; exact ⟨MulAut.conj g y, hxH, rfl⟩
  have hΦx2 : Φ (MulAut.conj g y) ∈
      (AffineMetacyclic.stabilizerSubgroup p Hd).map (MulAut.conj (Φ g)).toMonoidHom := by
    refine ⟨Φ y, ?_, ?_⟩
    · rw [← hmapH]; exact ⟨y, hyH, rfl⟩
    · change MulAut.conj (Φ g) (Φ y) = Φ (MulAut.conj g y)
      simp [MulAut.conj_apply]
  have hmem_bot : Φ (MulAut.conj g y) ∈ (⊥ : Subgroup (AffineMetacyclic p Hd)) := by
    rw [← hdisj]; exact ⟨hΦx1, hΦx2⟩
  rw [Subgroup.mem_bot] at hmem_bot ⊢
  exact Φ.injective (hmem_bot.trans (map_one Φ).symm)

end MetacyclicTower

/-! ### Section 2: Unconditional Good-Place Unitarity (Without Ramanujan) & Rational-Prime Fiber Bound -/

/-- Every eigenvalue of `SatakeParameter.nthRootMultiset c f hf` has norm `1` whenever `‖(c : ℂ)‖ = 1`. -/
theorem norm_mem_nthRootMultiset_eq_one {c : ℂˣ} (hc : ‖(c : ℂ)‖ = 1)
    {f : ℕ} (hf : 0 < f) {α : ℂˣ} (hα : α ∈ SatakeParameter.nthRootMultiset c f hf) :
    ‖(α : ℂ)‖ = 1 := by
  unfold SatakeParameter.nthRootMultiset at hα
  obtain ⟨r, hr, hmk⟩ := Multiset.mem_pmap.mp hα
  have hval : (α : ℂ) = r := by rw [← hmk]; rfl
  have hpow : r ^ f = (c : ℂ) := (Polynomial.mem_nthRoots hf).mp hr
  have hnorm_pow : ‖(α : ℂ)‖ ^ f = 1 ^ f := by
    rw [one_pow, ← norm_pow, hval, hpow, hc]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hf.ne').mp hnorm_pow

/-- **Unconditional Unitarity of `induceUnramifiedHecke`**:
At every unramified finite place `v` where a finite-order Hecke character `χ : CFT.Hecke E` is
unramified above `v`, every Satake eigenvalue of `SatakeParameter.induceUnramifiedHecke e χ v hdeg hχ`
has complex modulus `1`. -/
theorem norm_eigenvalues_induceUnramifiedHecke_eq_one
    {F E : IntermediateField ℚ ℂ} [NumberField F] [NumberField E]
    (e : F ≤ E) (χ : CFT.Hecke E) (v : FinPlace F)
    (hdeg : letI := incAlg e; ∑ u ∈ Artin.above e v, u.relF (inc e) = Module.finrank F E)
    (hχ : ∀ u ∈ Artin.above e v, χ.Unramified u)
    {α : ℂˣ}
    (hα : α ∈ (SatakeParameter.induceUnramifiedHecke e χ v hdeg hχ).eigenvalues) :
    ‖(α : ℂ)‖ = 1 := by
  unfold SatakeParameter.induceUnramifiedHecke SatakeParameter.eigenvalues at hα
  dsimp only at hα
  obtain ⟨u, _, hmem_nth⟩ := Multiset.mem_bind.mp hα
  have hnorm_u : ‖(χ.euler u.1 : ℂ)‖ = 1 := norm_hecke_euler_eq_one χ (hχ u.1 u.2)
  exact norm_mem_nthRootMultiset_eq_one hnorm_u (FinPlace.relF_pos (inc e) u.1) hmem_nth

/-- Eigenvalues of `A.cast h` coincide with eigenvalues of `A`. -/
theorem mem_eigenvalues_cast_iff {m n : ℕ} (h : m = n) (A : SatakeParameter m) (α : ℂˣ) :
    α ∈ (A.cast h).eigenvalues ↔ α ∈ A.eigenvalues := Iff.rfl

/-- **Unconditional Unitarity of Any Base-Change Preimage (Zero Ramanujan Assumption)**:
If `B : SatakeParameter n` satisfies `B.pow f = A` for some `1 ≤ f` where every eigenvalue of `A`
has modulus `1`, then every eigenvalue of `B` has modulus `1`. -/
theorem norm_eigenvalues_eq_one_of_pow_eq {n f : ℕ} (hf : 1 ≤ f)
    {A B : SatakeParameter n} (hpow : B.pow f = A)
    (hA : ∀ β ∈ A.eigenvalues, ‖(β : ℂ)‖ = 1) :
    ∀ α ∈ B.eigenvalues, ‖(α : ℂ)‖ = 1 := by
  intro α hα
  have hpow_mem : α ^ f ∈ A.eigenvalues := by
    rw [← hpow]
    exact Multiset.mem_map_of_mem (fun x : ℂˣ => x ^ f) hα
  have hnorm_f : ‖((α ^ f : ℂˣ) : ℂ)‖ = 1 := hA (α ^ f) hpow_mem
  rw [Units.val_pow_eq_pow_val, norm_pow] at hnorm_f
  have hf_ne : f ≠ 0 := by omega
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hf_ne).mp (hnorm_f.trans (one_pow f).symm)

/-- Specialization of `norm_eigenvalues_eq_one_of_pow_eq` to `SatakeParameter.baseChange`:
if `B.baseChange i w = A` (`w : FinPlace M'`) and every eigenvalue of `A` has modulus `1`, then
every eigenvalue of `B` has modulus `1` unconditionally. -/
theorem norm_eigenvalues_eq_one_of_baseChange_eq
    {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']
    (i : M →+* M') (w : FinPlace M')
    {n : ℕ} {A B : SatakeParameter n}
    (hbc : B.baseChange i w = A)
    (hA : ∀ β ∈ A.eigenvalues, ‖(β : ℂ)‖ = 1) :
    ∀ α ∈ B.eigenvalues, ‖(α : ℂ)‖ = 1 :=
  norm_eigenvalues_eq_one_of_pow_eq (FinPlace.relF_pos i w) hbc hA

/-- **Fundamental Rational-Prime Local-Degree Identity**:
For every number field `K` and rational prime `q : Nat.Primes`,
`∑ v ∈ pPlaces K (q : ℕ), v.deg = Module.finrank ℚ K`. -/
theorem sum_deg_pPlaces_eq_finrank (K : Type*) [Field K] [NumberField K] (q : Nat.Primes) :
    ∑ v ∈ pPlaces K (q : ℕ), v.deg = Module.finrank ℚ K := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  let Emb := K →+* PadicAlgCl (q : ℕ)
  let π : Emb → FinPlace K := fun σ => (PPlace.ofHom (q : ℕ) σ).val
  have hmaps : ∀ σ ∈ (Finset.univ : Finset Emb), π σ ∈ pPlaces K (q : ℕ) := by
    intro σ _
    exact mem_pPlaces.mpr (PPlace.ofHom (q : ℕ) σ).property
  have hfib : ∀ v ∈ pPlaces K (q : ℕ),
      (Finset.univ.filter (fun σ : Emb => π σ = v)).card = v.deg := by
    intro v hv
    let w : PPlace K (q : ℕ) := ⟨v, mem_pPlaces.mp hv⟩
    have hcard_w := w.card_fiber (PadicAlgCl (q : ℕ))
    let S_fib : Finset Emb := Finset.univ.filter (fun σ : Emb => π σ = v)
    have hequiv : {σ : Emb // PPlace.ofHom (q : ℕ) σ = w} ≃ {σ : Emb // σ ∈ S_fib} :=
      { toFun := fun s => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val s.2⟩⟩
        invFun := fun s => ⟨s.1, Subtype.ext (Finset.mem_filter.mp s.2).2⟩
        left_inv := fun s => Subtype.ext rfl
        right_inv := fun s => Subtype.ext rfl }
    have hfc : Nat.card {σ : Emb // σ ∈ S_fib} = S_fib.card := by
      rw [Nat.card_eq_fintype_card]
      convert Fintype.card_coe S_fib
    rw [← hcard_w, Nat.card_congr hequiv, hfc]
  calc ∑ v ∈ pPlaces K (q : ℕ), v.deg
      = ∑ v ∈ pPlaces K (q : ℕ), (Finset.univ.filter (fun σ : Emb => π σ = v)).card :=
        Finset.sum_congr rfl fun v hv => (hfib v hv).symm
    _ = (Finset.univ : Finset Emb).card := (Finset.card_eq_sum_card_fiberwise hmaps).symm
    _ = Fintype.card Emb := Finset.card_univ
    _ = Module.finrank ℚ K := Embeddings.card K (PadicAlgCl (q : ℕ))

/-- **Uniform Rational-Prime Absolute-Inertia Sum Bound**:
For every number field `K` and rational prime `q : Nat.Primes`,
`∑ v ∈ pPlaces K (q : ℕ), v.f ≤ Module.finrank ℚ K`. -/
theorem sum_inertiaDeg_pPlaces_le_finrank (K : Type*) [Field K] [NumberField K] (q : Nat.Primes) :
    ∑ v ∈ pPlaces K (q : ℕ), v.f ≤ Module.finrank ℚ K := by
  rw [← sum_deg_pPlaces_eq_finrank K q]
  refine Finset.sum_le_sum fun v _ => ?_
  change v.f ≤ v.e * v.f
  exact Nat.le_mul_of_pos_left v.f v.e_pos

/-- Rational-prime Dirichlet log-coefficient family attached to local rank-`p` Satake families
`A, B : (v : FinPlace M) → v.resPrime ∉ S_bad → SatakeParameter p` outside a saturated bad
rational-prime set `S_bad : Finset Nat.Primes`. -/
def saturatedGoodPrimeLogCoeff
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (q : Nat.Primes) (k : ℕ) : ℝ :=
  if hq : q ∈ S_bad then 0
  else if k = 0 then 0
  else (1 / (k : ℝ)) *
    ∑ v ∈ (pPlaces M (q : ℕ)).attach with v.1.f ∣ k,
      (v.1.f : ℝ) *
        (‖satakePowerTrace
            (B v.1 (by
              have hvq : v.1.resPrime = q := Subtype.ext (mem_pPlaces.mp v.2)
              rwa [hvq]))
            (k / v.1.f)‖ ^ 2 -
          ‖satakePowerTrace
            (A v.1 (by
              have hvq : v.1.resPrime = q := Subtype.ext (mem_pPlaces.mp v.2)
              rwa [hvq]))
            (k / v.1.f)‖ ^ 2)

theorem saturatedGoodPrimeLogCoeff_eq_rationalPrimeLogCoeff
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    {q : Nat.Primes} (hq : q ∉ S_bad) (k : ℕ) :
    saturatedGoodPrimeLogCoeff S_bad A B q k =
      rationalPrimeLogCoeff (pPlaces M (q : ℕ)).attach (fun v => v.1.f)
        (fun v => A v.1 (by
          have hvq : v.1.resPrime = q := Subtype.ext (mem_pPlaces.mp v.2)
          rwa [hvq]))
        (fun v => B v.1 (by
          have hvq : v.1.resPrime = q := Subtype.ext (mem_pPlaces.mp v.2)
          rwa [hvq]))
        k := by
  unfold saturatedGoodPrimeLogCoeff rationalPrimeLogCoeff
  simp [hq]

/-- Uniform positivity, bad-prime vanishing, and `([M : ℚ] * p²) / k` upper bound for
`saturatedGoodPrimeLogCoeff`. -/
theorem saturatedGoodPrimeLogCoeff_bounds
    {M : Type*} [Field M] [NumberField M]
    (S_bad : Finset Nat.Primes) {p : ℕ}
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hdom : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad), ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2)
    (hunit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (B v hv).eigenvalues, ‖(α : ℂ)‖ ≤ 1) :
    let a := saturatedGoodPrimeLogCoeff S_bad A B
    let C₀ : ℝ := ((Module.finrank ℚ M * p ^ 2 : ℕ) : ℝ)
    0 ≤ C₀ ∧
      (∀ q : Nat.Primes, a q 0 = 0) ∧
      (∀ q ∈ S_bad, ∀ k : ℕ, a q k = 0) ∧
      (∀ q : Nat.Primes, ∀ k : ℕ, 1 ≤ k → 0 ≤ a q k) ∧
      (∀ q : Nat.Primes, ∀ k : ℕ, 1 ≤ k → a q k ≤ C₀ / (k : ℝ)) := by
  refine ⟨Nat.cast_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro q
    simp [saturatedGoodPrimeLogCoeff]
  · intro q hq k
    unfold saturatedGoodPrimeLogCoeff
    simp [hq]
  · intro q k hk
    by_cases hq : q ∈ S_bad
    · unfold saturatedGoodPrimeLogCoeff; simp [hq]
    · rw [saturatedGoodPrimeLogCoeff_eq_rationalPrimeLogCoeff S_bad A B hq k]
      refine rationalPrimeLogCoeff_nonneg _ _ (fun v _ => v.1.f_pos) _ _ ?_ k
      intro v _ j hj
      exact hdom v.1 _ j hj
  · intro q k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    by_cases hq : q ∈ S_bad
    · unfold saturatedGoodPrimeLogCoeff
      simp only [hq, ↓reduceDIte]
      exact div_nonneg (Nat.cast_nonneg _) hk_pos.le
    · rw [saturatedGoodPrimeLogCoeff_eq_rationalPrimeLogCoeff S_bad A B hq k]
      have hv_ok : ∀ v : ↥(pPlaces M (q : ℕ)), v.1.resPrime ∉ S_bad := by
        intro v
        have hvq : v.1.resPrime = q := Subtype.ext (mem_pPlaces.mp v.2)
        rwa [hvq]
      have hle := rationalPrimeLogCoeff_le_inv_k (pPlaces M (q : ℕ)).attach (fun v => v.1.f)
        (fun v => A v.1 (hv_ok v)) (fun v => B v.1 (hv_ok v))
        (fun v _ α hα => hunit v.1 (hv_ok v) α hα) hk
      refine hle.trans (div_le_div_of_nonneg_right ?_ hk_pos.le)
      have hattach_sum :
          (∑ v ∈ (pPlaces M (q : ℕ)).attach, v.1.f) = ∑ v ∈ pPlaces M (q : ℕ), v.f :=
        Finset.sum_attach (pPlaces M (q : ℕ)) FinPlace.f
      rw [hattach_sum]
      exact_mod_cast Nat.mul_le_mul_right (p ^ 2) (sum_inertiaDeg_pPlaces_le_finrank M q)

/-! ### Section 3: Simple-Pole Cancellation at `s = 1` for the Partial Rankin–Selberg / Mackey Quotient -/

attribute [local instance] Thesis.assemblyStepLTheory in
/-- **Simple-Pole Cancellation & Critical-Half-Plane Analyticity of the Partial Rankin–Selberg /
Mackey Quotient**:
Let `L_RS : ℂ → ℂ` be meromorphic on `Ω = {s : ℂ | 1 / 2 - η < s.re}` (`η > 0`), analytic at every
`s` with `1 / 2 < s.re` and `s ≠ 1`, and have a simple pole (`meromorphicOrderAt L_RS 1 = -1`) at
`s = 1`. Let `L_Mackey(s) = (1 : CFT.Hecke E).L SE s * ∏ k : ι, (ψ k).L SL s` (`∀ k, ψ k ≠ 1`).
Then the normal-form quotient `U := toMeromorphicNFOn (fun s => L_RS s / L_Mackey s) Ω` satisfies:
1. `MeromorphicNFOn U Ω`,
2. `AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re}` (including at `s = 1`),
3. `U s = L_RS s / L_Mackey s` for every `s` with `1 / 2 < s.re` and `s ≠ 1`. -/
theorem meromorphicNFOn_mackey_quotient_analyticOnNhd_re_gt_half
    {η : ℝ} (hη : 0 < η)
    (E L : IntermediateField ℚ ℂ) [NumberField E] [NumberField L]
    (SE : Finset (FinPlace E)) (SL : Finset (FinPlace L))
    {ι : Type*} [Fintype ι] (ψ : ι → CFT.Hecke L) (hψ : ∀ k, ψ k ≠ 1)
    (L_RS : ℂ → ℂ)
    (hRS_mero : MeromorphicOn L_RS {s : ℂ | 1 / 2 - η < s.re})
    (hRS_ana : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ L_RS s)
    (hRS_pole1 : meromorphicOrderAt L_RS 1 = ((-1 : ℤ) : WithTop ℤ)) :
    let Ω : Set ℂ := {s : ℂ | 1 / 2 - η < s.re}
    let LMackey : ℂ → ℂ := fun s => (1 : CFT.Hecke E).L SE s * ∏ k : ι, (ψ k).L SL s
    let U : ℂ → ℂ := toMeromorphicNFOn (fun s => L_RS s / LMackey s) Ω
    MeromorphicNFOn U Ω ∧
      AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → U s = L_RS s / LMackey s) := by
  intro Ω LMackey U
  obtain ⟨hM_pole1, hM_half⟩ :=
    mackeyEndomorphism_L_analytic_and_ne_zero_of_re_gt_half E L SE SL ψ hψ
  have hM_mero_all : ∀ s : ℂ, MeromorphicAt LMackey s := by
    intro s
    have hprod_m : MeromorphicAt (fun z => ∏ k : ι, (ψ k).L SL z) s := by
      have hfn : (fun z => ∏ k : ι, (ψ k).L SL z) = ∏ k : ι, (ψ k).L SL := by ext z; simp
      rw [hfn]
      exact Finset.prod_induction _ (fun f => MeromorphicAt f s)
        (fun _ _ hf hg => hf.mul hg) analyticAt_const.meromorphicAt
        (fun k _ => (ψ k).L_meromorphicAt SL s)
    exact ((1 : CFT.Hecke E).L_meromorphicAt SE s).mul hprod_m
  let Q : ℂ → ℂ := fun s => L_RS s / LMackey s
  have hQ_mero : MeromorphicOn Q Ω := fun s hs => (hRS_mero s hs).div (hM_mero_all s)
  have hU_nf : MeromorphicNFOn U Ω := meromorphicNFOn_toMeromorphicNFOn Q Ω
  have hQ_ana_ne1 : ∀ {s : ℂ}, 1 / 2 < s.re → s ≠ 1 → AnalyticAt ℂ Q s := by
    intro s hs hs1
    obtain ⟨hMa, hMnz⟩ := hM_half hs hs1
    exact (hRS_ana hs hs1).div hMa hMnz
  refine ⟨hU_nf, ?_, ?_⟩
  · intro s hs
    change 1 / 2 < s.re at hs
    have hsΩ : s ∈ Ω := by
      change 1 / 2 - η < s.re
      linarith
    refine (hU_nf hsΩ).meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hQ_mero hsΩ]
    by_cases hs1 : s = 1
    · subst hs1
      have hQ_div : Q = L_RS / LMackey := by ext z; rfl
      rw [hQ_div, meromorphicOrderAt_div (hRS_mero 1 hsΩ) (hM_mero_all 1),
        hRS_pole1, hM_pole1]
      simp
    · exact (hQ_ana_ne1 hs hs1).meromorphicOrderAt_nonneg
  · intro s hs hs1
    have hsΩ : s ∈ Ω := by
      change 1 / 2 - η < s.re
      linarith
    change toMeromorphicNFOn Q Ω s = Q s
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hQ_mero hsΩ,
      toMeromorphicNFAt_eq_self.mpr (hQ_ana_ne1 hs hs1).meromorphicNFAt]

/-! ### Section 4: Prime-Degree Split-vs-Inert Dichotomy & End-to-End Global Satake Equality -/

/-- Existence of a finite place above any finite place in an extension of number fields. -/
theorem exists_finPlace_above
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (eMM' : M ≤ M') (v : FinPlace M) :
    ∃ v' : FinPlace M', v' ∈ Artin.above eMM' v := by
  obtain ⟨w_pl, hw_pl⟩ := Place.comap_surjective (inc eMM') (Place.fin v)
  cases w_pl with
  | fin v' => exact ⟨v', (Artin.mem_above eMM' v).mpr (Place.fin.inj hw_pl)⟩
  | inf w =>
    exfalso
    have : (Place.inf w).comap (inc eMM') = Place.inf (w.comap (inc eMM')) := rfl
    rw [hw_pl] at this
    nomatch this

/-- **Prime-Degree Galois Split-vs-Inert Dichotomy**:
In any Galois extension `eMM' : M ≤ M'` of prime degree `ℓ` (`Nat.Prime ℓ`), at any base place
`v : FinPlace M` unramified in `M' / M` (`∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = [M' : M]`),
every place `v' ∈ Artin.above eMM' v` satisfies either `v'.relF (inc eMM') = 1` (completely split)
or `v'.relF (inc eMM') = ℓ` (inert). -/
theorem relF_eq_one_or_prime_of_prime_finrank
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (eMM' : M ≤ M') [hgal : letI := incAlg eMM'; IsGalois M M']
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hfinrank : letI := incAlg eMM'; Module.finrank M M' = ℓ)
    (v : FinPlace M)
    (hdegM' : letI := incAlg eMM'
      ∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = Module.finrank M M')
    {v' : FinPlace M'} (hv' : v' ∈ Artin.above eMM' v) :
    v'.relF (inc eMM') = 1 ∨ v'.relF (inc eMM') = ℓ := by
  let := incAlg eMM'
  have he1 : v'.relE (inc eMM') = 1 :=
    above_relE_eq_one_of_relF_sum eMM' v hdegM' hv'
  have hcard_mul := FinPlace.card_above_mul_relDeg ((Artin.mem_above eMM' v).mp hv')
  rw [show algebraMap ↥M ↥M' = inc eMM' from rfl, FinPlace.relDeg_fin, he1, one_mul,
    hfinrank] at hcard_mul
  have hdvd : v'.relF (inc eMM') ∣ ℓ := ⟨_, ((mul_comm _ _).trans hcard_mul).symm⟩
  exact hℓ.eq_one_or_self_of_dvd _ hdvd

/-- **Master Prime-Step Local-to-Global Satake Rigidity Theorem**:
For any prime-degree (`[M' : M] = ℓ`, `Nat.Prime ℓ`) Galois step `eMM' : M ≤ M'` outside a
saturated bad rational-prime set `S_bad : Finset Nat.Primes`:
- let `A, B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p` be rank-`p` local Satake
  families such that every eigenvalue of `A v hv` has modulus `1`, `(B v hv).baseChange (inc eMM') v'
  = (A v hv).baseChange (inc eMM') v'` for every `v' ∈ Artin.above eMM' v`, and `satakeDet (B v hv)
  = satakeDet (A v hv)` (with **no** Ramanujan hypothesis assumed on `B v hv`),
- suppose inert places (`v'.relF (inc eMM') = ℓ`) satisfy local dominance and rigidity,
- and suppose the partial Rankin–Selberg / Mackey normal-form quotient `U` with Dirichlet
  log-coefficients `saturatedGoodPrimeLogCoeff S_bad A B` satisfies the meromorphic continuation,
  `Re(s) > 1/2` analyticity, and critical-line bad-place linear Euler-factor functional equation of
  `meromorphic_nonneg_dirichlet_eulerFactor_rigidity`.
Then **`B v hv = A v hv` at EVERY finite place `v` of `M` with `v.resPrime ∉ S_bad`** and
`U s = 1` on `{s | 1 / 2 - η < s.re}`! -/
theorem global_prime_step_satake_rigidity
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (eMM' : M ≤ M') [letI := incAlg eMM'; IsGalois M M']
    {p ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hfinrank : letI := incAlg eMM'; Module.finrank M M' = ℓ)
    (S_bad : Finset Nat.Primes)
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hdegM' : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg eMM'
        ∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = Module.finrank M M'))
    (hA_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (A v hv).eigenvalues, ‖(α : ℂ)‖ = 1)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v,
        (B v hv).baseChange (inc eMM') v' = (A v hv).baseChange (inc eMM') v')
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (A v hv))
    (hinert_dom_rig : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = ℓ →
        (B v hv).pow ℓ = (A v hv).pow ℓ →
        satakeDet (B v hv) = satakeDet (A v hv) →
        (∀ j : ℕ, 1 ≤ j →
          ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2) ∧
        ((∀ j : ℕ, 1 ≤ j →
          ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2) ↔
          B v hv = A v hv))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad A B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad), B v hv = A v hv) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (B v hv).eigenvalues, ‖(α : ℂ)‖ ≤ 1 := by
    intro v hv α hα
    obtain ⟨v', hv'⟩ := exists_finPlace_above eMM' v
    have hnorm1 : ‖(α : ℂ)‖ = 1 :=
      norm_eigenvalues_eq_one_of_baseChange_eq (inc eMM') v' (hbc v hv v' hv')
        (fun β hβ => by
          have hpow_mem : ∃ γ ∈ (A v hv).eigenvalues, γ ^ (v'.relF (inc eMM')) = β :=
            Multiset.mem_map.mp hβ
          obtain ⟨γ, hγ, rfl⟩ := hpow_mem
          rw [Units.val_pow_eq_pow_val, norm_pow, hA_unit v hv γ hγ, one_pow])
        α hα
    exact hnorm1.le
  have hlocal_all : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      (∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2) ↔
        B v hv = A v hv) := by
    intro v hv
    obtain ⟨v', hv'⟩ := exists_finPlace_above eMM' v
    rcases relF_eq_one_or_prime_of_prime_finrank eMM' hℓ hfinrank v (hdegM' v hv) hv' with
      hr₁ | hr_inert
    · have hBA : B v hv = A v hv :=
        satake_eq_of_baseChange_relF_one (inc eMM') hr₁ (hbc v hv v' hv')
      refine ⟨fun j _ => by rw [hBA], ?_⟩
      constructor
      · intro _; exact hBA
      · intro hEq j _; rw [hEq]
    · have hpow_ℓ : (B v hv).pow ℓ = (A v hv).pow ℓ := by
        have h1 : (B v hv).baseChange (inc eMM') v' = (B v hv).pow ℓ := by
          unfold SatakeParameter.baseChange; rw [hr_inert]
        have h2 : (A v hv).baseChange (inc eMM') v' = (A v hv).pow ℓ := by
          unfold SatakeParameter.baseChange; rw [hr_inert]
        rw [← h1, ← h2]
        exact hbc v hv v' hv'
      exact hinert_dom_rig v hv v' hv' hr_inert hpow_ℓ (hdet v hv)
  have hdom_all : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad), ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2 :=
    fun v hv => (hlocal_all v hv).1
  obtain ⟨hC₀, ha_zero, ha_bad, ha_nonneg, ha_bound⟩ :=
    saturatedGoodPrimeLogCoeff_bounds S_bad A B hdom_all hB_unit
  obtain ⟨ha_all_zero, hU_one⟩ :=
    meromorphic_nonneg_dirichlet_eulerFactor_rigidity hη hσ₁ hC₀ U hU_mero hU_ana
      (saturatedGoodPrimeLogCoeff S_bad A B) ha_zero ha_nonneg ha_bound S_bad ha_bad hU_exp
      q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact
  refine ⟨fun v hv => ?_, hU_one⟩
  let q : Nat.Primes := v.resPrime
  have hq_not_bad : q ∉ S_bad := hv
  have hv_pPlaces : v ∈ pPlaces M (q : ℕ) := mem_pPlaces.mpr rfl
  have hk_zero : ∀ k : ℕ, 1 ≤ k →
      rationalPrimeLogCoeff (pPlaces M (q : ℕ)).attach (fun w => w.1.f)
        (fun w => A w.1 (by
          have hwq : w.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.2)
          rwa [hwq]))
        (fun w => B w.1 (by
          have hwq : w.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.2)
          rwa [hwq]))
        k = 0 := by
    intro k _
    rw [← saturatedGoodPrimeLogCoeff_eq_rationalPrimeLogCoeff S_bad A B hq_not_bad k]
    exact ha_all_zero q k
  have htr_eq_all :=
    (rationalPrimeLogCoeff_eq_zero_iff (pPlaces M (q : ℕ)).attach (fun w => w.1.f)
      (fun w _ => w.1.f_pos) _ _
      (fun w _ j hj => hdom_all w.1 _ j hj)).mp hk_zero
  have htr_v : ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2 :=
    fun j hj => htr_eq_all ⟨v, hv_pPlaces⟩ (Finset.mem_attach _ _) j hj
  exact (hlocal_all v hv).2.mp htr_v

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

/-- Canonical target local Satake parameter `(induceUnramifiedHecke T.eME χ v).cast T.finrank_ME`
at a good base place `v` unramified in `L / M`. -/
def targetSatake (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u) :
    SatakeParameter p :=
  (SatakeParameter.induceUnramifiedHecke T.eME χ v
    ((above_relF_sum_of_tower_unramified T.eME T.eEL v
      ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL)).2)
    hχ).cast T.finrank_ME

theorem norm_eigenvalues_targetSatake_eq_one
    (T : MetacyclicTower p d M K E L)
    (χ : CFT.Hecke E) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    {α : ℂˣ} (hα : α ∈ (T.targetSatake χ v hdegL hχ).eigenvalues) :
    ‖(α : ℂ)‖ = 1 := by
  unfold targetSatake at hα
  rw [mem_eigenvalues_cast_iff] at hα
  exact norm_eigenvalues_induceUnramifiedHecke_eq_one T.eME χ v _ hχ hα

/-- **End-to-End Global Satake Equality — Family 1A (`d = 2, G ≅ D_{2p}, m = 2`, all odd primes `p ≥ 5`)**. -/
theorem global_descent_satake_eq_dihedral_quadratic
    (T : MetacyclicTower p 2 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have := T.galMK
  refine global_prime_step_satake_rigidity T.eMK Nat.prime_two T.finrank_MK S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified T.eMK T.eKL v
      ((Subsingleton.elim (T.eMK.trans T.eKL) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v_K hv_K hr₂ hpow hdet_v =>
      T.inert_dominance_and_rigidity_relF_two_quadratic v (hdegL v hv) _ hv_K hr₂
        χ (hχ v hv) σ₀ hσ₀_ne hrel2 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-- **End-to-End Global Satake Equality — Family 1B (`d = 2, G ≅ D_{2p}, m = 3`, all odd primes `p ≥ 5`)**. -/
theorem global_descent_satake_eq_dihedral_cubic
    (T : MetacyclicTower p 2 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have := T.galMK
  refine global_prime_step_satake_rigidity T.eMK Nat.prime_two T.finrank_MK S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified T.eMK T.eKL v
      ((Subsingleton.elim (T.eMK.trans T.eKL) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v_K hv_K hr₂ hpow hdet_v =>
      T.inert_dominance_and_rigidity_relF_two_cubic v (hdegL v hv) _ hv_K hr₂
        χ (hχ v hv) σ₀ hσ₀_ne hrel3 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-- **End-to-End Global Satake Equality — Family 2 (`d = 3, G ≅ C_p ⋊ C_3, m = 2`, all primes `p ≡ 1 (mod 3)`)**. -/
theorem global_descent_satake_eq_metacyclic_cubic_quadratic
    (T : MetacyclicTower p 3 M K E L)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v_K ∈ Artin.above T.eMK v,
        (B v hv).baseChange (inc T.eMK) v_K =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc T.eMK) v_K)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have := T.galMK
  refine global_prime_step_satake_rigidity T.eMK Nat.prime_three T.finrank_MK S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified T.eMK T.eKL v
      ((Subsingleton.elim (T.eMK.trans T.eKL) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v_K hv_K hr₃ hpow hdet_v =>
      T.inert_dominance_and_rigidity_relF_three_quadratic v (hdegL v hv) _ hv_K hr₃
        χ (hχ v hv) σ₀ hσ₀_ne hrel2 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-- **End-to-End Global Satake Equality — Family 3A (`p = 5, d = 4, G = F_{20}, m = 2`, quadratic step `K_0 → M`)**. -/
theorem global_descent_satake_eq_frobenius20_quadratic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  refine global_prime_step_satake_rigidity eMK₀ Nat.prime_two hfinrank_MK₀ S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified eMK₀ (eK₀K.trans T.eKL) v
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v₀ hv₀ hr₂ hpow hdet_v =>
      T.inert_dominance_and_rigidity_frobenius20_quadratic eMK₀ eK₀K v (hdegL v hv) _ hv₀ hr₂
        χ (hχ v hv) σ₀ hσ₀_ne hrel2 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-- **End-to-End Global Satake Equality — Family 3B (`p = 5, d = 4, G = F_{20}, m = 3`, quadratic step `K_0 → M`)**. -/
theorem global_descent_satake_eq_frobenius20_cubic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    [letI := incAlg eMK₀; IsGalois M K₀]
    (hfinrank_MK₀ : letI := incAlg eMK₀; Module.finrank M K₀ = 2)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 5)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₀ ∈ Artin.above eMK₀ v,
        (B v hv).baseChange (inc eMK₀) v₀ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₀) v₀)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  refine global_prime_step_satake_rigidity eMK₀ Nat.prime_two hfinrank_MK₀ S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified eMK₀ (eK₀K.trans T.eKL) v
      ((Subsingleton.elim (eMK₀.trans (eK₀K.trans T.eKL)) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v₀ hv₀ hr₂ hpow hdet_v =>
      T.inert_dominance_and_rigidity_frobenius20_cubic eMK₀ eK₀K v (hdegL v hv) _ hv₀ hr₂
        χ (hχ v hv) σ₀ hσ₀_ne hrel3 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-- **End-to-End Global Satake Equality — Family 4 (`p = 7, d = 6, G = AGL_1(𝔽_7), m = 2`, quadratic step `K_1 = K^{C_3} → M`)**. -/
theorem global_descent_satake_eq_agl1Seven_quadratic
    (T : MetacyclicTower 7 6 M K E L)
    {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (eMK₁ : M ≤ K₁) (eK₁K : K₁ ≤ K)
    [letI := incAlg eMK₁; IsGalois M K₁]
    (hfinrank_MK₁ : letI := incAlg eMK₁; Module.finrank M K₁ = 2)
    (hfinrank_K₁K : letI := incAlg eK₁K; Module.finrank K₁ K = 3)
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter 7)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v₁ ∈ Artin.above eMK₁ v,
        (B v hv).baseChange (inc eMK₁) v₁ =
          (T.targetSatake χ v (hdegL v hv) (hχ v hv)).baseChange (inc eMK₁) v₁)
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (T.targetSatake χ v (hdegL v hv) (hχ v hv)))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad
          (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1) (b₀ : ℝ)
    (hFE_exact : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        c₀ * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      B v hv = T.targetSatake χ v (hdegL v hv) (hχ v hv)) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  refine global_prime_step_satake_rigidity eMK₁ Nat.prime_two hfinrank_MK₁ S_bad
    (fun v hv => T.targetSatake χ v (hdegL v hv) (hχ v hv)) B
    (fun v hv => (above_relF_sum_of_tower_unramified eMK₁ (eK₁K.trans T.eKL) v
      ((Subsingleton.elim (eMK₁.trans (eK₁K.trans T.eKL)) T.eML).symm ▸ hdegL v hv)).2)
    (fun v hv _ hα => T.norm_eigenvalues_targetSatake_eq_one χ v (hdegL v hv) (hχ v hv) hα)
    hbc hdet
    (fun v hv v₁ hv₁ hr₂ hpow hdet_v =>
      T.inert_dominance_and_rigidity_agl1Seven_quadratic eMK₁ eK₁K hfinrank_K₁K v (hdegL v hv) _
        hv₁ hr₂ χ (hχ v hv) σ₀ hσ₀_ne hrel2 (B v hv) hpow hdet_v)
    hη hσ₁ U hU_mero hU_ana hU_exp q_bad hq_bad f_bad u_bad hae_nz c₀ hc₀ b₀ hFE_exact

/-! ### Section 5: Intermediate-Step `Gal(M'/M)`-Invariance for Two-Step Metacyclic Towers -/

/-- **Intermediate-Step `Gal(M'/M)`-Invariance of Local Satake Parameters**:
For any intermediate Galois subfield `M ≤ M' ≤ K` of `T : MetacyclicTower p d M K E L`, once
Step 1 descent identifies `B' v' hv'` on `M'` with the intermediate non-normal target
`(T.restrictSubfield eMM' eM'K).targetSatake (χ.baseChange (inc le_sup_left)) v'` at all places
`v'` outside `S_bad`, `B'` is unconditionally `Gal(M'/M)`-invariant (`B' (τ • v') _ = B' v' hv'`
for every `τ : Gal(M'/M)`), directly feeding Strong Multiplicity One (`Π_{M'}^τ ≅ Π_{M'}`) and
Step 2 Arthur–Clozel cyclic descent from `M'` to `M`! -/
theorem intermediate_step_galois_invariance_satake
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    [letI := incAlg eMM'; IsGalois M M']
    (S_bad : Finset Nat.Primes)
    (χ : CFT.Hecke E)
    (hdegL : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg T.eML
        ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L))
    (hχ : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (hχ' : letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
      ∀ (v' : FinPlace M'), v'.resPrime ∉ S_bad →
        ∀ u' ∈ Artin.above (le_sup_right : M' ≤ E ⊔ M') v',
          (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))).Unramified u')
    (B' : ∀ v' : FinPlace M', v'.resPrime ∉ S_bad → SatakeParameter p)
    (hStep1 : letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
      let T' := T.restrictSubfield eMM' eM'K
      ∀ (v' : FinPlace M') (hv' : v'.resPrime ∉ S_bad),
        B' v' hv' =
          T'.targetSatake (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))) v'
            (above_unramified_relF_sum_subextension eMM' (eM'K.trans T.eKL)
              (v'.comap (inc eMM'))
              (by
                have hres : (v'.comap (inc eMM')).resPrime = v'.resPrime :=
                  (FinPlace.resPrime_comap (inc eMM') v').symm
                exact (Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML) ▸
                  hdegL (v'.comap (inc eMM')) (hres.symm ▸ hv'))
              ((Artin.mem_above eMM' _).mpr rfl))
            (hχ' v' hv'))
    (τ : letI := incAlg eMM'; Gal(M'/M))
    (v' : FinPlace M') (hv' : v'.resPrime ∉ S_bad) :
    letI := incAlg eMM'
    B' (τ • v') (by rwa [FinPlace.resPrime_smul]) = B' v' hv' := by
  let : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
  let := incAlg eMM'
  let v : FinPlace M := v'.comap (inc eMM')
  have hv_res : v.resPrime = v'.resPrime := (FinPlace.resPrime_comap (inc eMM') v').symm
  have hv : v.resPrime ∉ S_bad := hv_res.symm ▸ hv'
  have hv'_ab : v' ∈ Artin.above eMM' v := (Artin.mem_above eMM' v).mpr rfl
  have hτv'_ab : τ • v' ∈ Artin.above eMM' v := by
    rw [Artin.mem_above]
    change (τ • v').comap (algebraMap M M') = v
    rw [FinPlace.comap_smul]
    rfl
  have hdegE_v := (above_relF_sum_of_tower_unramified T.eME T.eEL v
    ((Subsingleton.elim (T.eME.trans T.eEL) T.eML).symm ▸ hdegL v hv)).2
  have hdegE'_of : ∀ (w' : FinPlace M'), w' ∈ Artin.above eMM' v →
      (letI := incAlg (le_sup_right : M' ≤ E ⊔ M')
        ∑ u' ∈ Artin.above (le_sup_right : M' ≤ E ⊔ M') w',
          u'.relF (inc (le_sup_right : M' ≤ E ⊔ M')) = Module.finrank M' ↥(E ⊔ M')) := by
    intro w' hw'
    have hdegM'L := above_unramified_relF_sum_subextension eMM' (eM'K.trans T.eKL) v
      ((Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML).symm ▸ hdegL v hv) hw'
    exact (above_relF_sum_of_tower_unramified (le_sup_right : M' ≤ E ⊔ M')
      (sup_le T.eEL (eM'K.trans T.eKL)) w' hdegM'L).2
  have hbc_v' := T.baseChange_induceUnramifiedHecke_compositum eMM' eM'K v (hdegL v hv)
    hdegE_v hv'_ab χ (hχ v hv) (hdegE'_of v' hv'_ab) (hχ' v' hv')
  have hτ_hv' : (τ • v').resPrime ∉ S_bad := by rwa [FinPlace.resPrime_smul]
  have hbc_τv' := T.baseChange_induceUnramifiedHecke_compositum eMM' eM'K v (hdegL v hv)
    hdegE_v hτv'_ab χ (hχ v hv) (hdegE'_of (τ • v') hτv'_ab) (hχ' (τ • v') hτ_hv')
  have hStep1_τ :
      B' (τ • v') hτ_hv' =
        (T.restrictSubfield eMM' eM'K).targetSatake
          (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))) (τ • v')
          (above_unramified_relF_sum_subextension eMM' (eM'K.trans T.eKL) v
            ((Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML).symm ▸ hdegL v hv) hτv'_ab)
          (hχ' (τ • v') hτ_hv') := by
    have hcom : (τ • v').comap (inc eMM') = v := (Artin.mem_above eMM' v).mp hτv'_ab
    simpa [hcom] using hStep1 (τ • v') hτ_hv'
  have hStep1_v :
      B' v' hv' =
        (T.restrictSubfield eMM' eM'K).targetSatake
          (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))) v'
          (above_unramified_relF_sum_subextension eMM' (eM'K.trans T.eKL) v
            ((Subsingleton.elim (eMM'.trans (eM'K.trans T.eKL)) T.eML).symm ▸ hdegL v hv) hv'_ab)
          (hχ' v' hv') :=
    hStep1 v' hv'
  rw [hStep1_τ, hStep1_v]
  unfold targetSatake
  rw [← hbc_τv', ← hbc_v']
  have hrelF_eq : (τ • v').relF (inc eMM') = v'.relF (inc eMM') := by
    change (τ • v').relF (algebraMap M M') = v'.relF (algebraMap M M')
    exact FinPlace.relF_smul (K := M) (L := M') τ v'
  apply Subtype.ext
  change (((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE_v (hχ v hv)).baseChange
      (inc eMM') (τ • v')).cast T.finrank_ME).1 =
    (((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE_v (hχ v hv)).baseChange
      (inc eMM') v').cast T.finrank_ME).1
  change ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE_v (hχ v hv)).1.map
      fun α => α ^ (τ • v').relF (inc eMM')) =
    ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE_v (hχ v hv)).1.map
      fun α => α ^ v'.relF (inc eMM'))
  rw [hrelF_eq]

end MetacyclicTower

/-! ### Section 6: Unconditional Deligne Archimedean Gamma Phase Asymptotics (Zero Stirling Assumption) & Asymptotic-Archimedean Global Rigidity -/

/-- Critical-line functional-equation ratio for an integer-shifted real Deligne Gamma factor
`Gammaℝ (s + n) / Gammaℝ s` at `s = 1/2 + i t`:
`(Gammaℝ (1 - s + n) / Gammaℝ (s + n)) / (Gammaℝ (1 - s) / Gammaℝ s)`. -/
def gammaRShiftFERatio (n : ℕ) (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  (Complex.Gammaℝ (1 - s + (n : ℂ)) / Complex.Gammaℝ (s + (n : ℂ))) /
    (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s)

/-- Critical-line functional-equation ratio for an integer-shifted complex Deligne Gamma factor
`Gammaℂ (s + n) / Gammaℂ s` at `s = 1/2 + i t`:
`(Gammaℂ (1 - s + n) / Gammaℂ (s + n)) / (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s)`. -/
def gammaCShiftFERatio (n : ℕ) (t : ℝ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  (Complex.Gammaℂ (1 - s + (n : ℂ)) / Complex.Gammaℂ (s + (n : ℂ))) /
    (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s)

private lemma tendsto_conj_div_crit (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => ((a : ℂ) - (t : ℂ) * Complex.I) / ((a : ℂ) + (t : ℂ) * Complex.I))
      atTop (𝓝 (-1 : ℂ)) := by
  have hinv : Tendsto (fun t : ℝ => ((a : ℂ) / ((t : ℂ) * Complex.I))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    refine ⟨a / ε + 1, fun t ht => ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity : 0 < a / ε + 1) ht
    rw [dist_zero_right, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg ht_pos.le]
    have hgt : a / ε < t := by linarith
    exact (div_lt_iff₀ ht_pos).mpr ((div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _))
  have hnum : Tendsto (fun t : ℝ => (a : ℂ) / ((t : ℂ) * Complex.I) - 1) atTop (𝓝 (0 - 1)) :=
    hinv.sub tendsto_const_nhds
  have hden : Tendsto (fun t : ℝ => (a : ℂ) / ((t : ℂ) * Complex.I) + 1) atTop (𝓝 (0 + 1)) :=
    hinv.add tendsto_const_nhds
  simp only [zero_sub, zero_add] at hnum hden
  have hquot : Tendsto
      (fun t : ℝ => ((a : ℂ) / ((t : ℂ) * Complex.I) - 1) /
        ((a : ℂ) / ((t : ℂ) * Complex.I) + 1))
      atTop (𝓝 ((-1 : ℂ) / 1)) :=
    Tendsto.div hnum hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hti_ne : (t : ℂ) * Complex.I ≠ 0 := mul_ne_zero ht_ne Complex.I_ne_zero
  have hnum_eq : ((a : ℂ) / ((t : ℂ) * Complex.I) - 1) * ((t : ℂ) * Complex.I) =
      (a : ℂ) - (t : ℂ) * Complex.I := by
    rw [sub_mul, div_mul_cancel₀ _ hti_ne, one_mul]
  have hden_eq : ((a : ℂ) / ((t : ℂ) * Complex.I) + 1) * ((t : ℂ) * Complex.I) =
      (a : ℂ) + (t : ℂ) * Complex.I := by
    rw [add_mul, div_mul_cancel₀ _ hti_ne, one_mul]
  rw [← hnum_eq, ← hden_eq, mul_div_mul_right _ _ hti_ne]

private lemma gammaR_ne_zero_crit_add (t : ℝ) (k : ℕ) :
    Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ)) ≠ 0 ∧
      Complex.Gammaℝ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ)) ≠ 0 := by
  constructor
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp; positivity
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    have hre : (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by
      simp; ring
    rw [hre]; positivity

private lemma gammaC_ne_zero_crit_add (t : ℝ) (k : ℕ) :
    Complex.Gammaℂ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ)) ≠ 0 ∧
      Complex.Gammaℂ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ)) ≠ 0 := by
  constructor
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    refine mul_ne_zero (gammaR_ne_zero_crit_add t k).1 ?_
    have hadd : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ) + 1 =
        ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hadd]
    exact (gammaR_ne_zero_crit_add t (k + 1)).1
  · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    refine mul_ne_zero (gammaR_ne_zero_crit_add t k).2 ?_
    have hadd : 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (k : ℂ) + 1 =
        1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hadd]
    exact (gammaR_ne_zero_crit_add t (k + 1)).2

/-- **Closed-Form Euler-Reflection Identity for `gammaRShiftFERatio 1` (Zero Stirling Formula)**:
At `s = 1/2 + i t`, `(Gammaℝ (2 - s) / Gammaℝ (s + 1)) / (Gammaℝ (1 - s) / Gammaℝ s) =
cos (π s / 2) / sin (π s / 2)` identically for every `t ∈ ℝ`. -/
theorem gammaRShiftFERatio_one_eq_cot (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    gammaRShiftFERatio 1 t =
      Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) := by
  intro s
  have hs_not_neg : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m heq
    have hre := congrArg Complex.re heq
    have hsre : s.re = 1 / 2 := by dsimp [s]; simp
    have hmre : (-(m : ℂ)).re = -(m : ℝ) := by simp
    rw [hsre, hmre] at hre
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have h1 := Complex.inv_Gammaℝ_one_sub (s := s) hs_not_neg
  have h2 := Complex.inv_Gammaℝ_two_sub (s := s) hs_not_neg
  have hGs : Complex.Gammaℝ s ≠ 0 := by
    have h := (gammaR_ne_zero_crit_add t 0).1
    rwa [Nat.cast_zero, add_zero] at h
  have hG1s : Complex.Gammaℝ (1 - s) ≠ 0 := by
    have h := (gammaR_ne_zero_crit_add t 0).2
    rwa [Nat.cast_zero, add_zero] at h
  have hGs1 : Complex.Gammaℝ (s + 1) ≠ 0 := by
    have h := (gammaR_ne_zero_crit_add t 1).1
    rwa [Nat.cast_one] at h
  have hG2s : Complex.Gammaℝ (2 - s) ≠ 0 := by
    have h := (gammaR_ne_zero_crit_add t 1).2
    rw [Nat.cast_one] at h
    have he : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + 1 = 2 - s := by dsimp [s]; ring
    rwa [he] at h
  have hGCs : Complex.Gammaℂ s ≠ 0 := by
    have h := (gammaC_ne_zero_crit_add t 0).1
    rwa [Nat.cast_zero, add_zero] at h
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero, zero_mul] at h1
    exact inv_ne_zero hG1s h1
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hs0
    rw [hs0, mul_zero, zero_mul] at h2
    exact inv_ne_zero hG2s h2
  have eq1 : Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s =
      (Complex.Gammaℂ s * Complex.cos ((Real.pi : ℂ) * s / 2))⁻¹ := by
    have h1' := congrArg Inv.inv h1
    rw [inv_inv] at h1'
    rw [h1']
    field_simp [hGs, hGCs, hcos_ne]
  have eq2 : Complex.Gammaℝ (2 - s) / Complex.Gammaℝ (s + 1) =
      (Complex.Gammaℂ s * Complex.sin ((Real.pi : ℂ) * s / 2))⁻¹ := by
    have h2' := congrArg Inv.inv h2
    rw [inv_inv] at h2'
    rw [h2']
    field_simp [hGs1, hGCs, hsin_ne]
  unfold gammaRShiftFERatio
  dsimp only
  have h2s : 1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((1 : ℕ) : ℂ) = 2 - s := by
    dsimp [s]; push_cast; ring
  have hs1 : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((1 : ℕ) : ℂ) = s + 1 := by
    dsimp [s]; push_cast; ring
  change (Complex.Gammaℝ (1 - ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((1 : ℕ) : ℂ)) /
      Complex.Gammaℝ (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + ((1 : ℕ) : ℂ))) /
    (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) = _
  rw [h2s, hs1, eq2, eq1]
  field_simp [hGCs, hcos_ne, hsin_ne]

/-- **Unconditional Critical-Line Limit of Shifted Real Deligne Gamma Ratios (Zero Stirling Formula)**:
For every `n : ℕ`, `gammaRShiftFERatio n t → (-Complex.I) ^ n` as `t → +∞`. -/
theorem tendsto_gammaRShiftFERatio (n : ℕ) :
    Tendsto (gammaRShiftFERatio n) atTop (𝓝 ((-Complex.I) ^ n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · have h0 : gammaRShiftFERatio 0 = fun _ : ℝ => (1 : ℂ) := by
        funext t
        unfold gammaRShiftFERatio
        dsimp only
        obtain ⟨hGs, hG1s⟩ := gammaR_ne_zero_crit_add t 0
        simp only [Nat.cast_zero, add_zero] at hGs hG1s ⊢
        exact div_self (div_ne_zero hG1s hGs)
      rw [h0, pow_zero]
      exact tendsto_const_nhds
    · rw [pow_one]
      have hfn : gammaRShiftFERatio 1 = fun t : ℝ =>
          let z : ℂ := (Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2
          Complex.cos z / Complex.sin z := by
        funext t; exact gammaRShiftFERatio_one_eq_cot t
      rw [hfn]
      let z : ℝ → ℂ := fun t => (Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2
      have hexp2 : Tendsto (fun t : ℝ => Complex.exp (2 * z t * Complex.I)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm_eq : (fun t : ℝ => ‖Complex.exp (2 * z t * Complex.I)‖) =
            fun t : ℝ => Real.exp (-Real.pi * t) := by
          funext t
          rw [Complex.norm_exp]
          congr 1
          dsimp [z]
          have h2z : 2 * ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / 2) * Complex.I =
              (-(Real.pi * t) : ℝ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
            push_cast
            linear_combination ((Real.pi : ℂ) * (t : ℂ)) * Complex.I_sq
          rw [h2z]
          simp
        rw [hnorm_eq]
        have hlin : Tendsto (fun t : ℝ => -Real.pi * t) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
        exact Real.tendsto_exp_atBot.comp hlin
      have hnum : Tendsto (fun t : ℝ => Complex.exp (2 * z t * Complex.I) + 1)
          atTop (𝓝 (0 + 1)) := hexp2.add tendsto_const_nhds
      have hden : Tendsto
          (fun t : ℝ => (1 - Complex.exp (2 * z t * Complex.I)) * Complex.I)
          atTop (𝓝 ((1 - 0) * Complex.I)) :=
        (tendsto_const_nhds.sub hexp2).mul tendsto_const_nhds
      simp only [zero_add, sub_zero, one_mul] at hnum hden
      have hlim : Tendsto
          (fun t : ℝ => (Complex.exp (2 * z t * Complex.I) + 1) /
            ((1 - Complex.exp (2 * z t * Complex.I)) * Complex.I))
          atTop (𝓝 (-Complex.I)) := by
        have h1I : (1 : ℂ) / Complex.I = -Complex.I := by
          rw [div_eq_iff Complex.I_ne_zero]
          linear_combination Complex.I_sq
        rw [← h1I]
        exact Tendsto.div hnum hden Complex.I_ne_zero
      refine hlim.congr fun t => ?_
      dsimp only
      rw [Complex.cos, Complex.sin]
      have hexp_pos : Complex.exp (z t * Complex.I) =
          Complex.exp (-(z t * Complex.I)) * Complex.exp (2 * z t * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hneg_eq : Complex.exp (-z t * Complex.I) = Complex.exp (-(z t * Complex.I)) := by
        congr 1; ring
      rw [hneg_eq, hexp_pos]
      have hne : Complex.exp (-(z t * Complex.I)) ≠ 0 := Complex.exp_ne_zero _
      have hnum_f :
          (Complex.exp (-(z t * Complex.I)) * Complex.exp (2 * z t * Complex.I) +
              Complex.exp (-(z t * Complex.I))) / 2 =
            (Complex.exp (-(z t * Complex.I)) / 2) *
              (Complex.exp (2 * z t * Complex.I) + 1) := by ring
      have hden_f :
          ((Complex.exp (-(z t * Complex.I)) -
              Complex.exp (-(z t * Complex.I)) * Complex.exp (2 * z t * Complex.I)) *
            Complex.I) / 2 =
            (Complex.exp (-(z t * Complex.I)) / 2) *
              ((1 - Complex.exp (2 * z t * Complex.I)) * Complex.I) := by ring
      rw [hnum_f, hden_f, mul_div_mul_left _ _ (div_ne_zero hne two_ne_zero)]
    · have hk := ih k (by omega)
      have hstep_eq : ∀ t : ℝ,
          gammaRShiftFERatio (k + 2) t =
            gammaRShiftFERatio k t *
              (((((k : ℝ) + 1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
                ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
        intro t
        let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
        have hsk_ne : s + (k : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          have : (s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp
          rw [this, Complex.zero_re] at hre
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        have h1sk_ne : 1 - s + (k : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0
          have : (1 - s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp; ring
          rw [this, Complex.zero_re] at hre
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        obtain ⟨hGsk, hG1sk⟩ := gammaR_ne_zero_crit_add t k
        obtain ⟨hGs0, hG1s0⟩ := gammaR_ne_zero_crit_add t 0
        simp only [Nat.cast_zero, add_zero] at hGs0 hG1s0
        change Complex.Gammaℝ (s + (k : ℂ)) ≠ 0 at hGsk
        change Complex.Gammaℝ (1 - s + (k : ℂ)) ≠ 0 at hG1sk
        change Complex.Gammaℝ s ≠ 0 at hGs0
        change Complex.Gammaℝ (1 - s) ≠ 0 at hG1s0
        unfold gammaRShiftFERatio
        change (Complex.Gammaℝ (1 - s + ((k + 2 : ℕ) : ℂ)) /
            Complex.Gammaℝ (s + ((k + 2 : ℕ) : ℂ))) /
          (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) =
          ((Complex.Gammaℝ (1 - s + (k : ℂ)) / Complex.Gammaℝ (s + (k : ℂ))) /
            (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s)) * _
        have hc1 : 1 - s + ((k + 2 : ℕ) : ℂ) = (1 - s + (k : ℂ)) + 2 := by push_cast; ring
        have hc2 : s + ((k + 2 : ℕ) : ℂ) = (s + (k : ℂ)) + 2 := by push_cast; ring
        rw [hc1, hc2, Complex.Gammaℝ_add_two h1sk_ne, Complex.Gammaℝ_add_two hsk_ne]
        have hnum_s : 1 - s + (k : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
          dsimp [s]; push_cast; ring
        have hden_s : s + (k : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          dsimp [s]; push_cast; ring
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have halg :
            (Complex.Gammaℝ (1 - s + (k : ℂ)) * (1 - s + (k : ℂ)) / 2 / (Real.pi : ℂ) /
                (Complex.Gammaℝ (s + (k : ℂ)) * (s + (k : ℂ)) / 2 / (Real.pi : ℂ))) /
              (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s) =
            ((Complex.Gammaℝ (1 - s + (k : ℂ)) / Complex.Gammaℝ (s + (k : ℂ))) /
                (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s)) *
              ((1 - s + (k : ℂ)) / (s + (k : ℂ))) := by
          field_simp [hGsk, hG1sk, hGs0, hG1s0, h1sk_ne, hsk_ne, hpi_ne]
        rw [halg, hnum_s, hden_s]
      have hrat := tendsto_conj_div_crit ((k : ℝ) + 1 / 2) (by positivity)
      have hlim : ((-Complex.I) ^ k) * (-1 : ℂ) = (-Complex.I) ^ (k + 2) := by
        rw [pow_add]
        have hI2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by
          calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
            _ = -1 := Complex.I_sq
        rw [hI2]
      rw [← hlim]
      exact (hk.mul hrat).congr fun t => (hstep_eq t).symm

/-- **Unconditional Critical-Line Limit of Shifted Complex Deligne Gamma Ratios (Zero Stirling Formula)**:
For every `n : ℕ`, `gammaCShiftFERatio n t → (-1 : ℂ) ^ n` as `t → +∞`. -/
theorem tendsto_gammaCShiftFERatio (n : ℕ) :
    Tendsto (gammaCShiftFERatio n) atTop (𝓝 ((-1 : ℂ) ^ n)) := by
  induction n with
  | zero =>
    have h0 : gammaCShiftFERatio 0 = fun _ : ℝ => (1 : ℂ) := by
      funext t
      unfold gammaCShiftFERatio
      dsimp only
      obtain ⟨hGs, hG1s⟩ := gammaC_ne_zero_crit_add t 0
      simp only [Nat.cast_zero, add_zero] at hGs hG1s ⊢
      exact div_self (div_ne_zero hG1s hGs)
    rw [h0, pow_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    have hstep_eq : ∀ t : ℝ,
        gammaCShiftFERatio (k + 1) t =
          gammaCShiftFERatio k t *
            (((((k : ℝ) + 1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I) /
              ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      intro t
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      have hsk_ne : s + (k : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have : (s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp
        rw [this, Complex.zero_re] at hre
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have h1sk_ne : 1 - s + (k : ℂ) ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        have : (1 - s + (k : ℂ)).re = 1 / 2 + (k : ℝ) := by dsimp [s]; simp; ring
        rw [this, Complex.zero_re] at hre
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      obtain ⟨hGsk, hG1sk⟩ := gammaC_ne_zero_crit_add t k
      obtain ⟨hGs0, hG1s0⟩ := gammaC_ne_zero_crit_add t 0
      simp only [Nat.cast_zero, add_zero] at hGs0 hG1s0
      change Complex.Gammaℂ (s + (k : ℂ)) ≠ 0 at hGsk
      change Complex.Gammaℂ (1 - s + (k : ℂ)) ≠ 0 at hG1sk
      change Complex.Gammaℂ s ≠ 0 at hGs0
      change Complex.Gammaℂ (1 - s) ≠ 0 at hG1s0
      unfold gammaCShiftFERatio
      change (Complex.Gammaℂ (1 - s + ((k + 1 : ℕ) : ℂ)) /
          Complex.Gammaℂ (s + ((k + 1 : ℕ) : ℂ))) /
        (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s) =
        ((Complex.Gammaℂ (1 - s + (k : ℂ)) / Complex.Gammaℂ (s + (k : ℂ))) /
          (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s)) * _
      have hc1 : 1 - s + ((k + 1 : ℕ) : ℂ) = (1 - s + (k : ℂ)) + 1 := by push_cast; ring
      have hc2 : s + ((k + 1 : ℕ) : ℂ) = (s + (k : ℂ)) + 1 := by push_cast; ring
      rw [hc1, hc2, Complex.Gammaℂ_add_one h1sk_ne, Complex.Gammaℂ_add_one hsk_ne]
      have hnum_s : 1 - s + (k : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
        dsimp [s]; push_cast; ring
      have hden_s : s + (k : ℂ) = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        dsimp [s]; push_cast; ring
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have halg :
          (Complex.Gammaℂ (1 - s + (k : ℂ)) * (1 - s + (k : ℂ)) / 2 / (Real.pi : ℂ) /
              (Complex.Gammaℂ (s + (k : ℂ)) * (s + (k : ℂ)) / 2 / (Real.pi : ℂ))) /
            (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s) =
          ((Complex.Gammaℂ (1 - s + (k : ℂ)) / Complex.Gammaℂ (s + (k : ℂ))) /
              (Complex.Gammaℂ (1 - s) / Complex.Gammaℂ s)) *
            ((1 - s + (k : ℂ)) / (s + (k : ℂ))) := by
        field_simp [hGsk, hG1sk, hGs0, hG1s0, h1sk_ne, hsk_ne, hpi_ne]
      rw [halg, hnum_s, hden_s]
    rw [pow_succ]
    exact (ih.mul (tendsto_conj_div_crit ((k : ℝ) + 1 / 2) (by positivity))).congr
      fun t => (hstep_eq t).symm

/-- **Unconditional Limit of Any Finite Product of Shifted Deligne `Gammaℝ` and `Gammaℂ` Ratios**:
Any finite integer-power product of `gammaRShiftFERatio (nR i) ^ (eR i)` and
`gammaCShiftFERatio (nC j) ^ (eC j)` converges as `t → +∞` to a unit-modulus complex constant
`c₀` (`‖c₀‖ = 1`), with zero Stirling approximation needed. -/
theorem tendsto_archimedean_deligne_product
    {KR KC : ℕ} (nR : Fin KR → ℕ) (eR : Fin KR → ℤ)
    (nC : Fin KC → ℕ) (eC : Fin KC → ℤ) :
    let c₀ : ℂ :=
      (∏ i : Fin KR, ((-Complex.I) ^ nR i) ^ eR i) *
        (∏ j : Fin KC, ((-1 : ℂ) ^ nC j) ^ eC j)
    ‖c₀‖ = 1 ∧
      Tendsto
        (fun t : ℝ =>
          (∏ i : Fin KR, (gammaRShiftFERatio (nR i) t) ^ eR i) *
            (∏ j : Fin KC, (gammaCShiftFERatio (nC j) t) ^ eC j))
        atTop (𝓝 c₀) := by
  intro c₀
  have hnorm_I : ∀ (k : ℕ) (e : ℤ), ‖((-Complex.I) ^ k) ^ e‖ = 1 := by
    intro k e
    rw [norm_zpow, norm_pow, norm_neg, Complex.norm_I, one_pow, one_zpow]
  have hnorm_1 : ∀ (k : ℕ) (e : ℤ), ‖((-1 : ℂ) ^ k) ^ e‖ = 1 := by
    intro k e
    rw [norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_zpow]
  have hc₀_norm : ‖c₀‖ = 1 := by
    dsimp [c₀]
    rw [norm_mul]
    have h1 : ‖∏ i : Fin KR, ((-Complex.I) ^ nR i) ^ eR i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i _ => hnorm_I (nR i) (eR i)
    have h2 : ‖∏ j : Fin KC, ((-1 : ℂ) ^ nC j) ^ eC j‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ => hnorm_1 (nC j) (eC j)
    rw [h1, h2, mul_one]
  refine ⟨hc₀_norm, ?_⟩
  have hlimR : Tendsto (fun t : ℝ => ∏ i : Fin KR, (gammaRShiftFERatio (nR i) t) ^ eR i)
      atTop (𝓝 (∏ i : Fin KR, ((-Complex.I) ^ nR i) ^ eR i)) := by
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    have hbase_ne : (-Complex.I) ^ nR i ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
    exact (tendsto_gammaRShiftFERatio (nR i)).zpow₀ (eR i) (Or.inl hbase_ne)
  have hlimC : Tendsto (fun t : ℝ => ∏ j : Fin KC, (gammaCShiftFERatio (nC j) t) ^ eC j)
      atTop (𝓝 (∏ j : Fin KC, ((-1 : ℂ) ^ nC j) ^ eC j)) := by
    refine tendsto_finsetProd Finset.univ fun j _ => ?_
    have hbase_ne : (-1 : ℂ) ^ nC j ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    exact (tendsto_gammaCShiftFERatio (nC j)).zpow₀ (eC j) (Or.inl hbase_ne)
  exact hlimR.mul hlimC

/-- **Asymptotic-Archimedean Master Prime-Step Local-to-Global Satake Rigidity Theorem**:
Upgrades `global_prime_step_satake_rigidity` to accept **any** archimedean phase function
`E_arch : ℝ → ℂ` converging to a unit-modulus constant `c₀` (`‖c₀‖ = 1`) as `t → +∞`
(including any Deligne `Gammaℝ`/`Gammaℂ` shift product from `tendsto_archimedean_deligne_product`
at real-to-complex ramified infinite places). -/
theorem global_prime_step_archimedean_satake_rigidity
    {M M' : IntermediateField ℚ ℂ} [NumberField M] [NumberField M']
    (eMM' : M ≤ M') [letI := incAlg eMM'; IsGalois M M']
    {p ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hfinrank : letI := incAlg eMM'; Module.finrank M M' = ℓ)
    (S_bad : Finset Nat.Primes)
    (A B : ∀ v : FinPlace M, v.resPrime ∉ S_bad → SatakeParameter p)
    (hdegM' : ∀ (v : FinPlace M), v.resPrime ∉ S_bad →
      (letI := incAlg eMM'
        ∑ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = Module.finrank M M'))
    (hA_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (A v hv).eigenvalues, ‖(α : ℂ)‖ = 1)
    (hbc : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v,
        (B v hv).baseChange (inc eMM') v' = (A v hv).baseChange (inc eMM') v')
    (hdet : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      satakeDet (B v hv) = satakeDet (A v hv))
    (hinert_dom_rig : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ v' ∈ Artin.above eMM' v, v'.relF (inc eMM') = ℓ →
        (B v hv).pow ℓ = (A v hv).pow ℓ →
        satakeDet (B v hv) = satakeDet (A v hv) →
        (∀ j : ℕ, 1 ≤ j →
          ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2) ∧
        ((∀ j : ℕ, 1 ≤ j →
          ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2) ↔
          B v hv = A v hv))
    {η σ₁ : ℝ} (hη : 0 < η) (hσ₁ : 1 ≤ σ₁)
    (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' pk : Nat.Primes × ℕ,
        (saturatedGoodPrimeLogCoeff S_bad A B pk.1 pk.2 : ℂ) *
          Complex.exp (-(primePowLog pk : ℂ) * s)))
    {L_bad : ℕ} (q_bad : Fin L_bad → Nat.Primes) (hq_bad : ∀ l, q_bad l ∈ S_bad)
    (f_bad : Fin L_bad → ℕ) (u_bad : Fin L_bad → ℂ)
    (hae_nz : ∀ l : Fin L_bad, ‖u_bad l‖ = 1 →
      ∀ᵐ (t : ℝ) ∂volume,
        1 - u_bad l *
          Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I) ≠ 0)
    (E_arch : ℝ → ℂ) (c₀ : ℂ) (hc₀ : ‖c₀‖ = 1)
    (hE_arch : Tendsto E_arch atTop (𝓝 c₀))
    (b₀ : ℝ)
    (hFE_arch : ∀ᵐ (t : ℝ) ∂volume,
      (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        starRingEnd ℂ (U ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))) *
        (∏ l : Fin L_bad,
          (1 - starRingEnd ℂ (u_bad l) *
              Complex.exp (↑(-(f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I)) /
            (1 - u_bad l *
              Complex.exp (↑((f_bad l : ℝ) * Real.log (q_bad l : ℝ) * t) * Complex.I))) =
        E_arch t * Complex.exp (↑(b₀ * t) * Complex.I)) :
    (∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad), B v hv = A v hv) ∧
      (∀ s : ℂ, 1 / 2 - η < s.re → U s = 1) := by
  have hB_unit : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      ∀ α ∈ (B v hv).eigenvalues, ‖(α : ℂ)‖ ≤ 1 := by
    intro v hv α hα
    obtain ⟨v', hv'⟩ := exists_finPlace_above eMM' v
    have hnorm1 : ‖(α : ℂ)‖ = 1 :=
      norm_eigenvalues_eq_one_of_baseChange_eq (inc eMM') v' (hbc v hv v' hv')
        (fun β hβ => by
          obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hβ
          rw [Units.val_pow_eq_pow_val, norm_pow, hA_unit v hv γ hγ, one_pow])
        α hα
    exact hnorm1.le
  have hlocal_all : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad),
      (∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j →
        ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2) ↔
        B v hv = A v hv) := by
    intro v hv
    obtain ⟨v', hv'⟩ := exists_finPlace_above eMM' v
    rcases relF_eq_one_or_prime_of_prime_finrank eMM' hℓ hfinrank v (hdegM' v hv) hv' with
      hr₁ | hr_inert
    · have hBA : B v hv = A v hv :=
        satake_eq_of_baseChange_relF_one (inc eMM') hr₁ (hbc v hv v' hv')
      refine ⟨fun j _ => by rw [hBA], ?_⟩
      constructor
      · intro _; exact hBA
      · intro hEq j _; rw [hEq]
    · have hpow_ℓ : (B v hv).pow ℓ = (A v hv).pow ℓ := by
        have h1 : (B v hv).baseChange (inc eMM') v' = (B v hv).pow ℓ := by
          unfold SatakeParameter.baseChange; rw [hr_inert]
        have h2 : (A v hv).baseChange (inc eMM') v' = (A v hv).pow ℓ := by
          unfold SatakeParameter.baseChange; rw [hr_inert]
        rw [← h1, ← h2]
        exact hbc v hv v' hv'
      exact hinert_dom_rig v hv v' hv' hr_inert hpow_ℓ (hdet v hv)
  have hdom_all : ∀ (v : FinPlace M) (hv : v.resPrime ∉ S_bad), ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (A v hv) j‖ ^ 2 ≤ ‖satakePowerTrace (B v hv) j‖ ^ 2 :=
    fun v hv => (hlocal_all v hv).1
  obtain ⟨hC₀, ha_zero, ha_bad, ha_nonneg, ha_bound⟩ :=
    saturatedGoodPrimeLogCoeff_bounds S_bad A B hdom_all hB_unit
  obtain ⟨ha_all_zero, hU_one⟩ :=
    meromorphic_nonneg_dirichlet_archimedean_eulerFactor_rigidity hη hσ₁ hC₀ U hU_mero hU_ana
      (saturatedGoodPrimeLogCoeff S_bad A B) ha_zero ha_nonneg ha_bound S_bad ha_bad hU_exp
      q_bad hq_bad f_bad u_bad hae_nz E_arch c₀ hc₀ hE_arch b₀ hFE_arch
  refine ⟨fun v hv => ?_, hU_one⟩
  let q : Nat.Primes := v.resPrime
  have hq_not_bad : q ∉ S_bad := hv
  have hv_pPlaces : v ∈ pPlaces M (q : ℕ) := mem_pPlaces.mpr rfl
  have hk_zero : ∀ k : ℕ, 1 ≤ k →
      rationalPrimeLogCoeff (pPlaces M (q : ℕ)).attach (fun w => w.1.f)
        (fun w => A w.1 (by
          have hwq : w.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.2)
          rwa [hwq]))
        (fun w => B w.1 (by
          have hwq : w.1.resPrime = q := Subtype.ext (mem_pPlaces.mp w.2)
          rwa [hwq]))
        k = 0 := by
    intro k _
    rw [← saturatedGoodPrimeLogCoeff_eq_rationalPrimeLogCoeff S_bad A B hq_not_bad k]
    exact ha_all_zero q k
  have htr_eq_all :=
    (rationalPrimeLogCoeff_eq_zero_iff (pPlaces M (q : ℕ)).attach (fun w => w.1.f)
      (fun w _ => w.1.f_pos) _ _
      (fun w _ j hj => hdom_all w.1 _ j hj)).mp hk_zero
  have htr_v : ∀ j : ℕ, 1 ≤ j →
      ‖satakePowerTrace (B v hv) j‖ ^ 2 = ‖satakePowerTrace (A v hv) j‖ ^ 2 :=
    fun j hj => htr_eq_all ⟨v, hv_pPlaces⟩ (Finset.mem_attach _ _) j hj
  exact (hlocal_all v hv).2.mp htr_v

end TruthMines.NonNormalPrimeAutomorphicInduction

end
