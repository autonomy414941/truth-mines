/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.UniversalBsdRegulatorAndPeriods.DivisionPolynomialNewton
public import TruthMines.MultiplicativeBsdRegulator.NeronTateRegulatorTranscendence
import TruthMines.Core.NumberTheory.Arith.CFT.Reciprocity
import TruthMines.Core.NumberTheory.Arith.CFT.HeckeFinite
import TruthMines.Core.NumberTheory.Arith.Adele.Ideal
import TruthMines.Core.NumberTheory.Arith.Cyclo.Auxiliary
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Prime.Chebotarev
import TruthMines.Core.NumberTheory.Arith.CFT.Lower
import TruthMines.Core.NumberTheory.Arith.CFT.NormCharacter

/-!
# Integral-`j` Open/Cartan Galois Images, Generalized Bashmakov–Sah Isolation, and Joint Period–Regulator Independence

Unifies all three arithmetic branches for an arbitrary integral short Weierstrass elliptic curve
`E = shortWeierstrassCurve (A : ℚ) (B : ℚ)` (`4 A³ + 27 B² ≠ 0`) with no integrality or local
reduction assumption on `j(E)`:

1. **Branch I (`∃ p, p.Prime ∧ 1 < ‖j(E)‖_p`, non-integral `j(E)`, i.e., multiplicative or
   potentially multiplicative reduction at `p`)**: uses `multiplicative_sl2_open_image` from
   `TruthMines.MultiplicativeBsdRegulator` at a good prime `ℓ` together with
   `supersingular_inertia_and_matrix_span` / `irreducible_ordinary_criterion` to produce full
   `Mat₂(𝔽_ℓ)` Galois span, `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`, and an infinite-order hyperbolic pro-`ℓ`
   element `σ_hyp ∈ GK K_gauss`.
2. **Branch IIa (`∀ p, ‖j(E)‖_p ≤ 1` with a good supersingular prime `ℓ` above cutoff, covering
   all CM elliptic curves over `ℚ`)**: applies `supersingular_inertia_and_matrix_span` directly.
3. **Branch IIb (`∀ p, ‖j(E)‖_p ≤ 1` with all sufficiently large good primes ordinary)**: combines
   explicit potential good reduction (`q ≥ 5` twelfth-root scaling, `q = 3` Legendre model,
   `q = 2` Deuring `Y² + α X Y + Y = X³` / `Y² + Y = X³` models), class field theory annihilation
   of everywhere-unramified Galois characters (`Idele.clearsPow_classNumber` + `CFT.Reciprocity`),
   injective good-reduction torsion specialization at a fixed good prime `p₀ ≥ 5`, and
   `irreducible_ordinary_criterion`.

Applying `LoopD.DQual.assembled` (`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`)
to the combined elliptic + `𝔾_m` `Drive.Vertex` in three triangular stages — (1) central Heisenberg
commutator powers `γ_heis ^ m`, (2) hyperbolic `SL₂(ℤ_ℓ)` powers `σ_hyp ^ k`, and (3) cyclotomic
inertia lifts `ℓ m + 1 ∈ ℤ_ℓˣ` — yields
`AlgebraicIndependent ℚ ![realPeriod E, Real.pi, bsdRegulator E P]` for every `r ≥ 1` and every
`ℤ`-linearly independent `P : Fin r → E.toAffine.Point`.
-/

@[expose] public section

noncomputable section

open Matrix WeierstrassCurve WeierstrassCurve.Affine Complex
open scoped MatrixGroups
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.MultiplicativeBsdRegulator

open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.Results.EllipticHeightMatrixIndependence

/-! ## Section 1: Class Field Theory Annihilation and Potential Good Reduction Models -/

section CFTAndPotentialGoodModels

private lemma ultra_norm_add_eq_left {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra! hlt
    have hx : x = (x + y) + (-y) := by abel
    have hle := IsUltrametricDist.norm_add_le_max (x + y) (-y)
    rw [← hx, norm_neg] at hle
    exact not_lt_of_ge hle (max_lt hlt h)

private lemma norm_intCast_qpbar_one {q : ℕ} [Fact q.Prime] {z : ℤ}
    (hnd : ¬ (q : ℤ) ∣ z) : ‖(z : Qpbar q)‖ = 1 := by
  have hne0 : (z : ℚ) ≠ 0 := by
    exact_mod_cast (show z ≠ 0 by intro h0; subst h0; exact hnd (dvd_zero _))
  have hcast : (z : Qpbar q) = algebraMap ℚ_[q] (Qpbar q) ((z : ℚ) : ℚ_[q]) := by simp
  rw [hcast, norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hne0), Padic.valuation_ratCast,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hnd]
  simp

/-- **Everywhere-Unramified Galois Character Exponent Bound via Class Field Theory**:
For any number field `K : IntermediateField ℚ ℂ` (`[NumberField K]`) and any continuous character
`χ : CFT.GalChar K` trivial on local inertia at every finite place of `K`, we have
`χ ^ (2 * NumberField.classNumber K) = 1`. -/
private theorem cft_unramified_galChar_pow_two_classNumber
    (K : IntermediateField ℚ ℂ) [NumberField K] (χ : CFT.GalChar K)
    (hunram : ∀ (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p)
      (g : localGal K ι), (g : GQp p) ∈ inertia p → χ (resK K ι g) = 1) :
    χ ^ (2 * NumberField.classNumber K) = 1 := by
  have : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have := CFT.CycloAux.assemblyStep
  have := CFT.Descent.Counts.assemblyStep CFT.NormBound.assemblyStep CFT.UpperNorm.assemblyStep
  have : CFT.Reciprocity := CFT.Reciprocity.assemblyStep
  let ψ : CFT.Hecke K := χ.hecke
  have hm : CFT.Match χ ψ := χ.match_hecke
  have hψ_unram : ∀ v : FinPlace K, ψ.Unramified v := by
    intro v
    have hv := (hm.unramified_iff (pointAt v)).mpr (hunram _ (pointAt v))
    rwa [finPlace_pointAt v] at hv
  let η : CFT.Hecke K := ψ ^ 2
  have hlevel_le : Idele.level (∅ : Set (Place K)) ≤ η.ker := by
    intro y hy
    change η y = 1
    rw [← η.finprod_component y]
    refine finprod_eq_one_of_forall_eq_one fun w ↦ ?_
    cases w with
    | fin v =>
      have hyv : y (Place.fin v) ∈ (Place.fin v).subgroup :=
        (Idele.mem_level.mp hy) (Place.fin v) (Set.notMem_empty _)
      dsimp [η]
      rw [CFT.Hecke.component_pow, CFT.Char.pow_apply, hψ_unram v _ hyv, one_pow]
    | inf v =>
      dsimp [η]
      rw [CFT.Hecke.component_pow, CFT.Char.pow_apply, ψ.component_inf v (y (Place.inf v))]
      split_ifs
      · exact one_pow 2
      · rcases ψ.parity_eq_or v with hp1 | hpm1
        · rw [hp1, one_pow]
        · rw [hpm1]; norm_num
  have hsup_le : Idele.level (∅ : Set (Place K)) ⊔ Idele.diag.range ≤ η.ker :=
    sup_le hlevel_le η.le_ker_diag
  let hK : ℕ := NumberField.classNumber K
  have hη_pow : η ^ hK = 1 := by
    apply CFT.Hecke.ext
    intro x
    rw [CFT.Hecke.pow_apply, CFT.Hecke.one_apply, ← map_pow η x hK]
    exact hsup_le (Idele.clearsPow_classNumber (K := K) ∅ x)
  have hψ_pow : ψ ^ (2 * hK) = 1 := by
    rw [pow_mul]
    exact hη_pow
  have hm_pow : CFT.Match (χ ^ (2 * hK)) 1 := by
    have h1 : CFT.Match (χ ^ (2 * hK)) (ψ ^ (2 * hK)) := hm.pow (2 * hK)
    rwa [hψ_pow] at h1
  exact hm_pow.unique_left CFT.Match.one

/-- Finite algebraic subsets of `qbar` generate a `NumberField` inside `ℂ` whose Galois subgroup
`GK F` fixes every element of the subset. -/
private theorem exists_numberField_fixing_finset (S : Finset qbar) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F),
      ∀ z ∈ S, ∀ g ∈ GK F, g z = z := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨⊥, numberField_bot, fun _ hz ↦ (Finset.notMem_empty _ hz).elim⟩
  | insert a s _ ih =>
    obtain ⟨Fs, hFs_nf, hFs_fix⟩ := ih
    let Fa : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(a : ℂ)}
    have ha_int : IsIntegral ℚ (a : ℂ) := a.2
    have hFa_fd : FiniteDimensional ℚ Fa := IntermediateField.adjoin.finiteDimensional ha_int
    have hFa_nf : NumberField Fa := NumberField.of_module_finite ℚ Fa
    let F : IntermediateField ℚ ℂ := Fa ⊔ Fs
    have hF_nf : NumberField F := @numberField_sup _ _ _ Fa Fs hFa_nf hFs_nf
    refine ⟨F, hF_nf, fun z hz g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hz with hza | hzs
    · subst z
      have ha_mem : (a : ℂ) ∈ F :=
        (le_sup_left : Fa ≤ F) (IntermediateField.mem_adjoin_simple_self ℚ (a : ℂ))
      exact (mem_GK F).mp hg a ha_mem
    · exact hFs_fix z hzs g (GK_antitone (le_sup_right : Fs ≤ F) hg)

/-- Injective multiplicative embedding `(ZMod ℓ)ˣ →* qbar` via cyclic generator of `(ZMod ℓ)ˣ`
and `tateRoot`. -/
private theorem exists_inj_monoidHom_zmod_units_qbar (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ φ : (ZMod ℓ)ˣ →* qbar, Function.Injective φ := by
  classical
  obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  let d : ℕ := orderOf g₀
  have hd_pos : 0 < d := by
    dsimp [d]; rw [hg₀_ord]; exact Nat.card_pos
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hζ : IsPrimitiveRoot (tateRoot d) d := isPrimitiveRoot_tateRoot d
  have hex_exp : ∀ u : (ZMod ℓ)ˣ, ∃ k < d, g₀ ^ k = u := by
    let f_pow : Fin d → (ZMod ℓ)ˣ := fun k ↦ g₀ ^ k.1
    have hinj : Function.Injective f_pow := fun a b hab ↦
      Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 hab)
    have himg_card : ((Finset.univ : Finset (Fin d)).image f_pow).card =
        Fintype.card (ZMod ℓ)ˣ := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, ← hg₀_ord]
    have himg_univ : (Finset.univ : Finset (Fin d)).image f_pow = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    intro u
    have hu_mem : u ∈ (Finset.univ : Finset (Fin d)).image f_pow := by
      rw [himg_univ]; exact Finset.mem_univ u
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hu_mem
    exact ⟨k, hk, rfl⟩
  let expOf (u : (ZMod ℓ)ˣ) : ℕ := Nat.find (hex_exp u)
  have hexp_lt : ∀ u, expOf u < d := fun u ↦ (Nat.find_spec (hex_exp u)).1
  have hexp_pow : ∀ u, g₀ ^ expOf u = u := fun u ↦ (Nat.find_spec (hex_exp u)).2
  have hpow_eq : ∀ k : ℕ, (tateRoot d) ^ k = (tateRoot d) ^ (k % d) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k d]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hexp_mod : ∀ k : ℕ, expOf (g₀ ^ k) = k % d := by
    intro k
    have hk_mod_lt : k % d < d := Nat.mod_lt k hd_pos
    have hgk : g₀ ^ (k % d) = g₀ ^ k := by
      conv_rhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    exact pow_injOn_Iio_orderOf (hexp_lt (g₀ ^ k)) hk_mod_lt ((hexp_pow (g₀ ^ k)).trans hgk.symm)
  let φ : (ZMod ℓ)ˣ →* qbar :=
    { toFun := fun u ↦ (tateRoot d) ^ expOf u
      map_one' := by
        have h0 : expOf 1 = 0 := by simpa [Nat.zero_mod] using hexp_mod 0
        rw [h0, pow_zero]
      map_mul' := fun u v ↦ by
        conv_lhs => rw [← hexp_pow u, ← hexp_pow v, ← pow_add]
        rw [hexp_mod (expOf u + expOf v), ← hpow_eq (expOf u + expOf v), pow_add] }
  refine ⟨φ, fun u v huv ↦ ?_⟩
  dsimp [φ] at huv
  have heq_exp : expOf u = expOf v := hζ.pow_inj (hexp_lt u) (hexp_lt v) huv
  rw [← hexp_pow u, ← hexp_pow v, heq_exp]

/-- Over `qbar` (`IsAlgClosed qbar`, `CharZero qbar`), any nonsingular Weierstrass curve `W_good`
satisfying `W_good.c₄ ^ 3 * E_qb.Δ = E_qb.c₄ ^ 3 * W_good.Δ` transforms into
`shortWeierstrassCurve (A : qbar) (B : qbar)` under an explicit `C_good : VariableChange qbar`. -/
private theorem exists_variableChange_to_shortWeierstrass_of_j_eq
    {A B : ℤ} (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (W_good : WeierstrassCurve qbar) (hΔ_W : W_good.Δ ≠ 0)
    (hc4_Δ : W_good.c₄ ^ 3 * (shortWeierstrassCurve (A : qbar) (B : qbar)).Δ =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).c₄ ^ 3 * W_good.Δ) :
    ∃ C_good : VariableChange qbar,
      C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) := by
  let s₁ : qbar := -W_good.a₁ / 2
  let r₁ : qbar := -(W_good.a₂ - s₁ * W_good.a₁ - s₁ ^ 2) / 3
  let t₁ : qbar := -(W_good.a₃ + r₁ * W_good.a₁) / 2
  let C₁ : VariableChange qbar := ⟨1, r₁, s₁, t₁⟩
  set W₁ := C₁ • W_good
  have hW₁_a₁ : W₁.a₁ = 0 := by
    dsimp [W₁, C₁, s₁]; rw [variableChange_a₁]; simp; ring
  have hW₁_a₂ : W₁.a₂ = 0 := by
    dsimp [W₁, C₁, r₁, s₁]; rw [variableChange_a₂]; simp; ring
  have hW₁_a₃ : W₁.a₃ = 0 := by
    dsimp [W₁, C₁, t₁, r₁, s₁]; rw [variableChange_a₃]; simp; ring
  let A₁ : qbar := W₁.a₄
  let B₁ : qbar := W₁.a₆
  have hW₁_eq : W₁ = shortWeierstrassCurve A₁ B₁ := by
    ext <;> simp [hW₁_a₁, hW₁_a₂, hW₁_a₃, A₁, B₁, shortWeierstrassCurve]
  have hW₁_Δ_eq_W : W₁.Δ = W_good.Δ := by
    dsimp [W₁, C₁]; rw [variableChange_Δ]; simp
  have hW₁_c4_eq_W : W₁.c₄ = W_good.c₄ := by
    dsimp [W₁, C₁]; rw [variableChange_c₄]; simp
  have hW₁_Δ : W₁.Δ ≠ 0 := by rwa [hW₁_Δ_eq_W]
  have hW₁_rel : W₁.c₄ ^ 3 * (shortWeierstrassCurve (A : qbar) (B : qbar)).Δ =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).c₄ ^ 3 * W₁.Δ := by
    rwa [hW₁_c4_eq_W, hW₁_Δ_eq_W]
  rw [hW₁_eq] at hW₁_Δ hW₁_rel
  let A_q : qbar := (A : qbar)
  let B_q : qbar := (B : qbar)
  have hD₁_eq : (shortWeierstrassCurve A₁ B₁).Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
    simp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hD₂_eq : (shortWeierstrassCurve A_q B_q).Δ = -16 * (4 * A_q ^ 3 + 27 * B_q ^ 2) := by
    simp [shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have h4A1_ne : 4 * A₁ ^ 3 + 27 * B₁ ^ 2 ≠ 0 := by
    intro h0; apply hW₁_Δ; rw [hD₁_eq, h0, mul_zero]
  have h4A2_ne : 4 * A_q ^ 3 + 27 * B_q ^ 2 ≠ 0 := by
    have hcast : 4 * A_q ^ 3 + 27 * B_q ^ 2 = ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : qbar) := by
      dsimp [A_q, B_q]; push_cast; ring
    rw [hcast]; exact Int.cast_ne_zero.mpr hΔ_AB
  have hc4_1 : (shortWeierstrassCurve A₁ B₁).c₄ = -48 * A₁ := by
    simp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hc4_2 : (shortWeierstrassCurve A_q B_q).c₄ = -48 * A_q := by
    simp [shortWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hAB_rel : A₁ ^ 3 * B_q ^ 2 = A_q ^ 3 * B₁ ^ 2 := by
    change (shortWeierstrassCurve A₁ B₁).c₄ ^ 3 * (shortWeierstrassCurve A_q B_q).Δ =
      (shortWeierstrassCurve A_q B_q).c₄ ^ 3 * (shortWeierstrassCurve A₁ B₁).Δ at hW₁_rel
    rw [hc4_1, hc4_2, hD₁_eq, hD₂_eq] at hW₁_rel
    have hdiff : ((-48 * A₁) ^ 3 * (-16 * (4 * A_q ^ 3 + 27 * B_q ^ 2)) -
        (-48 * A_q) ^ 3 * (-16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2))) =
        (47775744 : qbar) * (A₁ ^ 3 * B_q ^ 2 - A_q ^ 3 * B₁ ^ 2) := by ring
    have h0 : (47775744 : qbar) * (A₁ ^ 3 * B_q ^ 2 - A_q ^ 3 * B₁ ^ 2) = 0 := by
      rw [← hdiff]; exact sub_eq_zero.mpr hW₁_rel
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  have hex_root : ∀ (n : ℕ) (hn : 0 < n) (z : qbar), ∃ u : qbar, u ^ n = z := by
    intro n hn z
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C z)
      (by rw [Polynomial.degree_X_pow_sub_C hn z]; exact ne_of_gt (WithBot.coe_pos.mpr hn))
    refine ⟨u, sub_eq_zero.mp ?_⟩
    simpa using hu
  obtain ⟨u, hu_ne0, hu4, hu6⟩ :
      ∃ u : qbar, u ≠ 0 ∧ u ^ 4 * A₁ = A_q ∧ u ^ 6 * B₁ = B_q := by
    by_cases hAq0 : A_q = 0
    · have hBq0 : B_q ≠ 0 := by
        intro h0; apply h4A2_ne; rw [hAq0, h0]; norm_num
      have hA1_0 : A₁ = 0 := by
        have h3 : A₁ ^ 3 * B_q ^ 2 = 0 := by rw [hAB_rel, hAq0]; ring
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h3).resolve_right (pow_ne_zero 2 hBq0))
      have hB1_0 : B₁ ≠ 0 := by
        intro h0; apply h4A1_ne; rw [hA1_0, h0]; norm_num
      obtain ⟨u, hu⟩ := hex_root 6 (by omega) (B_q / B₁)
      have hu_ne : u ≠ 0 := by
        intro h0; rw [h0, zero_pow (by omega)] at hu
        exact div_ne_zero hBq0 hB1_0 hu.symm
      exact ⟨u, hu_ne, by rw [hA1_0, hAq0, mul_zero], by rw [hu, div_mul_cancel₀ _ hB1_0]⟩
    · have hA1_ne : A₁ ≠ 0 := by
        intro h0
        have hright : A_q ^ 3 * B₁ ^ 2 = 0 := by rw [← hAB_rel, h0]; ring
        have hB1_0 : B₁ = 0 :=
          eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hright).resolve_left (pow_ne_zero 3 hAq0))
        apply h4A1_ne; rw [h0, hB1_0]; norm_num
      by_cases hBq0 : B_q = 0
      · have hB1_0 : B₁ = 0 := by
          have hleft : A_q ^ 3 * B₁ ^ 2 = 0 := by rw [← hAB_rel, hBq0]; ring
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hleft).resolve_left (pow_ne_zero 3 hAq0))
        obtain ⟨u, hu⟩ := hex_root 4 (by omega) (A_q / A₁)
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, zero_pow (by omega)] at hu
          exact div_ne_zero hAq0 hA1_ne hu.symm
        exact ⟨u, hu_ne, by rw [hu, div_mul_cancel₀ _ hA1_ne], by rw [hB1_0, hBq0, mul_zero]⟩
      · have hB1_ne : B₁ ≠ 0 := by
          intro h0
          have hleft : A₁ ^ 3 * B_q ^ 2 = 0 := by rw [hAB_rel, h0]; ring
          exact pow_ne_zero 2 hBq0 ((mul_eq_zero.mp hleft).resolve_left (pow_ne_zero 3 hA1_ne))
        obtain ⟨u, hu⟩ := hex_root 2 (by omega) ((B_q / B₁) * (A₁ / A_q))
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, zero_pow (by omega)] at hu
          exact mul_ne_zero (div_ne_zero hBq0 hB1_ne) (div_ne_zero hA1_ne hAq0) hu.symm
        have hu4_eq : u ^ 4 * A₁ = A_q := by
          apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hB1_ne) (pow_ne_zero 2 hAq0))
          have hprod : u ^ 2 * (B₁ * A_q) = B_q * A₁ := by
            rw [hu]
            calc B_q / B₁ * (A₁ / A_q) * (B₁ * A_q)
                = (B_q / B₁ * B₁) * (A₁ / A_q * A_q) := by ring
              _ = B_q * A₁ := by rw [div_mul_cancel₀ _ hB1_ne, div_mul_cancel₀ _ hAq0]
          calc u ^ 4 * A₁ * (B₁ ^ 2 * A_q ^ 2)
              = (u ^ 2 * (B₁ * A_q)) ^ 2 * A₁ := by ring
            _ = (B_q * A₁) ^ 2 * A₁ := by rw [hprod]
            _ = (A₁ ^ 3 * B_q ^ 2) := by ring
            _ = A_q ^ 3 * B₁ ^ 2 := hAB_rel
            _ = A_q * (B₁ ^ 2 * A_q ^ 2) := by ring
        have hu6_eq : u ^ 6 * B₁ = B_q := by
          apply mul_right_cancel₀ (mul_ne_zero hA1_ne hAq0)
          have hprod : u ^ 2 * (B₁ * A_q) = B_q * A₁ := by
            rw [hu]
            calc B_q / B₁ * (A₁ / A_q) * (B₁ * A_q)
                = (B_q / B₁ * B₁) * (A₁ / A_q * A_q) := by ring
              _ = B_q * A₁ := by rw [div_mul_cancel₀ _ hB1_ne, div_mul_cancel₀ _ hAq0]
          calc u ^ 6 * B₁ * (A₁ * A_q)
              = (u ^ 4 * A₁) * (u ^ 2 * (B₁ * A_q)) := by ring
            _ = A_q * (B_q * A₁) := by rw [hu4_eq, hprod]
            _ = B_q * (A₁ * A_q) := by ring
        exact ⟨u, hu_ne, hu4_eq, hu6_eq⟩
  let C₂ : VariableChange qbar := ⟨Units.mk0 u⁻¹ (inv_ne_zero hu_ne0), 0, 0, 0⟩
  have hC₂_W₁ : C₂ • shortWeierstrassCurve A₁ B₁ = shortWeierstrassCurve A_q B_q := by
    ext
    · rw [variableChange_a₁]; simp [C₂, shortWeierstrassCurve]
    · rw [variableChange_a₂]; simp [C₂, shortWeierstrassCurve]
    · rw [variableChange_a₃]; simp [C₂, shortWeierstrassCurve]
    · rw [variableChange_a₄]; simp [C₂, shortWeierstrassCurve, hu4]
    · rw [variableChange_a₆]; simp [C₂, shortWeierstrassCurve, hu6]
  refine ⟨C₂ * C₁, ?_⟩
  rw [mul_smul, show C₁ • W_good = W₁ from rfl, hW₁_eq, hC₂_W₁]

/-- Potential good reduction model at `q = 2` (`W_0 : y² + y = x³` when `j = 0`, Deuring
`W_deur(α) : y² + α x y + y = x³` when `j ≠ 0`). -/
private theorem exists_potential_good_model_q2
    (A B : ℤ) (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (q : ℕ) [Fact q.Prime] (hq2 : q = 2) (j_qb : qbar)
    (hj_qb_mul_Δ : j_qb * (shortWeierstrassCurve (A : qbar) (B : qbar)).Δ =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).c₄ ^ 3)
    (hj_norm_le1 : ∀ ι : qbar →+* Qpbar q, ‖ι j_qb‖ ≤ 1) :
    ∃ (W_good : WeierstrassCurve qbar) (C_good : VariableChange qbar),
      C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) ∧
      ∀ ι : qbar →+* Qpbar q,
        IsIntegralWeierstrass (W_good.map ι) ∧ ‖(W_good.map ι).Δ‖ = 1 := by
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  have hnot_dvd_27 : ¬ (q : ℤ) ∣ (-27 : ℤ) := by rw [hq2]; decide
  have hnot_dvd_27p : ¬ (q : ℤ) ∣ (27 : ℤ) := by rw [hq2]; decide
  have hnot_dvd_3 : ¬ (q : ℤ) ∣ (3 : ℤ) := by rw [hq2]; decide
  by_cases hj0 : j_qb = 0
  · let W_0 : WeierstrassCurve qbar := ⟨0, 0, 1, 0, 0⟩
    have hW0_Δ : W_0.Δ = (-27 : qbar) := by
      simp [W_0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have hW0_c4 : W_0.c₄ = 0 := by
      simp [W_0, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hW0_rel : W_0.c₄ ^ 3 * E_qb.Δ = E_qb.c₄ ^ 3 * W_0.Δ := by
      rw [hW0_c4, ← hj_qb_mul_Δ, hj0]; ring
    obtain ⟨C_good, hC_good⟩ := exists_variableChange_to_shortWeierstrass_of_j_eq hΔ_AB W_0
      (by rw [hW0_Δ]; norm_num) hW0_rel
    refine ⟨W_0, C_good, hC_good, fun ι ↦ ⟨?_, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [W_0]
    · rw [WeierstrassCurve.map_Δ, hW0_Δ,
        show (-27 : qbar) = ((-27 : ℤ) : qbar) by norm_num, map_intCast]
      exact norm_intCast_qpbar_one hnot_dvd_27
  · let P_deur : Polynomial qbar :=
      Polynomial.X ^ 3 * (Polynomial.X ^ 3 - Polynomial.C (24 : qbar)) ^ 3 -
        Polynomial.C j_qb * (Polynomial.X ^ 3 - Polynomial.C (27 : qbar))
    have hdeg_deur : 0 < P_deur.degree := by
      let p1 : Polynomial qbar :=
        Polynomial.X ^ 3 * (Polynomial.X ^ 3 - Polynomial.C (24 : qbar)) ^ 3
      let p2 : Polynomial qbar :=
        Polynomial.C j_qb * (Polynomial.X ^ 3 - Polynomial.C (27 : qbar))
      have hp1_deg : p1.degree = 12 := by
        dsimp [p1]
        rw [Polynomial.degree_mul, Polynomial.degree_X_pow 3, Polynomial.degree_pow,
          Polynomial.degree_X_pow_sub_C (by omega : 0 < 3) (24 : qbar)]
        norm_num
      have hx3_27_deg : (Polynomial.X ^ 3 - Polynomial.C (27 : qbar)).degree = 3 :=
        Polynomial.degree_X_pow_sub_C (by omega : 0 < 3) (27 : qbar)
      have hp2_deg : p2.degree < p1.degree := by
        rw [hp1_deg]
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        refine (add_le_add Polynomial.degree_C_le (le_of_eq hx3_27_deg)).trans_lt ?_
        norm_num
      change 0 < (p1 - p2).degree
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hp2_deg, hp1_deg]
      decide
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P_deur (ne_of_gt hdeg_deur)
    have hα_eq : α ^ 3 * (α ^ 3 - 24) ^ 3 = j_qb * (α ^ 3 - 27) := by
      refine sub_eq_zero.mp ?_; simpa [P_deur] using hα_root
    let W_deur : WeierstrassCurve qbar := ⟨α, 0, 1, 0, 0⟩
    have hW_Δ_eq : W_deur.Δ = α ^ 3 - 27 := by
      simp [W_deur, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hW_c4_eq : W_deur.c₄ = α * (α ^ 3 - 24) := by
      simp [W_deur, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hα3_ne27 : α ^ 3 - 27 ≠ 0 := by
      intro h0
      have h27 : α ^ 3 = 27 := sub_eq_zero.mp h0
      rw [h27] at hα_eq; norm_num at hα_eq
    have hW_rel : W_deur.c₄ ^ 3 * E_qb.Δ = E_qb.c₄ ^ 3 * W_deur.Δ := by
      rw [hW_c4_eq, hW_Δ_eq, ← hj_qb_mul_Δ]
      calc (α * (α ^ 3 - 24)) ^ 3 * E_qb.Δ
          = (α ^ 3 * (α ^ 3 - 24) ^ 3) * E_qb.Δ := by ring
        _ = (j_qb * (α ^ 3 - 27)) * E_qb.Δ := by rw [hα_eq]
        _ = j_qb * E_qb.Δ * (α ^ 3 - 27) := by ring
    obtain ⟨C_good, hC_good⟩ := exists_variableChange_to_shortWeierstrass_of_j_eq hΔ_AB W_deur
      (by rw [hW_Δ_eq]; exact hα3_ne27) hW_rel
    refine ⟨W_deur, C_good, hC_good, fun ι ↦ ?_⟩
    have hα_le1 : ‖ι α‖ ≤ 1 := by
      by_contra! hα_gt1
      have hα3_gt1 : 1 < ‖ι α‖ ^ 3 := one_lt_pow₀ hα_gt1 (by omega)
      have h24_lt : ‖(-24 : Qpbar q)‖ < ‖ι α ^ 3‖ := by
        rw [norm_neg, norm_pow]
        exact (IsUltrametricDist.norm_natCast_le_one _ 24).trans_lt hα3_gt1
      have h27_lt : ‖(-27 : Qpbar q)‖ < ‖ι α ^ 3‖ := by
        rw [norm_neg, norm_pow]
        exact (IsUltrametricDist.norm_natCast_le_one _ 27).trans_lt hα3_gt1
      have hsub24 : ‖ι (α ^ 3 - 24)‖ = ‖ι α‖ ^ 3 := by
        have h1 : ι (α ^ 3 - 24) = ι α ^ 3 + (-24 : Qpbar q) := by
          simp only [map_sub, map_pow, map_ofNat]; ring
        rw [h1, ultra_norm_add_eq_left h24_lt, norm_pow]
      have hsub27 : ‖ι (α ^ 3 - 27)‖ = ‖ι α‖ ^ 3 := by
        have h1 : ι (α ^ 3 - 27) = ι α ^ 3 + (-27 : Qpbar q) := by
          simp only [map_sub, map_pow, map_ofNat]; ring
        rw [h1, ultra_norm_add_eq_left h27_lt, norm_pow]
      have hlhs : ‖ι (α ^ 3 * (α ^ 3 - 24) ^ 3)‖ = ‖ι α‖ ^ 12 := by
        rw [map_mul, norm_mul, map_pow, norm_pow, map_pow, norm_pow, hsub24]; ring
      have hrhs : ‖ι (j_qb * (α ^ 3 - 27))‖ ≤ ‖ι α‖ ^ 3 := by
        rw [map_mul, norm_mul, hsub27]
        exact mul_le_of_le_one_left (by positivity) (hj_norm_le1 ι)
      rw [hα_eq] at hlhs
      have h12_gt3 : ‖ι α‖ ^ 3 < ‖ι α‖ ^ 12 := pow_lt_pow_right₀ hα_gt1 (by omega)
      linarith
    have hΔ_norm1 : ‖(W_deur.map ι).Δ‖ = 1 := by
      rw [WeierstrassCurve.map_Δ, hW_Δ_eq]
      have hle1 : ‖ι (α ^ 3 - 27)‖ ≤ 1 := by
        have h1 : ι (α ^ 3 - 27) = ι α ^ 3 + (-27 : Qpbar q) := by
          simp only [map_sub, map_pow, map_ofNat]; ring
        rw [h1]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hα_le1
        · rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one _ 27
      by_contra hne1
      have hlt1 : ‖ι (α ^ 3 - 27)‖ < 1 := lt_of_le_of_ne hle1 hne1
      have h27_norm1 : ‖(27 : Qpbar q)‖ = 1 := by
        simpa using norm_intCast_qpbar_one hnot_dvd_27p
      have h3_norm1 : ‖(3 : Qpbar q)‖ = 1 := by
        simpa using norm_intCast_qpbar_one hnot_dvd_3
      have hα3_norm1 : ‖ι α ^ 3‖ = 1 := by
        have h1 : ι α ^ 3 = (27 : Qpbar q) + ι (α ^ 3 - 27) := by
          simp only [map_sub, map_pow, map_ofNat]; ring
        have hlt' : ‖ι (α ^ 3 - 27)‖ < ‖(27 : Qpbar q)‖ := by rwa [h27_norm1]
        rw [h1, ultra_norm_add_eq_left hlt', h27_norm1]
      have hα24_norm1 : ‖ι (α ^ 3 - 24)‖ = 1 := by
        have h1 : ι (α ^ 3 - 24) = (3 : Qpbar q) + ι (α ^ 3 - 27) := by
          simp only [map_sub, map_pow, map_ofNat]; ring
        have hlt' : ‖ι (α ^ 3 - 27)‖ < ‖(3 : Qpbar q)‖ := by rwa [h3_norm1]
        rw [h1, ultra_norm_add_eq_left hlt', h3_norm1]
      have hlhs1 : ‖ι (α ^ 3 * (α ^ 3 - 24) ^ 3)‖ = 1 := by
        rw [map_mul, norm_mul, map_pow ι α 3, hα3_norm1,
          map_pow ι (α ^ 3 - 24) 3, norm_pow, hα24_norm1]
        norm_num
      have hrhs_lt1 : ‖ι (j_qb * (α ^ 3 - 27))‖ < 1 := by
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hj_norm_le1 ι)).trans_lt hlt1
      rw [hα_eq] at hlhs1
      linarith
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hΔ_norm1⟩
    · simpa [W_deur] using hα_le1
    · simp [W_deur]
    · simp [W_deur]
    · simp [W_deur]
    · simp [W_deur]

/-- Potential good reduction model at `q = 3` (Legendre model `W_leg(λ) : y² = x (x - 1) (x - λ)`). -/
private theorem exists_potential_good_model_q3
    (A B : ℤ) (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (q : ℕ) [Fact q.Prime] (hq3 : q = 3) (j_qb : qbar)
    (hj_qb_mul_Δ : j_qb * (shortWeierstrassCurve (A : qbar) (B : qbar)).Δ =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).c₄ ^ 3)
    (hj_norm_le1 : ∀ ι : qbar →+* Qpbar q, ‖ι j_qb‖ ≤ 1) :
    ∃ (W_good : WeierstrassCurve qbar) (C_good : VariableChange qbar),
      C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) ∧
      ∀ ι : qbar →+* Qpbar q,
        IsIntegralWeierstrass (W_good.map ι) ∧ ‖(W_good.map ι).Δ‖ = 1 := by
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  have hnot_dvd_256 : ¬ (q : ℤ) ∣ (256 : ℤ) := by rw [hq3]; decide
  have hnot_dvd_16 : ¬ (q : ℤ) ∣ (16 : ℤ) := by rw [hq3]; decide
  let P_leg : Polynomial qbar :=
    Polynomial.C (256 : qbar) * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
      Polynomial.C j_qb * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2
  have hdeg_leg : 0 < P_leg.degree := by
    let q1 : Polynomial qbar := (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3
    let p1 : Polynomial qbar := Polynomial.C (256 : qbar) * q1
    let p2 : Polynomial qbar :=
      Polynomial.C j_qb * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2
    have hsub1_deg : (Polynomial.X - (1 : Polynomial qbar)).degree = 1 := by
      simpa using Polynomial.degree_X_sub_C (1 : qbar)
    have hbase_deg : (Polynomial.X ^ 2 - Polynomial.X + (1 : Polynomial qbar)).degree = 2 := by
      have h1 : (Polynomial.X ^ 2 - Polynomial.X + (1 : Polynomial qbar)) =
          Polynomial.X ^ 2 - (Polynomial.X - 1) := by ring
      rw [h1, Polynomial.degree_sub_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 2
      · rw [hsub1_deg, Polynomial.degree_X_pow 2]; decide
    have hp1_deg : p1.degree = 6 := by
      dsimp [p1, q1]
      rw [Polynomial.degree_C_mul (by norm_num : (256 : qbar) ≠ 0),
        Polynomial.degree_pow, hbase_deg]
      norm_num
    have hsub1_pow_deg : ((Polynomial.X - (1 : Polynomial qbar)) ^ 2).degree = 2 := by
      rw [Polynomial.degree_pow, hsub1_deg]; rfl
    have hp2_deg : p2.degree < p1.degree := by
      rw [hp1_deg]
      refine (Polynomial.degree_mul_le _ _).trans_lt ?_
      refine (add_le_add (Polynomial.degree_mul_le _ _) (le_of_eq hsub1_pow_deg)).trans_lt ?_
      refine (add_le_add (add_le_add Polynomial.degree_C_le (le_of_eq (Polynomial.degree_X_pow 2)))
        le_rfl).trans_lt ?_
      norm_num
    change 0 < (p1 - p2).degree
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hp2_deg, hp1_deg]
    decide
  obtain ⟨lam, hlam_root⟩ := IsAlgClosed.exists_root P_leg (ne_of_gt hdeg_leg)
  have hlam_eq : (256 : qbar) * (lam ^ 2 - lam + 1) ^ 3 =
      j_qb * lam ^ 2 * (lam - 1) ^ 2 := by
    refine sub_eq_zero.mp ?_; simpa [P_leg] using hlam_root
  have hlam_ne0 : lam ≠ 0 := by
    intro h0; rw [h0] at hlam_eq; norm_num at hlam_eq
  have hlam_ne1 : lam - 1 ≠ 0 := by
    intro h0; rw [sub_eq_zero.mp h0] at hlam_eq; norm_num at hlam_eq
  let W_leg : WeierstrassCurve qbar := ⟨0, -(1 + lam), 0, lam, 0⟩
  have hW_Δ_eq : W_leg.Δ = 16 * lam ^ 2 * (lam - 1) ^ 2 := by
    simp [W_leg, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hW_c4_eq : W_leg.c₄ = 16 * (lam ^ 2 - lam + 1) := by
    simp [W_leg, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hW_Δ_ne0 : W_leg.Δ ≠ 0 := by
    rw [hW_Δ_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam_ne0))
      (pow_ne_zero 2 hlam_ne1)
  have hW_rel : W_leg.c₄ ^ 3 * E_qb.Δ = E_qb.c₄ ^ 3 * W_leg.Δ := by
    rw [hW_c4_eq, hW_Δ_eq, ← hj_qb_mul_Δ]
    linear_combination 16 * E_qb.Δ * hlam_eq
  obtain ⟨C_good, hC_good⟩ :=
    exists_variableChange_to_shortWeierstrass_of_j_eq hΔ_AB W_leg hW_Δ_ne0 hW_rel
  refine ⟨W_leg, C_good, hC_good, fun ι ↦ ?_⟩
  have h256_norm1 : ‖(256 : Qpbar q)‖ = 1 := by
    simpa using norm_intCast_qpbar_one hnot_dvd_256
  have h16_norm1 : ‖(16 : Qpbar q)‖ = 1 := by
    simpa using norm_intCast_qpbar_one hnot_dvd_16
  have hlam_le1 : ‖ι lam‖ ≤ 1 := by
    by_contra! hgt1
    have h2_gt1 : ‖ι lam‖ < ‖ι lam‖ ^ 2 := by
      calc ‖ι lam‖ = ‖ι lam‖ * 1 := (mul_one _).symm
        _ < ‖ι lam‖ * ‖ι lam‖ := mul_lt_mul_of_pos_left hgt1 (zero_lt_one.trans hgt1)
        _ = ‖ι lam‖ ^ 2 := (sq _).symm
    have hquad_norm : ‖ι (lam ^ 2 - lam + 1)‖ = ‖ι lam‖ ^ 2 := by
      have h1 : ι (lam ^ 2 - lam + 1) = ι lam ^ 2 + (1 - ι lam) := by
        simp only [map_add, map_sub, map_pow, map_one]; ring
      have hrest : ‖(1 : Qpbar q) - ι lam‖ < ‖ι lam ^ 2‖ := by
        have hle : ‖(1 : Qpbar q) - ι lam‖ ≤ ‖ι lam‖ := by
          have hs : (1 : Qpbar q) - ι lam = 1 + (-ι lam) := by ring
          rw [hs]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (by simpa using hgt1.le) (by rw [norm_neg]))
        rw [norm_pow]; exact hle.trans_lt h2_gt1
      rw [h1, ultra_norm_add_eq_left hrest, norm_pow]
    have hsub1_norm : ‖ι (lam - 1)‖ = ‖ι lam‖ := by
      have h1 : ι (lam - 1) = ι lam + (-1 : Qpbar q) := by
        simp only [map_sub, map_one]; ring
      have hlt' : ‖(-1 : Qpbar q)‖ < ‖ι lam‖ := by simpa using hgt1
      rw [h1, ultra_norm_add_eq_left hlt']
    have hlhs : ‖ι ((256 : qbar) * (lam ^ 2 - lam + 1) ^ 3)‖ = ‖ι lam‖ ^ 6 := by
      rw [map_mul, norm_mul, map_ofNat, h256_norm1, one_mul, map_pow, norm_pow, hquad_norm]
      ring
    have hrhs : ‖ι (j_qb * lam ^ 2 * (lam - 1) ^ 2)‖ ≤ ‖ι lam‖ ^ 4 := by
      rw [map_mul, map_mul, norm_mul, norm_mul, map_pow, map_pow, norm_pow, norm_pow, hsub1_norm]
      have hj4 : ‖ι j_qb‖ * ‖ι lam‖ ^ 2 ≤ ‖ι lam‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (hj_norm_le1 ι)
      calc ‖ι j_qb‖ * ‖ι lam‖ ^ 2 * ‖ι lam‖ ^ 2
          ≤ ‖ι lam‖ ^ 2 * ‖ι lam‖ ^ 2 := mul_le_mul_of_nonneg_right hj4 (by positivity)
        _ = ‖ι lam‖ ^ 4 := by ring
    rw [hlam_eq] at hlhs
    have h6_gt4 : ‖ι lam‖ ^ 4 < ‖ι lam‖ ^ 6 := pow_lt_pow_right₀ hgt1 (by omega)
    linarith
  have hlam_eq1 : ‖ι lam‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖ι lam‖ < 1 := lt_of_le_of_ne hlam_le1 hne1
    have hquad1 : ‖ι (lam ^ 2 - lam + 1)‖ = 1 := by
      have h1 : ι (lam ^ 2 - lam + 1) = (1 : Qpbar q) + (ι lam ^ 2 - ι lam) := by
        simp only [map_add, map_sub, map_pow, map_one]; ring
      have hrest : ‖ι lam ^ 2 - ι lam‖ < ‖(1 : Qpbar q)‖ := by
        rw [norm_one]
        have hs : ι lam ^ 2 - ι lam = ι lam ^ 2 + (-ι lam) := by ring
        rw [hs]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
        · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
        · rwa [norm_neg]
      rw [h1, ultra_norm_add_eq_left hrest, norm_one]
    have hsub1_le1 : ‖ι (lam - 1)‖ ≤ 1 := by
      have hs : ι (lam - 1) = ι lam + (-1 : Qpbar q) := by
        simp only [map_sub, map_one]; ring
      rw [hs]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlam_le1 (by simp))
    have hlhs1 : ‖ι ((256 : qbar) * (lam ^ 2 - lam + 1) ^ 3)‖ = 1 := by
      rw [map_mul, norm_mul, map_ofNat, h256_norm1, map_pow, norm_pow, hquad1]; norm_num
    have hrhs_lt1 : ‖ι (j_qb * lam ^ 2 * (lam - 1) ^ 2)‖ < 1 := by
      rw [map_mul, map_mul, norm_mul, norm_mul, map_pow, map_pow, norm_pow, norm_pow]
      have h1 : ‖ι j_qb‖ * ‖ι lam‖ ^ 2 < 1 :=
        (mul_le_of_le_one_left (by positivity) (hj_norm_le1 ι)).trans_lt
          (pow_lt_one₀ (norm_nonneg _) hlt1 (by omega))
      have h2 : ‖ι (lam - 1)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hsub1_le1
      exact (mul_le_of_le_one_right (by positivity) h2).trans_lt h1
    rw [hlam_eq] at hlhs1
    linarith
  have hsub1_eq1 : ‖ι (lam - 1)‖ = 1 := by
    have hsub1_le1 : ‖ι (lam - 1)‖ ≤ 1 := by
      have hs : ι (lam - 1) = ι lam + (-1 : Qpbar q) := by
        simp only [map_sub, map_one]; ring
      rw [hs]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlam_le1 (by simp))
    by_contra hne1
    have hlt1 : ‖ι (lam - 1)‖ < 1 := lt_of_le_of_ne hsub1_le1 hne1
    have hquad1 : ‖ι (lam ^ 2 - lam + 1)‖ = 1 := by
      have h1 : ι (lam ^ 2 - lam + 1) =
          (1 : Qpbar q) + (ι (lam - 1) ^ 2 + ι (lam - 1)) := by
        simp only [map_add, map_sub, map_pow, map_one]; ring
      have hrest : ‖ι (lam - 1) ^ 2 + ι (lam - 1)‖ < ‖(1 : Qpbar q)‖ := by
        rw [norm_one]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hlt1)
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
      rw [h1, ultra_norm_add_eq_left hrest, norm_one]
    have hlhs1 : ‖ι ((256 : qbar) * (lam ^ 2 - lam + 1) ^ 3)‖ = 1 := by
      rw [map_mul, norm_mul, map_ofNat, h256_norm1, map_pow, norm_pow, hquad1]; norm_num
    have hrhs_lt1 : ‖ι (j_qb * lam ^ 2 * (lam - 1) ^ 2)‖ < 1 := by
      rw [map_mul, map_mul, norm_mul, norm_mul, map_pow, map_pow, norm_pow, norm_pow, hlam_eq1]
      simp only [one_pow, mul_one]
      exact (mul_le_of_le_one_left (by positivity) (hj_norm_le1 ι)).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hlt1 (by omega))
    rw [hlam_eq] at hlhs1
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [W_leg]
  · change ‖ι (-(1 + lam))‖ ≤ 1
    rw [map_neg, norm_neg, map_add, map_one]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hlam_le1)
  · simp [W_leg]
  · simpa [W_leg] using hlam_le1
  · simp [W_leg]
  · rw [WeierstrassCurve.map_Δ, hW_Δ_eq, map_mul, map_mul, norm_mul, norm_mul,
      map_ofNat, h16_norm1, map_pow, map_pow, norm_pow, norm_pow, hlam_eq1, hsub1_eq1]
    norm_num

/-- Potential good reduction model at `q ≥ 5` via twelfth-root scaling `u ^ 12 = q ^ d`. -/
private theorem exists_potential_good_model_ge5
    (A B : ℤ) (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) (j_qb : qbar)
    (hj_qb_mul_Δ : j_qb * (shortWeierstrassCurve (A : qbar) (B : qbar)).Δ =
      (shortWeierstrassCurve (A : qbar) (B : qbar)).c₄ ^ 3)
    (hj_norm_le1 : ∀ ι : qbar →+* Qpbar q, ‖ι j_qb‖ ≤ 1) :
    ∃ (W_good : WeierstrassCurve qbar) (C_good : VariableChange qbar),
      C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) ∧
      ∀ ι : qbar →+* Qpbar q,
        IsIntegralWeierstrass (W_good.map ι) ∧ ‖(W_good.map ι).Δ‖ = 1 := by
  have hqp : q.Prime := Fact.out
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  have hnot_dvd_16 : ¬ (q : ℤ) ∣ (-16 : ℤ) := by
    intro hd
    have h16 : q ∣ 16 := Int.natCast_dvd_natCast.mp (dvd_neg.mp hd)
    have h2 : q ∣ 2 := hqp.dvd_of_dvd_pow (show q ∣ 2 ^ 4 by simpa using h16)
    have : q ≤ 2 := Nat.le_of_dvd two_pos h2
    omega
  have hnot_dvd_27 : ¬ (q : ℤ) ∣ (27 : ℤ) := by
    intro hd
    have h27 : q ∣ 27 := Int.natCast_dvd_natCast.mp hd
    have h3 : q ∣ 3 := hqp.dvd_of_dvd_pow (show q ∣ 3 ^ 3 by simpa using h27)
    have : q ≤ 3 := Nat.le_of_dvd (by omega) h3
    omega
  have hnot_dvd_6912 : ¬ (q : ℤ) ∣ (6912 : ℤ) := by
    intro hd
    have hnat : q ∣ 2 ^ 8 * 3 ^ 3 := Int.natCast_dvd_natCast.mp (by simpa using hd)
    rcases hqp.dvd_mul.mp hnat with h2 | h3
    · have : q ≤ 2 := Nat.le_of_dvd two_pos (hqp.dvd_of_dvd_pow h2); omega
    · have : q ≤ 3 := Nat.le_of_dvd (by omega) (hqp.dvd_of_dvd_pow h3); omega
  let D_int : ℤ := 4 * A ^ 3 + 27 * B ^ 2
  let d : ℕ := padicValInt q D_int
  obtain ⟨u, hu12⟩ : ∃ u : qbar, u ^ 12 = (q : qbar) ^ d := by
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 12 - Polynomial.C ((q : qbar) ^ d))
      (by rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 12) ((q : qbar) ^ d)]; decide)
    refine ⟨u, sub_eq_zero.mp ?_⟩; simpa using hu
  have hu_ne0 : u ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hu12
    exact pow_ne_zero d (Nat.cast_ne_zero.mpr hqp.ne_zero) hu12.symm
  let W_good : WeierstrassCurve qbar :=
    shortWeierstrassCurve ((A : qbar) / u ^ 4) ((B : qbar) / u ^ 6)
  let C_good : VariableChange qbar := ⟨Units.mk0 u⁻¹ (inv_ne_zero hu_ne0), 0, 0, 0⟩
  have hC_good : C_good • W_good = E_qb := by
    ext
    · rw [variableChange_a₁]; simp [C_good, W_good, E_qb, shortWeierstrassCurve]
    · rw [variableChange_a₂]; simp [C_good, W_good, E_qb, shortWeierstrassCurve]
    · rw [variableChange_a₃]; simp [C_good, W_good, E_qb, shortWeierstrassCurve]
    · rw [variableChange_a₄]
      simp [C_good, W_good, E_qb, shortWeierstrassCurve,
        mul_div_cancel₀ _ (pow_ne_zero 4 hu_ne0)]
    · rw [variableChange_a₆]
      simp [C_good, W_good, E_qb, shortWeierstrassCurve,
        mul_div_cancel₀ _ (pow_ne_zero 6 hu_ne0)]
  have hD_norm : ∀ ι : qbar →+* Qpbar q, ‖(D_int : Qpbar q)‖ = ‖ι u‖ ^ 12 := by
    intro ι
    have hD_qp_ne0 : ((D_int : ℚ) : ℚ_[q]) ≠ 0 := by
      exact_mod_cast Int.cast_ne_zero.mpr hΔ_AB
    have hD_cast : (D_int : Qpbar q) = algebraMap ℚ_[q] (Qpbar q) ((D_int : ℚ) : ℚ_[q]) := by
      rw [Rat.cast_intCast, map_intCast]
    have hnorm_D : ‖(D_int : Qpbar q)‖ = (q : ℝ) ^ (-(d : ℤ)) := by
      rw [hD_cast, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hD_qp_ne0,
        Padic.valuation_ratCast, padicValRat.of_int]
    have hnorm_u12 : ‖ι u‖ ^ 12 = (q : ℝ) ^ (-(d : ℤ)) := by
      rw [← norm_pow, ← map_pow, hu12, map_pow, map_natCast, norm_pow]
      have hq_cast : (q : Qpbar q) = algebraMap ℚ_[q] (Qpbar q) (q : ℚ_[q]) :=
        (map_natCast _ q).symm
      rw [hq_cast, norm_algebraMap', Padic.norm_p (p := q), inv_pow, _root_.zpow_neg, zpow_natCast]
    exact hnorm_D.trans hnorm_u12.symm
  refine ⟨W_good, C_good, hC_good, fun ι ↦ ?_⟩
  have hu_norm_pos : 0 < ‖ι u‖ := norm_pos_iff.mpr ((map_ne_zero ι).mpr hu_ne0)
  have hW_Δ_eq : W_good.Δ = ((-16 : qbar) * (D_int : qbar)) / u ^ 12 := by
    dsimp [W_good, D_int, shortWeierstrassCurve]
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    field_simp [hu_ne0]
    push_cast; ring
  have hΔ_norm1 : ‖(W_good.map ι).Δ‖ = 1 := by
    rw [WeierstrassCurve.map_Δ, hW_Δ_eq, map_div₀, norm_div, map_mul, norm_mul,
      map_pow, norm_pow]
    have h16_1 : ‖ι (-16 : qbar)‖ = 1 := by
      rw [show (-16 : qbar) = ((-16 : ℤ) : qbar) by norm_num, map_intCast]
      exact norm_intCast_qpbar_one hnot_dvd_16
    have hD_eq : ‖ι (D_int : qbar)‖ = ‖ι u‖ ^ 12 := by
      rw [map_intCast]; exact hD_norm ι
    rw [h16_1, one_mul, hD_eq, div_self (pow_ne_zero 12 hu_norm_pos.ne')]
  have ha4_le1 : ‖ι ((A : qbar) / u ^ 4)‖ ≤ 1 := by
    have hj_formula : j_qb * (D_int : qbar) = (6912 : qbar) * (A : qbar) ^ 3 := by
      have hE_Δ : E_qb.Δ = (-16 : qbar) * (D_int : qbar) := by
        dsimp [E_qb, D_int, shortWeierstrassCurve]
        simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      have hc4 : E_qb.c₄ = -48 * (A : qbar) := by
        dsimp [E_qb, shortWeierstrassCurve]
        simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
      have hmul := hj_qb_mul_Δ
      rw [hE_Δ, hc4] at hmul
      apply mul_left_cancel₀ (by norm_num : (-16 : qbar) ≠ 0)
      linear_combination hmul
    have hA3_le : ‖ι (A : qbar)‖ ^ 3 ≤ ‖ι u‖ ^ 12 := by
      have h6912_1 : ‖ι (6912 : qbar)‖ = 1 := by
        rw [show (6912 : qbar) = ((6912 : ℤ) : qbar) by norm_num, map_intCast]
        exact norm_intCast_qpbar_one hnot_dvd_6912
      have hn := congrArg (fun z ↦ ‖ι z‖) hj_formula
      rw [map_mul, map_mul, norm_mul, norm_mul, h6912_1, one_mul, map_pow, norm_pow,
        map_intCast, hD_norm ι] at hn
      rw [← hn]
      exact mul_le_of_le_one_left (by positivity) (hj_norm_le1 ι)
    have hpow3 : ‖ι ((A : qbar) / u ^ 4)‖ ^ 3 ≤ 1 := by
      rw [map_div₀, norm_div, map_pow, norm_pow, div_pow, ← pow_mul]
      exact (div_le_one (pow_pos hu_norm_pos 12)).mpr hA3_le
    by_contra! hgt1
    have : 1 < ‖ι ((A : qbar) / u ^ 4)‖ ^ 3 := one_lt_pow₀ hgt1 (by omega)
    linarith
  have ha6_le1 : ‖ι ((B : qbar) / u ^ 6)‖ ≤ 1 := by
    have hrel : (27 : qbar) * ((B : qbar) / u ^ 6) ^ 2 =
        (D_int : qbar) / u ^ 12 - 4 * ((A : qbar) / u ^ 4) ^ 3 := by
      dsimp [D_int]; field_simp [hu_ne0]; push_cast; ring
    have h27_1 : ‖ι (27 : qbar)‖ = 1 := by
      rw [show (27 : qbar) = ((27 : ℤ) : qbar) by norm_num, map_intCast]
      exact norm_intCast_qpbar_one hnot_dvd_27
    have hn := congrArg (fun z ↦ ‖ι z‖) hrel
    rw [map_mul, norm_mul, h27_1, one_mul, map_pow, norm_pow] at hn
    have hrhs_le1 : ‖ι ((D_int : qbar) / u ^ 12 - 4 * ((A : qbar) / u ^ 4) ^ 3)‖ ≤ 1 := by
      have hs : ι ((D_int : qbar) / u ^ 12 - 4 * ((A : qbar) / u ^ 4) ^ 3) =
          ι ((D_int : qbar) / u ^ 12) + (-ι (4 * ((A : qbar) / u ^ 4) ^ 3)) := by
        rw [map_sub]; ring
      rw [hs]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [map_div₀, norm_div, map_intCast, hD_norm ι, map_pow, norm_pow,
          div_self (pow_ne_zero 12 hu_norm_pos.ne')]
      · rw [norm_neg, map_mul, norm_mul, map_pow, norm_pow]
        have h4 : ‖ι (4 : qbar)‖ ≤ 1 := by
          rw [show (4 : qbar) = ((4 : ℕ) : qbar) by norm_num, map_natCast]
          exact IsUltrametricDist.norm_natCast_le_one (Qpbar q) 4
        exact (mul_le_of_le_one_left (by positivity) h4).trans
          (pow_le_one₀ (norm_nonneg _) ha4_le1)
    have hsq_le1 : ‖ι ((B : qbar) / u ^ 6)‖ ^ 2 ≤ 1 := hn ▸ hrhs_le1
    by_contra! hgt1
    have : 1 < ‖ι ((B : qbar) / u ^ 6)‖ ^ 2 := one_lt_pow₀ hgt1 (by omega)
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hΔ_norm1⟩
  · simp [W_good, shortWeierstrassCurve]
  · simp [W_good, shortWeierstrassCurve]
  · simp [W_good, shortWeierstrassCurve]
  · simpa [W_good, shortWeierstrassCurve] using ha4_le1
  · simpa [W_good, shortWeierstrassCurve] using ha6_le1

/-- **Universal Potential Good Reduction Model Over `qbar` When `‖j(E)‖_q ≤ 1`**:
Dispatches cleanly across `q = 2`, `q = 3`, and `q ≥ 5`. -/
private theorem exists_potential_good_model_all_embeddings
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (q : ℕ) [Fact q.Prime]
    (hj_le1 : ‖((shortWeierstrassCurve (A : ℚ) (B : ℚ)).map (algebraMap ℚ ℚ_[q])).j‖ ≤ 1) :
    ∃ (W_good : WeierstrassCurve qbar) (C_good : VariableChange qbar),
      C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) ∧
      ∀ ι : qbar →+* Qpbar q,
        IsIntegralWeierstrass (W_good.map ι) ∧ ‖(W_good.map ι).Δ‖ = 1 := by
  have hqp : q.Prime := Fact.out
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  let j_qb : qbar := (E.j : qbar)
  have hj_qb_mul_Δ : j_qb * E_qb.Δ = E_qb.c₄ ^ 3 := by
    have hE_Δ : E.Δ ≠ 0 := by
      have h1 : E.Δ = ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : ℚ) := by
        dsimp [E, shortWeierstrassCurve]
        simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
      rw [h1]; exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hΔ_AB)
    have hrat : E.j * E.Δ = E.c₄ ^ 3 := by
      rw [E.j_eq]; field_simp [hE_Δ]
    have hmap : ((E.j : qbar) * (E.Δ : qbar)) = (E.c₄ : qbar) ^ 3 := by
      exact_mod_cast hrat
    have hc4_map : (E.c₄ : qbar) = E_qb.c₄ := by
      dsimp [E, E_qb, shortWeierstrassCurve]
      simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    have hΔ_map : (E.Δ : qbar) = E_qb.Δ := by
      dsimp [E, E_qb, shortWeierstrassCurve]
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rwa [hc4_map, hΔ_map] at hmap
  have hj_norm_le1 : ∀ ι : qbar →+* Qpbar q, ‖ι j_qb‖ ≤ 1 := by
    intro ι
    dsimp [j_qb]
    have hrat : ι (E.j : qbar) = algebraMap ℚ_[q] (Qpbar q) (E.j : ℚ_[q]) := by
      rw [map_ratCast, map_ratCast]
    rw [hrat, norm_algebraMap']
    have hmap_j : (E.map (algebraMap ℚ ℚ_[q])).j = (E.j : ℚ_[q]) :=
      WeierstrassCurve.map_j E (algebraMap ℚ ℚ_[q])
    rwa [← hmap_j]
  by_cases hq2 : q = 2
  · exact exists_potential_good_model_q2 A B hΔ_AB q hq2 j_qb hj_qb_mul_Δ hj_norm_le1
  · by_cases hq3 : q = 3
    · exact exists_potential_good_model_q3 A B hΔ_AB q hq3 j_qb hj_qb_mul_Δ hj_norm_le1
    · have hq5 : 5 ≤ q := by
        have hp2 := hqp.two_le
        rcases eq_or_lt_of_le hp2 with h2 | hgt2
        · exact (hq2 h2.symm).elim
        · rcases eq_or_lt_of_le (show 3 ≤ q from hgt2) with h3 | hgt3
          · exact (hq3 h3.symm).elim
          · by_cases h4 : q = 4
            · subst h4; exact absurd hqp (by decide)
            · omega
      exact exists_potential_good_model_ge5 A B hΔ_AB q hq5 j_qb hj_qb_mul_Δ hj_norm_le1

end CFTAndPotentialGoodModels

/-! ## Section 2: Unified Arithmetic Triple `(hspan, hneg, hhyp)` Across All Reduction Branches -/

section UnifiedArithmeticTriple

local instance instNeZeroEllLvlU (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

/-- At a fixed good prime `p₀ ≥ 5` of `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`, no nonzero
`ℓ`-torsion point (`ℓ > 2 * p₀ ^ M_exp + 1` prime) can be fixed by `resQ ι₀ ((g_frob ^ M_exp)⁻¹)`
for `IsGeoFrob g_frob p₀` (`M_exp ≥ 1`). -/
private theorem good_frob_fixed_point_bound
    (A B : ℤ)
    (p₀ : ℕ) [Fact p₀.Prime] (hp₀5 : 5 ≤ p₀)
    (hp₀_good : ¬ (p₀ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2)
    (ι₀ : qbar →+* Qpbar p₀)
    (g_frob : GQp p₀) (hg_frob : IsGeoFrob g_frob p₀)
    (M_exp : ℕ) (hM_pos : 0 < M_exp)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ_gt : 2 * p₀ ^ M_exp + 1 < ℓ)
    {P : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar).Point}
    (hPtors : ℓ • P = 0) (hPne0 : P ≠ 0) :
    Point.map (resQ ι₀ ((g_frob ^ M_exp)⁻¹)).toAlgHom P ≠ P := by
  classical
  intro hfixP
  have hp₀_prime : p₀.Prime := Fact.out
  have hℓ_prime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hℓ_prime.ne_zero⟩
  have hp₀_lt_ℓ : p₀ < ℓ := by
    have h1 : p₀ ≤ p₀ ^ M_exp := Nat.le_self_pow hM_pos.ne' p₀
    omega
  have hnot_p₀_dvd_ℓ : ¬ (p₀ : ℤ) ∣ (ℓ : ℤ) := by
    intro hdvd
    have hnat : p₀ ∣ ℓ := Int.natCast_dvd_natCast.mp hdvd
    have heq : p₀ = ℓ := (Nat.prime_dvd_prime_iff_eq hp₀_prime hℓ_prime).mp hnat
    omega
  have hℓ_unit : ‖(ℓ : Qpbar p₀)‖ = 1 := by
    simpa only [Int.cast_natCast] using norm_intCast_qpbar_one hnot_p₀_dvd_ℓ
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let E_qb := shortWeierstrassCurve (A : qbar) (B : qbar)
  have heq_E : Affine.baseChange E.toAffine qbar = E_qb.toAffine := by
    ext <;> simp [E, E_qb, shortWeierstrassCurve]
  let E_p₀ : WeierstrassCurve (Qpbar p₀) := E_qb.map ι₀
  have hEp₀_int : IsIntegralWeierstrass E_p₀ := by
    refine ⟨by simp [E_p₀, E_qb, shortWeierstrassCurve],
      by simp [E_p₀, E_qb, shortWeierstrassCurve],
      by simp [E_p₀, E_qb, shortWeierstrassCurve], ?_, ?_⟩
    · change ‖ι₀ (A : qbar)‖ ≤ 1; rw [map_intCast]
      exact IsUltrametricDist.norm_intCast_le_one _ A
    · change ‖ι₀ (B : qbar)‖ ≤ 1; rw [map_intCast]
      exact IsUltrametricDist.norm_intCast_le_one _ B
  have hEp₀_Δ : ‖E_p₀.Δ‖ = 1 := by
    have hΔ_eq : E_p₀.Δ = ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : Qpbar p₀) := by
      dsimp [E_p₀, E_qb, shortWeierstrassCurve]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_intCast,
        WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      push_cast; ring
    rw [hΔ_eq]
    refine norm_intCast_qpbar_one fun hdvd ↦ ?_
    have hp₀_int_p : Prime (p₀ : ℤ) := Nat.prime_iff_prime_int.mp hp₀_prime
    rcases hp₀_int_p.dvd_or_dvd hdvd with h16 | hdisc
    · have h16_nat : p₀ ∣ 16 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h16)
      have h2_nat : p₀ ∣ 2 := hp₀_prime.dvd_of_dvd_pow (show p₀ ∣ 2 ^ 4 by simpa using h16_nat)
      have : p₀ ≤ 2 := Nat.le_of_dvd two_pos h2_nat
      omega
    · exact hp₀_good hdisc
  let σ_M : GQ := resQ ι₀ ((g_frob ^ M_exp)⁻¹)
  let K_nz : Finset ℕ := Finset.Ico 1 ℓ
  have hK_card : K_nz.card = ℓ - 1 := Nat.card_Ico 1 ℓ
  have hkP_ne0 : ∀ k ∈ K_nz, k • P ≠ 0 := by
    intro k hk h0
    rw [Finset.mem_Ico] at hk
    have hk_mod_ne0 : (k : ZMod ℓ) ≠ 0 := by
      intro hz
      have hdvd : ℓ ∣ k := (ZMod.natCast_eq_zero_iff k ℓ).mp hz
      have : ℓ ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    let u_k : (ZMod ℓ)ˣ := Units.mk0 (k : ZMod ℓ) hk_mod_ne0
    let d_inv : ℕ := ((u_k⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val
    have hmul1 : ((d_inv * k : ℕ) : ZMod ℓ) = 1 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact Units.inv_mul u_k
    have hd_pos : 1 ≤ d_inv * k := by
      by_contra! h0'
      have hz0 : d_inv * k = 0 := by omega
      rw [hz0, Nat.cast_zero] at hmul1
      exact zero_ne_one (α := ZMod ℓ) hmul1
    have hdvd_sub : ℓ ∣ d_inv * k - 1 := by
      have hsub0 : (((d_inv * k - 1 : ℕ) : ZMod ℓ)) = 0 := by
        rw [Nat.cast_sub hd_pos, hmul1, Nat.cast_one, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    obtain ⟨q_div, hq_div⟩ := hdvd_sub
    have hdk_eq : d_inv * k = 1 + ℓ * q_div := by omega
    have hP0 : P = 0 := by
      calc P = 1 • P + q_div • (ℓ • P) := by rw [one_nsmul, hPtors, nsmul_zero, add_zero]
        _ = (1 + ℓ * q_div) • P := by rw [← mul_nsmul', add_nsmul, mul_comm ℓ q_div]
        _ = (d_inv * k) • P := by rw [← hdk_eq]
        _ = d_inv • (k • P) := mul_nsmul' P d_inv k
        _ = 0 := by rw [h0, nsmul_zero]
    exact hPne0 hP0
  let ι_E : (Affine.baseChange E.toAffine qbar).Point →+ E_p₀.toAffine.Point :=
    (ringHomPointMap E_qb ι₀).comp (affineCurveEqPointEquiv heq_E).toAddMonoidHom
  have hι_E_inj : Function.Injective ι_E :=
    (ringHomPointMap_injective E_qb ι₀).comp (affineCurveEqPointEquiv heq_E).injective
  have hex_coords : ∀ k : K_nz,
      ∃ (x y : qbar) (hns : (Affine.baseChange E.toAffine qbar).Nonsingular x y),
        (k.1 • P) = Point.some x y hns ∧ ‖ι₀ x‖ ≤ 1 ∧ ‖ι₀ y‖ ≤ 1 := by
    intro k
    have hkne0 : k.1 • P ≠ 0 := hkP_ne0 k.1 k.2
    have hktors : ℓ • (k.1 • P) = 0 := by rw [smul_comm, hPtors, nsmul_zero]
    cases hQ : (k.1 • P) with
    | zero => exact (hkne0 hQ).elim
    | some x y hns =>
      have hR_tors : ℓ • (ι_E (Point.some x y hns)) = 0 := by
        rw [← map_nsmul, ← hQ, hktors, map_zero]
      have hx_le1 : ‖ι₀ x‖ ≤ 1 := by
        by_contra! hx_gt1
        have hmem : ι_E (Point.some x y hns) ∈ formalDiskSubgroup E_p₀ hEp₀_int := hx_gt1
        have h0 := formalDiskSubgroup_torsion_trivial hEp₀_int hℓ_unit hmem hR_tors
        exact hkne0 (hQ.trans (hι_E_inj (h0.trans (map_zero ι_E).symm)))
      have hy_le1 : ‖ι₀ y‖ ≤ 1 := by
        have hns_p : E_p₀.toAffine.Nonsingular (ι₀ x) (ι₀ y) :=
          (E_qb.toAffine.map_nonsingular ι₀.injective x y).mpr (heq_E ▸ hns)
        have heq_p := (E_p₀.toAffine.equation_iff (ι₀ x) (ι₀ y)).mp hns_p.1
        have hy2_eq : (ι₀ y) ^ 2 = (ι₀ x) ^ 3 + ι₀ (A : qbar) * (ι₀ x) + ι₀ (B : qbar) := by
          simpa [E_p₀, E_qb, shortWeierstrassCurve] using heq_p
        have hy2_le1 : ‖ι₀ y‖ ^ 2 ≤ 1 := by
          rw [← norm_pow, hy2_eq]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
            ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
          · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx_le1
          · rw [norm_mul, map_intCast]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (IsUltrametricDist.norm_intCast_le_one _ A)).trans hx_le1
          · rw [map_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ B
        by_contra! hy_gt1
        have : 1 < ‖ι₀ y‖ ^ 2 := one_lt_pow₀ hy_gt1 (by omega)
        linarith
      exact ⟨x, y, hns, rfl, hx_le1, hy_le1⟩
  choose xFn yFn hnsFn hPtFn hxFn_le1 hyFn_le1 using hex_coords
  let resPt (k : K_nz) : res (Qpbar p₀) × res (Qpbar p₀) :=
    (IsLocalRing.residue (integers (Qpbar p₀)) ⟨ι₀ (xFn k), hxFn_le1 k⟩,
     IsLocalRing.residue (integers (Qpbar p₀)) ⟨ι₀ (yFn k), hyFn_le1 k⟩)
  have hresPt_inj : Function.Injective resPt := by
    intro k₁ k₂ hres_eq
    have hx_res := (Prod.mk.inj hres_eq).1
    have hy_res := (Prod.mk.inj hres_eq).2
    have hdx : ‖ι₀ (xFn k₁) - ι₀ (xFn k₂)‖ < 1 :=
      (residue_eq_iff_norm (x := ⟨ι₀ (xFn k₁), hxFn_le1 k₁⟩)
        (y := ⟨ι₀ (xFn k₂), hxFn_le1 k₂⟩)).mp hx_res
    have hdy : ‖ι₀ (yFn k₁) - ι₀ (yFn k₂)‖ < 1 :=
      (residue_eq_iff_norm (x := ⟨ι₀ (yFn k₁), hyFn_le1 k₁⟩)
        (y := ⟨ι₀ (yFn k₂), hyFn_le1 k₂⟩)).mp hy_res
    have hsub_disk : ι_E (k₁.1 • P) - ι_E (k₂.1 • P) ∈ formalDiskSubgroup E_p₀ hEp₀_int := by
      rw [hPtFn k₁, hPtFn k₂]
      exact sub_mem_formalDiskSubgroup_of_good_reduction hEp₀_int hEp₀_Δ _ _
        (hxFn_le1 k₁) (hxFn_le1 k₂) hdx hdy
    have hsub_tors : ℓ • (ι_E (k₁.1 • P) - ι_E (k₂.1 • P)) = 0 := by
      rw [nsmul_sub, ← map_nsmul, ← map_nsmul, smul_comm ℓ k₁.1, smul_comm ℓ k₂.1,
        hPtors, nsmul_zero, nsmul_zero, map_zero, sub_self]
    have hsub0 := formalDiskSubgroup_torsion_trivial hEp₀_int hℓ_unit hsub_disk hsub_tors
    have hk_eq_P : k₁.1 • P = k₂.1 • P := hι_E_inj (sub_eq_zero.mp hsub0)
    by_contra hkne
    have hk1_bounds := Finset.mem_Ico.mp k₁.2
    have hk2_bounds := Finset.mem_Ico.mp k₂.2
    have hval_ne : k₁.1 ≠ k₂.1 := fun hv ↦ hkne (Subtype.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hdiff_mem : k₂.1 - k₁.1 ∈ K_nz := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hdiff_P : (k₂.1 - k₁.1) • P = 0 := by
        have hadd : (k₂.1 - k₁.1 + k₁.1) • P = k₁.1 • P := by
          rw [Nat.sub_add_cancel hlt.le, hk_eq_P]
        rw [add_nsmul] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact hkP_ne0 (k₂.1 - k₁.1) hdiff_mem hdiff_P
    · have hdiff_mem : k₁.1 - k₂.1 ∈ K_nz := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hdiff_P : (k₁.1 - k₂.1) • P = 0 := by
        have hadd : (k₁.1 - k₂.1 + k₂.1) • P = k₂.1 • P := by
          rw [Nat.sub_add_cancel hgt.le, hk_eq_P]
        rw [add_nsmul] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact hkP_ne0 (k₁.1 - k₂.1) hdiff_mem hdiff_P
  let q_M : ℕ := p₀ ^ M_exp
  have hqM_gt1 : 1 < q_M := one_lt_pow₀ (by omega : 1 < p₀) hM_pos.ne'
  have hgM : IsGeoFrob (g_frob ^ M_exp) q_M := hg_frob.pow M_exp
  let P_frob : Polynomial (res (Qpbar p₀)) := Polynomial.X ^ q_M - Polynomial.X
  have hPfrob_ne0 : P_frob ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (res (Qpbar p₀)) ↦ f.coeff q_M) h0
    have h1_ne : (1 : ℕ) ≠ q_M := by omega
    simp [P_frob, Polynomial.coeff_X_pow, Polynomial.coeff_X, h1_ne] at hc
  have hPfrob_deg : P_frob.natDegree ≤ q_M := by
    dsimp [P_frob]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_X]; omega
  let S_x : Finset (res (Qpbar p₀)) := P_frob.roots.toFinset
  have hSx_card : S_x.card ≤ q_M :=
    (Multiset.toFinset_card_le P_frob.roots).trans
      ((Polynomial.card_roots' P_frob).trans hPfrob_deg)
  let A_res : res (Qpbar p₀) :=
    IsLocalRing.residue (integers (Qpbar p₀)) ⟨(A : Qpbar p₀),
      IsUltrametricDist.norm_intCast_le_one _ A⟩
  let B_res : res (Qpbar p₀) :=
    IsLocalRing.residue (integers (Qpbar p₀)) ⟨(B : Qpbar p₀),
      IsUltrametricDist.norm_intCast_le_one _ B⟩
  let Q_y (xr : res (Qpbar p₀)) : Polynomial (res (Qpbar p₀)) :=
    Polynomial.X ^ 2 - Polynomial.C (xr ^ 3 + A_res * xr + B_res)
  have hQy_ne0 : ∀ xr, Q_y xr ≠ 0 := by
    intro xr h0
    have hc := congrArg (fun f : Polynomial (res (Qpbar p₀)) ↦ f.coeff 2) h0
    dsimp [Q_y] at hc
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc
    simp at hc
  have hQy_deg : ∀ xr, (Q_y xr).natDegree ≤ 2 := by
    intro xr
    dsimp [Q_y]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_C]; omega
  let S_xy : Finset (res (Qpbar p₀) × res (Qpbar p₀)) :=
    S_x.biUnion (fun xr ↦ ((Q_y xr).roots.toFinset).image (fun yr ↦ (xr, yr)))
  have hSxy_card : S_xy.card ≤ 2 * q_M := by
    calc S_xy.card
        ≤ ∑ xr ∈ S_x, (((Q_y xr).roots.toFinset).image (fun yr ↦ (xr, yr))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _xr ∈ S_x, 2 := by
          refine Finset.sum_le_sum fun xr _ ↦ ?_
          exact Finset.card_image_le.trans
            ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' (Q_y xr)).trans (hQy_deg xr)))
      _ = S_x.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * q_M := by linarith
  have himg_sub : (Finset.univ : Finset K_nz).image resPt ⊆ S_xy := by
    intro pair hpair
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpair
    dsimp [S_xy]
    rw [Finset.mem_biUnion]
    refine ⟨(resPt k).1, ?_, ?_⟩
    · have hfix_k : Point.map σ_M.toAlgHom (k.1 • P) = k.1 • P := by
        rw [map_nsmul, hfixP]
      rw [hPtFn k, Point.map_some, Point.some.injEq] at hfix_k
      have hσ_x : σ_M (xFn k) = xFn k := hfix_k.1
      have hx_fix_qp : ((g_frob ^ M_exp)⁻¹) (ι₀ (xFn k)) = ι₀ (xFn k) := by
        rw [← resQ_apply, show resQ ι₀ ((g_frob ^ M_exp)⁻¹) = σ_M from rfl, hσ_x]
      have hx_fwd_qp : (g_frob ^ M_exp) (ι₀ (xFn k)) = ι₀ (xFn k) := by
        have h := congrArg (g_frob ^ M_exp) hx_fix_qp
        simpa using h.symm
      have hnorm_frob : ‖(ι₀ (xFn k)) ^ q_M - ι₀ (xFn k)‖ < 1 := by
        have h := hgM (ι₀ (xFn k)) (hxFn_le1 k)
        rwa [hx_fwd_qp] at h
      have hpow_res : (resPt k).1 ^ q_M = (resPt k).1 := by
        dsimp [resPt]
        rw [← map_pow]
        exact (residue_eq_iff_norm
          (x := ⟨ι₀ (xFn k), hxFn_le1 k⟩ ^ q_M)
          (y := ⟨ι₀ (xFn k), hxFn_le1 k⟩)).mpr hnorm_frob
      dsimp [S_x]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPfrob_ne0]
      simp [Polynomial.IsRoot, P_frob, hpow_res]
    · rw [Finset.mem_image]
      refine ⟨(resPt k).2, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQy_ne0 _)]
      have hns_qb : E_qb.toAffine.Nonsingular (xFn k) (yFn k) := heq_E ▸ hnsFn k
      have heq_qb := (E_qb.toAffine.equation_iff (xFn k) (yFn k)).mp hns_qb.1
      have hy2_qb : (yFn k) ^ 2 = (xFn k) ^ 3 + (A : qbar) * (xFn k) + (B : qbar) := by
        simpa [E_qb, shortWeierstrassCurve] using heq_qb
      have hy2_int : (⟨ι₀ (yFn k), hyFn_le1 k⟩ : integers (Qpbar p₀)) ^ 2 =
          (⟨ι₀ (xFn k), hxFn_le1 k⟩ : integers (Qpbar p₀)) ^ 3 +
          ⟨(A : Qpbar p₀), IsUltrametricDist.norm_intCast_le_one _ A⟩ *
            ⟨ι₀ (xFn k), hxFn_le1 k⟩ +
          ⟨(B : Qpbar p₀), IsUltrametricDist.norm_intCast_le_one _ B⟩ := by
        apply Subtype.ext
        change ι₀ (yFn k) ^ 2 = ι₀ (xFn k) ^ 3 + (A : Qpbar p₀) * ι₀ (xFn k) + (B : Qpbar p₀)
        simpa only [map_pow, map_add, map_mul, map_intCast] using congrArg ι₀ hy2_qb
      have hy2_res := congrArg (IsLocalRing.residue (integers (Qpbar p₀))) hy2_int
      simp only [map_pow, map_add, map_mul] at hy2_res
      simp [Polynomial.IsRoot, Q_y, resPt, A_res, B_res, hy2_res]
  have hcard_le : ℓ - 1 ≤ 2 * q_M := by
    have h1 : (Finset.univ : Finset K_nz).card = ℓ - 1 := by
      rw [Finset.card_univ, Fintype.card_coe, hK_card]
    rw [← h1, ← Finset.card_image_of_injective _ hresPt_inj]
    exact (Finset.card_le_card himg_sub).trans hSxy_card
  dsimp [q_M] at hcard_le
  omega

/-- Every upper- or lower-triangular `2 × 2` matrix over a field `F` having `1` at `(1, 1)` admits
a nonzero vector `w : Fin 2 → F` (`w ≠ 0`) with `M.mulVec w = w`. -/
private lemma exists_fixed_vec_of_triangular_diag_one {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F)
    (htri : (M 1 0 = 0 ∧ M 1 1 = 1) ∨ (M 0 1 = 0 ∧ M 1 1 = 1)) :
    ∃ w : Fin 2 → F, w ≠ 0 ∧ M.mulVec w = w := by
  rcases htri with ⟨h10, h11⟩ | ⟨h01, h11⟩
  · by_cases h00 : M 0 0 = 1
    · refine ⟨![1, 0], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
    · have h1m_ne : (1 : F) - M 0 0 ≠ 0 := fun h0 ↦ h00 (sub_eq_zero.mp h0).symm
      let a : F := M 0 1 * (1 - M 0 0)⁻¹
      refine ⟨![a, 1], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
      ext i; fin_cases i
      · dsimp [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        dsimp [a]
        have hsum : M 0 0 * (1 - M 0 0)⁻¹ + 1 = (1 - M 0 0)⁻¹ := by
          apply mul_right_cancel₀ h1m_ne
          rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h1m_ne, mul_one]
          ring
        calc M 0 0 * (M 0 1 * (1 - M 0 0)⁻¹) + M 0 1
            = M 0 1 * (M 0 0 * (1 - M 0 0)⁻¹ + 1) := by ring
          _ = M 0 1 * (1 - M 0 0)⁻¹ := by rw [hsum]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11]
  · refine ⟨![0, 1], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01, h11]

/-- Kernel of `galoisTorsionRep Ψ₀` is an open subgroup of `GQ` (`Krull` topology). -/
private lemma isOpen_ker_galoisTorsionRep
    {A B : ℤ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ₀ : (Fin 2 → ZMod ℓ) ≃+
      torsionAddSubgroup
        (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar) ℓ) :
    IsOpen ((galoisTorsionRep Ψ₀).ker : Set GQ) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let ptCoords : (Affine.baseChange E.toAffine qbar).Point → Finset qbar
    | 0 => ∅
    | Point.some x y _ => {x, y}
  let S_tors : Finset qbar :=
    ptCoords (Ψ₀ ![(1 : ZMod ℓ), 0]).1 ∪ ptCoords (Ψ₀ ![0, (1 : ZMod ℓ)]).1
  obtain ⟨F_t, hFt_nf, hFt_fix⟩ := exists_numberField_fixing_finset S_tors
  refine Subgroup.isOpen_mono (H₁ := GK F_t) ?_ (isOpen_GK F_t)
  intro σ hσ
  have hfix_pt : ∀ (P : (Affine.baseChange E.toAffine qbar).Point),
      ptCoords P ⊆ S_tors → Point.map (W' := E.toAffine) σ.toAlgHom P = P := by
    intro P hsub
    cases P with
    | zero => exact Point.map_zero _
    | some x y hns =>
      rw [Point.map_some, Point.some.injEq]
      exact ⟨hFt_fix x (hsub (by simp [ptCoords])) σ hσ,
        hFt_fix y (hsub (by simp [ptCoords])) σ hσ⟩
  have he0 : Point.map (W' := E.toAffine) σ.toAlgHom (Ψ₀ ![(1 : ZMod ℓ), 0]).1 =
      (Ψ₀ ![(1 : ZMod ℓ), 0]).1 := hfix_pt _ Finset.subset_union_left
  have he1 : Point.map (W' := E.toAffine) σ.toAlgHom (Ψ₀ ![0, (1 : ZMod ℓ)]).1 =
      (Ψ₀ ![0, (1 : ZMod ℓ)]).1 := hfix_pt _ Finset.subset_union_right
  change galoisTorsionRep Ψ₀ σ = 1
  apply Units.ext; ext i b
  fin_cases b
  · have h0_eq : (Pi.single (M := fun _ : Fin 2 ↦ ZMod ℓ) 0 (1 : ZMod ℓ)) = ![1, 0] := by
      ext j; fin_cases j <;> rfl
    have hmv := (galoisTorsionRep_mulVec_iff Ψ₀ σ (Pi.single 0 1) (Pi.single 0 1)).mpr
      (by rwa [h0_eq])
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congrFun hmv i
  · have h1_eq : (Pi.single (M := fun _ : Fin 2 ↦ ZMod ℓ) 1 (1 : ZMod ℓ)) = ![0, 1] := by
      ext j; fin_cases j <;> rfl
    have hmv := (galoisTorsionRep_mulVec_iff Ψ₀ σ (Pi.single 1 1) (Pi.single 1 1)).mpr
      (by rwa [h1_eq])
    simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congrFun hmv i

/-- **Unified Arithmetic Triple Across Branches I, IIa, and IIb**:
For **every** integral short Weierstrass elliptic curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`[(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]`) and every prime cutoff `L_cut : ℕ`, there
exist a prime `ℓ ≥ max 5 L_cut` (`[Fact ℓ.Prime]`, `[NeZero ℓ]`), a good-reduction witness
`¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2`, and a compatible `ℓ^{n+1}`-torsion tower `(Ψ, hcompat)`
producing full `Mat₂(𝔽_ℓ)` Galois span, `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`, and an infinite-order
hyperbolic pro-`ℓ` element `σ_hyp ∈ GK K_gauss`. -/
private theorem exists_unified_span_neg_hyperbolic
    (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (L_cut : ℕ) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : NeZero ℓ),
      5 ≤ ℓ ∧ L_cut ≤ ℓ ∧ ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
      ∃ (Ψ : ∀ n : ℕ,
          (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
            torsionAddSubgroup
              (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
              (ellLvl ℓ n))
        (hcompat : ∀ (σ : GQ) (n : ℕ),
          (galoisTorsionRep (Ψ (n + 1)) σ).val.map
            (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
          (galoisTorsionRep (Ψ n) σ).val),
        (∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
          ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
            M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ 0) σ).val) ∧
        (∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ 0) σ_neg).val = -1) ∧
        (∃ σ_hyp ∈ GK K_gauss,
          (galoisTorsionRep (Ψ 0) σ_hyp).val = 1 ∧
          (padicTorsionMat Ψ hcompat σ_hyp).det = 1 ∧
          (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ 2 ∧
          (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ -2) := by
  classical
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D_nat : ℕ := (4 * A ^ 3 + 27 * B ^ 2).natAbs
  have hD_nat_pos : 0 < D_nat := Int.natAbs_pos.mpr hΔ_AB
  have hgood_of_gt : ∀ q : ℕ, D_nat < q → ¬ (q : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 := by
    intro q hgt hdvd
    have hnat : q ∣ D_nat := Int.ofNat_dvd_left.mp hdvd
    have hle : q ≤ D_nat := Nat.le_of_dvd hD_nat_pos hnat
    omega
  by_cases h_mult : ∃ (p : ℕ) (_ : Fact p.Prime),
      1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖
  · -- Branch I: Non-integral `j`-invariant (`1 < ‖j(E)‖_p`, multiplicative or potentially multiplicative reduction at `p`).
    obtain ⟨p, hp_fact, hE_mult⟩ := h_mult
    obtain ⟨ι_p⟩ := (inferInstance : Nonempty (qbar →+* Qpbar p))
    obtain ⟨L₀, hL₀_open⟩ := multiplicative_sl2_open_image E p hE_mult ι_p
    obtain ⟨ℓ, hℓ_ge, hℓp⟩ :=
      Nat.exists_infinite_primes (max (max 5 L_cut) (max L₀ (D_nat + 1)))
    have hℓ5 : 5 ≤ ℓ := ((le_max_left 5 L_cut).trans (le_max_left _ _)).trans hℓ_ge
    have hℓ_cut : L_cut ≤ ℓ := ((le_max_right 5 L_cut).trans (le_max_left _ _)).trans hℓ_ge
    have hℓ_L₀ : L₀ ≤ ℓ := ((le_max_left L₀ _).trans (le_max_right _ _)).trans hℓ_ge
    have hℓ_D : D_nat < ℓ :=
      Nat.lt_of_succ_le (((le_max_right L₀ _).trans (le_max_right _ _)).trans hℓ_ge)
    have hℓ_good : ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 := hgood_of_gt ℓ hℓ_D
    let _ : Fact ℓ.Prime := ⟨hℓp⟩
    let _ : NeZero ℓ := ⟨hℓp.ne_zero⟩
    obtain ⟨ι_ℓ⟩ := (inferInstance : Nonempty (qbar →+* Qpbar ℓ))
    by_cases hord : HasNonFormalEllTorsion A B ℓ ι_ℓ
    · obtain ⟨Ψ_p, hΨ_p_solv⟩ := hL₀_open ℓ hℓ_L₀
      have hΨ_p_sl2 : ∀ s : SL(2, ZMod ℓ), ∃ σ ∈ GK K_gauss, galoisTorsionRep Ψ_p σ = sl2ToGL s :=
        hΨ_p_solv 1 (GK K_gauss) derivedSeries_one_le_GK_gauss
      obtain ⟨Ψ_ord, hcompat, _, hdiag, hinertia⟩ :=
        ordinary_adic_tower_and_diag A B ℓ hℓ5 hℓ_good ι_ℓ hord
      let e_chg : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ) := Ψ_p.trans (Ψ_ord 0).symm
      let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) := addEquivToGL e_chg
      have hconj_rep : ∀ σ : GQ,
          (galoisTorsionRep (Ψ_ord 0) σ).val =
            C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val := by
        intro σ; ext a b
        have hmv1 : (galoisTorsionRep (Ψ_ord 0) σ).val.mulVec (Pi.single b 1) =
            (C_gl.val * (galoisTorsionRep Ψ_p σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
            addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
          rw [hC_inv]
          set w₀ := e_chg.symm (Pi.single b 1)
          have hΨp_w₀ : (Ψ_p w₀).1 = (Ψ_ord 0 (Pi.single b 1)).1 := by
            dsimp [w₀, e_chg]; rw [Ψ_p.apply_symm_apply]
          set w₁ := (galoisTorsionRep Ψ_p σ).val.mulVec w₀
          have hw₁ : Point.map σ.toAlgHom (Ψ_p w₀).1 = (Ψ_p w₁).1 :=
            (galoisTorsionRep_mulVec_iff Ψ_p σ w₀ w₁).mp rfl
          have hC_w₁ : C_gl.val.mulVec w₁ = (Ψ_ord 0).symm (Ψ_p w₁) :=
            addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
          rw [hC_w₁]
          apply (galoisTorsionRep_mulVec_iff (Ψ_ord 0) σ (Pi.single b 1) _).mpr
          rw [(Ψ_ord 0).apply_symm_apply]
          change Point.map σ.toAlgHom (Ψ_ord 0 (Pi.single b 1)).1 = (Ψ_p w₁).1
          rwa [← hΨp_w₀]
        simpa [Matrix.mulVec_single_one] using congrFun hmv1 a
      have hsl2_ord : ∀ s : SL(2, ZMod ℓ),
          ∃ σ : GQ, (galoisTorsionRep (Ψ_ord 0) σ).val = s.1 := by
        intro s
        let s' : SL(2, ZMod ℓ) :=
          ⟨(C_gl⁻¹).val * s.1 * C_gl.val, by
            rw [Matrix.det_mul, Matrix.det_mul, s.2, mul_one, ← Matrix.det_mul,
              ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]⟩
        obtain ⟨σ, _, hσ_rep⟩ := hΨ_p_sl2 s'
        refine ⟨σ, ?_⟩
        rw [hconj_rep σ, hσ_rep]
        change C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val = s.1
        have hCC : C_gl.val * (C_gl⁻¹).val = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc C_gl.val * ((C_gl⁻¹).val * s.1 * C_gl.val) * (C_gl⁻¹).val
            = (C_gl.val * (C_gl⁻¹).val) * s.1 * (C_gl.val * (C_gl⁻¹).val) := by
                simp only [Matrix.mul_assoc]
          _ = s.1 := by rw [hCC, Matrix.one_mul, Matrix.mul_one]
      have hirr10 : ∃ σ₁ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₁).val 1 0 ≠ 0 := by
        let s10 : SL(2, ZMod ℓ) := ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two]; simp⟩
        obtain ⟨σ₁, hσ₁⟩ := hsl2_ord s10
        exact ⟨σ₁, by rw [hσ₁]; exact one_ne_zero⟩
      have hirr01 : ∃ σ₂ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₂).val 0 1 ≠ 0 := by
        let s01 : SL(2, ZMod ℓ) := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
        obtain ⟨σ₂, hσ₂⟩ := hsl2_ord s01
        exact ⟨σ₂, by rw [hσ₂]; exact one_ne_zero⟩
      exact ⟨ℓ, ‹_›, ‹_›, hℓ5, hℓ_cut, hℓ_good, Ψ_ord, hcompat,
        irreducible_ordinary_criterion hℓ5 ι_ℓ Ψ_ord hcompat hdiag hinertia hirr10 hirr01⟩
    · obtain ⟨⟨Ψ, hstep, hcompat⟩, _⟩ := exists_compatible_torsion_tower_and_det_ellLvl A B ℓ
      exact ⟨ℓ, ‹_›, ‹_›, hℓ5, hℓ_cut, hℓ_good, Ψ, hcompat,
        supersingular_inertia_and_matrix_span A B ℓ hℓ5 hℓ_good ι_ℓ hord Ψ hstep hcompat⟩
  · have hj_all_le1 : ∀ (p : ℕ) [Fact p.Prime],
        ‖(E.map (algebraMap ℚ ℚ_[p])).j‖ ≤ 1 := by
      intro p hp
      by_contra! hgt1
      exact h_mult ⟨p, hp, hgt1⟩
    by_cases h_inf_ss : ∃ (ℓ : ℕ) (hℓp : ℓ.Prime),
        letI : Fact ℓ.Prime := ⟨hℓp⟩
        5 ≤ ℓ ∧ L_cut ≤ ℓ ∧ ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
        ∃ ι : qbar →+* Qpbar ℓ, ¬ HasNonFormalEllTorsion A B ℓ ι
    · -- Branch IIa: Good supersingular prime `ℓ ≥ max 5 L_cut` (covers all CM curves over `ℚ`).
      obtain ⟨ℓ, hℓp, hℓ5, hℓ_cut, hℓ_good, ι_ℓ, hss⟩ := h_inf_ss
      let _ : Fact ℓ.Prime := ⟨hℓp⟩
      let _ : NeZero ℓ := ⟨hℓp.ne_zero⟩
      obtain ⟨⟨Ψ, hstep, hcompat⟩, _⟩ := exists_compatible_torsion_tower_and_det_ellLvl A B ℓ
      exact ⟨ℓ, ‹_›, ‹_›, hℓ5, hℓ_cut, hℓ_good, Ψ, hcompat,
        supersingular_inertia_and_matrix_span A B ℓ hℓ5 hℓ_good ι_ℓ hss Ψ hstep hcompat⟩
    · -- Branch IIb: Every good prime `ℓ ≥ max 5 L_cut` is ordinary at every embedding `ι`.
      let B_bad : ℕ := (6 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
      have hB_bad_ne0 : B_bad ≠ 0 :=
        Int.natAbs_ne_zero.mpr (mul_ne_zero (by norm_num) hΔ_AB)
      have hex_bad_model : ∀ q : B_bad.primeFactors,
          letI : Fact q.1.Prime := ⟨(Nat.mem_primeFactors.mp q.2).1⟩
          ∃ (W_good : WeierstrassCurve qbar) (C_good : VariableChange qbar),
            C_good • W_good = shortWeierstrassCurve (A : qbar) (B : qbar) ∧
            ∀ ι : qbar →+* Qpbar q.1,
              IsIntegralWeierstrass (W_good.map ι) ∧ ‖(W_good.map ι).Δ‖ = 1 := by
        intro q
        let _ : Fact q.1.Prime := ⟨(Nat.mem_primeFactors.mp q.2).1⟩
        exact exists_potential_good_model_all_embeddings A B hΔ_AB q.1 (hj_all_le1 q.1)
      choose W_bad C_bad hC_bad hWC_bad_int using hex_bad_model
      let coordsOf (q : B_bad.primeFactors) : Finset qbar :=
        {(W_bad q).a₁, (W_bad q).a₂, (W_bad q).a₃, (W_bad q).a₄, (W_bad q).a₆,
         ((C_bad q).u : qbar), (C_bad q).r, (C_bad q).s, (C_bad q).t}
      let S_coords : Finset qbar := Finset.univ.biUnion coordsOf
      obtain ⟨F, hF_nf, hF_fix⟩ := exists_numberField_fixing_finset S_coords
      let N_core : ℕ := (GK F).normalCore.index
      have hN_core_pos : 0 < N_core :=
        Nat.pos_of_ne_zero (Subgroup.finiteIndex_normalCore (H := GK F)).index_ne_zero
      let hF_cls : ℕ := NumberField.classNumber F
      have hhF_cls_pos : 0 < hF_cls := by
        dsimp [hF_cls, NumberField.classNumber]; exact Fintype.card_pos
      let M_exp : ℕ := N_core * (2 * hF_cls)
      have hM_exp_pos : 0 < M_exp := mul_pos hN_core_pos (by omega)
      obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes (max 5 (D_nat + 1))
      have hp₀5 : 5 ≤ p₀ := (le_max_left 5 _).trans hp₀_ge
      have hp₀_good : ¬ (p₀ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 :=
        hgood_of_gt p₀ (Nat.lt_of_succ_le ((le_max_right 5 _).trans hp₀_ge))
      let _ : Fact p₀.Prime := ⟨hp₀_prime⟩
      obtain ⟨ι₀⟩ := (inferInstance : Nonempty (qbar →+* Qpbar p₀))
      obtain ⟨g_frob, hg_frob⟩ := exists_geoFrob (p := p₀)
      let σ_frob : GQ := resQ ι₀ (g_frob⁻¹)
      have hσ_frob_pow : σ_frob ^ M_exp = resQ ι₀ ((g_frob ^ M_exp)⁻¹) := by
        dsimp [σ_frob]; rw [← map_pow, inv_pow]
      have hσ_N_mem_GK : σ_frob ^ N_core ∈ GK F :=
        (GK F).normalCore_le ((GK F).normalCore.pow_index_mem σ_frob)
      obtain ⟨ℓ, hℓ_ge, hℓp⟩ :=
        Nat.exists_infinite_primes (max (max 5 L_cut) (max (D_nat + 1) (2 * p₀ ^ M_exp + 2)))
      have hℓ5 : 5 ≤ ℓ := ((le_max_left 5 L_cut).trans (le_max_left _ _)).trans hℓ_ge
      have hℓ_cut : L_cut ≤ ℓ := ((le_max_right 5 L_cut).trans (le_max_left _ _)).trans hℓ_ge
      have hℓ_good : ¬ (ℓ : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 :=
        hgood_of_gt ℓ (Nat.lt_of_succ_le
          (((le_max_left (D_nat + 1) _).trans (le_max_right _ _)).trans hℓ_ge))
      have hℓ_gt_frob : 2 * p₀ ^ M_exp + 1 < ℓ := by
        have := ((le_max_right (D_nat + 1) _).trans (le_max_right _ _)).trans hℓ_ge
        omega
      let _ : Fact ℓ.Prime := ⟨hℓp⟩
      let _ : NeZero ℓ := ⟨hℓp.ne_zero⟩
      obtain ⟨ι_ℓ⟩ := (inferInstance : Nonempty (qbar →+* Qpbar ℓ))
      have hord_ℓ : HasNonFormalEllTorsion A B ℓ ι_ℓ := by
        by_contra hss
        exact h_inf_ss ⟨ℓ, hℓp, hℓ5, hℓ_cut, hℓ_good, ι_ℓ, hss⟩
      obtain ⟨Ψ_ord, hcompat, _, hdiag, hinertia⟩ :=
        ordinary_adic_tower_and_diag A B ℓ hℓ5 hℓ_good ι_ℓ hord_ℓ
      obtain ⟨φ_emb, hφ_inj⟩ := exists_inj_monoidHom_zmod_units_qbar ℓ
      have hdet0 := (exists_compatible_torsion_tower_and_det_ellLvl A B ℓ).2 0 (Ψ_ord 0)
      have hker_rep_open : IsOpen ((galoisTorsionRep (Ψ_ord 0)).ker : Set GQ) :=
        isOpen_ker_galoisTorsionRep (Ψ_ord 0)
      have hker_cyc_open : IsOpen ((modCyc ℓ).ker : Set GQ) :=
        isOpen_discrete ({1} : Set (ZMod ℓ)ˣ) |>.preimage (continuous_modCyc ℓ)
      have hinertia_away_trivial : ∀ (p : ℕ) [Fact p.Prime] (hne : p ≠ ℓ)
          (ι : qbar →+* Qpbar p) (g : localGal F ι),
          (g : GQp p) ∈ inertia p →
          galoisTorsionRep (Ψ_ord 0) (resQ ι (g : GQp p)) = 1 := by
        intro p hp_f hne ι g hg_in
        have hpp : p.Prime := hp_f.out
        have hnot_p_dvd_ℓ : ¬ p ∣ ℓ := fun hd ↦
          hne ((Nat.prime_dvd_prime_iff_eq hpp hℓp).mp hd)
        have hσ_GKF : resQ ι (g : GQp p) ∈ GK F := (resK F ι g).2
        have hfix_pt : ∀ P ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
            Point.map (resQ ι (g : GQp p)).toAlgHom P = P := by
          intro P hPt
          by_cases hp_bad : p ∈ B_bad.primeFactors
          · let q_idx : B_bad.primeFactors := ⟨p, hp_bad⟩
            have hsub : coordsOf q_idx ⊆ S_coords :=
              Finset.subset_biUnion_of_mem coordsOf (Finset.mem_univ q_idx)
            have hfix_c : ∀ z ∈ coordsOf q_idx, resQ ι (g : GQp p) z = z :=
              fun z hz ↦ hF_fix z (hsub hz) _ hσ_GKF
            exact good_model_inertia_fixes_coprime_torsion ι (hC_bad q_idx)
              (hWC_bad_int q_idx ι).1 (hWC_bad_int q_idx ι).2 hg_in
              ⟨hfix_c _ (by simp [coordsOf]), hfix_c _ (by simp [coordsOf]),
               hfix_c _ (by simp [coordsOf]), hfix_c _ (by simp [coordsOf]),
               hfix_c _ (by simp [coordsOf])⟩
              ⟨hfix_c _ (by simp [coordsOf]), hfix_c _ (by simp [coordsOf]),
               hfix_c _ (by simp [coordsOf]), hfix_c _ (by simp [coordsOf])⟩
              hnot_p_dvd_ℓ hPt
          · have hnot_dvd_B : ¬ p ∣ B_bad := fun hd ↦
              hp_bad (Nat.mem_primeFactors.mpr ⟨hpp, hd, hB_bad_ne0⟩)
            have hp_not2 : p ≠ 2 := by
              rintro rfl
              refine hnot_dvd_B ⟨3 * D_nat, ?_⟩
              dsimp [B_bad, D_nat]; rw [Int.natAbs_mul]; norm_num; ring
            have hp_not_disc : ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 := by
              intro hd
              refine hnot_dvd_B (dvd_trans (Int.ofNat_dvd_left.mp hd) ?_)
              dsimp [B_bad]; rw [Int.natAbs_mul]; exact dvd_mul_left _ _
            let W_triv := shortWeierstrassCurve (A : qbar) (B : qbar)
            have hW_triv_int : IsIntegralWeierstrass (W_triv.map ι) := by
              refine ⟨by simp [W_triv, shortWeierstrassCurve],
                by simp [W_triv, shortWeierstrassCurve],
                by simp [W_triv, shortWeierstrassCurve], ?_, ?_⟩
              · change ‖ι (A : qbar)‖ ≤ 1; rw [map_intCast]
                exact IsUltrametricDist.norm_intCast_le_one _ A
              · change ‖ι (B : qbar)‖ ≤ 1; rw [map_intCast]
                exact IsUltrametricDist.norm_intCast_le_one _ B
            have hW_triv_Δ : ‖(W_triv.map ι).Δ‖ = 1 := by
              have hΔ_eq : (W_triv.map ι).Δ =
                  ((-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℤ) : Qpbar p) := by
                dsimp [W_triv, shortWeierstrassCurve]
                simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
                  WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
                  map_zero, map_intCast, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
                  WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
                push_cast; ring
              rw [hΔ_eq]
              refine norm_intCast_qpbar_one fun hdvd ↦ ?_
              rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h16 | hdisc
              · have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow
                  (show p ∣ 2 ^ 4 by simpa using Int.natCast_dvd_natCast.mp (dvd_neg.mp h16))
                exact hp_not2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hpp.ne_one)
              · exact hp_not_disc hdisc
            exact good_model_inertia_fixes_coprime_torsion ι (one_smul _ W_triv)
              hW_triv_int hW_triv_Δ hg_in
              ⟨by simp [W_triv, shortWeierstrassCurve],
               by simp [W_triv, shortWeierstrassCurve],
               by simp [W_triv, shortWeierstrassCurve],
               by dsimp [W_triv, shortWeierstrassCurve]; exact map_intCast _ A,
               by dsimp [W_triv, shortWeierstrassCurve]; exact map_intCast _ B⟩
              ⟨map_one _, map_zero _, map_zero _, map_zero _⟩
              hnot_p_dvd_ℓ hPt
        apply Units.ext; ext a' b'
        have hv := hfix_pt (Ψ_ord 0 (Pi.single b' 1)).1 (Ψ_ord 0 (Pi.single b' 1)).2
        have hmv := (galoisTorsionRep_mulVec_iff (Ψ_ord 0) (resQ ι (g : GQp p))
          (Pi.single b' 1) (Pi.single b' 1)).mpr hv
        simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using
          congrFun hmv a'
      have hresQ_conj_ℓ : ∀ (ι : qbar →+* Qpbar ℓ) (g : GQp ℓ),
          ∃ τ : GQ, resQ ι g = τ⁻¹ * resQ ι_ℓ g * τ := by
        intro ι g
        obtain ⟨τ, hτ⟩ := exists_gq_comp ι_ℓ ι
        refine ⟨τ, ?_⟩
        refine AlgEquiv.ext fun x ↦ ?_
        apply τ.injective
        apply ι_ℓ.injective
        have h1 : ι_ℓ (τ ((resQ ι g) x)) = g (ι_ℓ (τ x)) := by
          have hc1 : ι_ℓ (τ ((resQ ι g) x)) = ι ((resQ ι g) x) :=
            DFunLike.congr_fun hτ ((resQ ι g) x)
          have hc2 : ι_ℓ (τ x) = ι x := DFunLike.congr_fun hτ x
          rw [hc1, resQ_apply, hc2]
        have h2 : ι_ℓ (τ ((τ⁻¹ * resQ ι_ℓ g * τ) x)) = g (ι_ℓ (τ x)) := by
          change ι_ℓ ((τ * τ⁻¹) ((resQ ι_ℓ g) (τ x))) = g (ι_ℓ (τ x))
          rw [mul_inv_cancel]
          exact resQ_apply ι_ℓ g (τ x)
        exact h1.trans h2.symm
      -- Mod-`ℓ` inertia matrix at `ι_ℓ`:
      have hinertia_mod0 : ∀ g ∈ inertia ℓ,
          (galoisTorsionRep (Ψ_ord 0) (resQ ι_ℓ g)).val 0 0 =
            (modCyc ℓ (resQ ι_ℓ g)).val ∧
          (galoisTorsionRep (Ψ_ord 0) (resQ ι_ℓ g)).val 1 0 = 0 ∧
          (galoisTorsionRep (Ψ_ord 0) (resQ ι_ℓ g)).val 1 1 = 1 := by
        intro g hg
        obtain ⟨b_g, hb_g⟩ := hinertia g hg
        have hmap0 := padicTorsionMat_map_toZModEllLvl Ψ_ord hcompat (resQ ι_ℓ g) 0
        rw [hb_g] at hmap0
        have h00 : toZModEllLvl ℓ 0 (cyc ℓ g).val = (modCyc ℓ (resQ ι_ℓ g)).val := by
          have hdet_eq := hdet0 (resQ ι_ℓ g)
          rw [← hmap0, Matrix.det_fin_two] at hdet_eq
          simpa [Matrix.map_apply] using hdet_eq
        refine ⟨?_, ?_, ?_⟩
        · rw [← hmap0]; simpa [Matrix.map_apply] using h00
        · rw [← hmap0]; simp [Matrix.map_apply]
        · rw [← hmap0]; simp [Matrix.map_apply]
      -- General CFT annihilation of any global character `η : GQ →* (ZMod ℓ)ˣ` with open kernel
      -- trivial on `resQ ι_ℓ '' inertia ℓ` and on `resQ ι '' (localGal F ι ∩ inertia p)` (`p ≠ ℓ`):
      have hcft_global_kill : ∀ (η : GQ →* (ZMod ℓ)ˣ),
          IsOpen (η.ker : Set GQ) →
          (∀ g ∈ inertia ℓ, η (resQ ι_ℓ g) = 1) →
          (∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → ∀ (ι : qbar →+* Qpbar p) (g : localGal F ι),
            (g : GQp p) ∈ inertia p → η (resQ ι (g : GQp p)) = 1) →
          η (σ_frob ^ M_exp) = 1 := by
        intro η hη_open hη_ℓ hη_away
        let χ_F : CFT.GalChar F :=
          { toMonoidHom := (φ_emb.comp η).comp (GK F).subtype
            isOpen_ker := by
              have hpre : (((φ_emb.comp η).comp (GK F).subtype).ker : Set (GK F)) =
                  ((↑) : GK F → GQ) ⁻¹' (η.ker : Set GQ) := by
                ext g
                change φ_emb (η (g : GQ)) = 1 ↔ η (g : GQ) = 1
                rw [← map_one φ_emb, hφ_inj.eq_iff]
              rw [hpre]
              exact hη_open.preimage continuous_subtype_val }
        have hχ_unram : ∀ (p : ℕ) [Fact p.Prime] (ι : qbar →+* Qpbar p)
            (g : localGal F ι), (g : GQp p) ∈ inertia p → χ_F (resK F ι g) = 1 := by
          intro p hp_f ι g hg_in
          change φ_emb (η (resQ ι (g : GQp p))) = 1
          by_cases hpℓ : p = ℓ
          · subst hpℓ
            obtain ⟨τ, hτ_conj⟩ := hresQ_conj_ℓ ι (g : GQp p)
            rw [hτ_conj, map_mul η, map_mul η, map_inv η, hη_ℓ (g : GQp p) hg_in, mul_one,
              inv_mul_cancel, map_one]
          · rw [hη_away p hpℓ ι g hg_in, map_one]
        have hpow_kill := cft_unramified_galChar_pow_two_classNumber F χ_F hχ_unram
        let g_N : GK F := ⟨σ_frob ^ N_core, hσ_N_mem_GK⟩
        have heval := congrArg (fun c : CFT.GalChar F ↦ c g_N) hpow_kill
        simp only [CFT.Char.pow_apply, CFT.Char.one_apply, ← map_pow] at heval
        have hgN_pow : ((g_N ^ (2 * hF_cls) : GK F) : GQ) = σ_frob ^ M_exp := by
          rw [Subgroup.coe_pow]; dsimp [g_N, M_exp]; rw [← pow_mul]
        change φ_emb (η ((g_N ^ (2 * hF_cls) : GK F) : GQ)) = 1 at heval
        rw [hgN_pow, ← map_one φ_emb] at heval
        exact hφ_inj heval
      -- Contradiction from any `w ≠ 0` fixed by `ρ₀(σ_frob ^ M_exp)`:
      have hno_frob_eig1 : ∀ w : Fin 2 → ZMod ℓ, w ≠ 0 →
          (galoisTorsionRep (Ψ_ord 0) (σ_frob ^ M_exp)).val.mulVec w ≠ w := by
        intro w hw_ne hmv_eq
        let P_w := (Ψ_ord 0 w).1
        have hPw_ne0 : P_w ≠ 0 := fun h0 ↦ hw_ne
          ((Ψ_ord 0).injective
            (Subtype.ext (h0.trans (congrArg Subtype.val (map_zero (Ψ_ord 0))).symm)))
        have hPw_tors : ℓ • P_w = 0 := (Ψ_ord 0 w).2
        have hPw_fix : Point.map (σ_frob ^ M_exp).toAlgHom P_w = P_w :=
          (galoisTorsionRep_mulVec_iff (Ψ_ord 0) (σ_frob ^ M_exp) w w).mp hmv_eq
        rw [hσ_frob_pow] at hPw_fix
        exact good_frob_fixed_point_bound A B p₀ hp₀5 hp₀_good ι₀ g_frob hg_frob
          M_exp hM_exp_pos ℓ hℓ_gt_frob hPw_tors hPw_ne0 hPw_fix
      -- Deduce `hirr10`:
      have hirr10 : ∃ σ₁ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₁).val 1 0 ≠ 0 := by
        by_contra! h10_all0
        have h00_mul : ∀ σ τ : GQ,
            (galoisTorsionRep (Ψ_ord 0) (σ * τ)).val 0 0 =
              (galoisTorsionRep (Ψ_ord 0) σ).val 0 0 *
                (galoisTorsionRep (Ψ_ord 0) τ).val 0 0 := by
          intro σ τ
          rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h10_all0 τ,
            mul_zero, add_zero]
        have h00_one : (galoisTorsionRep (Ψ_ord 0) 1).val 0 0 = 1 := by
          rw [map_one, Units.val_one]; rfl
        let χ₀ : GQ →* (ZMod ℓ)ˣ :=
          { toFun := fun σ ↦
              { val := (galoisTorsionRep (Ψ_ord 0) σ).val 0 0
                inv := (galoisTorsionRep (Ψ_ord 0) σ⁻¹).val 0 0
                val_inv := by rw [← h00_mul, mul_inv_cancel, h00_one]
                inv_val := by rw [← h00_mul, inv_mul_cancel, h00_one] }
            map_one' := Units.ext h00_one
            map_mul' := fun σ τ ↦ Units.ext (h00_mul σ τ) }
        let η₀ : GQ →* (ZMod ℓ)ˣ :=
          { toFun := fun σ ↦ χ₀ σ * (modCyc ℓ σ)⁻¹
            map_one' := by rw [map_one, map_one, inv_one, mul_one]
            map_mul' := fun σ τ ↦ by
              rw [map_mul, map_mul, mul_inv]
              exact mul_mul_mul_comm _ _ _ _ }
        have hη₀_open : IsOpen (η₀.ker : Set GQ) := by
          refine Subgroup.isOpen_mono
            (H₁ := (galoisTorsionRep (Ψ_ord 0)).ker ⊓ (modCyc ℓ).ker) ?_
            (hker_rep_open.inter hker_cyc_open)
          rintro σ ⟨h1, h2⟩
          change χ₀ σ * (modCyc ℓ σ)⁻¹ = 1
          have hχ1 : χ₀ σ = 1 := Units.ext (by
            change (galoisTorsionRep (Ψ_ord 0) σ).val 0 0 = 1
            rw [show galoisTorsionRep (Ψ_ord 0) σ = 1 from h1]; rfl)
          have hm1 : modCyc ℓ σ = 1 := h2
          rw [hχ1, hm1, inv_one, mul_one]
        have hη₀_kill := hcft_global_kill η₀ hη₀_open
          (fun g hg ↦ by
            change χ₀ (resQ ι_ℓ g) * (modCyc ℓ (resQ ι_ℓ g))⁻¹ = 1
            have heq : χ₀ (resQ ι_ℓ g) = modCyc ℓ (resQ ι_ℓ g) :=
              Units.ext (hinertia_mod0 g hg).1
            rw [heq, mul_inv_cancel])
          (fun p _ hne ι g hg ↦ by
            change χ₀ (resQ ι (g : GQp p)) * (modCyc ℓ (resQ ι (g : GQp p)))⁻¹ = 1
            have hrep1 := hinertia_away_trivial p hne ι g hg
            have hχ1 : χ₀ (resQ ι (g : GQp p)) = 1 := Units.ext (by
              change (galoisTorsionRep (Ψ_ord 0) (resQ ι (g : GQp p))).val 0 0 = 1
              rw [hrep1]; rfl)
            have hnot_dvd : ¬ p ∣ ℓ := fun hd ↦
              hne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓp).mp hd)
            have hm1 : modCyc ℓ (resQ ι (g : GQp p)) = 1 := modCyc_inertia ι hg hnot_dvd
            rw [hχ1, hm1, inv_one, mul_one])
        have h00_frob : (galoisTorsionRep (Ψ_ord 0) (σ_frob ^ M_exp)).val 0 0 =
            (modCyc ℓ (σ_frob ^ M_exp)).val := by
          have hu : χ₀ (σ_frob ^ M_exp) = modCyc ℓ (σ_frob ^ M_exp) :=
            mul_inv_eq_one.mp hη₀_kill
          exact congrArg Units.val hu
        set A_mat := (galoisTorsionRep (Ψ_ord 0) (σ_frob ^ M_exp)).val
        have hA10 : A_mat 1 0 = 0 := h10_all0 (σ_frob ^ M_exp)
        have hdet_A : A_mat.det = (modCyc ℓ (σ_frob ^ M_exp)).val := hdet0 (σ_frob ^ M_exp)
        rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero, h00_frob] at hdet_A
        have h11_frob : A_mat 1 1 = 1 :=
          mul_left_cancel₀ (modCyc ℓ (σ_frob ^ M_exp)).ne_zero (hdet_A.trans (mul_one _).symm)
        obtain ⟨w, hw_ne, hw_fix⟩ := exists_fixed_vec_of_triangular_diag_one A_mat
          (Or.inl ⟨h10_all0 (σ_frob ^ M_exp), h11_frob⟩)
        exact hno_frob_eig1 w hw_ne hw_fix
      -- Deduce `hirr01`:
      have hirr01 : ∃ σ₂ : GQ, (galoisTorsionRep (Ψ_ord 0) σ₂).val 0 1 ≠ 0 := by
        by_contra! h01_all0
        have h11_mul : ∀ σ τ : GQ,
            (galoisTorsionRep (Ψ_ord 0) (σ * τ)).val 1 1 =
              (galoisTorsionRep (Ψ_ord 0) σ).val 1 1 *
                (galoisTorsionRep (Ψ_ord 0) τ).val 1 1 := by
          intro σ τ
          rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h01_all0 τ,
            mul_zero, zero_add]
        have h11_one : (galoisTorsionRep (Ψ_ord 0) 1).val 1 1 = 1 := by
          rw [map_one, Units.val_one]; rfl
        let χ₁ : GQ →* (ZMod ℓ)ˣ :=
          { toFun := fun σ ↦
              { val := (galoisTorsionRep (Ψ_ord 0) σ).val 1 1
                inv := (galoisTorsionRep (Ψ_ord 0) σ⁻¹).val 1 1
                val_inv := by rw [← h11_mul, mul_inv_cancel, h11_one]
                inv_val := by rw [← h11_mul, inv_mul_cancel, h11_one] }
            map_one' := Units.ext h11_one
            map_mul' := fun σ τ ↦ Units.ext (h11_mul σ τ) }
        have hχ₁_open : IsOpen (χ₁.ker : Set GQ) := by
          refine Subgroup.isOpen_mono (H₁ := (galoisTorsionRep (Ψ_ord 0)).ker) ?_ hker_rep_open
          intro σ h1
          exact Units.ext (by
            change (galoisTorsionRep (Ψ_ord 0) σ).val 1 1 = 1
            rw [show galoisTorsionRep (Ψ_ord 0) σ = 1 from h1]; rfl)
        have hχ₁_kill := hcft_global_kill χ₁ hχ₁_open
          (fun g hg ↦ Units.ext (hinertia_mod0 g hg).2.2)
          (fun p _ hne ι g hg ↦ Units.ext (by
            change (galoisTorsionRep (Ψ_ord 0) (resQ ι (g : GQp p))).val 1 1 = 1
            rw [hinertia_away_trivial p hne ι g hg]; rfl))
        set A_mat := (galoisTorsionRep (Ψ_ord 0) (σ_frob ^ M_exp)).val
        have h11_frob : A_mat 1 1 = 1 := congrArg Units.val hχ₁_kill
        obtain ⟨w, hw_ne, hw_fix⟩ := exists_fixed_vec_of_triangular_diag_one A_mat
          (Or.inr ⟨h01_all0 (σ_frob ^ M_exp), h11_frob⟩)
        exact hno_frob_eig1 w hw_ne hw_fix
      exact ⟨ℓ, ‹_›, ‹_›, hℓ5, hℓ_cut, hℓ_good, Ψ_ord, hcompat,
        irreducible_ordinary_criterion hℓ5 ι_ℓ Ψ_ord hcompat hdiag hinertia hirr10 hirr01⟩

/-- Transfers `(hspan, hneg, hhyp)` from an arbitrary compatible `ℓ^{n+1}`-torsion tower `(Ψ, hcompat)`
to the analytic torsion tower `(analyticTorsionEquiv D₀ ℓ, analyticTorsionEquiv_compat D₀ ℓ)`. -/
private theorem transfer_unified_triple_to_analytic
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} {hω₁ : 0 < ω₁} {τ : UpperHalfPlane}
    {hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ)}
    {hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ)}
    {S₀ : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D₀ : AnalyticPointData A B hω₁ τ hA_τ hB_τ S₀)
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ]
    (Ψ : ∀ n : ℕ,
      (Fin 2 → ZMod (ellLvl ℓ n)) ≃+
        torsionAddSubgroup
          (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
          (ellLvl ℓ n))
    (hcompat : ∀ (σ : GQ) (n : ℕ),
      (galoisTorsionRep (Ψ (n + 1)) σ).val.map
        (ZMod.castHom (ellLvl_dvd_succ ℓ n) (ZMod (ellLvl ℓ n))) =
      (galoisTorsionRep (Ψ n) σ).val)
    (hspan : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ 0) σ).val)
    (hneg : ∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ 0) σ_neg).val = -1)
    (hhyp : ∃ σ_hyp ∈ GK K_gauss,
      (galoisTorsionRep (Ψ 0) σ_hyp).val = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).det = 1 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ 2 ∧
      (padicTorsionMat Ψ hcompat σ_hyp).trace ≠ -2) :
    let Ψ_an := analyticTorsionEquiv D₀ ℓ
    let hcompat_an := analyticTorsionEquiv_compat D₀ ℓ
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ • (galoisTorsionRep (Ψ_an 0) σ).val) ∧
    (∃ σ_neg ∈ GK K_gauss, (galoisTorsionRep (Ψ_an 0) σ_neg).val = -1) ∧
    (∃ σ_hyp ∈ GK K_gauss,
      (galoisTorsionRep (Ψ_an 0) σ_hyp).val = 1 ∧
      (padicTorsionMat Ψ_an hcompat_an σ_hyp).det = 1 ∧
      (padicTorsionMat Ψ_an hcompat_an σ_hyp).trace ≠ 2 ∧
      (padicTorsionMat Ψ_an hcompat_an σ_hyp).trace ≠ -2) := by
  intro Ψ_an hcompat_an
  let e_chg : (Fin 2 → ZMod (ellLvl ℓ 0)) ≃+ (Fin 2 → ZMod (ellLvl ℓ 0)) :=
    (Ψ 0).trans (Ψ_an 0).symm
  let C_gl : Matrix.GeneralLinearGroup (Fin 2) (ZMod (ellLvl ℓ 0)) := addEquivToGL e_chg
  have hCC_inv : C_gl.val * (C_gl⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hC_invC : (C_gl⁻¹).val * C_gl.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hconj0 : ∀ σ : GQ,
      (galoisTorsionRep (Ψ_an 0) σ).val =
        C_gl.val * (galoisTorsionRep (Ψ 0) σ).val * (C_gl⁻¹).val := by
    intro σ; ext a b
    have hmv1 : (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (Pi.single b 1) =
        (C_gl.val * (galoisTorsionRep (Ψ 0) σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
        addEndToMatrix_mulVec e_chg.symm.toAddMonoidHom (Pi.single b 1)
      rw [hC_inv]
      set w₀ := e_chg.symm (Pi.single b 1)
      have hΨ_w₀ : (Ψ 0 w₀).1 = (Ψ_an 0 (Pi.single b 1)).1 := by
        dsimp [w₀, e_chg]; rw [(Ψ 0).apply_symm_apply]
      set w₁ := (galoisTorsionRep (Ψ 0) σ).val.mulVec w₀
      have hw₁ : Point.map σ.toAlgHom (Ψ 0 w₀).1 = (Ψ 0 w₁).1 :=
        (galoisTorsionRep_mulVec_iff (Ψ 0) σ w₀ w₁).mp rfl
      have hC_w₁ : C_gl.val.mulVec w₁ = (Ψ_an 0).symm (Ψ 0 w₁) :=
        addEndToMatrix_mulVec e_chg.toAddMonoidHom w₁
      rw [hC_w₁]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) σ (Pi.single b 1) _).mpr
      rw [(Ψ_an 0).apply_symm_apply]
      change Point.map σ.toAlgHom (Ψ_an 0 (Pi.single b 1)).1 = (Ψ 0 w₁).1
      rwa [← hΨ_w₀]
    simpa [Matrix.mulVec_single_one] using congrFun hmv1 a
  refine ⟨?_, ?_, ?_⟩
  · intro M
    obtain ⟨S, c, hM_eq⟩ := hspan ((C_gl⁻¹).val * M * C_gl.val)
    refine ⟨S, c, ?_⟩
    have hconj_M : C_gl.val * ((C_gl⁻¹).val * M * C_gl.val) * (C_gl⁻¹).val = M := by
      calc C_gl.val * ((C_gl⁻¹).val * M * C_gl.val) * (C_gl⁻¹).val
          = (C_gl.val * (C_gl⁻¹).val) * M * (C_gl.val * (C_gl⁻¹).val) := by
              simp only [Matrix.mul_assoc]
        _ = M := by rw [hCC_inv, Matrix.one_mul, Matrix.mul_one]
    rw [← hconj_M, hM_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hconj0 σ]
  · obtain ⟨σ_neg, hσ_GK, hσ_val⟩ := hneg
    refine ⟨σ_neg, hσ_GK, ?_⟩
    rw [hconj0 σ_neg, hσ_val, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hCC_inv]
  · obtain ⟨σ_hyp, hσ_GK, hσ_mod0, hσ_det, hσ_tr2, hσ_trm2⟩ := hhyp
    have hdt_an := det_and_trace_padicTorsionMat Ψ_an Ψ hcompat_an hcompat σ_hyp
    have hdt_old := det_and_trace_padicTorsionMat Ψ Ψ hcompat hcompat σ_hyp
    refine ⟨σ_hyp, hσ_GK, ?_, ?_, ?_, ?_⟩
    · rw [hconj0 σ_hyp, hσ_mod0, Matrix.mul_one, hCC_inv]
    · rw [hdt_an.1, ← hdt_old.1, hσ_det]
    · rw [hdt_an.2]; exact hσ_tr2
    · rw [hdt_an.2]; exact hσ_trm2

end UnifiedArithmeticTriple

/-! ## Section 3: Generalized Bashmakov–Sah Kummer Isolation and Hyperbolic Matrix Recurrence -/

section GeneralizedBashmakovSahAndRecurrence

local instance instNeZeroEllLvlG (ℓ : ℕ) [NeZero ℓ] (n : ℕ) : NeZero (ellLvl ℓ n) :=
  ⟨ellLvl_ne_zero (NeZero.ne ℓ) n⟩

/-- **Generalized Bashmakov–Sah Kummer Target Realization Over `K_gauss = ℚ(i)`**:
Replaces the `SL₂(𝔽_ℓ) ⊆ ρ_{E, ℓ}(GK K_gauss)` hypothesis of `bashmakov_sah_target_exists` by
`GQ`-normality of `H_sub n = GK K_gauss ∩ ker ρ_{E, ℓ^{n+1}}`, full `Mat₂(𝔽_ℓ)` Galois span
`Span_{𝔽_ℓ}(ρ_{E, ℓ}(GQ)) = Mat₂(𝔽_ℓ)`, and `-I₂ ∈ ρ_{E, ℓ}(GK K_gauss)`. -/
private theorem bashmakov_sah_target_exists_of_span_and_neg
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {r : ℕ} (hr : 0 < r)
    {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i))
    {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hℓ_ge5 : 5 ≤ ℓ)
    (hQ_mod : ∀ (c : Fin r → ZMod ℓ)
        (R_K : (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine K_gauss).Point),
        ∑ i : Fin r,
          (c i).val • toBaseChangePoint (shortWeierstrassCurve (A : ℚ) (B : ℚ)) K_gauss (Q i) =
          ℓ • R_K → c = 0)
    (hspan : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod (ellLvl ℓ 0)),
      ∃ (S : Finset GQ) (c : GQ → ZMod (ellLvl ℓ 0)),
        M = ∑ σ ∈ S, c σ •
          (galoisTorsionRep (analyticTorsionEquiv (D ⟨0, hr⟩) ℓ 0) σ).val)
    (σ₁ : GK K_gauss)
    (hσ₁_0 : (galoisTorsionRep (analyticTorsionEquiv (D ⟨0, hr⟩) ℓ 0) (σ₁ : GQ)).val = -1) :
    let Ψ_an := analyticTorsionEquiv (D ⟨0, hr⟩) ℓ
    ∀ (n : ℕ) (target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))),
      ∃ h : GK K_gauss,
        (∀ T ∈ torsionAddSubgroup
            (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
            (ellLvl ℓ n),
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
            (h : GQ).toAlgHom T = T) ∧
        (∀ i : Fin r,
          Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
              (h : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
            (D i).divPt (ellLvl ℓ n) + (Ψ_an n (target i)).1) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have hℓ_odd : 2 < ℓ := by omega
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  let D₀ := D ⟨0, hr⟩
  let Ψ_an := analyticTorsionEquiv D₀ ℓ
  have hrep_compat := analyticTorsionEquiv_compat D₀ ℓ
  have hΨ_apply : ∀ (m : ℕ) (v : Fin 2 → ZMod (ellLvl ℓ m)),
      Ψ_an m v = D₀.torsionHom (ellLvl ℓ m) v := fun _ _ ↦ rfl
  have hσ₁_pow_negI : ∀ n : ℕ,
      (galoisTorsionRep (Ψ_an n) ((σ₁ ^ (ℓ ^ n) : GK K_gauss) : GQ)).val = -1 := by
    intro n
    have hpow := neg_one_pow_lift_prime_pow hℓ hℓ_odd
      (fun k ↦ (galoisTorsionRep (Ψ_an k) (σ₁ : GQ)).val)
      hσ₁_0 (hrep_compat (σ₁ : GQ)) n
    rw [Subgroup.coe_pow, map_pow, Units.val_pow_eq_pow_val]
    exact hpow
  let H_sub : ∀ n : ℕ, Subgroup (GK K_gauss) := fun n ↦
    ((galoisTorsionRep (Ψ_an n)).comp (GK K_gauss).subtype).ker
  have hdiv_shift_tors : ∀ (n : ℕ) (g : GQ) (i : Fin r),
      Point.map (W' := E.toAffine) g.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n) ∈
      torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n) := by
    intro n g i
    change (ellLvl ℓ n) • (Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
      (D i).divPt (ellLvl ℓ n)) = 0
    have h1 : (ellLvl ℓ n) • Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (ellLvl ℓ n) • (D i).divPt (ellLvl ℓ n) := by
      rw [← map_nsmul, (D i).nsmul_divPt, point_map_toBaseChangePoint E g.toAlgHom (Q i)]
    have hsub_add : Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (Point.map g.toAlgHom ((D i).divPt (ellLvl ℓ n)) - (D i).divPt (ellLvl ℓ n)) +
          (D i).divPt (ellLvl ℓ n) := by abel
    have h2 := congrArg (fun X ↦ (ellLvl ℓ n) • X) hsub_add
    rw [nsmul_add, h1] at h2
    exact add_right_cancel (h2.symm.trans (zero_add _).symm)
  -- Define `kumVecQ` on all of `GQ` so conjugation by any `σ : GQ` works directly!
  let kumVecQ : ∀ (n : ℕ), GQ → Fin r → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n g i ↦
      (Ψ_an n).symm ⟨Point.map (W' := E.toAffine) g.toAlgHom ((D i).divPt (ellLvl ℓ n)) -
        (D i).divPt (ellLvl ℓ n), hdiv_shift_tors n g i⟩
  let kumVec : ∀ (n : ℕ), GK K_gauss → Fin r → (Fin 2 → ZMod (ellLvl ℓ n)) :=
    fun n g ↦ kumVecQ n (g : GQ)
  have hkumVecQ_spec : ∀ (n : ℕ) (g : GQ) (i : Fin r),
      Point.map (W' := E.toAffine) g.toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVecQ n g i)).1 := by
    intro n g i
    dsimp [kumVecQ]; rw [(Ψ_an n).apply_symm_apply]; dsimp; abel
  have hkumVec_spec : ∀ (n : ℕ) (g : GK K_gauss) (i : Fin r),
      Point.map (W' := E.toAffine) (g : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
        (D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVec n g i)).1 :=
    fun n g i ↦ hkumVecQ_spec n (g : GQ) i
  have hH_fix_tors : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n →
      ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) (ellLvl ℓ n),
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom T = T := by
    intro n h hh T hT
    obtain ⟨v, hv⟩ := (Ψ_an n).surjective ⟨T, hT⟩
    have hv1 : (Ψ_an n v).1 = T := congrArg Subtype.val hv
    rw [← hv1]
    apply (galoisTorsionRep_mulVec_iff (Ψ_an n) (h : GQ) v v).mp
    have hrep1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
    rw [hrep1]; simp
  have hH_desc : ∀ {k m : ℕ}, k ≤ m → ∀ {g : GK K_gauss}, g ∈ H_sub m → g ∈ H_sub k := by
    intro k m hkm
    induction m, hkm using Nat.le_induction with
    | base => exact fun hg ↦ hg
    | succ m _ ihm =>
      intro g hg
      apply ihm
      change galoisTorsionRep (Ψ_an m) (g : GQ) = 1
      apply Units.ext
      rw [← hrep_compat (g : GQ) m]
      have hm1 : (galoisTorsionRep (Ψ_an (m + 1)) (g : GQ)).val = 1 :=
        congrArg Units.val (hg : galoisTorsionRep (Ψ_an (m + 1)) (g : GQ) = 1)
      rw [hm1]
      ext a' b'
      let φ := ZMod.castHom (ellLvl_dvd_succ ℓ m) (ZMod (ellLvl ℓ m))
      change φ ((1 : Matrix (Fin 2) (Fin 2) _) a' b') = (1 : Matrix (Fin 2) (Fin 2) _) a' b'
      by_cases hab : a' = b'
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
  have hH_le_0 : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n → h ∈ H_sub 0 :=
    fun n _ hh ↦ hH_desc (Nat.zero_le n) hh
  have hkumVecQ_cocycle : ∀ (n : ℕ) (g₁' g₂' : GQ) (i : Fin r),
      kumVecQ n (g₁' * g₂') i =
        kumVecQ n g₁' i +
          (galoisTorsionRep (Ψ_an n) g₁').val.mulVec (kumVecQ n g₂' i) := by
    intro n g₁' g₂' i
    apply (Ψ_an n).injective
    apply Subtype.ext
    rw [map_add, AddSubgroup.coe_add]
    have hact : Point.map (W' := E.toAffine) (g₁' * g₂').toAlgHom
        ((D i).divPt (ellLvl ℓ n)) =
        Point.map g₁'.toAlgHom (Point.map g₂'.toAlgHom ((D i).divPt (ellLvl ℓ n))) := by
      set P₀ := (D i).divPt (ellLvl ℓ n)
      cases P₀ with
      | zero =>
        change Point.map (g₁' * g₂').toAlgHom 0 =
          Point.map g₁'.toAlgHom (Point.map g₂'.toAlgHom 0)
        rw [Point.map_zero, Point.map_zero, Point.map_zero]
      | some x y hns =>
        rw [Point.map_some, Point.map_some, Point.map_some]; rfl
    have hmv : Point.map g₁'.toAlgHom (Ψ_an n (kumVecQ n g₂' i)).1 =
        (Ψ_an n ((galoisTorsionRep (Ψ_an n) g₁').val.mulVec (kumVecQ n g₂' i))).1 :=
      (galoisTorsionRep_mulVec_iff (Ψ_an n) g₁' (kumVecQ n g₂' i) _).mp rfl
    have h1 := hkumVecQ_spec n (g₁' * g₂') i
    rw [hact, hkumVecQ_spec n g₂' i, map_add, hkumVecQ_spec n g₁' i, hmv] at h1
    calc (Ψ_an n (kumVecQ n (g₁' * g₂') i)).1
        = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVecQ n (g₁' * g₂') i)).1) -
            (D i).divPt (ellLvl ℓ n) := by abel
      _ = ((D i).divPt (ellLvl ℓ n) + (Ψ_an n (kumVecQ n g₁' i)).1 +
            (Ψ_an n ((galoisTorsionRep (Ψ_an n) g₁').val.mulVec (kumVecQ n g₂' i))).1) -
            (D i).divPt (ellLvl ℓ n) := by rw [← h1]
      _ = _ := by abel
  have hkumVec_H_add : ∀ (n : ℕ) {h₁ : GK K_gauss} (h₂ : GK K_gauss), h₁ ∈ H_sub n →
      kumVec n (h₁ * h₂) = kumVec n h₁ + kumVec n h₂ := by
    intro n h₁ h₂ hh₁
    ext i j
    have hc := hkumVecQ_cocycle n (h₁ : GQ) (h₂ : GQ) i
    have hr1 : (galoisTorsionRep (Ψ_an n) (h₁ : GQ)).val = 1 :=
      congrArg Units.val (hh₁ : galoisTorsionRep (Ψ_an n) (h₁ : GQ) = 1)
    rw [hr1, Matrix.one_mulVec] at hc
    exact congrFun hc j
  have hkumVecQ_one : ∀ n : ℕ, kumVecQ n 1 = 0 := by
    intro n
    have h : kumVec n (1 * 1) = kumVec n 1 + kumVec n 1 :=
      hkumVec_H_add n 1 (H_sub n).one_mem
    rw [mul_one] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  have hkumVec_one : ∀ n : ℕ, kumVec n 1 = 0 := hkumVecQ_one
  have hkumVec_H_pow : ∀ (n : ℕ) {h : GK K_gauss}, h ∈ H_sub n → ∀ m : ℕ,
      kumVec n (h ^ m) = m • kumVec n h := by
    intro n h hh m
    induction m with
    | zero => rw [pow_zero, zero_nsmul, hkumVec_one]
    | succ m ihm => rw [pow_succ', hkumVec_H_add n (h ^ m) hh, ihm, succ_nsmul']
  have hkumVec_compat : ∀ (n : ℕ) (g : GK K_gauss) (i : Fin r) (j : Fin 2),
      (kumVec (n + 1) g i j).cast = kumVec n g i j := by
    intro n g i j
    have hdvd : ellLvl ℓ n ∣ ellLvl ℓ (n + 1) := ellLvl_dvd_succ ℓ n
    have hquot : ellLvl ℓ (n + 1) / ellLvl ℓ n = ℓ :=
      Nat.mul_div_right ℓ (ellLvl_pos hℓ.pos n)
    have hhi := congrArg (fun P ↦ ℓ • P) (hkumVec_spec (n + 1) g i)
    have hdiv_lo : ℓ • (D i).divPt (ellLvl ℓ (n + 1)) = (D i).divPt (ellLvl ℓ n) := by
      have h1 := (D i).div_nsmul_divPt hdvd; rwa [hquot] at h1
    have htors_lo : ℓ • (Ψ_an (n + 1) (kumVec (n + 1) g i)).1 =
        (Ψ_an n (fun b ↦ (kumVec (n + 1) g i b).cast)).1 := by
      have h1 := D₀.div_nsmul_torsionHom hdvd (kumVec (n + 1) g i)
      rw [hquot] at h1; rwa [hΨ_apply (n + 1), hΨ_apply n]
    rw [← map_nsmul, nsmul_add, hdiv_lo, htors_lo, hkumVec_spec n g i] at hhi
    have heq_vec : kumVec n g i = fun b ↦ (kumVec (n + 1) g i b).cast :=
      (Ψ_an n).injective (Subtype.ext (add_left_cancel hhi))
    exact (congrFun heq_vec j).symm
  -- Level-0 surjectivity `kumVec 0 '' H_sub n = Set.univ` via `GQ`-conjugation and `hspan`:
  have hsurj_level0 : ∀ n : ℕ,
      ∀ target : Fin r → (Fin 2 → ZMod ℓ), ∃ h ∈ H_sub n, kumVec 0 h = target := by
    intro n
    let W_n : Submodule (ZMod ℓ) (Fin r → Fin 2 → ZMod ℓ) :=
      { carrier := kumVec 0 '' (H_sub n : Set (GK K_gauss))
        zero_mem' := ⟨1, (H_sub n).one_mem, hkumVec_one 0⟩
        add_mem' := by
          rintro _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
          exact ⟨h₁ * h₂, (H_sub n).mul_mem hh₁ hh₂,
            hkumVec_H_add 0 h₂ (hH_le_0 n hh₁)⟩
        smul_mem' := by
          rintro c _ ⟨h, hh, rfl⟩
          refine ⟨h ^ c.val, (H_sub n).pow_mem hh c.val, ?_⟩
          rw [hkumVec_H_pow 0 (hH_le_0 n hh) c.val]
          ext i j
          simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] }
    have hW_gq : ∀ (σ : GQ) {w : Fin r → Fin 2 → ZMod ℓ}, w ∈ W_n →
        (fun i ↦ (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (w i)) ∈ W_n := by
      rintro σ _ ⟨h, hh, rfl⟩
      let h_conj : GK K_gauss :=
        ⟨σ * (h : GQ) * σ⁻¹, normal_GK_gauss.conj_mem (h : GQ) h.2 σ⟩
      have hconj_mem : h_conj ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (σ * (h : GQ) * σ⁻¹) = 1
        rw [map_mul, map_mul, map_inv]
        have hh1 : galoisTorsionRep (Ψ_an n) (h : GQ) = 1 := hh
        rw [hh1, mul_one, mul_inv_cancel]
      refine ⟨h_conj, hconj_mem, ?_⟩
      ext i j
      have hc1 := hkumVecQ_cocycle 0 (σ * (h : GQ)) σ⁻¹ i
      have hc2 := hkumVecQ_cocycle 0 σ (h : GQ) i
      have hh0 : (galoisTorsionRep (Ψ_an 0) (h : GQ)).val = 1 :=
        congrArg Units.val (hH_le_0 n hh : galoisTorsionRep (Ψ_an 0) (h : GQ) = 1)
      have hc_inv := hkumVecQ_cocycle 0 σ σ⁻¹ i
      rw [mul_inv_cancel, hkumVecQ_one 0] at hc_inv
      have hsum0 : kumVecQ 0 σ i +
          (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (kumVecQ 0 σ⁻¹ i) = 0 := hc_inv.symm
      rw [map_mul, Units.val_mul, hh0, Matrix.mul_one, hc2,
        add_right_comm, hsum0, zero_add] at hc1
      exact congrFun hc1 j
    have hW_mat : ∀ (M : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) {w : Fin r → Fin 2 → ZMod ℓ},
        w ∈ W_n → (fun i ↦ M.mulVec (w i)) ∈ W_n := by
      intro M w hw
      obtain ⟨S, c_fn, hM_eq⟩ := hspan M
      have hM_eq' : M = ∑ σ ∈ S, c_fn σ • (galoisTorsionRep (Ψ_an 0) σ).val := hM_eq
      have hvec_eq : (fun i ↦ M.mulVec (w i)) =
          ∑ σ ∈ S, c_fn σ • (fun i ↦ (galoisTorsionRep (Ψ_an 0) σ).val.mulVec (w i)) := by
        ext i b
        rw [hM_eq']
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sum_apply,
          Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          mul_assoc]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ (mul_add _ _ _).symm
      rw [hvec_eq]
      exact W_n.sum_mem fun σ _ ↦ W_n.smul_mem (c_fn σ) (hW_gq σ hw)
    suffices htop : W_n = ⊤ by
      intro target
      exact (htop ▸ Submodule.mem_top : target ∈ W_n)
    by_contra hne_top
    have hnt : Nontrivial ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n) :=
      Submodule.Quotient.nontrivial_iff.mpr hne_top
    obtain ⟨x_q, hx_q⟩ := exists_ne (0 : (Fin r → Fin 2 → ZMod ℓ) ⧸ W_n)
    let b_q := Module.Free.chooseBasis (ZMod ℓ) ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n)
    have hrepr_ne0 : b_q.repr x_q ≠ 0 := fun h0 ↦
      hx_q (b_q.repr.injective (h0.trans (map_zero _).symm))
    obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hrepr_ne0
    let φ_quot : ((Fin r → Fin 2 → ZMod ℓ) ⧸ W_n) →ₗ[ZMod ℓ] ZMod ℓ :=
      (Finsupp.lapply idx).comp b_q.repr.toLinearMap
    let φ_lin : (Fin r → Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := φ_quot.comp (Submodule.mkQ W_n)
    obtain ⟨v₀, hv₀_mk⟩ := Submodule.Quotient.mk_surjective W_n x_q
    have hφ_v₀ : φ_lin v₀ ≠ 0 := by
      change (b_q.repr (Submodule.Quotient.mk v₀)) idx ≠ 0
      rw [hv₀_mk]; exact hidx
    have hφ_W : ∀ w ∈ W_n, φ_lin w = 0 := by
      intro w hw
      change φ_quot (Submodule.Quotient.mk w) = 0
      rw [(Submodule.Quotient.mk_eq_zero W_n).mpr hw, map_zero]
    let e_basis (i : Fin r) (b : Fin 2) : Fin r → Fin 2 → ZMod ℓ :=
      fun i' b' ↦ if i' = i ∧ b' = b then 1 else 0
    let a : Fin r → (Fin 2 → ZMod ℓ) := fun i b ↦ φ_lin (e_basis i b)
    have hφ_expand : ∀ w : Fin r → Fin 2 → ZMod ℓ,
        φ_lin w = ∑ i : Fin r, (a i 0 * w i 0 + a i 1 * w i 1) := by
      intro w
      have hw_eq : w = ∑ i : Fin r,
          (w i 0 • e_basis i 0 + w i 1 • e_basis i 1) := by
        ext i b
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · fin_cases b <;> simp [e_basis]
        · intro i' _ hi'; simp [e_basis, hi'.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      conv_lhs => rw [hw_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (w i 0),
        mul_comm (w i 1)]
    have ha_ne0 : ∃ i : Fin r, a i 0 ≠ 0 ∨ a i 1 ≠ 0 := by
      by_contra h_all0
      simp only [not_exists, not_or, Classical.not_not] at h_all0
      apply hφ_v₀
      rw [hφ_expand]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(h_all0 i).1, (h_all0 i).2, zero_mul, zero_mul, add_zero]
    have hproj_W : ∀ (b₀ b₁ : Fin 2) {w : Fin r → Fin 2 → ZMod ℓ}, w ∈ W_n →
        ∑ i : Fin r, a i b₀ * w i b₁ = 0 := by
      intro b₀ b₁ w hw
      let E_b : Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
        Matrix.of fun p q ↦ if p = b₀ ∧ q = b₁ then 1 else 0
      have hEw := hφ_W _ (hW_mat E_b hw)
      rw [hφ_expand] at hEw
      fin_cases b₀ <;> fin_cases b₁
      · simpa [E_b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hEw
      · simpa [E_b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hEw
      · simpa [E_b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hEw
      · simpa [E_b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hEw
    obtain ⟨c, hc_ne0, hc_orth⟩ : ∃ c : Fin r → ZMod ℓ, c ≠ 0 ∧
        ∀ w ∈ W_n, ∑ i : Fin r, c i • w i = 0 := by
      obtain ⟨i_nz, hi_nz⟩ := ha_ne0
      rcases hi_nz with ha0 | ha1
      · refine ⟨fun i ↦ a i 0, fun h0 ↦ ha0 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        ext b; rw [Finset.sum_apply]; simpa [Pi.smul_apply] using hproj_W 0 b hw
      · refine ⟨fun i ↦ a i 1, fun h0 ↦ ha1 (congrFun h0 i_nz), fun w hw ↦ ?_⟩
        ext b; rw [Finset.sum_apply]; simpa [Pi.smul_apply] using hproj_W 1 b hw
    set P_c : (Affine.baseChange E.toAffine qbar).Point :=
      ∑ i : Fin r, (c i).val • (D i).divPt ℓ
    have hℓ_Pc : ℓ • P_c =
        toBaseChangePoint E qbar (∑ i : Fin r, (c i).val • Q i) := by
      dsimp [P_c]
      rw [Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_nsmul', mul_comm, mul_nsmul', (D i).nsmul_divPt, map_nsmul]
    have hPc_H_fixed : ∀ {h : GK K_gauss}, h ∈ H_sub n →
        Point.map (W' := E.toAffine) (h : GQ).toAlgHom P_c = P_c := by
      intro h hh
      dsimp [P_c]; rw [map_sum]
      have hdiff : (∑ i : Fin r, Point.map (W' := E.toAffine) (h : GQ).toAlgHom
          ((c i).val • (D i).divPt ℓ)) =
          (∑ i : Fin r, (c i).val • (D i).divPt ℓ) +
            (Ψ_an 0 (∑ i : Fin r, c i • kumVec 0 h i)).1 := by
        have hsmul_eq : (∑ i : Fin r, c i • kumVec 0 h i) =
            ∑ i : Fin r, (c i).val • kumVec 0 h i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext b; simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
        have hcoe_sum : (Ψ_an 0 (∑ i : Fin r, c i • kumVec 0 h i)).1 =
            ∑ i : Fin r, (Ψ_an 0 ((c i).val • kumVec 0 h i)).1 := by
          rw [hsmul_eq, map_sum (Ψ_an 0)]
          exact map_sum (AddSubgroup.subtype _) _ _
        rw [hcoe_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_nsmul, hkumVec_spec 0 h i, nsmul_add, map_nsmul, AddSubgroup.coe_nsmul]
      have horth0 : ∑ i : Fin r, c i • kumVec 0 h i = 0 :=
        hc_orth (kumVec 0 h) ⟨h, hh, rfl⟩
      rw [hdiff, horth0, map_zero, AddSubgroup.coe_zero, add_zero]
    set σ_n : GK K_gauss := σ₁ ^ (ℓ ^ n)
    have hσ_n_negI_n : (galoisTorsionRep (Ψ_an n) (σ_n : GQ)).val = -1 := hσ₁_pow_negI n
    have hσ_n_negI_0 : (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
      have hdesc : ∀ k : ℕ,
          (galoisTorsionRep (Ψ_an k) (σ_n : GQ)).val = -1 →
          (galoisTorsionRep (Ψ_an 0) (σ_n : GQ)).val = -1 := by
        intro k
        induction k with
        | zero => exact id
        | succ k ih =>
          intro hk1
          apply ih
          rw [← hrep_compat (σ_n : GQ) k, hk1]
          ext a' b'
          let φ := ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))
          change φ ((-1 : Matrix (Fin 2) (Fin 2) _) a' b') = (-1 : Matrix (Fin 2) (Fin 2) _) a' b'
          by_cases hab : a' = b' <;> simp [hab]
      exact hdesc n hσ_n_negI_n
    have hσ_n_act_tors0 : ∀ T ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ,
        Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom T = -T := by
      intro T hT
      obtain ⟨v, hv⟩ := (Ψ_an 0).surjective ⟨T, hT⟩
      have hv1 : (Ψ_an 0 v).1 = T := congrArg Subtype.val hv
      have hneg1 : (Ψ_an 0 (-v)).1 = -(Ψ_an 0 v).1 := by rw [map_neg, AddSubgroup.coe_neg]
      rw [← hv1, ← hneg1]
      apply (galoisTorsionRep_mulVec_iff (Ψ_an 0) (σ_n : GQ) v (-v)).mp
      rw [hσ_n_negI_0]; ext b; fin_cases b <;> simp
    have hPc_shift_tors : ∀ g : GK K_gauss,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c ∈
          torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ := by
      intro g
      change ℓ • (Point.map (g : GQ).toAlgHom P_c - P_c) = 0
      have h1 : ℓ • Point.map (g : GQ).toAlgHom P_c = ℓ • P_c := by
        rw [← map_nsmul, hℓ_Pc, point_map_toBaseChangePoint E (g : GQ).toAlgHom _]
      have hsub_add : Point.map (g : GQ).toAlgHom P_c =
          (Point.map (g : GQ).toAlgHom P_c - P_c) + P_c := by abel
      have h2 := congrArg (fun X ↦ ℓ • X) hsub_add
      rw [nsmul_add, h1] at h2
      exact add_right_cancel (h2.symm.trans (zero_add _).symm)
    set m_half : ℕ := (ℓ + 1) / 2
    have hm_half_eq : 2 * m_half = ℓ + 1 := by
      obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two (by omega)
      dsimp [m_half]; omega
    set T₁ : (Affine.baseChange E.toAffine qbar).Point :=
      Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c - P_c
    have hT₁_tors : T₁ ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
      hPc_shift_tors σ_n
    set R₀ : (Affine.baseChange E.toAffine qbar).Point := P_c + m_half • T₁
    have hℓ_R₀ : ℓ • R₀ =
        toBaseChangePoint E qbar (∑ i : Fin r, (c i).val • Q i) := by
      dsimp [R₀]
      have hℓ_T₁ : ℓ • T₁ = 0 := hT₁_tors
      rw [nsmul_add, ← mul_nsmul', mul_comm, mul_nsmul', hℓ_T₁, smul_zero, add_zero, hℓ_Pc]
    have hR₀_GK_fixed : ∀ g : GK K_gauss,
        Point.map (W' := E.toAffine) (g : GQ).toAlgHom R₀ = R₀ := by
      intro g
      set h_g : GK K_gauss := g * σ_n * g⁻¹ * σ_n⁻¹
      have hh_g_mem : h_g ∈ H_sub n := by
        change galoisTorsionRep (Ψ_an n) (h_g : GQ) = 1
        apply Units.ext; dsimp [h_g]
        rw [map_mul, map_mul, map_mul, map_inv, map_inv,
          Units.val_mul, Units.val_mul, Units.val_mul]
        have hinv_σ : ((galoisTorsionRep (Ψ_an n) (σ_n : GQ))⁻¹).val = -1 := by
          have hsq : galoisTorsionRep (Ψ_an n) (σ_n : GQ) *
              galoisTorsionRep (Ψ_an n) (σ_n : GQ) = 1 :=
            Units.ext (by rw [Units.val_mul, hσ_n_negI_n, neg_mul_neg, one_mul, Units.val_one])
          rw [inv_eq_of_mul_eq_one_right hsq, hσ_n_negI_n]
        rw [hσ_n_negI_n, hinv_σ]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hmul_rel : g * σ_n = h_g * (σ_n * g) := by dsimp [h_g]; group
      have hact_comp : ∀ (u v : GK K_gauss) (P : (Affine.baseChange E.toAffine qbar).Point),
          Point.map (W' := E.toAffine) ((u * v : GK K_gauss) : GQ).toAlgHom P =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom P) := by
        intro u v P
        cases P with
        | zero =>
          change Point.map ((u * v : GK K_gauss) : GQ).toAlgHom 0 =
            Point.map (u : GQ).toAlgHom (Point.map (v : GQ).toAlgHom 0)
          rw [Point.map_zero, Point.map_zero, Point.map_zero]
        | some x y hns => rw [Point.map_some, Point.map_some, Point.map_some]; rfl
      set U_g := Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c - P_c
      have hUg_tors : U_g ∈ torsionAddSubgroup (Affine.baseChange E.toAffine qbar) ℓ :=
        hPc_shift_tors g
      have hg_Pc : Point.map (W' := E.toAffine) (g : GQ).toAlgHom P_c = P_c + U_g := by
        dsimp [U_g]; abel
      have hσn_g_Pc : Point.map (W' := E.toAffine) ((g * σ_n : GK K_gauss) : GQ).toAlgHom P_c =
          P_c + T₁ - U_g := by
        rw [hmul_rel, hact_comp h_g (σ_n * g), hact_comp σ_n g, hg_Pc, map_add,
          hσ_n_act_tors0 U_g hUg_tors]
        have hσ_Pc : Point.map (W' := E.toAffine) (σ_n : GQ).toAlgHom P_c = P_c + T₁ := by
          dsimp [T₁]; abel
        rw [hσ_Pc, map_add, map_add, hPc_H_fixed hh_g_mem,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) T₁ hT₁_tors, map_neg,
          hH_fix_tors 0 (hH_le_0 n hh_g_mem) U_g hUg_tors]
        abel
      have hg_T₁ : Point.map (W' := E.toAffine) (g : GQ).toAlgHom T₁ = T₁ - (2 : ℕ) • U_g := by
        change Point.map (W' := E.toAffine) (g : GQ).toAlgHom
          (Point.map (σ_n : GQ).toAlgHom P_c - P_c) = T₁ - (2 : ℕ) • U_g
        rw [map_sub, ← hact_comp g σ_n P_c, hσn_g_Pc, hg_Pc, two_nsmul]; abel
      have hT₁_split : T₁ = (T₁ - (2 : ℕ) • U_g) + (2 : ℕ) • U_g := by abel
      have hm_T₁ : m_half • T₁ =
          m_half • (T₁ - (2 : ℕ) • U_g) + (ℓ + 1) • U_g := by
        conv_lhs => rhs; rw [hT₁_split]
        rw [nsmul_add, ← mul_nsmul', mul_comm m_half 2, hm_half_eq]
      have hℓ_Ug : ℓ • U_g = 0 := hUg_tors
      rw [add_nsmul, one_nsmul, hℓ_Ug, zero_add] at hm_T₁
      dsimp [R₀]; rw [map_add, map_nsmul, hg_Pc, hg_T₁, hm_T₁]; abel
    obtain ⟨R_K, hR_K⟩ : ∃ R_K : (Affine.baseChange E.toAffine K_gauss).Point,
        Point.map (W' := E.toAffine) (inclQbar K_gauss) R_K = R₀ := by
      cases hR₀ : R₀ with
      | zero => exact ⟨0, Point.map_zero _⟩
      | some x_qb y_qb hns_qb =>
        have hx_fix : ∀ g ∈ GK K_gauss, g x_qb = x_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt; exact hpt.1
        have hy_fix : ∀ g ∈ GK K_gauss, g y_qb = y_qb := by
          intro g hg
          have hpt := hR₀_GK_fixed ⟨g, hg⟩
          rw [hR₀, Point.map_some, Point.some.injEq] at hpt; exact hpt.2
        have hx_K : (x_qb : ℂ) ∈ K_gauss := (forall_GK_apply_eq_iff K_gauss).mp hx_fix
        have hy_K : (y_qb : ℂ) ∈ K_gauss := (forall_GK_apply_eq_iff K_gauss).mp hy_fix
        let xK : K_gauss := ⟨(x_qb : ℂ), hx_K⟩
        let yK : K_gauss := ⟨(y_qb : ℂ), hy_K⟩
        have hxK_incl : inclQbar K_gauss xK = x_qb := Subtype.ext rfl
        have hyK_incl : inclQbar K_gauss yK = y_qb := Subtype.ext rfl
        have hns_K : (Affine.baseChange E.toAffine K_gauss).Nonsingular xK yK :=
          shortBaseChange_nonsingular_of_algHom_injective (inclQbar K_gauss)
            hxK_incl hyK_incl hns_qb
        refine ⟨Point.some xK yK hns_K, ?_⟩
        rw [Point.map_some]; congr 1
    have hrel_K : ∑ i : Fin r, (c i).val • toBaseChangePoint E K_gauss (Q i) = ℓ • R_K := by
      apply Point.map_injective (inclQbar K_gauss)
      rw [map_sum, map_nsmul, hR_K, hℓ_R₀, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, map_nsmul, point_map_toBaseChangePoint E (inclQbar K_gauss) (Q i)]
    exact hc_ne0 (hQ_mod c R_K hrel_K)
  -- Nakayama induction across all levels `k ≤ n`:
  have hsurj_all : ∀ n : ℕ,
      ∀ target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n)),
        ∃ h ∈ H_sub n, kumVec n h = target := by
    intro n
    have hstep_ind : ∀ (k : ℕ), k ≤ n →
        ∀ target : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)),
          ∃ h ∈ H_sub n, kumVec k h = target := by
      intro k hk_le
      induction k with
      | zero => exact hsurj_level0 n
      | succ k ih =>
        intro target
        have hk_le' : k ≤ n := Nat.le_of_succ_le hk_le
        let target_lo : Fin r → (Fin 2 → ZMod (ellLvl ℓ k)) := fun i b ↦ (target i b).cast
        obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := ih hk_le' target_lo
        let diff_hi : Fin r → (Fin 2 → ZMod (ellLvl ℓ (k + 1))) := target - kumVec (k + 1) h₀
        have hdiff_dvd : ∀ (i : Fin r) (b : Fin 2), ellLvl ℓ k ∣ (diff_hi i b).val := by
          intro i b
          have hc0 : ((diff_hi i b).cast : ZMod (ellLvl ℓ k)) = 0 := by
            dsimp [diff_hi]
            have hcast_sub : ((target i b - kumVec (k + 1) h₀ i b).cast : ZMod (ellLvl ℓ k)) =
                (target i b).cast - (kumVec (k + 1) h₀ i b).cast :=
              map_sub (ZMod.castHom (ellLvl_dvd_succ ℓ k) (ZMod (ellLvl ℓ k))) _ _
            rw [hcast_sub, hkumVec_compat k h₀ i b]
            have hlo := congrFun (congrFun hh₀_eq i) b
            dsimp [target_lo] at hlo
            rw [hlo, sub_self]
          rwa [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hc0
        let u : Fin r → (Fin 2 → ZMod ℓ) :=
          fun i b ↦ (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ZMod ℓ)
        obtain ⟨h₁, hh₁_mem, hh₁_eq⟩ := hsurj_level0 n u
        have hh₀_k1 : h₀ ∈ H_sub (k + 1) := hH_desc hk_le hh₀_mem
        have hh₁_k1 : h₁ ∈ H_sub (k + 1) := hH_desc hk_le hh₁_mem
        refine ⟨h₀ * h₁ ^ (ellLvl ℓ k),
          (H_sub n).mul_mem hh₀_mem ((H_sub n).pow_mem hh₁_mem _), ?_⟩
        rw [hkumVec_H_add (k + 1) _ hh₀_k1, hkumVec_H_pow (k + 1) hh₁_k1]
        have hcast_0 : ∀ (i : Fin r) (b : Fin 2),
            ((kumVec (k + 1) h₁ i b).cast : ZMod ℓ) = u i b := by
          have hdesc_kum : ∀ (m : ℕ) (i : Fin r) (b : Fin 2),
              ((kumVec m h₁ i b).cast : ZMod ℓ) = kumVec 0 h₁ i b := by
            intro m
            induction m with
            | zero => intro i b; exact ZMod.cast_id ℓ (kumVec 0 h₁ i b)
            | succ m ihm =>
              intro i b
              have hcomp : ((kumVec (m + 1) h₁ i b).cast : ZMod ℓ) =
                  (((kumVec (m + 1) h₁ i b).cast : ZMod (ellLvl ℓ m)).cast : ZMod ℓ) := by
                simp only [ZMod.cast_eq_val, ZMod.val_natCast]
                conv_lhs => rw [← Nat.div_add_mod (kumVec (m + 1) h₁ i b).val (ellLvl ℓ m)]
                push_cast
                have hm0 : ((ellLvl ℓ m : ℕ) : ZMod ℓ) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).mpr (ellLvl_dvd_zero ℓ m)
                rw [hm0, zero_mul, zero_add]
              rw [hcomp, hkumVec_compat m h₁ i b, ihm i b]
          intro i b; rw [hdesc_kum (k + 1) i b, hh₁_eq]
        have hpow_eq : (ellLvl ℓ k) • kumVec (k + 1) h₁ = diff_hi := by
          ext i b
          simp only [Pi.smul_apply, nsmul_eq_mul]
          have hc_eq := hcast_0 i b
          dsimp [u] at hc_eq; rw [ZMod.cast_eq_val] at hc_eq
          have hdvd_ell : (ℓ : ℤ) ∣
              (((kumVec (k + 1) h₁ i b).val : ℤ) -
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
            refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp ?_
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            exact sub_eq_zero.mpr hc_eq
          obtain ⟨q_z, hq_z⟩ := hdvd_ell
          have hmul_z : ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
              ((diff_hi i b).val : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
            have hdiv_z : ((ellLvl ℓ k : ℕ) : ℤ) *
                (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ) = ((diff_hi i b).val : ℤ) := by
              exact_mod_cast Nat.mul_div_cancel' (hdiff_dvd i b)
            have hpow_z : ((ellLvl ℓ k : ℕ) : ℤ) * (ℓ : ℤ) = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) := by
              exact_mod_cast (ellLvl_succ ℓ k).symm
            calc ((ellLvl ℓ k : ℕ) : ℤ) * ((kumVec (k + 1) h₁ i b).val : ℤ) -
                  ((diff_hi i b).val : ℤ)
                = ((ellLvl ℓ k : ℕ) : ℤ) *
                    (((kumVec (k + 1) h₁ i b).val : ℤ) -
                      (((diff_hi i b).val / ellLvl ℓ k : ℕ) : ℤ)) := by
                    rw [mul_sub, hdiv_z]
              _ = ((ellLvl ℓ (k + 1) : ℕ) : ℤ) * q_z := by
                    rw [hq_z, ← mul_assoc, hpow_z]
          have hzero_zmod : (((ellLvl ℓ k : ℕ) : ZMod (ellLvl ℓ (k + 1))) *
              kumVec (k + 1) h₁ i b) - diff_hi i b = 0 := by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (ellLvl ℓ (k + 1))).mpr ⟨q_z, hmul_z⟩
            push_cast at hz
            simpa only [ZMod.natCast_zmod_val] using hz
          exact sub_eq_zero.mp hzero_zmod
        rw [hpow_eq]; dsimp [diff_hi]; abel
    exact hstep_ind n le_rfl
  dsimp only
  intro n target
  obtain ⟨h, hh_H, hh_kum⟩ := hsurj_all n target
  exact ⟨h, hH_fix_tors n hh_H, fun i ↦ by rw [hkumVec_spec n h i, hh_kum]⟩


/-- **Universal Arbitrary-Tuple Bashmakov–Sah Kummer Target Realization Over `K_gauss = ℚ(i)`**:
For every integral short Weierstrass curve `E = shortWeierstrassCurve (A : ℚ) (B : ℚ)`
(`4 A³ + 27 B² ≠ 0`), every `r ≥ 1`, every `ℤ`-linearly independent `Q : Fin r → E.toAffine.Point`,
and every tuple `D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i)`, there exist a good
prime `ℓ ≥ 5` and an element `σ₁ : GK K_gauss` acting as `-I₂` on `E[ℓ]` such that every level-`n`
Kummer shift target `target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))` is realized by some
`h ∈ GK K_gauss` fixing `E[ℓ^{n+1}]` pointwise. -/
theorem exists_universal_bashmakov_sah_supply
    {A B : ℤ} [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (hΔ_AB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane)
    (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = (A : ℂ))
    (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = (B : ℂ))
    {r : ℕ} (hr : 0 < r)
    {Q : Fin r → (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point}
    (hQ : LinearIndependent ℤ Q)
    (D : ∀ i : Fin r, AnalyticPointData A B hω₁ τ hA_τ hB_τ (Q i)) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : NeZero ℓ),
      5 ≤ ℓ ∧
      let Ψ_an := analyticTorsionEquiv (D ⟨0, hr⟩) ℓ
      ∃ (σ₁ : GK K_gauss),
        (galoisTorsionRep (Ψ_an 0) (σ₁ : GQ)).val = -1 ∧
        ∀ (n : ℕ) (target : Fin r → (Fin 2 → ZMod (ellLvl ℓ n))),
          ∃ h : GK K_gauss,
            (∀ T ∈ torsionAddSubgroup
                (Affine.baseChange (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine qbar)
                (ellLvl ℓ n),
              Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                (h : GQ).toAlgHom T = T) ∧
            (∀ i : Fin r,
              Point.map (W' := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine)
                  (h : GQ).toAlgHom ((D i).divPt (ellLvl ℓ n)) =
                (D i).divPt (ellLvl ℓ n) + (Ψ_an n (target i)).1) := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  let D₀ := D i₀
  obtain ⟨L_mw, hL_mw⟩ := exists_prime_cutoff_mod_ell_indep_K_gauss hQ
  obtain ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, hℓ_mw, _, Ψ, hcompat, hspan_Ψ, hneg_Ψ, hhyp_Ψ⟩ :=
    exists_unified_span_neg_hyperbolic A B hΔ_AB L_mw
  have hℓ : ℓ.Prime := hℓ_fact.out
  obtain ⟨hspan, ⟨σ₁_gq, hσ₁_GK, hσ₁_0⟩, _⟩ :=
    transfer_unified_triple_to_analytic D₀ Ψ hcompat hspan_Ψ hneg_Ψ hhyp_Ψ
  let σ₁ : GK K_gauss := ⟨σ₁_gq, hσ₁_GK⟩
  have hsurj := bashmakov_sah_target_exists_of_span_and_neg hω₁ τ hA_τ hB_τ hr D hℓ_ge5
    (hL_mw ℓ hℓ hℓ_mw) hspan σ₁ hσ₁_0
  exact ⟨ℓ, hℓ_fact, hℓ_ne, hℓ_ge5, σ₁, hσ₁_0, hsurj⟩

end GeneralizedBashmakovSahAndRecurrence

end TruthMines.Results.EllipticHeightMatrixIndependence

end
