module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TruthMines.Results.SupersingularPadicLTranscendence.PollackHalfLogIndependence

/-!
# Complete Discrete Valuation Structure, Non-Archimedean Weierstrass Preparation over `𝒪_L⟦X⟧`,
  and Ingleton Contractive `ℚ_p`-Linear Retractions

For any prime `p` and any finite extension `L : IntermediateField ℚ_[p] ℂ_[p]`
(`[FiniteDimensional ℚ_[p] L]`):

1. Establishes `ProperSpace L` and `CompleteSpace L`, constructs a uniformizer `ϖ ∈ L` maximizing
   `{‖x‖ | x ∈ L, ‖x‖ < 1}` (`0 < ‖ϖ‖ < 1`), and proves `∀ x : L, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖ϖ‖ ^ k`,
   so every nonempty norm-bounded set of nonzero elements of `L` attains its maximum norm.
2. Defines `OLRing p L = {x : L | ‖x‖ ≤ 1}` and characterizes units of `OLRing p L` and
   `(OLRing p L)⟦X⟧` by norm `1`.
3. Proves non-archimedean Weierstrass preparation (`weierstrass_preparation_OL`) factoring any
   regular series in `(OLRing p L)⟦X⟧` into a monic distinguished polynomial times a unit power
   series, deducing open-disc root finiteness on `{|X|_p ≤ r}`.
4. Proves Ingleton's non-archimedean Hahn–Banach step (`ingleton_step_padic`) and finite-dimensional
   contractive `ℚ_[p]`-linear retraction on `ℂ_[p]` (`0 sorry`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped PowerSeries BigOperators Topology
open Filter PowerSeries TruthMines.SprungChromaticConjectures

namespace TruthMines.SupersingularPadicLTranscendence

section DiscreteValuationAndUniformizer

/-- Canonical `NormedSpace ℚ_[p] L` structure extending the `IntermediateField` module instance on
`L : IntermediateField ℚ_[p] ℂ_[p]`. -/
@[instance_reducible]
def interFieldNormedSpace (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) : NormedSpace ℚ_[p] L :=
  { (inferInstance : Module ℚ_[p] L) with
    norm_smul_le := fun q x ↦ by
      rw [Algebra.smul_def, norm_mul]
      have hq : ‖(algebraMap ℚ_[p] L q)‖ = ‖q‖ := by
        change ‖algebraMap ℚ_[p] ℂ_[p] q‖ = ‖q‖
        exact PadicComplex.norm_extends' p q
      rw [hq] }

lemma interField_properSpace (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L] :
    ProperSpace L := by
  let _ : NormedSpace ℚ_[p] L := interFieldNormedSpace p L
  exact FiniteDimensional.proper ℚ_[p] L

lemma interField_completeSpace (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L] :
    CompleteSpace L := by
  have _ : ProperSpace L := interField_properSpace p L
  infer_instance

/-- In an ultrametric normed field, `{x | 1 ≤ ‖x‖}` is open (so `{x | ‖x‖ < 1}` is closed). -/
lemma isClosed_norm_lt_one {K : Type*} [NormedField K] [IsUltrametricDist K] :
    IsClosed {x : K | ‖x‖ < 1} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  have hx1 : 1 ≤ ‖x‖ := not_lt.mp hx
  refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
  change ¬ ‖y‖ < 1
  rw [not_lt]
  have hxy : ‖x - y‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hy
  have hultra : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa only [sub_add_cancel] using IsUltrametricDist.norm_add_le_max (x - y) y
  rcases le_max_iff.mp (hx1.trans hultra) with h1 | h2
  · linarith
  · exact h2

/-- Existence of a uniformizer `ϖ ∈ L` for any finite extension `L / ℚ_[p]` inside `ℂ_[p]`:
`0 < ‖ϖ‖ < 1` and `∀ x : L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖`. -/
theorem exists_uniformizer (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L] :
    ∃ ϖ : L, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∀ x : L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖ := by
  have _ : ProperSpace L := interField_properSpace p L
  have hp : p.Prime := Fact.out
  have hpL_norm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    change ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹
    exact padicComplex_norm_p p
  have hp_pos : 0 < ‖(p : L)‖ := by
    rw [hpL_norm]
    exact inv_pos.mpr (by exact_mod_cast hp.pos)
  have hp_lt1 : ‖(p : L)‖ < 1 := by
    rw [hpL_norm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let S : Set L := {x : L | ‖(p : L)‖ ≤ ‖x‖} ∩ {x : L | ‖x‖ < 1}
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter isClosed_norm_lt_one
  have hS_sub : S ⊆ Metric.closedBall (0 : L) 1 := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact hx.2.le
  have hS_compact : IsCompact S :=
    (ProperSpace.isCompact_closedBall (0 : L) 1).of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨(p : L), le_refl ‖(p : L)‖, hp_lt1⟩
  obtain ⟨ϖ, hϖS, hϖmax⟩ := hS_compact.exists_isMaxOn hS_ne continuous_norm.continuousOn
  refine ⟨ϖ, hp_pos.trans_le hϖS.1, hϖS.2, fun x hx1 ↦ ?_⟩
  by_cases hxp : ‖(p : L)‖ ≤ ‖x‖
  · exact hϖmax ⟨hxp, hx1⟩
  · exact (lt_of_not_ge hxp).le.trans hϖS.1

/-- Discrete value group of `L`: every nonzero `x ∈ L` satisfies `‖x‖ = ‖ϖ‖ ^ k` for some `k : ℤ`. -/
theorem exists_zpow_uniformizer_norm {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} {ϖ : L}
    (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) (hϖmax : ∀ x : L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖)
    {x : L} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = ‖ϖ‖ ^ k := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖ϖ‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hϖ0.le hϖ1
  obtain ⟨N₁, hN₁⟩ := (hlim0.eventually (gt_mem_nhds hx_pos)).exists
  have hinv_gt1 : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  obtain ⟨N₂, hN₂⟩ := (tendsto_pow_atTop_atTop_of_one_lt hinv_gt1).eventually_ge_atTop ‖x‖ |>.exists
  let y : L := x * ϖ ^ N₂
  have hy_le1 : ‖y‖ ≤ 1 := by
    dsimp [y]
    rw [norm_mul, norm_pow]
    calc ‖x‖ * ‖ϖ‖ ^ N₂ ≤ (‖ϖ‖⁻¹) ^ N₂ * ‖ϖ‖ ^ N₂ :=
          mul_le_mul_of_nonneg_right hN₂ (pow_nonneg hϖ0.le N₂)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N₂ hϖ0.ne')]
  have hy_bound : ∀ m : ℕ, ‖y‖ ≤ ‖ϖ‖ ^ m → m < N₁ + N₂ := by
    intro m hm
    by_contra hge
    have hle_pow : ‖ϖ‖ ^ m ≤ ‖ϖ‖ ^ (N₁ + N₂) :=
      pow_le_pow_of_le_one hϖ0.le hϖ1.le (not_lt.mp hge)
    have hlt : ‖ϖ‖ ^ (N₁ + N₂) < ‖y‖ := by
      dsimp [y]
      rw [pow_add, norm_mul, norm_pow]
      exact mul_lt_mul_of_pos_right hN₁ (pow_pos hϖ0 N₂)
    linarith
  have hex_nat : ∃ m : ℕ, ‖y‖ = ‖ϖ‖ ^ m := by
    have hstep : ∀ B : ℕ, (∀ m : ℕ, ‖y‖ ≤ ‖ϖ‖ ^ m → m < B) → ∃ m : ℕ, ‖y‖ = ‖ϖ‖ ^ m := by
      intro B
      induction B with
      | zero =>
        intro hB
        exact absurd (hB 0 (by simpa using hy_le1)) (Nat.not_lt_zero 0)
      | succ B ih =>
        intro hB
        by_cases hleB : ‖y‖ ≤ ‖ϖ‖ ^ B
        · have hnot_succ : ¬ ‖y‖ ≤ ‖ϖ‖ ^ (B + 1) := fun hs ↦ (hB (B + 1) hs).ne rfl
          have hgt_succ : ‖ϖ‖ ^ (B + 1) < ‖y‖ := not_le.mp hnot_succ
          let z : L := y * (ϖ ^ B)⁻¹
          have hz_le1 : ‖z‖ ≤ 1 := by
            dsimp [z]
            rw [norm_mul, norm_inv, norm_pow]
            change ‖y‖ * (‖ϖ‖ ^ B)⁻¹ ≤ 1
            exact (mul_inv_le_iff₀ (pow_pos hϖ0 B)).mpr (by simpa using hleB)
          have hz_gt : ‖ϖ‖ < ‖z‖ := by
            dsimp [z]
            rw [norm_mul, norm_inv, norm_pow]
            change ‖ϖ‖ < ‖y‖ * (‖ϖ‖ ^ B)⁻¹
            rw [lt_mul_inv_iff₀ (pow_pos hϖ0 B)]
            simpa [pow_succ'] using hgt_succ
          have hz_eq1 : ‖z‖ = 1 := by
            rcases lt_or_eq_of_le hz_le1 with hlt1 | heq1
            · exact absurd (hϖmax z hlt1) hz_gt.not_ge
            · exact heq1
          refine ⟨B, ?_⟩
          dsimp [z] at hz_eq1
          rw [norm_mul, norm_inv, norm_pow] at hz_eq1
          exact (mul_inv_eq_one₀ (pow_ne_zero B hϖ0.ne')).mp hz_eq1
        · refine ih fun m hm ↦ ?_
          have hlt := hB m hm
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hltB | rfl
          · exact hltB
          · exact absurd hm hleB
    exact hstep (N₁ + N₂) hy_bound
  obtain ⟨m, hm⟩ := hex_nat
  refine ⟨(m : ℤ) - (N₂ : ℤ), ?_⟩
  dsimp [y] at hm
  rw [norm_mul, norm_pow] at hm
  rw [zpow_sub₀ hϖ0.ne', zpow_natCast, zpow_natCast, eq_div_iff (pow_ne_zero N₂ hϖ0.ne')]
  exact hm

/-- Any nonempty norm-bounded family in a finite extension `L / ℚ_[p]` containing at least one
nonzero element attains its maximum norm. -/
theorem exists_max_norm_in_interField (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {α : Type*} (x : α → L) {B : ℝ} (hbound : ∀ i : α, ‖x i‖ ≤ B)
    (hne : ∃ i : α, x i ≠ 0) :
    ∃ i₀ : α, x i₀ ≠ 0 ∧ ∀ i : α, ‖x i‖ ≤ ‖x i₀‖ := by
  obtain ⟨ϖ, hϖ0, hϖ1, hϖmax⟩ := exists_uniformizer p L
  obtain ⟨i₁, hi₁⟩ := hne
  obtain ⟨k₁, hk₁⟩ := exists_zpow_uniformizer_norm hϖ0 hϖ1 hϖmax hi₁
  have hinv_gt1 : 1 < ‖ϖ‖⁻¹ := (one_lt_inv₀ hϖ0).mpr hϖ1
  obtain ⟨N₀, hN₀⟩ :=
    (tendsto_pow_atTop_atTop_of_one_lt hinv_gt1).eventually_gt_atTop (max B 1) |>.exists
  have hk_gt : ∀ (i : α) (k : ℤ), ‖x i‖ = ‖ϖ‖ ^ k → -(N₀ : ℤ) ≤ k := by
    intro i k hik
    by_contra hlt
    push Not at hlt
    have hle1 : (‖ϖ‖⁻¹) ^ N₀ ≤ ‖ϖ‖ ^ k := by
      have h1 : (‖ϖ‖⁻¹) ^ N₀ = ‖ϖ‖ ^ (-(N₀ : ℤ)) := by
        rw [zpow_neg, zpow_natCast, inv_pow]
      rw [h1]
      exact zpow_le_zpow_right_of_le_one₀ hϖ0 hϖ1.le (by omega)
    have hltB : B < (‖ϖ‖⁻¹) ^ N₀ := (le_max_left B 1).trans_lt hN₀
    have hleB : ‖x i‖ ≤ B := hbound i
    rw [hik] at hleB
    linarith
  let P_nat (n : ℕ) : Prop := ∃ i : α, ‖x i‖ = ‖ϖ‖ ^ ((n : ℤ) - (N₀ : ℤ))
  classical
  have hP_ex : ∃ n : ℕ, P_nat n := by
    have hk₁_ge : -(N₀ : ℤ) ≤ k₁ := hk_gt i₁ k₁ hk₁
    refine ⟨Int.toNat (k₁ + (N₀ : ℤ)), i₁, ?_⟩
    have hto : ((Int.toNat (k₁ + (N₀ : ℤ)) : ℤ) - (N₀ : ℤ)) = k₁ := by omega
    rw [hto, hk₁]
  let n₀ := Nat.find hP_ex
  obtain ⟨i₀, hi₀_norm⟩ := Nat.find_spec hP_ex
  have hi₀_ne : x i₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hi₀_norm
    exact (zpow_ne_zero _ hϖ0.ne') hi₀_norm.symm
  refine ⟨i₀, hi₀_ne, fun i ↦ ?_⟩
  by_cases hxi : x i = 0
  · rw [hxi, norm_zero]
    exact norm_nonneg _
  · obtain ⟨k, hk⟩ := exists_zpow_uniformizer_norm hϖ0 hϖ1 hϖmax hxi
    have hk_ge : -(N₀ : ℤ) ≤ k := hk_gt i k hk
    let n : ℕ := Int.toNat (k + (N₀ : ℤ))
    have hn_eq : (n : ℤ) - (N₀ : ℤ) = k := by dsimp [n]; omega
    have hPn : P_nat n := ⟨i, by rw [hn_eq, hk]⟩
    have hn₀_le : n₀ ≤ n := Nat.find_min' hP_ex hPn
    rw [hk, hi₀_norm, ← hn_eq]
    exact zpow_le_zpow_right_of_le_one₀ hϖ0 hϖ1.le (by omega)

end DiscreteValuationAndUniformizer

section ValuationSubringPowerSeries

/-- The complete discrete valuation ring `𝒪_L = {x : L | ‖x‖ ≤ 1}` of an intermediate field
`L : IntermediateField ℚ_[p] ℂ_[p]`. -/
def OLRing (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) : Subring L where
  carrier := {x : L | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans (by simpa using ha)
  one_mem' := by change ‖(1 : L)‖ ≤ 1; simp
  add_mem' {a b} ha hb :=
    (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : L)‖ ≤ 1; simp
  neg_mem' {a} ha := by change ‖-a‖ ≤ 1; rwa [norm_neg]

lemma olRing_isUnit_iff {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    (x : OLRing p L) : IsUnit x ↔ ‖(x : L)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : OLRing p L) : L)‖ ≤ 1 := (u : OLRing p L).2
    have h2 : ‖(((u⁻¹ : (OLRing p L)ˣ) : OLRing p L) : L)‖ ≤ 1 := (↑(u⁻¹) : OLRing p L).2
    have hmul : ((u : OLRing p L) : L) * (((u⁻¹ : (OLRing p L)ˣ) : OLRing p L) : L) = 1 := by
      exact_mod_cast Units.mul_inv u
    have hnorm1 : ‖((u : OLRing p L) : L)‖ *
        ‖(((u⁻¹ : (OLRing p L)ˣ) : OLRing p L) : L)‖ = 1 := by
      rw [← norm_mul, hmul, norm_one]
    nlinarith [norm_nonneg ((u : OLRing p L) : L),
      norm_nonneg (((u⁻¹ : (OLRing p L)ˣ) : OLRing p L) : L)]
  · intro hx1
    have hx_ne : (x : L) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx1
      norm_num at hx1
    have hinv1 : ‖(x : L)⁻¹‖ ≤ 1 := by
      rw [norm_inv, hx1, inv_one]
    exact ⟨⟨x, ⟨(x : L)⁻¹, hinv1⟩,
      Subtype.ext (mul_inv_cancel₀ hx_ne),
      Subtype.ext (inv_mul_cancel₀ hx_ne)⟩, rfl⟩

lemma olPowerSeries_isUnit_iff {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    (f : (OLRing p L)⟦X⟧) :
    IsUnit f ↔ ‖((PowerSeries.constantCoeff f : OLRing p L) : L)‖ = 1 := by
  rw [PowerSeries.isUnit_iff_constantCoeff, olRing_isUnit_iff]

/-- Ring homomorphism embedding `𝒪_L` into `ℂ_[p]`. -/
def olToCpHom (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) :
    OLRing p L →+* ℂ_[p] :=
  L.val.toRingHom.comp (OLRing p L).subtype

@[simp]
lemma norm_olToCpHom {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    (x : OLRing p L) :
    ‖olToCpHom p L x‖ = ‖(x : L)‖ := rfl

lemma norm_olToCpHom_le_one {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    (x : OLRing p L) :
    ‖olToCpHom p L x‖ ≤ 1 := x.2

/-- Canonical ring homomorphism `(OLRing p L)⟦X⟧ →+* OpenUnitDiscSeries ℂ_[p]`. -/
def olToOpenDiscHom (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) :
    (OLRing p L)⟦X⟧ →+* OpenUnitDiscSeries ℂ_[p] where
  toFun f :=
    ⟨PowerSeries.map (olToCpHom p L) f,
      isOpenUnitDiscConvergent_of_norm_coeff_le ℂ_[p] (B := 1) fun n ↦ by
        rw [PowerSeries.coeff_map]
        exact norm_olToCpHom_le_one _⟩
  map_one' := Subtype.ext (map_one (PowerSeries.map (olToCpHom p L)))
  map_mul' f g := Subtype.ext (map_mul (PowerSeries.map (olToCpHom p L)) f g)
  map_zero' := Subtype.ext (map_zero (PowerSeries.map (olToCpHom p L)))
  map_add' f g := Subtype.ext (map_add (PowerSeries.map (olToCpHom p L)) f g)

/-- Open-disc evaluation homomorphism `(OLRing p L)⟦X⟧ →+* ℂ_[p]` at `z` (`‖z‖ < 1`). -/
def evalOLHom {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : (OLRing p L)⟦X⟧ →+* ℂ_[p] :=
  (evalDiscHom hz).comp (olToOpenDiscHom p L)

lemma norm_evalOLHom_le_one {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (f : (OLRing p L)⟦X⟧) :
    ‖evalOLHom hz f‖ ≤ 1 := by
  change ‖∑' n : ℕ, PowerSeries.coeff n (PowerSeries.map (olToCpHom p L) f) * z ^ n‖ ≤ 1
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  rw [PowerSeries.coeff_map, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz.le)
    (norm_nonneg _)).trans (by simpa using norm_olToCpHom_le_one (PowerSeries.coeff n f))

/-- Any unit `U ∈ ((OLRing p L)⟦X⟧)ˣ` has `‖U(z)‖ = 1` (hence `U(z) ≠ 0`) at every open-disc point
`z ∈ ℂ_[p]` with `‖z‖ < 1`. -/
lemma norm_evalOLHom_eq_one_of_isUnit {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} {z : ℂ_[p]} (hz : ‖z‖ < 1)
    {U : (OLRing p L)⟦X⟧} (hU : IsUnit U) :
    ‖evalOLHom hz U‖ = 1 := by
  rcases hU with ⟨u, rfl⟩
  have h1 : ‖evalOLHom hz (u : (OLRing p L)⟦X⟧)‖ ≤ 1 := norm_evalOLHom_le_one hz _
  have h2 : ‖evalOLHom hz (↑(u⁻¹) : (OLRing p L)⟦X⟧)‖ ≤ 1 := norm_evalOLHom_le_one hz _
  have hmul : evalOLHom hz (u : (OLRing p L)⟦X⟧) *
      evalOLHom hz (↑(u⁻¹) : (OLRing p L)⟦X⟧) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hprod : ‖evalOLHom hz (u : (OLRing p L)⟦X⟧)‖ *
      ‖evalOLHom hz (↑(u⁻¹) : (OLRing p L)⟦X⟧)‖ = 1 := by
    rw [← norm_mul, hmul, norm_one]
  nlinarith [norm_nonneg (evalOLHom hz (u : (OLRing p L)⟦X⟧)),
    norm_nonneg (evalOLHom hz (↑(u⁻¹) : (OLRing p L)⟦X⟧))]

lemma evalOLHom_coe_polynomial {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (W : Polynomial (OLRing p L)) :
    evalOLHom hz (W : (OLRing p L)⟦X⟧) =
      (W.map (olToCpHom p L)).eval z := by
  induction W using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    push_cast
    rw [map_add, ihP, ihQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    rw [Polynomial.coe_monomial, Polynomial.map_monomial, Polynomial.eval_monomial]
    have hmon : (PowerSeries.monomial n c : (OLRing p L)⟦X⟧) =
        PowerSeries.C c * PowerSeries.X ^ n := by
      ext m
      rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
    rw [hmon, map_mul, map_pow]
    have hC : evalOLHom hz (PowerSeries.C c) = olToCpHom p L c := by
      have hmapC : olToOpenDiscHom p L (PowerSeries.C c) = discC (olToCpHom p L c) :=
        Subtype.ext (PowerSeries.map_C (olToCpHom p L) c)
      rw [evalOLHom, RingHom.comp_apply, hmapC, evalDiscHom_C]
    have hX : evalOLHom hz (PowerSeries.X : (OLRing p L)⟦X⟧) = z := by
      have hmapX : olToOpenDiscHom p L (PowerSeries.X : (OLRing p L)⟦X⟧) = discX ℂ_[p] :=
        Subtype.ext (PowerSeries.map_X (olToCpHom p L))
      rw [evalOLHom, RingHom.comp_apply, hmapX, evalDiscHom_X]
    rw [hC, hX]

private def shiftOL {R : Type*} [CommRing R] (N : ℕ) (h : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + N) h

private def truncOL {R : Type*} [CommRing R] (N : ℕ) (h : R⟦X⟧) : Polynomial R :=
  ∑ n ∈ Finset.range N, Polynomial.monomial n (PowerSeries.coeff n h)

private lemma truncOL_coeff {R : Type*} [CommRing R] (N : ℕ) (h : R⟦X⟧) (n : ℕ) :
    (truncOL N h).coeff n = if n < N then PowerSeries.coeff n h else 0 := by
  unfold truncOL
  simp [Polynomial.coeff_monomial]

private lemma truncOL_add_X_pow_mul_shiftOL {R : Type*} [CommRing R] (N : ℕ) (h : R⟦X⟧) :
    ((truncOL N h : Polynomial R) : R⟦X⟧) + PowerSeries.X ^ N * shiftOL N h = h := by
  ext n
  rw [map_add, Polynomial.coeff_coe, truncOL_coeff, PowerSeries.coeff_X_pow_mul']
  by_cases hn : n < N
  · have hnot : ¬ N ≤ n := not_le.mpr hn
    simp [hn, hnot]
  · have hle : N ≤ n := not_lt.mp hn
    simp only [hn, ite_false, hle, ite_true, zero_add, shiftOL, PowerSeries.coeff_mk,
      Nat.sub_add_cancel hle]

private lemma shiftOL_X_pow_mul {R : Type*} [CommRing R] (N : ℕ) (q : R⟦X⟧) :
    shiftOL N (PowerSeries.X ^ N * q) = q := by
  ext n
  simp [shiftOL, PowerSeries.coeff_X_pow_mul]

private lemma shiftOL_add {R : Type*} [CommRing R] (N : ℕ) (f g : R⟦X⟧) :
    shiftOL N (f + g) = shiftOL N f + shiftOL N g := by
  ext n
  simp [shiftOL]

private def weierstrassTermSeries {R : Type*} [CommRing R] (N : ℕ) (f₀ v₁ : R⟦X⟧) :
    ℕ → R⟦X⟧
  | 0 => 1
  | k + 1 => -shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))

private lemma weierstrassTermSeries_succ {R : Type*} [CommRing R] (N : ℕ) (f₀ v₁ : R⟦X⟧) (k : ℕ) :
    weierstrassTermSeries N f₀ v₁ (k + 1) =
      -shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k)) := rfl

private lemma weierstrassTermSeries_telescope {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    (φ : R⟦X⟧ →+ A) (N : ℕ) (f₀ v₁ : R⟦X⟧) (M : ℕ) :
    (∑ k ∈ Finset.range (M + 1),
      (φ (weierstrassTermSeries N f₀ v₁ k) +
        φ (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))))) =
    φ 1 + φ (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ M))) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one]
    rfl
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, weierstrassTermSeries_succ, map_neg]
    abel

private lemma weierstrass_poly_algebra {R : Type*} [CommRing R] [Nontrivial R]
    (N : ℕ) (f f₀ f₁ v₁ u : R⟦X⟧)
    (hf_split : f₀ + PowerSeries.X ^ N * f₁ = f)
    (hf₁_v₁ : f₁ * v₁ = 1)
    (hu_eq : u + shiftOL N (f₀ * (v₁ * u)) = 1) :
    let W : Polynomial R := Polynomial.X ^ N + truncOL N (f * (v₁ * u))
    (W : R⟦X⟧) = f * (v₁ * u) ∧
    W.Monic ∧ W.natDegree = N ∧
    (∀ i < N, W.coeff i = PowerSeries.coeff i (f₀ * (v₁ * u))) ∧
    PowerSeries.coeff N (f₀ * (v₁ * u)) +
      PowerSeries.constantCoeff f₁ * PowerSeries.constantCoeff (v₁ * u) = 1 := by
  intro W
  have hfq_expand : f * (v₁ * u) = f₀ * (v₁ * u) + PowerSeries.X ^ N * u := by
    rw [← hf_split, add_mul, mul_assoc, ← mul_assoc f₁ v₁ u, hf₁_v₁, one_mul]
  have hshift_fq : shiftOL N (f * (v₁ * u)) = 1 := by
    rw [hfq_expand, shiftOL_add, shiftOL_X_pow_mul, add_comm]
    exact hu_eq
  have hW_coe : (W : R⟦X⟧) = f * (v₁ * u) := by
    have hsplit_fq := truncOL_add_X_pow_mul_shiftOL N (f * (v₁ * u))
    rw [hshift_fq, mul_one, add_comm] at hsplit_fq
    dsimp [W]
    push_cast
    exact hsplit_fq
  have htrunc_lt : ∀ i ≥ N, (truncOL N (f * (v₁ * u))).coeff i = 0 := by
    intro i hi
    rw [truncOL_coeff, ite_eq_right (not_lt.mpr hi)]
  have hW_coeff_lt : ∀ i < N, W.coeff i = PowerSeries.coeff i (f₀ * (v₁ * u)) := by
    intro i hi
    dsimp [W]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hi.ne, zero_add,
      truncOL_coeff, ite_eq_left hi, hfq_expand, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (not_le.mpr hi), add_zero]
  have hW_deg_le : W.natDegree ≤ N := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    dsimp [W]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hi.ne', zero_add,
      htrunc_lt i hi.le]
  have hW_coeff_N : W.coeff N = 1 := by
    dsimp [W]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, htrunc_lt N le_rfl, add_zero]
  have hW_natDeg : W.natDegree = N :=
    le_antisymm hW_deg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hW_coeff_N]; exact one_ne_zero))
  have hW_monic : W.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hW_natDeg, hW_coeff_N]
  have hcoeffN : PowerSeries.coeff N (f * (v₁ * u)) = 1 := by
    rw [← hW_coe, Polynomial.coeff_coe, hW_coeff_N]
  rw [hfq_expand, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    at hcoeffN
  have hu0_eq : u = f₁ * (v₁ * u) := by
    rw [← mul_assoc, hf₁_v₁, one_mul]
  have hu0_const :
      PowerSeries.coeff 0 u =
        PowerSeries.constantCoeff f₁ * PowerSeries.constantCoeff (v₁ * u) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact (congrArg PowerSeries.constantCoeff hu0_eq).trans (map_mul _ _ _)
  rw [hu0_const] at hcoeffN
  exact ⟨hW_coe, hW_monic, hW_natDeg, hW_coeff_lt, hcoeffN⟩

private lemma exists_fixed_point_contraction (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (N : ℕ) (f₀ v₁ : (OLRing p L)⟦X⟧) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf₀_bound : ∀ n : ℕ, ‖((PowerSeries.coeff n f₀ : OLRing p L) : L)‖ ≤ ρ) :
    ∃ u : (OLRing p L)⟦X⟧, u + shiftOL N (f₀ * (v₁ * u)) = 1 := by
  have _ : CompleteSpace L := interField_completeSpace p L
  have hopT_bound : ∀ (w : (OLRing p L)⟦X⟧) {B : ℝ}, 0 ≤ B →
      (∀ n : ℕ, ‖((PowerSeries.coeff n w : OLRing p L) : L)‖ ≤ B) →
      ∀ n : ℕ, ‖((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * w))) : OLRing p L) : L)‖ ≤ ρ * B := by
    intro w B hB hw n
    have hvu : ∀ m : ℕ, ‖((PowerSeries.coeff m (v₁ * w) : OLRing p L) : L)‖ ≤ B := by
      intro m
      rw [PowerSeries.coeff_mul]
      push_cast
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun ij _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul (PowerSeries.coeff ij.1 v₁).2 (hw ij.2) (norm_nonneg _) zero_le_one).trans
        (one_mul B).le
    dsimp [shiftOL]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    push_cast
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hρ0 hB) fun ij _ ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hf₀_bound ij.1) (hvu ij.2) (norm_nonneg _) hρ0
  have hterm_bound : ∀ k n : ℕ,
      ‖((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L)‖ ≤ ρ ^ k := by
    intro k
    induction k with
    | zero =>
      intro n
      rw [pow_zero]
      exact (PowerSeries.coeff n (1 : (OLRing p L)⟦X⟧)).2
    | succ k ih =>
      intro n
      change ‖((PowerSeries.coeff n (-shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))) :
        OLRing p L) : L)‖ ≤ ρ ^ (k + 1)
      rw [map_neg, pow_succ']
      push_cast
      rw [norm_neg]
      exact hopT_bound (weierstrassTermSeries N f₀ v₁ k) (pow_nonneg hρ0 k) ih n
  have hterm_summable : ∀ n : ℕ,
      Summable (fun k : ℕ ↦
        ((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L)) :=
    fun n ↦ Summable.of_norm_bounded (summable_geometric_of_lt_one hρ0 hρ1) (hterm_bound · n)
  have huCoeff_le1 : ∀ n : ℕ,
      ‖∑' k : ℕ, ((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L)‖ ≤ 1 := by
    intro n
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k ↦ ?_
    exact (hterm_bound k n).trans (pow_le_one₀ hρ0 hρ1.le)
  let u : (OLRing p L)⟦X⟧ := PowerSeries.mk fun n ↦ ⟨_, huCoeff_le1 n⟩
  refine ⟨u, ?_⟩
  have hu_hasSum : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦
        ((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L))
        ((PowerSeries.coeff n u : OLRing p L) : L) := by
    intro n
    dsimp [u]
    rw [PowerSeries.coeff_mk]
    exact (hterm_summable n).hasSum
  have hexpand : ∀ (w : (OLRing p L)⟦X⟧) (n : ℕ),
      ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * w))) : OLRing p L) : L) =
        ∑ ij ∈ Finset.antidiagonal (n + N),
          ((PowerSeries.coeff ij.1 (f₀ * v₁) : OLRing p L) : L) *
            ((PowerSeries.coeff ij.2 w : OLRing p L) : L) := by
    intro w n
    dsimp [shiftOL]
    rw [PowerSeries.coeff_mk, ← mul_assoc, PowerSeries.coeff_mul]
    push_cast
    rfl
  have hopT_u_hasSum : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦
        ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))) :
          OLRing p L) : L))
        ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * u))) : OLRing p L) : L) := by
    intro n
    simp_rw [hexpand _ n]
    exact hasSum_sum fun ij _ ↦ (hu_hasSum ij.2).mul_left _
  apply PowerSeries.ext
  intro n
  apply Subtype.ext
  have hadd_L : ((PowerSeries.coeff n (u + shiftOL N (f₀ * (v₁ * u))) : OLRing p L) : L) =
      ((PowerSeries.coeff n u : OLRing p L) : L) +
        ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * u))) : OLRing p L) : L) := by
    rw [map_add]; rfl
  rw [hadd_L]
  have hsum1 := (hu_hasSum n).add (hopT_u_hasSum n)
  let coeffLHom : (OLRing p L)⟦X⟧ →+ L :=
    (OLRing p L).subtype.toAddMonoidHom.comp (PowerSeries.coeff n).toAddMonoidHom
  have htelescope : ∀ M : ℕ,
      (∑ k ∈ Finset.range (M + 1),
        (((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L) +
          ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))) :
            OLRing p L) : L))) =
      ((PowerSeries.coeff n (1 : (OLRing p L)⟦X⟧) : OLRing p L) : L) +
        ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ M))) :
          OLRing p L) : L) :=
    weierstrassTermSeries_telescope coeffLHom N f₀ v₁
  have hlim_tail : Tendsto
      (fun M : ℕ ↦
        ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ M))) :
          OLRing p L) : L)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun M ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    have hb := hopT_bound (weierstrassTermSeries N f₀ v₁ M) (pow_nonneg hρ0 M) (hterm_bound M) n
    exact hb.trans (mul_le_of_le_one_left (pow_nonneg hρ0 M) hρ1.le)
  have hlim_partial : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.range (M + 1),
        (((PowerSeries.coeff n (weierstrassTermSeries N f₀ v₁ k) : OLRing p L) : L) +
          ((PowerSeries.coeff n (shiftOL N (f₀ * (v₁ * weierstrassTermSeries N f₀ v₁ k))) :
            OLRing p L) : L)))
      atTop (𝓝 (((PowerSeries.coeff n (1 : (OLRing p L)⟦X⟧) : OLRing p L) : L))) := by
    have hadd0 :=
      (tendsto_const_nhds (x := ((PowerSeries.coeff n (1 : (OLRing p L)⟦X⟧) : OLRing p L) : L))).add
        hlim_tail
    rw [add_zero] at hadd0
    exact hadd0.congr fun M ↦ (htelescope M).symm
  have hlim_sum := hsum1.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hlim_sum hlim_partial

private lemma weierstrass_prep_of_deg (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (f : (OLRing p L)⟦X⟧) (N : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hN_eq1 : ‖((PowerSeries.coeff N f : OLRing p L) : L)‖ = 1)
    (hltN : ∀ n < N, ‖((PowerSeries.coeff n f : OLRing p L) : L)‖ ≤ ρ) :
    ∃ (U : (OLRing p L)⟦X⟧) (W : Polynomial (OLRing p L)),
      IsUnit U ∧ W.Monic ∧ W.natDegree = N ∧
      (∀ i < N, ‖((W.coeff i : OLRing p L) : L)‖ < 1) ∧
      f = U * (W : (OLRing p L)⟦X⟧) := by
  have hf₀_bound : ∀ n : ℕ,
      ‖((PowerSeries.coeff n ((truncOL N f : Polynomial (OLRing p L)) : (OLRing p L)⟦X⟧) :
        OLRing p L) : L)‖ ≤ ρ := by
    intro n
    rw [Polynomial.coeff_coe, truncOL_coeff]
    by_cases hn : n < N
    · rw [ite_eq_left hn]
      exact hltN n hn
    · rw [ite_eq_right hn]
      change ‖(0 : L)‖ ≤ ρ
      rw [norm_zero]
      exact hρ0
  have hf₁_unit : IsUnit (shiftOL N f) := by
    rw [olPowerSeries_isUnit_iff]
    simpa [shiftOL] using hN_eq1
  obtain ⟨u, hu_fixed⟩ :=
    exists_fixed_point_contraction p L N
      ((truncOL N f : Polynomial (OLRing p L)) : (OLRing p L)⟦X⟧)
      (↑(hf₁_unit.unit⁻¹)) hρ0 hρ1 hf₀_bound
  -- Abstract `f₀`, `f₁`, `v₁` via `have` so tactics never unfold `Nat.find` or `hf₁_unit.unit⁻¹`!
  have hfinish : ∀ (f₀ f₁ v₁ : (OLRing p L)⟦X⟧),
      f₀ + PowerSeries.X ^ N * f₁ = f →
      (∀ n : ℕ, ‖((PowerSeries.coeff n f₀ : OLRing p L) : L)‖ ≤ ρ) →
      ‖((PowerSeries.constantCoeff f₁ : OLRing p L) : L)‖ = 1 →
      f₁ * v₁ = 1 →
      u + shiftOL N (f₀ * (v₁ * u)) = 1 →
      ∃ (U : (OLRing p L)⟦X⟧) (W : Polynomial (OLRing p L)),
        IsUnit U ∧ W.Monic ∧ W.natDegree = N ∧
        (∀ i < N, ‖((W.coeff i : OLRing p L) : L)‖ < 1) ∧
        f = U * (W : (OLRing p L)⟦X⟧) := by
    intro f₀ f₁ v₁ hf_split hf₀_b hf₁0_norm1 hf₁_v₁ hu_eq
    have _ : Nontrivial (OLRing p L) :=
      ⟨⟨0, 1, fun h01 ↦ by
        have hnorm : ‖((0 : OLRing p L) : L)‖ = ‖((1 : OLRing p L) : L)‖ :=
          congrArg (fun r : OLRing p L ↦ ‖(r : L)‖) h01
        simp only [ZeroMemClass.coe_zero, OneMemClass.coe_one, norm_zero, norm_one] at hnorm
        norm_num at hnorm⟩⟩
    obtain ⟨hW_coe, hW_monic, hW_natDeg, hW_coeff_lt, hcoeffN⟩ :=
      weierstrass_poly_algebra N f f₀ f₁ v₁ u hf_split hf₁_v₁ hu_eq
    have hf₀q_bound : ∀ m : ℕ,
        ‖((PowerSeries.coeff m (f₀ * (v₁ * u)) : OLRing p L) : L)‖ ≤ ρ := by
      intro m
      rw [PowerSeries.coeff_mul]
      push_cast
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun ij _ ↦ ?_
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (PowerSeries.coeff ij.2 (v₁ * u)).2 (norm_nonneg _)).trans
        (by simpa using hf₀_b ij.1)
    have hW_small : ∀ i < N,
        ‖(((Polynomial.X ^ N + truncOL N (f * (v₁ * u))).coeff i : OLRing p L) : L)‖ < 1 := by
      intro i hi
      rw [hW_coeff_lt i hi]
      exact (hf₀q_bound i).trans_lt hρ1
    have hq_unit : IsUnit (v₁ * u) := by
      rw [olPowerSeries_isUnit_iff]
      have h1L : ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L) +
          ((PowerSeries.constantCoeff f₁ : OLRing p L) : L) *
            ((PowerSeries.constantCoeff (v₁ * u) : OLRing p L) : L) = 1 := by
        exact_mod_cast hcoeffN
      have herr_lt : ‖((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)‖ < 1 :=
        (hf₀q_bound N).trans_lt hρ1
      have hprod_norm1 :
          ‖((PowerSeries.constantCoeff f₁ : OLRing p L) : L) *
            ((PowerSeries.constantCoeff (v₁ * u) : OLRing p L) : L)‖ = 1 := by
        have hsub : ((PowerSeries.constantCoeff f₁ : OLRing p L) : L) *
            ((PowerSeries.constantCoeff (v₁ * u) : OLRing p L) : L) =
            1 - ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L) :=
          eq_sub_iff_add_eq'.mpr h1L
        rw [hsub]
        have hle : ‖(1 : L) - ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)‖ ≤ 1 := by
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max 1
            (-((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L))).trans ?_
          rw [norm_one, norm_neg]
          exact max_le le_rfl herr_lt.le
        have hge : 1 ≤ ‖(1 : L) - ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)‖ := by
          have hu1 : ‖(1 : L)‖ ≤
              max ‖(1 : L) - ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)‖
                ‖((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)‖ := by
            simpa only [sub_add_cancel] using
              IsUltrametricDist.norm_add_le_max
                ((1 : L) - ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L))
                ((PowerSeries.coeff N (f₀ * (v₁ * u)) : OLRing p L) : L)
          rw [norm_one] at hu1
          rcases le_max_iff.mp hu1 with h1 | h2
          · exact h1
          · linarith
        exact le_antisymm hle hge
      rw [norm_mul, hf₁0_norm1, one_mul] at hprod_norm1
      exact hprod_norm1
    have hmul_inv : ∀ (a b c : (OLRing p L)⟦X⟧), b * c = 1 → a = c * (a * b) := by
      intro a b c hbc
      calc a = a * (b * c) := by rw [hbc, mul_one]
        _ = (a * b) * c := (mul_assoc a b c).symm
        _ = c * (a * b) := mul_comm _ _
    refine ⟨↑(hq_unit.unit⁻¹), Polynomial.X ^ N + truncOL N (f * (v₁ * u)),
      hq_unit.unit⁻¹.isUnit, hW_monic, hW_natDeg, hW_small, ?_⟩
    rw [hW_coe]
    exact hmul_inv f (v₁ * u) (↑(hq_unit.unit⁻¹)) hq_unit.mul_val_inv
  exact hfinish _ _ _ (truncOL_add_X_pow_mul_shiftOL N f) hf₀_bound
    (by simpa [shiftOL] using hN_eq1) hf₁_unit.mul_val_inv hu_fixed

/-- **1-Variable Weierstrass Preparation over `(OLRing p L)⟦X⟧`** (`0 sorry`):
for any finite extension `L / ℚ_[p]` inside `ℂ_[p]` and any `f ∈ (OLRing p L)⟦X⟧` having at least
one unit coefficient (`∃ n, ‖coeff n f‖ = 1`), let `N` be the least such index; then
`f = U * (W : (OLRing p L)⟦X⟧)` for a unit `U ∈ ((OLRing p L)⟦X⟧)ˣ` and a monic polynomial
`W : Polynomial (OLRing p L)` of degree `N` whose coefficients below `N` all have norm `< 1`. -/
theorem olPowerSeries_weierstrass_prep (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (f : (OLRing p L)⟦X⟧)
    (hunit : ∃ n : ℕ, ‖((PowerSeries.coeff n f : OLRing p L) : L)‖ = 1) :
    letI := Classical.decPred fun n : ℕ ↦
      ‖((PowerSeries.coeff n f : OLRing p L) : L)‖ = 1
    let N := Nat.find hunit
    ∃ (U : (OLRing p L)⟦X⟧) (W : Polynomial (OLRing p L)),
      IsUnit U ∧ W.Monic ∧ W.natDegree = N ∧
      (∀ i < N, ‖((W.coeff i : OLRing p L) : L)‖ < 1) ∧
      f = U * (W : (OLRing p L)⟦X⟧) := by
  classical
  obtain ⟨ϖ, hϖ0, hϖ1, hϖmax⟩ := exists_uniformizer p L
  exact weierstrass_prep_of_deg p L f (Nat.find hunit) hϖ0.le hϖ1 (Nat.find_spec hunit)
    fun n hn ↦ hϖmax _ (lt_of_le_of_ne (PowerSeries.coeff n f).2 (Nat.find_min hunit hn))

/-- Root localization, open-disc zero equivalence, and constant-term product formula for a
Weierstrass-prepared power series `f = U * W` over `𝒪_L⟦X⟧` (`0 sorry`). -/
theorem weierstrass_poly_roots_and_eval {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]}
    {f U : (OLRing p L)⟦X⟧} {W : Polynomial (OLRing p L)} {N : ℕ}
    (hU : IsUnit U) (hW_monic : W.Monic) (hW_deg : W.natDegree = N)
    (hW_small : ∀ i < N, ‖((W.coeff i : OLRing p L) : L)‖ < 1)
    (hf : f = U * (W : (OLRing p L)⟦X⟧)) :
    let W_Cp : Polynomial ℂ_[p] := W.map (olToCpHom p L)
    W_Cp.Monic ∧ W_Cp.natDegree = N ∧
    (∀ α : ℂ_[p], W_Cp.IsRoot α → ‖α‖ < 1) ∧
    (∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), evalOLHom hz f = 0 ↔ W_Cp.eval z = 0) ∧
    ‖olToCpHom p L (PowerSeries.constantCoeff f)‖ = (W_Cp.roots.map (‖·‖)).prod := by
  intro W_Cp
  have hWCp_monic : W_Cp.Monic := hW_monic.map (olToCpHom p L)
  have hinj_ol : Function.Injective (olToCpHom p L) :=
    fun x y h ↦ Subtype.ext (Subtype.ext h)
  have hWCp_deg : W_Cp.natDegree = N := by
    dsimp [W_Cp]
    rw [Polynomial.natDegree_map_eq_of_injective hinj_ol, hW_deg]
  have hroots_lt1 : ∀ α : ℂ_[p], W_Cp.IsRoot α → ‖α‖ < 1 := by
    intro α hα
    by_contra hge1
    have h1 : 1 ≤ ‖α‖ := not_lt.mp hge1
    have hN_ne : N ≠ 0 := by
      rintro rfl
      have hW1 : W_Cp = 1 := Polynomial.eq_one_of_monic_natDegree_zero hWCp_monic hWCp_deg
      rw [Polynomial.IsRoot, hW1, Polynomial.eval_one] at hα
      exact one_ne_zero hα
    have hsum_eq : α ^ N = -(∑ i ∈ Finset.range N, W_Cp.coeff i * α ^ i) := by
      have hev : W_Cp.eval α = 0 := hα
      rw [Polynomial.eval_eq_sum_range, hWCp_deg, Finset.sum_range_succ,
        show W_Cp.coeff N = 1 by rw [← hWCp_deg]; exact hWCp_monic.leadingCoeff, one_mul] at hev
      linear_combination hev
    have hlt_norm : ‖∑ i ∈ Finset.range N, W_Cp.coeff i * α ^ i‖ < ‖α‖ ^ N := by
      have hpos : 0 < N := Nat.pos_of_ne_zero hN_ne
      have hα_pos : 0 < ‖α‖ := zero_lt_one.trans_le h1
      -- Each term `i < N` has `‖W_Cp.coeff i * α ^ i‖ < ‖α‖ ^ N`.
      by_cases hex : ∃ i ∈ Finset.range N, W_Cp.coeff i * α ^ i ≠ 0
      · obtain ⟨i₀, hi₀, hmax⟩ :=
          Finset.exists_max_image (Finset.range N) (fun i ↦ ‖W_Cp.coeff i * α ^ i‖)
            ⟨0, Finset.mem_range.mpr hpos⟩
        have hle_max : ‖∑ i ∈ Finset.range N, W_Cp.coeff i * α ^ i‖ ≤
            ‖W_Cp.coeff i₀ * α ^ i₀‖ :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
        have hi₀_lt : i₀ < N := Finset.mem_range.mp hi₀
        have hci₀_lt : ‖W_Cp.coeff i₀‖ < 1 := by
          dsimp [W_Cp]
          rw [Polynomial.coeff_map, norm_olToCpHom]
          exact hW_small i₀ hi₀_lt
        have hpow_le : ‖α‖ ^ i₀ ≤ ‖α‖ ^ N := pow_le_pow_right₀ h1 hi₀_lt.le
        calc ‖∑ i ∈ Finset.range N, W_Cp.coeff i * α ^ i‖
            ≤ ‖W_Cp.coeff i₀‖ * ‖α‖ ^ i₀ := by rwa [norm_mul, norm_pow] at hle_max
          _ < 1 * ‖α‖ ^ i₀ := mul_lt_mul_of_pos_right hci₀_lt (pow_pos hα_pos i₀)
          _ ≤ ‖α‖ ^ N := by rw [one_mul]; exact hpow_le
      · push Not at hex
        rw [Finset.sum_eq_zero hex, norm_zero]
        exact pow_pos hα_pos N
    have heq_norm : ‖α‖ ^ N = ‖∑ i ∈ Finset.range N, W_Cp.coeff i * α ^ i‖ := by
      rw [← norm_pow, hsum_eq, norm_neg]
    linarith
  have heval_iff : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), evalOLHom hz f = 0 ↔ W_Cp.eval z = 0 := by
    intro z hz
    rw [hf, map_mul, evalOLHom_coe_polynomial, mul_eq_zero]
    have hU_ne : evalOLHom hz U ≠ 0 := by
      intro h0
      have h1 := norm_evalOLHom_eq_one_of_isUnit hz hU
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact ⟨fun h ↦ h.resolve_left hU_ne, Or.inr⟩
  have hconst_prod :
      ‖olToCpHom p L (PowerSeries.constantCoeff f)‖ = (W_Cp.roots.map (‖·‖)).prod := by
    have hf0 : PowerSeries.constantCoeff f =
        PowerSeries.constantCoeff U * W.coeff 0 := by
      rw [hf, map_mul, Polynomial.constantCoeff_coe]
    rw [hf0, map_mul, norm_mul]
    have hU0 : ‖olToCpHom p L (PowerSeries.constantCoeff U)‖ = 1 :=
      (olPowerSeries_isUnit_iff U).mp hU
    rw [hU0, one_mul]
    have hev0 : W_Cp.eval 0 = olToCpHom p L (W.coeff 0) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      dsimp [W_Cp]
      rw [Polynomial.coeff_map]
    rw [← hev0]
    have hsplit := (IsAlgClosed.splits W_Cp).eq_prod_roots_of_monic hWCp_monic
    conv_lhs => rw [hsplit]
    -- Prove `‖(s.map (fun x ↦ X - C x)).prod.eval 0‖ = (s.map (‖·‖)).prod` by Multiset induction!
    have hms : ∀ s : Multiset ℂ_[p],
        ‖(s.map (fun x : ℂ_[p] ↦ Polynomial.X - Polynomial.C x)).prod.eval 0‖ =
          (s.map (fun x : ℂ_[p] ↦ ‖x‖)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp [Polynomial.eval_mul, norm_mul, ih]
    exact hms W_Cp.roots
  exact ⟨hWCp_monic, hWCp_deg, hroots_lt1, heval_iff, hconst_prod⟩

end ValuationSubringPowerSeries

section IngletonHahnBanach

lemma padicComplex_norm_smul {p : ℕ} [Fact p.Prime] (q : ℚ_[p]) (x : ℂ_[p]) :
    ‖q • x‖ = ‖q‖ * ‖x‖ := by
  rw [Algebra.smul_def, norm_mul]
  exact congrArg (· * ‖x‖) (PadicComplex.norm_extends' p q)

/-- Single-step Ingleton ultrametric Hahn–Banach extension over `ℚ_[p]`: any contractive
`ℚ_[p]`-linear functional `π : H →ₗ[ℚ_[p]] ℚ_[p]` (`∀ h : H, ‖π h‖ ≤ ‖(h : ℂ_[p])‖`) on a submodule
`H ≤ ℂ_[p]` extends contractively to `H ⊔ (ℚ_[p] ∙ e)` for any `e : ℂ_[p]`. -/
lemma ingleton_step_padic (p : ℕ) [Fact p.Prime]
    (H : Submodule ℚ_[p] ℂ_[p]) (π : H →ₗ[ℚ_[p]] ℚ_[p])
    (hπ : ∀ h : H, ‖π h‖ ≤ ‖(h : ℂ_[p])‖) (e : ℂ_[p]) :
    ∃ π' : ↥(H ⊔ Submodule.span ℚ_[p] {e}) →ₗ[ℚ_[p]] ℚ_[p],
      (∀ (h : ℂ_[p]) (hh : h ∈ H) (hh' : h ∈ H ⊔ Submodule.span ℚ_[p] {e}),
        π' ⟨h, hh'⟩ = π ⟨h, hh⟩) ∧
      (∀ v : ↥(H ⊔ Submodule.span ℚ_[p] {e}), ‖π' v‖ ≤ ‖(v : ℂ_[p])‖) := by
  classical
  by_cases heH : e ∈ H
  · have hsup : H ⊔ Submodule.span ℚ_[p] {e} = H :=
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem e H).mpr heH)
    refine ⟨π.comp (Submodule.inclusion hsup.le), fun h hh hh' ↦ rfl,
      fun v ↦ hπ ⟨v.1, hsup.le v.2⟩⟩
  · -- Nonempty intersection of ultrametric closed balls `closedBall (π h) ‖e - h‖` in `ℚ_[p]`.
    let ballAt (h : H) : Set ℚ_[p] := Metric.closedBall (π h) ‖e - (h : ℂ_[p])‖
    have hdir : Directed (fun s₁ s₂ : Set ℚ_[p] ↦ s₁ ⊇ s₂) ballAt := by
      intro h₁ h₂
      by_cases hle : ‖e - (h₁ : ℂ_[p])‖ ≤ ‖e - (h₂ : ℂ_[p])‖
      · refine ⟨h₁, Set.Subset.rfl, fun x hx ↦ ?_⟩
        simp only [ballAt, Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        have hdiff : ‖π h₁ - π h₂‖ ≤ ‖e - (h₂ : ℂ_[p])‖ := by
          rw [← map_sub]
          have htri := IsUltrametricDist.norm_add_le_max (e - (h₂ : ℂ_[p])) (-(e - (h₁ : ℂ_[p])))
          rw [norm_neg, show (e - (h₂ : ℂ_[p])) + -(e - (h₁ : ℂ_[p])) =
            ((h₁ - h₂ : H) : ℂ_[p]) by push_cast; ring] at htri
          exact (hπ (h₁ - h₂)).trans (htri.trans (le_of_eq (max_eq_left hle)))
        calc ‖x - π h₂‖ = ‖(x - π h₁) + (π h₁ - π h₂)‖ := by ring_nf
          _ ≤ max ‖x - π h₁‖ ‖π h₁ - π h₂‖ :=
              IsUltrametricDist.norm_add_le_max (x - π h₁) (π h₁ - π h₂)
          _ ≤ ‖e - (h₂ : ℂ_[p])‖ := max_le (hx.trans hle) hdiff
      · have hle' : ‖e - (h₂ : ℂ_[p])‖ ≤ ‖e - (h₁ : ℂ_[p])‖ := (not_le.mp hle).le
        refine ⟨h₂, fun x hx ↦ ?_, Set.Subset.rfl⟩
        simp only [ballAt, Metric.mem_closedBall, dist_eq_norm] at hx ⊢
        have hdiff : ‖π h₂ - π h₁‖ ≤ ‖e - (h₁ : ℂ_[p])‖ := by
          rw [← map_sub]
          have htri := IsUltrametricDist.norm_add_le_max (e - (h₁ : ℂ_[p])) (-(e - (h₂ : ℂ_[p])))
          rw [norm_neg, show (e - (h₁ : ℂ_[p])) + -(e - (h₂ : ℂ_[p])) =
            ((h₂ - h₁ : H) : ℂ_[p]) by push_cast; ring] at htri
          exact (hπ (h₂ - h₁)).trans (htri.trans (le_of_eq (max_eq_left hle')))
        calc ‖x - π h₁‖ = ‖(x - π h₂) + (π h₂ - π h₁)‖ := by ring_nf
          _ ≤ max ‖x - π h₂‖ ‖π h₂ - π h₁‖ :=
              IsUltrametricDist.norm_add_le_max (x - π h₂) (π h₂ - π h₁)
          _ ≤ ‖e - (h₁ : ℂ_[p])‖ := max_le (hx.trans hle') hdiff
    have hne_each : ∀ h : H, (ballAt h).Nonempty := fun h ↦
      ⟨π h, by simp [ballAt, norm_nonneg]⟩
    have hcomp_each : ∀ h : H, IsCompact (ballAt h) := fun h ↦
      ProperSpace.isCompact_closedBall _ _
    have hclosed_each : ∀ h : H, IsClosed (ballAt h) := fun h ↦
      Metric.isClosed_closedBall
    obtain ⟨c, hc⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        ballAt hdir hne_each hcomp_each hclosed_each
    have hc_bound : ∀ h : H, ‖c - π h‖ ≤ ‖e - (h : ℂ_[p])‖ := by
      intro h
      have hmem := Set.mem_iInter.mp hc h
      simpa [ballAt, Metric.mem_closedBall, dist_eq_norm] using hmem
    have hdisj : Disjoint H (Submodule.span ℚ_[p] {e}) := by
      rw [Submodule.disjoint_def]
      intro x hxH hxe
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hxe
      by_cases hq : q = 0
      · simp [hq]
      · exact absurd ((Submodule.smul_mem_iff H hq).mp hxH) heH
    let φ : (H × ℚ_[p]) →ₗ[ℚ_[p]] ↥(H ⊔ Submodule.span ℚ_[p] {e}) :=
      { toFun := fun hq ↦ ⟨(hq.1 : ℂ_[p]) + hq.2 • e,
          Submodule.add_mem_sup hq.1.2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))⟩
        map_add' := fun x y ↦ by ext; push_cast; simp [add_smul]; ring
        map_smul' := fun r x ↦ by
          ext; push_cast
          simp [Algebra.smul_def]
          ring }
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨h₁, q₁⟩ ⟨h₂, q₂⟩ heq
        have hv : (h₁ : ℂ_[p]) + q₁ • e = (h₂ : ℂ_[p]) + q₂ • e := congrArg Subtype.val heq
        have hsub : (h₁ - h₂ : H).1 = (q₂ - q₁) • e := by
          push_cast; rw [sub_smul]; linear_combination hv
        have hmem_span : (h₁ - h₂ : H).1 ∈ Submodule.span ℚ_[p] {e} := by
          rw [hsub]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
        have hzero : (h₁ - h₂ : H).1 = 0 :=
          Submodule.disjoint_def.mp hdisj _ (h₁ - h₂).2 hmem_span
        have hh_eq : h₁ = h₂ := Subtype.ext (sub_eq_zero.mp hzero)
        subst hh_eq
        rw [sub_self] at hzero hsub
        have hq_sub : (q₂ - q₁) • e = 0 := hsub.symm
        have he_ne : e ≠ 0 := fun h0 ↦ heH (h0 ▸ H.zero_mem)
        have hq0 : q₂ - q₁ = 0 := (smul_eq_zero.mp hq_sub).resolve_right he_ne
        exact Prod.ext rfl (sub_eq_zero.mp hq0).symm
      · rintro ⟨v, hv⟩
        obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hy
        exact ⟨(⟨h, hh⟩, q), rfl⟩
    let eφ := LinearEquiv.ofBijective φ hφ_bij
    let ψ : (H × ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
      π.comp (LinearMap.fst ℚ_[p] H ℚ_[p]) +
        (LinearMap.id.smulRight c).comp (LinearMap.snd ℚ_[p] H ℚ_[p])
    let π' : ↥(H ⊔ Submodule.span ℚ_[p] {e}) →ₗ[ℚ_[p]] ℚ_[p] := ψ.comp eφ.symm.toLinearMap
    refine ⟨π', ?_, ?_⟩
    · intro h hh hh'
      have heφ : eφ (⟨h, hh⟩, 0) = ⟨h, hh'⟩ := by
        ext; dsimp [eφ, φ]; simp
      have hsymm : eφ.symm ⟨h, hh'⟩ = (⟨h, hh⟩, 0) :=
        eφ.symm_apply_eq.mpr heφ.symm
      dsimp [π', ψ]
      rw [hsymm]
      simp
    · intro v
      obtain ⟨⟨h, q⟩, rfl⟩ := eφ.surjective v
      have hval : π' (eφ (h, q)) = π h + q * c := by
        change ψ (eφ.symm (eφ (h, q))) = π h + q * c
        rw [eφ.symm_apply_apply]
        simp [ψ, smul_eq_mul]
      rw [hval]
      change ‖π h + q * c‖ ≤ ‖(h : ℂ_[p]) + q • e‖
      by_cases hq : q = 0
      · simp [hq, hπ h]
      · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
        let h' : H := -(q⁻¹ • h)
        have hstep := hc_bound h'
        have h1 : π h + q * c = q * (c - π h') := by
          dsimp [h']
          rw [map_neg, map_smul, smul_eq_mul]
          field_simp [hq]
          ring
        have h2 : (h : ℂ_[p]) + q • e = q • (e - (h' : ℂ_[p])) := by
          dsimp [h']
          rw [smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_neg_eq_add, add_comm]
        rw [h1, h2, norm_mul, padicComplex_norm_smul]
        exact mul_le_mul_of_nonneg_left hstep hq_pos.le

/-- **Ingleton's Ultrametric Hahn–Banach Retraction over `ℚ_[p]`** (`0 sorry`):
for every finite set `S : Finset ℂ_[p]`, there exists a `ℚ_[p]`-linear map
`π : Submodule.span ℚ_[p] (insert (1 : ℂ_[p]) (S : Set ℂ_[p])) →ₗ[ℚ_[p]] ℚ_[p]` satisfying
`π ⟨1, ...⟩ = 1` and `∀ v, ‖π v‖ ≤ ‖(v : ℂ_[p])‖` (in particular, `‖(v : ℂ_[p])‖ ≤ 1 → ‖π v‖ ≤ 1`). -/
theorem exists_padic_contractive_retraction (p : ℕ) [Fact p.Prime]
    (S : Finset ℂ_[p]) :
    let V := Submodule.span ℚ_[p] (insert (1 : ℂ_[p]) (S : Set ℂ_[p]))
    ∃ π : V →ₗ[ℚ_[p]] ℚ_[p],
      π ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩ = 1 ∧
      ∀ v : V, ‖π v‖ ≤ ‖(v : ℂ_[p])‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let V₀ := Submodule.span ℚ_[p] (insert (1 : ℂ_[p]) (↑(∅ : Finset ℂ_[p]) : Set ℂ_[p]))
    have hset : (insert (1 : ℂ_[p]) (↑(∅ : Finset ℂ_[p]) : Set ℂ_[p])) = {(1 : ℂ_[p])} := by simp
    have hbij : Function.Bijective (fun q : ℚ_[p] ↦
        (⟨q • (1 : ℂ_[p]),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _))⟩ : V₀)) := by
      refine ⟨fun q₁ q₂ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
      · have hv : algebraMap ℚ_[p] ℂ_[p] q₁ = algebraMap ℚ_[p] ℂ_[p] q₂ := by
          simpa [Algebra.smul_def] using congrArg Subtype.val h
        exact (algebraMap ℚ_[p] ℂ_[p]).injective hv
      · have hv' : v ∈ Submodule.span ℚ_[p] ({(1 : ℂ_[p])} : Set ℂ_[p]) := by
          simpa only [V₀, hset] using hv
        obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hv'
        exact ⟨q, rfl⟩
    let φ : ℚ_[p] →ₗ[ℚ_[p]] V₀ :=
      { toFun := fun q ↦ ⟨q • (1 : ℂ_[p]),
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert 1 _))⟩
        map_add' := fun q₁ q₂ ↦ by ext; simp [add_smul]
        map_smul' := fun r q ↦ by ext; simp [mul_smul] }
    let eφ := LinearEquiv.ofBijective φ hbij
    refine ⟨eφ.symm.toLinearMap, ?_, ?_⟩
    · have h1 : eφ 1 = ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩ := by
        ext; dsimp [eφ, φ]; simp
      exact eφ.symm_apply_eq.mpr h1.symm
    · intro v
      obtain ⟨q, rfl⟩ := eφ.surjective v
      change ‖eφ.symm (eφ q)‖ ≤ ‖(eφ q : ℂ_[p])‖
      rw [eφ.symm_apply_apply]
      change ‖q‖ ≤ ‖q • (1 : ℂ_[p])‖
      rw [padicComplex_norm_smul, norm_one, mul_one]
  | @insert e S heS ih =>
    obtain ⟨π, hπ1, hπ_norm⟩ := ih
    let H := Submodule.span ℚ_[p] (insert (1 : ℂ_[p]) (S : Set ℂ_[p]))
    obtain ⟨π', hπ'_ext, hπ'_norm⟩ := ingleton_step_padic p H π hπ_norm e
    have hsup : H ⊔ Submodule.span ℚ_[p] {e} =
        Submodule.span ℚ_[p] (insert (1 : ℂ_[p]) (↑(insert e S) : Set ℂ_[p])) := by
      dsimp [H]
      rw [Finset.coe_insert, Set.insert_comm, Set.insert_eq e, Submodule.span_union, sup_comm]
    let inc := Submodule.inclusion hsup.ge
    refine ⟨π'.comp inc, ?_, fun v ↦ hπ'_norm (inc v)⟩
    have hinc1 : inc ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩ =
        ⟨1, hsup.symm ▸ Submodule.subset_span (Set.mem_insert 1 _)⟩ := rfl
    change π' (inc ⟨1, Submodule.subset_span (Set.mem_insert 1 _)⟩) = 1
    rw [hinc1, hπ'_ext 1 (Submodule.subset_span (Set.mem_insert 1 _))]
    exact hπ1

end IngletonHahnBanach

end TruthMines.SupersingularPadicLTranscendence

end
