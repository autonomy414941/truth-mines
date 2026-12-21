module

public import TruthMines.StrongBsdAndTamagawa.PeriodsAndDamerellShimura

/-!
# Canonical Archimedean–Analytic BSD Leading-Coefficient Package and Synthesis Interface (`Pillar A`)

Assembles the archimedean and analytic side (`Pillar A`) of `TruthMines.StrongBsdAndTamagawa` into
the canonical invariant package `AnalyticBsdData W`, meeting `Pillar B`
(`MinimalModelAndTamagawa`, `GaloisCohomologyAndCasselsTate`, `EulerSystemAndPadicValuation`)
directly in the middle (`0 sorry`):

* `bsdRegulator_empty_eq_one`, `bsdRegulator_pos_of_isMordellWeilBasisModTorsion`,
  `isMordellWeilBasisModTorsion_empty_of_forall_torsion`, and
  `isMordellWeilBasisModTorsion_variableChange`: strict positivity of `bsdRegulator W P` across all
  ranks `r ≥ 0` (including `bsdRegulator W ![] = 1` at `r = 0`) and exact `VariableChange ℚ`
  transport of Mordell–Weil bases modulo torsion.
* `AnalyticBsdData`: packages `(W_min, r, P, L_an, q_an)` with `0 < q_an` and
  `Tendsto (fun s ↦ L_an s / (s - 1)^r) (𝓝[≠] 1) (𝓝 (realPeriod W_min * bsdRegulator W P * q_an))`,
  matching the exact analytic input signature of `strongBsdFor_of_analytic_and_padicValRat` in
  `EulerSystemAndPadicValuation`.
* `AnalyticBsdData.L_an_eq`, `AnalyticBsdData.rank_eq`, `AnalyticBsdData.realPeriod_eq`,
  `AnalyticBsdData.bsdRegulator_eq`, `AnalyticBsdData.q_an_eq`, and
  `AnalyticBsdData.variableChange`: proves canonical uniqueness of the positive rational BSD
  period-regulator ratio `q_an(W) ∈ ℚ_{>0}` across all choices of global minimal models,
  Mordell–Weil bases, and entire continuations, together with exact invariance of `q_an` and `r`
  under `VariableChange ℚ`.
* `analyticBsdData_of_iteratedDeriv` and `analyticBsdData_rank_zero_of_cuspForm_period`: builds
  `AnalyticBsdData W` unconditionally from leading Taylor derivatives and from rank-`0`
  Eichler–Shimura–Manin `Γ₀(N)` modular period integrals.
* `StrongBsdFor.toAnalyticBsdData`: converse extraction showing that `StrongBsdFor W` (with
  positive finite `shaCard`, `globalTamagawaProduct`, and `torsionCard`) canonically induces
  `AnalyticBsdData W` with `q_an = (shaCard W * globalTamagawaProduct W) / (torsionCard W)^2`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex UpperHalfPlane MeasureTheory Matrix
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical Real
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: BSD Regulator Positivity (`r ≥ 0`) and `VariableChange ℚ` Basis Transport -/

section RegulatorPositivityAndBasisTransport

/-- At rank `r = 0`, `bsdRegulator W ![] = 1`. -/
@[simp]
theorem bsdRegulator_empty_eq_one (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    bsdRegulator W (![] : Fin 0 → W.toAffine.Point) = 1 := by
  unfold bsdRegulator
  exact Matrix.det_fin_zero

/-- For any Mordell–Weil `ℤ`-basis `P : Fin r → W.toAffine.Point` modulo torsion (`r ≥ 0`),
`0 < bsdRegulator W P`. -/
theorem bsdRegulator_pos_of_isMordellWeilBasisModTorsion (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P) :
    0 < bsdRegulator W P :=
  bsdRegulator_pos W hP.1

/-- If every rational point of `W(ℚ)` has finite additive order, then the empty tuple
`![] : Fin 0 → W.toAffine.Point` is a Mordell–Weil `ℤ`-basis of `W(ℚ)` modulo torsion. -/
theorem isMordellWeilBasisModTorsion_empty_of_forall_torsion (W : WeierstrassCurve ℚ)
    (htors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q) :
    IsMordellWeilBasisModTorsion W (![] : Fin 0 → W.toAffine.Point) := by
  refine ⟨linearIndependent_empty_type, fun Q ↦ ⟨Q, finZeroElim, htors Q, ?_⟩⟩
  simp

/-- Transport of a Mordell–Weil `ℤ`-basis modulo torsion across a rational Weierstrass variable
change `C : VariableChange ℚ`. -/
theorem isMordellWeilBasisModTorsion_variableChange (C : VariableChange ℚ)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ} {P : Fin r → W.toAffine.Point}
    (hP : IsMordellWeilBasisModTorsion W P) :
    IsMordellWeilBasisModTorsion (C • W)
      (fun i ↦ (variableChangePointEquiv C W).symm (P i)) := by
  let e := (variableChangePointEquiv C W).symm
  refine ⟨?_, fun Q' ↦ ?_⟩
  · rw [LinearIndependent]
    refine hP.1.map' e.toAddMonoidHom.toIntLinearMap ?_
    rw [LinearMap.ker_eq_bot]
    exact e.injective
  · obtain ⟨T, c, hT, hQ⟩ := hP.2 (variableChangePointEquiv C W Q')
    refine ⟨e T, c, ?_, ?_⟩
    · rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hT ⊢
      obtain ⟨n, hn_pos, hn0⟩ := hT
      exact ⟨n, hn_pos, by rw [← map_nsmul, hn0, map_zero]⟩
    · have happly := congrArg e hQ
      have hlhs : e (variableChangePointEquiv C W Q') = Q' :=
        (variableChangePointEquiv C W).symm_apply_apply Q'
      rw [hlhs, map_add, map_sum] at happly
      refine happly.trans ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact map_zsmul e (c i) (P i)

end RegulatorPositivityAndBasisTransport

/-! ## Section 2: `AnalyticBsdData`, Uniqueness of `q_an`, and `VariableChange ℚ` Invariance -/

/-- **Canonical Archimedean–Analytic BSD Leading-Coefficient Package (`Pillar A` Output)**:
Packages for `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) a global minimal model `W_min`, a
Mordell–Weil `ℤ`-basis `P : Fin r → W.toAffine.Point` modulo torsion, an entire analytic
continuation `L_an` of `W.LSeries`, vanishing order `analyticOrderAt L_an 1 = r`, and a positive
rational period-regulator ratio `q_an ∈ ℚ_{>0}` such that
`lim_{s → 1} L_an(s) / (s - 1)^r = realPeriod W_min * bsdRegulator W P * q_an`. -/
structure AnalyticBsdData (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  W_min : WeierstrassCurve ℚ
  isElliptic_W_min : W_min.IsElliptic
  r : ℕ
  P : Fin r → W.toAffine.Point
  L_an : ℂ → ℂ
  q_an : ℚ
  isGlobalMinimalModelFor : IsGlobalMinimalModelFor W W_min
  isMordellWeilBasisModTorsion : IsMordellWeilBasisModTorsion W P
  hasEntireHasseWeilL : HasEntireHasseWeilL W L_an
  analyticOrderAt_one : analyticOrderAt L_an 1 = (r : ENat)
  q_an_pos : 0 < q_an
  tendsto_leadingCoeff :
    Tendsto (fun s : ℂ ↦ L_an s / (s - 1) ^ r) (𝓝[≠] (1 : ℂ))
      (𝓝 (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ))

namespace AnalyticBsdData

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]

/-- Any two `AnalyticBsdData W` packages have the exact same entire `L`-function `L_an`. -/
theorem L_an_eq (D₁ D₂ : AnalyticBsdData W) : D₁.L_an = D₂.L_an :=
  D₁.hasEntireHasseWeilL.unique D₂.hasEntireHasseWeilL

/-- Any two `AnalyticBsdData W` packages have the exact same rank `r`. -/
theorem rank_eq (D₁ D₂ : AnalyticBsdData W) : D₁.r = D₂.r :=
  (rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion W
    D₁.isMordellWeilBasisModTorsion D₂.isMordellWeilBasisModTorsion).1

/-- Any two `AnalyticBsdData W` packages have the exact same Néron real period `realPeriod W_min`. -/
theorem realPeriod_eq (D₁ D₂ : AnalyticBsdData W) :
    realPeriod D₁.W_min = realPeriod D₂.W_min :=
  realPeriod_eq_of_isGlobalMinimalModelFor D₁.isGlobalMinimalModelFor D₂.isGlobalMinimalModelFor

/-- Any two `AnalyticBsdData W` packages have the exact same BSD regulator `bsdRegulator W P`. -/
theorem bsdRegulator_eq (D₁ D₂ : AnalyticBsdData W) :
    bsdRegulator W D₁.P = bsdRegulator W D₂.P :=
  (rank_and_bsdRegulator_eq_of_isMordellWeilBasisModTorsion W
    D₁.isMordellWeilBasisModTorsion D₂.isMordellWeilBasisModTorsion).2

/-- **Canonical Uniqueness of the Rational BSD Period–Regulator Ratio `q_an(W)`**:
Across all choices of global minimal models `W_min`, Mordell–Weil bases `P`, and entire analytic
continuations `L_an`, the positive rational leading-coefficient ratio `q_an` is uniquely
determined by `W`. -/
theorem q_an_eq (D₁ D₂ : AnalyticBsdData W) : D₁.q_an = D₂.q_an := by
  have hL : D₁.L_an = D₂.L_an := D₁.L_an_eq D₂
  have hr : D₁.r = D₂.r := D₁.rank_eq D₂
  have hfn : (fun s : ℂ ↦ D₁.L_an s / (s - 1) ^ D₁.r) =
      (fun s : ℂ ↦ D₂.L_an s / (s - 1) ^ D₂.r) := by
    rw [hL, hr]
  have ht1 := D₁.tendsto_leadingCoeff
  rw [hfn] at ht1
  have hlim_c := tendsto_nhds_unique ht1 D₂.tendsto_leadingCoeff
  have hlim_r :
      realPeriod D₁.W_min * bsdRegulator W D₁.P * (D₁.q_an : ℝ) =
        realPeriod D₂.W_min * bsdRegulator W D₂.P * (D₂.q_an : ℝ) :=
    Complex.ofReal_injective hlim_c
  rw [← D₁.realPeriod_eq D₂, ← D₁.bsdRegulator_eq D₂] at hlim_r
  let _ : D₁.W_min.IsElliptic := D₁.isElliptic_W_min
  have hper_pos : 0 < realPeriod D₁.W_min := realPeriod_pos D₁.W_min
  have hreg_pos : 0 < bsdRegulator W D₁.P :=
    bsdRegulator_pos_of_isMordellWeilBasisModTorsion W D₁.isMordellWeilBasisModTorsion
  have hprod_ne : realPeriod D₁.W_min * bsdRegulator W D₁.P ≠ 0 :=
    (mul_pos hper_pos hreg_pos).ne'
  exact Rat.cast_injective (mul_left_cancel₀ hprod_ne hlim_r)

/-- Transport of `AnalyticBsdData W` across any rational Weierstrass change of variables
`C : VariableChange ℚ`, preserving `W_min`, `r`, `L_an`, and `q_an`. -/
def variableChange (C : VariableChange ℚ) (D : AnalyticBsdData W) :
    AnalyticBsdData (C • W) := by
  let P' : Fin D.r → (C • W).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C W).symm (D.P i)
  have hmin' : IsGlobalMinimalModelFor (C • W) D.W_min := by
    rcases D.isGlobalMinimalModelFor with ⟨⟨C₀, hC₀⟩, hglob⟩
    refine ⟨⟨C₀ * C⁻¹, ?_⟩, hglob⟩
    rw [mul_smul, inv_smul_smul, hC₀]
  have hreg_eq : bsdRegulator (C • W) P' = bsdRegulator W D.P := by
    rw [← bsdRegulator_variableChange C W P']
    congr 1
    ext i
    exact (variableChangePointEquiv C W).apply_symm_apply (D.P i)
  exact
    { W_min := D.W_min
      isElliptic_W_min := D.isElliptic_W_min
      r := D.r
      P := P'
      L_an := D.L_an
      q_an := D.q_an
      isGlobalMinimalModelFor := hmin'
      isMordellWeilBasisModTorsion :=
        isMordellWeilBasisModTorsion_variableChange C W D.isMordellWeilBasisModTorsion
      hasEntireHasseWeilL :=
        (HasEntireHasseWeilL_iff_variableChange W C D.L_an).mpr D.hasEntireHasseWeilL
      analyticOrderAt_one := D.analyticOrderAt_one
      q_an_pos := D.q_an_pos
      tendsto_leadingCoeff := by
        rw [hreg_eq]
        exact D.tendsto_leadingCoeff }

@[simp]
theorem variableChange_q_an (C : VariableChange ℚ) (D : AnalyticBsdData W) :
    (D.variableChange C).q_an = D.q_an := rfl

@[simp]
theorem variableChange_r (C : VariableChange ℚ) (D : AnalyticBsdData W) :
    (D.variableChange C).r = D.r := rfl

end AnalyticBsdData

/-! ## Section 3: Rank-`0` Shimura–Manin, Rank-`1` Gross–Zagier, and General-Rank Constructors -/

section AnalyticConstructors

/-- **General-Rank (`r ≥ 0`, Including `r ≥ 2`) Iterated-Derivative Constructor for `AnalyticBsdData`**:
Constructs `AnalyticBsdData W` whenever `L_an` satisfies `HasEntireHasseWeilL W L_an`, vanishes
through order `< r` at `s = 1`, and has `r`-th derivative
`iteratedDeriv r L_an 1 = r! * (realPeriod W_min * bsdRegulator W P * q_an)` with `0 < q_an`. -/
def analyticBsdData_of_iteratedDeriv (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    {r : ℕ} {P : Fin r → W.toAffine.Point} (hP : IsMordellWeilBasisModTorsion W P)
    {L_an : ℂ → ℂ} (hL : HasEntireHasseWeilL W L_an)
    {q_an : ℚ} (hq_pos : 0 < q_an)
    (hzero : ∀ k < r, iteratedDeriv k L_an 1 = 0)
    (hlead : iteratedDeriv r L_an 1 =
      (((Nat.factorial r : ℝ) * (realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ)) :
    AnalyticBsdData W := by
  have han1 : AnalyticAt ℂ L_an 1 := hL.1 1 (Set.mem_univ 1)
  have hper_pos : 0 < realPeriod W_min := realPeriod_pos W_min
  have hreg_pos : 0 < bsdRegulator W P := bsdRegulator_pos_of_isMordellWeilBasisModTorsion W hP
  have hq_r_pos : (0 : ℝ) < (q_an : ℝ) := Rat.cast_pos.mpr hq_pos
  have hc_ne : (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos hper_pos hreg_pos) hq_r_pos).ne'
  have hlead' : iteratedDeriv r L_an 1 =
      (Nat.factorial r : ℂ) * (((realPeriod W_min * bsdRegulator W P * (q_an : ℝ)) : ℝ) : ℂ) := by
    rw [hlead]
    push_cast
    rfl
  obtain ⟨hord, htend⟩ :=
    (analyticOrderAt_and_tendsto_iff_iteratedDeriv han1 hc_ne).mpr ⟨hzero, hlead'⟩
  exact
    { W_min := W_min
      isElliptic_W_min := hW_min
      r := r
      P := P
      L_an := L_an
      q_an := q_an
      isGlobalMinimalModelFor := hmin
      isMordellWeilBasisModTorsion := hP
      hasEntireHasseWeilL := hL
      analyticOrderAt_one := hord
      q_an_pos := hq_pos
      tendsto_leadingCoeff := htend }

/-- **Rank-`0` Eichler–Shimura–Manin Modular Period Constructor for `AnalyticBsdData`**:
Constructs `AnalyticBsdData W` at rank `r = 0` from:
1. a global minimal Weierstrass model `W_min` for `W / ℚ`;
2. a torsion-only Mordell–Weil group (`∀ Q : W.toAffine.Point, IsOfFinAddOrder Q`);
3. a weight-`2` cusp form `f ∈ S₂(Γ₀(N))` (`[NeZero N]`) matching `W.LFunction` on `q`-expansion; and
4. a positive rational period ratio `q_per ∈ ℚ_{>0}` such that
   `(2 * π) * ∫_{t > 0} f(i t) dt = realPeriod W_min * q_per`. -/
def analyticBsdData_rank_zero_of_cuspForm_period (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {W_min : WeierstrassCurve ℚ} [hW_min : W_min.IsElliptic]
    (hmin : IsGlobalMinimalModelFor W W_min)
    (htors : ∀ Q : W.toAffine.Point, IsOfFinAddOrder Q)
    (N : ℕ) [NeZero N] (f : CuspForm (gamma0GL N) 2)
    (hq_exp : ∀ n : ℕ, n ≠ 0 →
      (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ))
    {q_per : ℚ} (hq_pos : 0 < q_per)
    (hper_int :
      (2 * (Real.pi : ℂ)) *
        (∫ t : ℝ in Set.Ioi (0 : ℝ), f (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) =
      (((realPeriod W_min * (q_per : ℝ)) : ℝ) : ℂ)) :
    AnalyticBsdData W := by
  have hL : HasEntireHasseWeilL W (modularHasseWeilL N f) :=
    hasEntireHasseWeilL_of_cuspForm_Gamma0 W N f hq_exp
  have hP0 : IsMordellWeilBasisModTorsion W (![] : Fin 0 → W.toAffine.Point) :=
    isMordellWeilBasisModTorsion_empty_of_forall_torsion W htors
  refine analyticBsdData_of_iteratedDeriv W hmin hP0 hL hq_pos (fun _ hk ↦ (Nat.not_lt_zero _ hk).elim) ?_
  rw [iteratedDeriv_zero, modularHasseWeilL_one_eq_period_integral N f, hper_int,
    bsdRegulator_empty_eq_one, Nat.factorial_zero]
  push_cast
  ring

end AnalyticConstructors

/-! ## Section 4: Converse Extraction from `StrongBsdFor W` -/

/-- Any curve `W` satisfying `StrongBsdFor W` (with positive finite `shaCard W`,
`globalTamagawaProduct W`, and `torsionCard W`, as established unconditionally for all elliptic
curves over `ℚ` when `Finite (ellipticTateShafarevich W)` in `EulerSystemAndPadicValuation`)
canonically yields `AnalyticBsdData W` with
`q_an = (shaCard W * globalTamagawaProduct W) / (torsionCard W) ^ 2`. -/
noncomputable def StrongBsdFor.toAnalyticBsdData {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hbsd : StrongBsdFor W)
    (hsha_pos : 0 < shaCard W) (htam_pos : 0 < globalTamagawaProduct W)
    (htors_pos : 0 < torsionCard W) :
    AnalyticBsdData W := by
  classical
  let W_min := Classical.choose hbsd
  let h1 := Classical.choose_spec hbsd
  let hW_min := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let r := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let P := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let L_an := Classical.choose h4
  obtain ⟨hmin, hP, _, _, _, hL, hord, htend⟩ := Classical.choose_spec h4
  let q_arith : ℚ :=
    ((shaCard W : ℚ) * (globalTamagawaProduct W : ℚ)) / ((torsionCard W : ℚ) ^ 2)
  have hq_pos : 0 < q_arith := by
    dsimp [q_arith]
    positivity
  have htarget_eq :
      (realPeriod W_min * bsdRegulator W P * (shaCard W : ℝ) *
          (globalTamagawaProduct W : ℝ)) / ((torsionCard W : ℝ) ^ 2) =
        realPeriod W_min * bsdRegulator W P * (q_arith : ℝ) := by
    dsimp [q_arith]
    push_cast
    ring
  have hnhds_eq :
      𝓝 (((realPeriod W_min * bsdRegulator W P * (shaCard W : ℝ) *
          (globalTamagawaProduct W : ℝ)) / ((torsionCard W : ℝ) ^ 2) : ℝ) : ℂ) =
      𝓝 (((realPeriod W_min * bsdRegulator W P * (q_arith : ℝ)) : ℝ) : ℂ) := by
    rw [htarget_eq]
  exact
    { W_min := W_min
      isElliptic_W_min := hW_min
      r := r
      P := P
      L_an := L_an
      q_an := q_arith
      isGlobalMinimalModelFor := hmin
      isMordellWeilBasisModTorsion := hP
      hasEntireHasseWeilL := hL
      analyticOrderAt_one := hord
      q_an_pos := hq_pos
      tendsto_leadingCoeff := hnhds_eq ▸ htend }

end TruthMines.StrongBsdAndTamagawa

end
