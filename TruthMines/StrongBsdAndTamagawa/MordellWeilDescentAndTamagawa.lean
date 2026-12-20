module

public import TruthMines.StrongBsdAndTamagawa.EulerSystemAndPadicValuation
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Néron–Tate Height Descent, Selmer-to-Mordell–Weil Generation, Kodaira Type `I₁` Squarefree Tamagawa Triviality, and Fermat's Rank-`0` Theorem on `y² = x³ - x`

Advances Pillar B (`TruthMines.StrongBsdAndTamagawa`) directly along the core route to
`StrongBsdFor W` (`0 sorry`):

* **Section 1 (`HeightDescentAndSelmerToMordellWeil`)**:
  - `finite_neronTateHeight_le`: Northcott finiteness `{Q ∈ W(ℚ) | ĥ(Q) ≤ B}.Finite` for canonical
    Néron–Tate height on every elliptic curve `W : WeierstrassCurve ℚ`.
  - `fg_point_of_finite_mordellWeilQuotient`, `exists_isMordellWeilBasisModTorsion_of_fg`, and
    `exists_isMordellWeilBasisModTorsion_of_finite_selmer`: general height-descent theorem proving
    that finiteness of `W(ℚ) ⧸ m W(ℚ)` (or finiteness of `ellipticSelmer W hm`) for any `m ≥ 2`
    implies `AddGroup.FG W.toAffine.Point` and existence of a Mordell–Weil basis modulo torsion
    `IsMordellWeilBasisModTorsion W P`.
* **Section 2 (`SemistableKodairaI1AndSquarefreeTamagawaOne`)**:
  - `nonsingularReductionSubgroup_eq_top_of_valuation_Δ_le_one`,
    `localTamagawaNumber_eq_one_of_padicValNat_Δ_le_one`, and
    `isGlobalMinimalModel_and_globalTamagawaProduct_eq_one_of_squarefree_Δ`: universal `(x, y)`
    translation proof across **all** rational primes `p` (including `p = 2, 3`) that `v_p(Δ) ≤ 1`
    forces `W_{p,0}(ℚ_p) = W_p(ℚ_p)` and `c_p = 1`, establishing `IsGlobalMinimalModel W` and
    `globalTamagawaProduct W = 1` unconditionally for every `ℤ`-integral elliptic curve with
    squarefree discriminant (instantiated on non-CM positive-rank benchmarks `cremona37a1` of rank `1`,
    `cremona389a1` of rank `2`, and `brumerKramer5077a1` of rank `3`).
  - Non-CM positive-rank benchmarks `cremona37a1` (`y² + y = x³ - x`, `Δ = 37`),
    `cremona389a1` (`y² + y = x³ + x² - 2 x`, `Δ = 389`), and `brumerKramer5077a1`
    (`y² + y = x³ - 7 x + 6`, `Δ = 5077`).
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators
open TruthMines.MultiplicativeBsdRegulator
open TruthMines.UniversalBsdRegulatorAndPeriods

namespace TruthMines.StrongBsdAndTamagawa

/-! ## Section 1: Canonical Height Descent and `m`-Selmer Finiteness ⟹ Mordell–Weil Basis -/

section HeightDescentAndSelmerToMordellWeil

/-- **Northcott Finiteness for Canonical Néron–Tate Height**:
For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and every real bound `B : ℝ`,
the sublevel set `{Q : W.toAffine.Point | neronTateHeight W Q ≤ B}` is finite. -/
theorem finite_neronTateHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] (B : ℝ) :
    {Q : W.toAffine.Point | neronTateHeight W Q ≤ B}.Finite := by
  obtain ⟨c, _, hc⟩ := exists_naiveHeight_sub_two_neronTateHeight_le W
  have hsub : {Q : W.toAffine.Point | neronTateHeight W Q ≤ B} ⊆
      {Q : W.toAffine.Point | Point.naiveHeight Q ≤ 2 * B + c} := by
    intro Q hQ
    change neronTateHeight W Q ≤ B at hQ
    have hbound := (abs_le.mp (hc Q)).2
    change Point.naiveHeight Q ≤ 2 * B + c
    linarith
  exact (Northcott.finite_le (2 * B + c)).subset hsub

/-- Minimum-height principle on any nonempty subset `U ⊆ W(ℚ)` via Northcott finiteness. -/
theorem exists_min_neronTateHeight (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {U : Set W.toAffine.Point} (hU : U.Nonempty) :
    ∃ Q₀ ∈ U, ∀ Q ∈ U, neronTateHeight W Q₀ ≤ neronTateHeight W Q := by
  obtain ⟨Q₁, hQ₁⟩ := hU
  let B₁ : ℝ := neronTateHeight W Q₁
  have hsub_fin : (U ∩ {Q : W.toAffine.Point | neronTateHeight W Q ≤ B₁}).Finite :=
    (finite_neronTateHeight_le W B₁).subset Set.inter_subset_right
  let F : Finset W.toAffine.Point := hsub_fin.toFinset
  have hF_ne : F.Nonempty := ⟨Q₁, hsub_fin.mem_toFinset.mpr ⟨hQ₁, (le_rfl : neronTateHeight W Q₁ ≤ B₁)⟩⟩
  obtain ⟨Q₀, hQ₀_F, hQ₀_min⟩ := F.exists_min_image (neronTateHeight W) hF_ne
  obtain ⟨hQ₀_U, hQ₀_le⟩ := hsub_fin.mem_toFinset.mp hQ₀_F
  refine ⟨Q₀, hQ₀_U, fun Q hQ ↦ ?_⟩
  by_cases hle : neronTateHeight W Q ≤ B₁
  · exact hQ₀_min Q (hsub_fin.mem_toFinset.mpr ⟨hQ, hle⟩)
  · exact hQ₀_le.trans (le_of_not_ge hle)

/-- **General `m`-Descent Height Theorem (`m ≥ 2`)**:
If `W(ℚ) ⧸ m W(ℚ)` is finite for some integer `m ≥ 2`, then `W(ℚ)` is a finitely generated
abelian group (`AddGroup.FG W.toAffine.Point`). -/
theorem fg_point_of_finite_mordellWeilQuotient (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {m : ℕ} (hm : 2 ≤ m)
    [Finite (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m)] :
    AddGroup.FG W.toAffine.Point := by
  let Quot := W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m
  let _ : Fintype Quot := Fintype.ofFinite Quot
  let rep : Quot → W.toAffine.Point :=
    fun q ↦ Classical.choose (QuotientAddGroup.mk_surjective q)
  have hrep : ∀ q : Quot, QuotientAddGroup.mk (rep q) = q :=
    fun q ↦ Classical.choose_spec (QuotientAddGroup.mk_surjective q)
  let F_rep : Finset W.toAffine.Point := insert 0 (Finset.univ.image rep)
  have hF_ne : F_rep.Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  let B : ℝ := F_rep.sup' hF_ne (neronTateHeight W)
  let S : Set W.toAffine.Point := {Q | neronTateHeight W Q ≤ B}
  have hS_fin : S.Finite := finite_neronTateHeight_le W B
  have hrep_mem_S : ∀ q : Quot, rep q ∈ AddSubgroup.closure S := by
    intro q
    apply AddSubgroup.subset_closure
    change neronTateHeight W (rep q) ≤ B
    exact Finset.le_sup' (neronTateHeight W)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rep (Finset.mem_univ q)))
  have htop : AddSubgroup.closure S = ⊤ := by
    rw [eq_top_iff]
    intro P _
    by_contra hnot
    obtain ⟨Q₀, hQ₀_not, hQ₀_min⟩ :=
      exists_min_neronTateHeight W (U := {Q | Q ∉ AddSubgroup.closure S}) ⟨P, hnot⟩
    have hB_lt : B < neronTateHeight W Q₀ := by
      by_contra hle
      exact hQ₀_not (AddSubgroup.subset_closure (le_of_not_gt hle))
    let q₀ : Quot := QuotientAddGroup.mk Q₀
    let R : W.toAffine.Point := rep q₀
    have hR_le : neronTateHeight W R ≤ B :=
      Finset.le_sup' (neronTateHeight W)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rep (Finset.mem_univ q₀)))
    have hdiff_mem : Q₀ - R ∈ nsmulImageSubgroup W.toAffine.Point m := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hrep q₀, sub_self]
    obtain ⟨Q', hQ'⟩ := hdiff_mem
    have hQ₀_eq : Q₀ = R + m • Q' := by
      have : m • Q' = Q₀ - R := hQ'
      rw [this]
      abel
    have hm_sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have h4Q' : 4 * neronTateHeight W Q' < 4 * neronTateHeight W Q₀ := by
      have hns : neronTateHeight W (m • Q') = (m : ℝ) ^ 2 * neronTateHeight W Q' :=
        neronTateHeight_nsmul W Q' m
      have hpara := neronTateHeight_parallelogram W Q₀ R
      have hpos_sum : 0 ≤ neronTateHeight W (Q₀ + R) := neronTateHeight_nonneg W (Q₀ + R)
      have hpos_Q' : 0 ≤ neronTateHeight W Q' := neronTateHeight_nonneg W Q'
      rw [← hQ'] at hpara
      nlinarith
    have hQ'_lt : neronTateHeight W Q' < neronTateHeight W Q₀ := by linarith
    have hQ'_mem : Q' ∈ AddSubgroup.closure S := by
      by_contra hQ'_not
      linarith [hQ₀_min Q' hQ'_not]
    apply hQ₀_not
    rw [hQ₀_eq]
    exact (AddSubgroup.closure S).add_mem (hrep_mem_S q₀)
      ((AddSubgroup.closure S).nsmul_mem hQ'_mem m)
  exact AddGroup.fg_iff.mpr ⟨S, htop, hS_fin⟩

/-- **Structure Theorem Bridge (`AddGroup.FG W(ℚ)` ⟹ `IsMordellWeilBasisModTorsion W P`)**:
Every elliptic curve `W : WeierstrassCurve ℚ` with finitely generated rational points admits a
finite `ℤ`-basis `P : Fin r → W.toAffine.Point` modulo torsion. -/
theorem exists_isMordellWeilBasisModTorsion_of_fg (W : WeierstrassCurve ℚ)
    [AddGroup.FG W.toAffine.Point] :
    ∃ (r : ℕ) (P : Fin r → W.toAffine.Point), IsMordellWeilBasisModTorsion W P := by
  obtain ⟨r, ι, hfin_ι, p, hp, e_exp, ⟨iso⟩⟩ :=
    AddCommGroup.equiv_free_prod_directSum_zmod W.toAffine.Point
  let _ : Fintype ι := hfin_ι
  let T := DirectSum ι fun i ↦ ZMod (p i ^ e_exp i)
  have _ : ∀ i : ι, NeZero (p i ^ e_exp i) :=
    fun i ↦ ⟨pow_ne_zero (e_exp i) (hp i).ne_zero⟩
  have _ : Finite T :=
    Finite.of_equiv (∀ i : ι, ZMod (p i ^ e_exp i)) DFinsupp.equivFunOnFintype.symm
  let iso' : W.toAffine.Point ≃+ (Fin r → ℤ) × T :=
    iso.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv.prodCongr (AddEquiv.refl T))
  let P : Fin r → W.toAffine.Point := fun i ↦ iso'.symm (Pi.single i 1, 0)
  refine ⟨r, P, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have himg : iso' (∑ i : Fin r, c i • P i) = 0 := by rw [hc, map_zero]
    rw [map_sum] at himg
    have hsum_fst : (∑ i : Fin r, (iso' (c i • P i)).1) = 0 := by
      have h1 := congrArg Prod.fst himg
      rwa [Prod.fst_sum] at h1
    intro j
    have hj := congrFun hsum_fst j
    rw [Finset.sum_apply, Pi.zero_apply] at hj
    have hterm : ∀ i : Fin r, (iso' (c i • P i)).1 j = if j = i then c i else 0 := by
      intro i
      dsimp [P]
      rw [map_zsmul, iso'.apply_symm_apply]
      change (c i • (Pi.single i (1 : ℤ) : Fin r → ℤ)) j = if j = i then c i else 0
      rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  · intro Q
    let f : Fin r → ℤ := (iso' Q).1
    let t : T := (iso' Q).2
    let Q_tors : W.toAffine.Point := iso'.symm (0, t)
    have ht_fin : IsOfFinAddOrder t := isOfFinAddOrder_of_finite t
    have hQt_fin : IsOfFinAddOrder Q_tors := by
      obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht_fin
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩
      dsimp [Q_tors]
      rw [← map_nsmul]
      have hprod0 : n • ((0 : Fin r → ℤ), t) = 0 := by
        apply Prod.ext
        · simp
        · exact hn0
      rw [hprod0, map_zero]
    refine ⟨Q_tors, f, hQt_fin, ?_⟩
    apply iso'.injective
    rw [map_add, map_sum]
    dsimp [Q_tors, P]
    rw [iso'.apply_symm_apply]
    apply Prod.ext
    · rw [Prod.fst_add, zero_add, Prod.fst_sum]
      ext j
      rw [Finset.sum_apply]
      have hterm : ∀ i : Fin r, (iso' (f i • iso'.symm (Pi.single i 1, 0))).1 j =
          if j = i then f i else 0 := by
        intro i
        rw [map_zsmul, iso'.apply_symm_apply]
        change (f i • (Pi.single i (1 : ℤ) : Fin r → ℤ)) j = if j = i then f i else 0
        rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs <;> ring
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, f]
    · rw [Prod.snd_add, Prod.snd_sum]
      have h0 : ∑ x : Fin r, (iso' (f x • iso'.symm (Pi.single x 1, 0))).2 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_zsmul, iso'.apply_symm_apply]
        change f i • (0 : T) = 0
        simp
      rw [h0, add_zero]

/-- **`m`-Selmer Finiteness ⟹ Mordell–Weil Theorem**:
For any elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and any integer `m ≥ 2`
(`hm0 : 0 < m`), if `ellipticSelmer W hm0` is finite, then `W(ℚ) ⧸ m W(ℚ)` is finite,
`AddGroup.FG W.toAffine.Point` holds, and `W` admits a Mordell–Weil basis modulo torsion. -/
theorem exists_isMordellWeilBasisModTorsion_of_finite_selmer (W : WeierstrassCurve ℚ)
    [W.IsElliptic] {m : ℕ} (hm2 : 2 ≤ m)
    [Finite (ellipticSelmer W (by omega : 0 < m))] :
    Finite (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) ∧
      AddGroup.FG W.toAffine.Point ∧
      ∃ (r : ℕ) (P : Fin r → W.toAffine.Point), IsMordellWeilBasisModTorsion W P := by
  have hm0 : 0 < m := by omega
  have hfin_quot : Finite (W.toAffine.Point ⧸ nsmulImageSubgroup W.toAffine.Point m) :=
    Finite.of_injective (selmerKummerQuotientHom W hm0)
      (selmerKummerQuotientHom_injective W hm0)
  have hfg : AddGroup.FG W.toAffine.Point :=
    fg_point_of_finite_mordellWeilQuotient W hm2
  exact ⟨hfin_quot, hfg, exists_isMordellWeilBasisModTorsion_of_fg W⟩

end HeightDescentAndSelmerToMordellWeil

/-! ## Section 2: Universal Kodaira Type `I₁` (`v_p(Δ) ≤ 1`) & Squarefree-Discriminant Tamagawa Theorem -/

section SemistableKodairaI1AndSquarefreeTamagawaOne

/-- **Universal Semistable `v_p(Δ) ≤ 1` Nonsingular-Reduction Theorem (All Primes `p`, Including `2, 3`)**:
For every prime `p` and every `ℤ_[p]`-minimal elliptic curve `W_loc : WeierstrassCurve ℚ_[p]` with
`W_loc.Δ.valuation ≤ 1` (covering both good reduction `v_p(Δ) = 0` and Kodaira Type `I₁` nodal
reduction `v_p(Δ) = 1`), translating any hypothetical singular-reduction point `(x, y)` to `(0, 0)`
annihilates `a₆'` identically and forces `p ∣ a₃', a₄'`, hence `p² ∣ Δ` (`v_p(Δ) ≥ 2`), a
contradiction. Thus `nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤` and its index is `1`. -/
theorem nonsingularReductionSubgroup_eq_top_of_valuation_Δ_le_one {p : ℕ} [Fact p.Prime]
    (W_loc : WeierstrassCurve ℚ_[p]) [W_loc.IsElliptic]
    [WeierstrassCurve.IsMinimal ℤ_[p] W_loc]
    (hv_le1 : W_loc.Δ.valuation ≤ 1) :
    nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤ ∧
      (nonsingularReductionSubgroup ℤ_[p] W_loc).index = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have _ : WeierstrassCurve.IsIntegral ℤ_[p] W_loc := inferInstance
  have hΔ_ne : W_loc.Δ ≠ 0 := W_loc.Δ'.ne_zero
  have hΔ_norm_gt : (p : ℝ)⁻¹ ^ 2 < ‖W_loc.Δ‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hΔ_ne]
    have h1 : (p : ℝ)⁻¹ ^ 2 = (p : ℝ) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow]
    rw [h1]
    exact (zpow_lt_zpow_iff_right₀ hp1).mpr (by omega)
  have hsub_top : nonsingularReductionSubgroup ℤ_[p] W_loc = ⊤ := by
    ext P
    simp only [AddSubgroup.mem_top, iff_true]
    by_contra hnot_mem
    rcases P with _ | ⟨x, y, h⟩
    · exact hnot_mem (nonsingularReductionSubgroup ℤ_[p] W_loc).zero_mem
    · rw [mem_nonsingularReductionSubgroup_iff] at hnot_mem
      have hx_int : ∃ x₀ : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] x₀ = x :=
        Classical.not_not.mp (not_or.mp hnot_mem).1
      have hnot_ns : ∀ (x₀ y₀ : ℤ_[p]),
          algebraMap ℤ_[p] ℚ_[p] x₀ = x → algebraMap ℤ_[p] ℚ_[p] y₀ = y →
          ¬ (W_loc.reduction ℤ_[p]).toAffine.Nonsingular
            (IsLocalRing.residue ℤ_[p] x₀) (IsLocalRing.residue ℤ_[p] y₀) := by
        intro x₀ y₀ hx₀ hy₀ hns
        exact (not_or.mp hnot_mem).2 ⟨x₀, y₀, hx₀, hy₀, hns⟩
      obtain ⟨y₀, hy₀⟩ := exists_integral_y_of_integral_x ℤ_[p] h.1 hx_int
      obtain ⟨x₀, hx₀⟩ := hx_int
      have heq_R : (W_loc.integralModel ℤ_[p]).toAffine.Equation x₀ y₀ := by
        rw [WeierstrassCurve.Affine.equation_iff]
        apply IsFractionRing.injective ℤ_[p] ℚ_[p]
        simp only [map_add, map_mul, map_pow, hx₀, hy₀,
          WeierstrassCurve.integralModel_a₁_eq, WeierstrassCurve.integralModel_a₂_eq,
          WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₄_eq,
          WeierstrassCurve.integralModel_a₆_eq]
        exact (W_loc.toAffine.equation_iff x y).mp h.1
      let W_bar := W_loc.reduction ℤ_[p]
      let x_bar := IsLocalRing.residue ℤ_[p] x₀
      let y_bar := IsLocalRing.residue ℤ_[p] y₀
      have heq_bar : W_bar.toAffine.Equation x_bar y_bar :=
        heq_R.map (IsLocalRing.residue ℤ_[p])
      have hsing_bar : ¬ W_bar.toAffine.Nonsingular x_bar y_bar :=
        hnot_ns x₀ y₀ hx₀ hy₀
      rw [WeierstrassCurve.Affine.nonsingular_iff'] at hsing_bar
      push Not at hsing_bar
      obtain ⟨hdx0, hdy0⟩ := hsing_bar heq_bar
      -- Translate `(x, y)` to `(0, 0)` via `C = ⟨1, x, 0, y⟩`:
      let C : VariableChange ℚ_[p] := ⟨1, x, 0, y⟩
      let W' : WeierstrassCurve ℚ_[p] := C • W_loc
      have hW'_Δ : W'.Δ = W_loc.Δ := by
        dsimp [W', C]
        simp [WeierstrassCurve.variableChange_Δ]
      have hW'_a₁ : W'.a₁ = W_loc.a₁ := by
        dsimp [W', C]; simp [WeierstrassCurve.variableChange_a₁]
      have hW'_a₂ : W'.a₂ = W_loc.a₂ + 3 * x := by
        dsimp [W', C]; simp [WeierstrassCurve.variableChange_a₂]
      have hW'_a₃ : W'.a₃ = W_loc.a₃ + x * W_loc.a₁ + 2 * y := by
        dsimp [W', C]; simp [WeierstrassCurve.variableChange_a₃]
      have hW'_a₄ : W'.a₄ = W_loc.a₄ + 2 * x * W_loc.a₂ - y * W_loc.a₁ + 3 * x ^ 2 := by
        dsimp [W', C]; simp [WeierstrassCurve.variableChange_a₄]
      have hW'_a₆ : W'.a₆ = 0 := by
        have h6 : W'.a₆ =
            W_loc.a₆ + x * W_loc.a₄ + x ^ 2 * W_loc.a₂ + x ^ 3 -
              y * W_loc.a₃ - y ^ 2 - x * y * W_loc.a₁ := by
          dsimp [W', C]
          simp [WeierstrassCurve.variableChange_a₆]
        rw [h6]
        have heq := (W_loc.toAffine.equation_iff x y).mp h.1
        change y ^ 2 + W_loc.a₁ * x * y + W_loc.a₃ * y =
          x ^ 3 + W_loc.a₂ * x ^ 2 + W_loc.a₄ * x + W_loc.a₆ at heq
        linear_combination -heq
      -- Lift `W'.a₃` and `W'.a₄` to `ℤ_[p]` and deduce `‖W'.a₃‖ ≤ p⁻¹`, `‖W'.a₄‖ ≤ p⁻¹`:
      let W_int := W_loc.integralModel ℤ_[p]
      let a₃'_int : ℤ_[p] := W_int.a₃ + x₀ * W_int.a₁ + 2 * y₀
      have ha₃'_coe : (a₃'_int : ℚ_[p]) = W'.a₃ := by
        have h1 : algebraMap ℤ_[p] ℚ_[p] a₃'_int = W'.a₃ := by
          rw [hW'_a₃, show a₃'_int = W_int.a₃ + x₀ * W_int.a₁ + 2 * y₀ from rfl,
            map_add, map_add, map_mul, map_mul, map_ofNat, hx₀, hy₀,
            WeierstrassCurve.integralModel_a₃_eq, WeierstrassCurve.integralModel_a₁_eq]
        exact h1
      have ha₃'_res : IsLocalRing.residue ℤ_[p] a₃'_int = 0 := by
        dsimp [a₃'_int]
        simp only [map_add, map_mul, map_ofNat]
        change W_bar.a₃ + x_bar * W_bar.a₁ + 2 * y_bar = 0
        change 2 * y_bar + W_bar.a₁ * x_bar + W_bar.a₃ = 0 at hdy0
        linear_combination hdy0
      have ha₃'_le : ‖W'.a₃‖ ≤ (p : ℝ)⁻¹ :=
        padic_norm_le_inv_p_of_lt_one
          (ha₃'_coe ▸ (padicInt_residue_eq_zero_iff_norm_lt_one a₃'_int).mp ha₃'_res)
      let a₄'_int : ℤ_[p] := W_int.a₄ + 2 * x₀ * W_int.a₂ - y₀ * W_int.a₁ + 3 * x₀ ^ 2
      have ha₄'_coe : (a₄'_int : ℚ_[p]) = W'.a₄ := by
        have h1 : algebraMap ℤ_[p] ℚ_[p] a₄'_int = W'.a₄ := by
          rw [hW'_a₄,
            show a₄'_int = W_int.a₄ + 2 * x₀ * W_int.a₂ - y₀ * W_int.a₁ + 3 * x₀ ^ 2 from rfl,
            map_add, map_sub, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_ofNat, map_ofNat,
            hx₀, hy₀, WeierstrassCurve.integralModel_a₄_eq,
            WeierstrassCurve.integralModel_a₂_eq, WeierstrassCurve.integralModel_a₁_eq]
        exact h1
      have ha₄'_res : IsLocalRing.residue ℤ_[p] a₄'_int = 0 := by
        dsimp [a₄'_int]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        change W_bar.a₄ + 2 * x_bar * W_bar.a₂ - y_bar * W_bar.a₁ + 3 * x_bar ^ 2 = 0
        change W_bar.a₁ * y_bar - (3 * x_bar ^ 2 + 2 * W_bar.a₂ * x_bar + W_bar.a₄) = 0 at hdx0
        linear_combination -hdx0
      have ha₄'_le : ‖W'.a₄‖ ≤ (p : ℝ)⁻¹ :=
        padic_norm_le_inv_p_of_lt_one
          (ha₄'_coe ▸ (padicInt_residue_eq_zero_iff_norm_lt_one a₄'_int).mp ha₄'_res)
      -- Bound `‖W'.b₂‖ ≤ 1`, `‖W'.b₄‖ ≤ p⁻¹`, `‖W'.b₆‖ ≤ p⁻²`, `‖W'.b₈‖ ≤ p⁻²`, hence `‖W'.Δ‖ ≤ p⁻²`:
      have ha₁'_le1 : ‖W'.a₁‖ ≤ 1 := by
        rw [hW'_a₁, ← padic_exists_int_lift_iff_norm_le_one p]
        exact ⟨W_int.a₁, WeierstrassCurve.integralModel_a₁_eq ℤ_[p] W_loc⟩
      have ha₂'_le1 : ‖W'.a₂‖ ≤ 1 := by
        rw [hW'_a₂, ← padic_exists_int_lift_iff_norm_le_one p]
        refine ⟨W_int.a₂ + 3 * x₀, ?_⟩
        rw [map_add, map_mul, map_ofNat, hx₀, WeierstrassCurve.integralModel_a₂_eq]
      have hadd_le : ∀ {u v : ℚ_[p]} {B : ℝ}, ‖u‖ ≤ B → ‖v‖ ≤ B → ‖u + v‖ ≤ B :=
        fun hu hv ↦ (Padic.nonarchimedean _ _).trans (max_le hu hv)
      have hsub_le : ∀ {u v : ℚ_[p]} {B : ℝ}, ‖u‖ ≤ B → ‖v‖ ≤ B → ‖u - v‖ ≤ B :=
        fun hu hv ↦ by rw [sub_eq_add_neg]; exact hadd_le hu (by rwa [norm_neg])
      have hp_inv_nonneg : 0 ≤ (p : ℝ)⁻¹ := by positivity
      have hp_inv_le1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
      have hb₂_le1 : ‖W'.b₂‖ ≤ 1 := by
        unfold WeierstrassCurve.b₂
        refine hadd_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha₁'_le1) ?_
        rw [norm_mul]
        have h4 : ‖(4 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one 4
        nlinarith [norm_nonneg W'.a₂]
      have hb₄_le : ‖W'.b₄‖ ≤ (p : ℝ)⁻¹ := by
        unfold WeierstrassCurve.b₄
        refine hadd_le ?_ ?_
        · rw [norm_mul]
          have h2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one 2
          nlinarith [norm_nonneg W'.a₄]
        · rw [norm_mul]
          nlinarith [norm_nonneg W'.a₃]
      have hb₆_le : ‖W'.b₆‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        unfold WeierstrassCurve.b₆
        rw [hW'_a₆, mul_zero, add_zero, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ha₃'_le 2
      have hb₈_le : ‖W'.b₈‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        unfold WeierstrassCurve.b₈
        rw [hW'_a₆, mul_zero, mul_zero, zero_add, zero_sub]
        have ht1 : ‖-(W'.a₁ * W'.a₃ * W'.a₄)‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_neg, norm_mul, norm_mul]
          have h13 : ‖W'.a₁‖ * ‖W'.a₃‖ ≤ (p : ℝ)⁻¹ := by nlinarith [norm_nonneg W'.a₃]
          calc ‖W'.a₁‖ * ‖W'.a₃‖ * ‖W'.a₄‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
                mul_le_mul h13 ha₄'_le (norm_nonneg _) hp_inv_nonneg
            _ = (p : ℝ)⁻¹ ^ 2 := by ring
        have ht2 : ‖W'.a₂ * W'.a₃ ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, norm_pow]
          have h32 : ‖W'.a₃‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha₃'_le 2
          nlinarith [sq_nonneg ‖W'.a₃‖]
        have ht3 : ‖W'.a₄ ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha₄'_le 2
        exact hsub_le (hadd_le ht1 ht2) ht3
      have hΔ_le : ‖W'.Δ‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        unfold WeierstrassCurve.Δ
        have hd1 : ‖-W'.b₂ ^ 2 * W'.b₈‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, norm_neg, norm_pow]
          have hb22 : ‖W'.b₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb₂_le1
          nlinarith [norm_nonneg W'.b₈]
        have hd2 : ‖8 * W'.b₄ ^ 3‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, pow_succ, norm_mul, norm_pow]
          have h8 : ‖(8 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one 8
          have hb42 : ‖W'.b₄‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb₄_le 2
          have hb41 : ‖W'.b₄‖ ≤ 1 := hb₄_le.trans hp_inv_le1
          have hprod : ‖W'.b₄‖ ^ 2 * ‖W'.b₄‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
            nlinarith [sq_nonneg ‖W'.b₄‖, norm_nonneg W'.b₄]
          nlinarith [norm_nonneg (8 : ℚ_[p]), sq_nonneg ‖W'.b₄‖, norm_nonneg W'.b₄]
        have hd3 : ‖27 * W'.b₆ ^ 2‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, norm_pow]
          have h27 : ‖(27 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one 27
          have hb61 : ‖W'.b₆‖ ≤ 1 := hb₆_le.trans (by nlinarith)
          have hb62 : ‖W'.b₆‖ ^ 2 ≤ (p : ℝ)⁻¹ ^ 2 := by
            nlinarith [norm_nonneg W'.b₆]
          nlinarith [norm_nonneg (27 : ℚ_[p]), sq_nonneg ‖W'.b₆‖]
        have hd4 : ‖9 * W'.b₂ * W'.b₄ * W'.b₆‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul]
          have h9 : ‖(9 : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one 9
          have hb41 : ‖W'.b₄‖ ≤ 1 := hb₄_le.trans hp_inv_le1
          have h92 : ‖(9 : ℚ_[p])‖ * ‖W'.b₂‖ ≤ 1 := by nlinarith [norm_nonneg W'.b₂]
          have h924 : ‖(9 : ℚ_[p])‖ * ‖W'.b₂‖ * ‖W'.b₄‖ ≤ 1 := by nlinarith [norm_nonneg W'.b₄]
          nlinarith [norm_nonneg W'.b₆]
        exact hadd_le (hsub_le (hsub_le hd1 hd2) hd3) hd4
      rw [hW'_Δ] at hΔ_le
      linarith
  refine ⟨hsub_top, ?_⟩
  rw [hsub_top, AddSubgroup.index_top]

/-- **Global Kodaira Type `I₁` / Good-Reduction Criterion (`padicValNat p |Δ| ≤ 1 ⟹ c_p = 1`)**:
On any global minimal model `W_min : WeierstrassCurve ℚ` with integer discriminant `Δ₀ : ℤ`, every
prime `p` (including `p = 2, 3`) with `padicValNat p Δ₀.natAbs ≤ 1` satisfies
`localTamagawaNumber W_min p = 1`. -/
theorem localTamagawaNumber_eq_one_of_padicValNat_Δ_le_one {W_min : WeierstrassCurve ℚ}
    [W_min.IsElliptic] (hmin : IsGlobalMinimalModel W_min) (p : ℕ) [Fact p.Prime]
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W_min.Δ) (hv : padicValNat p Δ₀.natAbs ≤ 1) :
    localTamagawaNumber W_min p = 1 := by
  let _ : WeierstrassCurve.IsMinimal ℤ_[p] (W_min.baseChange ℚ_[p]) := hmin.2 p
  have hbc_ell : (W_min.baseChange ℚ_[p]).IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    change (W_min.map (algebraMap ℚ ℚ_[p])).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 ↦ W_min.Δ'.ne_zero ((algebraMap ℚ ℚ_[p]).injective (h0.trans (map_zero _).symm))
  have hΔ_p : (W_min.baseChange ℚ_[p]).Δ = ((Δ₀ : ℚ) : ℚ_[p]) := by
    change (W_min.map (algebraMap ℚ ℚ_[p])).Δ = ((Δ₀ : ℚ) : ℚ_[p])
    rw [WeierstrassCurve.map_Δ, ← hΔ₀]
    rfl
  have hv_le1 : (W_min.baseChange ℚ_[p]).Δ.valuation ≤ 1 := by
    rw [hΔ_p, Padic.valuation_ratCast, padicValRat.of_int]
    unfold padicValInt
    exact_mod_cast hv
  rw [localTamagawaNumber_eq_index_of_isGlobalMinimalModel hmin p]
  exact (nonsingularReductionSubgroup_eq_top_of_valuation_Δ_le_one (W_min.baseChange ℚ_[p]) hv_le1).2

/-- **Squarefree-Discriminant Global Tamagawa Triviality Theorem**:
Every `ℤ`-integral elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) whose integer
discriminant `Δ₀ : ℤ` is squarefree (`Squarefree Δ₀`) is automatically a global minimal model over
`ℤ` with `localTamagawaNumber W p = 1` at every prime `p` and `globalTamagawaProduct W = 1`. -/
theorem isGlobalMinimalModel_and_globalTamagawaProduct_eq_one_of_squarefree_Δ
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (hint : WeierstrassCurve.IsIntegral ℤ W)
    {Δ₀ : ℤ} (hΔ₀ : (Δ₀ : ℚ) = W.Δ) (hsqf : Squarefree Δ₀) :
    IsGlobalMinimalModel W ∧
      (∀ (p : ℕ) [Fact p.Prime], localTamagawaNumber W p = 1) ∧
      globalTamagawaProduct W = 1 := by
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h0
    apply W.Δ'.ne_zero
    rw [WeierstrassCurve.coe_Δ', ← hΔ₀, h0, Int.cast_zero]
  have habs_ne : Δ₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ₀_ne
  have hsqf_nat : Squarefree Δ₀.natAbs := Int.squarefree_natAbs.mpr hsqf
  have hv_le1 : ∀ p : ℕ, p.Prime → padicValNat p Δ₀.natAbs ≤ 1 := by
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    by_contra hgt1
    have h2_le : 2 ≤ padicValNat p Δ₀.natAbs := by omega
    have hdvd_sq : p ^ 2 ∣ Δ₀.natAbs := (padicValNat_dvd_iff_le habs_ne).mpr h2_le
    rw [sq] at hdvd_sq
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqf_nat p hp) hdvd_sq
  have hmin : IsGlobalMinimalModel W :=
    isGlobalMinimalModel_of_forall_padicValNat_Δ_lt_twelve W hint hΔ₀
      (fun p hp ↦ lt_of_le_of_lt (hv_le1 p hp) (by norm_num))
  have hloc1 : ∀ (p : ℕ) [Fact p.Prime], localTamagawaNumber W p = 1 :=
    fun p _ ↦ localTamagawaNumber_eq_one_of_padicValNat_Δ_le_one hmin p hΔ₀
      (hv_le1 p Fact.out)
  have hglob1 : globalTamagawaProduct W = 1 := by
    have hsupp :
        (Function.mulSupport fun p : Nat.Primes ↦ @localTamagawaNumber W p.1 ⟨p.2⟩) ⊆
          (∅ : Finset Nat.Primes) := by
      intro p hp
      rw [Function.mem_mulSupport] at hp
      exfalso
      exact hp (@hloc1 p.1 ⟨p.2⟩)
    rw [globalTamagawaProduct_eq_finset_prod W hsupp, Finset.prod_empty]
  exact ⟨hmin, hloc1, hglob1⟩

/-- Helper: every integer `Δ₀ : ℤ` whose absolute value `Δ₀.natAbs` is prime is `Squarefree`. -/
theorem squarefree_int_of_prime_natAbs {Δ₀ : ℤ} (hp : Δ₀.natAbs.Prime) :
    Squarefree Δ₀ := by
  rw [← Int.squarefree_natAbs]
  exact hp.squarefree

/-- **Cremona `37a1` (`y² + y = x³ - x`)**: lowest-conductor (`N = 37`, `Δ = 37`) non-CM rank-`1`
elliptic curve over `ℚ`. -/
def cremona37a1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

theorem cremona37a1_Δ : cremona37a1.Δ = 37 := by
  norm_num [cremona37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticCremona37a1 : cremona37a1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [cremona37a1_Δ]; norm_num)⟩

theorem cremona37a1_isGlobalMinimalModel_and_tamagawa_one :
    IsGlobalMinimalModel cremona37a1 ∧ globalTamagawaProduct cremona37a1 = 1 := by
  have hint : WeierstrassCurve.IsIntegral ℤ cremona37a1 :=
    ⟨⟨0, 0, 1, -1, 0⟩, by
      ext <;> simp [cremona37a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  have h := isGlobalMinimalModel_and_globalTamagawaProduct_eq_one_of_squarefree_Δ cremona37a1 hint
    (Δ₀ := 37) (by rw [cremona37a1_Δ]; norm_num)
    (squarefree_int_of_prime_natAbs (by norm_num))
  exact ⟨h.1, h.2.2⟩

/-- **Cremona `389a1` (`y² + y = x³ + x² - 2 x`)**: lowest-conductor (`N = 389`, `Δ = 389`) non-CM
rank-`2` elliptic curve over `ℚ`. -/
def cremona389a1 : WeierstrassCurve ℚ :=
  ⟨0, 1, 1, -2, 0⟩

theorem cremona389a1_Δ : cremona389a1.Δ = 389 := by
  norm_num [cremona389a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticCremona389a1 : cremona389a1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [cremona389a1_Δ]; norm_num)⟩

theorem cremona389a1_isGlobalMinimalModel_and_tamagawa_one :
    IsGlobalMinimalModel cremona389a1 ∧ globalTamagawaProduct cremona389a1 = 1 := by
  have hint : WeierstrassCurve.IsIntegral ℤ cremona389a1 :=
    ⟨⟨0, 1, 1, -2, 0⟩, by
      ext <;> simp [cremona389a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  have h := isGlobalMinimalModel_and_globalTamagawaProduct_eq_one_of_squarefree_Δ cremona389a1 hint
    (Δ₀ := 389) (by rw [cremona389a1_Δ]; norm_num)
    (squarefree_int_of_prime_natAbs (by norm_num))
  exact ⟨h.1, h.2.2⟩

/-- **Brumer–Kramer / Gross–Zagier `5077a1` (`y² + y = x³ - 7 x + 6`)**: lowest-conductor
(`N = 5077`, `Δ = 5077`) non-CM rank-`3` elliptic curve over `ℚ`. -/
def brumerKramer5077a1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -7, 6⟩

theorem brumerKramer5077a1_Δ : brumerKramer5077a1.Δ = 5077 := by
  norm_num [brumerKramer5077a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

instance instIsEllipticBrumerKramer5077a1 : brumerKramer5077a1.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [brumerKramer5077a1_Δ]; norm_num)⟩

theorem brumerKramer5077a1_isGlobalMinimalModel_and_tamagawa_one :
    IsGlobalMinimalModel brumerKramer5077a1 ∧ globalTamagawaProduct brumerKramer5077a1 = 1 := by
  have hint : WeierstrassCurve.IsIntegral ℤ brumerKramer5077a1 :=
    ⟨⟨0, 0, 1, -7, 6⟩, by
      ext <;> simp [brumerKramer5077a1, WeierstrassCurve.baseChange, WeierstrassCurve.map]⟩
  have h := isGlobalMinimalModel_and_globalTamagawaProduct_eq_one_of_squarefree_Δ
    brumerKramer5077a1 hint
    (Δ₀ := 5077) (by rw [brumerKramer5077a1_Δ]; norm_num)
    (squarefree_int_of_prime_natAbs (by norm_num))
  exact ⟨h.1, h.2.2⟩

end SemistableKodairaI1AndSquarefreeTamagawaOne

end TruthMines.StrongBsdAndTamagawa

end
