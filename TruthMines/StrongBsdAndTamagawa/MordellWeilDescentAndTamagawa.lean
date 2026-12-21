module

public import TruthMines.StrongBsdAndTamagawa.EulerSystemAndPadicValuation
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Néron–Tate Height Descent and Finite-Selmer Mordell–Weil Basis Existence

Proves Northcott finiteness `{Q ∈ W(ℚ) | ĥ(Q) ≤ B}.Finite` for canonical Néron–Tate height on
every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) and deduces finite generation
`AddGroup.FG W.toAffine.Point` and existence of a Mordell–Weil basis modulo torsion
`IsMordellWeilBasisModTorsion W P` from finiteness of `ellipticSelmer W hm` (`m ≥ 2`) (`0 sorry`).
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

end TruthMines.StrongBsdAndTamagawa

end
