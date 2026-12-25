module

public import TruthMines.Results.SelfDualConverseSharpness.AdmissiblePairs
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Depth-`1/N` Middle-Extension Self-Dual Counterexample Family and Level-`N` Separation

For every prime `p`, every odd integer `N ≥ 3` with `N < p`, every finite extension `F / ℚ_[p]`
inside `Qpbar p`, every level-one additive character `ψ_F`, and either parity
`par ∈ {orthogonal, symplectic}`, this module constructs a pair of non-conjugate self-dual Howe
admissible pairs `P₁, P₂ : AdmissiblePair F (2 * N)` of parity `par` supported on a common
degree-`2N` extension `E = F(ϖ_L, u)` (`e(E | F) = N`, `f(E | F) = 2`, `ϖ_L^N = ϖ_F`,
`u^2 = ε ∈ μ'_F \ (μ'_F)^2`) at depth `d = 1 / N` (integer depth `n_E = 1` on `E`, represented by
`β = u * ϖ_L⁻¹` with `σ(β) = -β`) and establishes both twist-level `N - 1` `γ`-equivalence and
twist-level `N` separation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing Polynomial
open scoped Classical

section MiddleConstruction

variable {p : ℕ} [Fact p.Prime]

/-- Upper bound `[K(α) : K] ≤ d` when `α ∈ Qpbar p` satisfies `α^d = a ∈ K` (`1 ≤ d`). -/
private theorem finrank_sup_adjoin_le_of_pow_eq
    (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K]
    {d : ℕ} (hd : 1 ≤ d) (a : K) (α : Qpbar p) (hpow : α ^ d = (a : Qpbar p)) :
    let M : IntermediateField ℚ_[p] (Qpbar p) := K ⊔ IntermediateField.adjoin ℚ_[p] {α}
    have : FiniteDimensional ℚ_[p] M := by
      have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {α}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
      exact IntermediateField.finiteDimensional_sup K _
    let _ := inclusionAlgebra (le_sup_left : K ≤ M)
    Module.finrank K M ≤ d := by
  intro M
  dsimp only
  have : FiniteDimensional ℚ_[p] M := by
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {α}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
    exact IntermediateField.finiteDimensional_sup K _
  let _ := inclusionAlgebra (le_sup_left : K ≤ M)
  have : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite ℚ_[p] K M
  let x : M := ⟨α, (le_sup_right : IntermediateField.adjoin ℚ_[p] {α} ≤ M)
    (IntermediateField.mem_adjoin_simple_self ℚ_[p] α)⟩
  have htop : K⟮x⟯ = (⊤ : IntermediateField K M) := by
    let S_qp : IntermediateField ℚ_[p] (Qpbar p) :=
      (K⟮x⟯.restrictScalars ℚ_[p]).map M.val
    have hK_le : K ≤ S_qp := by
      intro z hz
      refine ⟨algebraMap K M ⟨z, hz⟩, K⟮x⟯.algebraMap_mem ⟨z, hz⟩, rfl⟩
    have hα_le : IntermediateField.adjoin ℚ_[p] {α} ≤ S_qp := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨x, IntermediateField.mem_adjoin_simple_self K x, rfl⟩
    have hM_le : M ≤ S_qp := sup_le hK_le hα_le
    rw [eq_top_iff]
    intro y _
    obtain ⟨y', hy', hy_eq⟩ := hM_le y.2
    have hyy' : y' = y := Subtype.ext hy_eq
    rwa [← hyy']
  have hdeg_eq : Module.finrank K M = (minpoly K x).natDegree := by
    rw [← IntermediateField.finrank_top', ← htop,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
  rw [hdeg_eq]
  let P : Polynomial K := Polynomial.X ^ d - Polynomial.C a
  have hP_deg : P.natDegree = d := Polynomial.natDegree_X_pow_sub_C (n := d) (r := a)
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg
    omega
  have haeval : Polynomial.aeval x P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply sub_eq_zero.mpr
    apply Subtype.ext
    exact hpow
  have hdvd : minpoly K x ∣ P := minpoly.dvd K x haeval
  exact (Polynomial.natDegree_le_of_dvd hdvd hP_ne).trans_eq hP_deg

/-- Existence of a radical totally ramified degree-`N` extension `L = F(ϖ_L)` with `ϖ_L^N = ϖ_F`. -/
private theorem exists_totally_ramified_radical
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    {N : ℕ} (hN1 : 1 ≤ N) :
    ∃ (L : IntermediateField ℚ_[p] (Qpbar p)) (_ : FiniteDimensional ℚ_[p] L)
      (hFL : F ≤ L) (πL : Lˣ),
      ((πL : L) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p) ∧
      L = F ⊔ IntermediateField.adjoin ℚ_[p] {((πL : L) : Qpbar p)} ∧
      ordInt L πL = 1 ∧
      ramIdxRel hFL = N ∧
      resDegRel hFL = 1 ∧
      (let _ := inclusionAlgebra hFL; Module.finrank F L = N) := by
  let aF : Qpbar p := ((unifUnit F : F) : Qpbar p)
  have hPdeg : (Polynomial.X ^ N - Polynomial.C aF).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < N)]
    intro h0
    exact (by omega : N ≠ 0) (WithBot.coe_eq_zero.mp h0)
  obtain ⟨ϖ, hϖ_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ N - Polynomial.C aF) hPdeg
  have hϖ_pow : ϖ ^ N = aF := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hϖ_root
    exact sub_eq_zero.mp hϖ_root
  have hϖ_ne : ϖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hϖ_pow
    have ha_ne : aF ≠ 0 := by
      intro ha0
      exact (unifUnit F).ne_zero (Subtype.ext ha0)
    exact ha_ne hϖ_pow.symm
  let L : IntermediateField ℚ_[p] (Qpbar p) := F ⊔ IntermediateField.adjoin ℚ_[p] {ϖ}
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {ϖ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϖ).isIntegral
  have : FiniteDimensional ℚ_[p] L := IntermediateField.finiteDimensional_sup F _
  have hFL : F ≤ L := le_sup_left
  let _ := inclusionAlgebra hFL
  have hϖ_mem : ϖ ∈ L :=
    (le_sup_right : IntermediateField.adjoin ℚ_[p] {ϖ} ≤ L)
      (IntermediateField.mem_adjoin_simple_self ℚ_[p] ϖ)
  let πL : Lˣ := Units.mk0 ⟨ϖ, hϖ_mem⟩ (fun h0 => hϖ_ne (congrArg Subtype.val h0))
  have hfin_le : Module.finrank F L ≤ N :=
    finrank_sup_adjoin_le_of_pow_eq F hN1 (unifUnit F : F) ϖ hϖ_pow
  have hπL_pow_unit : πL ^ N =
      Units.map (IntermediateField.inclusion hFL).toRingHom.toMonoidHom (unifUnit F) := by
    apply Units.ext
    apply Subtype.ext
    change ϖ ^ N = aF
    exact hϖ_pow
  have hπL_norm_lt : ‖(πL : L)‖ < 1 := by
    by_contra! hge1
    have hpow_ge1 : 1 ≤ ‖(πL : L)‖ ^ N := one_le_pow₀ hge1
    have hpow_eq : ‖(πL : L)‖ ^ N = unifNorm F := by
      change ‖ϖ‖ ^ N = unifNorm F
      rw [← norm_pow, hϖ_pow]
      exact norm_val_unifUnit F
    linarith [unifNorm_lt_one F]
  have hk_pos : 0 < ordInt L πL := (ordInt_pos_iff L πL).mpr hπL_norm_lt
  have hord_eq : (N : ℤ) * ordInt L πL = (ramIdxRel hFL : ℤ) := by
    rw [← ordInt_pow L πL N, hπL_pow_unit, ordInt_map_unifUnit hFL]
  have he_ge : N ≤ ramIdxRel hFL := by
    have hz : (N : ℤ) ≤ (ramIdxRel hFL : ℤ) := by
      calc
        (N : ℤ) = (N : ℤ) * 1 := (mul_one _).symm
        _ ≤ (N : ℤ) * ordInt L πL := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        _ = (ramIdxRel hFL : ℤ) := hord_eq
    exact_mod_cast hz
  have hef : ramIdxRel hFL * resDegRel hFL = Module.finrank F L := ramIdxRel_mul_resDegRel hFL
  have hf_pos : 0 < resDegRel hFL := resDegRel_pos hFL
  have he_le : ramIdxRel hFL ≤ N := by
    have h1 : ramIdxRel hFL ≤ ramIdxRel hFL * resDegRel hFL :=
      Nat.le_mul_of_pos_right _ hf_pos
    omega
  have he_eq : ramIdxRel hFL = N := le_antisymm he_le he_ge
  have hf_eq : resDegRel hFL = 1 := by
    rw [he_eq] at hef
    have hle : N * resDegRel hFL ≤ N * 1 := by rw [mul_one, hef]; exact hfin_le
    have hf_le1 : resDegRel hFL ≤ 1 := Nat.le_of_mul_le_mul_left hle (by omega)
    omega
  have hdeg_eq : Module.finrank F L = N := by
    rw [← hef, he_eq, hf_eq, mul_one]
  have hord1 : ordInt L πL = 1 := by
    rw [he_eq] at hord_eq
    have hN_ne : (N : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hN_ne (hord_eq.trans (mul_one (N : ℤ)).symm)
  exact ⟨L, inferInstance, hFL, πL, hϖ_pow, rfl, hord1, he_eq, hf_eq, hdeg_eq⟩

/-- Every finite residue field `res F` of odd characteristic `p ≠ 2` contains a non-square unit,
lifting to `ε ∈ teichmullerSubgroup F` whose residue is a non-square in `res F`. -/
private theorem exists_nonsquare_teichmuller
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F] (hp2 : p ≠ 2) :
    ∃ (ε : teichmullerSubgroup F) (u_res : (res F)ˣ),
      teichResEquiv F ε = u_res ∧ ∀ y : res F, y ^ 2 ≠ (u_res : res F) := by
  let _ : Fintype (res F) := fintypeRes F
  have : CharP (res F) p := charP_res p F
  have hp_prime : Nat.Prime p := Fact.out
  have h2_ne : (2 : res F) ≠ 0 := by
    change ((2 : ℕ) : res F) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff (res F) p]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have := hp_prime.two_le
    omega
  have h1_ne_neg1 : (1 : res F) ≠ (-1 : res F) := by
    intro heq
    have hadd : (1 : res F) + 1 = (-1 : res F) + 1 := congrArg (· + 1) heq
    rw [neg_add_cancel] at hadd
    exact h2_ne (by simpa [one_add_one_eq_two] using hadd)
  let sqMap : res F → res F := fun y => y ^ 2
  have hnot_inj : ¬ Function.Injective sqMap := by
    intro hinj
    have hsq : sqMap 1 = sqMap (-1) := by dsimp [sqMap]; ring
    exact h1_ne_neg1 (hinj hsq)
  have hnot_surj : ¬ Function.Surjective sqMap := by
    intro hsurj
    exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨r₀, hr₀⟩ := hnot_surj
  have hr₀_ne : r₀ ≠ 0 := by
    rintro rfl
    exact hr₀ 0 (by dsimp [sqMap]; ring)
  let u_res : (res F)ˣ := Units.mk0 r₀ hr₀_ne
  refine ⟨(teichResEquiv F).symm u_res, u_res, (teichResEquiv F).apply_symm_apply u_res, ?_⟩
  intro y
  exact hr₀ y

/-- Unramified quadratic extension `E = L(u)` (`u^2 = ε`) over `L` together with its non-trivial
Galois involution `σ : E ≃ₐ[ℚ_[p]] E` fixing `L` and sending `σ(u) = -u`. -/
private theorem exists_unramified_quadratic_over_radical
    {F L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    (hp2 : p ≠ 2) (hFL : F ≤ L) (hfFL : resDegRel hFL = 1)
    (ε : teichmullerSubgroup F) (u_res : (res F)ˣ)
    (hε_res : teichResEquiv F ε = u_res)
    (hnsq : ∀ y : res F, y ^ 2 ≠ (u_res : res F)) :
    ∃ (E : IntermediateField ℚ_[p] (Qpbar p)) (_ : FiniteDimensional ℚ_[p] E)
      (hLE : L ≤ E) (u : teichmullerSubgroup E) (σ : E ≃ₐ[ℚ_[p]] E),
      E = L ⊔ IntermediateField.adjoin ℚ_[p] {((u.1 : E) : Qpbar p)} ∧
      u.1 ^ 2 = Units.map (IntermediateField.inclusion (hFL.trans hLE)).toRingHom.toMonoidHom ε.1 ∧
      ramIdxRel hLE = 1 ∧
      resDegRel hLE = 2 ∧
      (let _ := inclusionAlgebra hLE; Module.finrank L E = 2) ∧
      (let _ := inclusionAlgebra (hFL.trans hLE);
        residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ ∉
          Set.range (algebraMap (res F) (res E))) ∧
      σ ≠ AlgEquiv.refl ∧
      (∀ w : E, σ (σ w) = w) ∧
      (∀ x : L, σ (IntermediateField.inclusion hLE x) = IntermediateField.inclusion hLE x) ∧
      Units.map σ.toRingHom.toMonoidHom u.1 = -u.1 := by
  let ε_qp : Qpbar p := ((ε.1 : F) : Qpbar p)
  have hPdeg : (Polynomial.X ^ 2 - Polynomial.C ε_qp).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by omega : 0 < 2)]
    intro h0
    exact (by omega : (2 : ℕ) ≠ 0) (WithBot.coe_eq_zero.mp h0)
  obtain ⟨u_qp, hu_root⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C ε_qp) hPdeg
  have hu_pow : u_qp ^ 2 = ε_qp := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] at hu_root
    exact sub_eq_zero.mp hu_root
  have hu_ne : u_qp ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hu_pow
    exact ε.1.ne_zero (Subtype.ext hu_pow.symm)
  let E : IntermediateField ℚ_[p] (Qpbar p) := L ⊔ IntermediateField.adjoin ℚ_[p] {u_qp}
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {u_qp}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic u_qp).isIntegral
  have : FiniteDimensional ℚ_[p] E := IntermediateField.finiteDimensional_sup L _
  have hLE : L ≤ E := le_sup_left
  have hFE : F ≤ E := hFL.trans hLE
  have hu_mem : u_qp ∈ E :=
    (le_sup_right : IntermediateField.adjoin ℚ_[p] {u_qp} ≤ E)
      (IntermediateField.mem_adjoin_simple_self ℚ_[p] u_qp)
  let u_unit : Eˣ := Units.mk0 ⟨u_qp, hu_mem⟩ (fun h0 => hu_ne (congrArg Subtype.val h0))
  have hu_sq_unit : u_unit ^ 2 =
      Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom ε.1 := by
    apply Units.ext; apply Subtype.ext; exact hu_pow
  have hu_teich : u_unit ∈ teichmullerSubgroup E := by
    obtain ⟨m, hm_ndvd, hm_pow⟩ := ε.2
    have hp_prime : Nat.Prime p := Fact.out
    have h2_ndvd : ¬ p ∣ 2 := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      have := hp_prime.two_le
      omega
    refine ⟨2 * m, fun hd => (hp_prime.dvd_mul.mp hd).elim h2_ndvd hm_ndvd, ?_⟩
    rw [pow_mul, hu_sq_unit, ← map_pow, hm_pow, map_one]
  let u : teichmullerSubgroup E := ⟨u_unit, hu_teich⟩
  -- Residue of u is not in range(algebraMap (res F) (res E))
  have hu_res_not_F :
      let _ := inclusionAlgebra hFE
      residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ ∉
        Set.range (algebraMap (res F) (res E)) := by
    dsimp only
    let _ := inclusionAlgebra hFE
    rintro ⟨y, hy⟩
    apply hnsq y
    apply RingHom.injective (algebraMap (res F) (res E))
    rw [map_pow, hy]
    set u_int : integers E := ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩
    let ε_int : integers F := ⟨(ε.1 : F), (norm_mem_teichmullerSubgroup F ε.2).le⟩
    have hsq_int : u_int ^ 2 = algebraMap (integers F) (integers E) ε_int := by
      ext; exact hu_pow
    rw [← map_pow, hsq_int, ← ResidueField.algebraMap_residue]
    congr 1
    have hval := teichResEquiv_apply_val F ε
    rw [hε_res] at hval
    exact hval.symm
  -- Degree and ramification of E / L
  have hfin_le : (let _ := inclusionAlgebra hLE; Module.finrank L E) ≤ 2 := by
    let _ := inclusionAlgebra hFL
    let εL : L := IntermediateField.inclusion hFL (ε.1 : F)
    exact finrank_sup_adjoin_le_of_pow_eq L (by omega : 1 ≤ 2) εL u_qp hu_pow
  have hfLE_ge2 : 2 ≤ resDegRel hLE := by
    by_contra! hlt2
    have hf_pos : 0 < resDegRel hLE := resDegRel_pos hLE
    have hfLE_1 : resDegRel hLE = 1 := by omega
    -- Then resDegRel hFE = 1, so algebraMap (res F) (res E) is surjective!
    have hfFE_1 : resDegRel hFE = 1 := by
      have hcardE := localResCard_eq_pow_resDegRel hFE
      have hcardEL := localResCard_eq_pow_resDegRel hLE
      have hcardLF := localResCard_eq_pow_resDegRel hFL
      rw [hfLE_1, pow_one, hcardLF, hfFL, pow_one] at hcardEL
      rw [hcardEL] at hcardE
      have h1 : localResCard F ^ 1 = localResCard F ^ resDegRel hFE := by
        rw [pow_one]; exact hcardE
      exact (Nat.pow_right_injective (one_lt_resCard F) h1).symm
    let _ := inclusionAlgebra hFE
    have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ_[p] F E
    have htop : LinearMap.range (Algebra.linearMap (res F) (res E)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (RingHom.injective _), Module.finrank_self]
      exact hfFE_1.symm
    apply hu_res_not_F
    exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
  let _ := inclusionAlgebra hLE
  have : FiniteDimensional L E := Module.Finite.of_restrictScalars_finite ℚ_[p] L E
  have hef : ramIdxRel hLE * resDegRel hLE = Module.finrank L E := ramIdxRel_mul_resDegRel hLE
  have he_pos : 0 < ramIdxRel hLE := ramIdxRel_pos hLE
  have hf_eq2 : resDegRel hLE = 2 := by
    have h1 : resDegRel hLE ≤ ramIdxRel hLE * resDegRel hLE :=
      Nat.le_mul_of_pos_left _ he_pos
    dsimp only at hfin_le
    omega
  have he_eq1 : ramIdxRel hLE = 1 := by
    rw [hf_eq2] at hef
    dsimp only at hfin_le
    have hle : ramIdxRel hLE * 2 ≤ 1 * 2 := by rw [one_mul, hef]; exact hfin_le
    have := Nat.le_of_mul_le_mul_right hle (by omega)
    omega
  have hdeg2 : Module.finrank L E = 2 := by
    rw [← hef, he_eq1, hf_eq2, one_mul]
  -- Construct Galois involution σ : E ≃ₐ[ℚ_[p]] E fixing L with σ(u) = -u
  have : CharZero L := charZero p L
  have : Algebra.IsSeparable L E := Algebra.IsSeparable.of_integral L E
  have : IsScalarTower L E (Qpbar p) := inclusionAlgebra_tower hLE
  let ι₀ : E →ₐ[L] Qpbar p := IsScalarTower.toAlgHom L E (Qpbar p)
  have hcard_emb : Fintype.card (E →ₐ[L] Qpbar p) = 2 := by
    rw [AlgHom.card L E (Qpbar p), hdeg2]
  have hex_τ : ∃ τ : E →ₐ[L] Qpbar p, τ ≠ ι₀ := by
    by_contra! hall
    have hcard1 : Fintype.card (E →ₐ[L] Qpbar p) ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  obtain ⟨τ, hτ_ne⟩ := hex_τ
  have hτ_u_sq : (τ (u.1 : E)) ^ 2 = u_qp ^ 2 := by
    rw [← map_pow]
    have hεL : ((u.1 : E) ^ 2 : E) = algebraMap L E (IntermediateField.inclusion hFL (ε.1 : F)) := by
      apply Subtype.ext; exact hu_pow
    rw [hεL, τ.commutes]
    exact hu_pow.symm
  have hτ_u : τ (u.1 : E) = -u_qp := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hτ_u_sq with heq | hneg
    · exfalso
      apply hτ_ne
      let M_eq : IntermediateField ℚ_[p] E :=
        { carrier := { w : E | τ w = (w : Qpbar p) }
          add_mem' := fun {a b} ha hb => by change τ (a + b) = _; rw [map_add, ha, hb]; rfl
          mul_mem' := fun {a b} ha hb => by change τ (a * b) = _; rw [map_mul, ha, hb]; rfl
          inv_mem' := fun {a} ha => by change τ a⁻¹ = _; rw [map_inv₀, ha]; rfl
          algebraMap_mem' := fun q => by
            have hq : algebraMap ℚ_[p] E q = algebraMap L E (algebraMap ℚ_[p] L q) := rfl
            change τ (algebraMap ℚ_[p] E q) = _
            rw [hq, τ.commutes]; rfl }
      let S_qp : IntermediateField ℚ_[p] (Qpbar p) := M_eq.map E.val
      have hL_le : L ≤ S_qp := by
        intro z hz
        exact ⟨⟨z, hLE hz⟩, τ.commutes ⟨z, hz⟩, rfl⟩
      have hu_le : IntermediateField.adjoin ℚ_[p] {u_qp} ≤ S_qp := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact ⟨(u.1 : E), heq, rfl⟩
      have hE_le : E ≤ S_qp := sup_le hL_le hu_le
      ext w
      obtain ⟨w', hw', hw_eq⟩ := hE_le w.2
      have hww' : w' = w := Subtype.ext hw_eq
      rw [← hww']
      exact hw'
    · exact hneg
  have hτ_mem_E : ∀ w : E, τ w ∈ E := by
    let M_in : IntermediateField ℚ_[p] E :=
      { carrier := { w : E | τ w ∈ E }
        add_mem' := fun {a b} ha hb => by change τ (a + b) ∈ E; rw [map_add]; exact E.add_mem ha hb
        mul_mem' := fun {a b} ha hb => by change τ (a * b) ∈ E; rw [map_mul]; exact E.mul_mem ha hb
        inv_mem' := fun {a} ha => by change τ a⁻¹ ∈ E; rw [map_inv₀]; exact E.inv_mem ha
        algebraMap_mem' := fun q => by
          have hq : algebraMap ℚ_[p] E q = algebraMap L E (algebraMap ℚ_[p] L q) := rfl
          change τ (algebraMap ℚ_[p] E q) ∈ E
          rw [hq, τ.commutes]
          exact hLE (L.algebraMap_mem q) }
    let S_qp : IntermediateField ℚ_[p] (Qpbar p) := M_in.map E.val
    have hL_le : L ≤ S_qp := by
      intro z hz
      refine ⟨⟨z, hLE hz⟩, ?_, rfl⟩
      change τ (algebraMap L E ⟨z, hz⟩) ∈ E
      rw [τ.commutes]
      exact hLE hz
    have hu_le : IntermediateField.adjoin ℚ_[p] {u_qp} ≤ S_qp := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      refine ⟨(u.1 : E), ?_, rfl⟩
      change τ (u.1 : E) ∈ E
      rw [hτ_u]
      exact E.neg_mem hu_mem
    have hE_le : E ≤ S_qp := sup_le hL_le hu_le
    intro w
    obtain ⟨w', hw', hw_eq⟩ := hE_le w.2
    have hww' : w' = w := Subtype.ext hw_eq
    rwa [← hww']
  let τL : E →ₐ[L] E :=
    { toFun := fun w => ⟨τ w, hτ_mem_E w⟩
      map_one' := Subtype.ext (map_one τ)
      map_mul' := fun x y => Subtype.ext (map_mul τ x y)
      map_zero' := Subtype.ext (map_zero τ)
      map_add' := fun x y => Subtype.ext (map_add τ x y)
      commutes' := fun x => Subtype.ext (τ.commutes x) }
  have hτL_inj : Function.Injective τL := RingHom.injective τL.toRingHom
  have hτL_bij : Function.Bijective τL :=
    ⟨hτL_inj, (LinearMap.injective_iff_surjective (f := τL.toLinearMap)).mp hτL_inj⟩
  let σL : E ≃ₐ[L] E := AlgEquiv.ofBijective τL hτL_bij
  let σ : E ≃ₐ[ℚ_[p]] E :=
    { σL.toRingEquiv with
      commutes' := fun q => by
        have hq : algebraMap ℚ_[p] E q = algebraMap L E (algebraMap ℚ_[p] L q) := rfl
        change σL (algebraMap ℚ_[p] E q) = algebraMap ℚ_[p] E q
        rw [hq, σL.commutes] }
  have hσ_L : ∀ x : L, σ (IntermediateField.inclusion hLE x) = IntermediateField.inclusion hLE x :=
    fun x => σL.commutes x
  have hσ_u_val : σ (u.1 : E) = -(u.1 : E) := by
    apply Subtype.ext
    change τ (u.1 : E) = -u_qp
    exact hτ_u
  have hσ_u : Units.map σ.toRingHom.toMonoidHom u.1 = -u.1 := by
    apply Units.ext; exact hσ_u_val
  have hσ_ne_refl : σ ≠ AlgEquiv.refl := by
    intro hrefl
    have h1 : σ (u.1 : E) = (u.1 : E) := by rw [hrefl]; rfl
    rw [hσ_u_val] at h1
    have h2u : (2 : E) * (u.1 : E) = 0 := by linear_combination -h1
    have h2_ne_E : (2 : E) ≠ 0 := by
      have : CharZero E := charZero p E
      norm_num
    exact u.1.ne_zero ((mul_eq_zero.mp h2u).resolve_left h2_ne_E)
  have hσ_inv : ∀ w : E, σ (σ w) = w := by
    let M_inv : IntermediateField ℚ_[p] E :=
      { carrier := { w : E | σ (σ w) = w }
        add_mem' := fun {a b} ha hb => by
          change σ (σ (a + b)) = a + b
          have ha' : σ (σ a) = a := ha
          have hb' : σ (σ b) = b := hb
          rw [map_add, map_add, ha', hb']
        mul_mem' := fun {a b} ha hb => by
          change σ (σ (a * b)) = a * b
          have ha' : σ (σ a) = a := ha
          have hb' : σ (σ b) = b := hb
          rw [map_mul, map_mul, ha', hb']
        inv_mem' := fun {a} ha => by
          change σ (σ a⁻¹) = a⁻¹
          have ha' : σ (σ a) = a := ha
          rw [map_inv₀, map_inv₀, ha']
        algebraMap_mem' := fun q => by
          change σ (σ (algebraMap ℚ_[p] E q)) = algebraMap ℚ_[p] E q
          rw [σ.commutes, σ.commutes] }
    let S_qp : IntermediateField ℚ_[p] (Qpbar p) := M_inv.map E.val
    have hL_le : L ≤ S_qp := by
      intro z hz
      refine ⟨IntermediateField.inclusion hLE ⟨z, hz⟩, ?_, rfl⟩
      change σ (σ (IntermediateField.inclusion hLE ⟨z, hz⟩)) = _
      rw [hσ_L, hσ_L]
    have hu_le : IntermediateField.adjoin ℚ_[p] {u_qp} ≤ S_qp := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      refine ⟨(u.1 : E), ?_, rfl⟩
      change σ (σ (u.1 : E)) = (u.1 : E)
      rw [hσ_u_val, map_neg, hσ_u_val, neg_neg]
    have hE_le : E ≤ S_qp := sup_le hL_le hu_le
    intro w
    obtain ⟨w', hw', hw_eq⟩ := hE_le w.2
    have hww' : w' = w := Subtype.ext hw_eq
    rwa [← hww']
  exact ⟨E, inferInstance, hLE, u, σ, rfl, hu_sq_unit, he_eq1, hf_eq2, hdeg2,
    hu_res_not_F, hσ_ne_refl, hσ_inv, hσ_L, hσ_u⟩

/-- View `ψ x` (`ψ : AddChar M ℂ`) as a unit in `ℂˣ` with inverse `ψ (-x)`. -/
private def psiUnit {M : IntermediateField ℚ_[p] (Qpbar p)} (ψ : AddChar M ℂ) (x : M) : ℂˣ where
  val := ψ x
  inv := ψ (-x)
  val_inv := by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  inv_val := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

@[simp]
private theorem val_psiUnit {M : IntermediateField ℚ_[p] (Qpbar p)} (ψ : AddChar M ℂ) (x : M) :
    ((psiUnit ψ x : ℂˣ) : ℂ) = ψ x := rfl

/-- Depth-`1` multiplicative character on `proPUnits M = 1 + 𝒫_M^1` given by
`v ↦ ψ ((c : M) * ((v : M) - 1))` for `ordInt M c = -1`. -/
private def proPDepthOneHom
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1) : proPUnits M →* ℂˣ where
  toFun v := psiUnit ψ ((c : M) * ((v.1 : M) - 1))
  map_one' := by
    apply Units.ext
    change ψ ((c : M) * (((1 : Mˣ) : M) - 1)) = 1
    rw [Units.val_one, sub_self, mul_zero, AddChar.map_zero_eq_one]
  map_mul' v₁ v₂ := by
    apply Units.ext
    change ψ ((c : M) * (((v₁.1 * v₂.1 : Mˣ) : M) - 1)) =
      ψ ((c : M) * ((v₁.1 : M) - 1)) * ψ ((c : M) * ((v₂.1 : M) - 1))
    set y₁ : M := (v₁.1 : M) - 1
    set y₂ : M := (v₂.1 : M) - 1
    have hy₁ : y₁ ∈ idealPow M 1 := (mem_idealPow_one_iff M).mpr v₁.2
    have hy₂ : y₂ ∈ idealPow M 1 := (mem_idealPow_one_iff M).mpr v₂.2
    have hc_mem : (c : M) ∈ idealPow M (-1) := (not_mem_idealPow_succ_of_ordInt M hc).1
    have hprod_mem : (c : M) * (y₁ * y₂) ∈ idealPow M 1 := by
      have h12 : y₁ * y₂ ∈ idealPow M 2 := by simpa using mul_mem_idealPow M hy₁ hy₂
      have h1 : (-1 : ℤ) + 2 = 1 := by omega
      rw [← h1]
      exact mul_mem_idealPow M hc_mem h12
    have hsplit : (c : M) * (((v₁.1 * v₂.1 : Mˣ) : M) - 1) =
        ((c : M) * y₁ + (c : M) * y₂) + (c : M) * (y₁ * y₂) := by
      change (c : M) * ((v₁.1 : M) * (v₂.1 : M) - 1) =
        ((c : M) * ((v₁.1 : M) - 1) + (c : M) * ((v₂.1 : M) - 1)) +
          (c : M) * (((v₁.1 : M) - 1) * ((v₂.1 : M) - 1))
      ring
    rw [hsplit, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      hψ.1 _ ((mem_idealPow_one_iff M).mp hprod_mem), mul_one]

/-- Product character on `Multiplicative ℤ × μ'_M × U_M^{0+}`. -/
private def splitDepthOneHom
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ) :
    (Multiplicative ℤ × teichmullerSubgroup M × proPUnits M) →* ℂˣ where
  toFun t := z_π ^ t.1.toAdd * ξ t.2.1 * proPDepthOneHom M hψ c hc t.2.2
  map_one' := by simp
  map_mul' s t := by
    apply Units.ext
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add, map_mul, Units.val_mul]
    ring

/-- Construct a `SmoothChar M` represented at integer depth `1` by `c` (`ordInt M c = -1`) from
a uniformizer `π` (`ordInt M π = 1`), uniformizer value `z_π : ℂˣ`, and Teichmüller character
`ξ : teichmullerSubgroup M →* ℂˣ`. -/
private def mkDepthOneChar
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (π : Mˣ) (hπ : ordInt M π = 1)
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ) : SmoothChar M where
  toHom := (splitDepthOneHom M hψ c hc z_π ξ).comp (splitUnitsEquiv M π hπ).symm.toMonoidHom
  smooth' := by
    refine ⟨2, by omega, fun u hu => ?_⟩
    have hu1 : u ∈ proPUnits M :=
      (mem_idealPow_one_iff M).mp (idealPow_antitone M (by omega) hu)
    have hsplit_u : splitUnitsEquiv M π hπ (1, 1, ⟨u, hu1⟩) = u := by
      change π ^ (0 : ℤ) * (1 : Mˣ) * u = u
      simp
    have hsymm : (splitUnitsEquiv M π hπ).symm u = (1, 1, ⟨u, hu1⟩) :=
      (MulEquiv.symm_apply_eq (splitUnitsEquiv M π hπ)).mpr hsplit_u.symm
    change splitDepthOneHom M hψ c hc z_π ξ ((splitUnitsEquiv M π hπ).symm u) = 1
    rw [hsymm]
    change z_π ^ (1 : Multiplicative ℤ).toAdd * ξ 1 * proPDepthOneHom M hψ c hc ⟨u, hu1⟩ = 1
    rw [toAdd_one, zpow_zero, map_one, one_mul, one_mul]
    apply Units.ext
    change ψ ((c : M) * ((u : M) - 1)) = 1
    have hc_mem : (c : M) ∈ idealPow M (-1) := (not_mem_idealPow_succ_of_ordInt M hc).1
    have hprod1 : (c : M) * ((u : M) - 1) ∈ idealPow M 1 := by
      have h1 : (-1 : ℤ) + 2 = 1 := by omega
      rw [← h1]
      exact mul_mem_idealPow M hc_mem hu
    exact hψ.1 _ ((mem_idealPow_one_iff M).mp hprod1)

private theorem mkDepthOneChar_apply_split
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (π : Mˣ) (hπ : ordInt M π = 1)
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ)
    (n : ℤ) (ζ : teichmullerSubgroup M) (v : proPUnits M) :
    (mkDepthOneChar M π hπ hψ c hc z_π ξ).toHom (π ^ n * (ζ.1 : Mˣ) * (v.1 : Mˣ)) =
      z_π ^ n * ξ ζ * psiUnit ψ ((c : M) * ((v.1 : M) - 1)) := by
  have hsplit : splitUnitsEquiv M π hπ (Multiplicative.ofAdd n, ζ, v) =
      π ^ n * (ζ.1 : Mˣ) * (v.1 : Mˣ) := rfl
  change splitDepthOneHom M hψ c hc z_π ξ
      ((splitUnitsEquiv M π hπ).symm (splitUnitsEquiv M π hπ (Multiplicative.ofAdd n, ζ, v))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem mkDepthOneChar_apply_teich
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (π : Mˣ) (hπ : ordInt M π = 1)
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ)
    (ζ : teichmullerSubgroup M) :
    (mkDepthOneChar M π hπ hψ c hc z_π ξ).toHom ζ.1 = ξ ζ := by
  have h := mkDepthOneChar_apply_split M π hπ hψ c hc z_π ξ 0 ζ 1
  have h1 : π ^ (0 : ℤ) * (ζ.1 : Mˣ) * ((1 : proPUnits M).1 : Mˣ) = ζ.1 := by simp
  have h2 : psiUnit ψ ((c : M) * ((((1 : proPUnits M).1 : Mˣ) : M) - 1)) = 1 := by
    apply Units.ext; change ψ ((c : M) * ((1 : M) - 1)) = 1
    rw [sub_self, mul_zero, AddChar.map_zero_eq_one]
  rw [h1, zpow_zero, one_mul, h2, mul_one] at h
  exact h

private theorem mkDepthOneChar_apply_proP
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (π : Mˣ) (hπ : ordInt M π = 1)
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ)
    (v : proPUnits M) :
    (mkDepthOneChar M π hπ hψ c hc z_π ξ).toHom v.1 =
      psiUnit ψ ((c : M) * ((v.1 : M) - 1)) := by
  have h := mkDepthOneChar_apply_split M π hπ hψ c hc z_π ξ 0 1 v
  have h1 : π ^ (0 : ℤ) * ((1 : teichmullerSubgroup M).1 : Mˣ) * (v.1 : Mˣ) = v.1 := by simp
  rw [h1, zpow_zero, map_one, one_mul, one_mul] at h
  exact h

private theorem representsAtIntDepth_mkDepthOneChar
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (π : Mˣ) (hπ : ordInt M π = 1)
    {ψ : AddChar M ℂ} (hψ : IsLevelOneChar M ψ)
    (c : Mˣ) (hc : ordInt M c = -1)
    (z_π : ℂˣ) (ξ : teichmullerSubgroup M →* ℂˣ) :
    RepresentsAtIntDepth M ψ (mkDepthOneChar M π hπ hψ c hc z_π ξ) 1 c := by
  let θ := mkDepthOneChar M π hπ hψ c hc z_π ξ
  have hchar : ∀ u : Mˣ, (u : M) - 1 ∈ idealPow M 1 →
      ((θ.toHom u : ℂˣ) : ℂ) = ψ ((c : M) * ((u : M) - 1)) := by
    intro u hu
    have hu_p : u ∈ proPUnits M := (mem_idealPow_one_iff M).mp hu
    rw [show u = (⟨u, hu_p⟩ : proPUnits M).1 from rfl,
      mkDepthOneChar_apply_proP M π hπ hψ c hc z_π ξ ⟨u, hu_p⟩, val_psiUnit]
  refine ⟨le_rfl, ?_, ?_, by simpa using hc, fun u hu => hchar u (by simpa using hu)⟩
  · intro u hu
    have hu2 : (u : M) - 1 ∈ idealPow M 2 := by simpa using hu
    have hc_mem : (c : M) ∈ idealPow M (-1) := (not_mem_idealPow_succ_of_ordInt M hc).1
    have hprod1 : (c : M) * ((u : M) - 1) ∈ idealPow M 1 := by
      have h1 : (-1 : ℤ) + 2 = 1 := by omega
      rw [← h1]; exact mul_mem_idealPow M hc_mem hu2
    apply Units.ext
    rw [hchar u (idealPow_antitone M (by omega) hu2), Units.val_one]
    exact hψ.1 _ ((mem_idealPow_one_iff M).mp hprod1)
  · obtain ⟨z, hz_le, hz_ne⟩ := hψ.2
    let y : M := ((c⁻¹ : Mˣ) : M) * z
    have hcinv_1 : ((c⁻¹ : Mˣ) : M) ∈ idealPow M 1 := by
      rw [mem_idealPow_iff_ordInt M (c⁻¹).ne_zero]
      have hmk : Units.mk0 ((c⁻¹ : Mˣ) : M) (c⁻¹).ne_zero = c⁻¹ := Units.ext rfl
      rw [hmk, ordInt_inv, hc]; omega
    have hy_1 : y ∈ idealPow M 1 := by
      have hidx : (1 : ℤ) + 0 = 1 := add_zero 1
      rw [← hidx]
      exact mul_mem_idealPow M hcinv_1 ((mem_idealPow_zero_iff M).mpr hz_le)
    have h1y_ne : (1 : M) + y ≠ 0 := by
      intro h0
      have hy_lt : ‖y‖ < 1 := (mem_idealPow_one_iff M).mp hy_1
      have hyeq : y = -1 := eq_neg_of_add_eq_zero_right h0
      rw [hyeq, norm_neg, norm_one] at hy_lt
      exact lt_irrefl 1 hy_lt
    let u₀ : Mˣ := Units.mk0 (1 + y) h1y_ne
    have hu₀_sub : (u₀ : M) - 1 = y := by change (1 + y) - 1 = y; ring
    refine ⟨u₀, by simpa [hu₀_sub] using hy_1, ?_⟩
    intro h1
    apply hz_ne
    have hev := hchar u₀ (hu₀_sub.symm ▸ hy_1)
    have hmul : (c : M) * y = z := by
      dsimp [y]
      rw [← mul_assoc]
      have hc1 : (c : M) * ((c⁻¹ : Mˣ) : M) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hc1, one_mul]
    rw [h1, Units.val_one, hu₀_sub, hmul] at hev
    exact hev.symm

private theorem norm_natCast_le_one_ultrametric {R : Type*} [NormedField R] [IsUltrametricDist R]
    (n : ℕ) : ‖(n : R)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max (k : R) 1).trans (by rw [norm_one]; exact max_le ih le_rfl)

/-- For any principal unit `v ∈ proPUnits K`, `(v^p : K) - 1 ∈ 𝒫_K^2`. -/
private theorem pow_p_sub_one_mem_idealPow_two
    (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K]
    (v : proPUnits K) :
    (((v.1 ^ p : Kˣ) : K) - 1) ∈ idealPow K 2 := by
  have hp_prime : Nat.Prime p := Fact.out
  set y : K := (v.1 : K) - 1
  have hy1 : y ∈ idealPow K 1 := (mem_idealPow_one_iff K).mpr v.2
  have hy0 : y ∈ idealPow K 0 := idealPow_antitone K (by omega) hy1
  have hy_pow0 : ∀ k : ℕ, y ^ k ∈ idealPow K 0 := by
    intro k
    rw [mem_idealPow_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg y) ((mem_idealPow_zero_iff K).mp hy0)
  have hval : ((v.1 ^ p : Kˣ) : K) - 1 = (y + 1) ^ p - 1 := by
    rw [Units.val_pow_eq_pow_val]
    have : (v.1 : K) = y + 1 := by dsimp [y]; ring
    rw [this]
  rw [hval, add_pow]
  let term (i : ℕ) : K := y ^ i * (1 : K) ^ (p - i) * (p.choose i : K)
  change (∑ i ∈ Finset.range (p + 1), term i) - 1 ∈ idealPow K 2
  rw [Finset.sum_range_succ]
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp_prime.pos
  rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hterm0 : term 0 = 1 := by simp [term]
  have htermp : term p = y ^ p := by simp [term]
  rw [hterm0, htermp]
  have hcancel : (1 + ∑ x ∈ (Finset.range p).erase 0, term x + y ^ p) - 1 =
      (∑ x ∈ (Finset.range p).erase 0, term x) + y ^ p := by ring
  rw [hcancel]
  refine (idealPow K 2).add_mem ?_ ?_
  · refine AddSubgroup.sum_mem (idealPow K 2) fun i hi => ?_
    have hi_ne0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hi_lt : i < p := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    have hyi : y ^ i ∈ idealPow K 1 := by
      have hi_eq : i = (i - 1) + 1 := by omega
      rw [hi_eq, pow_succ]
      have hidx : (0 : ℤ) + 1 = 1 := zero_add 1
      rw [← hidx]
      exact mul_mem_idealPow K (hy_pow0 (i - 1)) hy1
    obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp_prime hi_ne0 hi_lt
    have hchoose : ((p.choose i : ℕ) : K) ∈ idealPow K 1 := by
      rw [mem_idealPow_one_iff, hq, Nat.cast_mul, norm_mul, norm_p p K]
      have hp_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
      calc
        (p : ℝ)⁻¹ * ‖(q : K)‖ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (norm_natCast_le_one_ultrametric q) (by positivity)
        _ < 1 := by rw [mul_one]; exact hp_lt
    have hterm_eq : term i = y ^ i * (p.choose i : K) := by simp [term]
    rw [hterm_eq]
    have hidx : (1 : ℤ) + 1 = 2 := by omega
    rw [← hidx]
    exact mul_mem_idealPow K hyi hchoose
  · have hy_p : y ^ p = y ^ (p - 2) * (y * y) := by
      rw [← sq, ← pow_add, show p - 2 + 2 = p by have := hp_prime.two_le; omega]
    rw [hy_p]
    have hy2 : y * y ∈ idealPow K 2 := by simpa using mul_mem_idealPow K hy1 hy1
    have hidx : (0 : ℤ) + 2 = 2 := zero_add 2
    rw [← hidx]
    exact mul_mem_idealPow K (hy_pow0 (p - 2)) hy2

/-- Howe admissibility condition (ii) holds automatically for any depth-`1` character on `K`
over any subfield `M ≤ K` with `¬ p ∣ [K : M]`. -/
private theorem unram_of_proP_norm_of_depth_one
    {K : IntermediateField ℚ_[p] (Qpbar p)} [FiniteDimensional ℚ_[p] K]
    {ψK : AddChar K ℂ} (_hψK : IsLevelOneChar K ψK)
    {θ : SmoothChar K} {c : Kˣ} (hrep : RepresentsAtIntDepth K ψK θ 1 c)
    (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M]
    (hMK : M ≤ K)
    (hndvd : ¬ p ∣ (let _ := inclusionAlgebra hMK; Module.finrank M K))
    (θ₀ : proPUnits M →* ℂˣ)
    (hfac : ∀ v : proPUnits K,
      θ.toHom v.1 = θ₀ ⟨normUnitsHom hMK v.1, norm_map_mem_proPUnits hMK v.2⟩) :
    ramIdxRel hMK = 1 := by
  let _ := inclusionAlgebra hMK
  have : FiniteDimensional M K := Module.Finite.of_restrictScalars_finite ℚ_[p] M K
  set d : ℕ := Module.finrank M K
  by_contra hne1
  have he_pos : 0 < ramIdxRel hMK := ramIdxRel_pos hMK
  have he_ge2 : 2 ≤ ramIdxRel hMK := by omega
  obtain ⟨_, htriv2, ⟨u₀, hu₀_1, hu₀_ne⟩, _, _⟩ := hrep
  let v₀ : proPUnits K := ⟨u₀, (mem_idealPow_one_iff K).mp hu₀_1⟩
  let w₀ : proPUnits M := ⟨normUnitsHom hMK u₀, norm_map_mem_proPUnits hMK v₀.2⟩
  -- 1. `(θ₀ w₀) ^ p = 1` because `v₀ ^ p ∈ 1 + 𝒫_K^2`
  have hpow_p : (θ₀ w₀) ^ p = 1 := by
    have h1 : (θ₀ w₀) ^ p = θ₀ (w₀ ^ p) := (map_pow θ₀ w₀ p).symm
    have hw_pow : w₀ ^ p = ⟨normUnitsHom hMK ((v₀ ^ p).1), norm_map_mem_proPUnits hMK (v₀ ^ p).2⟩ := by
      apply Subtype.ext
      exact (map_pow (normUnitsHom hMK) v₀.1 p).symm
    rw [h1, hw_pow, ← hfac (v₀ ^ p)]
    exact htriv2 (v₀ ^ p).1 (by simpa using pow_p_sub_one_mem_idealPow_two K v₀)
  -- 2. `(θ₀ w₀) ^ d = 1` because `ι_MK(w₀) ∈ 1 + 𝒫_K^{e(K|M)} ⊆ 1 + 𝒫_K^2` and `N_{K/M}(ι_MK(w₀)) = w₀^d`
  have hpow_d : (θ₀ w₀) ^ d = 1 := by
    let ιw : Kˣ := Units.map (IntermediateField.inclusion hMK).toRingHom.toMonoidHom w₀.1
    have hιw_2 : (ιw : K) - 1 ∈ idealPow K 2 := by
      rw [mem_idealPow_iff]
      have hw1 : (w₀.1 : M) - 1 ∈ idealPow M 1 := (mem_idealPow_one_iff M).mpr w₀.2
      rw [mem_idealPow_iff, zpow_one, ← unifNorm_pow_ramIdxRel hMK] at hw1
      have hnorm_eq : ‖(ιw : K) - 1‖ = ‖(w₀.1 : M) - 1‖ := by
        change ‖((w₀.1 : M) : Qpbar p) - 1‖ = ‖(w₀.1 : M) - 1‖
        rfl
      rw [hnorm_eq]
      refine hw1.trans ?_
      rw [← zpow_natCast, zpow_unifNorm_anti_iff K]
      exact_mod_cast he_ge2
    have hιw_p : ιw ∈ proPUnits K :=
      (mem_idealPow_one_iff K).mp (idealPow_antitone K (by omega) hιw_2)
    have hnorm_ιw : normUnitsHom hMK ιw = w₀.1 ^ d := by
      apply Units.ext
      change Algebra.norm M (algebraMap M K (w₀.1 : M)) = ((w₀.1 ^ d : Mˣ) : M)
      rw [Algebra.norm_algebraMap, Units.val_pow_eq_pow_val]
    have hw_d : w₀ ^ d = ⟨normUnitsHom hMK ιw, norm_map_mem_proPUnits hMK hιw_p⟩ := by
      apply Subtype.ext
      exact hnorm_ιw.symm
    rw [← map_pow θ₀ w₀ d, hw_d, ← hfac ⟨ιw, hιw_p⟩]
    exact htriv2 ιw (by simpa using hιw_2)
  -- 3. `gcd(p, d) = 1` forces `θ₀ w₀ = 1`, contradicting `θ.toHom u₀ ≠ 1`
  have hcop : Nat.Coprime p d := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hndvd
  have hdvd1 : orderOf (θ₀ w₀) ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_p) (orderOf_dvd_of_pow_eq_one hpow_d)
  have h1 : θ₀ w₀ = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
  exact hu₀_ne ((hfac v₀).trans h1)

/-- Complex phase `exp(2πi * z.val / m)` as a unit in `ℂˣ`, trivial iff `z = 0`. -/
private def zmodUnitPhase (m : ℕ) [NeZero m] (z : ZMod m) : ℂˣ where
  val := Complex.exp ((2 * Real.pi * ((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
  inv := Complex.exp ((2 * Real.pi * -((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
  val_inv := by
    rw [← Complex.exp_add]
    have h0 : ((2 * Real.pi * ((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) +
        ((2 * Real.pi * -((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  inv_val := by
    rw [← Complex.exp_add]
    have h0 : ((2 * Real.pi * -((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) +
        ((2 * Real.pi * ((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]

private theorem zmodUnitPhase_add (m : ℕ) [NeZero m] (a b : ZMod m) :
    zmodUnitPhase m (a + b) = zmodUnitPhase m a * zmodUnitPhase m b := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  apply Units.ext
  change Complex.exp ((2 * Real.pi * (((a + b).val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) =
    Complex.exp ((2 * Real.pi * ((a.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) *
      Complex.exp ((2 * Real.pi * ((b.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
  rw [← Complex.exp_add]
  let q : ℕ := (a.val + b.val) / m
  have hnat : (a + b).val + m * q = a.val + b.val := by
    rw [ZMod.val_add, add_comm]
    exact Nat.div_add_mod (a.val + b.val) m
  have hmod : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (q : ℝ) * (m : ℝ) := by
    have hc := congrArg (fun k : ℕ => (k : ℝ)) hnat
    push_cast at hc
    linarith
  have hexp :
      ((2 * Real.pi * (((a + b).val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) =
        (((2 * Real.pi * ((a.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) +
          ((2 * Real.pi * ((b.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I)) +
          ((2 * Real.pi * -(q : ℝ) : ℝ) * Complex.I) := by
    rw [hmod]
    have hreal : ((a.val : ℝ) + (b.val : ℝ) - (q : ℝ) * (m : ℝ)) / (m : ℝ) =
        (a.val : ℝ) / (m : ℝ) + (b.val : ℝ) / (m : ℝ) - (q : ℝ) := by
      field_simp [hm_pos.ne']
    rw [hreal]
    push_cast
    ring
  have hper : Complex.exp ((2 * Real.pi * -(q : ℝ) : ℝ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨-(q : ℤ), by push_cast; ring⟩
  rw [hexp, Complex.exp_add, hper, mul_one]

private theorem zmodUnitPhase_eq_one_iff (m : ℕ) [NeZero m] (z : ZMod m) :
    zmodUnitPhase m z = 1 ↔ z = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  constructor
  · intro h1
    have hval : Complex.exp ((2 * Real.pi * ((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) = 1 :=
      congrArg Units.val h1
    rw [Complex.exp_eq_one_iff] at hval
    obtain ⟨t, ht⟩ := hval
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hfrac_c : (((z.val : ℝ) / (m : ℝ) : ℝ) : ℂ) = (t : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc
        (((z.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = ((2 * Real.pi * ((z.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) := by push_cast; ring
        _ = (t : ℂ) * (2 * Real.pi * Complex.I) := ht
    have hfrac_r : (z.val : ℝ) / (m : ℝ) = (t : ℝ) := by exact_mod_cast hfrac_c
    have hz_eq : (z.val : ℝ) = (t : ℝ) * (m : ℝ) := (div_eq_iff hm_pos.ne').mp hfrac_r
    have hz_lt : (z.val : ℝ) < (m : ℝ) := by exact_mod_cast z.val_lt
    have hz_nonneg : (0 : ℝ) ≤ (z.val : ℝ) := Nat.cast_nonneg _
    have ht_gt : (-1 : ℝ) < (t : ℝ) := by
      nlinarith
    have ht_lt : (t : ℝ) < (1 : ℝ) := by
      nlinarith
    have ht_z : t = 0 := by
      have h1' : (-1 : ℤ) < t := by exact_mod_cast ht_gt
      have h2' : t < (1 : ℤ) := by exact_mod_cast ht_lt
      omega
    subst ht_z
    simp only [Int.cast_zero, zero_mul, Nat.cast_eq_zero] at hz_eq
    exact (ZMod.val_eq_zero z).mp hz_eq
  · rintro rfl
    apply Units.ext
    change Complex.exp ((2 * Real.pi * (((0 : ZMod m).val : ℝ) / (m : ℝ)) : ℝ) * Complex.I) = 1
    simp

/-- For an extension `F ≤ E` with `resDegRel hFE = 2` and `p ≠ 2`, there exists a character
`ξ_res : (res E)ˣ →* ℂˣ` whose kernel is exact (`ξ_res x = 1 ↔ x ^ (2 * (resCard F - 1)) = 1`),
and which is non-trivial when `5 ≤ resCard F`. -/
private theorem exists_resE_sep_char
    {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hp2 : p ≠ 2) (hp5 : 5 ≤ p) (hFE : F ≤ E) (hfFE : resDegRel hFE = 2) :
    ∃ ξ_res : (res E)ˣ →* ℂˣ,
      (∀ x : (res E)ˣ, ξ_res x = 1 ↔ x ^ (2 * (resCard F - 1)) = 1) ∧
      (∃ g₀ : (res E)ˣ, ξ_res g₀ ≠ 1) := by
  let _ : Fintype (res F) := fintypeRes F
  let _ : Fintype (res E) := fintypeRes E
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  set qF : ℕ := resCard F
  set qE : ℕ := resCard E
  have hqE_sq : qE = qF ^ 2 := by
    have h := localResCard_eq_pow_resDegRel hFE
    rw [hfFE] at h
    exact h
  have hcard_resQp : Nat.card (res ℚ_[p]) = p := by
    rw [Nat.card_congr (resQpEquiv p).toEquiv, Nat.card_zmod]
  have hqF_pow : qF = p ^ Module.finrank (res ℚ_[p]) (res F) := by
    dsimp [qF, resCard]
    rw [Module.natCard_eq_pow_finrank (K := res ℚ_[p]) (V := res F), hcard_resQp]
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  have hqF_odd : Odd qF := by
    rw [hqF_pow]
    exact hp_odd.pow
  have hqF_ge5 : 5 ≤ qF := by
    have hpos : 0 < Module.finrank (res ℚ_[p]) (res F) := Module.finrank_pos
    calc
      5 ≤ p := hp5
      _ ≤ p ^ Module.finrank (res ℚ_[p]) (res F) := Nat.le_self_pow hpos.ne' p
      _ = qF := hqF_pow.symm
  -- Cardinality of `(res E)ˣ` is `qE - 1 = qF^2 - 1`
  let n : ℕ := qF ^ 2 - 1
  have hn_pos : 0 < n := by
    have : 25 ≤ qF ^ 2 := by nlinarith
    dsimp [n]; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcard_units : Fintype.card (res E)ˣ = n := by
    let eOpt : Option (res E)ˣ ≃ res E :=
      { toFun := fun o => match o with | none => 0 | some u => (u : res E)
        invFun := fun x => if hx : x = 0 then none else some (Units.mk0 x hx)
        left_inv := fun o => by
          cases o with
          | none => simp
          | some u => simp [u.ne_zero]
        right_inv := fun x => by
          by_cases hx : x = 0 <;> simp [hx] }
    have hopt := Fintype.card_congr eOpt
    rw [Fintype.card_option] at hopt
    have hcardE : Fintype.card (res E) = qE := (Nat.card_eq_fintype_card (α := res E)).symm
    rw [hcardE, hqE_sq] at hopt
    dsimp [n]; omega
  -- Cyclic generator `g₀` of `(res E)ˣ` of order `n`
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := (res E)ˣ)
  have htop_z : Subgroup.zpowers g₀ = ⊤ := eq_top_iff.mpr fun x _ => hg₀ x
  have hord_g₀ : orderOf g₀ = n := by
    rw [← Nat.card_zpowers g₀, htop_z, Subgroup.card_top, Nat.card_eq_fintype_card, hcard_units]
  let powZ (k : ZMod n) : (res E)ˣ := g₀ ^ k.val
  have hpowZ_inj : Function.Injective powZ := by
    intro a b hab
    dsimp [powZ] at hab
    have hlt_a : a.val < orderOf g₀ := hord_g₀.symm ▸ a.val_lt
    have hlt_b : b.val < orderOf g₀ := hord_g₀.symm ▸ b.val_lt
    have heq_val : a.val = b.val := by
      rcases le_total b.val a.val with hle | hle
      · have hsplit : g₀ ^ a.val = g₀ ^ (a.val - b.val) * g₀ ^ b.val := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hsplit] at hab
        have h1 : g₀ ^ (a.val - b.val) = 1 := mul_right_cancel (hab.trans (one_mul _).symm)
        have hdvd : orderOf g₀ ∣ (a.val - b.val) := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hsub0 : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have hsplit : g₀ ^ b.val = g₀ ^ (b.val - a.val) * g₀ ^ a.val := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        rw [hsplit] at hab
        have h1 : g₀ ^ (b.val - a.val) = 1 := mul_right_cancel (hab.symm.trans (one_mul _).symm)
        have hdvd : orderOf g₀ ∣ (b.val - a.val) := orderOf_dvd_iff_pow_eq_one.mpr h1
        have hsub0 : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    exact ZMod.val_injective n heq_val
  have hpowZ_bij : Function.Bijective powZ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hpowZ_inj, by rw [ZMod.card, hcard_units]⟩
  let dlog : (res E)ˣ ≃ ZMod n := (Equiv.ofBijective powZ hpowZ_bij).symm
  have hdlog_apply : ∀ x : (res E)ˣ, powZ (dlog x) = x := fun x =>
    (Equiv.ofBijective powZ hpowZ_bij).apply_symm_apply x
  have hdlog_spec : ∀ x : (res E)ˣ, g₀ ^ (dlog x).val = x := hdlog_apply
  have hpowZ_add : ∀ a b : ZMod n, powZ (a + b) = powZ a * powZ b := by
    intro a b
    dsimp [powZ]
    rw [ZMod.val_add]
    have hmod_eq : (a.val + b.val) % n = (a.val + b.val) % orderOf g₀ := by rw [hord_g₀]
    rw [hmod_eq, pow_mod_orderOf, pow_add]
  have hdlog_one : dlog 1 = 0 := by
    apply hpowZ_inj
    rw [hdlog_apply]
    dsimp [powZ]; simp
  have hdlog_mul : ∀ x y : (res E)ˣ, dlog (x * y) = dlog x + dlog y := by
    intro x y
    apply hpowZ_inj
    rw [hdlog_apply, hpowZ_add, hdlog_apply, hdlog_apply]
  -- Factor `n = qF^2 - 1 = k₀ * m` where `k₀ = 2 * (qF - 1)` and `m = (qF + 1) / 2`
  let k₀ : ℕ := 2 * (qF - 1)
  let m : ℕ := (qF + 1) / 2
  obtain ⟨r, hr⟩ := hqF_odd
  have h2m : 2 * m = qF + 1 := by
    dsimp [m]; omega
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hk₀_pos : 0 < k₀ := by dsimp [k₀]; omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hk₀m : k₀ * m = n := by
    dsimp [k₀, n]
    have h1 : 2 * (qF - 1) * m = (qF - 1) * (2 * m) := by ring
    rw [h1, h2m]
    zify [show 1 ≤ qF by omega, show 1 ≤ qF ^ 2 by nlinarith]
    ring
  have hm_dvd_n : m ∣ n := ⟨k₀, by rw [mul_comm]; exact hk₀m.symm⟩
  let proj : ZMod n →+* ZMod m := ZMod.castHom hm_dvd_n (ZMod m)
  let ξ_res : (res E)ˣ →* ℂˣ :=
    { toFun := fun x => zmodUnitPhase m (proj (dlog x))
      map_one' := by rw [hdlog_one, map_zero]; exact (zmodUnitPhase_eq_one_iff m 0).mpr rfl
      map_mul' := fun x y => by rw [hdlog_mul, map_add, zmodUnitPhase_add] }
  have hker : ∀ x : (res E)ˣ, ξ_res x = 1 ↔ x ^ k₀ = 1 := by
    intro x
    change zmodUnitPhase m (proj (dlog x)) = 1 ↔ x ^ k₀ = 1
    rw [zmodUnitPhase_eq_one_iff]
    have hproj_val : proj (dlog x) = ((dlog x).val : ZMod m) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (dlog x)]
      exact map_natCast proj (dlog x).val
    rw [hproj_val, ZMod.natCast_eq_zero_iff]
    calc
      m ∣ (dlog x).val ↔ k₀ * m ∣ k₀ * (dlog x).val := (Nat.mul_dvd_mul_iff_left hk₀_pos).symm
      _ ↔ orderOf g₀ ∣ k₀ * (dlog x).val := by rw [hk₀m, hord_g₀]
      _ ↔ g₀ ^ (k₀ * (dlog x).val) = 1 := orderOf_dvd_iff_pow_eq_one
      _ ↔ (g₀ ^ (dlog x).val) ^ k₀ = 1 := by rw [mul_comm, pow_mul]
      _ ↔ x ^ k₀ = 1 := by rw [hdlog_spec]
  refine ⟨ξ_res, hker, ⟨g₀, ?_⟩⟩
  rw [Ne, hker]
  intro hpow1
  have hdvd : orderOf g₀ ∣ k₀ := orderOf_dvd_iff_pow_eq_one.mpr hpow1
  have hk₀_lt : k₀ < orderOf g₀ := by
    rw [hord_g₀, ← hk₀m]
    nlinarith
  have hk₀_0 : k₀ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hk₀_lt
  omega

private theorem sub_eq_of_finrank_eq_one
    {M K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] K]
    (hMK : M ≤ K)
    (hdeg1 : (let _ := inclusionAlgebra hMK; Module.finrank M K) = 1) :
    M = K := by
  let _ := inclusionAlgebra hMK
  have : FiniteDimensional M K := Module.Finite.of_restrictScalars_finite ℚ_[p] M K
  have htop : LinearMap.range (Algebra.linearMap M K) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (RingHom.injective _), Module.finrank_self]
    exact hdeg1.symm
  apply le_antisymm hMK
  intro x hx
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp
    (htop.symm ▸ (Submodule.mem_top : (⟨x, hx⟩ : K) ∈ ⊤))
  have hxy : (y : Qpbar p) = x := congrArg Subtype.val hy
  rw [← hxy]
  exact y.2

private theorem card_finset_roots_le_natDegree {R : Type*} [Field R] [DecidableEq R]
    {P : Polynomial R} (hP : P ≠ 0) (S : Finset R)
    (hroots : ∀ x ∈ S, Polynomial.eval x P = 0) :
    S.card ≤ P.natDegree := by
  have hsub : S.val ≤ P.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    exact (Polynomial.mem_roots hP).mpr (hroots x hx)
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)

private theorem pow_card_resF_sub_one_ne_one_of_not_mem_range
    {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hFE : F ≤ E) (x : (res E)ˣ)
    (hnot :
      let _ := inclusionAlgebra hFE
      (x : res E) ∉ Set.range (algebraMap (res F) (res E))) :
    x ^ (resCard F - 1) ≠ 1 := by
  let _ := inclusionAlgebra hFE
  let _ : Fintype (res F) := fintypeRes F
  let _ : Fintype (res E) := fintypeRes E
  set qF : ℕ := resCard F
  have h1_lt : 1 < qF := one_lt_resCard F
  have hcard_uF : Fintype.card (res F)ˣ = qF - 1 := by
    let eOpt : Option (res F)ˣ ≃ res F :=
      { toFun := fun o => match o with | none => 0 | some u => (u : res F)
        invFun := fun y => if hy : y = 0 then none else some (Units.mk0 y hy)
        left_inv := fun o => by cases o with | none => simp | some u => simp [u.ne_zero]
        right_inv := fun y => by by_cases hy : y = 0 <;> simp [hy] }
    have hopt := Fintype.card_congr eOpt
    rw [Fintype.card_option] at hopt
    have hcardF : Fintype.card (res F) = qF := (Nat.card_eq_fintype_card (α := res F)).symm
    rw [hcardF] at hopt
    omega
  intro hx_pow
  let emb (y : (res F)ˣ) : res E := algebraMap (res F) (res E) (y : res F)
  have hemb_inj : Function.Injective emb := fun a b hab =>
    Units.ext ((RingHom.injective (algebraMap (res F) (res E))) hab)
  let T : Finset (res E) := Finset.univ.image emb
  have hT_card : T.card = qF - 1 := by
    rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, hcard_uF]
  have hx_not_T : (x : res E) ∉ T := by
    intro hxT
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hxT
    exact hnot ⟨(y : res F), hy⟩
  let S : Finset (res E) := insert (x : res E) T
  have hS_card : S.card = qF := by
    rw [Finset.card_insert_of_notMem hx_not_T, hT_card]; omega
  let P : Polynomial (res E) := Polynomial.X ^ (qF - 1) - Polynomial.C 1
  have hP_deg : P.natDegree = qF - 1 := Polynomial.natDegree_X_pow_sub_C (n := qF - 1) (r := 1)
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hS_roots : ∀ z ∈ S, Polynomial.eval z P = 0 := by
    intro z hz
    dsimp [P]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hzT
    · exact (Units.val_pow_eq_pow_val x (qF - 1)).symm.trans (congrArg Units.val hx_pow)
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hzT
      dsimp [emb]
      rw [← map_pow, ← Units.val_pow_eq_pow_val]
      have hy1 : y ^ (qF - 1) = 1 := by rw [← hcard_uF]; exact pow_card_eq_one
      rw [hy1, Units.val_one, map_one]
  have hle := card_finset_roots_le_natDegree hP_ne S hS_roots
  rw [hS_card, hP_deg] at hle
  omega

/-- Product over all `F`-embeddings `τ : L →ₐ[F] Qpbar p` of `x + τ(π_L⁻¹)` for a radical
extension `L = F(π_L)` (`π_L^N = ϖ_F`, `[L : F] = N` odd) equals `x^N + ϖ_F⁻¹`. -/
private theorem prod_embeddings_radical_inv_eq
    {F L : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    (hFL : F ≤ L) {N : ℕ} (hN1 : 1 ≤ N) (hNodd : Odd N) (πL : Lˣ)
    (hϖ_pow : ((πL : L) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (hL_gen : L = F ⊔ IntermediateField.adjoin ℚ_[p] {((πL : L) : Qpbar p)})
    (hdegFL : (let _ := inclusionAlgebra hFL; Module.finrank F L) = N)
    (x : Qpbar p) :
    (let _ := inclusionAlgebra hFL
     have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
     ∏ τ : L →ₐ[F] Qpbar p, (x + τ ((πL⁻¹ : Lˣ) : L))) =
      x ^ N + (((unifUnit F : F) : Qpbar p))⁻¹ := by
  dsimp only
  let _ := inclusionAlgebra hFL
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ_[p] F L
  have : CharZero F := charZero p F
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  have : IsScalarTower F L (Qpbar p) := inclusionAlgebra_tower hFL
  let aF : Qpbar p := ((unifUnit F : F) : Qpbar p)
  let P₁ : Polynomial (Qpbar p) :=
    ∏ τ : L →ₐ[F] Qpbar p, (Polynomial.X + Polynomial.C (τ ((πL⁻¹ : Lˣ) : L)))
  let P₂ : Polynomial (Qpbar p) := Polynomial.X ^ N + Polynomial.C (aF⁻¹)
  suffices hP : P₁ = P₂ by
    have hev := congrArg (Polynomial.eval x) hP
    dsimp [P₁, P₂] at hev
    rw [Polynomial.eval_prod] at hev
    have hLHS : (∏ τ : L →ₐ[F] Qpbar p,
        Polynomial.eval x (Polynomial.X + Polynomial.C (τ ((πL⁻¹ : Lˣ) : L)))) =
        ∏ τ : L →ₐ[F] Qpbar p, (x + τ ((πL⁻¹ : Lˣ) : L)) := by
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [hLHS, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hev
    exact hev
  have hP₁_monic : P₁.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_add_C _
  have hP₁_deg : P₁.natDegree = N := by
    dsimp [P₁]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun τ _ => Polynomial.monic_X_add_C _)]
    have hsum : (∑ τ : L →ₐ[F] Qpbar p,
        (Polynomial.X + Polynomial.C (τ ((πL⁻¹ : Lˣ) : L))).natDegree) =
        ∑ _τ : L →ₐ[F] Qpbar p, 1 := by
      refine Finset.sum_congr rfl fun τ _ => Polynomial.natDegree_X_add_C _
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      AlgHom.card F L (Qpbar p), hdegFL]
  have hsub_deg_le : (P₁ - P₂).natDegree ≤ N - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_sub, sub_eq_zero]
    by_cases hkN : k = N
    · rw [hkN]
      have hc1 : P₁.coeff N = 1 := by rw [← hP₁_deg]; exact hP₁_monic.leadingCoeff
      have hc2 : P₂.coeff N = 1 := by
        dsimp [P₂]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
      rw [hc1, hc2]
    · have hk_gt : N < k := by omega
      have hc1 : P₁.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hP₁_deg ▸ hk_gt)
      have hc2 : P₂.coeff k = 0 := by
        dsimp [P₂]
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        simp only [hk_gt.ne', ↓reduceIte, zero_add]
        exact Polynomial.coeff_C_of_ne_zero (by omega)
      rw [hc1, hc2]
  let f_emb (τ : L →ₐ[F] Qpbar p) : Qpbar p := -(τ ((πL⁻¹ : Lˣ) : L))
  have hf_inj : Function.Injective f_emb := by
    intro τ₁ τ₂ h12
    have hinv_eq : τ₁ ((πL⁻¹ : Lˣ) : L) = τ₂ ((πL⁻¹ : Lˣ) : L) := neg_inj.mp h12
    have hπ_eq : τ₁ (πL : L) = τ₂ (πL : L) := by
      have hval_inv : ((πL⁻¹ : Lˣ) : L) = (πL : L)⁻¹ := Units.val_inv_eq_inv_val πL
      rw [hval_inv, map_inv₀, map_inv₀] at hinv_eq
      exact inv_inj.mp hinv_eq
    let M_eq : IntermediateField ℚ_[p] L :=
      { carrier := { y : L | τ₁ y = τ₂ y }
        add_mem' := fun {a b} ha hb => by
          change τ₁ (a + b) = τ₂ (a + b)
          have ha' : τ₁ a = τ₂ a := ha
          have hb' : τ₁ b = τ₂ b := hb
          rw [map_add, map_add, ha', hb']
        mul_mem' := fun {a b} ha hb => by
          change τ₁ (a * b) = τ₂ (a * b)
          have ha' : τ₁ a = τ₂ a := ha
          have hb' : τ₁ b = τ₂ b := hb
          rw [map_mul, map_mul, ha', hb']
        inv_mem' := fun {a} ha => by
          change τ₁ a⁻¹ = τ₂ a⁻¹
          have ha' : τ₁ a = τ₂ a := ha
          rw [map_inv₀, map_inv₀, ha']
        algebraMap_mem' := fun q => by
          have hq : algebraMap ℚ_[p] L q = algebraMap F L (algebraMap ℚ_[p] F q) := rfl
          change τ₁ (algebraMap ℚ_[p] L q) = τ₂ (algebraMap ℚ_[p] L q)
          rw [hq, τ₁.commutes, τ₂.commutes] }
    let S_qp : IntermediateField ℚ_[p] (Qpbar p) := M_eq.map L.val
    have hF_le : F ≤ S_qp := fun z hz =>
      ⟨⟨z, hFL hz⟩, (τ₁.commutes ⟨z, hz⟩).trans (τ₂.commutes ⟨z, hz⟩).symm, rfl⟩
    have hϖ_le : IntermediateField.adjoin ℚ_[p] {((πL : L) : Qpbar p)} ≤ S_qp := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨(πL : L), hπ_eq, rfl⟩
    have hL_le : L ≤ S_qp := hL_gen ▸ sup_le hF_le hϖ_le
    ext y
    obtain ⟨y', hy', hy_eq⟩ := hL_le y.2
    have hyy' : y' = y := Subtype.ext hy_eq
    rw [← hyy']
    exact hy'
  let S : Finset (Qpbar p) := Finset.univ.image f_emb
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
      AlgHom.card F L (Qpbar p), hdegFL]
  have hS_roots : ∀ z ∈ S, Polynomial.eval z (P₁ - P₂) = 0 := by
    intro z hz
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.eval_sub, sub_eq_zero]
    have h1 : Polynomial.eval (f_emb τ) P₁ = 0 := by
      dsimp [P₁]
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ τ) ?_
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      dsimp [f_emb]
      exact neg_add_cancel _
    have h2 : Polynomial.eval (f_emb τ) P₂ = 0 := by
      dsimp [P₂, f_emb]
      rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        hNodd.neg_pow, Units.val_inv_eq_inv_val, map_inv₀, inv_pow, ← map_pow]
      have hpow_L : (πL : L) ^ N = algebraMap F L (unifUnit F : F) := by
        apply Subtype.ext; exact hϖ_pow
      rw [hpow_L, τ.commutes]
      exact neg_add_cancel (aF⁻¹)
    rw [h1, h2]
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  have hle := card_finset_roots_le_natDegree hsub_ne S hS_roots
  rw [hS_card] at hle
  omega

private theorem resDegRel_mul_resDegRel
    {F M K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] M] [FiniteDimensional ℚ_[p] K]
    (hFM : F ≤ M) (hMK : M ≤ K) :
    resDegRel hFM * resDegRel hMK = resDegRel (hFM.trans hMK) := by
  have hc1 := localResCard_eq_pow_resDegRel (hFM.trans hMK)
  have hc2 := localResCard_eq_pow_resDegRel hMK
  have hc3 := localResCard_eq_pow_resDegRel hFM
  rw [hc3, ← pow_mul] at hc2
  exact Nat.pow_right_injective (one_lt_resCard F) (hc2.symm.trans hc1)

/-- Howe admissibility conditions (i) and (ii) for any character `χ : SmoothChar E` represented at
integer depth `1` by `β = u * π_E⁻¹` on the middle extension `E / F` (`e(E|F) = N` odd, `f(E|F) = 2`,
`π_E^N = ϖ_F`, `u^2 = ε`, `res(u) ∉ res F`). -/
private theorem middle_admissible_of_depth_one
    {N k_odd : ℕ} (hk_odd : N = 2 * k_odd + 1)
    {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hFE : F ≤ E) (heFE : ramIdxRel hFE = N) (hfFE : resDegRel hFE = 2)
    (hndvd_N : ¬ p ∣ N) (hndvd_2N : ¬ p ∣ 2 * N)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    (hψE : IsLevelOneChar E (traceAddChar hFE ψF))
    (ε : teichmullerSubgroup F) (u_res : (res F)ˣ) (hε_res : teichResEquiv F ε = u_res)
    (u : teichmullerSubgroup E)
    (hu_sq : u.1 ^ 2 = Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom ε.1)
    (hu_res_not_F :
      let _ := inclusionAlgebra hFE
      residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ ∉
        Set.range (algebraMap (res F) (res E)))
    (πE : Eˣ) (hord_πE : ordInt E πE = 1)
    (hπE_pow : ((πE : E) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (χ : SmoothChar E)
    (hrep_χ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ 1 (u.1 * πE⁻¹)) :
    (∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hME : M ≤ E, M ≠ E → ∀ θ : SmoothChar M, χ ≠ θ.normPullback hME) ∧
    (∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hME : M ≤ E, ∀ θ₀ : proPUnits M →* ℂˣ,
      (∀ v : proPUnits E,
        χ.toHom v.1 = θ₀ ⟨normUnitsHom hME v.1, norm_map_mem_proPUnits hME v.2⟩) →
      ramIdxRel hME = 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  let β : Eˣ := u.1 * πE⁻¹
  have hunram : ∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hME : M ≤ E, ∀ θ₀ : proPUnits M →* ℂˣ,
      (∀ v : proPUnits E,
        χ.toHom v.1 = θ₀ ⟨normUnitsHom hME v.1, norm_map_mem_proPUnits hME v.2⟩) →
      ramIdxRel hME = 1 := by
    intro M _ hFM hME θ₀ hfac
    have hndvd_ME : ¬ p ∣ (let _ := inclusionAlgebra hME; Module.finrank M E) := by
      have hef_ME := ramIdxRel_mul_resDegRel hME
      dsimp only at hef_ME ⊢
      rw [← hef_ME]
      have hdvd_e : ramIdxRel hME ∣ N :=
        ⟨ramIdxRel hFM, by
          have h := ramIdxRel_mul_ramIdxRel hFM hME
          rw [show hFM.trans hME = hFE from rfl, heFE] at h
          exact h.symm⟩
      have hdvd_f : resDegRel hME ∣ 2 :=
        ⟨resDegRel hFM, by
          have h := resDegRel_mul_resDegRel hFM hME
          rw [show hFM.trans hME = hFE from rfl, hfFE, mul_comm] at h
          exact h.symm⟩
      intro hd
      apply hndvd_2N
      rw [mul_comm 2 N]
      exact hd.trans (mul_dvd_mul hdvd_e hdvd_f)
    exact unram_of_proP_norm_of_depth_one hψE hrep_χ M hME hndvd_ME θ₀ hfac
  refine ⟨?_, hunram⟩
  intro M _ hFM hME hME_ne θ hχ_eq
  let θ₀ : proPUnits M →* ℂˣ := θ.toHom.comp (proPUnits M).subtype
  have heME : ramIdxRel hME = 1 :=
    hunram M hFM hME θ₀ fun v => by rw [hχ_eq]; rfl
  have hfME_ne1 : resDegRel hME ≠ 1 := by
    intro hf1
    apply hME_ne
    apply sub_eq_of_finrank_eq_one hME
    have hef := ramIdxRel_mul_resDegRel hME
    dsimp only at hef ⊢
    rw [heME, hf1, mul_one] at hef
    exact hef.symm
  have hfFM : resDegRel hFM = 1 := by
    have hmul := resDegRel_mul_resDegRel hFM hME
    rw [show hFM.trans hME = hFE from rfl, hfFE] at hmul
    have hpos1 : 0 < resDegRel hFM := resDegRel_pos hFM
    have hpos2 : 0 < resDegRel hME := resDegRel_pos hME
    have hle2 : resDegRel hME ≤ 2 :=
      (Nat.le_mul_of_pos_left (resDegRel hME) hpos1).trans_eq hmul
    have hfME2 : resDegRel hME = 2 := by omega
    rw [hfME2] at hmul
    omega
  have heFM : ramIdxRel hFM = N := by
    have h := ramIdxRel_mul_ramIdxRel hFM hME
    rw [heME, one_mul, show hFM.trans hME = hFE from rfl, heFE] at h
    exact h
  have htame_FM : IsTamelyRamified hFM := by
    dsimp [IsTamelyRamified]; rw [heFM]; exact hndvd_N
  have htame_ME : IsTamelyRamified hME := by
    dsimp [IsTamelyRamified]; rw [heME]; exact hp_prime.not_dvd_one
  have hψM : IsLevelOneChar M (traceAddChar hFM ψF) :=
    isLevelOneChar_traceAddChar hFM htame_FM hψF
  rcases SmoothChar.exists_depth_zero_or_representsAtIntDepth M hψM θ with h0 | ⟨nM, cM, hrep_cM⟩
  · obtain ⟨_, _, ⟨u₀, hu₀_1, hu₀_ne⟩, _, _⟩ := hrep_χ
    apply hu₀_ne
    rw [hχ_eq]
    have hu₀_p : u₀ ∈ proPUnits E := (mem_idealPow_one_iff E).mp hu₀_1
    exact h0 (normUnitsHom hME u₀)
      ((mem_idealPow_one_iff M).mpr (norm_map_mem_proPUnits hME hu₀_p))
  · have hrep_cE : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ nM
        (Units.map (IntermediateField.inclusion hME).toRingHom.toMonoidHom cM) := by
      have h := hrep_cM.normPullback hME htame_ME hψM
      rw [traceAddChar_trans hFM hME ψF, show hFM.trans hME = hFE from rfl,
        heME, one_mul, ← hχ_eq] at h
      exact h
    set cE : Eˣ := Units.map (IntermediateField.inclusion hME).toRingHom.toMonoidHom cM
    have hnM_1 : nM = 1 := by
      by_contra hne1
      have hn1 := hrep_cE.1
      have hge2 : 2 ≤ nM := by omega
      obtain ⟨u₁, hu₁_nM, hu₁_ne⟩ := hrep_cE.2.2.1
      exact hu₁_ne (hrep_χ.2.1 u₁ (idealPow_antitone E (by exact_mod_cast hge2) hu₁_nM))
    subst hnM_1
    have hord_cE : ordInt E cE = -1 := by simpa using hrep_cE.2.2.2.1
    have hcE_π_norm : ‖(cE : E) * (πE : E)‖ = 1 := by
      rw [norm_mul, norm_eq_unifNorm_zpow E cE, norm_eq_unifNorm_zpow E πE,
        hord_cE, hord_πE, zpow_neg_one, zpow_one, inv_mul_cancel₀ (unifNorm_ne_zero E)]
    have hu_eq_βπ : (β : E) * (πE : E) = (u.1 : E) := by
      change ((u.1 : E) * ((πE⁻¹ : Eˣ) : E)) * (πE : E) = (u.1 : E)
      rw [mul_assoc, show ((πE⁻¹ : Eˣ) : E) * (πE : E) = 1 by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one], mul_one]
    let dE : E := ((cE : E) - (β : E)) * (πE : E)
    have hdE_le1 : ‖dE‖ ≤ 1 := by
      have hd_eq : dE = (cE : E) * (πE : E) + (-(u.1 : E)) := by
        dsimp [dE]; rw [sub_mul, hu_eq_βπ, sub_eq_add_neg]
      rw [hd_eq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      exact max_le hcE_π_norm.le (norm_mem_teichmullerSubgroup E u.2).le
    have hdE_lt1 : ‖dE‖ < 1 := by
      by_contra! hge1
      have hdE_norm1 : ‖dE‖ = 1 := le_antisymm hdE_le1 hge1
      have hdE_ne0 : dE ≠ 0 := fun h0 => by rw [h0, norm_zero] at hdE_norm1; norm_num at hdE_norm1
      obtain ⟨z₀, hz₀_le, hz₀_ne⟩ := hψE.2
      let z : E := dE⁻¹ * z₀
      have hz_le1 : ‖z‖ ≤ 1 := by
        change ‖dE⁻¹ * z₀‖ ≤ 1
        rw [norm_mul, norm_inv, hdE_norm1, inv_one, one_mul]
        exact hz₀_le
      let y : E := (πE : E) * z
      have hy_1 : y ∈ idealPow E 1 := by
        have hπ_1 : (πE : E) ∈ idealPow E 1 := (not_mem_idealPow_succ_of_ordInt E hord_πE).1
        have hidx : (1 : ℤ) + 0 = 1 := add_zero 1
        rw [← hidx]
        exact mul_mem_idealPow E hπ_1 ((mem_idealPow_zero_iff E).mpr hz_le1)
      have h1y_ne : (1 : E) + y ≠ 0 := by
        intro h0
        have hy_lt : ‖y‖ < 1 := (mem_idealPow_one_iff E).mp hy_1
        have hyeq : y = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hyeq, norm_neg, norm_one] at hy_lt
        exact lt_irrefl 1 hy_lt
      let uy : Eˣ := Units.mk0 (1 + y) h1y_ne
      have huy_sub : (uy : E) - 1 = y := by change (1 + y) - 1 = y; ring
      have hev_β := hrep_χ.2.2.2.2 uy (by simpa [huy_sub] using hy_1)
      have hev_cE := hrep_cE.2.2.2.2 uy (by simpa [huy_sub] using hy_1)
      rw [huy_sub] at hev_β hev_cE
      have heq_ψ : traceAddChar hFE ψF ((cE : E) * y) = traceAddChar hFE ψF ((β : E) * y) :=
        hev_cE.symm.trans hev_β
      have hdz : dE * z = z₀ := mul_inv_cancel_left₀ hdE_ne0 z₀
      have hsplit_z : z₀ = ((cE : E) * y - (β : E) * y) := by
        rw [← hdz]; dsimp [dE, y]; ring
      have hψ_z₀ : traceAddChar hFE ψF z₀ = 1 := by
        have hadd : (cE : E) * y = z₀ + (β : E) * y := by rw [hsplit_z]; ring
        have hm := AddChar.map_add_eq_mul (traceAddChar hFE ψF) z₀ ((β : E) * y)
        rw [← hadd, heq_ψ] at hm
        have hne_ψ : traceAddChar hFE ψF ((β : E) * y) ≠ 0 :=
          (psiUnit (traceAddChar hFE ψF) ((β : E) * y)).ne_zero
        exact mul_right_cancel₀ hne_ψ (hm.symm.trans (one_mul _).symm)
      exact hz₀_ne hψ_z₀
    -- Compare `N`-th power residues in `res E`
    let _ := inclusionAlgebra hFM
    let _ := inclusionAlgebra hME
    let _ := inclusionAlgebra hFE
    have : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ_[p] F M
    have hsurj_FM : Function.Surjective (algebraMap (res F) (res M)) := by
      intro rM
      have htop : LinearMap.range (Algebra.linearMap (res F) (res M)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj (RingHom.injective _), Module.finrank_self]
        exact hfFM.symm
      exact LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
    let wE_int : integers E := ⟨(cE : E) * (πE : E), mem_integers.mpr hcE_π_norm.le⟩
    let uE_int : integers E := ⟨(u.1 : E), mem_integers.mpr (norm_mem_teichmullerSubgroup E u.2).le⟩
    have hres_wE : residue (integers E) wE_int = residue (integers E) uE_int := by
      rw [residue_eq_iff_norm]
      change ‖(wE_int : E) - (uE_int : E)‖ < 1
      have hdiff : (wE_int : E) - (uE_int : E) = dE := by
        change (cE : E) * (πE : E) - (u.1 : E) = ((cE : E) - (β : E)) * (πE : E)
        rw [sub_mul, hu_eq_βπ]
      rwa [hdiff]
    let m₀ : M := (cM : M) ^ N * IntermediateField.inclusion hFM (unifUnit F : F)
    have hm₀_map : IntermediateField.inclusion hME m₀ = ((wE_int : E) ^ N) := by
      change IntermediateField.inclusion hME m₀ = ((cE : E) * (πE : E)) ^ N
      rw [mul_pow]
      apply Subtype.ext
      change (((cM : M) : Qpbar p) ^ N) * ((unifUnit F : F) : Qpbar p) =
        (((cM : M) : Qpbar p) ^ N) * (((πE : E) : Qpbar p) ^ N)
      rw [hπE_pow]
    have hm₀_norm : ‖m₀‖ ≤ 1 := by
      have h1 : ‖IntermediateField.inclusion hME m₀‖ = ‖m₀‖ := rfl
      rw [← h1, hm₀_map, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hcE_π_norm.le
    let m₀_int : integers M := ⟨m₀, mem_integers.mpr hm₀_norm⟩
    have hwE_pow_int : wE_int ^ N = algebraMap (integers M) (integers E) m₀_int := by
      apply Subtype.ext
      exact hm₀_map.symm
    obtain ⟨rF, hrF⟩ := hsurj_FM (residue (integers M) m₀_int)
    have hLHS_res : (residue (integers E) uE_int) ^ N = algebraMap (res F) (res E) rF := by
      rw [← hres_wE, ← map_pow, hwE_pow_int, ← ResidueField.algebraMap_residue, ← hrF]
      obtain ⟨xF, rfl⟩ := residue_surjective rF
      rw [ResidueField.algebraMap_residue, ResidueField.algebraMap_residue,
        ResidueField.algebraMap_residue]
      rfl
    have huE_sq : (residue (integers E) uE_int) ^ 2 =
        algebraMap (res F) (res E) (u_res : res F) := by
      let ε_int : integers F := ⟨(ε.1 : F), mem_integers.mpr (norm_mem_teichmullerSubgroup F ε.2).le⟩
      have hsq_int : uE_int ^ 2 = algebraMap (integers F) (integers E) ε_int := by
        apply Subtype.ext
        exact congrArg Units.val hu_sq
      rw [← map_pow, hsq_int, ← ResidueField.algebraMap_residue]
      congr 1
      have hval := teichResEquiv_apply_val F ε
      rw [hε_res] at hval
      exact hval.symm
    have hRHS_res : (residue (integers E) uE_int) ^ N =
        algebraMap (res F) (res E) (((u_res ^ k_odd : (res F)ˣ) : res F)) *
          residue (integers E) uE_int := by
      rw [hk_odd, pow_add, pow_one, pow_mul, huE_sq, Units.val_pow_eq_pow_val, map_pow]
    rw [hRHS_res] at hLHS_res
    apply hu_res_not_F
    refine ⟨(((u_res ^ k_odd)⁻¹ : (res F)ˣ) : res F) * rF, ?_⟩
    have huE_eq : residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ =
        residue (integers E) uE_int := rfl
    rw [huE_eq, map_mul, ← hLHS_res, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- Whenever `‖β‖ < ‖α‖` for `β ∈ Eˣ` and `α ∈ Kˣ`, the quotient `charpolyEvalUnit(β, α) / N_{K/F}(α)`
lies in `proPUnits E = 1 + 𝒫_E^1`. -/
private theorem charpolyEvalUnit_mul_norm_inv_mem_proPUnits
    {F E K : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] K]
    (hFE : F ≤ E) (hFK : F ≤ K)
    (β : Eˣ) (α : Kˣ)
    (hne : ∀ g : F.fixingSubgroup, g.1 ((β : E) : Qpbar p) + ((α : K) : Qpbar p) ≠ 0)
    (hβ_lt_α : ‖(β : E)‖ < ‖(α : K)‖) :
    charpolyEvalUnit hFE hFK (β : E) (α : K) hne *
      (Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom
        (normUnitsHom hFK α))⁻¹ ∈ proPUnits E := by
  set U_α : Eˣ := charpolyEvalUnit hFE hFK (β : E) (α : K) hne
  set nF_unit : Eˣ :=
    Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom (normUnitsHom hFK α)
  set v_α : Eˣ := U_α * nF_unit⁻¹
  change ‖(v_α : E) - 1‖ < 1
  have hα_norm_pos : 0 < ‖(α : K)‖ := norm_pos_iff.mpr α.ne_zero
  have hc_nonneg : 0 ≤ ‖(β : E)‖ * ‖(α : K)‖⁻¹ := by positivity
  have hc_lt1 : ‖(β : E)‖ * ‖(α : K)‖⁻¹ < 1 := by
    have hdiv : ‖(β : E)‖ / ‖(α : K)‖ < 1 := (div_lt_one hα_norm_pos).mpr hβ_lt_α
    rwa [div_eq_mul_inv] at hdiv
  let _ := inclusionAlgebra hFK
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ_[p] F K
  have : CharZero F := charZero p F
  have : Algebra.IsSeparable F K := Algebra.IsSeparable.of_integral F K
  have : IsScalarTower F K (Qpbar p) := inclusionAlgebra_tower hFK
  let f_τ (τ : K →ₐ[F] Qpbar p) : Qpbar p := ((β : E) : Qpbar p) * (τ (α : K))⁻¹
  have hnF_val : (normUnitsHom hFK α : F) = Algebra.norm F (α : K) := rfl
  have hnF_qp : algebraMap E (Qpbar p) (nF_unit : E) = ∏ τ : K →ₐ[F] Qpbar p, τ (α : K) := by
    have h1 : algebraMap E (Qpbar p) (nF_unit : E) =
        algebraMap F (Qpbar p) (normUnitsHom hFK α : F) := rfl
    rw [h1, hnF_val, Algebra.norm_eq_prod_embeddings F (Qpbar p) (α : K)]
  have hU_qp : algebraMap E (Qpbar p) (U_α : E) =
      algebraMap E (Qpbar p) (nF_unit : E) * ∏ τ : K →ₐ[F] Qpbar p, (1 + f_τ τ) := by
    have h1 : algebraMap E (Qpbar p) (U_α : E) = ((U_α : E) : Qpbar p) := rfl
    rw [h1, val_charpolyEvalUnit, hnF_qp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have hτ_ne : τ (α : K) ≠ 0 := fun h0 =>
      α.ne_zero (τ.injective (h0.trans (map_zero τ).symm))
    dsimp [f_τ]
    rw [mul_add, mul_one, mul_comm (τ (α : K)), mul_assoc, inv_mul_cancel₀ hτ_ne,
      mul_one, add_comm]
  have hv_qp : algebraMap E (Qpbar p) (v_α : E) = ∏ τ : K →ₐ[F] Qpbar p, (1 + f_τ τ) := by
    have hmul : (v_α : E) = (U_α : E) * ((nF_unit⁻¹ : Eˣ) : E) := Units.val_mul U_α nF_unit⁻¹
    rw [hmul, RingHom.map_mul, hU_qp, mul_comm (algebraMap E (Qpbar p) (nF_unit : E)), mul_assoc]
    have hinv1 : algebraMap E (Qpbar p) (nF_unit : E) *
        algebraMap E (Qpbar p) ((nF_unit⁻¹ : Eˣ) : E) = 1 := by
      rw [← RingHom.map_mul, Units.mul_inv, RingHom.map_one]
    rw [hinv1, mul_one]
  have hf_bd : ∀ τ ∈ (Finset.univ : Finset (K →ₐ[F] Qpbar p)),
      ‖f_τ τ‖ ≤ ‖(β : E)‖ * ‖(α : K)‖⁻¹ := by
    intro τ _
    dsimp [f_τ]
    rw [norm_mul, norm_inv, norm_algHom_of_isAlgebraic τ (Algebra.IsAlgebraic.isAlgebraic (α : K)),
      show ‖((β : E) : Qpbar p)‖ = ‖(β : E)‖ from norm_algebraMap' (Qpbar p) (β : E),
      show ‖((α : K) : Qpbar p)‖ = ‖(α : K)‖ from norm_algebraMap' (Qpbar p) (α : K)]
  have hprod_bd := (finset_prod_one_add_approx Finset.univ f_τ hc_nonneg hc_lt1.le hf_bd).1
  rw [← norm_algebraMap' (Qpbar p) ((v_α : E) - 1), RingHom.map_sub, RingHom.map_one, hv_qp]
  exact lt_of_le_of_lt hprod_bd hc_lt1

/-- Twist-level `N - 1` `γ`-equivalence for any two characters `χ₁, χ₂ : SmoothChar E` on a
degree-`2N` extension `E / F` with `ramIdxRel hFE = N < p` that share a depth-`1` representative
`β`, agree on `β`, agree on `1 + 𝒫_E^1`, and agree on `Fˣ`. -/
private theorem middle_gamma_eq_below_N
    {N : ℕ} (hp2 : p ≠ 2) (hpN : N < p)
    {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hFE : F ≤ E) (heFE : ramIdxRel hFE = N)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    {χ₁ χ₂ : SmoothChar E} {β : Eˣ} (hord_β : ordInt E β = -1)
    (hrep₁ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₁ 1 β)
    (hrep₂ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₂ 1 β)
    (hF_agree : ∀ uF : Fˣ,
      χ₁.toHom (Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom uF) =
        χ₂.toHom (Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom uF))
    (hβ_agree : χ₁.toHom β = χ₂.toHom β)
    (hproP_agree : ∀ w : Eˣ, (w : E) - 1 ∈ idealPow E ((((1 + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom w = χ₂.toHom w)
    (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K] (hFK : F ≤ K)
    (_hr1 : 1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K))
    (hr_le : (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ N - 1)
    (η : SmoothChar K) (s : ℂ) :
    twistedGammaFactor hFE χ₁ hFK η ψF s =
      twistedGammaFactor hFE χ₂ hFK η ψF s := by
  have heK_le_r : ramIdxRel hFK ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) := by
    have hef := ramIdxRel_mul_resDegRel hFK
    dsimp only at hef ⊢
    rw [← hef]
    exact Nat.le_mul_of_pos_right _ (resDegRel_pos hFK)
  have h1_le_sub : 1 ≤ N - 1 := _hr1.trans hr_le
  have heK_le : ramIdxRel hFK ≤ N - 1 := heK_le_r.trans hr_le
  clear _hr1 hr_le heK_le_r
  have heE_lt : ramIdxRel hFE < p := heFE ▸ hpN
  have heK_lt : ramIdxRel hFK < p :=
    lt_of_le_of_lt heK_le (Nat.lt_of_le_of_lt (Nat.sub_le N 1) hpN)
  have htameK : IsTamelyRamified hFK := by
    dsimp [IsTamelyRamified]
    intro hd
    exact not_lt_of_ge (Nat.le_of_dvd (ramIdxRel_pos hFK) hd) heK_lt
  have hψK : IsLevelOneChar K (traceAddChar hFK ψF) :=
    isLevelOneChar_traceAddChar hFK htameK hψF
  rcases SmoothChar.exists_depth_zero_or_representsAtIntDepth K hψK η with htriv_η | ⟨nK, α, hrep_η⟩
  · obtain ⟨_, _, hrat⟩ :=
      twistedGammaFactor_ratio_of_triv_proP hp2 hFE hFK heE_lt heK_lt hψF
        hrep₁ hrep₂ hproP_agree htriv_η s
    rw [hβ_agree] at hrat
    exact mul_left_cancel₀ (Units.ne_zero _) hrat
  · have hnK1 : 1 ≤ nK := hrep_η.1
    have hne_depth : ramIdxRel hFK * 1 ≠ ramIdxRel hFE * nK := by
      rw [heFE, mul_one]
      have : N ≤ N * nK := Nat.le_mul_of_pos_right N (by omega)
      omega
    obtain ⟨hne, _, _, hrat⟩ :=
      twistedGammaFactor_ratio_of_pos_depth hp2 hFE hFK heE_lt heK_lt hψF
        hrep₁ hrep₂ hproP_agree hrep_η (Or.inl hne_depth) s
    set U_α : Eˣ := charpolyEvalUnit hFE hFK (β : E) (α : K) hne
    suffices hU_eq : χ₁.toHom U_α = χ₂.toHom U_α by
      rw [hU_eq] at hrat
      exact mul_left_cancel₀ (Units.ne_zero _) hrat
    have hord_α : ordInt K α = -(nK : ℤ) := hrep_η.2.2.2.1
    have hβ_lt_α : ‖(β : E)‖ < ‖(α : K)‖ := by
      set eK : ℕ := ramIdxRel hFK
      have hpow_β : ‖(β : E)‖ ^ (N * eK) = unifNorm F ^ (-(eK : ℤ)) := by
        rw [norm_eq_unifNorm_zpow E β, hord_β, zpow_neg_one, inv_pow,
          pow_mul, ← heFE, unifNorm_pow_ramIdxRel hFE, zpow_neg, zpow_natCast]
      have hpow_α : ‖(α : K)‖ ^ (N * eK) = unifNorm F ^ (-((N * nK : ℕ) : ℤ)) := by
        have h1 : ‖(α : K)‖ ^ eK = unifNorm F ^ (-(nK : ℤ)) := by
          rw [norm_eq_unifNorm_zpow K α, hord_α, ← zpow_natCast (_ ^ _), ← zpow_mul,
            show -(nK : ℤ) * (eK : ℤ) = (eK : ℤ) * (-(nK : ℤ)) by ring,
            zpow_mul, zpow_natCast, unifNorm_pow_ramIdxRel hFK]
        rw [mul_comm N eK, pow_mul, h1, ← zpow_natCast (_ ^ _), ← zpow_mul]
        congr 1
        push_cast
        ring
      have hpow_lt : ‖(β : E)‖ ^ (N * eK) < ‖(α : K)‖ ^ (N * eK) := by
        rw [hpow_β, hpow_α]
        have hnot : ¬ (unifNorm F ^ (-((N * nK : ℕ) : ℤ)) ≤ unifNorm F ^ (-(eK : ℤ))) := by
          rw [zpow_unifNorm_anti_iff F]
          have : N ≤ N * nK := Nat.le_mul_of_pos_right N (by omega)
          omega
        exact lt_of_not_ge hnot
      by_contra! hge
      exact not_le_of_gt hpow_lt (pow_le_pow_left₀ (norm_nonneg _) hge (N * eK))
    set nF_unit : Eˣ :=
      Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom (normUnitsHom hFK α)
    set v_α : Eˣ := U_α * nF_unit⁻¹
    have hv_α_proP : v_α ∈ proPUnits E :=
      charpolyEvalUnit_mul_norm_inv_mem_proPUnits hFE hFK β α hne hβ_lt_α
    have hU_fac : U_α = nF_unit * v_α := by
      dsimp [v_α]; rw [mul_comm U_α, mul_inv_cancel_left]
    have hχ_nF : χ₁.toHom nF_unit = χ₂.toHom nF_unit := hF_agree (normUnitsHom hFK α)
    have hχ_v : χ₁.toHom v_α = χ₂.toHom v_α :=
      hproP_agree v_α ((mem_idealPow_one_iff E).mpr hv_α_proP)
    calc
      χ₁.toHom U_α = χ₁.toHom nF_unit * χ₁.toHom v_α := by rw [hU_fac, map_mul]
      _ = χ₂.toHom nF_unit * χ₂.toHom v_α := by rw [hχ_nF, hχ_v]
      _ = χ₂.toHom U_α := by rw [← map_mul, ← hU_fac]

/-- Valuation of `g(β) + π_L⁻¹` in every compositum `K_g = g(E) · L` at twist level `N`:
since `(g(β) π_L)^{2N} = ε^N` with `res(ε) = u_res` a nonsquare in `res F` and `N` odd,
`g(β) π_L + 1` is a unit of norm `1`, giving `ord_{K_g}(g(β) + π_L⁻¹) = -e(K_g / g(E))`. -/
private theorem middle_sep_compositum_ord
    {N k_odd : ℕ} (hN_pos : 0 < N) (hk_odd : N = 2 * k_odd + 1)
    {F L E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] E]
    (hFL : F ≤ L) (hFE : F ≤ E)
    (heFL : ramIdxRel hFL = N) (heFE : ramIdxRel hFE = N)
    (πL : Lˣ) (hord_πL : ordInt L πL = 1)
    (hϖ_pow : ((πL : L) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (ε : teichmullerSubgroup F) (u_res : (res F)ˣ) (hε_res : teichResEquiv F ε = u_res)
    (hnsq : ∀ y : res F, y ^ 2 ≠ (u_res : res F))
    (u : teichmullerSubgroup E)
    (hu_sq : u.1 ^ 2 = Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom ε.1)
    (πE : Eˣ)
    (hπE_pow : ((πE : E) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (g : F.fixingSubgroup) :
    let β : Eˣ := u.1 * πE⁻¹
    let αL : Lˣ := πL⁻¹
    ∃ hsum : g.1 ((β : E) : Qpbar p) + ((αL : L) : Qpbar p) ≠ 0,
      ordInt (compositumField E L g)
        (Units.mk0
          (IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
            IntermediateField.inclusion le_sup_right (αL : L))
          (fun h0 => hsum (congrArg Subtype.val h0))) =
        -(ramIdxRel (le_sup_left : conjField E g ≤ compositumField E L g) : ℤ) := by
  dsimp only
  have h2N_ne : 2 * N ≠ 0 := Nat.mul_ne_zero (by decide) (Nat.ne_of_gt hN_pos)
  let β : Eˣ := u.1 * πE⁻¹
  let αL : Lˣ := πL⁻¹
  have hβ_qp : ((β : E) : Qpbar p) = ((u.1 : E) : Qpbar p) * (((πE : E) : Qpbar p))⁻¹ := by
    change ((u.1 : E) : Qpbar p) * (((πE⁻¹ : Eˣ) : E) : Qpbar p) = _
    rw [Units.val_inv_eq_inv_val]
    rfl
  let Eg := conjField E g
  let Kg := compositumField E L g
  have hFKg : F ≤ Kg := le_compositumField (L := L) hFE g
  let πL_Kg : Kgˣ :=
    Units.map (IntermediateField.inclusion (le_sup_right : L ≤ Kg)).toRingHom.toMonoidHom πL
  let β_Kg : Kgˣ :=
    Units.map (IntermediateField.inclusion (le_sup_left : Eg ≤ Kg)).toRingHom.toMonoidHom
      (Units.map (equivMap E g.1.toAlgHom).toRingHom.toMonoidHom β)
  let w_g : Kgˣ := β_Kg * πL_Kg
  have hwg_pow : (w_g : Kg) ^ (2 * N) =
      IntermediateField.inclusion hFKg (((ε.1 ^ N : Fˣ) : F)) := by
    apply Subtype.ext
    change (g.1 ((β : E) : Qpbar p) * ((πL : L) : Qpbar p)) ^ (2 * N) =
      (((ε.1 : F) : Qpbar p) ^ N)
    have hβ_2N : ((β : E) : Qpbar p) ^ (2 * N) =
        (((ε.1 : F) : Qpbar p) ^ N) * ((((unifUnit F : F) : Qpbar p) ^ 2)⁻¹) := by
      rw [hβ_qp, mul_pow, pow_mul ((u.1 : E) : Qpbar p) 2 N, inv_pow,
        mul_comm 2 N, pow_mul ((πE : E) : Qpbar p) N 2, hπE_pow]
      have hu2_qp : ((u.1 : E) : Qpbar p) ^ 2 = ((ε.1 : F) : Qpbar p) :=
        congrArg Subtype.val (congrArg Units.val hu_sq)
      rw [hu2_qp]
    have hg_fix_F : ∀ x : F, g.1 (x : Qpbar p) = (x : Qpbar p) := fun x =>
      (F.mem_fixingSubgroup_iff g.1).mp g.2 x.1 x.2
    rw [mul_pow, ← map_pow g.1 ((β : E) : Qpbar p) (2 * N), hβ_2N,
      map_mul, map_pow, hg_fix_F ε.1, map_inv₀, map_pow, hg_fix_F (unifUnit F),
      mul_comm 2 N, pow_mul ((πL : L) : Qpbar p) N 2, hϖ_pow,
      mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (fun h0 => (unifUnit F).ne_zero (Subtype.ext h0))),
      mul_one]
  have hwg_norm1 : ‖(w_g : Kg)‖ = 1 := by
    have hpow1 : ‖(w_g : Kg)‖ ^ (2 * N) = (1 : ℝ) ^ (2 * N) := by
      rw [one_pow, ← norm_pow, hwg_pow]
      change ‖(((ε.1 ^ N : Fˣ) : F))‖ = 1
      rw [Units.val_pow_eq_pow_val, norm_pow, norm_mem_teichmullerSubgroup F ε.2, one_pow]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one h2N_ne).mp hpow1
  have hwg_add1_norm : ‖(w_g : Kg) + 1‖ = 1 := by
    have hle1 : ‖(w_g : Kg) + 1‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [hwg_norm1, norm_one, max_self])
    have hnot_lt1 : ¬ (‖(w_g : Kg) + 1‖ < 1) := by
      intro hlt1
      let _ := inclusionAlgebra hFKg
      let wg_int : integers Kg := ⟨(w_g : Kg), mem_integers.mpr hwg_norm1.le⟩
      have hres_neg1 : residue (integers Kg) wg_int = (-1 : res Kg) := by
        rw [show (-1 : res Kg) = residue (integers Kg) (-1) by simp, residue_eq_iff_norm]
        change ‖(wg_int : Kg) - ((-1 : integers Kg) : Kg)‖ < 1
        have hsub : (wg_int : Kg) - ((-1 : integers Kg) : Kg) = (w_g : Kg) + 1 := by
          change (w_g : Kg) - (-1 : Kg) = (w_g : Kg) + 1; ring
        rwa [hsub]
      let εN_int : integers F :=
        ⟨((ε.1 ^ N : Fˣ) : F), by
          rw [mem_integers, Units.val_pow_eq_pow_val, norm_pow,
            norm_mem_teichmullerSubgroup F ε.2, one_pow]⟩
      have hwg_pow_int : wg_int ^ (2 * N) = algebraMap (integers F) (integers Kg) εN_int := by
        apply Subtype.ext
        rw [Subring.coe_pow]
        exact hwg_pow
      have hres_pow : (residue (integers Kg) wg_int) ^ (2 * N) =
          algebraMap (res F) (res Kg) ((u_res : res F) ^ N) := by
        rw [← map_pow, hwg_pow_int, ← ResidueField.algebraMap_residue]
        congr 1
        let ε_int : integers F := ⟨(ε.1 : F), mem_integers.mpr (norm_mem_teichmullerSubgroup F ε.2).le⟩
        have hεN_eq : εN_int = ε_int ^ N := by
          apply Subtype.ext
          rw [Subring.coe_pow]
          exact Units.val_pow_eq_pow_val ε.1 N
        rw [hεN_eq, map_pow]
        have hv := teichResEquiv_apply_val F ε
        rw [hε_res] at hv
        rw [← hv]
      rw [hres_neg1, pow_mul (-1 : res Kg) 2 N, neg_one_sq, one_pow] at hres_pow
      have hu_res_N : (u_res : res F) ^ N = 1 :=
        (RingHom.injective (algebraMap (res F) (res Kg))) (hres_pow.symm.trans (map_one _).symm)
      have hsq_eq : ((u_res : res F) ^ (k_odd + 1)) ^ 2 = (u_res : res F) := by
        calc
          ((u_res : res F) ^ (k_odd + 1)) ^ 2
            = (u_res : res F) ^ (2 * k_odd + 1) * (u_res : res F) := by ring
          _ = (u_res : res F) ^ N * (u_res : res F) := by rw [← hk_odd]
          _ = (u_res : res F) := by rw [hu_res_N, one_mul]
      exact hnsq ((u_res : res F) ^ (k_odd + 1)) hsq_eq
    exact le_antisymm hle1 (le_of_not_gt hnot_lt1)
  have hwg_add1_ne : (w_g : Kg) + 1 ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hwg_add1_norm; norm_num at hwg_add1_norm
  let c_g : Kg :=
    IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
      IntermediateField.inclusion le_sup_right (αL : L)
  have hcg_fac : c_g = ((w_g : Kg) + 1) * ((πL_Kg⁻¹ : Kgˣ) : Kg) := by
    have hπ_inv : (πL_Kg : Kg) * ((πL_Kg⁻¹ : Kgˣ) : Kg) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hα_eq : IntermediateField.inclusion (le_sup_right : L ≤ Kg) (αL : L) =
        ((πL_Kg⁻¹ : Kgˣ) : Kg) := rfl
    dsimp [c_g, w_g]
    rw [hα_eq, add_mul, one_mul, Units.val_mul, mul_assoc, hπ_inv, mul_one]
    rfl
  have hc_ne : c_g ≠ 0 := by
    rw [hcg_fac]; exact mul_ne_zero hwg_add1_ne (πL_Kg⁻¹).ne_zero
  have hsum : g.1 ((β : E) : Qpbar p) + ((αL : L) : Qpbar p) ≠ 0 := fun h0 =>
    hc_ne (Subtype.ext h0)
  refine ⟨hsum, ?_⟩
  have hmk_fac : Units.mk0 c_g hc_ne = Units.mk0 ((w_g : Kg) + 1) hwg_add1_ne * πL_Kg⁻¹ := by
    apply Units.ext; exact hcg_fac
  have hord_wg1 : ordInt Kg (Units.mk0 ((w_g : Kg) + 1) hwg_add1_ne) = 0 :=
    (ordInt_eq_zero_iff Kg _).mpr hwg_add1_norm
  have hord_πL_Kg : ordInt Kg πL_Kg = (ramIdxRel (le_sup_right : L ≤ Kg) : ℤ) := by
    apply zpow_unifNorm_inj Kg
    rw [← norm_eq_unifNorm_zpow Kg πL_Kg]
    have hnorm : ‖(πL_Kg : Kg)‖ = ‖(πL : L)‖ := by
      rw [← norm_algebraMap' (Qpbar p) (πL_Kg : Kg), ← norm_algebraMap' (Qpbar p) (πL : L)]
      rfl
    rw [hnorm, norm_eq_unifNorm_zpow L πL, hord_πL, zpow_one, zpow_natCast,
      unifNorm_pow_ramIdxRel (le_sup_right : L ≤ Kg)]
  have he_Kg_eq : ramIdxRel (le_sup_right : L ≤ Kg) = ramIdxRel (le_sup_left : Eg ≤ Kg) := by
    have heEg : ramIdxRel (le_conjField hFE g) = N :=
      (ramIdxRel_eq_of_algEquiv hFE (le_conjField hFE g) (equivMap E g.1.toAlgHom)).symm.trans heFE
    have ht₁ := ramIdxRel_mul_ramIdxRel (le_conjField hFE g) (le_sup_left : Eg ≤ Kg)
    have ht₂ := ramIdxRel_mul_ramIdxRel hFL (le_sup_right : L ≤ Kg)
    have h1 : ramIdxRel (le_sup_right : L ≤ Kg) * N = ramIdxRel (le_sup_left : Eg ≤ Kg) * N := by
      calc
        ramIdxRel (le_sup_right : L ≤ Kg) * N
          = ramIdxRel (le_sup_right : L ≤ Kg) * ramIdxRel hFL := by rw [heFL]
        _ = ramIdxRel (le_sup_left : Eg ≤ Kg) * ramIdxRel (le_conjField hFE g) := ht₂.trans ht₁.symm
        _ = ramIdxRel (le_sup_left : Eg ≤ Kg) * N := by rw [heEg]
    exact Nat.eq_of_mul_eq_mul_right hN_pos h1
  rw [hmk_fac, ordInt_mul, hord_wg1, zero_add, ordInt_inv, hord_πL_Kg, he_Kg_eq]

/-- Residue-field non-descent for `w_sep = ε^{k_odd} u + 1`: `‖w_sep‖ = 1` and the square of its
residue unit `r_sep^2 = (u_res^{2 k_odd} u_res + 1) + 2 u_res^{k_odd} res(u)` does not lie in
`res F`. -/
private theorem middle_sep_unit_norm_and_sq_not_mem_range
    {k_odd : ℕ} (hp2 : p ≠ 2)
    {F E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
    (hFE : F ≤ E)
    (ε : teichmullerSubgroup F) (u_res : (res F)ˣ) (hε_res : teichResEquiv F ε = u_res)
    (u : teichmullerSubgroup E)
    (hu_sq : u.1 ^ 2 = Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom ε.1)
    (hu_res_not_F :
      let _ := inclusionAlgebra hFE
      residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ ∉
        Set.range (algebraMap (res F) (res E)))
    (w_sep : Eˣ)
    (hw_sep_val : (w_sep : E) =
      IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F)) * (u.1 : E) + 1) :
    ∃ hw1 : ‖(w_sep : E)‖ = 1,
      let r_sep : (res E)ˣ := unitGroup0ToResUnits E ⟨w_sep, hw1⟩
      let _ := inclusionAlgebra hFE
      ((r_sep ^ 2 : (res E)ˣ) : res E) ∉ Set.range (algebraMap (res F) (res E)) := by
  have hw_sep_norm1 : ‖(w_sep : E)‖ = 1 := by
    have h1 : ‖IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F)) * (u.1 : E)‖ = 1 := by
      rw [norm_mul]
      have hnε : ‖IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F))‖ = 1 := by
        change ‖(((ε.1 ^ k_odd : Fˣ) : F))‖ = 1
        rw [Units.val_pow_eq_pow_val, norm_pow, norm_mem_teichmullerSubgroup F ε.2, one_pow]
      rw [hnε, norm_mem_teichmullerSubgroup E u.2, mul_one]
    have hle1 : ‖(w_sep : E)‖ ≤ 1 := by
      rw [hw_sep_val]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [h1, norm_one, max_self])
    have hnot_lt1 : ¬ (‖(w_sep : E)‖ < 1) := by
      intro hlt1
      let _ := inclusionAlgebra hFE
      let uE_int : integers E := ⟨(u.1 : E), mem_integers.mpr (norm_mem_teichmullerSubgroup E u.2).le⟩
      let εk_int : integers F :=
        ⟨((ε.1 ^ k_odd : Fˣ) : F), by
          rw [mem_integers, Units.val_pow_eq_pow_val, norm_pow,
            norm_mem_teichmullerSubgroup F ε.2, one_pow]⟩
      let prod_int : integers E := algebraMap (integers F) (integers E) εk_int * uE_int
      have hres_neg1 : residue (integers E) prod_int = (-1 : res E) := by
        rw [show (-1 : res E) = residue (integers E) (-1) by simp, residue_eq_iff_norm]
        change ‖(prod_int : E) - ((-1 : integers E) : E)‖ < 1
        have hsub : (prod_int : E) - ((-1 : integers E) : E) = (w_sep : E) := by
          change IntermediateField.inclusion hFE ((ε.1 ^ k_odd : Fˣ) : F) * (u.1 : E) - (-1 : E) =
            (w_sep : E)
          rw [hw_sep_val]
          ring
        rwa [hsub]
      have hεk_res : residue (integers F) εk_int = ((u_res ^ k_odd : (res F)ˣ) : res F) := by
        let ε_int : integers F := ⟨(ε.1 : F), mem_integers.mpr (norm_mem_teichmullerSubgroup F ε.2).le⟩
        have hεk_eq : εk_int = ε_int ^ k_odd := by
          apply Subtype.ext; rw [Subring.coe_pow]; exact Units.val_pow_eq_pow_val ε.1 k_odd
        rw [hεk_eq, map_pow, Units.val_pow_eq_pow_val]
        have hv := teichResEquiv_apply_val F ε
        rw [hε_res] at hv
        rw [← hv]
      have hmul_res : algebraMap (res F) (res E) (((u_res ^ k_odd : (res F)ˣ) : res F)) *
          residue (integers E) uE_int = (-1 : res E) := by
        rw [← hres_neg1, map_mul, ← ResidueField.algebraMap_residue, hεk_res]
      apply hu_res_not_F
      refine ⟨-((((u_res ^ k_odd)⁻¹ : (res F)ˣ) : res F)), ?_⟩
      have huE_eq : residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ =
          residue (integers E) uE_int := rfl
      rw [huE_eq, map_neg, ← mul_one (-algebraMap (res F) (res E) _), ← neg_mul_neg, neg_neg,
        ← hmul_res, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    exact le_antisymm hle1 (le_of_not_gt hnot_lt1)
  refine ⟨hw_sep_norm1, ?_⟩
  let r_sep : (res E)ˣ := unitGroup0ToResUnits E ⟨w_sep, hw_sep_norm1⟩
  let _ := inclusionAlgebra hFE
  let ι_res : res F →+* res E := algebraMap (res F) (res E)
  change ((r_sep ^ 2 : (res E)ˣ) : res E) ∉ Set.range ι_res
  rintro ⟨yF, hyF⟩
  let uE_int : integers E := ⟨(u.1 : E), mem_integers.mpr (norm_mem_teichmullerSubgroup E u.2).le⟩
  let w_sep_int : integers E := ⟨(w_sep : E), mem_integers.mpr hw_sep_norm1.le⟩
  let a₀ : (res F)ˣ := u_res ^ k_odd
  have hr_val : (r_sep : res E) =
      ι_res (a₀ : res F) * residue (integers E) uE_int + 1 := by
    change residue (integers E) w_sep_int = _
    let εk_int : integers F :=
      ⟨((ε.1 ^ k_odd : Fˣ) : F), by
        rw [mem_integers, Units.val_pow_eq_pow_val, norm_pow,
          norm_mem_teichmullerSubgroup F ε.2, one_pow]⟩
    have hw_int : w_sep_int = algebraMap (integers F) (integers E) εk_int * uE_int + 1 := by
      apply Subtype.ext; exact hw_sep_val
    rw [hw_int, map_add, map_one, map_mul, ← ResidueField.algebraMap_residue]
    congr 2
    let ε_int : integers F := ⟨(ε.1 : F), mem_integers.mpr (norm_mem_teichmullerSubgroup F ε.2).le⟩
    have hεk_eq : εk_int = ε_int ^ k_odd := by
      apply Subtype.ext; rw [Subring.coe_pow]; exact Units.val_pow_eq_pow_val ε.1 k_odd
    rw [hεk_eq, map_pow]
    have hv := teichResEquiv_apply_val F ε
    rw [hε_res] at hv
    rw [← hv]
    exact congrArg ι_res (Units.val_pow_eq_pow_val u_res k_odd).symm
  have huE_sq : (residue (integers E) uE_int) ^ 2 = ι_res (u_res : res F) := by
    let ε_int : integers F := ⟨(ε.1 : F), mem_integers.mpr (norm_mem_teichmullerSubgroup F ε.2).le⟩
    have hsq_int : uE_int ^ 2 = algebraMap (integers F) (integers E) ε_int := by
      apply Subtype.ext
      rw [Subring.coe_pow]
      have h1 : (uE_int : E) ^ 2 = (((u.1 ^ 2 : Eˣ) : E)) :=
        (Units.val_pow_eq_pow_val u.1 2).symm
      have h2 : (((u.1 ^ 2 : Eˣ) : E)) = IntermediateField.inclusion hFE (ε.1 : F) :=
        congrArg Units.val hu_sq
      exact h1.trans h2
    rw [← map_pow, hsq_int, ← ResidueField.algebraMap_residue]
    congr 1
    have hv := teichResEquiv_apply_val F ε
    rw [hε_res] at hv
    exact hv.symm
  have hr2_val : ((r_sep ^ 2 : (res E)ˣ) : res E) =
      ι_res ((a₀ : res F) ^ 2 * (u_res : res F) + 1) +
        ι_res ((2 : res F) * (a₀ : res F)) * residue (integers E) uE_int := by
    have h_lhs : ((r_sep ^ 2 : (res E)ˣ) : res E) =
        (ι_res (a₀ : res F)) ^ 2 * ι_res (u_res : res F) + 1 +
          2 * ι_res (a₀ : res F) * residue (integers E) uE_int := by
      calc
        ((r_sep ^ 2 : (res E)ˣ) : res E)
          = ((r_sep : res E)) ^ 2 := Units.val_pow_eq_pow_val r_sep 2
        _ = (ι_res (a₀ : res F) * residue (integers E) uE_int + 1) ^ 2 := by rw [hr_val]
        _ = (ι_res (a₀ : res F)) ^ 2 * (residue (integers E) uE_int) ^ 2 + 1 +
              2 * ι_res (a₀ : res F) * residue (integers E) uE_int := by ring
        _ = (ι_res (a₀ : res F)) ^ 2 * ι_res (u_res : res F) + 1 +
              2 * ι_res (a₀ : res F) * residue (integers E) uE_int :=
            congrArg (fun z => (ι_res (a₀ : res F)) ^ 2 * z + 1 +
              2 * ι_res (a₀ : res F) * residue (integers E) uE_int) huE_sq
    have h_rhs1 : ι_res ((a₀ : res F) ^ 2 * (u_res : res F) + 1) =
        (ι_res (a₀ : res F)) ^ 2 * ι_res (u_res : res F) + 1 := by
      calc
        ι_res ((a₀ : res F) ^ 2 * (u_res : res F) + 1)
          = ι_res ((a₀ : res F) ^ 2 * (u_res : res F)) + ι_res 1 := ι_res.map_add _ _
        _ = ι_res ((a₀ : res F) ^ 2) * ι_res (u_res : res F) + 1 :=
            congrArg₂ (· + ·) (ι_res.map_mul _ _) ι_res.map_one
        _ = (ι_res (a₀ : res F)) ^ 2 * ι_res (u_res : res F) + 1 :=
            congrArg (fun z => z * ι_res (u_res : res F) + 1) (ι_res.map_pow _ 2)
    have h_rhs2 : ι_res ((2 : res F) * (a₀ : res F)) = 2 * ι_res (a₀ : res F) := by
      calc
        ι_res ((2 : res F) * (a₀ : res F))
          = ι_res (2 : res F) * ι_res (a₀ : res F) := ι_res.map_mul _ _
        _ = 2 * ι_res (a₀ : res F) :=
            congrArg (· * ι_res (a₀ : res F)) (map_ofNat ι_res 2)
    exact h_lhs.trans (congrArg₂ (· + ·) h_rhs1.symm
      (congrArg (· * residue (integers E) uE_int) h_rhs2.symm))
  have h2_ne_F : (2 : res F) ≠ 0 := by
    have : CharP (res F) p := charP_res p F
    change ((2 : ℕ) : res F) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff (res F) p]
    intro hd
    have hp_gt2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
    exact not_lt_of_ge (Nat.le_of_dvd (by decide) hd) hp_gt2
  have h2a_ne : (2 : res F) * (a₀ : res F) ≠ 0 := mul_ne_zero h2_ne_F a₀.ne_zero
  apply hu_res_not_F
  refine ⟨((2 : res F) * (a₀ : res F))⁻¹ * (yF - ((a₀ : res F) ^ 2 * (u_res : res F) + 1)), ?_⟩
  change ι_res (((2 : res F) * (a₀ : res F))⁻¹ * (yF - ((a₀ : res F) ^ 2 * (u_res : res F) + 1))) =
    residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩
  have huE_eq : residue (integers E) uE_int =
      residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ := rfl
  let cF : res F := (a₀ : res F) ^ 2 * (u_res : res F) + 1
  let dF : res F := (2 : res F) * (a₀ : res F)
  have hsub_y : ι_res (yF - cF) = ι_res dF * residue (integers E) uE_int := by
    have h1 : ι_res (yF - cF) = ι_res yF - ι_res cF := ι_res.map_sub yF cF
    have h2 : ι_res yF - ι_res cF = ((r_sep ^ 2 : (res E)ˣ) : res E) - ι_res cF :=
      congrArg (· - ι_res cF) hyF
    have h3 : ((r_sep ^ 2 : (res E)ˣ) : res E) - ι_res cF =
        (ι_res cF + ι_res dF * residue (integers E) uE_int) - ι_res cF :=
      congrArg (· - ι_res cF) hr2_val
    have h4 : (ι_res cF + ι_res dF * residue (integers E) uE_int) - ι_res cF =
        ι_res dF * residue (integers E) uE_int := add_sub_cancel_left _ _
    exact (h1.trans h2).trans (h3.trans h4)
  have hmul1 : ι_res (dF⁻¹ * (yF - cF)) = ι_res (dF⁻¹) * ι_res (yF - cF) :=
    ι_res.map_mul _ _
  have hmul2 : ι_res (dF⁻¹) * ι_res (yF - cF) =
      (ι_res (dF⁻¹) * ι_res dF) * residue (integers E) uE_int := by
    rw [hsub_y, mul_assoc]
  have hmul3 : ι_res (dF⁻¹) * ι_res dF = 1 := by
    rw [← ι_res.map_mul, inv_mul_cancel₀ h2a_ne, ι_res.map_one]
  exact (hmul1.trans hmul2).trans ((congrArg (· * residue (integers E) uE_int) hmul3).trans
    ((one_mul _).trans huE_eq))

/-- Twist-level `N` separation against the totally ramified radical character `η_L` (`α_L = π_L⁻¹`)
on `L = F(π_L)`. -/
private theorem middle_gamma_sep_at_N
    {N k_odd : ℕ} (hN1 : 1 ≤ N) (hk_odd : N = 2 * k_odd + 1) (hp2 : p ≠ 2) (hpN : N < p)
    {F L E : IntermediateField ℚ_[p] (Qpbar p)}
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] [FiniteDimensional ℚ_[p] E]
    (hFL : F ≤ L) (hFE : F ≤ E)
    (heFL : ramIdxRel hFL = N) (heFE : ramIdxRel hFE = N)
    (hdegFL : (let _ := inclusionAlgebra hFL; Module.finrank F L) = N)
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    (hψE : IsLevelOneChar E (traceAddChar hFE ψF))
    (πL : Lˣ) (hord_πL : ordInt L πL = 1)
    (hϖ_pow : ((πL : L) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (hL_gen : L = F ⊔ IntermediateField.adjoin ℚ_[p] {((πL : L) : Qpbar p)})
    (ε : teichmullerSubgroup F) (u_res : (res F)ˣ) (hε_res : teichResEquiv F ε = u_res)
    (hnsq : ∀ y : res F, y ^ 2 ≠ (u_res : res F))
    (u : teichmullerSubgroup E)
    (hu_sq : u.1 ^ 2 = Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom ε.1)
    (hu_res_not_F :
      let _ := inclusionAlgebra hFE
      residue (integers E) ⟨(u.1 : E), (norm_mem_teichmullerSubgroup E u.2).le⟩ ∉
        Set.range (algebraMap (res F) (res E)))
    (πE : Eˣ) (hord_πE : ordInt E πE = 1)
    (hπE_pow : ((πE : E) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p))
    (z_π : ℂˣ)
    (ξ_res : (res E)ˣ →* ℂˣ)
    (hξ_ker : ∀ x : (res E)ˣ, ξ_res x = 1 ↔ x ^ (2 * (resCard F - 1)) = 1)
    {ηL : SmoothChar L} (hrep_ηL : RepresentsAtIntDepth L (traceAddChar hFL ψF) ηL 1 (πL⁻¹))
    (s : ℂ) :
    let β : Eˣ := u.1 * πE⁻¹
    have hord_β : ordInt E β = -1 := by
      dsimp [β]
      rw [ordInt_mul, (ordInt_eq_zero_iff E u.1).mpr (norm_mem_teichmullerSubgroup E u.2),
        ordInt_inv, hord_πE, zero_add]
    let ξ₁ : teichmullerSubgroup E →* ℂˣ := 1
    let ξ₂ : teichmullerSubgroup E →* ℂˣ := ξ_res.comp (teichResEquiv E).toMonoidHom
    let χ₁ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₁
    let χ₂ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₂
    twistedGammaFactor hFE χ₁ hFL ηL ψF s ≠
      twistedGammaFactor hFE χ₂ hFL ηL ψF s := by
  dsimp only
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN1
  let β : Eˣ := u.1 * πE⁻¹
  have hord_β : ordInt E β = -1 := by
    dsimp [β]
    rw [ordInt_mul, (ordInt_eq_zero_iff E u.1).mpr (norm_mem_teichmullerSubgroup E u.2),
      ordInt_inv, hord_πE, zero_add]
  let ξ₁ : teichmullerSubgroup E →* ℂˣ := 1
  let ξ₂ : teichmullerSubgroup E →* ℂˣ := ξ_res.comp (teichResEquiv E).toMonoidHom
  let χ₁ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₁
  let χ₂ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₂
  have hrep₁ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₁ 1 β :=
    representsAtIntDepth_mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₁
  have hrep₂ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₂ 1 β :=
    representsAtIntDepth_mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₂
  have hproP_agree : ∀ w : Eˣ, (w : E) - 1 ∈ idealPow E ((((1 + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom w = χ₂.toHom w := by
    intro w hw
    have hw1 : w ∈ proPUnits E := (mem_idealPow_one_iff E).mp hw
    rw [show w = (⟨w, hw1⟩ : proPUnits E).1 from rfl,
      mkDepthOneChar_apply_proP E πE hord_πE hψE β hord_β z_π ξ₁ ⟨w, hw1⟩,
      mkDepthOneChar_apply_proP E πE hord_πE hψE β hord_β z_π ξ₂ ⟨w, hw1⟩]
  let αL : Lˣ := πL⁻¹
  have hβ_qp : ((β : E) : Qpbar p) = ((u.1 : E) : Qpbar p) * (((πE : E) : Qpbar p))⁻¹ := by
    change ((u.1 : E) : Qpbar p) * (((πE⁻¹ : Eˣ) : E) : Qpbar p) = _
    rw [Units.val_inv_eq_inv_val]
    rfl
  have hord_all : ∀ g : F.fixingSubgroup,
      ∃ hsum : g.1 ((β : E) : Qpbar p) + ((αL : L) : Qpbar p) ≠ 0,
        ordInt (compositumField E L g)
          (Units.mk0
            (IntermediateField.inclusion le_sup_left (equivMap E g.1.toAlgHom (β : E)) +
              IntermediateField.inclusion le_sup_right (αL : L))
            (fun h0 => hsum (congrArg Subtype.val h0))) =
          -(ramIdxRel (le_sup_left : conjField E g ≤ compositumField E L g) : ℤ) :=
    middle_sep_compositum_ord hN_pos hk_odd hFL hFE heFL heFE πL hord_πL hϖ_pow
      ε u_res hε_res hnsq u hu_sq πE hπE_pow
  have heE_lt : ramIdxRel hFE < p := heFE ▸ hpN
  have heL_lt : ramIdxRel hFL < p := heFL ▸ hpN
  obtain ⟨hne, hγ₁_ne, _, hrat⟩ :=
    twistedGammaFactor_ratio_of_pos_depth hp2 hFE hFL heE_lt heL_lt hψF
      hrep₁ hrep₂ hproP_agree hrep_ηL (Or.inr ⟨rfl, rfl, heFE.trans heFL.symm, hord_all⟩) s
  intro hγ_same
  rw [← hγ_same] at hrat
  set U_sep : Eˣ := charpolyEvalUnit hFE hFL (β : E) (αL : L) hne
  have hχ_sep_eq : χ₁.toHom U_sep = χ₂.toHom U_sep :=
    Units.ext (mul_right_cancel₀ hγ₁_ne hrat)
  let w_sep : Eˣ := U_sep * πE ^ N
  have hw_sep_val : (w_sep : E) =
      IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F)) * (u.1 : E) + 1 := by
    have hqp : algebraMap E (Qpbar p) (w_sep : E) =
        (((ε.1 : F) : Qpbar p) ^ k_odd) * ((u.1 : E) : Qpbar p) + 1 := by
      have hw_mul : (w_sep : E) = (U_sep : E) * (πE : E) ^ N := by
        rw [show (w_sep : E) = (U_sep : E) * ((πE ^ N : Eˣ) : E) from Units.val_mul U_sep (πE ^ N),
          Units.val_pow_eq_pow_val]
      rw [hw_mul, RingHom.map_mul, RingHom.map_pow,
        show algebraMap E (Qpbar p) (U_sep : E) = ((U_sep : E) : Qpbar p) from rfl,
        show algebraMap E (Qpbar p) (πE : E) = ((πE : E) : Qpbar p) from rfl,
        val_charpolyEvalUnit,
        prod_embeddings_radical_inv_eq hFL hN1 ⟨k_odd, hk_odd⟩ πL hϖ_pow hL_gen hdegFL ((β : E) : Qpbar p),
        hπE_pow, add_mul,
        inv_mul_cancel₀ (fun h0 => (unifUnit F).ne_zero (Subtype.ext h0))]
      congr 1
      rw [hβ_qp, mul_pow, inv_pow, hπE_pow,
        mul_assoc, inv_mul_cancel₀ (fun h0 => (unifUnit F).ne_zero (Subtype.ext h0)), mul_one]
      have hu2_qp : ((u.1 : E) : Qpbar p) ^ 2 = ((ε.1 : F) : Qpbar p) :=
        congrArg Subtype.val (congrArg Units.val hu_sq)
      rw [hk_odd, pow_add, pow_one, pow_mul, hu2_qp]
    apply Subtype.ext
    have hrhs : (((IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F)) * (u.1 : E) + 1 : E)) : Qpbar p) =
        (((ε.1 : F) : Qpbar p) ^ k_odd) * ((u.1 : E) : Qpbar p) + 1 := by
      change (algebraMap E (Qpbar p))
          (IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F)) * (u.1 : E) + 1) = _
      rw [RingHom.map_add, RingHom.map_one, RingHom.map_mul]
      have h1 : algebraMap E (Qpbar p) (IntermediateField.inclusion hFE (((ε.1 ^ k_odd : Fˣ) : F))) =
          (((ε.1 : F) : Qpbar p) ^ k_odd) := by
        change algebraMap F (Qpbar p) (((ε.1 ^ k_odd : Fˣ) : F)) = _
        rw [Units.val_pow_eq_pow_val, RingHom.map_pow]
        rfl
      rw [h1]
      rfl
    exact hqp.trans hrhs.symm
  obtain ⟨hw_sep_norm1, hr2_not_mem⟩ :=
    middle_sep_unit_norm_and_sq_not_mem_range hp2 hFE ε u_res hε_res u hu_sq hu_res_not_F
      w_sep hw_sep_val
  let r_sep : (res E)ˣ := unitGroup0ToResUnits E ⟨w_sep, hw_sep_norm1⟩
  let ζ_sep : teichmullerSubgroup E := (teichResEquiv E).symm r_sep
  let v_sep_u : Eˣ := w_sep * (ζ_sep.1 : Eˣ)⁻¹
  have hv_sep_proP : v_sep_u ∈ proPUnits E := by
    have hv0 : v_sep_u ∈ unitGroup0 E :=
      (unitGroup0 E).mul_mem hw_sep_norm1
        ((unitGroup0 E).inv_mem (norm_mem_teichmullerSubgroup E ζ_sep.2))
    rw [← ker_unitGroup0ToResUnits E ⟨v_sep_u, hv0⟩]
    have heq : (⟨v_sep_u, hv0⟩ : unitGroup0 E) =
        ⟨w_sep, hw_sep_norm1⟩ * (teichToUnitGroup0 E ζ_sep)⁻¹ := by ext; rfl
    rw [MonoidHom.mem_ker, heq, map_mul, map_inv]
    have hmap : unitGroup0ToResUnits E (teichToUnitGroup0 E ζ_sep) = r_sep :=
      (teichResEquiv E).apply_symm_apply r_sep
    rw [hmap, mul_inv_cancel]
  have hU_split : U_sep = πE ^ (-(N : ℤ)) * (ζ_sep.1 : Eˣ) * v_sep_u := by
    dsimp [v_sep_u, w_sep]
    rw [zpow_neg, zpow_natCast]
    have h1 : U_sep = U_sep * (πE ^ N * (πE ^ N)⁻¹) * ((ζ_sep.1 : Eˣ) * (ζ_sep.1 : Eˣ)⁻¹) := by
      rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
    conv_lhs => rw [h1]
    apply Units.ext
    simp only [Units.val_mul]
    ring
  rw [hU_split,
    mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ₁ (-(N : ℤ)) ζ_sep ⟨v_sep_u, hv_sep_proP⟩,
    mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ₂ (-(N : ℤ)) ζ_sep ⟨v_sep_u, hv_sep_proP⟩] at hχ_sep_eq
  have hξ₂_sep1 : ξ₂ ζ_sep = 1 := by
    have h1 : z_π ^ (-(N : ℤ)) * 1 = z_π ^ (-(N : ℤ)) * ξ₂ ζ_sep :=
      mul_right_cancel hχ_sep_eq
    exact (mul_left_cancel h1).symm
  have hr_sep_pow1 : (r_sep ^ 2) ^ (resCard F - 1) = 1 := by
    rw [← pow_mul]
    have h1 : ξ_res r_sep = 1 := by
      change ξ_res (teichResEquiv E ((teichResEquiv E).symm r_sep)) = 1 at hξ₂_sep1
      rwa [(teichResEquiv E).apply_symm_apply] at hξ₂_sep1
    exact (hξ_ker r_sep).mp h1
  exact pow_card_resF_sub_one_ne_one_of_not_mem_range hFE (r_sep ^ 2) hr2_not_mem hr_sep_pow1

end MiddleConstruction

theorem exists_middle_self_dual_counterexamples
    {p : ℕ} [Fact p.Prime] {N : ℕ} (hN3 : 3 ≤ N) (hNodd : Odd N) (hpN : N < p)
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    (par : SelfDualParity) :
    ∃ P₁ P₂ : AdmissiblePair F (2 * N),
      P₁.E = P₂.E ∧
      ramIdxRel P₁.hFE = N ∧
      resDegRel P₁.hFE = 2 ∧
      (∃ β : P₁.Eˣ, RepresentsAtIntDepth P₁.E (traceAddChar P₁.hFE ψF) P₁.χ 1 β) ∧
      (∃ β : P₂.Eˣ, RepresentsAtIntDepth P₂.E (traceAddChar P₂.hFE ψF) P₂.χ 1 β) ∧
      P₁.IsSelfDualOfParity par ∧
      P₂.IsSelfDualOfParity par ∧
      ¬ IsConjugatePair P₁ P₂ ∧
      (∀ u : Fˣ,
        P₁.χ.toHom (Units.map (IntermediateField.inclusion P₁.hFE).toRingHom.toMonoidHom u) =
          P₂.χ.toHom (Units.map (IntermediateField.inclusion P₂.hFE).toRingHom.toMonoidHom u)) ∧
      (∀ (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K] (hFK : F ≤ K),
        1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) →
        (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ N - 1 →
        ∀ (η : SmoothChar K) (s : ℂ),
          twistedGammaFactor P₁.hFE P₁.χ hFK η ψF s =
            twistedGammaFactor P₂.hFE P₂.χ hFK η ψF s) ∧
      (∃ Q : AdmissiblePair F N,
        ramIdxRel Q.hFE = N ∧
        resDegRel Q.hFE = 1 ∧
        (∃ α : Q.Eˣ, RepresentsAtIntDepth Q.E (traceAddChar Q.hFE ψF) Q.χ 1 α) ∧
        ∀ s : ℂ,
          twistedGammaFactor P₁.hFE P₁.χ Q.hFE Q.χ ψF s ≠
            twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by
    have hp4 : 4 ≤ p := by omega
    by_cases h4 : p = 4
    · subst h4; exact False.elim ((by decide : ¬ Nat.Prime 4) hp_prime)
    · omega
  have hN1 : 1 ≤ N := by omega
  obtain ⟨k_odd, hk_odd⟩ := hNodd
  -- Step 1: Build tower `F ≤ L ≤ E` (`L = F(π_L)` totally ramified deg `N`, `E = L(u)` unramified deg `2`)
  obtain ⟨L, _, hFL, πL, hϖ_pow, hL_gen, hord_πL, heFL, hfFL, hdegFL⟩ :=
    exists_totally_ramified_radical F hN1
  obtain ⟨ε, u_res, hε_res, hnsq⟩ := exists_nonsquare_teichmuller F hp2
  obtain ⟨E, _, hLE, u, σ, _hE_gen, hu_sq, heLE, hfLE, hdegLE, hu_res_not_F,
    hσ_ne_refl, hσ_inv, hσ_L, hσ_u⟩ :=
    exists_unramified_quadratic_over_radical hp2 hFL hfFL ε u_res hε_res hnsq
  have hFE : F ≤ E := hFL.trans hLE
  have heFE : ramIdxRel hFE = N := by
    have h := ramIdxRel_mul_ramIdxRel hFL hLE
    rw [heLE, heFL, one_mul] at h
    exact h.symm
  have hfFE : resDegRel hFE = 2 := by
    have h := resDegRel_mul_resDegRel hFL hLE
    rw [hfFL, hfLE, one_mul] at h
    exact h.symm
  have hdegFE : (let _ := inclusionAlgebra hFE; Module.finrank F E) = 2 * N := by
    have hef := ramIdxRel_mul_resDegRel hFE
    dsimp only at hef ⊢
    rw [heFE, hfFE] at hef
    rw [← hef, mul_comm]
  have htameL : IsTamelyRamified hFL := by
    dsimp [IsTamelyRamified]; rw [heFL]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have htameE : IsTamelyRamified hFE := by
    dsimp [IsTamelyRamified]; rw [heFE]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hndvd_N : ¬ p ∣ N := by
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hndvd_2N : ¬ p ∣ 2 * N := by
    intro hd
    rcases hp_prime.dvd_mul.mp hd with h2 | hN
    · have := Nat.le_of_dvd (by omega) h2; omega
    · exact hndvd_N hN
  have hψL : IsLevelOneChar L (traceAddChar hFL ψF) := isLevelOneChar_traceAddChar hFL htameL hψF
  have hψE : IsLevelOneChar E (traceAddChar hFE ψF) := isLevelOneChar_traceAddChar hFE htameE hψF
  -- Step 2: Uniformizer `π_E` and depth-`1` representative `β = u * π_E⁻¹` on `E`
  let πE : Eˣ := Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom πL
  have hunif_EL : unifNorm E = unifNorm L := by
    have h := unifNorm_pow_ramIdxRel hLE
    rwa [heLE, pow_one] at h
  have hord_πE : ordInt E πE = 1 := by
    apply zpow_unifNorm_inj E
    rw [← norm_eq_unifNorm_zpow E πE]
    have hnorm : ‖(πE : E)‖ = ‖(πL : L)‖ := rfl
    rw [hnorm, norm_eq_unifNorm_zpow L πL, hord_πL, hunif_EL]
  have hπE_pow : ((πE : E) : Qpbar p) ^ N = ((unifUnit F : F) : Qpbar p) := hϖ_pow
  let β : Eˣ := u.1 * πE⁻¹
  have hord_u : ordInt E u.1 = 0 :=
    (ordInt_eq_zero_iff E u.1).mpr (norm_mem_teichmullerSubgroup E u.2)
  have hord_β : ordInt E β = -1 := by
    dsimp [β]
    rw [ordInt_mul, hord_u, ordInt_inv, hord_πE]
    omega
  have hσ_symm : ∀ w : E, σ.symm w = σ w := fun w =>
    σ.injective (by rw [σ.apply_symm_apply, hσ_inv w])
  have hσ_πE : Units.map σ.toRingHom.toMonoidHom πE = πE :=
    Units.ext (hσ_L (πL : L))
  have hσ_β_val : σ (β : E) = -(β : E) := by
    change σ ((u.1 : E) * ((πE⁻¹ : Eˣ) : E)) = -((u.1 : E) * ((πE⁻¹ : Eˣ) : E))
    have hσ_u' : σ (u.1 : E) = -(u.1 : E) := congrArg Units.val hσ_u
    have hσ_π' : σ (πE : E) = (πE : E) := congrArg Units.val hσ_πE
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hσ_u', hσ_π', neg_mul]
  have hψE_σ : ∀ x : E, traceAddChar hFE ψF (σ x) = traceAddChar hFE ψF x := by
    intro x
    let _ := inclusionAlgebra hFE
    let σF : E ≃ₐ[F] E :=
      { σ.toRingEquiv with
        commutes' := fun a => hσ_L (IntermediateField.inclusion hFL a) }
    change ψF (Algebra.trace F E (σF x)) = ψF (Algebra.trace F E x)
    rw [Algebra.trace_eq_of_algEquiv σF x]
  have hψE_β_L : ∀ y : L, traceAddChar hFE ψF ((β : E) * IntermediateField.inclusion hLE y) = 1 := by
    intro y
    let _ := inclusionAlgebra hFE
    have : CharZero F := charZero p F
    let x : E := (β : E) * IntermediateField.inclusion hLE y
    have hσx : σ x = -x := by
      dsimp [x]
      rw [map_mul, hσ_β_val, hσ_L y, neg_mul]
    let σF : E ≃ₐ[F] E :=
      { σ.toRingEquiv with
        commutes' := fun a => hσ_L (IntermediateField.inclusion hFL a) }
    have htr : Algebra.trace F E (σF x) = Algebra.trace F E x :=
      Algebra.trace_eq_of_algEquiv σF x
    have hσFx : σF x = -x := hσx
    rw [hσFx, map_neg] at htr
    have h2tr : (2 : F) * Algebra.trace F E x = 0 := by linear_combination -htr
    have htr0 : Algebra.trace F E x = 0 :=
      (mul_eq_zero.mp h2tr).resolve_left (by norm_num)
    change ψF (Algebra.trace F E x) = 1
    rw [htr0, AddChar.map_zero_eq_one]
  -- Fixed field of `σ` inside `E` is `L`
  have hfix_σ : ∀ w : E, σ w = w → (w : Qpbar p) ∈ L := by
    let M_fix : IntermediateField ℚ_[p] E :=
      { carrier := { w : E | σ w = w }
        add_mem' := fun {a b} ha hb => by
          change σ (a + b) = a + b
          have ha' : σ a = a := ha; have hb' : σ b = b := hb
          rw [map_add, ha', hb']
        mul_mem' := fun {a b} ha hb => by
          change σ (a * b) = a * b
          have ha' : σ a = a := ha; have hb' : σ b = b := hb
          rw [map_mul, ha', hb']
        inv_mem' := fun {a} ha => by
          change σ a⁻¹ = a⁻¹
          have ha' : σ a = a := ha
          rw [map_inv₀, ha']
        algebraMap_mem' := fun q => σ.commutes q }
    let E_σ : IntermediateField ℚ_[p] (Qpbar p) := M_fix.map E.val
    have hEσ_le : E_σ ≤ E := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have : FiniteDimensional ℚ_[p] E_σ :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hEσ_le).toLinearMap
        (IntermediateField.inclusion hEσ_le).injective
    have hL_le : L ≤ E_σ := fun z hz => ⟨⟨z, hLE hz⟩, hσ_L ⟨z, hz⟩, rfl⟩
    have hEσ_ne_E : E_σ ≠ E := by
      intro heq
      have hu_in : ((u.1 : E) : Qpbar p) ∈ E_σ := heq.symm ▸ (u.1 : E).2
      obtain ⟨w', hw', hweq⟩ := hu_in
      have hww : w' = (u.1 : E) := Subtype.ext hweq
      rw [hww] at hw'
      have h1 : σ (u.1 : E) = (u.1 : E) := hw'
      have h2 : σ (u.1 : E) = -(u.1 : E) := congrArg Units.val hσ_u
      rw [h2] at h1
      have : CharZero E := charZero p E
      have h2u : (2 : E) * (u.1 : E) = 0 := by linear_combination -h1
      exact u.1.ne_zero ((mul_eq_zero.mp h2u).resolve_left (by norm_num))
    have hL_eq : L = E_σ := by
      apply sub_eq_of_finrank_eq_one hL_le
      have he_mul := ramIdxRel_mul_ramIdxRel hL_le hEσ_le
      rw [show hL_le.trans hEσ_le = hLE from rfl, heLE] at he_mul
      have he2 : ramIdxRel hEσ_le = 1 := Nat.eq_one_of_mul_eq_one_right he_mul
      have he1 : ramIdxRel hL_le = 1 := Nat.eq_one_of_mul_eq_one_left he_mul
      have hf_mul := resDegRel_mul_resDegRel hL_le hEσ_le
      rw [show hL_le.trans hEσ_le = hLE from rfl, hfLE] at hf_mul
      have hf2_ne1 : resDegRel hEσ_le ≠ 1 := by
        intro hf1
        apply hEσ_ne_E
        apply sub_eq_of_finrank_eq_one hEσ_le
        have hef := ramIdxRel_mul_resDegRel hEσ_le
        dsimp only at hef ⊢
        rw [he2, hf1, mul_one] at hef
        exact hef.symm
      have hf1 : resDegRel hL_le = 1 := by
        have hpos1 : 0 < resDegRel hL_le := resDegRel_pos hL_le
        have hpos2 : 0 < resDegRel hEσ_le := resDegRel_pos hEσ_le
        have hle2 : resDegRel hEσ_le ≤ 2 :=
          (Nat.le_mul_of_pos_left (resDegRel hEσ_le) hpos1).trans_eq hf_mul
        have hf2 : resDegRel hEσ_le = 2 := by omega
        rw [hf2] at hf_mul
        omega
      have hef := ramIdxRel_mul_resDegRel hL_le
      dsimp only at hef ⊢
      rw [he1, hf1, mul_one] at hef
      exact hef.symm
    intro w hw
    rw [hL_eq]
    exact ⟨w, hw, rfl⟩
  -- Step 3: Build Teichmüller characters `ξ₁ = 1` and `ξ₂` on `teichmullerSubgroup E`
  let z_π : ℂˣ := match par with | .orthogonal => 1 | .symplectic => -1
  have hz_π_inv : z_π⁻¹ = z_π := by
    cases par <;> (apply Units.ext; dsimp [z_π]; norm_num)
  obtain ⟨ξ_res, hξ_ker, ⟨g₀_res, hg₀_ne⟩⟩ := exists_resE_sep_char hp2 hp5 hFE hfFE
  let ξ₁ : teichmullerSubgroup E →* ℂˣ := 1
  let ξ₂ : teichmullerSubgroup E →* ℂˣ := ξ_res.comp (teichResEquiv E).toMonoidHom
  -- Show `ξ₂` vanishes on `ι_LE(teichmullerSubgroup L)` and on `u`
  have hteich_map_LE : ∀ ζL : teichmullerSubgroup L,
      Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1 ∈
        teichmullerSubgroup E := by
    intro ζL
    obtain ⟨m, hm, hpow⟩ := ζL.2
    exact ⟨m, hm, by rw [← map_pow, hpow, map_one]⟩
  have hpowL_resE : ∀ ζL : teichmullerSubgroup L,
      (teichResEquiv E ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1,
        hteich_map_LE ζL⟩) ^ (resCard F - 1) = 1 := by
    intro ζL
    let _ := inclusionAlgebra hLE
    let _ : Fintype (res L) := fintypeRes L
    have hqL : resCard L = resCard F := by
      have h := localResCard_eq_pow_resDegRel hFL
      rwa [hfFL, pow_one] at h
    have hcard_uL : Fintype.card (res L)ˣ = resCard F - 1 := by
      let eOpt : Option (res L)ˣ ≃ res L :=
        { toFun := fun o => match o with | none => 0 | some v => (v : res L)
          invFun := fun y => if hy : y = 0 then none else some (Units.mk0 y hy)
          left_inv := fun o => by cases o with | none => simp | some v => simp [v.ne_zero]
          right_inv := fun y => by by_cases hy : y = 0 <;> simp [hy] }
      have hopt := Fintype.card_congr eOpt
      rw [Fintype.card_option] at hopt
      have hcardL : Fintype.card (res L) = resCard L := (Nat.card_eq_fintype_card (α := res L)).symm
      rw [hcardL, hqL] at hopt
      omega
    let ζL_int : integers L := ⟨(ζL.1 : L), mem_integers.mpr (norm_mem_teichmullerSubgroup L ζL.2).le⟩
    have hres_eq : teichResEquiv E ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1,
        hteich_map_LE ζL⟩ =
        Units.map (algebraMap (res L) (res E)).toMonoidHom (teichResEquiv L ζL) := by
      apply Units.ext
      rw [teichResEquiv_apply_val]
      change residue (integers E) (algebraMap (integers L) (integers E) ζL_int) =
        algebraMap (res L) (res E) ((teichResEquiv L ζL : (res L)ˣ) : res L)
      rw [← ResidueField.algebraMap_residue, teichResEquiv_apply_val]
    rw [hres_eq, ← map_pow]
    have hpowL : (teichResEquiv L ζL) ^ (resCard F - 1) = 1 := by
      rw [← hcard_uL]; exact pow_card_eq_one
    rw [hpowL, map_one]
  have hξ₂_on_L : ∀ ζL : teichmullerSubgroup L,
      ξ₂ ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1,
        hteich_map_LE ζL⟩ = 1 := by
    intro ζL
    change ξ_res (teichResEquiv E ⟨_, hteich_map_LE ζL⟩) = 1
    rw [hξ_ker, mul_comm 2 (resCard F - 1), pow_mul, hpowL_resE ζL, one_pow]
  have hξ₁_on_L : ∀ ζL : teichmullerSubgroup L,
      ξ₁ ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1,
        hteich_map_LE ζL⟩ = 1 := fun _ => rfl
  have hξ₂_u : ξ₂ u = 1 := by
    change ξ_res (teichResEquiv E u) = 1
    rw [hξ_ker, pow_mul, ← map_pow (teichResEquiv E) u 2]
    let εL : teichmullerSubgroup L :=
      ⟨Units.map (IntermediateField.inclusion hFL).toRingHom.toMonoidHom ε.1, by
        obtain ⟨m, hm, hp'⟩ := ε.2; exact ⟨m, hm, by rw [← map_pow, hp', map_one]⟩⟩
    have hu2_eq : u ^ 2 = ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom εL.1,
        hteich_map_LE εL⟩ := by
      apply Subtype.ext; exact hu_sq
    rw [hu2_eq]
    exact hpowL_resE εL
  -- Step 4: Construct `P₁, P₂` and prove self-duality and `Lˣ`-evaluation
  let χ₁ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₁
  let χ₂ : SmoothChar E := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₂
  have hrep₁ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₁ 1 β :=
    representsAtIntDepth_mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₁
  have hrep₂ : RepresentsAtIntDepth E (traceAddChar hFE ψF) χ₂ 1 β :=
    representsAtIntDepth_mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ₂
  have hadm₁ := middle_admissible_of_depth_one hk_odd hFE heFE hfFE hndvd_N hndvd_2N
    hψF hψE ε u_res hε_res u hu_sq hu_res_not_F πE hord_πE hπE_pow χ₁ hrep₁
  have hadm₂ := middle_admissible_of_depth_one hk_odd hFE heFE hfFE hndvd_N hndvd_2N
    hψF hψE ε u_res hε_res u hu_sq hu_res_not_F πE hord_πE hπE_pow χ₂ hrep₂
  let P₁ : AdmissiblePair F (2 * N) :=
    { E := E, hFE := hFE, htame := htameE, hdeg := hdegFE, χ := χ₁,
      not_norm_proper := hadm₁.1, unram_of_proP_norm := hadm₁.2 }
  let P₂ : AdmissiblePair F (2 * N) :=
    { E := E, hFE := hFE, htame := htameE, hdeg := hdegFE, χ := χ₂,
      not_norm_proper := hadm₂.1, unram_of_proP_norm := hadm₂.2 }
  have hself_dual_of_L : ∀ (ξ : teichmullerSubgroup E →* ℂˣ),
      (∀ ζL : teichmullerSubgroup L,
        ξ ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1,
          hteich_map_LE ζL⟩ = 1) →
      let χ := mkDepthOneChar E πE hord_πE hψE β hord_β z_π ξ
      (∀ w : Lˣ,
        χ.toHom (Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom w) =
          z_π ^ (ordInt L w)) ∧
      χ.mapEquiv σ = χ⁻¹ := by
    intro ξ hξ_L χ
    have hL_eval : ∀ w : Lˣ,
        χ.toHom (Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom w) =
          z_π ^ (ordInt L w) := by
      intro w
      obtain ⟨⟨a, ζL, vL⟩, rfl⟩ := (splitUnitsEquiv L πL hord_πL).surjective w
      have hval_L : splitUnitsEquiv L πL hord_πL (a, ζL, vL) =
          πL ^ a.toAdd * (ζL.1 : Lˣ) * (vL.1 : Lˣ) := rfl
      rw [hval_L]
      have hord_w : ordInt L (πL ^ a.toAdd * (ζL.1 : Lˣ) * (vL.1 : Lˣ)) = a.toAdd := by
        rw [ordInt_mul, ordInt_mul, ordInt_zpow, hord_πL, mul_one,
          (ordInt_eq_zero_iff L ζL.1).mpr (norm_mem_teichmullerSubgroup L ζL.2),
          (ordInt_eq_zero_iff L vL.1).mpr (norm_one_of_norm_sub_one_lt vL.2),
          add_zero, add_zero]
      rw [hord_w]
      let ζE : teichmullerSubgroup E :=
        ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom ζL.1, hteich_map_LE ζL⟩
      let vE : proPUnits E :=
        ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom vL.1, vL.2⟩
      have hmap_split :
          Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom
            (πL ^ a.toAdd * (ζL.1 : Lˣ) * (vL.1 : Lˣ)) =
          πE ^ a.toAdd * (ζE.1 : Eˣ) * (vE.1 : Eˣ) := by
        rw [map_mul, map_mul, map_zpow]
      rw [hmap_split, mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ a.toAdd ζE vE,
        hξ_L ζL, mul_one]
      have hproP_1 : psiUnit (traceAddChar hFE ψF) ((β : E) * ((vE.1 : E) - 1)) = 1 := by
        apply Units.ext
        change traceAddChar hFE ψF ((β : E) * ((vE.1 : E) - 1)) = 1
        have hsub_L : (vE.1 : E) - 1 = IntermediateField.inclusion hLE ((vL.1 : L) - 1) := by
          rw [map_sub, map_one]; rfl
        rw [hsub_L]
        exact hψE_β_L ((vL.1 : L) - 1)
      rw [hproP_1, mul_one]
    have hσ_teich_inv : ∀ ζ : teichmullerSubgroup E,
        let σζ : teichmullerSubgroup E :=
          ⟨Units.map σ.toRingHom.toMonoidHom ζ.1, by
            obtain ⟨m, hm, hp'⟩ := ζ.2; exact ⟨m, hm, by rw [← map_pow, hp', map_one]⟩⟩
        ξ σζ = (ξ ζ)⁻¹ := by
      intro ζ σζ
      have hfix1 : σ (((ζ * σζ).1 : Eˣ) : E) = (((ζ * σζ).1 : Eˣ) : E) := by
        change σ ((ζ.1 : E) * σ (ζ.1 : E)) = (ζ.1 : E) * σ (ζ.1 : E)
        rw [map_mul, hσ_inv (ζ.1 : E), mul_comm]
      have hfix2 : σ (((((ζ * σζ).1)⁻¹ : Eˣ) : E)) = ((((ζ * σζ).1)⁻¹ : Eˣ) : E) := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hfix1]
      let wL : Lˣ :=
        { val := ⟨(((ζ * σζ).1 : Eˣ) : E), hfix_σ _ hfix1⟩
          inv := ⟨(((((ζ * σζ).1)⁻¹ : Eˣ) : E)), hfix_σ _ hfix2⟩
          val_inv := by
            apply Subtype.ext
            exact congrArg (Subtype.val : E → Qpbar p) (Units.mul_inv (ζ * σζ).1)
          inv_val := by
            apply Subtype.ext
            exact congrArg (Subtype.val : E → Qpbar p) (Units.inv_mul (ζ * σζ).1) }
      have hwL_map : Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom wL =
          (ζ * σζ).1 := by
        apply Units.ext; rfl
      have hwL_teich : wL ∈ teichmullerSubgroup L := by
        obtain ⟨m, hm, hp'⟩ := (ζ * σζ).2
        refine ⟨m, hm, ?_⟩
        apply Units.ext; apply Subtype.ext
        have h1 : (((Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom (wL ^ m) : Eˣ) : E) : Qpbar p) = 1 := by
          rw [map_pow, hwL_map, hp']; rfl
        exact h1
      have hmul1 : ξ (ζ * σζ) = 1 := by
        have heq_t : ζ * σζ = ⟨Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom wL,
            hteich_map_LE ⟨wL, hwL_teich⟩⟩ := by
          apply Subtype.ext; exact hwL_map.symm
        rw [heq_t]
        exact hξ_L ⟨wL, hwL_teich⟩
      rw [map_mul] at hmul1
      exact eq_inv_of_mul_eq_one_right hmul1
    refine ⟨hL_eval, ?_⟩
    apply SmoothChar.ext
    apply MonoidHom.ext
    intro w
    obtain ⟨⟨a, ζ, v⟩, rfl⟩ := (splitUnitsEquiv E πE hord_πE).surjective w
    have hval_E : splitUnitsEquiv E πE hord_πE (a, ζ, v) =
        πE ^ a.toAdd * (ζ.1 : Eˣ) * (v.1 : Eˣ) := rfl
    rw [hval_E, SmoothChar.mapEquiv_toHom_apply]
    have hsymm_eq : Units.map σ.symm.toRingHom.toMonoidHom (πE ^ a.toAdd * (ζ.1 : Eˣ) * (v.1 : Eˣ)) =
        Units.map σ.toRingHom.toMonoidHom (πE ^ a.toAdd * (ζ.1 : Eˣ) * (v.1 : Eˣ)) := by
      apply Units.ext
      exact hσ_symm _
    let σζ : teichmullerSubgroup E :=
      ⟨Units.map σ.toRingHom.toMonoidHom ζ.1, by
        obtain ⟨m, hm, hp'⟩ := ζ.2; exact ⟨m, hm, by rw [← map_pow, hp', map_one]⟩⟩
    let σv : proPUnits E :=
      ⟨Units.map σ.toRingHom.toMonoidHom v.1, by
        change ‖σ (v.1 : E) - 1‖ < 1
        have hsub : σ (v.1 : E) - 1 = σ ((v.1 : E) - 1) := by rw [map_sub, map_one]
        rw [hsub, norm_algEquiv_apply]
        exact v.2⟩
    have hσ_split : Units.map σ.toRingHom.toMonoidHom (πE ^ a.toAdd * (ζ.1 : Eˣ) * (v.1 : Eˣ)) =
        πE ^ a.toAdd * (σζ.1 : Eˣ) * (σv.1 : Eˣ) := by
      rw [map_mul, map_mul, map_zpow, hσ_πE]
    rw [hsymm_eq, hσ_split,
      mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ a.toAdd σζ σv]
    change _ = (χ.toHom (πE ^ a.toAdd * (ζ.1 : Eˣ) * (v.1 : Eˣ)))⁻¹
    rw [mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ a.toAdd ζ v]
    have hz_inv_n : z_π ^ a.toAdd = (z_π ^ a.toAdd)⁻¹ := by
      rw [← inv_zpow, hz_π_inv]
    have hψ_inv : psiUnit (traceAddChar hFE ψF) ((β : E) * ((σv.1 : E) - 1)) =
        (psiUnit (traceAddChar hFE ψF) ((β : E) * ((v.1 : E) - 1)))⁻¹ := by
      apply Units.ext
      change traceAddChar hFE ψF ((β : E) * (σ (v.1 : E) - 1)) =
        traceAddChar hFE ψF (-((β : E) * ((v.1 : E) - 1)))
      have harg : (β : E) * (σ (v.1 : E) - 1) = σ (-((β : E) * ((v.1 : E) - 1))) := by
        rw [map_neg, map_mul, map_sub, map_one, hσ_β_val, neg_mul, neg_neg]
      rw [harg, hψE_σ]
    conv_lhs => rw [hz_inv_n, hσ_teich_inv ζ, hψ_inv]
    rw [← mul_inv, ← mul_inv]
  obtain ⟨hL_eval₁, hmap_σ₁⟩ := hself_dual_of_L ξ₁ hξ₁_on_L
  obtain ⟨hL_eval₂, hmap_σ₂⟩ := hself_dual_of_L ξ₂ hξ₂_on_L
  have hsd₁ : P₁.IsSelfDualOfParity par := by
    refine ⟨L, inferInstance, hFL, hLE, σ, hdegLE, hσ_ne_refl, hσ_L, hmap_σ₁, ?_⟩
    cases par with
    | orthogonal =>
      intro w; rw [hL_eval₁ w]; dsimp [z_π]; exact one_zpow _
    | symplectic =>
      refine ⟨πL, ?_⟩; rw [hL_eval₁ πL, hord_πL, zpow_one]; dsimp [z_π]
      intro h1; have hv : (-1 : ℂ) = 1 := congrArg Units.val h1; norm_num at hv
  have hsd₂ : P₂.IsSelfDualOfParity par := by
    refine ⟨L, inferInstance, hFL, hLE, σ, hdegLE, hσ_ne_refl, hσ_L, hmap_σ₂, ?_⟩
    cases par with
    | orthogonal =>
      intro w; rw [hL_eval₂ w]; dsimp [z_π]; exact one_zpow _
    | symplectic =>
      refine ⟨πL, ?_⟩; rw [hL_eval₂ πL, hord_πL, zpow_one]; dsimp [z_π]
      intro h1; have hv : (-1 : ℂ) = 1 := congrArg Units.val h1; norm_num at hv
  -- Step 5: Non-conjugacy `¬ IsConjugatePair P₁ P₂`
  have hnot_conj : ¬ IsConjugatePair P₁ P₂ := by
    rintro ⟨τ, _, hmap_τ⟩
    let ζ₀ : teichmullerSubgroup E := (teichResEquiv E).symm g₀_res
    let ζ₀' : teichmullerSubgroup E :=
      ⟨Units.map τ.symm.toRingHom.toMonoidHom ζ₀.1, by
        obtain ⟨m, hm, hp'⟩ := ζ₀.2; exact ⟨m, hm, by rw [← map_pow, hp', map_one]⟩⟩
    have hev := congrArg (fun c : SmoothChar E => c.toHom ζ₀.1) hmap_τ
    change (χ₁.mapEquiv τ).toHom ζ₀.1 = χ₂.toHom ζ₀.1 at hev
    rw [SmoothChar.mapEquiv_toHom_apply] at hev
    have hLHS : χ₁.toHom ζ₀'.1 = 1 :=
      mkDepthOneChar_apply_teich E πE hord_πE hψE β hord_β z_π ξ₁ ζ₀'
    have hRHS : χ₂.toHom ζ₀.1 = ξ_res g₀_res := by
      rw [mkDepthOneChar_apply_teich E πE hord_πE hψE β hord_β z_π ξ₂ ζ₀]
      change ξ_res (teichResEquiv E ((teichResEquiv E).symm g₀_res)) = ξ_res g₀_res
      rw [(teichResEquiv E).apply_symm_apply]
    exact hg₀_ne (hRHS.symm.trans (hev.symm.trans hLHS))
  -- Step 6: Agreement on `Fˣ`, on `β`, and on `1 + 𝒫_E^1`
  have hF_agree : ∀ uF : Fˣ,
      χ₁.toHom (Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom uF) =
        χ₂.toHom (Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom uF) := by
    intro uF
    let uL : Lˣ := Units.map (IntermediateField.inclusion hFL).toRingHom.toMonoidHom uF
    have hcomp : Units.map (IntermediateField.inclusion hFE).toRingHom.toMonoidHom uF =
        Units.map (IntermediateField.inclusion hLE).toRingHom.toMonoidHom uL := rfl
    rw [hcomp, hL_eval₁ uL, hL_eval₂ uL]
  have hβ_agree : χ₁.toHom β = χ₂.toHom β := by
    have hβ_split : β = πE ^ (-1 : ℤ) * (u.1 : Eˣ) * ((1 : proPUnits E).1 : Eˣ) := by
      dsimp [β]; rw [zpow_neg_one, mul_one, mul_comm]
    rw [hβ_split,
      mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ₁ (-1) u 1,
      mkDepthOneChar_apply_split E πE hord_πE hψE β hord_β z_π ξ₂ (-1) u 1,
      hξ₂_u]
    rfl
  have hproP_agree : ∀ w : Eˣ, (w : E) - 1 ∈ idealPow E ((((1 + 1) / 2 : ℕ) : ℤ)) →
      χ₁.toHom w = χ₂.toHom w := by
    intro w hw
    have hw1 : w ∈ proPUnits E := (mem_idealPow_one_iff E).mp (by simpa using hw)
    rw [show w = (⟨w, hw1⟩ : proPUnits E).1 from rfl,
      mkDepthOneChar_apply_proP E πE hord_πE hψE β hord_β z_π ξ₁ ⟨w, hw1⟩,
      mkDepthOneChar_apply_proP E πE hord_πE hψE β hord_β z_π ξ₂ ⟨w, hw1⟩]
  -- Step 7: Twist-level `N - 1` `γ`-equivalence
  have hγ_eq : ∀ (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K] (hFK : F ≤ K),
      1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) →
      (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ N - 1 →
      ∀ (η : SmoothChar K) (s : ℂ),
        twistedGammaFactor hFE χ₁ hFK η ψF s =
          twistedGammaFactor hFE χ₂ hFK η ψF s :=
    fun K _ hFK hr1 hr_le η s =>
      middle_gamma_eq_below_N hp2 hpN hFE heFE hψF hord_β hrep₁ hrep₂
        hF_agree hβ_agree hproP_agree K hFK hr1 hr_le η s
  -- Step 8: Twist-level `N` separation on `Q = (L / F, η_L)` (`α_L = π_L⁻¹`)
  let αL : Lˣ := πL⁻¹
  have hord_αL : ordInt L αL = -1 := by
    dsimp [αL]; rw [ordInt_inv, hord_πL]
  let ηL : SmoothChar L := mkDepthOneChar L πL hord_πL hψL αL hord_αL 1 1
  have hrep_ηL : RepresentsAtIntDepth L (traceAddChar hFL ψF) ηL 1 αL :=
    representsAtIntDepth_mkDepthOneChar L πL hord_πL hψL αL hord_αL 1 1
  have hQ_unram : ∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hML : M ≤ L, ∀ θ₀ : proPUnits M →* ℂˣ,
      (∀ v : proPUnits L,
        ηL.toHom v.1 = θ₀ ⟨normUnitsHom hML v.1, norm_map_mem_proPUnits hML v.2⟩) →
      ramIdxRel hML = 1 := by
    intro M _ hFM hML θ₀ hfac
    have hndvd_ML : ¬ p ∣ (let _ := inclusionAlgebra hML; Module.finrank M L) := by
      have hef_ML := ramIdxRel_mul_resDegRel hML
      dsimp only at hef_ML ⊢
      rw [← hef_ML]
      have hdvd_e : ramIdxRel hML ∣ N :=
        ⟨ramIdxRel hFM, by
          have h := ramIdxRel_mul_ramIdxRel hFM hML
          rw [show hFM.trans hML = hFL from rfl, heFL] at h
          exact h.symm⟩
      have hfML1 : resDegRel hML = 1 := by
        have hmul := resDegRel_mul_resDegRel hFM hML
        rw [show hFM.trans hML = hFL from rfl, hfFL] at hmul
        exact Nat.eq_one_of_mul_eq_one_left hmul
      rw [hfML1, mul_one]
      exact fun hd => hndvd_N (hd.trans hdvd_e)
    exact unram_of_proP_norm_of_depth_one hψL hrep_ηL M hML hndvd_ML θ₀ hfac
  have hQ_not_norm : ∀ (M : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] M],
      F ≤ M → ∀ hML : M ≤ L, M ≠ L → ∀ θ : SmoothChar M, ηL ≠ θ.normPullback hML := by
    intro M _ hFM hML hML_ne θ hη_eq
    let θ₀ : proPUnits M →* ℂˣ := θ.toHom.comp (proPUnits M).subtype
    have heML : ramIdxRel hML = 1 :=
      hQ_unram M hFM hML θ₀ fun v => by rw [hη_eq]; rfl
    have hfML : resDegRel hML = 1 := by
      have hmul := resDegRel_mul_resDegRel hFM hML
      rw [show hFM.trans hML = hFL from rfl, hfFL] at hmul
      exact Nat.eq_one_of_mul_eq_one_left hmul
    apply hML_ne
    apply sub_eq_of_finrank_eq_one hML
    have hef := ramIdxRel_mul_resDegRel hML
    dsimp only at hef ⊢
    rw [heML, hfML, mul_one] at hef
    exact hef.symm
  let Q : AdmissiblePair F N :=
    { E := L
      hFE := hFL
      htame := htameL
      hdeg := hdegFL
      χ := ηL
      not_norm_proper := hQ_not_norm
      unram_of_proP_norm := hQ_unram }
  have hQ_sep : ∀ s : ℂ,
      twistedGammaFactor P₁.hFE P₁.χ Q.hFE Q.χ ψF s ≠
        twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s :=
    fun s => middle_gamma_sep_at_N hN1 hk_odd hp2 hpN hFL hFE heFL heFE hdegFL
      hψF hψE πL hord_πL hϖ_pow hL_gen ε u_res hε_res hnsq u hu_sq hu_res_not_F
      πE hord_πE hπE_pow z_π ξ_res hξ_ker hrep_ηL s
  exact ⟨P₁, P₂, rfl, heFE, hfFE, ⟨β, hrep₁⟩, ⟨β, hrep₂⟩, hsd₁, hsd₂, hnot_conj,
    hF_agree, hγ_eq, ⟨Q, heFL, hfFL, ⟨αL, hrep_ηL⟩, hQ_sep⟩⟩

end TruthMines.Results.SelfDualConverseSharpness
