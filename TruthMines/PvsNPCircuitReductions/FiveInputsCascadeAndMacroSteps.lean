import TruthMines.PvsNPCircuitReductions.FiveInputsSpecializationAccounting
import TruthMines.PvsNPCircuitReductions.ParameterSpaceGateElimination

/-!
# Submodular Born-`U₀` Batch Credit, Gate Cascades, and Both-Active Multi-Pair Unrolls

Establishes the batch cashing, gate-cascade, clean-reduced normal form, and multi-pair unroll
machinery for our `5n + 7 u₀ + 5 ≤ |C| + 12 d` general `B₂` circuit lower bound:

1. **Submodularity of Column-Restricted Equation Rank & One-Shot Batch Born-`U₀` Credit
   (`rkOn_submodular`, `born_u0_batch_credit`, `cheapSpanIndep_union_unpaired_sdiff`)**:
   proves `rkOn (U ∪ B) + rkOn R₀ ≤ rkOn U + rkOn (R₀ ∪ B)` for `R₀ ⊆ U` by direct submodule
   inclusion `(eqRowSpace.map (projOn (U ∪ B))) ⊓ ker (projOn U) ≤
   (eqRowSpace.map (projOn (R₀ ∪ B))) ⊓ ker (projOn R₀)`, and deduces one-shot batch credit
   `Ψ(S', R₀ ∪ B) - |G(S')| + |B| ≤ Ψ(S, R₀) - |G(S)|` for any newly born `B ⊆ U₀(S') \ U₀(S)`,
   together with automatic `CheapSpanIndep (R₀ ∪ B)` via upper-triangular block independence when
   `B ⊆ unpairedParams(S') ∩ U₀(S')` is disjoint from an old coordinate subset `C_old`.
2. **Constant-Input & Annihilated-Gate Finset Cascades
   (`deleteConstInputGate_raw`, `deleteConstGates_exists`,
   `deleteAnnihilatedAndConstGates_exists`)**:
   inductively eliminates arbitrary `Finset` families `K ⊆ S.gateVars` of `none`-pin gates (and
   two-level cascades `insert g₀ (K ∪ S.gateChildren g₀)` from a semantically constant gate `g₀`)
   while preserving `(params, pairedVars, partner, auxVars, eqRowSpace)` and zero gate-out-degree.
3. **Clean-Reduced Normal Form (`IsPsiCleanReduced`) & Both-Active Multi-Pair Unrolls
   (`bothActiveSpecList_exists`, `bothActiveMultiUnroll_psi_step`)**:
   characterizes `Ψ`-clean-reduced circuits and establishes exact `+2 |B| + 3 (Q - |B|) - |K|`
   accounting across arbitrary `Q`-pair combinations of `fixPairedZero` and `fixPairedComplement`
   on `bothActivePairedVars`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwoCascade : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Submodularity of `rkOn`, Batch Born-`U₀` Credit & Block Independence -/

/-- Monotonicity of column-restricted equation rank in the column set `C`. -/
lemma rkOn_mono {n : ℕ} (S : FairSemiCircuit n) {C₁ C₂ : Finset ℕ} (hsub : C₁ ⊆ C₂) :
    S.rkOn C₁ ≤ S.rkOn C₂ := by
  unfold rkOn
  have hmap : S.eqRowSpace.map (projOn C₁) =
      (S.eqRowSpace.map (projOn C₂)).map (projOn C₁) := by
    rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr hsub]
  have hfd : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn C₂)) :=
    finiteDimensional_of_le_range_projOn C₂ _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  rw [hmap]
  exact Submodule.finrank_map_le (projOn C₁) (S.eqRowSpace.map (projOn C₂))

/-- **Submodularity of `rkOn` (`R₀ ⊆ U`)**:
adjoining a column batch `B` increases equation rank at least as much over `R₀` as over `U ⊇ R₀`,
i.e., `S.rkOn (U ∪ B) + S.rkOn R₀ ≤ S.rkOn U + S.rkOn (R₀ ∪ B)`. -/
theorem rkOn_submodular {n : ℕ} (S : FairSemiCircuit n) {R₀ U : Finset ℕ}
    (hRU : R₀ ⊆ U) (B : Finset ℕ) :
    S.rkOn (U ∪ B) + S.rkOn R₀ ≤ S.rkOn U + S.rkOn (R₀ ∪ B) := by
  let W₁ : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := S.eqRowSpace.map (projOn (U ∪ B))
  let W₂ : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := S.eqRowSpace.map (projOn (R₀ ∪ B))
  have hW₁_fd : Module.Finite (ZMod 2) W₁ :=
    finiteDimensional_of_le_range_projOn (U ∪ B) W₁ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hW₂_fd : Module.Finite (ZMod 2) W₂ :=
    finiteDimensional_of_le_range_projOn (R₀ ∪ B) W₂ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hrn₁ := finrank_map_add_finrank_inf_ker W₁ (projOn U)
  have hrn₂ := finrank_map_add_finrank_inf_ker W₂ (projOn R₀)
  have hmap₁ : W₁.map (projOn U) = S.eqRowSpace.map (projOn U) := by
    dsimp [W₁]
    rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr Finset.subset_union_left]
  have hmap₂ : W₂.map (projOn R₀) = S.eqRowSpace.map (projOn R₀) := by
    dsimp [W₂]
    rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr Finset.subset_union_left]
  have hker_sub : W₁ ⊓ LinearMap.ker (projOn U) ≤ W₂ ⊓ LinearMap.ker (projOn R₀) := by
    rintro y ⟨⟨v, hv_eq, rfl⟩, hy_kerU⟩
    have hproj_eq : projOn (R₀ ∪ B) v = projOn (U ∪ B) v := by
      ext q
      rw [projOn_apply, projOn_apply]
      by_cases hqU : q ∈ U
      · have h0 := (mem_ker_projOn_iff U _).mp hy_kerU q hqU
        rw [projOn_apply] at h0
        simp only [Finset.mem_union_left B hqU, ↓reduceIte] at h0 ⊢
        by_cases hqRB : q ∈ R₀ ∪ B <;> simp [hqRB, h0]
      · have hqR₀ : q ∉ R₀ := fun h => hqU (hRU h)
        by_cases hqB : q ∈ B <;> simp [hqU, hqR₀, hqB]
    exact ⟨⟨v, hv_eq, hproj_eq⟩, ker_projOn_antitone hRU hy_kerU⟩
  have hker₂_fd : Module.Finite (ZMod 2) ↥(W₂ ⊓ LinearMap.ker (projOn R₀)) :=
    finiteDimensional_of_le_range_projOn (R₀ ∪ B) _
      (by rintro _ ⟨⟨v, _, rfl⟩, _⟩; exact ⟨v, rfl⟩)
  have hker_le := Submodule.finrank_mono hker_sub
  rw [hmap₁] at hrn₁
  rw [hmap₂] at hrn₂
  unfold rkOn
  dsimp [W₁, W₂] at hrn₁ hrn₂ hker_le
  omega

/-- **One-Shot Batch Born-`U₀` Credit Master Theorem**:
whenever `S → S'` preserves `(params, pairedVars, partner on pairedVars, auxVars)`, shrinks or
preserves `eqRowSpace`, and preserves zero gate-out-degree on `baseVars`, every newly born subset
`B ⊆ S'.u0Vars \ S.u0Vars` paired with `R₀ ⊆ S.u0Vars` yields a batch credit of at least `|B|`
(splitting cleanly via rank submodularity into `ΔkFree ≥ |B| - ρ` worth `-7` each and `ΔeLive ≤ -ρ`
worth `-1` each):
`Ψ(S', R₀ ∪ B) - |G(S')| + |B| + 6 * (S'.kFree - S.kFree) ≤ Ψ(S, R₀) - |G(S)|`. -/
theorem born_u0_batch_credit {n : ℕ}
    (S S' : FairSemiCircuit n) (R₀ B : Finset ℕ)
    (hparams : S'.params = S.params)
    (hpaired : S'.pairedVars = S.pairedVars)
    (hpartner : ∀ p ∈ S.pairedVars, S'.partner p = S.partner p)
    (haux : S'.auxVars = S.auxVars)
    (heq_le : S'.eqRowSpace ≤ S.eqRowSpace)
    (hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0)
    (hR₀_u0 : R₀ ⊆ S.u0Vars)
    (hB_born : B ⊆ S'.u0Vars \ S.u0Vars) :
    S.u0Vars ⊆ S'.u0Vars ∧
    S.cheapCoords ⊆ S'.cheapCoords ∧
    S.kFree ≤ S'.kFree ∧
    S.qHomFree ≤ S'.qHomFree ∧
    S.kFree + B.card ≤ S'.kFree + (S'.rkOn (R₀ ∪ B) - S'.rkOn R₀) ∧
    S'.eLive (R₀ ∪ B) + (S'.rkOn (R₀ ∪ B) - S'.rkOn R₀) ≤ S.eLive R₀ ∧
    S'.psiPotential (R₀ ∪ B) - (S'.gateVars.card : ℤ) + (B.card : ℤ) +
      6 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
      S.psiPotential R₀ - (S.gateVars.card : ℤ) ∧
    S'.psiPotential (R₀ ∪ B) - (S'.gateVars.card : ℤ) + (B.card : ℤ) ≤
      S.psiPotential R₀ - (S.gateVars.card : ℤ) := by
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R₀
    hparams hpaired hpartner haux heq_le hdeg0
  rcases hm with ⟨hu0_sub, hcheap_sub, _, hkfree_le, hqhf_le, _, _⟩
  have hbase : S'.baseVars = S.baseVars := by unfold baseVars; rw [hparams, haux]
  have hB_u0' : B ⊆ S'.u0Vars := Finset.Subset.trans hB_born Finset.sdiff_subset
  have hdisj_u0_B : Disjoint S.u0Vars B := by
    rw [Finset.disjoint_left]
    intro x hxU hxB
    exact (Finset.mem_sdiff.mp (hB_born hxB)).2 hxU
  have hUB_sub : S.u0Vars ∪ B ⊆ S'.u0Vars := Finset.union_subset hu0_sub hB_u0'
  have hcard_UB : (S.u0Vars ∪ B).card = S.u0Vars.card + B.card :=
    Finset.card_union_of_disjoint hdisj_u0_B
  have hcard_u0' :
      (S'.u0Vars \ (S.u0Vars ∪ B)).card + (S.u0Vars ∪ B).card = S'.u0Vars.card :=
    Finset.card_sdiff_add_card_eq_card hUB_sub
  have hrk_mono_RB : S'.rkOn R₀ ≤ S'.rkOn (R₀ ∪ B) :=
    S'.rkOn_mono Finset.subset_union_left
  have hrk_RB_le : S'.rkOn (R₀ ∪ B) ≤ B.card + S'.rkOn R₀ := by
    have h1 := S'.rkOn_union_le R₀ B
    have h2 : (B \ R₀).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hrk0'_le :
      S'.rk0 + S'.rkOn R₀ ≤
        (S'.u0Vars \ (S.u0Vars ∪ B)).card + S.rk0 + S'.rkOn (R₀ ∪ B) := by
    have hunion : (S.u0Vars ∪ B) ∪ S'.u0Vars = S'.u0Vars :=
      Finset.union_eq_right.mpr hUB_sub
    have h1 := S'.rkOn_union_le (S.u0Vars ∪ B) S'.u0Vars
    rw [hunion] at h1
    have h2 := S'.rkOn_submodular hR₀_u0 B
    have h3 : S'.rkOn S.u0Vars ≤ S.rk0 := by
      unfold rk0 rkOn
      have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0Vars)) :=
        finiteDimensional_of_le_range_projOn S.u0Vars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
      exact Submodule.finrank_mono (Submodule.map_mono heq_le)
    unfold rk0 at h3 ⊢
    omega
  have hkfree_batch :
      S.kFree + B.card ≤ S'.kFree + (S'.rkOn (R₀ ∪ B) - S'.rkOn R₀) := by
    have hrk0_b := S.rk0_le_card_u0Vars
    have hrk0'_b := S'.rk0_le_card_u0Vars
    unfold kFree at *
    omega
  have hRB_u0' : R₀ ∪ B ⊆ S'.u0Vars :=
    Finset.union_subset (Finset.Subset.trans hR₀_u0 hu0_sub) hB_u0'
  have hdisj_RB_live' : Disjoint (R₀ ∪ B) S'.liveVars :=
    Disjoint.mono_left hRB_u0' S'.disjoint_u0Vars_liveVars
  have helive_id' := S'.eLive_add_rkOn_eq (R₀ ∪ B) hdisj_RB_live'
  have hcol_sub : S'.liveVars ∪ (R₀ ∪ B) ⊆ S.liveVars ∪ R₀ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxL' | hxRB
    · rcases Finset.mem_sdiff.mp hxL' with ⟨hxb', hx_nu0'⟩
      exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hbase ▸ hxb', fun hu0 => hx_nu0' (hu0_sub hu0)⟩)
    · rcases Finset.mem_union.mp hxRB with hxR₀ | hxB
      · exact Finset.mem_union_right _ hxR₀
      · rcases Finset.mem_sdiff.mp (hB_born hxB) with ⟨hxu0', hx_nu0⟩
        exact Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hbase ▸ S'.u0Vars_subset_baseVars hxu0', hx_nu0⟩)
  have hrk_col_le : S'.rkOn (S'.liveVars ∪ (R₀ ∪ B)) ≤ S'.rkOn (S.liveVars ∪ R₀) :=
    S'.rkOn_mono hcol_sub
  have hrk_old_live : S'.rkOn (S.liveVars ∪ R₀) ≤ S.eLive R₀ + S'.rkOn R₀ := by
    let U : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := S'.eqRowSpace.map (projOn (S.liveVars ∪ R₀))
    have hU_fd : Module.Finite (ZMod 2) U :=
      finiteDimensional_of_le_range_projOn (S.liveVars ∪ R₀) U
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker U (projOn R₀)
    have hmap_R₀ : U.map (projOn R₀) = S'.eqRowSpace.map (projOn R₀) := by
      dsimp [U]
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr Finset.subset_union_right]
    have hker_le_quot : U ⊓ LinearMap.ker (projOn R₀) ≤ S.quotLiveSpace R₀ := by
      rintro y ⟨⟨v, hv_eq', rfl⟩, hy_ker⟩
      have hv_kerR₀ : v ∈ LinearMap.ker (projOn R₀) := by
        rw [mem_ker_projOn_iff]
        intro q hqR₀
        have h0 := (mem_ker_projOn_iff R₀ _).mp hy_ker q hqR₀
        rw [projOn_apply] at h0
        simpa [Finset.mem_union_right S.liveVars hqR₀] using h0
      have hproj_eq : projOn S.liveVars v = projOn (S.liveVars ∪ R₀) v := by
        ext q
        rw [projOn_apply, projOn_apply]
        by_cases hqL : q ∈ S.liveVars
        · simp [hqL]
        · by_cases hqR₀ : q ∈ R₀
          · simp [hqL, hqR₀, (mem_ker_projOn_iff R₀ v).mp hv_kerR₀ q hqR₀]
          · simp [hqL, hqR₀]
      exact ⟨v, ⟨heq_le hv_eq', hv_kerR₀⟩, hproj_eq⟩
    have hquot_fd : Module.Finite (ZMod 2) (S.quotLiveSpace R₀) :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hker_dim := Submodule.finrank_mono hker_le_quot
    rw [hmap_R₀] at hrn
    unfold rkOn eLive
    dsimp [U] at hrn hker_dim
    omega
  have helive_batch :
      S'.eLive (R₀ ∪ B) + (S'.rkOn (R₀ ∪ B) - S'.rkOn R₀) ≤ S.eLive R₀ := by
    omega
  have hhalf_eq : S'.halfPairs = S.halfPairs := by
    ext p
    simp only [halfPairs, Finset.mem_filter, hpaired]
    constructor
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp] at hlt; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp]; exact ⟨hp, hlt⟩
  have hnumPairs_eq : S'.numPairs = S.numPairs := by unfold numPairs; rw [hhalf_eq]
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := by
    unfold unpairedParams; rw [hparams, hpaired]
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨hu0_sub, hcheap_sub, hkfree_le, hqhf_le, hkfree_batch, helive_batch, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold psiPotential
    omega

/-- **Upper-Triangular Block `CheapSpanIndep` Extension**:
if `R₀ ⊆ S.u0Vars` has `𝔽₂`-linearly independent impulses on an old coordinate subset
`C_old ⊆ S.cheapCoords`, and `B ⊆ S.unpairedParams ∩ S.u0Vars` is disjoint from `C_old`, then
`R₀ ∪ B` satisfies `S.CheapSpanIndep (R₀ ∪ B)` unconditionally. -/
theorem cheapSpanIndep_union_unpaired_sdiff {n : ℕ} (S : FairSemiCircuit n)
    (C_old R₀ B : Finset ℕ)
    (hC_sub : C_old ⊆ S.cheapCoords)
    (hR₀_u0 : R₀ ⊆ S.u0Vars)
    (hli_old : LinearIndependent (ZMod 2) (fun x : R₀ => projOn C_old (S.wireImpulse x.1)))
    (hB_unp : B ⊆ S.unpairedParams)
    (hB_u0 : B ⊆ S.u0Vars)
    (hB_disj : Disjoint B C_old) :
    S.CheapSpanIndep (R₀ ∪ B) := by
  classical
  have hB_param : ∀ b ∈ B, b ∈ S.params := fun b hb => (Finset.mem_sdiff.mp (hB_unp hb)).1
  have hB_cheap : ∀ b ∈ B, b ∈ S.cheapCoords := fun b hb =>
    S.unpairedParams_subset_cheapCoords (hB_unp hb)
  have hB_imp : ∀ b ∈ B, S.wireImpulse b = Finsupp.single b (1 : ZMod 2) := by
    intro b hb
    unfold wireImpulse
    simp [hB_param b hb]
  have hdisj_RB : Disjoint R₀ B := by
    rw [Finset.disjoint_left]
    intro w hwR hwB
    have hzero : projOn C_old (S.wireImpulse w) = 0 := by
      rw [hB_imp w hwB]
      ext q
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hqC : q ∈ C_old
      · have hqw : q ≠ w := fun h => Finset.disjoint_left.mp hB_disj hwB (h ▸ hqC)
        simp [hqC, Finsupp.single_eq_of_ne hqw]
      · simp [hqC]
    exact LinearIndependent.ne_zero (⟨w, hwR⟩ : R₀) hli_old hzero
  refine ⟨Finset.union_subset hR₀_u0 hB_u0, ?_⟩
  rw [linearIndependent_finset_iff (fun z => projOn S.cheapCoords (S.wireImpulse z))]
  intro c hsum
  rw [Finset.sum_union hdisj_RB] at hsum
  have hproj_old : projOn C_old
      ((∑ z ∈ R₀, c z • projOn S.cheapCoords (S.wireImpulse z)) +
       (∑ b ∈ B, c b • projOn S.cheapCoords (S.wireImpulse b))) = 0 := by
    rw [hsum, map_zero]
  rw [map_add, map_sum, map_sum] at hproj_old
  have hB_old_zero :
      (∑ b ∈ B, projOn C_old (c b • projOn S.cheapCoords (S.wireImpulse b))) = 0 := by
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [map_smul, hB_imp b hb]
    have h0 : projOn C_old (projOn S.cheapCoords (Finsupp.single b (1 : ZMod 2))) = 0 := by
      ext q
      rw [projOn_apply, projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hqC : q ∈ C_old
      · have hqb : q ≠ b := fun h => Finset.disjoint_left.mp hB_disj hb (h ▸ hqC)
        simp [hqC, hC_sub hqC, Finsupp.single_eq_of_ne hqb]
      · simp [hqC]
    rw [h0, smul_zero]
  rw [hB_old_zero, add_zero] at hproj_old
  have hR₀_old_eq :
      (∑ z ∈ R₀, projOn C_old (c z • projOn S.cheapCoords (S.wireImpulse z))) =
        ∑ z ∈ R₀, c z • projOn C_old (S.wireImpulse z) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul]
    congr 1
    change ((projOn C_old).comp (projOn S.cheapCoords)) (S.wireImpulse z) = _
    rw [projOn_comp, Finset.inter_eq_left.mpr hC_sub]
  rw [hR₀_old_eq] at hproj_old
  have hcR₀_zero : ∀ z ∈ R₀, c z = 0 :=
    (linearIndependent_finset_iff (fun z => projOn C_old (S.wireImpulse z))).mp
      hli_old c hproj_old
  have hR₀_sum_zero :
      (∑ z ∈ R₀, c z • projOn S.cheapCoords (S.wireImpulse z)) = 0 :=
    Finset.sum_eq_zero fun z hz => by rw [hcR₀_zero z hz, zero_smul]
  rw [hR₀_sum_zero, zero_add] at hsum
  intro z hz
  rcases Finset.mem_union.mp hz with hzR | hzB
  · exact hcR₀_zero z hzR
  · have hval : (∑ b ∈ B, c b • projOn S.cheapCoords (S.wireImpulse b)) z = 0 := by
      rw [hsum]; rfl
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single z] at hval
    · rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hB_imp z hzB, projOn_apply] at hval
      simpa [hB_cheap z hzB] using hval
    · intro b hb hbz
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hB_imp b hb, projOn_apply]
      simp [Finsupp.single_eq_of_ne hbz.symm]
    · intro hnot; exact (hnot hzB).elim

/-! ## Section B: Constant-Input & Pure-Constant Finset Gate Cascades -/

/-- Structural single-step wrapper for deleting a `none`-pin gate `gElim ∈ S.gateVars` via
`deleteSingleInputGate`, exposing base/equation invariance, `none`-pin preservation, and
zero-`gateOutDeg` preservation for multi-gate `Finset` cascades. -/
lemma deleteConstInputGate_raw {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {gElim : ℕ} (hg : gElim ∈ S.gateVars)
    (hconst_in : (S.gates gElim).left = none ∨ (S.gates gElim).right = none) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.params = S.params ∧
      S'.pairedVars = S.pairedVars ∧
      S'.partner = S.partner ∧
      S'.auxVars = S.auxVars ∧
      S'.eqRowSpace = S.eqRowSpace ∧
      S'.gateVars = S.gateVars.erase gElim ∧
      (∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0) ∧
      (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
        ((S'.gates g).left = none ∨ (S'.gates g).right = none)) ∧
      S'.fullMeasure < S.fullMeasure ∧
      (∀ R : Finset ℕ, S.CheapSpanIndep R →
        S'.CheapSpanIndep R ∧ S'.psiPotential R + 1 ≤ S.psiPotential R) := by
  let op := (S.gates gElim).op
  have hex :
      ∃ (target : Option ℕ)
        (htarget : target = none ∨ target = (S.gates gElim).left ∨ target = (S.gates gElim).right)
        (offset : ZMod 2),
        ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
          S.evalVar u gElim = S.evalOpt u target + offset := by
    rcases hconst_in with hl_none | hr_none
    · rcases zmod_two_eq_zero_or_one (anfRight op) with hr0 | hr1
      · refine ⟨none, Or.inl rfl, anfConst op, fun u _ => ?_⟩
        rw [S.evalVar_gate u hg, hl_none, binaryOp_anf_eq (S.gates gElim).op]
        dsimp only [op] at hr0 ⊢; dsimp only [evalOpt]; rw [hr0]; ring
      · refine ⟨(S.gates gElim).right, Or.inr (Or.inr rfl), anfConst op, fun u _ => ?_⟩
        rw [S.evalVar_gate u hg, hl_none, binaryOp_anf_eq (S.gates gElim).op]
        dsimp only [op] at hr1 ⊢; dsimp only [evalOpt]; rw [hr1]; ring
    · rcases zmod_two_eq_zero_or_one (anfLeft op) with hl0 | hl1
      · refine ⟨none, Or.inl rfl, anfConst op, fun u _ => ?_⟩
        rw [S.evalVar_gate u hg, hr_none, binaryOp_anf_eq (S.gates gElim).op]
        dsimp only [op] at hl0 ⊢; dsimp only [evalOpt]; rw [hl0]; ring
      · refine ⟨(S.gates gElim).left, Or.inr (Or.inl rfl), anfConst op, fun u _ => ?_⟩
        rw [S.evalVar_gate u hg, hr_none, binaryOp_anf_eq (S.gates gElim).op]
        dsimp only [op] at hl1 ⊢; dsimp only [evalOpt]; rw [hl1]; ring
  rcases hex with ⟨target, htarget, offset, hsem⟩
  let S' := S.deleteSingleInputGate gElim hg target htarget offset
  have hspec := S.deleteSingleInputGate_spec hcomp gElim hg target htarget offset hsem
  have htarget_ne : ∀ v : ℕ, S.gateOutDeg v = 0 → target ≠ some v := by
    intro v h0 ht_eq
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, _⟩
    rcases htarget with rfl | hleft | hright
    · simp at ht_eq
    · have hmem : gElim ∈ S.gateChildren v :=
        Finset.mem_filter.mpr ⟨hg, Or.inl (hleft.symm.trans ht_eq)⟩
      rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : gElim ∈ S.gateChildren v :=
        Finset.mem_filter.mpr ⟨hg, Or.inr (hright.symm.trans ht_eq)⟩
      rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    have ht_ne : target ≠ some v := htarget_ne v h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, ?_⟩
    · ext g
      simp only [S', deleteSingleInputGate, gateChildren, rerouteSemiGate, Finset.mem_filter,
        Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hge hlr
      rcases hlr with hl | hr
      · by_cases heq : (S.gates g).left = some gElim
        · simp only [heq, ↓reduceIte] at hl; exact ht_ne hl
        · simp only [heq, ↓reduceIte] at hl
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inl hl⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · by_cases heq : (S.gates g).right = some gElim
        · simp only [heq, ↓reduceIte] at hr; exact ht_ne hr
        · simp only [heq, ↓reduceIte] at hr
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inr hr⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · dsimp [S', deleteSingleInputGate, rerouteSemiOutput]
      by_cases heq : S.output.wire = some gElim
      · simp [heq, ht_ne]
      · simp [heq, hout0]
  have hmeas : S'.fullMeasure < S.fullMeasure := by
    unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hsm : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega
  refine ⟨S', hspec.1, rfl, rfl, rfl, rfl, rfl, rfl, hdeg0,
    fun g hconst => rerouteSemiGate_preserves_const_any hconst, hmeas, ?_⟩
  intro R hspan
  have hstep := S.deleteSingleInputGate_psi_step R hcomp hspan gElim hg target htarget offset hsem
  exact ⟨hstep.2.1, hstep.2.2.1⟩

/-- **Multi-Gate Constant-Input `Finset` Cascade (`deleteConstGates_exists`)**:
deletes an arbitrary subset `K ⊆ S.gateVars` of `none`-pin gates while preserving
`(params, pairedVars, partner, auxVars, eqRowSpace, wireImpulse on baseVars)` and zero
gate-out-degree. -/
theorem deleteConstGates_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (K : Finset ℕ) (hK_sub : K ⊆ S.gateVars)
    (hK_const : ∀ g ∈ K, (S.gates g).left = none ∨ (S.gates g).right = none) :
    ∃ S'' : FairSemiCircuit n,
      S''.ComputesOnPairs f ∧
      S''.params = S.params ∧
      S''.pairedVars = S.pairedVars ∧
      S''.partner = S.partner ∧
      S''.auxVars = S.auxVars ∧
      S''.eqRowSpace = S.eqRowSpace ∧
      (∀ w ∈ S.baseVars, S''.wireImpulse w = S.wireImpulse w) ∧
      S''.gateVars = S.gateVars \ K ∧
      S''.gateVars.card + K.card = S.gateVars.card ∧
      (∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S''.gateOutDeg v = 0) ∧
      (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
        ((S''.gates g).left = none ∨ (S''.gates g).right = none)) ∧
      S''.fullMeasure ≤ S.fullMeasure ∧
      (K.Nonempty → S''.fullMeasure < S.fullMeasure) := by
  classical
  induction K using Finset.induction_on generalizing S with
  | empty =>
      refine ⟨S, hcomp, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, by simp, by simp,
        fun _ _ h0 => h0, fun _ hc => hc, le_rfl, fun hne => (Finset.not_nonempty_empty hne).elim⟩
  | @insert g₀ K₀ hg₀_not ih =>
      have hg₀_mem : g₀ ∈ S.gateVars := hK_sub (Finset.mem_insert_self g₀ K₀)
      have hg₀_const : (S.gates g₀).left = none ∨ (S.gates g₀).right = none :=
        hK_const g₀ (Finset.mem_insert_self g₀ K₀)
      rcases S.deleteConstInputGate_raw hcomp hg₀_mem hg₀_const with
        ⟨S₁, hcomp₁, hpar₁, hpv₁, hpart₁, haux₁, heq₁, hgv₁, hdeg₁, hpres₁, hmeas₁, _⟩
      have hbase₁ : S₁.baseVars = S.baseVars := by unfold baseVars; rw [hpar₁, haux₁]
      have hK₀_sub : K₀ ⊆ S₁.gateVars := by
        rw [hgv₁]
        intro g hg
        exact Finset.mem_erase.mpr ⟨fun h => hg₀_not (h ▸ hg),
          hK_sub (Finset.mem_insert_of_mem hg)⟩
      have hK₀_const : ∀ g ∈ K₀, (S₁.gates g).left = none ∨ (S₁.gates g).right = none :=
        fun g hg => hpres₁ g (hK_const g (Finset.mem_insert_of_mem hg))
      rcases ih S₁ hcomp₁ hK₀_sub hK₀_const with
        ⟨S'', hcomp₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, hgv₂, _, hdeg₂, hpres₂, hmeas_le₂, _⟩
      have hgv_eq : S''.gateVars = S.gateVars \ insert g₀ K₀ := by
        rw [hgv₂, hgv₁]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      have hcard_eq : S''.gateVars.card + (insert g₀ K₀).card = S.gateVars.card := by
        rw [hgv_eq]
        exact Finset.card_sdiff_add_card_eq_card hK_sub
      have heq_all : S''.eqRowSpace = S.eqRowSpace := heq₂.trans heq₁
      have hpar_all : S''.params = S.params := hpar₂.trans hpar₁
      have haux_all : S''.auxVars = S.auxVars := haux₂.trans haux₁
      have himp_all : ∀ w ∈ S.baseVars, S''.wireImpulse w = S.wireImpulse w :=
        wireImpulse_eq_of_eqRowSpace_mono S S'' hpar_all
          (by rw [haux_all]) (fun _ h1 h2 => (h2 (haux_all ▸ h1)).elim) (by rw [heq_all])
      refine ⟨S'', hcomp₂, hpar_all, hpv₂.trans hpv₁, hpart₂.trans hpart₁, haux_all, heq_all,
        himp_all, hgv_eq, hcard_eq,
        fun v hv h0 => hdeg₂ v (hbase₁ ▸ hv) (hdeg₁ v hv h0),
        fun g hc => hpres₂ g (hpres₁ g hc),
        le_of_lt (lt_of_le_of_lt hmeas_le₂ hmeas₁),
        fun _ => lt_of_le_of_lt hmeas_le₂ hmeas₁⟩

/-- Single pure-constant gate deletion with `target = none`: preserves `evalVar` on all remaining
gates on `Z(P)`, turns every `gCh ∈ S.gateChildren gElim` into a `none`-pin gate, and shrinks
`gateChildren z` inside `(S.gateChildren z).erase gElim` for every wire `z`. -/
lemma deletePureConstGate_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {gElim : ℕ} (hg : gElim ∈ S.gateVars) (γ : ZMod 2)
    (hconst_val : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u gElim = γ) :
    let S' := S.deleteSingleInputGate gElim hg none (Or.inl rfl) γ
    S'.ComputesOnPairs f ∧
    S'.params = S.params ∧
    S'.pairedVars = S.pairedVars ∧
    S'.partner = S.partner ∧
    S'.auxVars = S.auxVars ∧
    S'.eqRowSpace = S.eqRowSpace ∧
    S'.gateVars = S.gateVars.erase gElim ∧
    (∀ z, S'.gateChildren z ⊆ (S.gateChildren z).erase gElim) ∧
    (∀ v, S.output.wire ≠ some v → S'.output.wire ≠ some v) ∧
    (∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0) ∧
    (∀ g ∈ S.gateChildren gElim, (S'.gates g).left = none ∨ (S'.gates g).right = none) ∧
    (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
      ((S'.gates g).left = none ∨ (S'.gates g).right = none)) ∧
    (∀ z ∈ S'.gateVars, ∀ u : ℕ → ZMod 2, S'.inPairZeroSet u → S'.evalVar u z = S.evalVar u z) ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u gElim = S.evalOpt u none + γ := by
    intro u hu
    dsimp [evalOpt]
    rw [zero_add]
    exact hconst_val u hu
  have hspec := S.deleteSingleInputGate_spec hcomp gElim hg none (Or.inl rfl) γ hsem
  have hch_sub : ∀ z, S'.gateChildren z ⊆ (S.gateChildren z).erase gElim :=
    fun z => S.gateChildren_subset_deleteSingleInputGate_none hg γ z
  have hout_ne : ∀ v, S.output.wire ≠ some v → S'.output.wire ≠ some v := by
    intro v hne
    change (rerouteSemiOutput gElim none γ S.output).wire ≠ some v
    rw [rerouteSemiOutput_wire]
    by_cases hc : S.output.wire = some gElim <;> simp [hc, hne]
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout_ne v hout0⟩
    apply Finset.subset_empty.mp
    calc
      S'.gateChildren v ⊆ (S.gateChildren v).erase gElim := hch_sub v
      _ = ∅ := by rw [hch0]; simp
  have hch_const : ∀ g ∈ S.gateChildren gElim,
      (S'.gates g).left = none ∨ (S'.gates g).right = none := by
    intro g hg_ch
    exact rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hg_ch).2
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    symm
    exact S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2
  have hbase_eval : ∀ (u : ℕ → ZMod 2) (w : ℕ), w ∈ S.params ∪ S.auxVars →
      S'.evalVar u w = S.evalVar u w := by
    intro u w hwb
    rcases Finset.mem_union.mp hwb with hwp | hwa
    · rw [S'.evalVar_param u hwp, S.evalVar_param u hwp]
    · rw [S'.evalVar_aux u hwa, S.evalVar_aux u hwa, hsolve u]
  have hgate_eval :
      ∀ (u : ℕ → ZMod 2), S.inPairZeroSet u →
        ∀ (h z : ℕ), z ∈ S'.gateVars → S.topo z = h → S'.evalVar u z = S.evalVar u z := by
    intro u hzero h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro z hz' htopo
      have hz_old : z ∈ S.gateVars := (Finset.mem_erase.mp hz').2
      rw [S'.evalVar_gate u hz', S.evalVar_gate u hz_old]
      have hleg : ∀ (pin : Option ℕ),
          (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧
            (w ∈ S.gateVars → S.topo w < S.topo z)) →
          (if pin = some gElim then (0 : ZMod 2) + γ else S'.evalOpt u pin) =
            S.evalOpt u pin := by
        intro pin hvalid
        by_cases hpe : pin = some gElim
        · simp only [hpe, ↓reduceIte, zero_add]
          dsimp [evalOpt]
          exact (hconst_val u hzero).symm
        · simp only [hpe, ↓reduceIte]
          cases hp : pin with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hw_ne : w ≠ gElim := fun he => hpe (by simpa [he] using hp)
              rcases hvalid w hp with ⟨hmem, hlt⟩
              rcases Finset.mem_union.mp hmem with hwb | hwg
              · exact hbase_eval u w hwb
              · exact ih (S.topo w) (htopo ▸ hlt hwg) w (Finset.mem_erase.mpr ⟨hw_ne, hwg⟩) rfl
      have hl_val := hleg (S.gates z).left (S.gate_left_valid z hz_old)
      have hr_val := hleg (S.gates z).right (S.gate_right_valid z hz_old)
      change (S.gates z).op
        (if (S.gates z).left = some gElim then
          S'.evalOpt u (if (S.gates z).left = some gElim then none else (S.gates z).left) + γ
         else
          S'.evalOpt u (if (S.gates z).left = some gElim then none else (S.gates z).left))
        (if (S.gates z).right = some gElim then
          S'.evalOpt u (if (S.gates z).right = some gElim then none else (S.gates z).right) + γ
         else
          S'.evalOpt u (if (S.gates z).right = some gElim then none else (S.gates z).right)) = _
      have hl_s :
          (if (S.gates z).left = some gElim then
            S'.evalOpt u (if (S.gates z).left = some gElim then none else (S.gates z).left) + γ
           else
            S'.evalOpt u (if (S.gates z).left = some gElim then none else (S.gates z).left)) =
          (if (S.gates z).left = some gElim then (0 : ZMod 2) + γ
           else S'.evalOpt u (S.gates z).left) := by
        by_cases hc : (S.gates z).left = some gElim <;> simp [hc, evalOpt]
      have hr_s :
          (if (S.gates z).right = some gElim then
            S'.evalOpt u (if (S.gates z).right = some gElim then none else (S.gates z).right) + γ
           else
            S'.evalOpt u (if (S.gates z).right = some gElim then none else (S.gates z).right)) =
          (if (S.gates z).right = some gElim then (0 : ZMod 2) + γ
           else S'.evalOpt u (S.gates z).right) := by
        by_cases hc : (S.gates z).right = some gElim <;> simp [hc, evalOpt]
      rw [hl_s, hr_s, hl_val, hr_val]
  have hmeas : S'.fullMeasure < S.fullMeasure := by
    unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hsm : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega
  exact ⟨hspec.1, rfl, rfl, rfl, rfl, rfl, rfl, hch_sub, hout_ne, hdeg0, hch_const,
    fun g hc => rerouteSemiGate_preserves_const hc,
    fun z hz' u hu' => hgate_eval u hu' (S.topo z) z hz' rfl, hmeas⟩

/-- **Multi-Gate Pure-Constant Cascade (`deletePureConstGates_exists`)**:
deletes a set `K₀ ⊆ S.gateVars` of semantically constant gates on `Z(P)` with `target = none`,
turning all surviving downstream children `(K₀.biUnion S.gateChildren) \ K₀` into `none`-pin gates
and shrinking `S₁.gateChildren z ⊆ S.gateChildren z \ K₀` for every wire `z`. -/
theorem deletePureConstGates_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (K₀ : Finset ℕ) (hK₀_sub : K₀ ⊆ S.gateVars)
    (hK₀_val : ∀ g ∈ K₀, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) :
    ∃ S₁ : FairSemiCircuit n,
      S₁.ComputesOnPairs f ∧
      S₁.params = S.params ∧
      S₁.pairedVars = S.pairedVars ∧
      S₁.partner = S.partner ∧
      S₁.auxVars = S.auxVars ∧
      S₁.eqRowSpace = S.eqRowSpace ∧
      S₁.gateVars = S.gateVars \ K₀ ∧
      (∀ z, S₁.gateChildren z ⊆ S.gateChildren z \ K₀) ∧
      (∀ v, S.output.wire ≠ some v → S₁.output.wire ≠ some v) ∧
      (∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S₁.gateOutDeg v = 0) ∧
      (∀ g ∈ K₀.biUnion S.gateChildren \ K₀,
        (S₁.gates g).left = none ∨ (S₁.gates g).right = none) ∧
      (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
        ((S₁.gates g).left = none ∨ (S₁.gates g).right = none)) ∧
      S₁.fullMeasure ≤ S.fullMeasure ∧
      (K₀.Nonempty → S₁.fullMeasure < S.fullMeasure) := by
  classical
  induction K₀ using Finset.induction_on generalizing S with
  | empty =>
      refine ⟨S, hcomp, rfl, rfl, rfl, rfl, rfl, by simp, fun z => by simp,
        fun _ h => h, fun _ _ h0 => h0,
        fun _ hg => by simp at hg,
        fun _ hc => hc, le_rfl, fun hne => (Finset.not_nonempty_empty hne).elim⟩
  | @insert g₀ K_rest hg₀_not ih =>
      have hg₀_mem : g₀ ∈ S.gateVars := hK₀_sub (Finset.mem_insert_self g₀ K_rest)
      rcases hK₀_val g₀ (Finset.mem_insert_self g₀ K_rest) with ⟨γ₀, hγ₀⟩
      rcases S.deletePureConstGate_step hcomp hg₀_mem γ₀ hγ₀ with
        ⟨hcomp', hpar', hpv', hpart', haux', heq', hgv', hch_sub', hout_ne', hdeg0',
          hch_const', hpres', heval', hmeas'⟩
      let S' := S.deleteSingleInputGate g₀ hg₀_mem none (Or.inl rfl) γ₀
      have hbase' : S'.baseVars = S.baseVars := by unfold baseVars; rw [hpar', haux']
      have hK_rest_sub : K_rest ⊆ S'.gateVars := by
        rw [hgv']
        intro g hg
        exact Finset.mem_erase.mpr ⟨fun h => hg₀_not (h ▸ hg),
          hK₀_sub (Finset.mem_insert_of_mem hg)⟩
      have hK_rest_val :
          ∀ g ∈ K_rest, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, S'.inPairZeroSet u → S'.evalVar u g = γ := by
        intro g hg
        rcases hK₀_val g (Finset.mem_insert_of_mem hg) with ⟨γ, hγ⟩
        refine ⟨γ, fun u hu' => ?_⟩
        rw [heval' g (hK_rest_sub hg) u hu']
        exact hγ u hu'
      rcases ih S' hcomp' hK_rest_sub hK_rest_val with
        ⟨S₁, hcomp₁, hpar₁, hpv₁, hpart₁, haux₁, heq₁, hgv₁, hch_sub₁, hout_ne₁, hdeg0₁,
          hbi_const₁, hpres₁, hmeas_le₁, _⟩
      have hgv_all : S₁.gateVars = S.gateVars \ insert g₀ K_rest := by
        rw [hgv₁, hgv']
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      have hch_all : ∀ z, S₁.gateChildren z ⊆ S.gateChildren z \ insert g₀ K_rest := by
        intro z x hx
        rcases Finset.mem_sdiff.mp (hch_sub₁ z hx) with ⟨hx_ch', hx_not_rest⟩
        rcases Finset.mem_erase.mp (hch_sub' z hx_ch') with ⟨hx_ne_g₀, hx_ch⟩
        exact Finset.mem_sdiff.mpr ⟨hx_ch, by simp [hx_ne_g₀, hx_not_rest]⟩
      have hbi_all :
          ∀ g ∈ (insert g₀ K_rest).biUnion S.gateChildren \ insert g₀ K_rest,
            (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
        intro g hg_mem
        rcases Finset.mem_sdiff.mp hg_mem with ⟨hg_bi, hg_not_ins⟩
        have hg_ne_g₀ : g ≠ g₀ := fun h => hg_not_ins (h ▸ Finset.mem_insert_self _ _)
        have hg_not_rest : g ∉ K_rest := fun h => hg_not_ins (Finset.mem_insert_of_mem h)
        rcases Finset.mem_biUnion.mp hg_bi with ⟨pSrc, hpSrc_ins, hg_ch_p⟩
        rcases Finset.mem_insert.mp hpSrc_ins with rfl | hpSrc_rest
        · exact hpres₁ g (hch_const' g hg_ch_p)
        · by_cases hpin_g₀ : g ∈ S.gateChildren g₀
          · exact hpres₁ g (hch_const' g hpin_g₀)
          · have hg_ch_p' : g ∈ S'.gateChildren pSrc := by
              rcases Finset.mem_filter.mp hg_ch_p with ⟨hg_id, hlr⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hg_ne_g₀, hg_id⟩, ?_⟩
              have hnl : (S.gates g).left ≠ some g₀ := fun hl =>
                hpin_g₀ (Finset.mem_filter.mpr ⟨hg_id, Or.inl hl⟩)
              have hnr : (S.gates g).right ≠ some g₀ := fun hr =>
                hpin_g₀ (Finset.mem_filter.mpr ⟨hg_id, Or.inr hr⟩)
              dsimp [S', deleteSingleInputGate, rerouteSemiGate]
              simp [hnl, hnr, hlr]
            exact hbi_const₁ g (Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨pSrc, hpSrc_rest, hg_ch_p'⟩, hg_not_rest⟩)
      exact ⟨S₁, hcomp₁, hpar₁.trans hpar', hpv₁.trans hpv', hpart₁.trans hpart',
        haux₁.trans haux', heq₁.trans heq', hgv_all, hch_all,
        fun v hv => hout_ne₁ v (hout_ne' v hv),
        fun v hv h0 => hdeg0₁ v (hbase' ▸ hv) (hdeg0' v hv h0),
        hbi_all, fun g hc => hpres₁ g (hpres' g hc),
        le_of_lt (lt_of_le_of_lt hmeas_le₁ hmeas'),
        fun _ => lt_of_le_of_lt hmeas_le₁ hmeas'⟩

/-- **Two-Phase Pure-Constant + `none`-Pin Gate Cascade (`deletePureAndConstGates_exists`)**:
deletes `K_all := K₀ ∪ K_pin ∪ K₀.biUnion S.gateChildren` in two clean phases (`K₀` semantically
constant gates with `target = none`, followed by all surviving `none`-pin gates and downstream
children of `K₀`), guaranteeing `S₂.gateOutDeg v = 0` for every base wire `v` whose gate children
lie inside `K₀` (`S.gateChildren v ⊆ K₀` and `S.output.wire ≠ some v`). -/
theorem deletePureAndConstGates_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (K₀ K_pin : Finset ℕ)
    (hK₀_sub : K₀ ⊆ S.gateVars)
    (hK₀_val : ∀ g ∈ K₀, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ)
    (hKpin_sub : K_pin ⊆ S.gateVars)
    (hKpin_const : ∀ g ∈ K_pin, (S.gates g).left = none ∨ (S.gates g).right = none) :
    let K_all := K₀ ∪ K_pin ∪ K₀.biUnion S.gateChildren
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.params = S.params ∧
      S₂.pairedVars = S.pairedVars ∧
      S₂.partner = S.partner ∧
      S₂.auxVars = S.auxVars ∧
      S₂.eqRowSpace = S.eqRowSpace ∧
      (∀ w ∈ S.baseVars, S₂.wireImpulse w = S.wireImpulse w) ∧
      S₂.gateVars = S.gateVars \ K_all ∧
      S₂.gateVars.card + K_all.card = S.gateVars.card ∧
      (∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S₂.gateOutDeg v = 0) ∧
      (∀ v ∈ S.baseVars, S.output.wire ≠ some v → S.gateChildren v ⊆ K₀ → S₂.gateOutDeg v = 0) ∧
      S₂.fullMeasure ≤ S.fullMeasure ∧
      (K_all.Nonempty → S₂.fullMeasure < S.fullMeasure) := by
  classical
  intro K_all
  have hbi_sub : K₀.biUnion S.gateChildren ⊆ S.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨p, _, hgp⟩
    exact (Finset.mem_filter.mp hgp).1
  have hKall_sub : K_all ⊆ S.gateVars :=
    Finset.union_subset (Finset.union_subset hK₀_sub hKpin_sub) hbi_sub
  rcases S.deletePureConstGates_exists hcomp K₀ hK₀_sub hK₀_val with
    ⟨S₁, hcomp₁, hpar₁, hpv₁, hpart₁, haux₁, heq₁, hgv₁, hch_sub₁, hout_ne₁, hdeg0₁,
      hbi_const₁, hpres₁, hmeas_le₁, hmeas_lt₁⟩
  have hbase₁ : S₁.baseVars = S.baseVars := by unfold baseVars; rw [hpar₁, haux₁]
  let K₁ : Finset ℕ := K_all \ K₀
  have hK₁_sub : K₁ ⊆ S₁.gateVars := by
    rw [hgv₁]
    exact Finset.sdiff_subset_sdiff hKall_sub (Finset.Subset.refl _)
  have hK₁_const : ∀ g ∈ K₁, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    rcases Finset.mem_sdiff.mp hg with ⟨hg_all, hg_not_K₀⟩
    rcases Finset.mem_union.mp hg_all with hg_0p | hg_bi
    · rcases Finset.mem_union.mp hg_0p with hg_0 | hg_pin
      · exact (hg_not_K₀ hg_0).elim
      · exact hpres₁ g (hKpin_const g hg_pin)
    · exact hbi_const₁ g (Finset.mem_sdiff.mpr ⟨hg_bi, hg_not_K₀⟩)
  rcases S₁.deleteConstGates_exists hcomp₁ K₁ hK₁_sub hK₁_const with
    ⟨S₂, hcomp₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, hgv₂, _, hdeg0₂, _, hmeas_le₂, hmeas_lt₂⟩
  have hgv_all : S₂.gateVars = S.gateVars \ K_all := by
    rw [hgv₂, hgv₁]
    ext x
    simp only [K₁, K_all, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcard_all : S₂.gateVars.card + K_all.card = S.gateVars.card := by
    rw [hgv_all]
    exact Finset.card_sdiff_add_card_eq_card hKall_sub
  have hpar_all : S₂.params = S.params := hpar₂.trans hpar₁
  have haux_all : S₂.auxVars = S.auxVars := haux₂.trans haux₁
  have heq_all : S₂.eqRowSpace = S.eqRowSpace := heq₂.trans heq₁
  have himp_all : ∀ w ∈ S.baseVars, S₂.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S₂ hpar_all
      (by rw [haux_all]) (fun _ h1 h2 => (h2 (haux_all ▸ h1)).elim) (by rw [heq_all])
  have hiso_K₀ :
      ∀ v ∈ S.baseVars, S.output.wire ≠ some v → S.gateChildren v ⊆ K₀ → S₂.gateOutDeg v = 0 := by
    intro v hv hout_v hsub_v
    have hdeg1_zero : S₁.gateOutDeg v = 0 := by
      apply (S₁.gateOutDeg_eq_zero_iff v).mpr
      refine ⟨?_, hout_ne₁ v hout_v⟩
      apply Finset.subset_empty.mp
      calc
        S₁.gateChildren v ⊆ S.gateChildren v \ K₀ := hch_sub₁ v
        _ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub_v
    exact hdeg0₂ v (hbase₁ ▸ hv) hdeg1_zero
  have hmeas_lt_all : K_all.Nonempty → S₂.fullMeasure < S.fullMeasure := by
    intro hne
    by_cases h0 : K₀.Nonempty
    · exact lt_of_le_of_lt hmeas_le₂ (hmeas_lt₁ h0)
    · rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 : K₁.Nonempty := by
        dsimp [K₁]
        rwa [h0, Finset.sdiff_empty]
      exact lt_of_lt_of_le (hmeas_lt₂ h1) hmeas_le₁
  exact ⟨S₂, hcomp₂, hpar_all, hpv₂.trans hpv₁, hpart₂.trans hpart₁, haux_all, heq_all,
    himp_all, hgv_all, hcard_all,
    fun v hv h0 => hdeg0₂ v (hbase₁ ▸ hv) (hdeg0₁ v hv h0),
    hiso_K₀, le_trans hmeas_le₂ hmeas_le₁, hmeas_lt_all⟩

/-! ## Section C: `Ψ`-Clean-Reduced States and Structural Normal Form -/

/-- A state `(S, R)` is `Ψ`-clean-reduced for `f` if no `(S', R')` computing `f` on `Z(P')` with
`S'.CheapSpanIndep R'` has `S'.psiPotential R' ≤ S.psiPotential R` and
`S'.fullMeasure < S.fullMeasure`. -/
def IsPsiCleanReduced {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ¬ ∃ (S' : FairSemiCircuit n) (R' : Finset ℕ),
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R' ∧
      S'.psiPotential R' ≤ S.psiPotential R ∧
      S'.fullMeasure < S.fullMeasure

/-- Any non-increasing `(psiPotential, fullMeasure)` transition transfers `IsPsiCleanReduced`. -/
lemma IsPsiCleanReduced.of_le {n : ℕ} {S S₁ : FairSemiCircuit n} {R R₁ : Finset ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hred : S.IsPsiCleanReduced R f)
    (hpsi : S₁.psiPotential R₁ ≤ S.psiPotential R)
    (hmeas : S₁.fullMeasure ≤ S.fullMeasure) :
    S₁.IsPsiCleanReduced R₁ f := by
  rintro ⟨S', R', hc', hs', hp', hm'⟩
  exact hred ⟨S', R', hc', hs', le_trans hp' hpsi, lt_of_lt_of_le hm' hmeas⟩

/-- Affine evaluation decomposition for every base wire `w ∈ S.baseVars`:
`S.evalVar u w = S.evalVar 0 w + ∑ p ∈ S.params, u p * S.wireImpulse w p`. -/
lemma evalVar_eq_evalVar_zero_add_sum_wireImpulse {n : ℕ} (S : FairSemiCircuit n)
    {w : ℕ} (hw : w ∈ S.baseVars) (u : ℕ → ZMod 2) :
    S.evalVar u w = S.evalVar 0 w + ∑ p ∈ S.params, u p * S.wireImpulse w p := by
  rcases Finset.mem_union.mp hw with hwp | hwa
  · rw [S.evalVar_param u hwp, S.evalVar_param 0 hwp]
    simp only [Pi.zero_apply, zero_add]
    rw [Finset.sum_eq_single w]
    · rw [S.wireImpulse_apply]
      simp [hwp]
    · intro p hp hpw
      rw [S.wireImpulse_apply]
      simp [hp, hwp, hpw]
    · intro hnot; exact (hnot hwp).elim
  · have hw_not_p : w ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp hwa
    rw [S.evalVar_aux u hwa, S.evalVar_aux 0 hwa, S.solveAux_affine_decomp u w]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 1
    rw [S.wireImpulse_apply]
    simp [hp, hw_not_p, hwa]

/-- Any base wire `w ∈ S.baseVars` with `S.wireImpulse w = 0` evaluates identically to
`S.evalVar 0 w`. -/
lemma evalVar_eq_const_of_wireImpulse_eq_zero {n : ℕ} (S : FairSemiCircuit n)
    {w : ℕ} (hw : w ∈ S.baseVars) (himp0 : S.wireImpulse w = 0) (u : ℕ → ZMod 2) :
    S.evalVar u w = S.evalVar 0 w := by
  rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hw u, himp0]
  simp

/-- Any two base wires `w₁, w₂ ∈ S.baseVars` with `S.wireImpulse w₁ = S.wireImpulse w₂` differ by
the fixed constant `S.evalVar 0 w₁ + S.evalVar 0 w₂` for all parameter assignments `u`. -/
lemma evalVar_eq_add_const_of_wireImpulse_eq {n : ℕ} (S : FairSemiCircuit n)
    {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ S.baseVars) (hw₂ : w₂ ∈ S.baseVars)
    (himp : S.wireImpulse w₁ = S.wireImpulse w₂) (u : ℕ → ZMod 2) :
    S.evalVar u w₂ = S.evalVar u w₁ + (S.evalVar 0 w₁ + S.evalVar 0 w₂) := by
  rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hw₁ u,
    S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hw₂ u, himp]
  have hcancel : ∀ a b s : ZMod 2, b + s = (a + s) + (a + b) := by
    intro a b s
    calc
      b + s = (a + a) + (b + s) := by rw [zmod_two_add_self, zero_add]
      _ = (a + s) + (a + b) := by ring
  exact hcancel _ _ _

lemma psiCleanReduced_no_dead_gate {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g : ℕ} (hg : g ∈ S.gateVars) (hout_ne : S.output.wire ≠ some g) :
    (S.gateChildren g).Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  rcases S.deleteUnusedGate_psi_step R hcomp hspan g hg hnot hout_ne with
    ⟨hc', hs', hp', hm'⟩
  exact hred ⟨_, R, hc', hs', by omega, hm'⟩

lemma psiCleanReduced_no_const_pin {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none := by
  constructor <;> intro hnone
  · rcases S.deleteConstInputGate_raw hcomp hg (Or.inl hnone) with
      ⟨S', hc', _, _, _, _, _, _, _, _, hm', hstep⟩
    rcases hstep R hspan with ⟨hs', hp'⟩
    exact hred ⟨S', R, hc', hs', by omega, hm'⟩
  · rcases S.deleteConstInputGate_raw hcomp hg (Or.inr hnone) with
      ⟨S', hc', _, _, _, _, _, _, _, _, hm', hstep⟩
    rcases hstep R hspan with ⟨hs', hp'⟩
    exact hred ⟨S', R, hc', hs', by omega, hm'⟩

lemma psiCleanReduced_no_const_base_input {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g w : ℕ} (hg : g ∈ S.gateVars) (hw : w ∈ S.baseVars)
    (hpin : (S.gates g).left = some w ∨ (S.gates g).right = some w) :
    S.wireImpulse w ≠ 0 := by
  have hleft_case :
      ∀ (T : FairSemiCircuit n),
        T.ComputesOnPairs f → T.CheapSpanIndep R → T.IsPsiCleanReduced R f →
        g ∈ T.gateVars → w ∈ T.baseVars → (T.gates g).left = some w →
        T.wireImpulse w ≠ 0 := by
    intro T hcT hsT hrT hgT hwT hlT himp0
    let op := (T.gates g).op
    let c₀ := T.evalVar 0 w
    let cSlope := anfRight op + anfQuad op * c₀
    let cOff := anfConst op + anfLeft op * c₀
    have heval_g : ∀ u : ℕ → ZMod 2,
        T.evalVar u g = cSlope * T.evalOpt u (T.gates g).right + cOff := by
      intro u
      rw [T.evalVar_gate u hgT, hlT]
      dsimp only [evalOpt]
      rw [T.evalVar_eq_const_of_wireImpulse_eq_zero hwT himp0 u, binaryOp_anf_eq (T.gates g).op]
      dsimp only [op, c₀, cSlope, cOff]
      ring
    rcases zmod_two_eq_zero_or_one cSlope with hs0 | hs1
    · rcases T.deleteSingleInputGate_psi_step R hcT hsT g hgT none (Or.inl rfl) cOff
          (fun u _ => by rw [heval_g u, hs0]; dsimp [evalOpt]; ring) with
        ⟨hc', hs', hp', hm'⟩
      exact hrT ⟨_, R, hc', hs', by omega, hm'⟩
    · rcases T.deleteSingleInputGate_psi_step R hcT hsT g hgT (T.gates g).right
          (Or.inr (Or.inr rfl)) cOff
          (fun u _ => by rw [heval_g u, hs1]; ring) with
        ⟨hc', hs', hp', hm'⟩
      exact hrT ⟨_, R, hc', hs', by omega, hm'⟩
  rcases hpin with hl | hr
  · exact hleft_case S hcomp hspan hred hg hw hl
  · let S₁ := S.commuteSemiGate g
    have hc₁ : S₁.ComputesOnPairs f := (S.commuteSemiGate_spec hcomp g).1
    rcases S.commuteSemiGate_psi_eq R g with ⟨hspan_fn, hpsi₁, hmeas₁⟩
    have hr₁ : S₁.IsPsiCleanReduced R f := hred.of_le (le_of_eq hpsi₁) (le_of_eq hmeas₁)
    have hl₁ : (S₁.gates g).left = some w := by
      dsimp [S₁, commuteSemiGate]; simp [hr]
    have himp_eq : S₁.wireImpulse w = S.wireImpulse w :=
      wireImpulse_eq_of_eqRowSpace_mono S S₁ rfl (Finset.Subset.refl _)
        (fun _ h1 h2 => (h2 h1).elim) le_rfl w hw
    rw [← himp_eq]
    exact hleft_case S₁ hc₁ (hspan_fn hspan) hr₁ hg hw hl₁

lemma psiCleanReduced_base_inputs_wireImpulse_ne {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) :
    S.wireImpulse vL ≠ S.wireImpulse vR := by
  intro himp_eq
  let op := (S.gates g).op
  let δ : ZMod 2 := S.evalVar 0 vL + S.evalVar 0 vR
  let cSlope : ZMod 2 := anfLeft op + anfRight op + anfQuad op * (1 + δ)
  let cOff : ZMod 2 := anfConst op + anfRight op * δ
  have hsq : ∀ a : ZMod 2, a * a = a := by
    intro a; rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl
  have heval_g : ∀ u : ℕ → ZMod 2,
      S.evalVar u g = cSlope * S.evalOpt u (S.gates g).left + cOff := by
    intro u
    rw [S.evalVar_gate u hg, hl, hr]
    dsimp only [evalOpt]
    rw [S.evalVar_eq_add_const_of_wireImpulse_eq hvL hvR himp_eq u,
      binaryOp_anf_eq (S.gates g).op]
    dsimp only [op, δ, cSlope, cOff]
    have ha2 : S.evalVar u vL * S.evalVar u vL = S.evalVar u vL := hsq _
    calc
      anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u vL +
          anfRight (S.gates g).op * (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR)) +
          anfQuad (S.gates g).op * S.evalVar u vL *
            (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR))
          = anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u vL +
              anfRight (S.gates g).op * (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR)) +
              anfQuad (S.gates g).op *
                (S.evalVar u vL * S.evalVar u vL +
                  S.evalVar u vL * (S.evalVar 0 vL + S.evalVar 0 vR)) := by ring
      _ = (anfLeft (S.gates g).op + anfRight (S.gates g).op +
            anfQuad (S.gates g).op * (1 + (S.evalVar 0 vL + S.evalVar 0 vR))) *
            S.evalVar u vL +
          (anfConst (S.gates g).op +
            anfRight (S.gates g).op * (S.evalVar 0 vL + S.evalVar 0 vR)) := by
            rw [ha2]; ring
  rcases zmod_two_eq_zero_or_one cSlope with hs0 | hs1
  · rcases S.deleteSingleInputGate_psi_step R hcomp hspan g hg none (Or.inl rfl) cOff
        (fun u _ => by rw [heval_g u, hs0]; dsimp [evalOpt]; ring) with
      ⟨hc', hs', hp', hm'⟩
    exact hred ⟨_, R, hc', hs', by omega, hm'⟩
  · rcases S.deleteSingleInputGate_psi_step R hcomp hspan g hg (S.gates g).left
        (Or.inr (Or.inl rfl)) cOff
        (fun u _ => by rw [heval_g u, hs1]; ring) with
      ⟨hc', hs', hp', hm'⟩
    exact hred ⟨_, R, hc', hs', by omega, hm'⟩

lemma psiCleanReduced_no_minimal_affine {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g : ℕ} (hg : g ∈ S.gateVars)
    (hl_base : ∀ v ∈ (S.gates g).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates g).right, v ∈ S.params ∪ S.auxVars) :
    anfQuad (S.gates g).op = 1 := by
  rcases zmod_two_eq_zero_or_one (anfQuad (S.gates g).op) with h0 | h1
  · exfalso
    rcases S.moveAffineGate_psi_step R hcomp hspan g hg h0 hl_base hr_base with
      ⟨hc', hs', hp', hm'⟩
    exact hred ⟨_, R, hc', hs', hp', hm'⟩
  · exact h1

lemma psiCleanReduced_no_samePair_gate {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {g p : ℕ} (hg : g ∈ S.gateVars) (hp : p ∈ S.pairedVars) :
    ¬ ((S.gates g).left = some p ∧ (S.gates g).right = some (S.partner p)) := by
  rintro ⟨hl, hr⟩
  rcases S.moveSamePairGate_psi_step R hcomp hspan g p hg hp hl hr with
    ⟨hc', hs', hp', hm'⟩
  exact hred ⟨_, R, hc', hs', hp', hm'⟩

lemma psiCleanReduced_two_le_eqChildren_u0Aux {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {v : ℕ} (hv_aux : v ∈ S.auxVars) (hv_u0 : v ∈ S.u0Vars) :
    2 ≤ (S.eqChildren v).card := by
  have hge1 : 1 ≤ (S.eqChildren v).card := by
    by_contra hlt1
    have hcard0 : (S.eqChildren v).card = 0 := by omega
    have hemp : S.eqChildren v = ∅ := Finset.card_eq_zero.mp hcard0
    have hle_ker : S.eqRowSpace ≤ LinearMap.ker (projOn {v}) := by
      rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
      change S.eqRow e ∈ LinearMap.ker (projOn {v})
      rw [mem_ker_projOn_iff]
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      unfold eqRow
      rw [finsetVec_apply]
      have hnot : v ∉ S.eqTerms e := fun hve => by
        have hm : e ∈ S.eqChildren v := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm
      simp [hnot]
    have h0 := (mem_ker_projOn_iff {v} (S.auxImpulseRow v)).mp
      (hle_ker (S.auxImpulseRow_mem_eqRowSpace hv_aux)) v (Finset.mem_singleton_self _)
    rw [S.auxImpulseRow_apply hv_aux v] at h0
    simp at h0
  by_contra hlt2
  have hcard1 : (S.eqChildren v).card = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨eElim, heq_only⟩
  have he : eElim ∈ S.eqIds := by
    have hm : eElim ∈ S.eqChildren v := by rw [heq_only]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hm).1
  rcases (S.gateOutDeg_eq_zero_iff v).mp (Finset.mem_filter.mp hv_u0).2 with ⟨hg_emp, hout_ne⟩
  rcases S.deleteIsolatedAuxEquation_psi_step R hcomp hspan eElim v he hv_aux
      heq_only hg_emp hout_ne with
    ⟨hc', hs', hp', hm'⟩
  exact hred ⟨_, R.erase v, hc', hs', hp', hm'⟩

/-- **Minimal Gate Characterization in `Ψ`-Clean-Reduced States (`d + 1 ≤ S.effDim`)**:
every `Ψ`-clean-reduced state computing a dimension-`d` affine disperser at `d + 1 ≤ S.effDim` has
at least `2` gates, a nonminimal output gate `wOut`, and at least one `topo`-minimal gate
`gMin ≠ wOut` which is `AND`-type (`anfQuad = 1`), has nonempty `gateChildren gMin`, and reads two
distinct non-partner base wires `vL, vR ∈ S.baseVars` with nonzero, distinct `wireImpulse`s. -/
theorem psiCleanReduced_minimal_gate_exists {n d : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R) (heff : d + 1 ≤ S.effDim)
    (hred : S.IsPsiCleanReduced R f) :
    2 ≤ S.gateVars.card ∧
    ∃ (wOut gMin vL vR : ℕ),
      wOut ∈ S.gateVars ∧
      S.output.wire = some wOut ∧
      gMin ∈ S.gateVars ∧
      (∀ g ∈ S.gateVars, S.topo gMin ≤ S.topo g) ∧
      gMin ≠ wOut ∧
      (S.gateChildren gMin).Nonempty ∧
      anfQuad (S.gates gMin).op = 1 ∧
      (S.gates gMin).left = some vL ∧
      (S.gates gMin).right = some vR ∧
      vL ∈ S.baseVars ∧
      vR ∈ S.baseVars ∧
      vL ≠ vR ∧
      S.wireImpulse vL ≠ 0 ∧
      S.wireImpulse vR ≠ 0 ∧
      S.wireImpulse vL ≠ S.wireImpulse vR ∧
      (∀ p ∈ S.pairedVars, ¬ (vL = p ∧ vR = S.partner p)) := by
  have htwo := S.two_le_card_gateVars_of_computes_disperser hdisp hcomp heff
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, hnot_min_out⟩
  have hnon : S.gateVars.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_min_topo_mem S.gateVars S.topo hnon with ⟨gMin, hgMin, hmin_topo⟩
  have hl_base : ∀ v ∈ (S.gates gMin).left, v ∈ S.params ∪ S.auxVars := by
    intro v hv
    rcases S.gate_left_valid gMin hgMin v hv with ⟨hun, hlt⟩
    rcases Finset.mem_union.mp hun with hvb | hvg
    · exact hvb
    · exact (Nat.not_lt_of_ge (hmin_topo v hvg) (hlt hvg)).elim
  have hr_base : ∀ v ∈ (S.gates gMin).right, v ∈ S.params ∪ S.auxVars := by
    intro v hv
    rcases S.gate_right_valid gMin hgMin v hv with ⟨hun, hlt⟩
    rcases Finset.mem_union.mp hun with hvb | hvg
    · exact hvb
    · exact (Nat.not_lt_of_ge (hmin_topo v hvg) (hlt hvg)).elim
  have hgMin_ne_out : gMin ≠ wOut := fun h => hnot_min_out (h ▸ ⟨hl_base, hr_base⟩)
  have hout_ne_gMin : S.output.wire ≠ some gMin := by
    rw [hwOut_wire]; exact fun h => hgMin_ne_out (Option.some.inj h).symm
  have hch_non : (S.gateChildren gMin).Nonempty :=
    S.psiCleanReduced_no_dead_gate R hcomp hspan hred hgMin hout_ne_gMin
  have hno_none := S.psiCleanReduced_no_const_pin R hcomp hspan hred hgMin
  have hl_some : ∃ vL, (S.gates gMin).left = some vL := by
    cases hl : (S.gates gMin).left with
    | none => exact (hno_none.1 hl).elim
    | some vL => exact ⟨vL, rfl⟩
  have hr_some : ∃ vR, (S.gates gMin).right = some vR := by
    cases hr : (S.gates gMin).right with
    | none => exact (hno_none.2 hr).elim
    | some vR => exact ⟨vR, rfl⟩
  rcases hl_some with ⟨vL, hl⟩
  rcases hr_some with ⟨vR, hr⟩
  have hvL_b : vL ∈ S.baseVars := hl_base vL hl
  have hvR_b : vR ∈ S.baseVars := hr_base vR hr
  have hquad : anfQuad (S.gates gMin).op = 1 :=
    S.psiCleanReduced_no_minimal_affine R hcomp hspan hred hgMin hl_base hr_base
  have himpL_ne0 : S.wireImpulse vL ≠ 0 :=
    S.psiCleanReduced_no_const_base_input R hcomp hspan hred hgMin hvL_b (Or.inl hl)
  have himpR_ne0 : S.wireImpulse vR ≠ 0 :=
    S.psiCleanReduced_no_const_base_input R hcomp hspan hred hgMin hvR_b (Or.inr hr)
  have himp_ne : S.wireImpulse vL ≠ S.wireImpulse vR :=
    S.psiCleanReduced_base_inputs_wireImpulse_ne R hcomp hspan hred hgMin hl hr hvL_b hvR_b
  have hvL_ne_vR : vL ≠ vR := fun h => himp_ne (h ▸ rfl)
  have hno_sp : ∀ p ∈ S.pairedVars, ¬ (vL = p ∧ vR = S.partner p) := by
    intro p hp ⟨h1, h2⟩
    exact S.psiCleanReduced_no_samePair_gate R hcomp hspan hred hgMin hp
      ⟨hl.trans (congrArg Option.some h1), hr.trans (congrArg Option.some h2)⟩
  exact ⟨htwo, wOut, gMin, vL, vR, hwOut_gate, hwOut_wire, hgMin, hmin_topo, hgMin_ne_out,
    hch_non, hquad, hl, hr, hvL_b, hvR_b, hvL_ne_vR, himpL_ne0, himpR_ne0, himp_ne, hno_sp⟩

/-! ## Section D: Unified Both-Active Multi-Pair Unrolls & Born-`U₀` Cascade Step -/

/-- Four specialization modes for a half-pair `q ∈ S.halfPairs`:
- `zeroLeft`: `q := 0` (`fixPairedZero q`, surviving partner `S.partner q`)
- `zeroRight`: `S.partner q := 0` (`fixPairedZero (S.partner q)`, surviving partner `q`)
- `compLeft`: `q := S.partner q + 1` (`fixPairedComplement q`, surviving partner `S.partner q`)
- `compRight`: `S.partner q := q + 1` (`fixPairedComplement (S.partner q)`, surviving partner `q`). -/
inductive PairUnrollMode where
  | zeroLeft
  | zeroRight
  | compLeft
  | compRight
  deriving DecidableEq

/-- `true` iff the pair specialization sets the eliminated half to `0` (`fixPairedZero`). -/
def PairUnrollMode.isZero : PairUnrollMode → Bool
  | .zeroLeft | .zeroRight => true
  | .compLeft | .compRight => false

/-- Eliminated variable `src ∈ {q, S.partner q}` of a pair specialization on `q`. -/
def elimVar {n : ℕ} (S : FairSemiCircuit n) (mode : ℕ → PairUnrollMode) (q : ℕ) : ℕ :=
  match mode q with
  | .zeroLeft | .compLeft => q
  | .zeroRight | .compRight => S.partner q

/-- Surviving unpaired partner `r = S.partner (elimVar S mode q) ∈ {q, S.partner q}`. -/
def survVar {n : ℕ} (S : FairSemiCircuit n) (mode : ℕ → PairUnrollMode) (q : ℕ) : ℕ :=
  S.partner (S.elimVar mode q)

lemma elimVar_survVar_pair_eq {n : ℕ} (S : FairSemiCircuit n)
    (mode : ℕ → PairUnrollMode) {q : ℕ} (hq : q ∈ S.pairedVars) :
    ({S.elimVar mode q, S.survVar mode q} : Finset ℕ) = {q, S.partner q} := by
  unfold survVar elimVar
  cases mode q <;> simp [S.partner_invol q hq, Finset.pair_comm]

lemma bothActivePairedVars_partner {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.bothActivePairedVars) :
    S.partner p ∈ S.bothActivePairedVars := by
  rcases Finset.mem_filter.mp hp with ⟨hp_pv, hd1, hd2⟩
  refine Finset.mem_filter.mpr ⟨S.partner_mem p hp_pv, hd2, ?_⟩
  rw [S.partner_invol p hp_pv]
  exact hd1

lemma elimVar_mem_bothActive {n : ℕ} (S : FairSemiCircuit n)
    (mode : ℕ → PairUnrollMode) {q : ℕ} (hq : q ∈ S.bothActivePairedVars) :
    S.elimVar mode q ∈ S.bothActivePairedVars := by
  unfold elimVar
  cases mode q
  · exact hq
  · exact S.bothActivePairedVars_partner hq
  · exact hq
  · exact S.bothActivePairedVars_partner hq

lemma survVar_mem_bothActive {n : ℕ} (S : FairSemiCircuit n)
    (mode : ℕ → PairUnrollMode) {q : ℕ} (hq : q ∈ S.bothActivePairedVars) :
    S.survVar mode q ∈ S.bothActivePairedVars :=
  S.bothActivePairedVars_partner (S.elimVar_mem_bothActive mode hq)

lemma halfPairs_pair_disjoint {n : ℕ} (S : FairSemiCircuit n)
    {q₁ q₂ : ℕ} (hq₁ : q₁ ∈ S.halfPairs) (hq₂ : q₂ ∈ S.halfPairs) (hne : q₁ ≠ q₂) :
    Disjoint ({q₁, S.partner q₁} : Finset ℕ) ({q₂, S.partner q₂} : Finset ℕ) := by
  rcases Finset.mem_filter.mp hq₁ with ⟨hp₁, hlt₁⟩
  rcases Finset.mem_filter.mp hq₂ with ⟨hp₂, hlt₂⟩
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
  · exact hne h
  · have hinv := congrArg S.partner h
    rw [S.partner_invol q₂ hp₂] at hinv
    omega
  · have hinv := congrArg S.partner h
    rw [S.partner_invol q₁ hp₁] at hinv
    omega
  · have hinv := congrArg S.partner h
    rw [S.partner_invol q₁ hp₁, S.partner_invol q₂ hp₂] at hinv
    exact hne hinv

/-- Single both-active pair specialization step parameterized by `PairUnrollMode`. -/
lemma bothActiveSingleMode_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (mode : ℕ → PairUnrollMode) {q : ℕ}
    (hq_half : q ∈ S.halfPairs) (hq_ba : q ∈ S.bothActivePairedVars) :
    let p := S.elimVar mode q
    let r := S.survVar mode q
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R ∧
      S'.effDim = S.effDim ∧
      S'.params = S.params.erase p ∧
      S'.auxVars = S.auxVars ∧
      S'.baseVars = S.baseVars.erase p ∧
      S'.pairedVars = (S.pairedVars.erase p).erase r ∧
      S'.partner = S.partner ∧
      S'.unpairedParams = insert r S.unpairedParams ∧
      S'.gateVars = S.gateVars ∧
      S'.u0Vars = S.u0Vars ∧
      S.cheapCoords ⊆ S'.cheapCoords ∧
      p ∉ S.cheapCoords ∧
      r ∉ S.cheapCoords ∧
      (∀ z, z ≠ p → z ≠ r → S'.gateOutDeg z = S.gateOutDeg z) ∧
      (∀ z, z ≠ p → z ≠ r → S'.gateChildren z = S.gateChildren z) ∧
      ((mode q).isZero = true → S'.gateChildren r = S.gateChildren r) ∧
      ((mode q).isZero = true →
        ∀ g ∈ S.gateChildren p, (S'.gates g).left = none ∨ (S'.gates g).right = none) ∧
      (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
        ((S'.gates g).left = none ∨ (S'.gates g).right = none)) ∧
      (∀ g, (S.gates g).left ≠ some p → (S.gates g).right ≠ some p → S'.gates g = S.gates g) ∧
      (S.output.wire ≠ some p → S'.output.wire = S.output.wire) ∧
      (∀ v, v ≠ r → S.output.wire ≠ some v → S'.output.wire ≠ some v) ∧
      (∀ w ∈ S'.baseVars,
        S'.wireImpulse w p = 0 ∧
        ((mode q).isZero = true → S'.wireImpulse w r = S.wireImpulse w r) ∧
        ((mode q).isZero = false →
          S'.wireImpulse w r = S.wireImpulse w q + S.wireImpulse w (S.partner q)) ∧
        (∀ c, c ≠ p → c ≠ r → S'.wireImpulse w c = S.wireImpulse w c)) ∧
      S'.psiPotential R ≤ S.psiPotential R + 3 ∧
      S'.fullMeasure < S.fullMeasure := by
  intro p r
  have hp_ba : p ∈ S.bothActivePairedVars := S.elimVar_mem_bothActive mode hq_ba
  have hr_ba : r ∈ S.bothActivePairedVars := S.survVar_mem_bothActive mode hq_ba
  have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_ba).1
  have hr_pv : r ∈ S.pairedVars := (Finset.mem_filter.mp hr_ba).1
  have hp_param : p ∈ S.params := S.paired_sub hp_pv
  have hr_param : r ∈ S.params := S.paired_sub hr_pv
  have hr_def : r = S.partner p := rfl
  have hr_ne_p : r ≠ p := S.partner_ne p hp_pv
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp_pv
  have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
  have hp_not_cheap : p ∉ S.cheapCoords := fun hc => (Finset.mem_sdiff.mp hc).2 hp_ba
  have hr_not_cheap : r ∉ S.cheapCoords := fun hc => (Finset.mem_sdiff.mp hc).2 hr_ba
  have hq_pv : q ∈ S.pairedVars := (Finset.mem_filter.mp hq_half).1
  have hsum_pr : ∀ v : ℕ →₀ ZMod 2, v r + v p = v q + v (S.partner q) := by
    intro v
    dsimp [p, r, survVar, elimVar]
    cases mode q
    · exact add_comm _ _
    · rw [S.partner_invol q hq_pv]
    · exact add_comm _ _
    · rw [S.partner_invol q hq_pv]
  by_cases hmz : (mode q).isZero = true
  · let S' := S.fixPairedZero p hp_pv
    have hraw := S.fixPairedZero_bothActive_psi_raw R hcomp hspan p hp_ba
    have hspec := S.fixPairedZero_spec hcomp p hp_pv
    have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
      Finset.erase_subset r (S.pairedVars.erase p)
    rcases substSpecialization_core S S' p none 0 hp_param (by simp) rfl rfl rfl
        (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0 (by simp) with
      ⟨hbase', hdeg_other, _, _, _, himp', _, _, _, _⟩
    have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
      intro c hc
      have hcp : c ≠ p := fun h => hp_not_cheap (h ▸ hc)
      rcases Finset.mem_sdiff.mp hc with ⟨hcp_m, hc_nba⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hcp, hcp_m⟩, fun hba' => hc_nba ?_⟩
      rcases Finset.mem_filter.mp hba' with ⟨hc_pv', hd1', hd2'⟩
      rcases Finset.mem_erase.mp hc_pv' with ⟨hcr, hc_er⟩
      rcases Finset.mem_erase.mp hc_er with ⟨_, hc_pv⟩
      have hrcp : S.partner c ≠ p := fun h => by
        have hinv := congrArg S.partner h
        rw [S.partner_invol c hc_pv] at hinv; exact hcr hinv
      change 1 ≤ S'.gateOutDeg (S.partner c) at hd2'
      rw [hdeg_other c hcp (by simp)] at hd1'
      rw [hdeg_other (S.partner c) hrcp (by simp)] at hd2'
      exact Finset.mem_filter.mpr ⟨hc_pv, hd1', hd2'⟩
    have hch_ne_p : ∀ z, z ≠ p → S'.gateChildren z = S.gateChildren z := by
      intro z hzp
      ext g
      simp only [S', fixPairedZero, gateChildren, rerouteSemiGate, Finset.mem_filter]
      constructor
      · rintro ⟨hg, hl | hr_pin⟩
        · by_cases h1 : (S.gates g).left = some p
          · simp [h1] at hl
          · simp only [h1, ↓reduceIte] at hl; exact ⟨hg, Or.inl hl⟩
        · by_cases h1 : (S.gates g).right = some p
          · simp [h1] at hr_pin
          · simp only [h1, ↓reduceIte] at hr_pin; exact ⟨hg, Or.inr hr_pin⟩
      · rintro ⟨hg, hl | hr_pin⟩
        · exact ⟨hg, Or.inl (by simp [hl, hzp])⟩
        · exact ⟨hg, Or.inr (by simp [hr_pin, hzp])⟩
    refine ⟨S', hraw.1, hraw.2.1, hspec.2.2.2.1, rfl, rfl, hbase', rfl, rfl,
      hspec.2.2.2.2.2.1, rfl, hraw.2.2.1, hcheap_sub, hp_not_cheap, hr_not_cheap,
      fun z hzp _ => hdeg_other z hzp (by simp),
      fun z hzp _ => hch_ne_p z hzp,
      fun _ => hch_ne_p r hr_ne_p,
      fun _ g hg => rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hg).2,
      fun g hc => rerouteSemiGate_preserves_const hc,
      fun g hnl hnr => by
        cases hg_case : S.gates g
        dsimp [S', fixPairedZero, rerouteSemiGate]
        rw [hg_case] at hnl hnr ⊢
        simp [hnl, hnr],
      fun hout_ne => by
        change (rerouteSemiOutput p none 0 S.output).wire = S.output.wire
        rw [rerouteSemiOutput_wire]; simp [hout_ne],
      fun v _ hout_ne => by
        change (rerouteSemiOutput p none 0 S.output).wire ≠ some v
        rw [rerouteSemiOutput_wire]
        by_cases hc : S.output.wire = some p <;> simp [hc, hout_ne],
      fun w hw' => ?_, hraw.2.2.2.1, hraw.2.2.2.2⟩
    rw [himp' w hw']
    refine ⟨substLin_apply_src p (by simp) _,
      fun _ => by
        change S.wireImpulse w r + S.wireImpulse w p * substTargetVec p none r = _
        dsimp [substTargetVec]
        rw [Finsupp.single_eq_of_ne hr_ne_p]
        ring,
      fun hf => by rw [hmz] at hf; simp at hf,
      fun c hcp _ => by
        change S.wireImpulse w c + S.wireImpulse w p * substTargetVec p none c = _
        dsimp [substTargetVec]
        rw [Finsupp.single_eq_of_ne hcp]
        ring⟩
  · have hmf : (mode q).isZero = false := Bool.eq_false_iff.mpr hmz
    let S' := S.fixPairedComplement p hp_pv
    have hraw := S.fixPairedComplement_bothActive_psi_raw R hcomp hspan p hp_ba
    have hspec := S.fixPairedComplement_spec hcomp p hp_pv
    have hr_er : r ∈ S.params.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hr_param⟩
    have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
      Finset.erase_subset r (S.pairedVars.erase p)
    rcases substSpecialization_core S S' p (some r) 1 hp_param
        (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_er)
        rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0
        (fun t ht => by
          simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_u0) with
      ⟨hbase', hdeg_other, _, _, _, himp', _, _, _, _⟩
    have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
      intro c hc
      have hcp : c ≠ p := fun h => hp_not_cheap (h ▸ hc)
      have hcr : c ≠ r := fun h => hr_not_cheap (h ▸ hc)
      rcases Finset.mem_sdiff.mp hc with ⟨hcp_m, hc_nba⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hcp, hcp_m⟩, fun hba' => hc_nba ?_⟩
      rcases Finset.mem_filter.mp hba' with ⟨hc_pv', hd1', hd2'⟩
      rcases Finset.mem_erase.mp hc_pv' with ⟨_, hc_er⟩
      rcases Finset.mem_erase.mp hc_er with ⟨_, hc_pv⟩
      have hrcp : S.partner c ≠ p := fun h => by
        have hinv := congrArg S.partner h
        rw [S.partner_invol c hc_pv] at hinv; exact hcr hinv
      have hrcr : S.partner c ≠ r := fun h => by
        rw [hr_def] at h
        have hinv := congrArg S.partner h
        rw [S.partner_invol c hc_pv, S.partner_invol p hp_pv] at hinv; exact hcp hinv
      change 1 ≤ S'.gateOutDeg (S.partner c) at hd2'
      rw [hdeg_other c hcp (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hcr)] at hd1'
      rw [hdeg_other (S.partner c) hrcp (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hrcr)] at hd2'
      exact Finset.mem_filter.mpr ⟨hc_pv, hd1', hd2'⟩
    have hch_ne_pr : ∀ z, z ≠ p → z ≠ r → S'.gateChildren z = S.gateChildren z := by
      intro z hzp hzr
      ext g
      simp only [S', fixPairedComplement, gateChildren, rerouteSemiGate, Finset.mem_filter]
      constructor
      · rintro ⟨hg, hl | hr_pin⟩
        · by_cases h1 : (S.gates g).left = some p
          · simp [h1, hr_def.symm, hzr.symm] at hl
          · simp only [h1, ↓reduceIte] at hl; exact ⟨hg, Or.inl hl⟩
        · by_cases h1 : (S.gates g).right = some p
          · simp [h1, hr_def.symm, hzr.symm] at hr_pin
          · simp only [h1, ↓reduceIte] at hr_pin; exact ⟨hg, Or.inr hr_pin⟩
      · rintro ⟨hg, hl | hr_pin⟩
        · exact ⟨hg, Or.inl (by simp [hl, hzp])⟩
        · exact ⟨hg, Or.inr (by simp [hr_pin, hzp])⟩
    refine ⟨S', hraw.1, hraw.2.1, hspec.2.2.2.1, rfl, rfl, hbase', rfl, rfl,
      hspec.2.2.2.2.2.1, rfl, hraw.2.2.1, hcheap_sub, hp_not_cheap, hr_not_cheap,
      fun z hzp hzr => hdeg_other z hzp (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hzr),
      hch_ne_pr,
      fun ht => by rw [hmf] at ht; simp at ht,
      fun ht => by rw [hmf] at ht; simp at ht,
      fun g hc => rerouteSemiGate_preserves_const_any hc,
      fun g hnl hnr => by
        cases hg_case : S.gates g
        dsimp [S', fixPairedComplement, rerouteSemiGate]
        rw [hg_case] at hnl hnr ⊢
        simp [hnl, hnr],
      fun hout_ne => by
        change (rerouteSemiOutput p (some r) 1 S.output).wire = S.output.wire
        rw [rerouteSemiOutput_wire]; simp [hout_ne],
      fun v hvr hout_ne => by
        change (rerouteSemiOutput p (some r) 1 S.output).wire ≠ some v
        rw [rerouteSemiOutput_wire]
        by_cases hc : S.output.wire = some p <;> simp [hc, hvr.symm, hout_ne],
      fun w hw' => ?_, hraw.2.2.2.1, hraw.2.2.2.2⟩
    rw [himp' w hw']
    have htar_ne : ∀ t ∈ (some r : Option ℕ), t ≠ p := by
      intro t ht; simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_ne_p
    refine ⟨substLin_apply_src p htar_ne _,
      fun ht => by rw [hmf] at ht; simp at ht,
      fun _ => by
        change S.wireImpulse w r + S.wireImpulse w p * substTargetVec p (some r) r = _
        have ht1 : substTargetVec p (some r) r = 1 := by
          dsimp [substTargetVec]
          rw [Finsupp.single_eq_of_ne hr_ne_p, Finsupp.single_eq_same, zero_add]
        rw [ht1, mul_one]
        exact hsum_pr (S.wireImpulse w),
      fun c hcp hcr => by
        change S.wireImpulse w c + S.wireImpulse w p * substTargetVec p (some r) c = _
        have ht0 : substTargetVec p (some r) c = 0 := by
          dsimp [substTargetVec]
          rw [Finsupp.single_eq_of_ne hcp, Finsupp.single_eq_of_ne hcr, zero_add]
        rw [ht0, mul_zero, add_zero]⟩

private lemma erase_sdiff_eq_sdiff_insert (A B : Finset ℕ) (p : ℕ) :
    A.erase p \ B = A \ insert p B := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
  tauto

private lemma erase_erase_sdiff_union_eq (A B C : Finset ℕ) (p r : ℕ) :
    (A.erase p).erase r \ (B ∪ C) = A \ (insert p B ∪ insert r C) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
  tauto

/-- **Multi-Pair Both-Active `Finset` Unroll (`bothActiveFinsetUnroll_exists`)**:
simultaneously unrolls an arbitrary subset `P ⊆ S.halfPairs ∩ S.bothActivePairedVars` according to
`mode : ℕ → PairUnrollMode` with **zero** ejections from `R`, cost at most `+3 |P|`, exact
closed-form `wireImpulse` coordinates, and `none`-pin creation on all zero-unrolled gate children. -/
theorem bothActiveFinsetUnroll_exists {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (P : Finset ℕ) (hP : P ⊆ S.halfPairs ∩ S.bothActivePairedVars)
    (mode : ℕ → PairUnrollMode) :
    ∃ S_mid : FairSemiCircuit n,
      S_mid.ComputesOnPairs f ∧
      S_mid.CheapSpanIndep R ∧
      S_mid.effDim = S.effDim ∧
      S_mid.params = S.params \ P.image (S.elimVar mode) ∧
      S_mid.auxVars = S.auxVars ∧
      S_mid.baseVars = S.baseVars \ P.image (S.elimVar mode) ∧
      S_mid.pairedVars =
        S.pairedVars \ (P.image (S.elimVar mode) ∪ P.image (S.survVar mode)) ∧
      S_mid.partner = S.partner ∧
      P.image (S.survVar mode) ⊆ S_mid.unpairedParams ∧
      Disjoint (P.image (S.survVar mode)) S.cheapCoords ∧
      S_mid.gateVars = S.gateVars ∧
      S_mid.u0Vars = S.u0Vars ∧
      S.cheapCoords ⊆ S_mid.cheapCoords ∧
      (∀ w ∈ R,
        projOn S.cheapCoords (S_mid.wireImpulse w) =
          projOn S.cheapCoords (S.wireImpulse w)) ∧
      (∀ z, z ∉ P.image (S.elimVar mode) → z ∉ P.image (S.survVar mode) →
        S_mid.gateChildren z = S.gateChildren z) ∧
      (∀ q ∈ P, (mode q).isZero = true →
        S_mid.gateChildren (S.survVar mode q) = S.gateChildren (S.survVar mode q)) ∧
      (∀ q ∈ P, (mode q).isZero = true →
        ∀ g ∈ S.gateChildren (S.elimVar mode q),
          (S_mid.gates g).left = none ∨ (S_mid.gates g).right = none) ∧
      (∀ g, ((S.gates g).left = none ∨ (S.gates g).right = none) →
        ((S_mid.gates g).left = none ∨ (S_mid.gates g).right = none)) ∧
      (∀ g,
        (∀ q ∈ P, (S.gates g).left ≠ some (S.elimVar mode q) ∧
          (S.gates g).right ≠ some (S.elimVar mode q)) →
        S_mid.gates g = S.gates g) ∧
      ((∀ q ∈ P, S.output.wire ≠ some (S.elimVar mode q)) →
        S_mid.output.wire = S.output.wire) ∧
      (∀ w ∈ S_mid.baseVars,
        (∀ q ∈ P,
          S_mid.wireImpulse w (S.elimVar mode q) = 0 ∧
          ((mode q).isZero = true →
            S_mid.wireImpulse w (S.survVar mode q) = S.wireImpulse w (S.survVar mode q)) ∧
          ((mode q).isZero = false →
            S_mid.wireImpulse w (S.survVar mode q) =
              S.wireImpulse w q + S.wireImpulse w (S.partner q))) ∧
        (∀ c, c ∉ P.image (S.elimVar mode) → c ∉ P.image (S.survVar mode) →
          S_mid.wireImpulse w c = S.wireImpulse w c)) ∧
      S_mid.psiPotential R ≤ S.psiPotential R + 3 * (P.card : ℤ) ∧
      S_mid.fullMeasure ≤ S.fullMeasure ∧
      (P.Nonempty → S_mid.fullMeasure < S.fullMeasure) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
      refine ⟨S, hcomp, hspan, rfl, by simp, rfl, by simp, by simp, rfl,
        by simp, by simp, rfl, rfl, Finset.Subset.refl _, fun _ _ => rfl,
        fun _ _ _ => rfl,
        fun _ h => by simp at h, fun _ h => by simp at h,
        fun _ hc => hc, fun _ _ => rfl, fun _ => rfl,
        fun _ _ => ⟨fun _ h => by simp at h, fun _ _ _ => rfl⟩,
        by simp, le_rfl, fun hne => (Finset.not_nonempty_empty hne).elim⟩
  | @insert q₀ P₀ hq₀_not ih =>
      have hq₀_mem := hP (Finset.mem_insert_self q₀ P₀)
      rcases Finset.mem_inter.mp hq₀_mem with ⟨hq₀_half, hq₀_ba⟩
      let p₀ := S.elimVar mode q₀
      let r₀ := S.survVar mode q₀
      have hq₀_pv : q₀ ∈ S.pairedVars := (Finset.mem_filter.mp hq₀_half).1
      have hdisj_q₀ : ∀ q ∈ P₀,
          Disjoint ({p₀, r₀} : Finset ℕ) ({S.elimVar mode q, S.survVar mode q} : Finset ℕ) := by
        intro q hq
        have hq_half : q ∈ S.halfPairs :=
          (Finset.mem_inter.mp (hP (Finset.mem_insert_of_mem hq))).1
        have hq_pv : q ∈ S.pairedVars := (Finset.mem_filter.mp hq_half).1
        have hne : q₀ ≠ q := fun h => hq₀_not (h ▸ hq)
        dsimp [p₀, r₀]
        rw [S.elimVar_survVar_pair_eq mode hq₀_pv, S.elimVar_survVar_pair_eq mode hq_pv]
        exact S.halfPairs_pair_disjoint hq₀_half hq_half hne
      have hne_pr : ∀ q ∈ P₀,
          S.elimVar mode q ≠ p₀ ∧ S.elimVar mode q ≠ r₀ ∧
          S.survVar mode q ≠ p₀ ∧ S.survVar mode q ≠ r₀ := by
        intro q hq
        have hd := Finset.disjoint_left.mp (hdisj_q₀ q hq)
        have hp₀_m : p₀ ∈ ({p₀, r₀} : Finset ℕ) := by simp
        have hr₀_m : r₀ ∈ ({p₀, r₀} : Finset ℕ) := by simp
        refine ⟨fun h => hd hp₀_m (by simp [h]),
          fun h => hd hr₀_m (by simp [h]),
          fun h => hd hp₀_m (by simp [h]),
          fun h => hd hr₀_m (by simp [h])⟩
      rcases S.bothActiveSingleMode_raw R hcomp hspan mode hq₀_half hq₀_ba with
        ⟨S₁, hcomp₁, hspan₁, heff₁, hpar₁, haux₁, hbase₁, hpv₁, hpart₁, hunp₁, hgv₁, hu0₁,
          hcheap₁, hp₀_nc, hr₀_nc, hdeg_ne₁, hch_ne₁, hch_r₀₁, hconst_p₀₁, hpres_c₁,
          hgate_same₁, hout_same₁, _, himp₁, hpsi₁, hmeas₁⟩
      have helim_eq : S₁.elimVar mode = S.elimVar mode := by
        funext q; unfold elimVar; rw [hpart₁]
      have hsurv_eq : S₁.survVar mode = S.survVar mode := by
        funext q; unfold survVar; rw [hpart₁, helim_eq]
      have hpair_disj_raw : ∀ q ∈ P₀,
          q ≠ p₀ ∧ q ≠ r₀ ∧ S.partner q ≠ p₀ ∧ S.partner q ≠ r₀ := by
        intro q hq
        have hq_half : q ∈ S.halfPairs :=
          (Finset.mem_inter.mp (hP (Finset.mem_insert_of_mem hq))).1
        have hd : Disjoint ({p₀, r₀} : Finset ℕ) ({q, S.partner q} : Finset ℕ) := by
          change Disjoint ({S.elimVar mode q₀, S.survVar mode q₀} : Finset ℕ) _
          rw [S.elimVar_survVar_pair_eq mode hq₀_pv]
          exact S.halfPairs_pair_disjoint hq₀_half hq_half (fun h => hq₀_not (h ▸ hq))
        have hdL := Finset.disjoint_left.mp hd
        have hp₀_m : p₀ ∈ ({p₀, r₀} : Finset ℕ) := by simp
        have hr₀_m : r₀ ∈ ({p₀, r₀} : Finset ℕ) := by simp
        exact ⟨fun h => hdL hp₀_m (by simp [h]),
          fun h => hdL hr₀_m (by simp [h]),
          fun h => hdL hp₀_m (by simp [h]),
          fun h => hdL hr₀_m (by simp [h])⟩
      have hP₀_sub₁ : P₀ ⊆ S₁.halfPairs ∩ S₁.bothActivePairedVars := by
        intro q hq
        rcases Finset.mem_inter.mp (hP (Finset.mem_insert_of_mem hq)) with ⟨hq_half, hq_ba⟩
        rcases Finset.mem_filter.mp hq_half with ⟨hq_pv, hq_lt⟩
        rcases Finset.mem_filter.mp hq_ba with ⟨_, hd1, hd2⟩
        rcases hpair_disj_raw q hq with ⟨hq_ne_p₀, hq_ne_r₀, hrq_ne_p₀, hrq_ne_r₀⟩
        have hq_pv₁ : q ∈ S₁.pairedVars := by
          rw [hpv₁]
          exact Finset.mem_erase.mpr ⟨hq_ne_r₀, Finset.mem_erase.mpr ⟨hq_ne_p₀, hq_pv⟩⟩
        refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hq_pv₁, hpart₁ ▸ hq_lt⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨hq_pv₁, ?_, ?_⟩
        · rwa [hdeg_ne₁ q hq_ne_p₀ hq_ne_r₀]
        · rw [hpart₁, hdeg_ne₁ (S.partner q) hrq_ne_p₀ hrq_ne_r₀]
          exact hd2
      rcases ih S₁ hcomp₁ hspan₁ hP₀_sub₁ with
        ⟨S_mid, hcomp_m, hspan_m, heff_m, hpar_m, haux_m, hbase_m, hpv_m, hpart_m, hunp_m,
          hdisj_c_m, hgv_m, hu0_m, hcheap_m, hprojR_m, hch_ne_m, hch_surv_m, hconst_m,
          hpres_c_m, hgate_same_m, hout_same_m, himp_m, hpsi_m, hmeas_le_m, _⟩
      clear ih
      rw [helim_eq] at hpar_m hbase_m hpv_m hch_ne_m hconst_m hgate_same_m hout_same_m himp_m
      rw [hsurv_eq] at hpv_m hunp_m hdisj_c_m hch_ne_m hch_surv_m himp_m
      have hr₀_not_elim₀ : r₀ ∉ P₀.image (S.elimVar mode) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
        exact (hne_pr q hq).2.1 heq
      have hr₀_not_surv₀ : r₀ ∉ P₀.image (S.survVar mode) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
        exact (hne_pr q hq).2.2.2 heq
      have hp₀_not_surv₀ : p₀ ∉ P₀.image (S.survVar mode) := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
        exact (hne_pr q hq).2.2.1 heq
      have hpar_all : S_mid.params = S.params \ (insert q₀ P₀).image (S.elimVar mode) := by
        rw [hpar_m, hpar₁, Finset.image_insert, erase_sdiff_eq_sdiff_insert]
      have hbase_all : S_mid.baseVars = S.baseVars \ (insert q₀ P₀).image (S.elimVar mode) := by
        rw [hbase_m, hbase₁, Finset.image_insert, erase_sdiff_eq_sdiff_insert]
      have hpv_all : S_mid.pairedVars =
          S.pairedVars \
            ((insert q₀ P₀).image (S.elimVar mode) ∪ (insert q₀ P₀).image (S.survVar mode)) := by
        rw [hpv_m, hpv₁, Finset.image_insert, Finset.image_insert, erase_erase_sdiff_union_eq]
      have hunp_all : (insert q₀ P₀).image (S.survVar mode) ⊆ S_mid.unpairedParams := by
        rw [Finset.image_insert]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx₀
        · have hr₀_unp₁ : r₀ ∈ S₁.unpairedParams := by
            rw [hunp₁]; exact Finset.mem_insert_self _ _
          have hr₀_par₁ : r₀ ∈ S₁.params := (Finset.mem_sdiff.mp hr₀_unp₁).1
          have hr₀_par_m : r₀ ∈ S_mid.params := by
            rw [hpar_m]; exact Finset.mem_sdiff.mpr ⟨hr₀_par₁, hr₀_not_elim₀⟩
          have hr₀_npv_m : r₀ ∉ S_mid.pairedVars := by
            rw [hpv_all]
            intro hm
            exact (Finset.mem_sdiff.mp hm).2
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
          exact Finset.mem_sdiff.mpr ⟨hr₀_par_m, hr₀_npv_m⟩
        · exact hunp_m hx₀
      have hdisj_c_all : Disjoint ((insert q₀ P₀).image (S.survVar mode)) S.cheapCoords := by
        rw [Finset.image_insert, Finset.disjoint_insert_left]
        exact ⟨hr₀_nc, Disjoint.mono_right hcheap₁ hdisj_c_m⟩
      have hprojR_all : ∀ w ∈ R,
          projOn S.cheapCoords (S_mid.wireImpulse w) = projOn S.cheapCoords (S.wireImpulse w) := by
        intro w hwR
        have hw_u0 : w ∈ S.u0Vars := hspan.1 hwR
        have hw_b₁ : w ∈ S₁.baseVars := by
          rw [← hu0₁] at hw_u0
          exact S₁.u0Vars_subset_baseVars hw_u0
        have h1 : projOn S.cheapCoords (S_mid.wireImpulse w) =
            projOn S.cheapCoords (S₁.wireImpulse w) := by
          have hm := hprojR_m w hwR
          have hc_eq : (projOn S.cheapCoords).comp (projOn S₁.cheapCoords) = projOn S.cheapCoords := by
            rw [projOn_comp, Finset.inter_eq_left.mpr hcheap₁]
          calc
            projOn S.cheapCoords (S_mid.wireImpulse w)
                = projOn S.cheapCoords (projOn S₁.cheapCoords (S_mid.wireImpulse w)) :=
                    (LinearMap.congr_fun hc_eq (S_mid.wireImpulse w)).symm
            _ = projOn S.cheapCoords (projOn S₁.cheapCoords (S₁.wireImpulse w)) := by rw [hm]
            _ = projOn S.cheapCoords (S₁.wireImpulse w) :=
                  LinearMap.congr_fun hc_eq (S₁.wireImpulse w)
        rw [h1]
        ext c
        rw [projOn_apply, projOn_apply]
        by_cases hc : c ∈ S.cheapCoords
        · have hcp₀ : c ≠ S.elimVar mode q₀ := fun h => hp₀_nc (h ▸ hc)
          have hcr₀ : c ≠ S.survVar mode q₀ := fun h => hr₀_nc (h ▸ hc)
          simp [hc, (himp₁ w hw_b₁).2.2.2 c hcp₀ hcr₀]
        · simp [hc]
      have hch_ne_all : ∀ z,
          z ∉ (insert q₀ P₀).image (S.elimVar mode) →
          z ∉ (insert q₀ P₀).image (S.survVar mode) →
          S_mid.gateChildren z = S.gateChildren z := by
        intro z hz_ne hz_ns
        rw [Finset.image_insert] at hz_ne hz_ns
        have hzp₀ : z ≠ p₀ := fun h => hz_ne (by simp [p₀, h])
        have hzr₀ : z ≠ r₀ := fun h => hz_ns (by simp [r₀, h])
        have hze₀ : z ∉ P₀.image (S.elimVar mode) := fun h => hz_ne (Finset.mem_insert_of_mem h)
        have hzs₀ : z ∉ P₀.image (S.survVar mode) := fun h => hz_ns (Finset.mem_insert_of_mem h)
        rw [hch_ne_m z hze₀ hzs₀, hch_ne₁ z hzp₀ hzr₀]
      have hch_surv_all : ∀ q ∈ insert q₀ P₀, (mode q).isZero = true →
          S_mid.gateChildren (S.survVar mode q) = S.gateChildren (S.survVar mode q) := by
        intro q hq hmz
        rcases Finset.mem_insert.mp hq with rfl | hq₀
        · rw [hch_ne_m r₀ hr₀_not_elim₀ hr₀_not_surv₀, hch_r₀₁ hmz]
        · rw [hch_surv_m q hq₀ hmz,
            hch_ne₁ (S.survVar mode q) (hne_pr q hq₀).2.2.1 (hne_pr q hq₀).2.2.2]
      have hconst_all : ∀ q ∈ insert q₀ P₀, (mode q).isZero = true →
          ∀ g ∈ S.gateChildren (S.elimVar mode q),
            (S_mid.gates g).left = none ∨ (S_mid.gates g).right = none := by
        intro q hq hmz g hg_ch
        rcases Finset.mem_insert.mp hq with rfl | hq₀
        · exact hpres_c_m g (hconst_p₀₁ hmz g hg_ch)
        · have hg_ch₁ : g ∈ S₁.gateChildren (S.elimVar mode q) := by
            rwa [hch_ne₁ (S.elimVar mode q) (hne_pr q hq₀).1 (hne_pr q hq₀).2.1]
          exact hconst_m q hq₀ hmz g hg_ch₁
      have hgate_same_all : ∀ g,
          (∀ q ∈ insert q₀ P₀, (S.gates g).left ≠ some (S.elimVar mode q) ∧
            (S.gates g).right ≠ some (S.elimVar mode q)) →
          S_mid.gates g = S.gates g := by
        intro g hpins
        have hp₀_pin := hpins q₀ (Finset.mem_insert_self _ _)
        have hsame₁ : S₁.gates g = S.gates g := hgate_same₁ g hp₀_pin.1 hp₀_pin.2
        rw [hgate_same_m g (fun q hq => by rw [hsame₁]; exact hpins q (Finset.mem_insert_of_mem hq)),
          hsame₁]
      have hout_same_all :
          (∀ q ∈ insert q₀ P₀, S.output.wire ≠ some (S.elimVar mode q)) →
          S_mid.output.wire = S.output.wire := by
        intro houts
        have hout₁ : S₁.output.wire = S.output.wire :=
          hout_same₁ (houts q₀ (Finset.mem_insert_self _ _))
        rw [hout_same_m (fun q hq => by rw [hout₁]; exact houts q (Finset.mem_insert_of_mem hq)),
          hout₁]
      have himp_all : ∀ w ∈ S_mid.baseVars,
          (∀ q ∈ insert q₀ P₀,
            S_mid.wireImpulse w (S.elimVar mode q) = 0 ∧
            ((mode q).isZero = true →
              S_mid.wireImpulse w (S.survVar mode q) = S.wireImpulse w (S.survVar mode q)) ∧
            ((mode q).isZero = false →
              S_mid.wireImpulse w (S.survVar mode q) =
                S.wireImpulse w q + S.wireImpulse w (S.partner q))) ∧
          (∀ c, c ∉ (insert q₀ P₀).image (S.elimVar mode) →
            c ∉ (insert q₀ P₀).image (S.survVar mode) →
            S_mid.wireImpulse w c = S.wireImpulse w c) := by
        intro w hw_m
        have hw₁ : w ∈ S₁.baseVars := by
          rw [hbase_m] at hw_m; exact (Finset.mem_sdiff.mp hw_m).1
        rcases himp_m w hw_m with ⟨hP₀_imp, hrest_m⟩
        rcases himp₁ w hw₁ with ⟨himp₁_p₀, himp₁_r₀_z, himp₁_r₀_c, himp₁_other⟩
        refine ⟨?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq₀
          · have hp₀_not_elim₀ : p₀ ∉ P₀.image (S.elimVar mode) := by
              intro hm
              rcases Finset.mem_image.mp hm with ⟨q', hq', heq⟩
              exact (hne_pr q' hq').1 heq
            have hmid_p₀ : S_mid.wireImpulse w p₀ = S₁.wireImpulse w p₀ :=
              hrest_m p₀ hp₀_not_elim₀ hp₀_not_surv₀
            have hmid_r₀ : S_mid.wireImpulse w r₀ = S₁.wireImpulse w r₀ :=
              hrest_m r₀ hr₀_not_elim₀ hr₀_not_surv₀
            refine ⟨hmid_p₀.trans himp₁_p₀,
              fun hz => hmid_r₀.trans (himp₁_r₀_z hz),
              fun hc => hmid_r₀.trans (himp₁_r₀_c hc)⟩
          · rcases hP₀_imp q hq₀ with ⟨h1, h2, h3⟩
            rcases hpair_disj_raw q hq₀ with ⟨hq_ne_p₀, hq_ne_r₀, hrq_ne_p₀, hrq_ne_r₀⟩
            refine ⟨h1,
              fun hz => (h2 hz).trans
                (himp₁_other _ (hne_pr q hq₀).2.2.1 (hne_pr q hq₀).2.2.2),
              fun hc => by
                rw [h3 hc, hpart₁,
                  himp₁_other q hq_ne_p₀ hq_ne_r₀,
                  himp₁_other (S.partner q) hrq_ne_p₀ hrq_ne_r₀]⟩
        · intro c hc_ne hc_ns
          rw [Finset.image_insert] at hc_ne hc_ns
          have hcp₀ : c ≠ p₀ := fun h => hc_ne (by simp [p₀, h])
          have hcr₀ : c ≠ r₀ := fun h => hc_ns (by simp [r₀, h])
          have hce₀ : c ∉ P₀.image (S.elimVar mode) := fun h => hc_ne (Finset.mem_insert_of_mem h)
          have hcs₀ : c ∉ P₀.image (S.survVar mode) := fun h => hc_ns (Finset.mem_insert_of_mem h)
          rw [hrest_m c hce₀ hcs₀, himp₁_other c hcp₀ hcr₀]
      have hcard_ins : (insert q₀ P₀).card = P₀.card + 1 :=
        Finset.card_insert_of_notMem hq₀_not
      have hpsi_all :
          S_mid.psiPotential R ≤ S.psiPotential R + 3 * ((insert q₀ P₀).card : ℤ) := by
        rw [hcard_ins]
        push_cast
        linarith
      exact ⟨S_mid, hcomp_m, hspan_m, heff_m.trans heff₁, hpar_all, haux_m.trans haux₁,
        hbase_all, hpv_all, hpart_m.trans hpart₁, hunp_all, hdisj_c_all, hgv_m.trans hgv₁,
        hu0_m.trans hu0₁, Finset.Subset.trans hcheap₁ hcheap_m, hprojR_all,
        hch_ne_all, hch_surv_all, hconst_all,
        fun g hc => hpres_c_m g (hpres_c₁ g hc),
        hgate_same_all, hout_same_all, himp_all, hpsi_all,
        le_of_lt (lt_of_le_of_lt hmeas_le_m hmeas₁),
        fun _ => lt_of_le_of_lt hmeas_le_m hmeas₁⟩

/-- **Combined Multi-Pair Unroll + Two-Phase Gate Cascade + Batch Born-`U₀` Credit
(`bothActiveFinsetUnroll_cascade_psi_step`)**:
given `S_mid` produced by `bothActiveFinsetUnroll_exists` on `P ⊆ S.halfPairs ∩ S.bothActivePairedVars`
and any pure-constant gate set `K₀ ⊆ S_mid.gateVars` and `none`-pin gate set `K_pin ⊆ S_mid.gateVars`,
deletes `K_all := K₀ ∪ K_pin ∪ K₀.biUnion S_mid.gateChildren` and cashes all gate-isolated surviving
partners `B := (P.image (S.survVar mode)) ∩ S₂.u0Vars` simultaneously in `R' := R ∪ B`, yielding
`S₂.CheapSpanIndep (R ∪ B)` and
`S₂.psiPotential (R ∪ B) + |K_all| + |B| ≤ S.psiPotential R + 3 * |P|`. -/
theorem bothActiveFinsetUnroll_cascade_psi_step {n : ℕ}
    (S S_mid : FairSemiCircuit n) (R P : Finset ℕ) (mode : ℕ → PairUnrollMode)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hspan : S.CheapSpanIndep R)
    (hP : P ⊆ S.halfPairs ∩ S.bothActivePairedVars)
    (hcomp_m : S_mid.ComputesOnPairs f)
    (hu0_m : S_mid.u0Vars = S.u0Vars)
    (hcheap_m : S.cheapCoords ⊆ S_mid.cheapCoords)
    (hprojR_m : ∀ w ∈ R,
      projOn S.cheapCoords (S_mid.wireImpulse w) = projOn S.cheapCoords (S.wireImpulse w))
    (hunp_m : P.image (S.survVar mode) ⊆ S_mid.unpairedParams)
    (hdisj_c_m : Disjoint (P.image (S.survVar mode)) S.cheapCoords)
    (hpsi_m : S_mid.psiPotential R ≤ S.psiPotential R + 3 * (P.card : ℤ))
    (hmeas_le_m : S_mid.fullMeasure ≤ S.fullMeasure)
    (hmeas_lt_m : P.Nonempty → S_mid.fullMeasure < S.fullMeasure)
    (K₀ K_pin : Finset ℕ)
    (hK₀_sub : K₀ ⊆ S_mid.gateVars)
    (hK₀_val : ∀ g ∈ K₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S_mid.inPairZeroSet u → S_mid.evalVar u g = γ)
    (hKpin_sub : K_pin ⊆ S_mid.gateVars)
    (hKpin_const : ∀ g ∈ K_pin, (S_mid.gates g).left = none ∨ (S_mid.gates g).right = none) :
    let K_all := K₀ ∪ K_pin ∪ K₀.biUnion S_mid.gateChildren
    ∃ (S₂ : FairSemiCircuit n) (B : Finset ℕ),
      S₂.ComputesOnPairs f ∧
      B = P.image (S.survVar mode) ∩ S₂.u0Vars ∧
      S₂.CheapSpanIndep (R ∪ B) ∧
      (∀ q ∈ P, S_mid.output.wire ≠ some (S.survVar mode q) →
        S_mid.gateChildren (S.survVar mode q) ⊆ K₀ → S.survVar mode q ∈ B) ∧
      S₂.psiPotential (R ∪ B) + (K_all.card : ℤ) + (B.card : ℤ) ≤
        S.psiPotential R + 3 * (P.card : ℤ) ∧
      S₂.fullMeasure ≤ S.fullMeasure ∧
      ((P.Nonempty ∨ K_all.Nonempty) → S₂.fullMeasure < S.fullMeasure) := by
  classical
  intro K_all
  rcases S_mid.deletePureAndConstGates_exists hcomp_m K₀ K_pin
      hK₀_sub hK₀_val hKpin_sub hKpin_const with
    ⟨S₂, hcomp₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂, _, hcard₂, hdeg0₂, hiso₂,
      hmeas_le₂, hmeas_lt₂⟩
  let B : Finset ℕ := P.image (S.survVar mode) ∩ S₂.u0Vars
  have hR_u0_m : R ⊆ S_mid.u0Vars := hu0_m.symm ▸ hspan.1
  have hunp_eq : S₂.unpairedParams = S_mid.unpairedParams := by
    unfold unpairedParams; rw [hpar₂, hpv₂]
  have hB_unp₂ : B ⊆ S₂.unpairedParams := by
    rw [hunp_eq]
    exact Finset.Subset.trans Finset.inter_subset_left hunp_m
  have hB_born : B ⊆ S₂.u0Vars \ S_mid.u0Vars := by
    intro b hb
    rcases Finset.mem_inter.mp hb with ⟨hb_img, hb_u0₂⟩
    refine Finset.mem_sdiff.mpr ⟨hb_u0₂, ?_⟩
    rw [hu0_m]
    intro hb_u0_S
    rcases Finset.mem_image.mp hb_img with ⟨q, hqP, rfl⟩
    have hq_ba : q ∈ S.bothActivePairedVars := (Finset.mem_inter.mp (hP hqP)).2
    have hr_pv : S.survVar mode q ∈ S.pairedVars :=
      (Finset.mem_filter.mp (S.survVar_mem_bothActive mode hq_ba)).1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_u0_S).1).2 hr_pv
  rcases born_u0_batch_credit S_mid S₂ R B hpar₂ hpv₂
      (fun p _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂ hR_u0_m hB_born with
    ⟨hu0_sub₂, hcheap_sub₂, _, _, _, _, _, hbatch⟩
  have hli_S₂_old :
      LinearIndependent (ZMod 2) (fun x : R => projOn S.cheapCoords (S₂.wireImpulse x.1)) := by
    have hfun_eq :
        (fun x : R => projOn S.cheapCoords (S₂.wireImpulse x.1)) =
        (fun x : R => projOn S.cheapCoords (S.wireImpulse x.1)) := by
      ext x c
      have hx_base_m : x.1 ∈ S_mid.baseVars :=
        S_mid.u0Vars_subset_baseVars (hR_u0_m x.2)
      rw [himp₂ x.1 hx_base_m, hprojR_m x.1 x.2]
    rw [hfun_eq]
    exact hspan.2
  have hspan_RB : S₂.CheapSpanIndep (R ∪ B) :=
    S₂.cheapSpanIndep_union_unpaired_sdiff S.cheapCoords R B
      (Finset.Subset.trans hcheap_m hcheap_sub₂)
      (Finset.Subset.trans hR_u0_m hu0_sub₂)
      hli_S₂_old
      hB_unp₂
      Finset.inter_subset_right
      (Disjoint.mono_left Finset.inter_subset_left hdisj_c_m)
  have hiso_in_B :
      ∀ q ∈ P, S_mid.output.wire ≠ some (S.survVar mode q) →
        S_mid.gateChildren (S.survVar mode q) ⊆ K₀ → S.survVar mode q ∈ B := by
    intro q hqP hout_ne hsub_K₀
    let r := S.survVar mode q
    have hr_img : r ∈ P.image (S.survVar mode) := Finset.mem_image_of_mem _ hqP
    have hr_unp_m : r ∈ S_mid.unpairedParams := hunp_m hr_img
    have hr_par_m : r ∈ S_mid.params := (Finset.mem_sdiff.mp hr_unp_m).1
    have hr_npv_m : r ∉ S_mid.pairedVars := (Finset.mem_sdiff.mp hr_unp_m).2
    have hr_base_m : r ∈ S_mid.baseVars := Finset.mem_union_left _ hr_par_m
    have hdeg_r₂ : S₂.gateOutDeg r = 0 := hiso₂ r hr_base_m hout_ne hsub_K₀
    have hr_u0₂ : r ∈ S₂.u0Vars := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hpv₂ ▸ hr_npv_m⟩, hdeg_r₂⟩
      exact Finset.mem_union_left _ (hpar₂ ▸ hr_par_m)
    exact Finset.mem_inter.mpr ⟨hr_img, hr_u0₂⟩
  have hmeas_lt_all : (P.Nonempty ∨ K_all.Nonempty) → S₂.fullMeasure < S.fullMeasure := by
    rintro (hPn | hKn)
    · exact lt_of_le_of_lt hmeas_le₂ (hmeas_lt_m hPn)
    · exact lt_of_lt_of_le (hmeas_lt₂ hKn) hmeas_le_m
  refine ⟨S₂, B, hcomp₂, rfl, hspan_RB, hiso_in_B, ?_, le_trans hmeas_le₂ hmeas_le_m, hmeas_lt_all⟩
  dsimp only [K_all] at hcard₂ ⊢
  omega

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions

