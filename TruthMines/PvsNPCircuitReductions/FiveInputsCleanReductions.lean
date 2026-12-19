import TruthMines.PvsNPCircuitReductions.LiveRankAndCheapSpan

/-!
# Clean Reduction Monotonicity, Structural Normalizers, and Born-`U₀` Cashing for `Ψ`

Establishes exact `CheapSpanIndep` preservation, `psiPotential` monotonicity, and strict
`fullMeasure` descent across the clean gate-and-equation reduction suite of our `(12, 8, 5)`
calculus:

1. **Universal Zero-Degree Preservation Master Theorem
   (`psiPotential_sub_gates_le_of_same_base_sub_eqRow`)**:
   proves that any transformation preserving `(params, pairedVars, partner, auxVars)` while
   shrinking or preserving `eqRowSpace` and preserving zero gate-out-degree on `baseVars`
   monotonically increases `u0Vars`, `cheapCoords`, `kFree`, and `qHomFree`, decreases `eLive`,
   preserves `CheapSpanIndep R` without pruning, and satisfies
   `Ψ(S', R) - |G(S')| ≤ Ψ(S, R) - |G(S)|`.
2. **Gate-Layer Clean Reductions & Normalizers**:
   proves `Ψ`-monotonicity and `CheapSpanIndep` preservation for `commuteSemiGate`,
   `samePairLinearize`, `rotateXorGate`, `deleteUnusedGate` (`ΔΨ ≤ -1`), `deleteSingleInputGate`
   (`ΔΨ ≤ -1`), `moveAffineGate` (`ΔΨ ≤ 0`), `moveSamePairGate` (`ΔΨ ≤ 0`), and
   `extractRotatedXorGate` (`ΔΨ ≤ 0`).
3. **Equation-Layer Isolated Deletion & Born-`U₀` Cashing**:
   proves `deleteIsolatedAuxEquation_psi_step` (`R' = R.erase vElim`, `ΔΨ ≤ 0`) and the exact
   rank-nullity cashing theorem `psiPotential_insert_born_u0` (`Ψ(S, insert w R) + 1 = Ψ(S, R)`).
4. **Zero-Delta Parameter Reparameterizations**:
   proves exact `Ψ`-invariance, `fullMeasure`-invariance, and `CheapSpanIndep` preservation for
   `complementUnpairedParam` (`complementUnpairedParam_psi_eq`) and parameter-auxiliary exchange
   `swapParamAux` (`swapParamAux_psi_eq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwoClean : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Column-Union Rank Bound and Zero-Degree Preservation Master Theorem -/

/-- Subadditivity of column-restricted equation rank under adjoining new columns:
`rkOn S (C₁ ∪ C₂) ≤ (C₂ \ C₁).card + rkOn S C₁`. -/
lemma rkOn_union_le {n : ℕ} (S : FairSemiCircuit n) (C₁ C₂ : Finset ℕ) :
    S.rkOn (C₁ ∪ C₂) ≤ (C₂ \ C₁).card + S.rkOn C₁ := by
  let D : Finset ℕ := C₂ \ C₁
  let U : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := S.eqRowSpace.map (projOn (C₁ ∪ C₂))
  have hU_fd : Module.Finite (ZMod 2) U :=
    finiteDimensional_of_le_range_projOn (C₁ ∪ C₂) U (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hrn := finrank_map_add_finrank_inf_ker U (projOn D)
  have hmap_le : Module.finrank (ZMod 2) (U.map (projOn D)) ≤ D.card := by
    have hsub : U.map (projOn D) ≤ LinearMap.range (projOn D) := by
      rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
    have : Module.Finite (ZMod 2) (LinearMap.range (projOn D)) :=
      (finiteDimensional_range_projOn D).1
    exact le_trans (Submodule.finrank_mono hsub) (finiteDimensional_range_projOn D).2
  have hker_le : U ⊓ LinearMap.ker (projOn D) ≤ S.eqRowSpace.map (projOn C₁) := by
    rintro y ⟨⟨v, hv_eq, rfl⟩, hy_ker⟩
    refine ⟨v, hv_eq, ?_⟩
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hz1 : z ∈ C₁
    · simp [hz1, Finset.mem_union_left C₂ hz1]
    · by_cases hz2 : z ∈ C₂
      · have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨hz2, hz1⟩
        have hz0 : projOn (C₁ ∪ C₂) v z = 0 := (mem_ker_projOn_iff D _).mp hy_ker z hzD
        rw [projOn_apply] at hz0
        simpa [hz1, Finset.mem_union_right C₁ hz2] using hz0.symm
      · simp [hz1, hz2]
  have hfd_C1 : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn C₁)) :=
    finiteDimensional_of_le_range_projOn C₁ _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  have hker_dim := Submodule.finrank_mono hker_le
  unfold rkOn
  dsimp [U, D] at hrn hmap_le hker_dim
  omega

/-- Growing the coordinate projection set from `C₁` to `C₂ ⊇ C₁` preserves linear independence. -/
lemma linearIndependent_projOn_mono {ι : Type*} {C₁ C₂ : Finset ℕ}
    (hsub : C₁ ⊆ C₂) {f : ι → ℕ →₀ ZMod 2}
    (hli : LinearIndependent (ZMod 2) (fun i => projOn C₁ (f i))) :
    LinearIndependent (ZMod 2) (fun i => projOn C₂ (f i)) := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hsum
  apply hli s g
  have happly : projOn C₁ (∑ i ∈ s, g i • projOn C₂ (f i)) = 0 := by
    rw [hsum, map_zero]
  rw [map_sum] at happly
  have hcomp_eq : ∀ i ∈ s,
      projOn C₁ (g i • projOn C₂ (f i)) = g i • projOn C₁ (f i) := by
    intro i _
    rw [map_smul]
    congr 1
    change ((projOn C₁).comp (projOn C₂)) (f i) = projOn C₁ (f i)
    rw [projOn_comp, Finset.inter_eq_left.mpr hsub]
  rw [Finset.sum_congr rfl hcomp_eq] at happly
  exact happly

/-- **Universal Zero-Degree Preservation Master Theorem**:
whenever `S'` shares `(params, pairedVars, partner on pairedVars, auxVars)` with `S`, satisfies
`S'.eqRowSpace ≤ S.eqRowSpace`, and never turns a zero-`gateOutDeg` base wire into a positive-degree
wire, `u0Vars`, `cheapCoords`, `kFree`, and `qHomFree` can only grow while `eLive R` can only
shrink, preserving `CheapSpanIndep R` and decreasing `Ψ(·, R) - |G(·)|`. -/
theorem psiPotential_sub_gates_le_of_same_base_sub_eqRow {n : ℕ}
    (S S' : FairSemiCircuit n) (R : Finset ℕ)
    (hparams : S'.params = S.params)
    (hpaired : S'.pairedVars = S.pairedVars)
    (hpartner : ∀ p ∈ S.pairedVars, S'.partner p = S.partner p)
    (haux : S'.auxVars = S.auxVars)
    (heq_le : S'.eqRowSpace ≤ S.eqRowSpace)
    (hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0) :
    S.u0Vars ⊆ S'.u0Vars ∧
    S.cheapCoords ⊆ S'.cheapCoords ∧
    ((∀ w ∈ R, S'.wireImpulse w = S.wireImpulse w) → S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S.kFree ≤ S'.kFree ∧
    S.qHomFree ≤ S'.qHomFree ∧
    S'.eLive R ≤ S.eLive R ∧
    S'.psiPotential R - (S'.gateVars.card : ℤ) ≤
      S.psiPotential R - (S.gateVars.card : ℤ) := by
  have hbase : S'.baseVars = S.baseVars := by
    unfold baseVars; rw [hparams, haux]
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_sdiff, hv_deg⟩
    rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_base, hv_np⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbase ▸ hv_base, hpaired ▸ hv_np⟩, ?_⟩
    exact hdeg0 v hv_base hv_deg
  have hlive_sub : S'.liveVars ⊆ S.liveVars := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hv_b', hv_not_u0'⟩
    exact Finset.mem_sdiff.mpr ⟨hbase ▸ hv_b', fun hu0 => hv_not_u0' (hu0_sub hu0)⟩
  have hba_sub : S'.bothActivePairedVars ⊆ S.bothActivePairedVars := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_pv', hd1', hd2'⟩
    have hv_pv : v ∈ S.pairedVars := hpaired ▸ hv_pv'
    have hpart_eq : S'.partner v = S.partner v := hpartner v hv_pv
    rw [hpart_eq] at hd2'
    have hv_base : v ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hv_pv)
    have hrv_base : S.partner v ∈ S.baseVars :=
      Finset.mem_union_left _ (S.paired_sub (S.partner_mem v hv_pv))
    refine Finset.mem_filter.mpr ⟨hv_pv, ?_, ?_⟩
    · by_contra hlt
      have h0 : S.gateOutDeg v = 0 := by omega
      have h0' := hdeg0 v hv_base h0
      omega
    · by_contra hlt
      have h0 : S.gateOutDeg (S.partner v) = 0 := by omega
      have h0' := hdeg0 (S.partner v) hrv_base h0
      omega
  have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvp, hv_nba⟩
    exact Finset.mem_sdiff.mpr ⟨hparams ▸ hvp, fun hba' => hv_nba (hba_sub hba')⟩
  have hspan_pres :
      (∀ w ∈ R, S'.wireImpulse w = S.wireImpulse w) →
        S.CheapSpanIndep R → S'.CheapSpanIndep R := by
    intro himp ⟨hR_u0, hli⟩
    refine ⟨Finset.Subset.trans hR_u0 hu0_sub, ?_⟩
    have hli' := linearIndependent_projOn_mono hcheap_sub hli
    have hfun_eq :
        (fun w : R => projOn S'.cheapCoords (S'.wireImpulse w.1)) =
        (fun w : R => projOn S'.cheapCoords (S.wireImpulse w.1)) := by
      ext w z
      rw [himp w.1 w.2]
    rwa [hfun_eq]
  have hkfree_le : S.kFree ≤ S'.kFree := by
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_u := S'.rkOn_union_le S.u0Vars S'.u0Vars
    rw [hunion] at hrk_u
    have hrk_old_le : S'.rkOn S.u0Vars ≤ S.rkOn S.u0Vars := by
      unfold rkOn
      have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0Vars)) :=
        finiteDimensional_of_le_range_projOn S.u0Vars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
      exact Submodule.finrank_mono (Submodule.map_mono heq_le)
    have hcard_u : (S'.u0Vars \ S.u0Vars).card + S.u0Vars.card = S'.u0Vars.card :=
      Finset.card_sdiff_add_card_eq_card hu0_sub
    have hrk0_bound := S.rk0_le_card_u0Vars
    unfold kFree rk0 at hrk0_bound ⊢
    omega
  have hhalf_eq : S'.halfPairs = S.halfPairs := by
    ext p
    simp only [halfPairs, Finset.mem_filter, hpaired]
    constructor
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp] at hlt; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp]; exact ⟨hp, hlt⟩
  have hnumPairs_eq : S'.numPairs = S.numPairs := by
    unfold numPairs; rw [hhalf_eq]
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro p hp
    unfold homFreeHalfPairs at hp ⊢
    classical
    rcases Finset.mem_filter.mp hp with ⟨hp_half, hd1, hd2, hquot0⟩
    have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_half).1
    have hr_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp_pv
    have hpart_eq : S'.partner p = S.partner p := hpartner p hp_pv
    have hp_base : p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hp_pv)
    have hr_base : S.partner p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hr_pv)
    refine Finset.mem_filter.mpr ⟨hhalf_eq ▸ hp_half, hdeg0 p hp_base hd1, ?_, ?_⟩
    · rw [hpart_eq]; exact hdeg0 (S.partner p) hr_base hd2
    · rintro _ ⟨v, ⟨hv_eq', hv_ker'⟩, rfl⟩
      have hv_eq : v ∈ S.eqRowSpace := heq_le hv_eq'
      have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) :=
        ker_projOn_antitone hu0_sub hv_ker'
      have hy_old : projOn S.liveVars v ∈ S.quotLiveSpace S.u0Vars :=
        ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
      rcases hquot0 _ hy_old with ⟨hyp, hyr⟩
      have hp_live' : p ∈ S'.liveVars := by
        refine Finset.mem_sdiff.mpr ⟨hbase.symm ▸ hp_base, ?_⟩
        intro hu0'
        exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2) (hpaired.symm ▸ hp_pv)
      have hr_live' : S.partner p ∈ S'.liveVars := by
        refine Finset.mem_sdiff.mpr ⟨hbase.symm ▸ hr_base, ?_⟩
        intro hu0'
        exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2) (hpaired.symm ▸ hr_pv)
      rw [hpart_eq, projOn_apply, projOn_apply]
      rw [projOn_apply] at hyp hyr
      simp only [hlive_sub hp_live', hlive_sub hr_live', ↓reduceIte] at hyp hyr
      simp [hp_live', hr_live', hyp, hyr]
  have helive_le : S'.eLive R ≤ S.eLive R := by
    unfold eLive
    have hmap_sub : S'.quotLiveSpace R ≤ (S.quotLiveSpace R).map (projOn S'.liveVars) := by
      unfold quotLiveSpace
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr hlive_sub]
      exact Submodule.map_mono (inf_le_inf_right _ heq_le)
    have hfd1 : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hfd2 : Module.Finite (ZMod 2) ((S.quotLiveSpace R).map (projOn S'.liveVars)) :=
      finiteDimensional_of_le_range_projOn S'.liveVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    exact le_trans (Submodule.finrank_mono hmap_sub)
      (Submodule.finrank_map_le (projOn S'.liveVars) (S.quotLiveSpace R))
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := by
    unfold unpairedParams; rw [hparams, hpaired]
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hqhf_bound := S.qHomFree_le_numPairs
  have hqhf_bound' := S'.qHomFree_le_numPairs
  refine ⟨hu0_sub, hcheap_sub, hspan_pres, hkfree_le, hqhf_le, helive_le, ?_⟩
  unfold psiPotential
  omega

/-! ## Section B: Gate-Layer Clean Reductions and Structural Normalizers -/

/-- Any vector in `S.eqRowSpace` vanishing on all `S.auxVars` is identically `0`. -/
lemma eq_zero_of_mem_eqRowSpace_of_aux_zero {n : ℕ} (S : FairSemiCircuit n)
    {v : ℕ →₀ ZMod 2} (hv : v ∈ S.eqRowSpace) (haux0 : ∀ w ∈ S.auxVars, v w = 0) :
    v = 0 := by
  rw [S.eqRowSpace_eq_span_auxImpulseRow.1] at hv
  have hmem_range :
      v ∈ Submodule.span (ZMod 2) (Set.range fun w : S.auxVars => S.auxImpulseRow w.1) := by
    have hrng : (Set.range fun w : S.auxVars => S.auxImpulseRow w.1) =
        ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
      ext y
      simp only [Set.mem_range, Subtype.exists, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, rfl⟩
    rwa [hrng]
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_range with ⟨c, rfl⟩
  suffices hc0 : c = 0 by
    simp [hc0]
  ext w
  have hval := haux0 w.1 w.2
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hval
  by_cases hw_supp : w ∈ c.support
  · rw [Finset.sum_eq_single w] at hval
    · rw [S.auxImpulseRow_apply w.2 w.1] at hval
      simpa using hval
    · intro j _ hjw
      have hne : w.1 ≠ j.1 := fun h => hjw (Subtype.ext h.symm)
      have hw_not_p : w.1 ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp w.2
      rw [S.auxImpulseRow_apply j.2 w.1]
      simp [hne, hw_not_p]
    · intro hnot; exact (hnot hw_supp).elim
  · exact Finsupp.notMem_support_iff.mp hw_supp

/-- Whenever `S'` has the same `params`, `S.auxVars ⊆ S'.auxVars` with `(S'.auxVars \ S.auxVars)`
disjoint from `S.baseVars`, and `S.eqRowSpace ≤ S'.eqRowSpace`, `wireImpulse` is preserved on all
`w ∈ S.baseVars`. -/
lemma wireImpulse_eq_of_eqRowSpace_mono {n : ℕ} (S S' : FairSemiCircuit n)
    (hparams : S'.params = S.params)
    (haux_sub : S.auxVars ⊆ S'.auxVars)
    (_hnew_disj : ∀ z ∈ S'.auxVars, z ∉ S.auxVars → z ∉ S.baseVars)
    (heq_mono : S.eqRowSpace ≤ S'.eqRowSpace) :
    ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w := by
  have hhom : ∀ z ∈ S.auxVars, ∀ p ∈ S.params, S'.homImpulse p z = S.homImpulse p z := by
    intro z hz p hp
    have hz' : z ∈ S'.auxVars := haux_sub hz
    let δ : ℕ →₀ ZMod 2 := S'.auxImpulseRow z + S.auxImpulseRow z
    have hδ_mem : δ ∈ S'.eqRowSpace :=
      Submodule.add_mem _ (S'.auxImpulseRow_mem_eqRowSpace hz')
        (heq_mono (S.auxImpulseRow_mem_eqRowSpace hz))
    have hδ_zero : δ = 0 := by
      apply S'.eq_zero_of_mem_eqRowSpace_of_aux_zero hδ_mem
      intro w hw'
      change S'.auxImpulseRow z w + S.auxImpulseRow z w = 0
      rw [S'.auxImpulseRow_apply hz' w, S.auxImpulseRow_apply hz w]
      by_cases hwz : w = z
      · subst hwz; simp only [↓reduceIte]; exact zmod_two_add_self 1
      · have hw_not_p' : w ∉ S'.params := fun hwp =>
          Finset.disjoint_left.mp S'.disj_params_aux hwp hw'
        have hw_not_p : w ∉ S.params := hparams ▸ hw_not_p'
        simp [hwz, hw_not_p', hw_not_p]
    have hval : S'.auxImpulseRow z p + S.auxImpulseRow z p = 0 := by
      change δ p = 0
      rw [hδ_zero]; rfl
    have hpz : p ≠ z := fun h => Finset.disjoint_left.mp S.disj_params_aux (h ▸ hp) hz
    have hp' : p ∈ S'.params := hparams.symm ▸ hp
    rw [S'.auxImpulseRow_apply hz' p, S.auxImpulseRow_apply hz p] at hval
    simp only [hpz, hp', hp, ↓reduceIte] at hval
    have hadd := congrArg (fun t => t + S.homImpulse p z) hval
    rwa [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
  intro w hw
  ext p
  rw [S'.wireImpulse_apply, S.wireImpulse_apply, hparams]
  by_cases hpp : p ∈ S.params
  · simp only [hpp, ↓reduceIte]
    rcases Finset.mem_union.mp hw with hwp | hwa
    · simp [hwp]
    · have hnotp : w ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hwa
      simp [hnotp, hwa, haux_sub hwa, hhom w hwa p hpp]
  · simp [hpp]

/-- `commuteSemiGate` preserves `CheapSpanIndep`, `psiPotential`, and `fullMeasure` identically. -/
theorem commuteSemiGate_psi_eq {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) (gSwap : ℕ) :
    let S' := S.commuteSemiGate gSwap
    (S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S'.psiPotential R = S.psiPotential R ∧
    S'.fullMeasure = S.fullMeasure := by
  intro S'
  have hdeg_iff : ∀ v : ℕ, S'.gateOutDeg v = 0 ↔ S.gateOutDeg v = 0 := by
    intro v
    rw [S'.gateOutDeg_eq_zero_iff, S.gateOutDeg_eq_zero_iff]
    have hch : S'.gateChildren v = S.gateChildren v := by
      ext g
      simp only [S', commuteSemiGate, gateChildren, Finset.mem_filter]
      by_cases hgs : g = gSwap
      · subst hgs; simp [or_comm]
      · simp [hgs]
    rw [hch]
    rfl
  have himp1 : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have h1 := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl (fun v _ h0 => (hdeg_iff v).mpr h0)
  have h2 := psiPotential_sub_gates_le_of_same_base_sub_eqRow S' S R
    rfl rfl (fun _ _ => rfl) rfl le_rfl (fun v _ h0 => (hdeg_iff v).mp h0)
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨fun hR => h1.2.2.1 (fun w hw => himp1 w (S.u0Vars_subset_baseVars (hR.1 hw))) hR,
    ?_, rfl⟩
  have hle1 := h1.2.2.2.2.2.2
  have hle2 := h2.2.2.2.2.2.2
  rw [hgates] at hle1 hle2
  omega

/-- `samePairLinearize` preserves `CheapSpanIndep` and `fullMeasure` and does not increase `Ψ`. -/
theorem samePairLinearize_psi_le {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) (gPair : ℕ) :
    let S' := S.samePairLinearize gPair
    (S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S'.psiPotential R ≤ S.psiPotential R ∧
    S'.fullMeasure = S.fullMeasure := by
  intro S'
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rw [S.gateOutDeg_eq_zero_iff] at h0
    rw [S'.gateOutDeg_eq_zero_iff]
    refine ⟨?_, h0.2⟩
    ext g
    simp only [S', samePairLinearize, gateChildren, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_and]
    intro hg hlr
    have hlr_old : (S.gates g).left = some v ∨ (S.gates g).right = some v := by
      by_cases hgp : g = gPair <;> simpa [hgp] using hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hg, hlr_old⟩
    rw [h0.1] at hmem
    exact Finset.notMem_empty _ hmem
  have himp : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨fun hR => hm.2.2.1 (fun w hw => himp w (S.u0Vars_subset_baseVars (hR.1 hw))) hR,
    ?_, rfl⟩
  have hle := hm.2.2.2.2.2.2
  rw [hgates] at hle
  omega

/-- `rotateXorGate` preserves `CheapSpanIndep` and `fullMeasure` and does not increase `Ψ`. -/
theorem rotateXorGate_psi_le {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    (g₁ g₂ wA r₁ r₂ : ℕ)
    (hg₁ : g₁ ∈ S.gateVars) (hg₂ : g₂ ∈ S.gateVars) (hne₁₂ : g₁ ≠ g₂)
    (hwA : wA ∈ S.gateVars)
    (hr₁ : r₁ ∈ S.params ∪ S.auxVars)
    (hr₂ : r₂ ∈ S.params ∪ S.auxVars)
    (hl₁ : (S.gates g₁).left = some wA)
    (hr₁_pin : (S.gates g₁).right = some r₁)
    (hl₂ : (S.gates g₂).left = some g₁)
    (hr₂_pin : (S.gates g₂).right = some r₂) :
    let S' := S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
    (S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S'.psiPotential R ≤ S.psiPotential R ∧
    S'.fullMeasure = S.fullMeasure := by
  intro S'
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v hv_base h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext g
    simp only [S', rotateXorGate, gateChildren, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_and]
    intro hg hlr
    by_cases h1 : g = g₁
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at hlr
      rcases hlr with rfl | rfl
      · have hmem : g ∈ S.gateChildren r₁ := Finset.mem_filter.mpr ⟨hg₁, Or.inr hr₁_pin⟩
        rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : g₂ ∈ S.gateChildren r₂ := Finset.mem_filter.mpr ⟨hg₂, Or.inr hr₂_pin⟩
        rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · by_cases h2 : g = g₂
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at hlr
        rcases hlr with rfl | rfl
        · rcases Finset.mem_union.mp hv_base with hvp | hva
          · exact Finset.disjoint_left.mp S.disj_params_gates hvp hwA
          · exact Finset.disjoint_left.mp S.disj_aux_gates hva hwA
        · rcases Finset.mem_union.mp hv_base with hvp | hva
          · exact Finset.disjoint_left.mp S.disj_params_gates hvp hg₁
          · exact Finset.disjoint_left.mp S.disj_aux_gates hva hg₁
      · simp only [h1, h2, ↓reduceIte] at hlr
        have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hg, hlr⟩
        rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have himp : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨fun hR => hm.2.2.1 (fun w hw => himp w (S.u0Vars_subset_baseVars (hR.1 hw))) hR,
    ?_, rfl⟩
  have hle := hm.2.2.2.2.2.2
  rw [hgates] at hle
  omega

/-- **`deleteUnusedGate` Step for `Ψ`**: strictly decreases `Ψ` by at least `1` and strictly
decreases `fullMeasure` while preserving `ComputesOnPairs f` and `CheapSpanIndep R`. -/
theorem deleteUnusedGate_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (hno_ch : S.gateChildren gElim = ∅)
    (hnot_out : S.output.wire ≠ some gElim) :
    let S' := S.deleteUnusedGate gElim hg hno_ch hnot_out
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.psiPotential R + 1 ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.deleteUnusedGate_spec hcomp gElim hg hno_ch hnot_out
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext g
    simp only [S', deleteUnusedGate, gateChildren, Finset.mem_filter, Finset.mem_erase,
      Finset.notMem_empty, iff_false, not_and]
    intro hge hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
    rw [hch0] at hmem
    exact Finset.notMem_empty _ hmem
  have himp : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hspan' : S'.CheapSpanIndep R :=
    hm.2.2.1 (fun w hw => himp w (S.u0Vars_subset_baseVars (hspan.1 hw))) hspan
  have hle := hm.2.2.2.2.2.2
  refine ⟨hspec.1, hspan', by omega, ?_⟩
  unfold fullMeasure
  have heff : S'.effDim = S.effDim := hspec.2.1
  have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
  omega

/-- **`deleteSingleInputGate` Step for `Ψ`**: strictly decreases `Ψ` by at least `1` and strictly
decreases `fullMeasure` while preserving `ComputesOnPairs f` and `CheapSpanIndep R`. -/
theorem deleteSingleInputGate_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (target : Option ℕ)
    (htarget : target = none ∨ target = (S.gates gElim).left ∨ target = (S.gates gElim).right)
    (offset : ZMod 2)
    (hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u gElim = S.evalOpt u target + offset) :
    let S' := S.deleteSingleInputGate gElim hg target htarget offset
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.psiPotential R + 1 ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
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
        · simp only [heq, ↓reduceIte] at hl
          exact ht_ne hl
        · simp only [heq, ↓reduceIte] at hl
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inl hl⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · by_cases heq : (S.gates g).right = some gElim
        · simp only [heq, ↓reduceIte] at hr
          exact ht_ne hr
        · simp only [heq, ↓reduceIte] at hr
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inr hr⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · dsimp [S', deleteSingleInputGate, rerouteSemiOutput]
      by_cases heq : S.output.wire = some gElim
      · simp [heq, ht_ne]
      · simp [heq, hout0]
  have himp : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hspan' : S'.CheapSpanIndep R :=
    hm.2.2.1 (fun w hw => himp w (S.u0Vars_subset_baseVars (hspan.1 hw))) hspan
  have hle := hm.2.2.2.2.2.2
  refine ⟨hspec.1, hspan', by omega, ?_⟩
  unfold fullMeasure
  have heff : S'.effDim = S.effDim := hspec.2.1
  have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
  omega

lemma mem_toggleOptTerm_or (c : ZMod 2) (pin : Option ℕ) (T : Finset ℕ) {x : ℕ}
    (hx : x ∈ toggleOptTerm c pin T) :
    x ∈ T ∨ pin = some x := by
  unfold toggleOptTerm at hx
  by_cases hc : c = 1
  · simp only [hc, ↓reduceIte] at hx
    cases hp : pin with
    | none =>
        rw [hp] at hx
        exact Or.inl hx
    | some w =>
        rw [hp] at hx
        dsimp only at hx
        by_cases hw : w ∈ T
        · simp only [hw, ↓reduceIte] at hx
          exact Or.inl (Finset.erase_subset _ _ hx)
        · simp only [hw, ↓reduceIte, Finset.mem_insert] at hx
          rcases hx with rfl | hrest
          · exact Or.inr rfl
          · exact Or.inl hrest
  · simp only [hc, ↓reduceIte] at hx
    exact Or.inl hx

/-- **`moveAffineGate` Step for `Ψ`**: moves a minimal affine gate into the equation layer without
increasing `Ψ` (`Δ|G| = -1`, `ΔeLive ≤ +1`, `ΔkFree ≥ 0`, `ΔqHomFree ≥ 0`), preserving
`ComputesOnPairs f` and `CheapSpanIndep R` while strictly decreasing `fullMeasure`. -/
theorem moveAffineGate_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (gMove : ℕ) (hg : gMove ∈ S.gateVars)
    (haff : anfQuad (S.gates gMove).op = 0)
    (hl_base : ∀ v ∈ (S.gates gMove).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates gMove).right, v ∈ S.params ∪ S.auxVars) :
    let S' := S.moveAffineGate gMove hg hl_base hr_base
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.psiPotential R ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.moveAffineGate_spec hcomp gMove hg haff hl_base hr_base
  let eNew : ℕ := (S.eqIds.sup id) + 1
  have he_not : eNew ∉ S.eqIds := by
    intro hmem
    have hle : eNew ≤ S.eqIds.sup id := Finset.le_sup (f := id) hmem
    dsimp [eNew] at hle
    omega
  have hg_not_base : gMove ∉ S.baseVars := by
    intro hgb
    rcases Finset.mem_union.mp hgb with hgp | hga
    · exact Finset.disjoint_left.mp S.disj_params_gates hgp hg
    · exact Finset.disjoint_left.mp S.disj_aux_gates hga hg
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := S.u0Vars_subset_moveAffineGate gMove hg hl_base hr_base
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext g
    simp only [S', moveAffineGate, gateChildren, Finset.mem_filter, Finset.mem_erase,
      Finset.notMem_empty, iff_false, not_and]
    intro hge hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have hba_sub : S'.bothActivePairedVars ⊆ S.bothActivePairedVars := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_pv, hd1', hd2'⟩
    change 1 ≤ S'.gateOutDeg (S.partner v) at hd2'
    have hv_b : v ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hv_pv)
    have hrv_b : S.partner v ∈ S.baseVars :=
      Finset.mem_union_left _ (S.paired_sub (S.partner_mem v hv_pv))
    refine Finset.mem_filter.mpr ⟨hv_pv, ?_, ?_⟩
    · by_contra hlt; have h0 := hdeg0 v hv_b (by omega); omega
    · by_contra hlt; have h0 := hdeg0 (S.partner v) hrv_b (by omega); omega
  have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvp, hv_nba⟩
    exact Finset.mem_sdiff.mpr ⟨hvp, fun hba' => hv_nba (hba_sub hba')⟩
  let vNew : ℕ →₀ ZMod 2 := S'.eqRow eNew
  have heqRow_sup :
      S'.eqRowSpace =
        S.eqRowSpace ⊔
          Submodule.span (ZMod 2) (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    apply le_antisymm
    · rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
      rcases Finset.mem_insert.mp he with rfl | he_old
      · exact Submodule.mem_sup_right
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
      · have hne : e ≠ eNew := fun h => he_not (h ▸ he_old)
        have hrow : S'.eqRow e = S.eqRow e := by
          change finsetVec (if e = eNew then _ else S.eqTerms e) = finsetVec (S.eqTerms e)
          simp [hne]
        rw [hrow]
        exact Submodule.mem_sup_left
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he_old)))
    · rw [sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [eqRowSpace, Submodule.span_le]
        intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_old, rfl⟩
        have hne : e ≠ eNew := fun h => he_not (h ▸ he_old)
        have hrow : S.eqRow e = S'.eqRow e := by
          change finsetVec (S.eqTerms e) = finsetVec (if e = eNew then _ else S.eqTerms e)
          simp [hne]
        rw [hrow]
        exact Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem he_old)))
      · rw [Submodule.span_le]
        intro y hy
        have hy_eq : y = S'.eqRow eNew := Finset.mem_singleton.mp (Finset.mem_coe.mp hy)
        rw [hy_eq]
        exact Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)))
  have heq_mono : S.eqRowSpace ≤ S'.eqRowSpace := by
    rw [heqRow_sup]; exact le_sup_left
  have himp : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.subset_insert _ _)
      (fun z hz hnot => by
        rcases Finset.mem_insert.mp hz with rfl | hza
        · exact hg_not_base
        · exact (hnot hza).elim)
      heq_mono
  have hspan' : S'.CheapSpanIndep R := by
    refine ⟨Finset.Subset.trans hspan.1 hu0_sub, ?_⟩
    have hli' := linearIndependent_projOn_mono hcheap_sub hspan.2
    have hfun_eq :
        (fun w : R => projOn S'.cheapCoords (S'.wireImpulse w.1)) =
        (fun w : R => projOn S'.cheapCoords (S.wireImpulse w.1)) := by
      ext w z
      rw [himp w.1 (S.u0Vars_subset_baseVars (hspan.1 w.2))]
    rwa [hfun_eq]
  have hvNew_zero_of_deg0 : ∀ x ∈ S.baseVars, S.gateOutDeg x = 0 → vNew x = 0 := by
    intro x hx_base hx_deg0
    dsimp [vNew, eqRow]
    rw [finsetVec_apply]
    have hx_not : x ∉ S'.eqTerms eNew := by
      intro hxin
      dsimp [S', moveAffineGate, eNew] at hxin
      simp only [↓reduceIte] at hxin
      rcases (S.gateOutDeg_eq_zero_iff x).mp hx_deg0 with ⟨hch0, _⟩
      rcases mem_toggleOptTerm_or _ _ _ hxin with hxin1 | hr_eq
      · rcases mem_toggleOptTerm_or _ _ _ hxin1 with hx_sing | hl_eq
        · rw [Finset.mem_singleton.mp hx_sing] at hx_base
          exact hg_not_base hx_base
        · have hmem : gMove ∈ S.gateChildren x :=
            Finset.mem_filter.mpr ⟨hg, Or.inl hl_eq⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : gMove ∈ S.gateChildren x :=
          Finset.mem_filter.mpr ⟨hg, Or.inr hr_eq⟩
        rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    simp [hx_not]
  have hvNew_proj_u0 : projOn S.u0Vars vNew = 0 := by
    ext x
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hxu0 : x ∈ S.u0Vars
    · simp [hxu0, hvNew_zero_of_deg0 x (S.u0Vars_subset_baseVars hxu0)
        (Finset.mem_filter.mp hxu0).2]
    · simp [hxu0]
  have hkfree_le : S.kFree ≤ S'.kFree := by
    have hmap_u0 : S'.eqRowSpace.map (projOn S.u0Vars) = S.eqRowSpace.map (projOn S.u0Vars) := by
      rw [heqRow_sup, Submodule.map_sup, Submodule.map_span]
      have himg0 :
          (projOn S.u0Vars) '' (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) = {0} := by
        simp [hvNew_proj_u0]
      rw [himg0]
      simp
    have hrk_eq : S'.rkOn S.u0Vars = S.rkOn S.u0Vars := by
      unfold rkOn; rw [hmap_u0]
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_u := S'.rkOn_union_le S.u0Vars S'.u0Vars
    rw [hunion, hrk_eq] at hrk_u
    have hcard_u : (S'.u0Vars \ S.u0Vars).card + S.u0Vars.card = S'.u0Vars.card :=
      Finset.card_sdiff_add_card_eq_card hu0_sub
    have hrk0_bound := S.rk0_le_card_u0Vars
    unfold kFree rk0 at hrk0_bound ⊢
    omega
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro p hp
    unfold homFreeHalfPairs at hp ⊢
    classical
    rcases Finset.mem_filter.mp hp with ⟨hp_half, hd1, hd2, hquot0⟩
    have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_half).1
    have hr_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp_pv
    have hp_b : p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hp_pv)
    have hr_b : S.partner p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hr_pv)
    refine Finset.mem_filter.mpr ⟨hp_half, hdeg0 p hp_b hd1, hdeg0 (S.partner p) hr_b hd2, ?_⟩
    rintro _ ⟨w, ⟨hw_eq', hw_ker'⟩, rfl⟩
    rw [heqRow_sup] at hw_eq'
    rcases Submodule.mem_sup.mp hw_eq' with ⟨v, hv_eq, z, hz_span, rfl⟩
    have hspan_sing :
        Submodule.span (ZMod 2) (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
        Submodule.span (ZMod 2) ({vNew} : Set (ℕ →₀ ZMod 2)) := by simp
    rw [hspan_sing, Submodule.mem_span_singleton] at hz_span
    rcases hz_span with ⟨c, rfl⟩
    have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) := by
      rw [mem_ker_projOn_iff]
      intro x hx
      have hwx0 : (v + c • vNew) x = 0 :=
        (mem_ker_projOn_iff S'.u0Vars _).mp hw_ker' x (hu0_sub hx)
      have hvNew_x : vNew x = 0 :=
        hvNew_zero_of_deg0 x (S.u0Vars_subset_baseVars hx) (Finset.mem_filter.mp hx).2
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hvNew_x, mul_zero, add_zero] at hwx0
      exact hwx0
    have hy_old : projOn S.liveVars v ∈ S.quotLiveSpace S.u0Vars := ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
    rcases hquot0 _ hy_old with ⟨hyp, hyr⟩
    have hp_live : p ∈ S.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨hp_b, fun hu0 => ?_⟩
      exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0).1).2) hp_pv
    have hr_live : S.partner p ∈ S.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨hr_b, fun hu0 => ?_⟩
      exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0).1).2) hr_pv
    have hp_live' : p ∈ S'.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hp_pv), fun hu0' => ?_⟩
      exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2) hp_pv
    have hr_live' : S.partner p ∈ S'.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hr_pv), fun hu0' => ?_⟩
      exact ((Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2) hr_pv
    rw [projOn_apply] at hyp hyr
    simp only [hp_live, hr_live, ↓reduceIte] at hyp hyr
    have hvNew_p : vNew p = 0 := hvNew_zero_of_deg0 p hp_b hd1
    have hvNew_r : vNew (S.partner p) = 0 := hvNew_zero_of_deg0 (S.partner p) hr_b hd2
    have hpart_eq : S'.partner p = S.partner p := rfl
    rw [hpart_eq, projOn_apply, projOn_apply]
    refine ⟨?_, ?_⟩
    · simp [hp_live', hyp, hvNew_p]
    · simp [hr_live', hyr, hvNew_r]
  have helive_le : S'.eLive R ≤ S.eLive R + 1 := by
    let A : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := (S.quotLiveSpace R).map (projOn S'.liveVars)
    let B : Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
      Submodule.span (ZMod 2)
        (({projOn S'.liveVars vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))
    have hsub_sup : S'.quotLiveSpace R ≤ A ⊔ B := by
      rintro _ ⟨w, ⟨hw_eq', hw_kerR⟩, rfl⟩
      rw [heqRow_sup] at hw_eq'
      rcases Submodule.mem_sup.mp hw_eq' with ⟨v, hv_eq, z, hz_span, rfl⟩
      have hspan_sing :
          Submodule.span (ZMod 2) (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
          Submodule.span (ZMod 2) ({vNew} : Set (ℕ →₀ ZMod 2)) := by simp
      rw [hspan_sing, Submodule.mem_span_singleton] at hz_span
      rcases hz_span with ⟨c, rfl⟩
      have hv_kerR : v ∈ LinearMap.ker (projOn R) := by
        rw [mem_ker_projOn_iff]
        intro x hxR
        have hwx0 : (v + c • vNew) x = 0 := (mem_ker_projOn_iff R _).mp hw_kerR x hxR
        have hxu0 : x ∈ S.u0Vars := hspan.1 hxR
        have hvNew_x : vNew x = 0 :=
          hvNew_zero_of_deg0 x (S.u0Vars_subset_baseVars hxu0) (Finset.mem_filter.mp hxu0).2
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hvNew_x, mul_zero, add_zero] at hwx0
        exact hwx0
      have hv_gMove0 : v gMove = 0 := by
        have hsub_base : S.eqRowSpace ≤ LinearMap.range (projOn S.baseVars) := by
          rw [eqRowSpace, Submodule.span_le]
          intro r hr
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hr) with ⟨e, he, rfl⟩
          refine ⟨S.eqRow e, ?_⟩
          ext q
          rw [projOn_apply]
          by_cases hqb : q ∈ S.baseVars
          · simp [hqb]
          · simp only [hqb, ↓reduceIte]
            unfold eqRow
            rw [finsetVec_apply]
            have hqnot : q ∉ S.eqTerms e := fun hqe => hqb (S.eqTerms_sub e he hqe)
            simp [hqnot]
        rcases hsub_base hv_eq with ⟨u, hu⟩
        rw [← hu, projOn_apply]
        simp [hg_not_base]
      have hproj_v : projOn S'.liveVars v = projOn S'.liveVars (projOn S.liveVars v) := by
        ext q
        rw [projOn_apply, projOn_apply, projOn_apply]
        by_cases hqL' : q ∈ S'.liveVars
        · simp only [hqL', ↓reduceIte]
          by_cases hqg : q = gMove
          · subst hqg
            by_cases hqL : q ∈ S.liveVars <;> simp [hqL, hv_gMove0]
          · have hq_b : q ∈ S.baseVars := by
              rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hqL').1 with hqp | hqa'
              · exact Finset.mem_union_left _ hqp
              · rcases Finset.mem_insert.mp hqa' with rfl | hqa
                · exact (hqg rfl).elim
                · exact Finset.mem_union_right _ hqa
            have hqL : q ∈ S.liveVars :=
              Finset.mem_sdiff.mpr ⟨hq_b, fun hu0 => (Finset.mem_sdiff.mp hqL').2 (hu0_sub hu0)⟩
            simp [hqL]
        · simp [hqL']
      rw [map_add, map_smul, hproj_v]
      refine Submodule.add_mem_sup ?_ ?_
      · exact ⟨projOn S.liveVars v, ⟨v, ⟨hv_eq, hv_kerR⟩, rfl⟩, rfl⟩
      · exact Submodule.smul_mem _ c
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
    have hA_fd : Module.Finite (ZMod 2) A :=
      finiteDimensional_of_le_range_projOn S'.liveVars A (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hB_fd : Module.Finite (ZMod 2) B :=
      Module.Finite.span_of_finite (ZMod 2)
        ({projOn S'.liveVars vNew} : Finset (ℕ →₀ ZMod 2)).finite_toSet
    have hAB_fd : Module.Finite (ZMod 2) ↥(A ⊔ B) :=
      finiteDimensional_of_le_range_projOn S'.liveVars (A ⊔ B) (by
        rw [sup_le_iff]
        refine ⟨by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩, ?_⟩
        rw [Submodule.span_le]
        intro y hy
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hy)]
        exact ⟨vNew, rfl⟩)
    have hquot_fd : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hle_sup : Module.finrank (ZMod 2) (S'.quotLiveSpace R) ≤
        Module.finrank (ZMod 2) ↥(A ⊔ B) :=
      Submodule.finrank_mono hsub_sup
    have hsup_add : Module.finrank (ZMod 2) ↥(A ⊔ B) ≤
        Module.finrank (ZMod 2) A + Module.finrank (ZMod 2) B :=
      Submodule.finrank_add_le_finrank_add_finrank A B
    have hA_le : Module.finrank (ZMod 2) A ≤ S.eLive R :=
      Submodule.finrank_map_le (projOn S'.liveVars) (S.quotLiveSpace R)
    have hB_le : Module.finrank (ZMod 2) B ≤ 1 := by
      let bSing : Finset (ℕ →₀ ZMod 2) := {projOn S'.liveVars vNew}
      have hcard1 : bSing.card = 1 := Finset.card_singleton _
      exact hcard1 ▸ finrank_span_finset_le_card bSing
    unfold eLive at hA_le ⊢
    omega
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := rfl
  have hnumPairs_eq : S'.numPairs = S.numPairs := rfl
  have hqhf_bound := S.qHomFree_le_numPairs
  have hqhf_bound' := S'.qHomFree_le_numPairs
  refine ⟨hspec.1, hspan', ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega

/-- **`moveSamePairGate` Step for `Ψ`**: linearizes and extracts a same-pair gate without
increasing `Ψ`, preserving `ComputesOnPairs f` and `CheapSpanIndep R` while strictly decreasing
`fullMeasure`. -/
theorem moveSamePairGate_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (gPair p : ℕ) (hg : gPair ∈ S.gateVars) (hp : p ∈ S.pairedVars)
    (hl : (S.gates gPair).left = some p)
    (hr : (S.gates gPair).right = some (S.partner p)) :
    let S' := S.moveSamePairGate gPair p hg hp hl hr
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.psiPotential R ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  let S₁ := S.samePairLinearize gPair
  have hcomp₁ : S₁.ComputesOnPairs f := S.samePairLinearize_computes hcomp gPair p hp hl hr
  rcases S.samePairLinearize_psi_le R gPair with ⟨hspan_fn, hpsi₁, hmeas₁⟩
  have hspan₁ : S₁.CheapSpanIndep R := hspan_fn hspan
  have haff₁ : anfQuad (S₁.gates gPair).op = 0 := by
    simp [S₁, samePairLinearize, anfQuad_affinePartOp]
  rcases S₁.moveAffineGate_psi_step R hcomp₁ hspan₁ gPair hg haff₁
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hl, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub hp))
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hr, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub (S.partner_mem p hp))) with
    ⟨hcomp', hspan', hpsi₂, hmeas₂⟩
  exact ⟨hcomp', hspan', le_trans hpsi₂ hpsi₁, hmeas₁ ▸ hmeas₂⟩

/-- **`extractRotatedXorGate` Step for `Ψ`**: rotates and extracts a fan-out-one `XOR` chain
without increasing `Ψ`, preserving `ComputesOnPairs f` and `CheapSpanIndep R` while strictly
decreasing `fullMeasure`. -/
theorem extractRotatedXorGate_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (g₁ g₂ wA r₁ r₂ : ℕ)
    (hg₁ : g₁ ∈ S.gateVars) (hg₂ : g₂ ∈ S.gateVars) (hne₁₂ : g₁ ≠ g₂)
    (hwA : wA ∈ S.gateVars)
    (hr₁ : r₁ ∈ S.params ∪ S.auxVars)
    (hr₂ : r₂ ∈ S.params ∪ S.auxVars)
    (hl₁ : (S.gates g₁).left = some wA)
    (hr₁_pin : (S.gates g₁).right = some r₁)
    (hl₂ : (S.gates g₂).left = some g₁)
    (hr₂_pin : (S.gates g₂).right = some r₂)
    (hxor₁ : anfQuad (S.gates g₁).op = 0 ∧
      anfLeft (S.gates g₁).op = 1 ∧ anfRight (S.gates g₁).op = 1)
    (hxor₂ : anfQuad (S.gates g₂).op = 0 ∧
      anfLeft (S.gates g₂).op = 1 ∧ anfRight (S.gates g₂).op = 1)
    (hfan_out : S.output.wire ≠ some g₁)
    (hfan_gates : ∀ g ∈ S.gateVars, g ≠ g₂ →
      (S.gates g).left ≠ some g₁ ∧ (S.gates g).right ≠ some g₁) :
    let S' := S.extractRotatedXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.psiPotential R ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  let S₁ := S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
  have hcomp₁ : S₁.ComputesOnPairs f :=
    S.rotateXorGate_computes hcomp g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂
      hl₁ hr₁_pin hl₂ hr₂_pin hxor₁ hxor₂ hfan_out hfan_gates
  rcases S.rotateXorGate_psi_le R g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂
    hl₁ hr₁_pin hl₂ hr₂_pin with ⟨hspan_fn, hpsi₁, hmeas₁⟩
  have hspan₁ : S₁.CheapSpanIndep R := hspan_fn hspan
  have haff₁ : anfQuad (S₁.gates g₁).op = 0 := by
    simp [S₁, rotateXorGate, anfQuad_xorConstOp]
  rcases S₁.moveAffineGate_psi_step R hcomp₁ hspan₁ g₁ hg₁ haff₁
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₁)
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₂) with
    ⟨hcomp', hspan', hpsi₂, hmeas₂⟩
  exact ⟨hcomp', hspan', le_trans hpsi₂ hpsi₁, hmeas₁ ▸ hmeas₂⟩

/-! ## Section C: Isolated Equation Deletion and Exact Born-`U₀` Cashing -/

/-- **`deleteIsolatedAuxEquation` Step for `Ψ`**: deletes a gate-isolated auxiliary variable
`vElim ∈ U₀(S)` appearing in a single equation `eElim` (with `R' = R.erase vElim`), preserving
`ComputesOnPairs f` and `CheapSpanIndep`, non-increasing `Ψ`, and strictly decreasing
`fullMeasure`. -/
theorem deleteIsolatedAuxEquation_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds) (hv : vElim ∈ S.auxVars)
    (heq_only : S.eqChildren vElim = {eElim})
    (hgate_empty : S.gateChildren vElim = ∅)
    (hout_ne : S.output.wire ≠ some vElim) :
    let S' := S.deleteIsolatedAuxEquation eElim vElim he hv heq_only hgate_empty hout_ne
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep (R.erase vElim) ∧
    S'.psiPotential (R.erase vElim) ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  let R' := R.erase vElim
  have hspec := S.deleteIsolatedAuxEquation_spec hcomp eElim vElim he hv
    heq_only hgate_empty hout_ne
  have hv_not_p : vElim ∉ S.params := fun hvp =>
    Finset.disjoint_left.mp S.disj_params_aux hvp hv
  have hv_not_pv : vElim ∉ S.pairedVars := fun hpv =>
    hv_not_p (S.paired_sub hpv)
  have hv_deg0 : S.gateOutDeg vElim = 0 :=
    (S.gateOutDeg_eq_zero_iff vElim).mpr ⟨hgate_empty, hout_ne⟩
  have hv_u0 : vElim ∈ S.u0Vars :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv, hv_not_pv⟩, hv_deg0⟩
  have hbase' : S'.baseVars = S.baseVars.erase vElim := by
    ext x
    simp only [S', deleteIsolatedAuxEquation, baseVars, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (hxp | ⟨hne, hxa⟩)
      · exact ⟨fun h => hv_not_p (h ▸ hxp), Or.inl hxp⟩
      · exact ⟨hne, Or.inr hxa⟩
    · rintro ⟨hne, hxp | hxa⟩
      · exact Or.inl hxp
      · exact Or.inr ⟨hne, hxa⟩
  have hu0' : S'.u0Vars = S.u0Vars.erase vElim := by
    ext x
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hbase']
    have hdeg_same : S'.gateOutDeg x = S.gateOutDeg x := rfl
    have hpv_same : S'.pairedVars = S.pairedVars := rfl
    rw [hdeg_same, hpv_same]
    tauto
  have hlive' : S'.liveVars = S.liveVars := by
    ext x
    simp only [liveVars, Finset.mem_sdiff, hbase', hu0', Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hxb⟩, hnot⟩
      exact ⟨hxb, fun hu0 => hnot ⟨hne, hu0⟩⟩
    · rintro ⟨hxb, hnot_u0⟩
      have hne : x ≠ vElim := fun h => hnot_u0 (h ▸ hv_u0)
      exact ⟨⟨hne, hxb⟩, fun h => hnot_u0 h.2⟩
  have hcheap' : S'.cheapCoords = S.cheapCoords := rfl
  have hv_in_eElim : vElim ∈ S.eqTerms eElim := by
    have hmem : eElim ∈ S.eqChildren vElim := by rw [heq_only]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hmem).2
  have hv_not_other : ∀ e ∈ S.eqIds.erase eElim, vElim ∉ S.eqTerms e := by
    intro e he_er hvin
    rcases Finset.mem_erase.mp he_er with ⟨hne, he_mem⟩
    have hmem : e ∈ S.eqChildren vElim := Finset.mem_filter.mpr ⟨he_mem, hvin⟩
    rw [heq_only] at hmem
    exact hne (Finset.mem_singleton.mp hmem)
  have heqRow_sup :
      S.eqRowSpace =
        S'.eqRowSpace ⊔
          Submodule.span (ZMod 2) (({S.eqRow eElim} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    apply le_antisymm
    · rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_mem, rfl⟩
      by_cases hee : e = eElim
      · subst hee
        exact Submodule.mem_sup_right
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
      · exact Submodule.mem_sup_left
          (Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem S'.eqRow (Finset.mem_erase.mpr ⟨hee, he_mem⟩))))
    · rw [sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [eqRowSpace, Submodule.span_le]
        intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_er, rfl⟩
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem S.eqRow (Finset.erase_subset _ _ he_er)))
      · rw [Submodule.span_le]
        intro y hy
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hy)]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he))
  have heq_sub : S'.eqRowSpace ≤ S.eqRowSpace := by
    rw [heqRow_sup]; exact le_sup_left
  have hv'_zero_vElim : ∀ v' ∈ S'.eqRowSpace, v' vElim = 0 := by
    intro v' hv'
    have hle_ker : S'.eqRowSpace ≤ LinearMap.ker (projOn {vElim}) := by
      rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_er, rfl⟩
      change S'.eqRow e ∈ LinearMap.ker (projOn {vElim})
      rw [mem_ker_projOn_iff]
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      change finsetVec (S.eqTerms e) vElim = 0
      rw [finsetVec_apply]
      simp [hv_not_other e he_er]
    exact (mem_ker_projOn_iff {vElim} v').mp (hle_ker hv') vElim (Finset.mem_singleton_self _)
  have himp : ∀ w ∈ S'.baseVars, S'.wireImpulse w = S.wireImpulse w := by
    intro w hw'
    symm
    exact wireImpulse_eq_of_eqRowSpace_mono S' S rfl (Finset.erase_subset _ _)
      (fun z hz hnot => by
        by_cases hzv : z = vElim
        · subst hzv; rw [hbase']; exact Finset.notMem_erase _ _
        · exact (hnot (Finset.mem_erase.mpr ⟨hzv, hz⟩)).elim)
      heq_sub w hw'
  have hspan' : S'.CheapSpanIndep R' := by
    have hsub_R' : R' ⊆ S'.u0Vars := by
      rw [hu0']
      exact Finset.erase_subset_erase vElim hspan.1
    refine ⟨hsub_R', ?_⟩
    have hli_old := (S.cheapSpanIndep_mono (Finset.erase_subset vElim R) hspan).2
    have hfun_eq :
        (fun w : R' => projOn S'.cheapCoords (S'.wireImpulse w.1)) =
        (fun w : R' => projOn S.cheapCoords (S.wireImpulse w.1)) := by
      ext w z
      rw [hcheap', himp w.1 (S'.u0Vars_subset_baseVars (hsub_R' w.2))]
    rwa [hfun_eq]
  have hrk0_eq : S'.rk0 + 1 = S.rk0 := by
    let U := S.eqRowSpace.map (projOn S.u0Vars)
    have hU_fd : Module.Finite (ZMod 2) U :=
      finiteDimensional_of_le_range_projOn S.u0Vars U (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker U (projOn {vElim})
    have hmap1 : Module.finrank (ZMod 2) (U.map (projOn {vElim})) = 1 := by
      apply le_antisymm
      · have hle_r : U.map (projOn {vElim}) ≤ LinearMap.range (projOn {vElim}) := by
          rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩
        have : Module.Finite (ZMod 2) (LinearMap.range (projOn {vElim})) :=
          (finiteDimensional_range_projOn {vElim}).1
        exact le_trans (Submodule.finrank_mono hle_r)
          (by simpa using (finiteDimensional_range_projOn {vElim}).2)
      · by_contra hlt
        have h0 : Module.finrank (ZMod 2) (U.map (projOn {vElim})) = 0 := by omega
        have hfd_m : Module.Finite (ZMod 2) (U.map (projOn {vElim})) :=
          finiteDimensional_of_le_range_projOn {vElim} _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
        have hbot : U.map (projOn {vElim}) = ⊥ := Submodule.finrank_eq_zero.mp h0
        have hmem_u : projOn S.u0Vars (S.eqRow eElim) ∈ U :=
          ⟨S.eqRow eElim,
            Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he)), rfl⟩
        have hmem_m : projOn {vElim} (projOn S.u0Vars (S.eqRow eElim)) ∈ U.map (projOn {vElim}) :=
          ⟨_, hmem_u, rfl⟩
        rw [hbot] at hmem_m
        have hval : (projOn {vElim} (projOn S.u0Vars (S.eqRow eElim))) vElim = 0 := by
          rw [hmem_m]; rfl
        rw [projOn_apply, projOn_apply] at hval
        simp only [Finset.mem_singleton_self, hv_u0, ↓reduceIte] at hval
        unfold eqRow at hval
        rw [finsetVec_apply] at hval
        simp [hv_in_eElim] at hval
    have hker_eq : U ⊓ LinearMap.ker (projOn {vElim}) = S'.eqRowSpace.map (projOn S'.u0Vars) := by
      ext y
      simp only [U, Submodule.mem_inf, Submodule.mem_map]
      constructor
      · rintro ⟨⟨w, hw_eq, rfl⟩, hy_ker⟩
        rw [heqRow_sup] at hw_eq
        rcases Submodule.mem_sup.mp hw_eq with ⟨v', hv'_eq, z, hz_span, rfl⟩
        have hspan_sing :
            Submodule.span (ZMod 2) (({S.eqRow eElim} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
            Submodule.span (ZMod 2) ({S.eqRow eElim} : Set (ℕ →₀ ZMod 2)) := by simp
        rw [hspan_sing, Submodule.mem_span_singleton] at hz_span
        rcases hz_span with ⟨c, rfl⟩
        have hwy0 : projOn S.u0Vars (v' + c • S.eqRow eElim) vElim = 0 :=
          (mem_ker_projOn_iff {vElim} _).mp hy_ker vElim (Finset.mem_singleton_self _)
        rw [projOn_apply] at hwy0
        simp only [hv_u0, ↓reduceIte, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hv'_zero_vElim v' hv'_eq, zero_add] at hwy0
        have hrow1 : S.eqRow eElim vElim = 1 := by
          unfold eqRow; rw [finsetVec_apply]; simp [hv_in_eElim]
        rw [hrow1, mul_one] at hwy0
        subst hwy0
        rw [zero_smul, add_zero]
        refine ⟨v', hv'_eq, ?_⟩
        ext q
        rw [projOn_apply, projOn_apply, hu0']
        by_cases hqv : q = vElim
        · subst hqv; simp [hv'_zero_vElim v' hv'_eq]
        · by_cases hqu : q ∈ S.u0Vars <;> simp [hqv, hqu]
      · rintro ⟨v', hv'_eq, rfl⟩
        have hsame : projOn S.u0Vars v' = projOn S'.u0Vars v' := by
          ext q
          rw [projOn_apply, projOn_apply, hu0']
          by_cases hqv : q = vElim
          · subst hqv; simp [hv'_zero_vElim v' hv'_eq]
          · by_cases hqu : q ∈ S.u0Vars <;> simp [hqv, hqu]
        refine ⟨⟨v', heq_sub hv'_eq, hsame⟩, ?_⟩
        rw [mem_ker_projOn_iff]
        intro x hx
        rw [Finset.mem_singleton.mp hx, projOn_apply]
        simp [hu0']
    rw [hmap1, hker_eq] at hrn
    unfold rk0 rkOn
    dsimp [U] at hrn
    omega
  have hkfree_eq : S'.kFree = S.kFree := by
    have hu0_card : S'.u0Vars.card + 1 = S.u0Vars.card := by
      rw [hu0']; exact Finset.card_erase_add_one hv_u0
    unfold kFree
    omega
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro p hp
    unfold homFreeHalfPairs at hp ⊢
    classical
    rcases Finset.mem_filter.mp hp with ⟨hp_half, hd1, hd2, hquot0⟩
    refine Finset.mem_filter.mpr ⟨hp_half, hd1, hd2, ?_⟩
    rintro _ ⟨v', ⟨hv'_eq, hv'_ker⟩, rfl⟩
    have hv'_ker_old : v' ∈ LinearMap.ker (projOn S.u0Vars) := by
      rw [mem_ker_projOn_iff]
      intro x hx
      by_cases hxv : x = vElim
      · subst hxv; exact hv'_zero_vElim v' hv'_eq
      · exact (mem_ker_projOn_iff S'.u0Vars v').mp hv'_ker x
          (by rw [hu0']; exact Finset.mem_erase.mpr ⟨hxv, hx⟩)
    rw [hlive']
    exact hquot0 _ ⟨v', ⟨heq_sub hv'_eq, hv'_ker_old⟩, rfl⟩
  have helive_le : S'.eLive R' ≤ S.eLive R := by
    unfold eLive
    have hsub_q : S'.quotLiveSpace R' ≤ S.quotLiveSpace R := by
      rintro _ ⟨v', ⟨hv'_eq, hv'_ker'⟩, rfl⟩
      have hv'_ker : v' ∈ LinearMap.ker (projOn R) := by
        rw [mem_ker_projOn_iff]
        intro x hxR
        by_cases hxv : x = vElim
        · subst hxv; exact hv'_zero_vElim v' hv'_eq
        · exact (mem_ker_projOn_iff R' v').mp hv'_ker' x (Finset.mem_erase.mpr ⟨hxv, hxR⟩)
      rw [hlive']
      exact ⟨v', ⟨heq_sub hv'_eq, hv'_ker⟩, rfl⟩
    have : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    exact Submodule.finrank_mono hsub_q
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := rfl
  have hnumPairs_eq : S'.numPairs = S.numPairs := rfl
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hqhf_bound := S.qHomFree_le_numPairs
  have hqhf_bound' := S'.qHomFree_le_numPairs
  refine ⟨hspec.1, hspan', ?_, ?_⟩
  · dsimp [R'] at helive_le
    unfold psiPotential
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega

/-- **Exact Born-`U₀` Cashing Theorem (`Ψ(S, insert w R) + 1 = Ψ(S, R)`)**:
adjoining a `U₀` wire `w ∉ R` whose `V_cheap`-projected homogeneous impulse lies outside the span of
`R` and which pivots a `liveVars`-coupled equation (`∃ v ∈ eqRowSpace ⊓ ker (projOn R), v w = 1`,
with no pure `U₀ \ R` equation touching `w`) preserves `CheapSpanIndep` and strictly drops `eLive`
(hence `psiPotential`) by `1`. -/
theorem psiPotential_insert_born_u0 {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) (w : ℕ)
    (hspan : S.CheapSpanIndep R)
    (hw_u0 : w ∈ S.u0Vars) (hw_not : w ∉ R)
    (hnospan : projOn S.cheapCoords (S.wireImpulse w) ∉
      Submodule.span (ZMod 2)
        (Set.range fun x : R => projOn S.cheapCoords (S.wireImpulse x.1)))
    (hpiv : ∃ v ∈ S.eqRowSpace ⊓ LinearMap.ker (projOn R), v w = 1)
    (hno_u0_cyc : ∀ δ ∈ S.eqRowSpace ⊓ LinearMap.ker (projOn (S.liveVars ∪ R)), δ w = 0) :
    S.CheapSpanIndep (insert w R) ∧
    S.eLive (insert w R) + 1 = S.eLive R ∧
    S.psiPotential (insert w R) + 1 = S.psiPotential R := by
  have hsub_ins : insert w R ⊆ S.u0Vars := Finset.insert_subset_iff.mpr ⟨hw_u0, hspan.1⟩
  have hspan_ins : S.CheapSpanIndep (insert w R) := by
    refine ⟨hsub_ins, ?_⟩
    let fIns : ↥(insert w R) → ℕ →₀ ZMod 2 :=
      fun x => projOn S.cheapCoords (S.wireImpulse x.1)
    let wSub : ↥(insert w R) := ⟨w, Finset.mem_insert_self w R⟩
    rw [linearIndependent_iff']
    intro s g hsum
    have hgw0 : wSub ∈ s → g wSub = 0 := by
      intro hws
      by_contra hgw_ne
      have hgw1 : g wSub = 1 := by
        rcases zmod_two_eq_zero_or_one (g wSub) with h0 | h1
        · exact (hgw_ne h0).elim
        · exact h1
      rw [← Finset.insert_erase hws, Finset.sum_insert (Finset.notMem_erase _ _),
        hgw1, one_smul] at hsum
      have hfw_eq : fIns wSub = ∑ x ∈ s.erase wSub, g x • fIns x := by
        have hadd := congrArg (fun t => t + ∑ x ∈ s.erase wSub, g x • fIns x) hsum
        have hself : ∀ v : ℕ →₀ ZMod 2, v + v = 0 := fun v => by
          ext q; exact zmod_two_add_self (v q)
        rw [add_assoc, hself, add_zero, zero_add] at hadd
        exact hadd
      apply hnospan
      change fIns wSub ∈ _
      rw [hfw_eq]
      refine Submodule.sum_mem _ fun x hx_er => Submodule.smul_mem _ (g x) ?_
      have hxw : x.1 ≠ w := fun h => (Finset.mem_erase.mp hx_er).1 (Subtype.ext h)
      have hxR : x.1 ∈ R := (Finset.mem_insert.mp x.2).resolve_left hxw
      exact Submodule.subset_span ⟨⟨x.1, hxR⟩, rfl⟩
    let sR : Finset R :=
      (s.erase wSub).attach.image (fun x =>
        ⟨x.1.1, (Finset.mem_insert.mp x.1.2).resolve_left
          (fun h => (Finset.mem_erase.mp x.2).1 (Subtype.ext h))⟩)
    let gR : R → ZMod 2 := fun y => g ⟨y.1, Finset.mem_insert_of_mem y.2⟩
    have hsumR : (∑ y ∈ sR, gR y • projOn S.cheapCoords (S.wireImpulse y.1)) = 0 := by
      have her_zero : (∑ x ∈ s.erase wSub, g x • fIns x) = 0 := by
        by_cases hws : wSub ∈ s
        · rw [← Finset.insert_erase hws, Finset.sum_insert (Finset.notMem_erase _ _),
            hgw0 hws, zero_smul, zero_add] at hsum
          exact hsum
        · rwa [Finset.erase_eq_of_notMem hws]
      dsimp [sR]
      rw [Finset.sum_image]
      · rw [← her_zero, ← Finset.sum_attach (s := s.erase wSub)]
      · intro a _ b _ hab
        exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab))
    have hliR := linearIndependent_iff'.mp hspan.2 sR gR hsumR
    intro i hi
    by_cases hiw : i = wSub
    · subst hiw; exact hgw0 hi
    · have hi_er : i ∈ s.erase wSub := Finset.mem_erase.mpr ⟨hiw, hi⟩
      have hiw_val : i.1 ≠ w := fun h => hiw (Subtype.ext h)
      have hiR : i.1 ∈ R := (Finset.mem_insert.mp i.2).resolve_left hiw_val
      have hmem_sR : (⟨i.1, hiR⟩ : R) ∈ sR := by
        dsimp [sR]
        exact Finset.mem_image.mpr ⟨⟨i, hi_er⟩, Finset.mem_attach _ _, rfl⟩
      have h0 := hliR ⟨i.1, hiR⟩ hmem_sR
      simpa [gR] using h0
  have hdisjR : Disjoint R S.liveVars :=
    Disjoint.mono_left hspan.1 S.disjoint_u0Vars_liveVars
  have hdisjIns : Disjoint (insert w R) S.liveVars :=
    Disjoint.mono_left hsub_ins S.disjoint_u0Vars_liveVars
  have hidR := S.eLive_add_rkOn_eq R hdisjR
  have hidIns := S.eLive_add_rkOn_eq (insert w R) hdisjIns
  have hrk_ins : S.rkOn (insert w R) = S.rkOn R + 1 := by
    let U := S.eqRowSpace.map (projOn (insert w R))
    have hU_fd : Module.Finite (ZMod 2) U :=
      finiteDimensional_of_le_range_projOn (insert w R) U (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker U (projOn R)
    have hmap_R : U.map (projOn R) = S.eqRowSpace.map (projOn R) := by
      dsimp [U]
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr (Finset.subset_insert w R)]
    have hker_eq : U ⊓ LinearMap.ker (projOn R) =
        Submodule.span (ZMod 2) (({Finsupp.single w (1 : ZMod 2)} : Finset (ℕ →₀ ZMod 2)) :
          Set (ℕ →₀ ZMod 2)) := by
      rcases hpiv with ⟨vp, ⟨hvp_eq, hvp_ker⟩, hvp_w⟩
      apply le_antisymm
      · rintro y ⟨⟨v, hv_eq, rfl⟩, hy_ker⟩
        have hy_eq : projOn (insert w R) v = v w • Finsupp.single w (1 : ZMod 2) := by
          ext q
          rw [projOn_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases hqw : q = w
          · subst hqw; simp
          · rw [Finsupp.single_eq_of_ne hqw, mul_zero]
            by_cases hqR : q ∈ R
            · have h0 := (mem_ker_projOn_iff R _).mp hy_ker q hqR
              rw [projOn_apply] at h0
              simpa [Finset.mem_insert_of_mem hqR] using h0
            · simp [hqw, hqR]
        rw [hy_eq]
        exact Submodule.smul_mem _ (v w)
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
      · rw [Submodule.span_le]
        intro y hy
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hy)]
        have hproj_vp : projOn (insert w R) vp = Finsupp.single w 1 := by
          ext q
          rw [projOn_apply]
          by_cases hqw : q = w
          · subst hqw; simp [hvp_w]
          · rw [Finsupp.single_eq_of_ne hqw]
            by_cases hqR : q ∈ R
            · simp [Finset.mem_insert_of_mem hqR, (mem_ker_projOn_iff R vp).mp hvp_ker q hqR]
            · simp [hqw, hqR]
        refine ⟨⟨vp, hvp_eq, hproj_vp⟩, ?_⟩
        change Finsupp.single w (1 : ZMod 2) ∈ LinearMap.ker (projOn R)
        rw [mem_ker_projOn_iff]
        intro x hxR
        have hne : x ≠ w := fun h => hw_not (h ▸ hxR)
        rw [Finsupp.single_eq_of_ne hne]
    have hker_dim : Module.finrank (ZMod 2) ↥(U ⊓ LinearMap.ker (projOn R)) = 1 := by
      rw [hker_eq]
      apply le_antisymm
      · let wSing : Finset (ℕ →₀ ZMod 2) := {Finsupp.single w (1 : ZMod 2)}
        have hc1 : wSing.card = 1 := Finset.card_singleton _
        exact hc1 ▸ finrank_span_finset_le_card wSing
      · by_contra hlt
        have h0 : Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2) (({Finsupp.single w (1 : ZMod 2)} :
              Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) = 0 := by omega
        have : Module.Finite (ZMod 2)
            (Submodule.span (ZMod 2) (({Finsupp.single w (1 : ZMod 2)} :
              Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) :=
          Module.Finite.span_of_finite (ZMod 2)
            ({Finsupp.single w (1 : ZMod 2)} : Finset (ℕ →₀ ZMod 2)).finite_toSet
        have hbot := Submodule.finrank_eq_zero.mp h0
        have hmem : Finsupp.single w (1 : ZMod 2) ∈
            Submodule.span (ZMod 2) (({Finsupp.single w (1 : ZMod 2)} :
              Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
        rw [hbot] at hmem
        have h1 : (Finsupp.single w (1 : ZMod 2)) w = 0 := by rw [hmem]; rfl
        simp at h1
    rw [hmap_R, hker_dim] at hrn
    unfold rkOn
    dsimp [U] at hrn
    omega
  have hrk_live_ins : S.rkOn (S.liveVars ∪ insert w R) = S.rkOn (S.liveVars ∪ R) := by
    have hunion_eq : S.liveVars ∪ insert w R = insert w (S.liveVars ∪ R) :=
      Finset.union_insert w S.liveVars R
    rw [hunion_eq]
    let C := S.liveVars ∪ R
    let U := S.eqRowSpace.map (projOn (insert w C))
    have hU_fd : Module.Finite (ZMod 2) U :=
      finiteDimensional_of_le_range_projOn (insert w C) U (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker U (projOn C)
    have hmap_C : U.map (projOn C) = S.eqRowSpace.map (projOn C) := by
      dsimp [U]
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr (Finset.subset_insert w C)]
    have hker_bot : U ⊓ LinearMap.ker (projOn C) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro y ⟨⟨δ, hδ_eq, rfl⟩, hy_ker⟩
      have hδ_kerC : δ ∈ LinearMap.ker (projOn C) := by
        rw [mem_ker_projOn_iff]
        intro x hxC
        have h0 := (mem_ker_projOn_iff C _).mp hy_ker x hxC
        rw [projOn_apply] at h0
        simpa [Finset.mem_insert_of_mem hxC] using h0
      have hδw0 : δ w = 0 := hno_u0_cyc δ ⟨hδ_eq, hδ_kerC⟩
      ext q
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hqw : q = w
      · subst hqw; simp [hδw0]
      · by_cases hqC : q ∈ C
        · simp [Finset.mem_insert_of_mem hqC, (mem_ker_projOn_iff C δ).mp hδ_kerC q hqC]
        · simp [hqw, hqC]
    rw [hmap_C, hker_bot, finrank_bot, add_zero] at hrn
    unfold rkOn
    exact hrn.symm
  have helive_eq : S.eLive (insert w R) + 1 = S.eLive R := by omega
  refine ⟨hspan_ins, helive_eq, ?_⟩
  unfold psiPotential
  omega

/-! ## Section D: Zero-Delta Parameter Reparameterizations (`complementUnpairedParam`, `swapParamAux`) -/

/-- `complementUnpairedParam` preserves `ComputesOnPairs`, `CheapSpanIndep`, `psiPotential`, and
`fullMeasure` identically. -/
theorem complementUnpairedParam_psi_eq {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x : ℕ) (hx : x ∈ S.unpairedParams) :
    let S' := S.complementUnpairedParam x hx
    S'.ComputesOnPairs f ∧
    (S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S'.psiPotential R = S.psiPotential R ∧
    S'.fullMeasure = S.fullMeasure := by
  intro S'
  have hspec := S.complementUnpairedParam_spec hcomp x hx
  have himp1 : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have h1 := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' R
    rfl rfl (fun _ _ => rfl) rfl le_rfl (fun _ _ h0 => h0)
  have h2 := psiPotential_sub_gates_le_of_same_base_sub_eqRow S' S R
    rfl rfl (fun _ _ => rfl) rfl le_rfl (fun _ _ h0 => h0)
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨hspec.1,
    fun hR => h1.2.2.1 (fun w hw => himp1 w (S.u0Vars_subset_baseVars (hR.1 hw))) hR,
    ?_, ?_⟩
  · have hle1 := h1.2.2.2.2.2.2
    have hle2 := h2.2.2.2.2.2.2
    rw [hgates] at hle1 hle2
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hmeas : S'.stepMeasure = S.stepMeasure := hspec.2.2.2.2
    omega

/-- Every base wire `w ∈ S.baseVars` satisfies `e_w + S.wireImpulse w ∈ S.eqRowSpace`. -/
lemma single_add_wireImpulse_mem_eqRowSpace {n : ℕ} (S : FairSemiCircuit n)
    {w : ℕ} (hw : w ∈ S.baseVars) :
    Finsupp.single w (1 : ZMod 2) + S.wireImpulse w ∈ S.eqRowSpace := by
  rcases Finset.mem_union.mp hw with hwp | hwa
  · unfold wireImpulse
    simp only [hwp, ↓reduceIte]
    have hzero : Finsupp.single w (1 : ZMod 2) + Finsupp.single w (1 : ZMod 2) = 0 := by
      ext q; exact zmod_two_add_self _
    rw [hzero]
    exact Submodule.zero_mem _
  · have hnotp : w ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp hwa
    unfold wireImpulse
    simp only [hnotp, hwa, ↓reduceIte]
    exact S.auxImpulseRow_mem_eqRowSpace hwa

/-- **`swapParamAux` (`AR`) Reparameterization Invariance for `Ψ` and `CheapSpanIndep`**:
exchanging an unpaired parameter `x ∈ S.unpairedParams` with an auxiliary variable
`qAux ∈ S.auxVars` satisfying `S.homImpulse x qAux = 1` preserves `ComputesOnPairs f`,
`CheapSpanIndep R`, `psiPotential R`, and `fullMeasure` identically. -/
theorem swapParamAux_psi_eq {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    let S' := S.swapParamAux x qAux hx hq hdep
    S'.ComputesOnPairs f ∧
    (S.CheapSpanIndep R → S'.CheapSpanIndep R) ∧
    S'.psiPotential R = S.psiPotential R ∧
    S'.fullMeasure = S.fullMeasure := by
  intro S'
  have hspec := S.swapParamAux_spec hcomp x qAux hx hq hdep
  rcases S.u0Vars_swapParamAux x qAux hx hq hdep with ⟨hu0_eq, hlive_eq⟩
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
  have hq_not_param : qAux ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hq
  have hx_ne_q : x ≠ qAux := fun h => hx_not_aux (h ▸ hq)
  have hx_cheap : x ∈ S.cheapCoords := S.unpairedParams_subset_cheapCoords hx
  have hq_not_ba : qAux ∉ S.bothActivePairedVars := fun h =>
    hq_not_param (S.bothActivePairedVars_subset_params h)
  have hbase_eq : S'.baseVars = S.baseVars := by
    ext w
    simp only [S', baseVars, swapParamAux, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hwp⟩) | (rfl | ⟨_, hwa⟩))
      · exact Or.inr hq
      · exact Or.inl hwp
      · exact Or.inl hx_param
      · exact Or.inr hwa
    · rintro (hwp | hwa)
      · by_cases hEq : w = x
        · subst hEq; exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hEq, hwp⟩)
      · by_cases hEq : w = qAux
        · subst hEq; exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hEq, hwa⟩)
  have hcheap' : S'.cheapCoords = insert qAux (S.cheapCoords.erase x) := by
    ext r
    have hparams' : S'.params = insert qAux (S.params.erase x) := rfl
    have hba' : S'.bothActivePairedVars = S.bothActivePairedVars := rfl
    simp only [cheapCoords, hparams', hba', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hrx, hrp⟩, hrba⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hrx, hrp, hrba⟩
    · rintro (rfl | ⟨hrx, hrp, hrba⟩)
      · exact ⟨Or.inl rfl, hq_not_ba⟩
      · exact ⟨Or.inr ⟨hrx, hrp⟩, hrba⟩
  have himp_swap :
      ∀ w ∈ S.baseVars,
        S'.wireImpulse w =
          S.wireImpulse w +
            (S.wireImpulse w x) • (Finsupp.single qAux (1 : ZMod 2) + S.wireImpulse qAux) := by
    intro w hw
    let rhs : ℕ →₀ ZMod 2 :=
      S.wireImpulse w +
        (S.wireImpulse w x) • (Finsupp.single qAux (1 : ZMod 2) + S.wireImpulse qAux)
    let δ : ℕ →₀ ZMod 2 := S'.wireImpulse w + rhs
    have hδ_decomp :
        δ =
          (Finsupp.single w (1 : ZMod 2) + S'.wireImpulse w) +
            ((Finsupp.single w (1 : ZMod 2) + S.wireImpulse w) +
              (S.wireImpulse w x) • (Finsupp.single qAux (1 : ZMod 2) + S.wireImpulse qAux)) := by
      ext r
      simp only [δ, rhs, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply]
      have hcancel2 : ∀ a b c d : ZMod 2, b + (c + d) = (a + b) + ((a + c) + d) :=
        fun a b c d => by
          calc
            b + (c + d) = (a + a) + (b + c + d) := by rw [zmod_two_add_self, zero_add]; ring
            _ = (a + b) + ((a + c) + d) := by ring
      exact hcancel2 _ _ _ _
    have hδ_mem : δ ∈ S'.eqRowSpace := by
      rw [hδ_decomp]
      refine Submodule.add_mem _
        (S'.single_add_wireImpulse_mem_eqRowSpace (hbase_eq.symm ▸ hw)) ?_
      change _ ∈ S.eqRowSpace
      exact Submodule.add_mem _ (S.single_add_wireImpulse_mem_eqRowSpace hw)
        (Submodule.smul_mem _ _
          (S.single_add_wireImpulse_mem_eqRowSpace (Finset.mem_union_right _ hq)))
    have hδ_zero : δ = 0 := by
      apply S'.eq_zero_of_mem_eqRowSpace_of_aux_zero hδ_mem
      intro a ha
      have ha_not_p' : a ∉ S'.params := fun hp =>
        Finset.disjoint_left.mp S'.disj_params_aux hp ha
      have hsw'0 : S'.wireImpulse w a = 0 := by
        rw [S'.wireImpulse_apply]; simp [ha_not_p']
      have ha_cases : a = x ∨ a ∈ S.auxVars.erase qAux := by
        have haux' : S'.auxVars = insert x (S.auxVars.erase qAux) := rfl
        exact Finset.mem_insert.mp (haux' ▸ ha)
      change S'.wireImpulse w a + rhs a = 0
      rw [hsw'0, zero_add]
      dsimp [rhs]
      rcases ha_cases with rfl | ha_er
      · have hsq0 : (Finsupp.single qAux (1 : ZMod 2)) a = 0 :=
          Finsupp.single_eq_of_ne hx_ne_q
        have hsq_imp : S.wireImpulse qAux a = 1 := by
          rw [S.wireImpulse_apply]
          simp [hx_param, hq_not_param, hq, hdep]
        simp [hsq0, hsq_imp, zmod_two_add_self]
      · rcases Finset.mem_erase.mp ha_er with ⟨ha_ne_q, ha_aux⟩
        have ha_not_p : a ∉ S.params := fun hp =>
          Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
        have hsw0 : S.wireImpulse w a = 0 := by rw [S.wireImpulse_apply]; simp [ha_not_p]
        have hsq0 : (Finsupp.single qAux (1 : ZMod 2)) a = 0 := Finsupp.single_eq_of_ne ha_ne_q
        have hsq_imp : S.wireImpulse qAux a = 0 := by rw [S.wireImpulse_apply]; simp [ha_not_p]
        simp [hsw0, hsq0, hsq_imp]
    ext r
    have hr0 : S'.wireImpulse w r + rhs r = 0 := by
      change δ r = 0; rw [hδ_zero]; rfl
    have hadd := congrArg (fun t => t + rhs r) hr0
    rwa [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
  have hspan_fn : S.CheapSpanIndep R → S'.CheapSpanIndep R := by
    intro hR
    refine ⟨hu0_eq ▸ hR.1, ?_⟩
    let shearVec : ℕ →₀ ZMod 2 :=
      Finsupp.single x (1 : ZMod 2) +
        projOn (S.cheapCoords.erase x) (S.wireImpulse qAux)
    let tInv : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
      { toFun := fun u' => projOn S.cheapCoords u' + (u' qAux) • shearVec
        map_add' := fun a b => by
          simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul]
          abel
        map_smul' := fun c a => by
          simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, smul_add] }
    have htInv :
        ∀ i : R,
          tInv (projOn S'.cheapCoords (S'.wireImpulse i.1)) =
            projOn S.cheapCoords (S.wireImpulse i.1) := by
      intro i
      have hi_base : i.1 ∈ S.baseVars := S.u0Vars_subset_baseVars (hR.1 i.2)
      have hi_imp := himp_swap i.1 hi_base
      have hu'_qAux :
          (projOn S'.cheapCoords (S'.wireImpulse i.1)) qAux = S.wireImpulse i.1 x := by
        rw [projOn_apply, hcheap']
        simp only [Finset.mem_insert_self, ↓reduceIte, hi_imp]
        have h1 : S.wireImpulse i.1 qAux = 0 := by
          rw [S.wireImpulse_apply]; simp [hq_not_param]
        have h2 : S.wireImpulse qAux qAux = 0 := by
          rw [S.wireImpulse_apply]; simp [hq_not_param]
        simp [h1, h2]
      ext r
      change (projOn S.cheapCoords (projOn S'.cheapCoords (S'.wireImpulse i.1)) +
        ((projOn S'.cheapCoords (S'.wireImpulse i.1)) qAux) • shearVec) r =
        (projOn S.cheapCoords (S.wireImpulse i.1)) r
      rw [hu'_qAux]
      simp only [shearVec, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, projOn_apply]
      by_cases hrc : r ∈ S.cheapCoords
      · by_cases hrx : r = x
        · subst hrx
          have hnot_c' : r ∉ S'.cheapCoords := by
            rw [hcheap']; simp [hx_ne_q]
          simp [hrc, hnot_c']
        · have hrc_er : r ∈ S.cheapCoords.erase x := Finset.mem_erase.mpr ⟨hrx, hrc⟩
          have hrc' : r ∈ S'.cheapCoords := by
            rw [hcheap']; exact Finset.mem_insert_of_mem hrc_er
          have hr_ne_q : r ≠ qAux := fun h =>
            hq_not_param ((Finset.mem_sdiff.mp (h ▸ hrc)).1)
          simp only [hrc, hrc', hrc_er, ↓reduceIte, Finsupp.single_eq_of_ne hrx, zero_add, hi_imp,
            Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hr_ne_q]
          rw [add_assoc, zmod_two_add_self, add_zero]
      · have hnot_er : r ∉ S.cheapCoords.erase x := fun h => hrc (Finset.erase_subset _ _ h)
        have hrx : r ≠ x := fun h => hrc (h ▸ hx_cheap)
        simp [hrc, hnot_er, Finsupp.single_eq_of_ne hrx]
    rw [linearIndependent_iff']
    intro s g hsum
    have hmap : tInv (∑ i ∈ s, g i • projOn S'.cheapCoords (S'.wireImpulse i.1)) = 0 := by
      rw [hsum, map_zero]
    rw [map_sum] at hmap
    have hmap' : (∑ i ∈ s, g i • projOn S.cheapCoords (S.wireImpulse i.1)) = 0 := by
      simpa only [map_smul, htInv] using hmap
    exact linearIndependent_iff'.mp hR.2 s g hmap'
  have hquot_eq : ∀ T : Finset ℕ, S'.quotLiveSpace T = S.quotLiveSpace T := by
    intro T
    unfold quotLiveSpace
    rw [hlive_eq]
    rfl
  have helive_eq : S'.eLive R = S.eLive R := by
    unfold eLive; rw [hquot_eq R]
  have hrk0_eq : S'.rk0 = S.rk0 := by
    unfold rk0 rkOn; rw [hu0_eq]; rfl
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree; rw [hu0_eq, hrk0_eq]
  have hunp_card : S'.unpairedParams.card = S.unpairedParams.card := by
    have h1 := S'.card_unpairedParams_add_numPairs
    have h2 := S.card_unpairedParams_add_numPairs
    have hnp : S'.numPairs = S.numPairs := hspec.2.2.1
    have heff : S'.effDim = S.effDim := hspec.2.2.2.1
    omega
  have hract_eq : S'.rAct = S.rAct := by
    unfold rAct; rw [hunp_card, hkfree_eq]
  have hqhf_eq : S'.qHomFree = S.qHomFree := by
    unfold qHomFree homFreeHalfPairs
    classical
    have hhp : S'.halfPairs = S.halfPairs := rfl
    have hdeg : ∀ v, S'.gateOutDeg v = S.gateOutDeg v := fun _ => rfl
    have hpart : S'.partner = S.partner := rfl
    rw [hhp, hu0_eq, hquot_eq S.u0Vars]
    rfl
  refine ⟨hspec.1, hspan_fn, ?_, ?_⟩
  · unfold psiPotential
    have hgates : S'.gateVars.card = S.gateVars.card := rfl
    have hnp : S'.numPairs = S.numPairs := hspec.2.2.1
    rw [hgates, helive_eq, hract_eq, hkfree_eq, hqhf_eq, hnp]
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.2.2.1
    have hmeas : S'.stepMeasure = S.stepMeasure := hspec.2.2.2.2.2.1
    omega

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
