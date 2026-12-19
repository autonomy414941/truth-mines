import TruthMines.PvsNPCircuitReductions.FiveInputsCleanReductions

/-!
# Variable-Specialization Accounting, Kernel Monotonicity, and `CheapSpanIndep` Ejection

Establishes the exact `(12, 8, 5)` potential accounting, `kFree` monotonicity (`S.kFree ≤ S'.kFree`),
and rank-1 hyperplane ejection bounds for `CheapSpanIndep` across all four parameter-space
specialization and pairing primitives (`fixUnpairedConst`, `fixPairedZero`, `fixPairedComplement`,
and `createPair`):

1. **Subtype-Free `Finset` Independence & Rank-1 Hyperplane Ejection
   (`exists_subset_linearIndependent_of_ker_le_singleton`)**:
   proves that composing a `ZMod 2`-linearly independent family over `R : Finset ℕ` with any linear
   map `L` whose kernel on `span(f '' R)` has at most one nonzero vector `v₀` preserves linear
   independence after erasing at most one element (`∃ R₀ ⊆ R, (R \ R₀).card ≤ 1`), paired with the
   `eLive` pruning bound `S.eLive R₀ ≤ S.eLive R + (R \ R₀).card`.
2. **Unified `substLin` Equation-Row & Impulse Calculus (`substSpecialization_core`)**:
   models `substEqTerms src target` as the `𝔽₂`-linear operator
   `substLin src target v = v + (v src) • substTargetVec src target`, deriving simultaneously for
   `fixUnpairedConst`, `fixPairedZero`, and `fixPairedComplement` that
   `S'.eqRowSpace = S.eqRowSpace.map (substLin src target)`,
   `S'.wireImpulse w = substLin src target (S.wireImpulse w)`, `S'.rkOn S.u0Vars = S.rk0`,
   `S.kFree ≤ S'.kFree`, and `S'.eLive R₀ ≤ S.eLive R₀`.
3. **Exact Potential & Ejection Bounds for Specializations and Pair Creation**:
   - `fixUnpairedConst_psi_raw` (`≤ 1` ejection, `Ψ(S', R₀) ≤ Ψ(S, R) + 5 + |R \ R₀|`),
   - `fixPairedZero_bothActive_psi_raw` and `fixPairedComplement_bothActive_psi_raw`
     (`0` ejections on `bothActivePairedVars`, `Ψ(S', R) ≤ Ψ(S, R) + 3`),
   - `fixPairedZero_nonHomFree_psi_raw` and `fixPairedComplement_nonHomFree_psi_raw`
     (`≤ 1` ejection, `Ψ(S', R₀) + 7 * (S'.kFree - S.kFree) ≤ Ψ(S, R) + 3 + |R \ R₀|`),
   - `createPair_psi_raw` (`≤ 2` ejections, `Ψ(S', R₀) ≤ Ψ(S, R) + 2 + |R \ R₀|`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwoSpec : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section A: Subtype-Free `Finset` Independence & Rank-1 Hyperplane Ejection -/

/-- Subtype-free characterization of `ZMod 2`-linear independence indexed by a `Finset ℕ`. -/
theorem linearIndependent_finset_iff {R : Finset ℕ} (v : ℕ → ℕ →₀ ZMod 2) :
    LinearIndependent (ZMod 2) (fun x : R => v x.1) ↔
      ∀ c : ℕ → ZMod 2, (∑ z ∈ R, c z • v z) = 0 → ∀ z ∈ R, c z = 0 := by
  classical
  constructor
  · intro hli c hsum z hz
    have hatt : (∑ x ∈ R.attach, c x.1 • v x.1) = 0 := by
      rwa [Finset.sum_attach R (fun z => c z • v z)]
    exact linearIndependent_iff'.mp hli R.attach (fun x : R => c x.1) hatt
      ⟨z, hz⟩ (Finset.mem_attach _ _)
  · intro hcrit
    rw [linearIndependent_iff']
    intro s g hsum
    let c : ℕ → ZMod 2 := fun z =>
      if hz : z ∈ R then (if (⟨z, hz⟩ : R) ∈ s then g ⟨z, hz⟩ else 0) else 0
    have hc_sum : (∑ z ∈ R, c z • v z) = 0 := by
      rw [← Finset.sum_attach R (fun z => c z • v z)]
      have hite :
          (∑ x ∈ R.attach, c x.1 • v x.1) =
            ∑ x ∈ R.attach, if x ∈ s then g x • v x.1 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [c]
        simp only [x.2, ↓reduceDIte]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [hite, ← Finset.sum_filter]
      have hfilt : R.attach.filter (fun x => x ∈ s) = s := by
        ext x
        simp [Finset.mem_attach]
      rwa [hfilt]
    intro i hi
    have h0 := hcrit c hc_sum i.1 i.2
    dsimp [c] at h0
    simpa [i.2, hi] using h0

/-- **Rank-1 Hyperplane Ejection Theorem over `𝔽₂`**:
if `{f z | z ∈ R}` is `𝔽₂`-linearly independent and `L` is an `𝔽₂`-linear map whose kernel on
`span {f z | z ∈ R}` contains at most one nonzero vector `v₀`, then erasing at most one element of
`R` restores `𝔽₂`-linear independence of `{L (f z) | z ∈ R₀}`. -/
theorem exists_subset_linearIndependent_of_ker_le_singleton
    {R : Finset ℕ} (f : ℕ → ℕ →₀ ZMod 2)
    (hli : LinearIndependent (ZMod 2) (fun x : R => f x.1))
    (L : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2))
    (v₀ : ℕ →₀ ZMod 2)
    (hker : ∀ u : ℕ →₀ ZMod 2,
      u ∈ Submodule.span (ZMod 2) (Set.range fun x : R => f x.1) →
      L u = 0 → u = 0 ∨ u = v₀) :
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      LinearIndependent (ZMod 2) (fun x : R₀ => L (f x.1)) := by
  classical
  by_cases hli' : LinearIndependent (ZMod 2) (fun x : R => L (f x.1))
  · refine ⟨R, Finset.Subset.refl R, ?_, hli'⟩
    simp
  · have hnot := mt (linearIndependent_finset_iff (fun z => L (f z))).mpr hli'
    push Not at hnot
    rcases hnot with ⟨c₁, hsum₁, w, hwR, hcw_ne⟩
    have hcw1 : c₁ w = 1 := by
      rcases zmod_two_eq_zero_or_one (c₁ w) with h0 | h1
      · exact (hcw_ne h0).elim
      · exact h1
    let u₁ : ℕ →₀ ZMod 2 := ∑ z ∈ R, c₁ z • f z
    have hu₁_span : u₁ ∈ Submodule.span (ZMod 2) (Set.range fun x : R => f x.1) := by
      dsimp [u₁]
      rw [← Finset.sum_attach R (fun z => c₁ z • f z)]
      exact Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ (c₁ x.1) (Submodule.subset_span ⟨x, rfl⟩)
    have hLu₁ : L u₁ = 0 := by
      dsimp [u₁]; rw [map_sum]; simpa only [map_smul] using hsum₁
    have hu₁_ne : u₁ ≠ 0 := fun h0 =>
      hcw_ne ((linearIndependent_finset_iff f).mp hli c₁ h0 w hwR)
    have hu₁_eq : u₁ = v₀ := (hker u₁ hu₁_span hLu₁).resolve_left hu₁_ne
    refine ⟨R.erase w, Finset.erase_subset w R, ?_, ?_⟩
    · have hsdiff : R \ R.erase w = {w} := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hzR, hnot_er⟩
          by_contra hne
          exact hnot_er ⟨hne, hzR⟩
        · rintro rfl
          exact ⟨hwR, fun h => h.1 rfl⟩
      rw [hsdiff, Finset.card_singleton]
    · rw [(linearIndependent_finset_iff (fun z => L (f z)))]
      intro c₂ hsum₂ z₀ hz₀
      by_contra hcz₀_ne
      let c₂' : ℕ → ZMod 2 := fun z => if z = w then 0 else c₂ z
      have hsum_eq : ∀ g : ℕ → ℕ →₀ ZMod 2,
          (∑ z ∈ R, c₂' z • g z) = ∑ z ∈ R.erase w, c₂ z • g z := by
        intro g
        conv_lhs => rw [← Finset.insert_erase hwR, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hcw0 : c₂' w = 0 := by simp [c₂']
        rw [hcw0, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun z hz_er => ?_
        have hzw : z ≠ w := (Finset.mem_erase.mp hz_er).1
        simp [c₂', hzw]
      let u₂ : ℕ →₀ ZMod 2 := ∑ z ∈ R, c₂' z • f z
      have hu₂_span : u₂ ∈ Submodule.span (ZMod 2) (Set.range fun x : R => f x.1) := by
        dsimp [u₂]
        rw [← Finset.sum_attach R (fun z => c₂' z • f z)]
        exact Submodule.sum_mem _ fun x _ =>
          Submodule.smul_mem _ (c₂' x.1) (Submodule.subset_span ⟨x, rfl⟩)
      have hLu₂ : L u₂ = 0 := by
        dsimp [u₂]; rw [map_sum]
        have h1 : (∑ x ∈ R, L (c₂' x • f x)) = ∑ x ∈ R, c₂' x • L (f x) :=
          Finset.sum_congr rfl fun _ _ => map_smul L _ _
        rw [h1, hsum_eq (fun z => L (f z)), hsum₂]
      have hz₀_ne_w : z₀ ≠ w := (Finset.mem_erase.mp hz₀).1
      have hz₀_R : z₀ ∈ R := (Finset.mem_erase.mp hz₀).2
      have hu₂_ne : u₂ ≠ 0 := by
        intro h0
        have hcz := (linearIndependent_finset_iff f).mp hli c₂' h0 z₀ hz₀_R
        simp [c₂', hz₀_ne_w] at hcz
        exact hcz₀_ne hcz
      have hu₂_eq : u₂ = v₀ := (hker u₂ hu₂_span hLu₂).resolve_left hu₂_ne
      have hsum12 : (∑ z ∈ R, (c₁ z + c₂' z) • f z) = 0 := by
        have hsplit : (∑ z ∈ R, (c₁ z + c₂' z) • f z) = u₁ + u₂ := by
          dsimp [u₁, u₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => add_smul (c₁ z) (c₂' z) (f z)
        rw [hsplit, hu₁_eq, hu₂_eq]
        ext q
        exact zmod_two_add_self (v₀ q)
      have hw0 := (linearIndependent_finset_iff f).mp hli (fun z => c₁ z + c₂' z) hsum12 w hwR
      simp [c₂', hcw1] at hw0

namespace FairSemiCircuit

/-- Pruning `R` to a subset `R₀ ⊆ R` (for `R ⊆ S.u0Vars`) increases `S.eLive` by at most
`(R \ R₀).card`. -/
theorem eLive_le_add_card_sdiff {n : ℕ} (S : FairSemiCircuit n)
    {R₀ R : Finset ℕ} (hsub : R₀ ⊆ R) (hR : R ⊆ S.u0Vars) :
    S.eLive R₀ ≤ S.eLive R + (R \ R₀).card := by
  have hdisjR : Disjoint R S.liveVars :=
    Disjoint.mono_left hR S.disjoint_u0Vars_liveVars
  have hdisj0 : Disjoint R₀ S.liveVars :=
    Disjoint.mono_left (Finset.Subset.trans hsub hR) S.disjoint_u0Vars_liveVars
  have hidR := S.eLive_add_rkOn_eq R hdisjR
  have hid0 := S.eLive_add_rkOn_eq R₀ hdisj0
  have hrk_R : S.rkOn R ≤ (R \ R₀).card + S.rkOn R₀ := by
    have hunion : R₀ ∪ R = R := Finset.union_eq_right.mpr hsub
    simpa [hunion] using S.rkOn_union_le R₀ R
  have hrk_live_mono : S.rkOn (S.liveVars ∪ R₀) ≤ S.rkOn (S.liveVars ∪ R) := by
    unfold rkOn
    have hsub_u : S.liveVars ∪ R₀ ⊆ S.liveVars ∪ R := Finset.union_subset_union_right hsub
    have hmap :
        S.eqRowSpace.map (projOn (S.liveVars ∪ R₀)) =
          (S.eqRowSpace.map (projOn (S.liveVars ∪ R))).map (projOn (S.liveVars ∪ R₀)) := by
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr hsub_u]
    have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn (S.liveVars ∪ R))) :=
      finiteDimensional_of_le_range_projOn (S.liveVars ∪ R) _
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    rw [hmap]
    exact Submodule.finrank_map_le _ _
  omega

/-! ## Section B: Unified `substLin` Equation-Row & Impulse Calculus -/

/-- Support vector toggled when substituting `src ← target` (`e_src` for `none`, `e_src + e_w` for
`some w`). -/
noncomputable def substTargetVec (src : ℕ) : Option ℕ → (ℕ →₀ ZMod 2)
  | none => Finsupp.single src (1 : ZMod 2)
  | some w => Finsupp.single src (1 : ZMod 2) + Finsupp.single w (1 : ZMod 2)

/-- `𝔽₂`-linear operator executing symmetric-difference substitution `src ← target` on coordinate
vectors in `ℕ →₀ ZMod 2`. -/
noncomputable def substLin (src : ℕ) (target : Option ℕ) :
    (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) where
  toFun v := v + (v src) • substTargetVec src target
  map_add' a b := by
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul]
    abel
  map_smul' c a := by
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

lemma substTargetVec_apply_of_ne (src : ℕ) (target : Option ℕ) {q : ℕ}
    (hqs : q ≠ src) (hqt : ∀ t ∈ target, q ≠ t) :
    substTargetVec src target q = 0 := by
  cases target with
  | none =>
      dsimp [substTargetVec]
      exact Finsupp.single_eq_of_ne hqs
  | some w =>
      dsimp [substTargetVec]
      have hqw : q ≠ w := hqt w rfl
      simp [Finsupp.single_eq_of_ne hqs, Finsupp.single_eq_of_ne hqw]

lemma substLin_apply_src (src : ℕ) {target : Option ℕ}
    (ht : ∀ w ∈ target, w ≠ src) (v : ℕ →₀ ZMod 2) :
    substLin src target v src = 0 := by
  change v src + (v src) * substTargetVec src target src = 0
  have h1 : substTargetVec src target src = 1 := by
    cases target with
    | none => simp [substTargetVec]
    | some w =>
        have hne : src ≠ w := (ht w rfl).symm
        simp [substTargetVec, Finsupp.single_eq_of_ne hne]
  rw [h1, mul_one, zmod_two_add_self]

/-- `finsetVec` intertwines `substEqTerms src target` with `substLin src target`. -/
theorem finsetVec_substEqTerms (src : ℕ) {target : Option ℕ}
    (ht : ∀ w ∈ target, w ≠ src) (T : Finset ℕ) :
    finsetVec (substEqTerms src target T) = substLin src target (finsetVec T) := by
  ext q
  change finsetVec (substEqTerms src target T) q =
    finsetVec T q + (finsetVec T src) * substTargetVec src target q
  by_cases hsrc : src ∈ T
  · have hT_src : finsetVec T src = 1 := by rw [finsetVec_apply]; simp [hsrc]
    rw [hT_src, one_mul]
    cases htar : target with
    | none =>
        simp only [substEqTerms, hsrc, ↓reduceIte, substTargetVec, finsetVec_apply,
          Finset.mem_erase]
        by_cases hqs : q = src
        · subst hqs; simp [hsrc, zmod_two_add_self]
        · simp [hqs, Finsupp.single_eq_of_ne hqs]
    | some w =>
        have hw_ne : w ≠ src := ht w htar
        by_cases hqs : q = src
        · subst hqs
          have hnot : q ∉ substEqTerms q (some w) T :=
            substEqTerms_notMem_src (fun z hz => by
              simp only [Option.mem_def, Option.some.injEq] at hz
              subst hz; exact hw_ne) T
          rw [finsetVec_apply, hT_src]
          simp [hnot, substTargetVec, Finsupp.single_eq_of_ne hw_ne.symm, zmod_two_add_self]
        · by_cases hqw : q = w
          · subst hqw
            have hw_er_iff : q ∈ T.erase src ↔ q ∈ T := Finset.mem_erase.trans
              ⟨fun h => h.2, fun h => ⟨hw_ne, h⟩⟩
            simp only [substEqTerms, hsrc, ↓reduceIte, substTargetVec, Finsupp.coe_add,
              Pi.add_apply, Finsupp.single_eq_of_ne hw_ne, Finsupp.single_eq_same, zero_add]
            by_cases hqT : q ∈ T
            · have hq_er : q ∈ T.erase src := hw_er_iff.mpr hqT
              simp [hq_er, finsetVec_apply, hqT, zmod_two_add_self]
            · have hq_not_er : q ∉ T.erase src := fun h => hqT (hw_er_iff.mp h)
              simp [hq_not_er, finsetVec_apply, hqT]
          · simp only [substEqTerms, hsrc, ↓reduceIte, substTargetVec, Finsupp.coe_add,
              Pi.add_apply, Finsupp.single_eq_of_ne hqs, Finsupp.single_eq_of_ne hqw, add_zero]
            by_cases hw_er : w ∈ T.erase src <;>
              simp [hw_er, finsetVec_apply, Finset.mem_erase, Finset.mem_insert, hqs, hqw]
  · have hT_src : finsetVec T src = 0 := by rw [finsetVec_apply]; simp [hsrc]
    rw [hT_src, zero_mul, add_zero]
    simp [substEqTerms, hsrc]

/-- **Master Linear-Algebraic Core for Parameter Specializations
(`fixUnpairedConst`, `fixPairedZero`, `fixPairedComplement`)**:
derives `baseVars`, `gateOutDeg` outside `{src} ∪ target`, `u0Vars` monotonicity, `eqRowSpace`
and `wireImpulse` under `substLin`, `rkOn S.u0Vars = S.rk0`, `S.kFree ≤ S'.kFree`,
`S'.eLive R₀ ≤ S.eLive R₀`, and `homFreeHalfPairs` preservation outside `{src} ∪ target`. -/
theorem substSpecialization_core {n : ℕ} (S S' : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (off : ZMod 2)
    (hsrc_param : src ∈ S.params)
    (htarget_param : ∀ t ∈ target, t ∈ S.params.erase src)
    (hparams' : S'.params = S.params.erase src)
    (haux' : S'.auxVars = S.auxVars)
    (heqIds' : S'.eqIds = S.eqIds)
    (heqTerms' : ∀ e, S'.eqTerms e = substEqTerms src target (S.eqTerms e))
    (hgateVars' : S'.gateVars = S.gateVars)
    (hgates' : ∀ g, S'.gates g = rerouteSemiGate src target off (S.gates g))
    (hout' : S'.output = rerouteSemiOutput src target off S.output)
    (hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase src)
    (hpart_eq : ∀ q ∈ S'.pairedVars, S'.partner q = S.partner q)
    (hsrc_not_u0 : src ∉ S.u0Vars)
    (htarget_not_u0 : ∀ t ∈ target, t ∉ S.u0Vars) :
    S'.baseVars = S.baseVars.erase src ∧
    (∀ v : ℕ, v ≠ src → (∀ t ∈ target, v ≠ t) → S'.gateOutDeg v = S.gateOutDeg v) ∧
    S.u0Vars ⊆ S'.u0Vars ∧
    S'.liveVars ⊆ S.liveVars.erase src ∧
    S'.eqRowSpace = S.eqRowSpace.map (substLin src target) ∧
    (∀ w ∈ S'.baseVars, S'.wireImpulse w = substLin src target (S.wireImpulse w)) ∧
    S'.rkOn S.u0Vars = S.rk0 ∧
    S.kFree ≤ S'.kFree ∧
    (∀ R₀ : Finset ℕ, R₀ ⊆ S.u0Vars → S'.eLive R₀ ≤ S.eLive R₀) ∧
    (∀ q ∈ S.homFreeHalfPairs, q ∈ S'.pairedVars →
      (∀ t ∈ target, q ≠ t ∧ S.partner q ≠ t) → q ∈ S'.homFreeHalfPairs) := by
  have ht_ne_src : ∀ t ∈ target, t ≠ src := fun t ht =>
    (Finset.mem_erase.mp (htarget_param t ht)).1
  have hsrc_not_aux : src ∉ S.auxVars :=
    Finset.disjoint_left.mp S.disj_params_aux hsrc_param
  have hbase' : S'.baseVars = S.baseVars.erase src := by
    ext z
    simp only [baseVars, hparams', haux', Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (⟨hzs, hzp⟩ | hza)
      · exact ⟨hzs, Or.inl hzp⟩
      · exact ⟨fun h => hsrc_not_aux (h ▸ hza), Or.inr hza⟩
    · rintro ⟨hzs, hzp | hza⟩
      · exact Or.inl ⟨hzs, hzp⟩
      · exact Or.inr hza
  have hdeg_other :
      ∀ v : ℕ, v ≠ src → (∀ t ∈ target, v ≠ t) → S'.gateOutDeg v = S.gateOutDeg v := by
    intro v hvs hvt
    have ht_ne_some : target ≠ some v := by
      intro hEq
      exact hvt v (by simp [hEq]) rfl
    have hl_eq :
        (S'.gateVars.filter fun g => (S'.gates g).left = some v) =
          (S.gateVars.filter fun g => (S.gates g).left = some v) := by
      ext g
      simp only [hgateVars', hgates', rerouteSemiGate, Finset.mem_filter]
      by_cases hls : (S.gates g).left = some src
      · simp [hls, ht_ne_some, Option.some.injEq, hvs.symm]
      · simp [hls]
    have hr_eq :
        (S'.gateVars.filter fun g => (S'.gates g).right = some v) =
          (S.gateVars.filter fun g => (S.gates g).right = some v) := by
      ext g
      simp only [hgateVars', hgates', rerouteSemiGate, Finset.mem_filter]
      by_cases hrs : (S.gates g).right = some src
      · simp [hrs, ht_ne_some, Option.some.injEq, hvs.symm]
      · simp [hrs]
    have ho_eq : (S'.output.wire = some v) ↔ (S.output.wire = some v) := by
      rw [hout']
      unfold rerouteSemiOutput
      by_cases hos : S.output.wire = some src
      · simp [hos, ht_ne_some, Option.some.injEq, hvs.symm]
      · simp [hos]
    unfold gateOutDeg
    rw [hl_eq, hr_eq]
    by_cases hov : S.output.wire = some v
    · simp [hov, ho_eq.mpr hov]
    · have hnot' : S'.output.wire ≠ some v := fun h => hov (ho_eq.mp h)
      simp [hov, hnot']
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := by
    intro z hz
    have hzs : z ≠ src := fun h => hsrc_not_u0 (h ▸ hz)
    have hzt : ∀ t ∈ target, z ≠ t := fun t ht hEq => htarget_not_u0 t ht (hEq ▸ hz)
    rcases Finset.mem_filter.mp hz with ⟨hz_sd, hz_deg⟩
    rcases Finset.mem_sdiff.mp hz_sd with ⟨hz_base, hz_not_pv⟩
    have hz_base' : z ∈ S'.baseVars := by
      rw [hbase']; exact Finset.mem_erase.mpr ⟨hzs, hz_base⟩
    have hz_not_pv' : z ∉ S'.pairedVars := fun hpv' =>
      hz_not_pv ((Finset.mem_erase.mp (hpv_sub hpv')).2)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hz_base', hz_not_pv'⟩, (hdeg_other z hzs hzt).trans hz_deg⟩
  have hlive_sub : S'.liveVars ⊆ S.liveVars.erase src := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hz_base', hz_not_u0'⟩
    rw [hbase'] at hz_base'
    rcases Finset.mem_erase.mp hz_base' with ⟨hzs, hz_base⟩
    exact Finset.mem_erase.mpr ⟨hzs, Finset.mem_sdiff.mpr ⟨hz_base, fun h => hz_not_u0' (hu0_sub h)⟩⟩
  have heqRow' : S'.eqRowSpace = S.eqRowSpace.map (substLin src target) := by
    unfold eqRowSpace
    rw [heqIds', ← Submodule.span_image]
    congr 1
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨S.eqRow e, ⟨e, he, rfl⟩, ?_⟩
      unfold eqRow
      rw [heqTerms' e, finsetVec_substEqTerms src ht_ne_src]
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e, he, ?_⟩
      unfold eqRow
      rw [heqTerms' e, finsetVec_substEqTerms src ht_ne_src]
  have himp' :
      ∀ w ∈ S'.baseVars, S'.wireImpulse w = substLin src target (S.wireImpulse w) := by
    intro w hw'
    have hw_er : w ∈ S.baseVars.erase src := hbase' ▸ hw'
    rcases Finset.mem_erase.mp hw_er with ⟨hws, hw_base⟩
    let rhs := substLin src target (S.wireImpulse w)
    let δ := S'.wireImpulse w + rhs
    have hsingle_fix : substLin src target (Finsupp.single w (1 : ZMod 2)) =
        Finsupp.single w (1 : ZMod 2) := by
      have h0 : (Finsupp.single w (1 : ZMod 2)) src = 0 :=
        Finsupp.single_eq_of_ne hws.symm
      change Finsupp.single w (1 : ZMod 2) +
        ((Finsupp.single w (1 : ZMod 2)) src) • substTargetVec src target =
        Finsupp.single w (1 : ZMod 2)
      rw [h0, zero_smul, add_zero]
    have hrhs_rel : Finsupp.single w (1 : ZMod 2) + rhs ∈ S'.eqRowSpace := by
      rw [heqRow']
      refine ⟨Finsupp.single w (1 : ZMod 2) + S.wireImpulse w,
        S.single_add_wireImpulse_mem_eqRowSpace hw_base, ?_⟩
      rw [map_add, hsingle_fix]
    have hδ_eq :
        δ = (Finsupp.single w (1 : ZMod 2) + S'.wireImpulse w) +
              (Finsupp.single w (1 : ZMod 2) + rhs) := by
      ext q
      simp only [δ, Finsupp.coe_add, Pi.add_apply]
      have hc : ∀ a b c : ZMod 2, b + c = (a + b) + (a + c) := fun a b c => by
        calc
          b + c = (a + a) + (b + c) := by rw [zmod_two_add_self, zero_add]
          _ = (a + b) + (a + c) := by ring
      exact hc _ _ _
    have hδ_mem : δ ∈ S'.eqRowSpace := by
      rw [hδ_eq]
      exact Submodule.add_mem _ (S'.single_add_wireImpulse_mem_eqRowSpace hw') hrhs_rel
    have hδ_zero : δ = 0 := by
      apply S'.eq_zero_of_mem_eqRowSpace_of_aux_zero hδ_mem
      intro a ha'
      have ha_aux : a ∈ S.auxVars := haux' ▸ ha'
      have ha_not_p' : a ∉ S'.params := fun hp =>
        Finset.disjoint_left.mp S'.disj_params_aux hp ha'
      have ha_not_p : a ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
      have ha_ne_src : a ≠ src := fun h => ha_not_p (h ▸ hsrc_param)
      have ha_ne_t : ∀ t ∈ target, a ≠ t := fun t ht h =>
        ha_not_p (Finset.erase_subset _ _ (h ▸ htarget_param t ht))
      change S'.wireImpulse w a +
        (S.wireImpulse w a + (S.wireImpulse w src) * substTargetVec src target a) = 0
      have h1 : S'.wireImpulse w a = 0 := by rw [S'.wireImpulse_apply]; simp [ha_not_p']
      have h2 : S.wireImpulse w a = 0 := by rw [S.wireImpulse_apply]; simp [ha_not_p]
      rw [h1, h2, substTargetVec_apply_of_ne src target ha_ne_src ha_ne_t]
      simp
    ext q
    have hq0 : S'.wireImpulse w q + rhs q = 0 := by change δ q = 0; rw [hδ_zero]; rfl
    have hadd := congrArg (fun t => t + rhs q) hq0
    rwa [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
  have hproj_sub_u0 :
      ∀ U : Finset ℕ, U ⊆ S.u0Vars →
        (projOn U).comp (substLin src target) = projOn U := by
    intro U hU
    apply LinearMap.ext
    intro v
    ext q
    simp only [LinearMap.coe_comp, Function.comp_apply, projOn_apply]
    by_cases hqU : q ∈ U
    · have hqu0 : q ∈ S.u0Vars := hU hqU
      have hqs : q ≠ src := fun h => hsrc_not_u0 (h ▸ hqu0)
      have hqt : ∀ t ∈ target, q ≠ t := fun t ht h => htarget_not_u0 t ht (h ▸ hqu0)
      change (if q ∈ U then v q + v src * substTargetVec src target q else 0) = _
      simp [hqU, substTargetVec_apply_of_ne src target hqs hqt]
    · simp [hqU]
  have hrkOn_old_u0 : S'.rkOn S.u0Vars = S.rk0 := by
    unfold rk0 rkOn
    rw [heqRow', ← Submodule.map_comp, hproj_sub_u0 S.u0Vars (Finset.Subset.refl _)]
  have hkFree_le : S.kFree ≤ S'.kFree := by
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_le : S'.rk0 ≤ (S'.u0Vars \ S.u0Vars).card + S.rk0 := by
      rw [← hrkOn_old_u0]
      unfold rk0
      simpa [hunion] using S'.rkOn_union_le S.u0Vars S'.u0Vars
    have hcard_sdiff : (S'.u0Vars \ S.u0Vars).card = S'.u0Vars.card - S.u0Vars.card :=
      Finset.card_sdiff_of_subset hu0_sub
    have hcard_le : S.u0Vars.card ≤ S'.u0Vars.card := Finset.card_le_card hu0_sub
    have hrk_bound : S.rk0 ≤ S.u0Vars.card := S.rk0_le_card_u0Vars
    unfold kFree
    omega
  have helive_mono : ∀ R₀ : Finset ℕ, R₀ ⊆ S.u0Vars → S'.eLive R₀ ≤ S.eLive R₀ := by
    intro R₀ hR₀
    let Φ : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
      (projOn S'.liveVars).comp (substLin src target)
    have hsub_map : S'.quotLiveSpace R₀ ≤ (S.quotLiveSpace R₀).map Φ := by
      rintro _ ⟨v', ⟨hv'_eq, hv'_ker⟩, rfl⟩
      rw [heqRow'] at hv'_eq
      rcases hv'_eq with ⟨v, hv_eq, rfl⟩
      have hv_ker : v ∈ LinearMap.ker (projOn R₀) := by
        change projOn R₀ v = 0
        rw [← hproj_sub_u0 R₀ hR₀]
        exact hv'_ker
      refine ⟨projOn S.liveVars v, ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩, ?_⟩
      ext q
      simp only [Φ, LinearMap.coe_comp, Function.comp_apply, projOn_apply]
      by_cases hqL' : q ∈ S'.liveVars
      · have hqL : q ∈ S.liveVars := (Finset.mem_erase.mp (hlive_sub hqL')).2
        have hsrcL : src ∈ S.liveVars :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hsrc_param, hsrc_not_u0⟩
        change (if q ∈ S'.liveVars then
            projOn S.liveVars v q + projOn S.liveVars v src * substTargetVec src target q
          else 0) =
          if q ∈ S'.liveVars then v q + v src * substTargetVec src target q else 0
        simp [hqL', projOn_apply, hqL, hsrcL]
      · simp [hqL']
    have : Module.Finite (ZMod 2) ((S.quotLiveSpace R₀).map Φ) :=
      finiteDimensional_of_le_range_projOn S'.liveVars _
        (by rintro _ ⟨u, _, rfl⟩; exact ⟨substLin src target u, rfl⟩)
    have : Module.Finite (ZMod 2) (S.quotLiveSpace R₀) :=
      finiteDimensional_of_le_range_projOn S.liveVars _
        (by rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩)
    unfold eLive
    exact le_trans (Submodule.finrank_mono hsub_map) (Submodule.finrank_map_le Φ _)
  have hhf_pres :
      ∀ q ∈ S.homFreeHalfPairs, q ∈ S'.pairedVars →
        (∀ t ∈ target, q ≠ t ∧ S.partner q ≠ t) → q ∈ S'.homFreeHalfPairs := by
    intro q hq hq_pv' hqt
    unfold homFreeHalfPairs at hq ⊢
    classical
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, hquot0⟩
    rcases Finset.mem_filter.mp hq_hp with ⟨hq_pv, hq_lt⟩
    have hqs : q ≠ src := (Finset.mem_erase.mp (hpv_sub hq_pv')).1
    have hpart_q : S'.partner q = S.partner q := hpart_eq q hq_pv'
    have hrq_pv' : S.partner q ∈ S'.pairedVars :=
      hpart_q ▸ S'.partner_mem q hq_pv'
    have hrqs : S.partner q ≠ src := (Finset.mem_erase.mp (hpv_sub hrq_pv')).1
    have hq_hp' : q ∈ S'.halfPairs := by
      refine Finset.mem_filter.mpr ⟨hq_pv', ?_⟩
      rwa [hpart_q]
    refine Finset.mem_filter.mpr ⟨hq_hp',
      (hdeg_other q hqs (fun t ht => (hqt t ht).1)).trans hd1,
      hpart_q.symm ▸ (hdeg_other (S.partner q) hrqs (fun t ht => (hqt t ht).2)).trans hd2,
      ?_⟩
    rintro _ ⟨v', ⟨hv'_eq, hv'_ker'⟩, rfl⟩
    rw [heqRow'] at hv'_eq
    rcases hv'_eq with ⟨v, hv_eq, rfl⟩
    have hv'_ker_old : substLin src target v ∈ LinearMap.ker (projOn S.u0Vars) :=
      ker_projOn_antitone hu0_sub hv'_ker'
    have hv_ker_old : v ∈ LinearMap.ker (projOn S.u0Vars) := by
      change projOn S.u0Vars v = 0
      rw [← hproj_sub_u0 S.u0Vars (Finset.Subset.refl _)]
      exact hv'_ker_old
    have hv_live0 := hquot0 (projOn S.liveVars v) ⟨v, ⟨hv_eq, hv_ker_old⟩, rfl⟩
    have hq_live : q ∈ S.liveVars :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hq_pv),
        fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hq_pv⟩
    have hrq_pv : S.partner q ∈ S.pairedVars := S.partner_mem q hq_pv
    have hrq_live : S.partner q ∈ S.liveVars :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hrq_pv),
        fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hrq_pv⟩
    have hvq0 : v q = 0 := by
      have h0 := hv_live0.1; rw [projOn_apply] at h0; simpa [hq_live] using h0
    have hvrq0 : v (S.partner q) = 0 := by
      have h0 := hv_live0.2; rw [projOn_apply] at h0; simpa [hrq_live] using h0
    have hsub_q0 : substLin src target v q = 0 := by
      change v q + v src * substTargetVec src target q = 0
      rw [hvq0, substTargetVec_apply_of_ne src target hqs (fun t ht => (hqt t ht).1)]
      simp
    have hsub_rq0 : substLin src target v (S.partner q) = 0 := by
      change v (S.partner q) + v src * substTargetVec src target (S.partner q) = 0
      rw [hvrq0, substTargetVec_apply_of_ne src target hrqs (fun t ht => (hqt t ht).2)]
      simp
    rw [hpart_q]
    constructor
    · rw [projOn_apply]; simp [hsub_q0]
    · rw [projOn_apply]; simp [hsub_rq0]
  exact ⟨hbase', hdeg_other, hu0_sub, hlive_sub, heqRow', himp', hrkOn_old_u0, hkFree_le,
    helive_mono, hhf_pres⟩

/-! ## Section C: Unified `CheapSpanIndep` Ejection & Potential Bounds for Specializations -/

lemma bothActivePairedVars_partner_iff {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    S.partner p ∈ S.bothActivePairedVars ↔ p ∈ S.bothActivePairedVars := by
  simp only [bothActivePairedVars, Finset.mem_filter, S.partner_mem p hp, hp,
    S.partner_invol p hp, true_and, and_comm]

lemma cheapCoords_partner_iff {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    S.partner p ∈ S.cheapCoords ↔ p ∈ S.cheapCoords := by
  simp only [cheapCoords, Finset.mem_sdiff, S.paired_sub (S.partner_mem p hp),
    S.paired_sub hp, S.bothActivePairedVars_partner_iff hp]

lemma mem_homFreeHalfPairs_sub {n : ℕ} (S : FairSemiCircuit n)
    {q : ℕ} (hq : q ∈ S.homFreeHalfPairs) :
    q ∈ S.pairedVars ∧ S.gateOutDeg q = 0 ∧ S.gateOutDeg (S.partner q) = 0 := by
  unfold homFreeHalfPairs at hq
  classical
  rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, _⟩
  exact ⟨(Finset.mem_filter.mp hq_hp).1, hd1, hd2⟩

/-- Zero-ejection `CheapSpanIndep` preservation when `{src} ∪ target` is disjoint from
`S.cheapCoords` and `S.cheapCoords ⊆ S'.cheapCoords`. -/
theorem cheapSpanIndep_of_substLin_disjoint {n : ℕ} (S S' : FairSemiCircuit n)
    {R : Finset ℕ} (hR : S.CheapSpanIndep R)
    (src : ℕ) (target : Option ℕ)
    (hsrc_not_u0 : src ∉ S.u0Vars)
    (hbase' : S'.baseVars = S.baseVars.erase src)
    (hu0_sub : S.u0Vars ⊆ S'.u0Vars)
    (himp' : ∀ w ∈ S'.baseVars, S'.wireImpulse w = substLin src target (S.wireImpulse w))
    (hsrc_not_cheap : src ∉ S.cheapCoords)
    (htarget_not_cheap : ∀ t ∈ target, t ∉ S.cheapCoords)
    (hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords) :
    S'.CheapSpanIndep R := by
  refine ⟨Finset.Subset.trans hR.1 hu0_sub, ?_⟩
  have hsame :
      (fun x : R => projOn S.cheapCoords (S'.wireImpulse x.1)) =
        (fun x : R => projOn S.cheapCoords (S.wireImpulse x.1)) := by
    ext x q
    have hx_u0 : x.1 ∈ S.u0Vars := hR.1 x.2
    have hxs : x.1 ≠ src := fun h => hsrc_not_u0 (h ▸ hx_u0)
    have hx_base' : x.1 ∈ S'.baseVars := by
      rw [hbase']; exact Finset.mem_erase.mpr ⟨hxs, S.u0Vars_subset_baseVars hx_u0⟩
    rw [projOn_apply, projOn_apply, himp' x.1 hx_base']
    by_cases hqc : q ∈ S.cheapCoords
    · have hqs : q ≠ src := fun h => hsrc_not_cheap (h ▸ hqc)
      have hqt : ∀ t ∈ target, q ≠ t := fun t ht h => htarget_not_cheap t ht (h ▸ hqc)
      change (if q ∈ S.cheapCoords then
          S.wireImpulse x.1 q + S.wireImpulse x.1 src * substTargetVec src target q else 0) = _
      simp [hqc, substTargetVec_apply_of_ne src target hqs hqt]
    · simp [hqc]
  have hli_old : LinearIndependent (ZMod 2)
      (fun x : R => projOn S.cheapCoords (S'.wireImpulse x.1)) := by
    rw [hsame]; exact hR.2
  exact linearIndependent_projOn_mono hcheap_sub hli_old

/-- Rank-1 hyperplane ejection for `CheapSpanIndep` across any `substLin src target` specialization
satisfying `S.cheapCoords.erase src ⊆ S'.cheapCoords`. -/
theorem exists_cheapSpanIndep_of_substLin {n : ℕ} (S S' : FairSemiCircuit n)
    {R : Finset ℕ} (hR : S.CheapSpanIndep R)
    (src : ℕ) (target : Option ℕ)
    (ht_ne_src : ∀ t ∈ target, t ≠ src)
    (hsrc_not_u0 : src ∉ S.u0Vars)
    (hbase' : S'.baseVars = S.baseVars.erase src)
    (hu0_sub : S.u0Vars ⊆ S'.u0Vars)
    (himp' : ∀ w ∈ S'.baseVars, S'.wireImpulse w = substLin src target (S.wireImpulse w))
    (ht_cheap_iff : ∀ t ∈ target, (t ∈ S.cheapCoords ↔ src ∈ S.cheapCoords))
    (hcheap_er_sub : S.cheapCoords.erase src ⊆ S'.cheapCoords) :
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S'.CheapSpanIndep R₀ := by
  classical
  let f : ℕ → ℕ →₀ ZMod 2 := fun z => projOn S.cheapCoords (S.wireImpulse z)
  let L : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
    (projOn (S.cheapCoords.erase src)).comp (substLin src target)
  let v₀ : ℕ →₀ ZMod 2 := if src ∈ S.cheapCoords then substTargetVec src target else 0
  have hspan_supp :
      ∀ u ∈ Submodule.span (ZMod 2) (Set.range fun x : R => f x.1),
        projOn S.cheapCoords u = u := by
    intro u hu
    have hmem : u ∈ LinearMap.ker (projOn S.cheapCoords - LinearMap.id) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨x, rfl⟩
        change projOn S.cheapCoords (projOn S.cheapCoords (S.wireImpulse x.1)) -
          projOn S.cheapCoords (S.wireImpulse x.1) = 0
        have hidem : (projOn S.cheapCoords).comp (projOn S.cheapCoords) = projOn S.cheapCoords := by
          rw [projOn_comp, Finset.inter_self]
        have h1 := LinearMap.congr_fun hidem (S.wireImpulse x.1)
        dsimp at h1
        rw [h1, sub_self]
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    exact sub_eq_zero.mp hmem
  have hker :
      ∀ u : ℕ →₀ ZMod 2,
        u ∈ Submodule.span (ZMod 2) (Set.range fun x : R => f x.1) →
        L u = 0 → u = 0 ∨ u = v₀ := by
    intro u hu_span hLu
    have hu_supp : projOn S.cheapCoords u = u := hspan_supp u hu_span
    have hu_out : ∀ q : ℕ, q ∉ S.cheapCoords → u q = 0 := by
      intro q hnot
      rw [← hu_supp, projOn_apply]
      simp [hnot]
    by_cases hsc : src ∈ S.cheapCoords
    · rcases zmod_two_eq_zero_or_one (u src) with hus0 | hus1
      · left
        ext q
        by_cases hqc : q ∈ S.cheapCoords
        · by_cases hqs : q = src
          · subst hqs; exact hus0
          · have hq_er : q ∈ S.cheapCoords.erase src := Finset.mem_erase.mpr ⟨hqs, hqc⟩
            have h0 : L u q = 0 := by rw [hLu]; rfl
            simp only [L, LinearMap.coe_comp, Function.comp_apply, projOn_apply, hq_er,
              ↓reduceIte] at h0
            change u q + u src * substTargetVec src target q = 0 at h0
            simpa [hus0] using h0
        · exact hu_out q hqc
      · right
        dsimp [v₀]
        simp only [hsc, ↓reduceIte]
        ext q
        by_cases hqc : q ∈ S.cheapCoords
        · by_cases hqs : q = src
          · subst hqs
            have h1 : substTargetVec q target q = 1 := by
              cases target with
              | none => simp [substTargetVec]
              | some w =>
                  have hne : q ≠ w := (ht_ne_src w rfl).symm
                  simp [substTargetVec, Finsupp.single_eq_of_ne hne]
            rw [hus1, h1]
          · have hq_er : q ∈ S.cheapCoords.erase src := Finset.mem_erase.mpr ⟨hqs, hqc⟩
            have h0 : L u q = 0 := by rw [hLu]; rfl
            simp only [L, LinearMap.coe_comp, Function.comp_apply, projOn_apply, hq_er,
              ↓reduceIte] at h0
            change u q + u src * substTargetVec src target q = 0 at h0
            rw [hus1, one_mul] at h0
            have hadd := congrArg (fun t => t + substTargetVec src target q) h0
            rwa [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
        · rw [hu_out q hqc]
          have hqs : q ≠ src := fun h => hqc (h ▸ hsc)
          have hqt : ∀ t ∈ target, q ≠ t := fun t ht h =>
            hqc (h ▸ (ht_cheap_iff t ht).mpr hsc)
          exact (substTargetVec_apply_of_ne src target hqs hqt).symm
    · left
      have hus0 : u src = 0 := hu_out src hsc
      ext q
      by_cases hqc : q ∈ S.cheapCoords
      · have hqs : q ≠ src := fun h => hsc (h ▸ hqc)
        have hq_er : q ∈ S.cheapCoords.erase src := Finset.mem_erase.mpr ⟨hqs, hqc⟩
        have h0 : L u q = 0 := by rw [hLu]; rfl
        simp only [L, LinearMap.coe_comp, Function.comp_apply, projOn_apply, hq_er,
          ↓reduceIte] at h0
        change u q + u src * substTargetVec src target q = 0 at h0
        simpa [hus0] using h0
      · exact hu_out q hqc
  rcases exists_subset_linearIndependent_of_ker_le_singleton f hR.2 L v₀ hker with
    ⟨R₀, hR₀_sub, hsdiff_le, hli_L⟩
  refine ⟨R₀, hR₀_sub, hsdiff_le, Finset.Subset.trans (Finset.Subset.trans hR₀_sub hR.1) hu0_sub, ?_⟩
  have hLf_eq :
      (fun x : R₀ => L (f x.1)) =
        (fun x : R₀ => projOn (S.cheapCoords.erase src) (S'.wireImpulse x.1)) := by
    ext x q
    have hx_u0 : x.1 ∈ S.u0Vars := hR.1 (hR₀_sub x.2)
    have hxs : x.1 ≠ src := fun h => hsrc_not_u0 (h ▸ hx_u0)
    have hx_base' : x.1 ∈ S'.baseVars := by
      rw [hbase']; exact Finset.mem_erase.mpr ⟨hxs, S.u0Vars_subset_baseVars hx_u0⟩
    rw [himp' x.1 hx_base']
    simp only [L, f, LinearMap.coe_comp, Function.comp_apply, projOn_apply]
    by_cases hq_er : q ∈ S.cheapCoords.erase src
    · rcases Finset.mem_erase.mp hq_er with ⟨hqs, hqc⟩
      change (if q ∈ S.cheapCoords.erase src then
          projOn S.cheapCoords (S.wireImpulse x.1) q +
            projOn S.cheapCoords (S.wireImpulse x.1) src * substTargetVec src target q
        else 0) =
        if q ∈ S.cheapCoords.erase src then
          S.wireImpulse x.1 q + S.wireImpulse x.1 src * substTargetVec src target q
        else 0
      simp only [hq_er, ↓reduceIte, projOn_apply, hqc]
      by_cases hsc : src ∈ S.cheapCoords
      · simp [hsc]
      · have hqt : ∀ t ∈ target, q ≠ t := fun t ht h =>
          hsc ((ht_cheap_iff t ht).mp (h ▸ hqc))
        simp [hsc, substTargetVec_apply_of_ne src target hqs hqt]
    · simp [hq_er]
  rw [hLf_eq] at hli_L
  exact linearIndependent_projOn_mono hcheap_er_sub hli_L

/-- **Raw `fixUnpairedConst` Potential & Ejection Accounting (`1 ≤ S.gateOutDeg x`)**:
fixing an active unpaired parameter `x ∈ S.unpairedParams` (`1 ≤ S.gateOutDeg x`) to `c` preserves
`u0Vars` and `kFree`, decreases `rAct` by `1`, ejects at most `1` wire from `R`, strictly decreases
`fullMeasure`, and increases `Ψ` by at most `5 + (R \ R₀).card` prior to deleting collapsed gates. -/
theorem fixUnpairedConst_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (x : ℕ) (hx : x ∈ S.unpairedParams) (hx_deg : 1 ≤ S.gateOutDeg x) (c : ZMod 2) :
    let S' := S.fixUnpairedConst x hx c
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S'.u0Vars = S.u0Vars ∧
      S'.kFree = S.kFree ∧
      S'.rAct + 1 = S.rAct ∧
      S'.psiPotential R₀ ≤ S.psiPotential R + 5 + ((R \ R₀).card : ℤ) ∧
      S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.fixUnpairedConst_spec hcomp x hx c
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not_pv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hx_not_u0 : x ∉ S.u0Vars := fun hu => by
    have hd0 := (Finset.mem_filter.mp hu).2
    omega
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase x := fun q hq =>
    Finset.mem_erase.mpr ⟨fun h => hx_not_pv (h ▸ hq), hq⟩
  rcases substSpecialization_core S S' x none c hx_param (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hx_not_u0 (by simp) with
    ⟨hbase', hdeg_other, hu0_sub, _, _, himp', hrkOn_old, _, helive_mono, hhf_pres⟩
  have hu0_eq : S'.u0Vars = S.u0Vars := by
    apply Finset.Subset.antisymm _ hu0_sub
    intro z hz'
    rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
    rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv⟩
    rw [hbase'] at hz_base'
    rcases Finset.mem_erase.mp hz_base' with ⟨hzx, hz_base⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩,
      (hdeg_other z hzx (by simp)).symm.trans hz_deg'⟩
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree rk0
    rw [hu0_eq, hrkOn_old]
    rfl
  have hunp' : S'.unpairedParams = S.unpairedParams.erase x := by
    ext z
    simp only [unpairedParams, Finset.mem_sdiff, Finset.mem_erase]
    change (z ∈ S.params.erase x ∧ z ∉ S.pairedVars) ↔ _
    rw [Finset.mem_erase]
    tauto
  have hunp_card : S'.unpairedParams.card + 1 = S.unpairedParams.card := by
    rw [hunp']; exact Finset.card_erase_add_one hx
  have hract_eq : S'.rAct + 1 = S.rAct := by
    have hk_le' : S'.kFree ≤ S'.unpairedParams.card := S'.kFree_le_card_unpairedParams
    unfold rAct
    omega
  have hcheap_er_sub : S.cheapCoords.erase x ⊆ S'.cheapCoords := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqx, hqc⟩
    rcases Finset.mem_sdiff.mp hqc with ⟨hqp, hq_nba⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqx, hqp⟩, fun hba' => hq_nba ?_⟩
    rcases Finset.mem_filter.mp hba' with ⟨hq_pv, hd1', hd2'⟩
    have hrqx : S.partner q ≠ x := fun h => hx_not_pv (h ▸ S.partner_mem q hq_pv)
    change 1 ≤ S'.gateOutDeg (S.partner q) at hd2'
    rw [hdeg_other q hqx (by simp)] at hd1'
    rw [hdeg_other (S.partner q) hrqx (by simp)] at hd2'
    exact Finset.mem_filter.mpr ⟨hq_pv, hd1', hd2'⟩
  rcases exists_cheapSpanIndep_of_substLin S S' hspan x none (by simp) hx_not_u0 hbase'
      hu0_sub himp' (by simp) hcheap_er_sub with
    ⟨R₀, hR₀_sub, hsdiff_le, hspan₀⟩
  have helive_le : S'.eLive R₀ ≤ S.eLive R + (R \ R₀).card :=
    le_trans (helive_mono R₀ (Finset.Subset.trans hR₀_sub hspan.1))
      (S.eLive_le_add_card_sdiff hR₀_sub hspan.1)
  have hqhf_le : S.qHomFree ≤ S'.qHomFree :=
    Finset.card_le_card fun q hq => hhf_pres q hq
      (S.mem_homFreeHalfPairs_sub hq).1 (by simp)
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hnp : S'.numPairs = S.numPairs := rfl
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨R₀, hR₀_sub, hsdiff_le, hspec.1, hspan₀, hu0_eq, hkfree_eq, hract_eq, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have heff : S'.effDim + 1 = S.effDim := hspec.2.2.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
    omega

/-- **Both-Active Zero-Ejection `fixPairedZero` Accounting (`p ∈ S.bothActivePairedVars`)**:
fixing `p := 0` on a both-active pair `{p, partner p}` preserves `CheapSpanIndep R` with **zero**
ejections, preserves `u0Vars`, strictly decreases `fullMeasure`, and increases `Ψ` by at most `+3`
prior to deleting collapsed gates on `p`. -/
theorem fixPairedZero_bothActive_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (p : ℕ) (hp_ba : p ∈ S.bothActivePairedVars) :
    let hp : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_ba).1
    let S' := S.fixPairedZero p hp
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.u0Vars = S.u0Vars ∧
    S'.psiPotential R ≤ S.psiPotential R + 3 ∧
    S'.fullMeasure < S.fullMeasure := by
  intro hp S'
  let r := S.partner p
  rcases Finset.mem_filter.mp hp_ba with ⟨_, hdeg_p, hdeg_r⟩
  change 1 ≤ S.gateOutDeg r at hdeg_r
  have hspec := S.fixPairedZero_spec hcomp p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
    Finset.erase_subset (S.partner p) (S.pairedVars.erase p)
  rcases substSpecialization_core S S' p none 0 hp_param (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0 (by simp) with
    ⟨hbase', hdeg_other, hu0_sub, _, _, himp', hrkOn_old, _, helive_mono, hhf_pres⟩
  have hu0_eq : S'.u0Vars = S.u0Vars := by
    apply Finset.Subset.antisymm _ hu0_sub
    intro z hz'
    rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
    rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv'⟩
    rw [hbase'] at hz_base'
    rcases Finset.mem_erase.mp hz_base' with ⟨hzp, hz_base⟩
    have hz_deg : S.gateOutDeg z = 0 := (hdeg_other z hzp (by simp)).symm.trans hz_deg'
    have hzr : z ≠ r := fun h => by rw [h] at hz_deg; omega
    have hz_not_pv : z ∉ S.pairedVars := fun hpv =>
      hz_not_pv' (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hpv⟩⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩, hz_deg⟩
  have hp_not_cheap : p ∉ S.cheapCoords := fun hc => (Finset.mem_sdiff.mp hc).2 hp_ba
  have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
    intro q hqc
    have hqp : q ≠ p := fun h => hp_not_cheap (h ▸ hqc)
    rcases Finset.mem_sdiff.mp hqc with ⟨hqp_mem, hq_nba⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hqp_mem⟩, fun hba' => hq_nba ?_⟩
    rcases Finset.mem_filter.mp hba' with ⟨hq_pv', hd1', hd2'⟩
    rcases Finset.mem_erase.mp hq_pv' with ⟨hqr, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨_, hq_pv⟩
    have hrqp : S.partner q ≠ p := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv] at hinv
      exact hqr hinv
    change 1 ≤ S'.gateOutDeg (S.partner q) at hd2'
    rw [hdeg_other q hqp (by simp)] at hd1'
    rw [hdeg_other (S.partner q) hrqp (by simp)] at hd2'
    exact Finset.mem_filter.mpr ⟨hq_pv, hd1', hd2'⟩
  have hspan' : S'.CheapSpanIndep R :=
    cheapSpanIndep_of_substLin_disjoint S S' hspan p none hp_not_u0 hbase' hu0_sub himp'
      hp_not_cheap (by simp) hcheap_sub
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree rk0; rw [hu0_eq, hrkOn_old]; rfl
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    apply Finset.card_le_card
    intro q hq
    have hq_deg0 : S.gateOutDeg q = 0 := (S.mem_homFreeHalfPairs_sub hq).2.1
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    have hqp : q ≠ p := fun h => by rw [h] at hq_deg0; omega
    have hqr : q ≠ r := fun h => by rw [h] at hq_deg0; omega
    exact hhf_pres q hq (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩) (by simp)
  have helive_le : S'.eLive R ≤ S.eLive R := helive_mono R hspan.1
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨hspec.1, hspan', hu0_eq, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
    omega

/-- **General Non-HomFree `fixPairedZero` Accounting (`≤ 1` Ejection)**:
for any pair `{p, partner p}` not in `homFreeHalfPairs`, fixing `p := 0` ejects at most `1` wire
from `R`, satisfies `S.kFree ≤ S'.kFree`, strictly decreases `fullMeasure`, and obeys
`Ψ(S', R₀) + 7 * (S'.kFree - S.kFree) ≤ Ψ(S, R) + 3 + (R \ R₀).card`. -/
theorem fixPairedZero_nonHomFree_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (p : ℕ) (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs) :
    let S' := S.fixPairedZero p hp
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S.kFree ≤ S'.kFree ∧
      (S.gateOutDeg (S.partner p) = 0 → S'.u0Vars = insert (S.partner p) S.u0Vars) ∧
      (1 ≤ S.gateOutDeg (S.partner p) → S'.u0Vars = S.u0Vars) ∧
      S'.psiPotential R₀ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
        S.psiPotential R + 3 + ((R \ R₀).card : ℤ) ∧
      S'.fullMeasure < S.fullMeasure := by
  intro S'
  let r := S.partner p
  have hspec := S.fixPairedZero_spec hcomp p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_param : r ∈ S.params := S.paired_sub hr_pv
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
    Finset.erase_subset r (S.pairedVars.erase p)
  rcases substSpecialization_core S S' p none 0 hp_param (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0 (by simp) with
    ⟨hbase', hdeg_other, hu0_sub, _, _, himp', _, hkFree_le, helive_mono, hhf_pres⟩
  have hu0_r0 : S.gateOutDeg r = 0 → S'.u0Vars = insert r S.u0Vars := by
    intro hr_deg0
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hz'
      rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
      rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv'⟩
      rw [hbase'] at hz_base'
      rcases Finset.mem_erase.mp hz_base' with ⟨hzp, hz_base⟩
      by_cases hzr : z = r
      · exact Or.inl hzr
      · right
        have hz_not_pv : z ∉ S.pairedVars := fun hpv =>
          hz_not_pv' (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hpv⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩,
          (hdeg_other z hzp (by simp)).symm.trans hz_deg'⟩
    · rintro (rfl | hz)
      · have hr_base' : r ∈ S'.baseVars := by
          rw [hbase']; exact Finset.mem_erase.mpr ⟨hr_ne_p, Finset.mem_union_left _ hr_param⟩
        have hr_not_pv' : r ∉ S'.pairedVars := Finset.notMem_erase r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr_base', hr_not_pv'⟩,
          (hdeg_other r hr_ne_p (by simp)).trans hr_deg0⟩
      · exact hu0_sub hz
  have hu0_r1 : 1 ≤ S.gateOutDeg r → S'.u0Vars = S.u0Vars := by
    intro hr_deg1
    apply Finset.Subset.antisymm _ hu0_sub
    intro z hz'
    rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
    rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv'⟩
    rw [hbase'] at hz_base'
    rcases Finset.mem_erase.mp hz_base' with ⟨hzp, hz_base⟩
    have hz_deg : S.gateOutDeg z = 0 := (hdeg_other z hzp (by simp)).symm.trans hz_deg'
    have hzr : z ≠ r := fun h => by rw [h] at hz_deg; omega
    have hz_not_pv : z ∉ S.pairedVars := fun hpv =>
      hz_not_pv' (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hpv⟩⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩, hz_deg⟩
  have hcheap_er_sub : S.cheapCoords.erase p ⊆ S'.cheapCoords := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqc⟩
    rcases Finset.mem_sdiff.mp hqc with ⟨hqp_mem, hq_nba⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hqp_mem⟩, fun hba' => hq_nba ?_⟩
    rcases Finset.mem_filter.mp hba' with ⟨hq_pv', hd1', hd2'⟩
    rcases Finset.mem_erase.mp hq_pv' with ⟨hqr, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨_, hq_pv⟩
    have hrqp : S.partner q ≠ p := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv] at hinv
      exact hqr hinv
    change 1 ≤ S'.gateOutDeg (S.partner q) at hd2'
    rw [hdeg_other q hqp (by simp)] at hd1'
    rw [hdeg_other (S.partner q) hrqp (by simp)] at hd2'
    exact Finset.mem_filter.mpr ⟨hq_pv, hd1', hd2'⟩
  rcases exists_cheapSpanIndep_of_substLin S S' hspan p none (by simp) hp_not_u0 hbase'
      hu0_sub himp' (by simp) hcheap_er_sub with
    ⟨R₀, hR₀_sub, hsdiff_le, hspan₀⟩
  have helive_le : S'.eLive R₀ ≤ S.eLive R + (R \ R₀).card :=
    le_trans (helive_mono R₀ (Finset.Subset.trans hR₀_sub hspan.1))
      (S.eLive_le_add_card_sdiff hR₀_sub hspan.1)
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    apply Finset.card_le_card
    intro q hq
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    have hqp : q ≠ p := fun h => hp_nhf (h ▸ hq)
    have hqr : q ≠ r := fun h => by dsimp [r] at h; exact hr_nhf (h ▸ hq)
    exact hhf_pres q hq (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩) (by simp)
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨R₀, hR₀_sub, hsdiff_le, hspec.1, hspan₀, hkFree_le, hu0_r0, hu0_r1, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
    omega

/-- **Both-Active Zero-Ejection `fixPairedComplement` Accounting (`p ∈ S.bothActivePairedVars`)**:
fixing `p := partner p + 1` on a both-active pair `{p, partner p}` preserves `CheapSpanIndep R` with
**zero** ejections, preserves `u0Vars`, strictly decreases `fullMeasure`, and increases `Ψ` by at
most `+3` prior to deleting collapsed gates. -/
theorem fixPairedComplement_bothActive_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (p : ℕ) (hp_ba : p ∈ S.bothActivePairedVars) :
    let hp : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_ba).1
    let S' := S.fixPairedComplement p hp
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.u0Vars = S.u0Vars ∧
    S'.psiPotential R ≤ S.psiPotential R + 3 ∧
    S'.fullMeasure < S.fullMeasure := by
  intro hp S'
  let r := S.partner p
  rcases Finset.mem_filter.mp hp_ba with ⟨_, hdeg_p, hdeg_r⟩
  change 1 ≤ S.gateOutDeg r at hdeg_r
  have hspec := S.fixPairedComplement_spec hcomp p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_param : r ∈ S.params := S.paired_sub hr_pv
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hr_er : r ∈ S.params.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hr_param⟩
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
    Finset.erase_subset r (S.pairedVars.erase p)
  rcases substSpecialization_core S S' p (some r) 1 hp_param
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_er)
      rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_u0) with
    ⟨hbase', hdeg_other, hu0_sub, _, _, himp', hrkOn_old, _, helive_mono, hhf_pres⟩
  have hr_deg1' : 1 ≤ S'.gateOutDeg r := by
    by_contra hlt
    have hr0' : S'.gateOutDeg r = 0 := by omega
    rcases (S'.gateOutDeg_eq_zero_iff r).mp hr0' with ⟨hch0', hout0'⟩
    have hr_deg0 : S.gateOutDeg r = 0 := by
      apply (S.gateOutDeg_eq_zero_iff r).mpr
      refine ⟨?_, ?_⟩
      · ext g
        simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hg hlr
        have hmem' : g ∈ S'.gateChildren r := by
          refine Finset.mem_filter.mpr ⟨hg, ?_⟩
          dsimp [S', fixPairedComplement, rerouteSemiGate]
          rcases hlr with hl | hr_pin
          · left; simp [hl, r]
          · right; simp [hr_pin, r]
        rw [hch0'] at hmem'
        exact Finset.notMem_empty _ hmem'
      · intro hout_r
        apply hout0'
        dsimp [S', fixPairedComplement, rerouteSemiOutput]
        simp [hout_r, r, S.partner_ne p hp]
    omega
  have hu0_eq : S'.u0Vars = S.u0Vars := by
    apply Finset.Subset.antisymm _ hu0_sub
    intro z hz'
    rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
    rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv'⟩
    rw [hbase'] at hz_base'
    rcases Finset.mem_erase.mp hz_base' with ⟨hzp, hz_base⟩
    have hzr : z ≠ r := fun h => by rw [h] at hz_deg'; omega
    have hz_deg : S.gateOutDeg z = 0 :=
      (hdeg_other z hzp (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hzr)).symm.trans hz_deg'
    have hz_not_pv : z ∉ S.pairedVars := fun hpv =>
      hz_not_pv' (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hpv⟩⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩, hz_deg⟩
  have hp_not_cheap : p ∉ S.cheapCoords := fun hc => (Finset.mem_sdiff.mp hc).2 hp_ba
  have hr_not_cheap : r ∉ S.cheapCoords := fun hc => hp_not_cheap ((S.cheapCoords_partner_iff hp).mp hc)
  have hcheap_sub : S.cheapCoords ⊆ S'.cheapCoords := by
    intro q hqc
    have hqp : q ≠ p := fun h => hp_not_cheap (h ▸ hqc)
    have hqr : q ≠ r := fun h => hr_not_cheap (h ▸ hqc)
    rcases Finset.mem_sdiff.mp hqc with ⟨hqp_mem, hq_nba⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hqp_mem⟩, fun hba' => hq_nba ?_⟩
    rcases Finset.mem_filter.mp hba' with ⟨hq_pv', hd1', hd2'⟩
    rcases Finset.mem_erase.mp hq_pv' with ⟨_, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨_, hq_pv⟩
    have hrqp : S.partner q ≠ p := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv] at hinv; exact hqr hinv
    have hrqr : S.partner q ≠ r := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv, S.partner_invol p hp] at hinv; exact hqp hinv
    change 1 ≤ S'.gateOutDeg (S.partner q) at hd2'
    rw [hdeg_other q hqp (fun t ht => by
      simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hqr)] at hd1'
    rw [hdeg_other (S.partner q) hrqp (fun t ht => by
      simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hrqr)] at hd2'
    exact Finset.mem_filter.mpr ⟨hq_pv, hd1', hd2'⟩
  have hspan' : S'.CheapSpanIndep R :=
    cheapSpanIndep_of_substLin_disjoint S S' hspan p (some r) hp_not_u0 hbase' hu0_sub himp'
      hp_not_cheap
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_cheap)
      hcheap_sub
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree rk0; rw [hu0_eq, hrkOn_old]; rfl
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    apply Finset.card_le_card
    intro q hq
    have hq_deg0 : S.gateOutDeg q = 0 := (S.mem_homFreeHalfPairs_sub hq).2.1
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    have hqp : q ≠ p := fun h => by rw [h] at hq_deg0; omega
    have hqr : q ≠ r := fun h => by rw [h] at hq_deg0; omega
    have hrqr : S.partner q ≠ r := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv, S.partner_invol p hp] at hinv; exact hqp hinv
    exact hhf_pres q hq (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩)
      (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact ⟨hqr, hrqr⟩)
  have helive_le : S'.eLive R ≤ S.eLive R := helive_mono R hspan.1
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨hspec.1, hspan', hu0_eq, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2
    omega

/-- **General Non-HomFree `fixPairedComplement` Accounting (`≤ 1` Ejection)**:
for any pair `{p, partner p}` not in `homFreeHalfPairs`, fixing `p := partner p + 1` ejects at most
`1` wire from `R`, satisfies `S.kFree ≤ S'.kFree`, strictly decreases `fullMeasure`, and obeys
`Ψ(S', R₀) + 7 * (S'.kFree - S.kFree) ≤ Ψ(S, R) + 3 + (R \ R₀).card`. -/
theorem fixPairedComplement_nonHomFree_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (p : ℕ) (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs) :
    let S' := S.fixPairedComplement p hp
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S.kFree ≤ S'.kFree ∧
      S'.psiPotential R₀ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
        S.psiPotential R + 3 + ((R \ R₀).card : ℤ) ∧
      S'.fullMeasure < S.fullMeasure := by
  intro S'
  let r := S.partner p
  have hspec := S.fixPairedComplement_spec hcomp p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_param : r ∈ S.params := S.paired_sub hr_pv
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hr_er : r ∈ S.params.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hr_param⟩
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
    Finset.erase_subset r (S.pairedVars.erase p)
  rcases substSpecialization_core S S' p (some r) 1 hp_param
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_er)
      rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_u0) with
    ⟨hbase', hdeg_other, hu0_sub, _, _, himp', _, hkFree_le, helive_mono, hhf_pres⟩
  have hcheap_er_sub : S.cheapCoords.erase p ⊆ S'.cheapCoords := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqp, hqc⟩
    rcases Finset.mem_sdiff.mp hqc with ⟨hqp_mem, hq_nba⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqp, hqp_mem⟩, fun hba' => hq_nba ?_⟩
    rcases Finset.mem_filter.mp hba' with ⟨hq_pv', hd1', hd2'⟩
    rcases Finset.mem_erase.mp hq_pv' with ⟨hqr, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨_, hq_pv⟩
    have hrqp : S.partner q ≠ p := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv] at hinv; exact hqr hinv
    have hrqr : S.partner q ≠ r := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv, S.partner_invol p hp] at hinv; exact hqp hinv
    change 1 ≤ S'.gateOutDeg (S.partner q) at hd2'
    rw [hdeg_other q hqp (fun t ht => by
      simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hqr)] at hd1'
    rw [hdeg_other (S.partner q) hrqp (fun t ht => by
      simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hrqr)] at hd2'
    exact Finset.mem_filter.mpr ⟨hq_pv, hd1', hd2'⟩
  rcases exists_cheapSpanIndep_of_substLin S S' hspan p (some r)
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_ne_p)
      hp_not_u0 hbase' hu0_sub himp'
      (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht
        exact S.cheapCoords_partner_iff hp)
      hcheap_er_sub with
    ⟨R₀, hR₀_sub, hsdiff_le, hspan₀⟩
  have helive_le : S'.eLive R₀ ≤ S.eLive R + (R \ R₀).card :=
    le_trans (helive_mono R₀ (Finset.Subset.trans hR₀_sub hspan.1))
      (S.eLive_le_add_card_sdiff hR₀_sub hspan.1)
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    apply Finset.card_le_card
    intro q hq
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    have hqp : q ≠ p := fun h => hp_nhf (h ▸ hq)
    have hqr : q ≠ r := fun h => by dsimp [r] at h; exact hr_nhf (h ▸ hq)
    have hrqr : S.partner q ≠ r := fun h => by
      have hinv := congrArg S.partner h
      rw [S.partner_invol q hq_pv, S.partner_invol p hp] at hinv; exact hqp hinv
    exact hhf_pres q hq (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩)
      (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact ⟨hqr, hrqr⟩)
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  have hqhf_b := S.qHomFree_le_numPairs
  have hqhf_b' := S'.qHomFree_le_numPairs
  refine ⟨R₀, hR₀_sub, hsdiff_le, hspec.1, hspan₀, hkFree_le, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2
    omega

/-- **Raw `createPair` Potential & Ejection Accounting (`1 ≤ d_G(x), 1 ≤ d_G(y)`)**:
pairing two active unpaired parameters `x ≠ y` preserves `u0Vars`, `liveVars`, `kFree`, and
`qHomFree`, ejects at most `2` wires from `R` (as `x` and `y` move from `cheapCoords` into
`bothActivePairedVars`), strictly decreases `fullMeasure`, and obeys
`Ψ(S', R₀) ≤ Ψ(S, R) + 2 + (R \ R₀).card` prior to eliminating shared nonlinear gates on `{x, y}`. -/
theorem createPair_psi_raw {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (x y : ℕ) (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams) (hne : x ≠ y)
    (hx_deg : 1 ≤ S.gateOutDeg x) (hy_deg : 1 ≤ S.gateOutDeg y) :
    let S' := S.createPair x y hx hy hne
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 2 ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S'.u0Vars = S.u0Vars ∧
      S'.psiPotential R₀ ≤ S.psiPotential R + 2 + ((R \ R₀).card : ℤ) ∧
      S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.createPair_spec hcomp x y hx hy hne
  have hx_not_pv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hy_not_pv : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
  have hu0_eq : S'.u0Vars = S.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff]
    have hbase : S'.baseVars = S.baseVars := rfl
    have hdeg : S'.gateOutDeg z = S.gateOutDeg z := rfl
    have hpv' : S'.pairedVars = insert x (insert y S.pairedVars) := rfl
    rw [hbase, hdeg, hpv']
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨hzb, _, _, hz_np⟩, hzd⟩
      exact ⟨⟨hzb, hz_np⟩, hzd⟩
    · rintro ⟨⟨hzb, hz_np⟩, hzd⟩
      have hzx : z ≠ x := fun h => by rw [h] at hzd; omega
      have hzy : z ≠ y := fun h => by rw [h] at hzd; omega
      exact ⟨⟨hzb, hzx, hzy, hz_np⟩, hzd⟩
  have hlive_eq : S'.liveVars = S.liveVars := by
    unfold liveVars
    have hbase : S'.baseVars = S.baseVars := rfl
    rw [hbase, hu0_eq]
  have himp_eq : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S S' rfl (Finset.Subset.refl _)
      (fun _ h1 h2 => (h2 h1).elim) le_rfl
  have hcheap' : S'.cheapCoords = (S.cheapCoords.erase x).erase y := by
    ext q
    have hp' : S'.params = S.params := rfl
    have hba' : S'.bothActivePairedVars = insert x (insert y S.bothActivePairedVars) := by
      ext z
      have hpv' : S'.pairedVars = insert x (insert y S.pairedVars) := rfl
      have hdeg : ∀ w, S'.gateOutDeg w = S.gateOutDeg w := fun _ => rfl
      simp only [bothActivePairedVars, hpv', hdeg, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hz_pv, hd1, hd2⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · right; right
          have hzx : z ≠ x := fun h => hx_not_pv (h ▸ hz_pv)
          have hzy : z ≠ y := fun h => hy_not_pv (h ▸ hz_pv)
          have hpart_z : S'.partner z = S.partner z := by
            dsimp [S', createPair]; simp [hzx, hzy]
          rw [hpart_z] at hd2
          exact ⟨hz_pv, hd1, hd2⟩
      · rintro (rfl | rfl | ⟨hz_pv, hd1, hd2⟩)
        · refine ⟨Or.inl rfl, hx_deg, ?_⟩
          have hpx : S'.partner z = y := by dsimp [S', createPair]; simp
          rw [hpx]; exact hy_deg
        · refine ⟨Or.inr (Or.inl rfl), hy_deg, ?_⟩
          have hpy : S'.partner z = x := by dsimp [S', createPair]; simp [hne.symm]
          rw [hpy]; exact hx_deg
        · refine ⟨Or.inr (Or.inr hz_pv), hd1, ?_⟩
          have hzx : z ≠ x := fun h => hx_not_pv (h ▸ hz_pv)
          have hzy : z ≠ y := fun h => hy_not_pv (h ▸ hz_pv)
          have hpart_z : S'.partner z = S.partner z := by
            dsimp [S', createPair]; simp [hzx, hzy]
          rwa [hpart_z]
    simp only [cheapCoords, hp', hba', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
      not_or]
    tauto
  -- Two-step rank-1 projection ejection: `cheapCoords → cheapCoords.erase x → (cheapCoords.erase x).erase y`
  let f₁ : ℕ → ℕ →₀ ZMod 2 := fun z => projOn S.cheapCoords (S.wireImpulse z)
  let L₁ : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) := projOn (S.cheapCoords.erase x)
  have hker₁ :
      ∀ u : ℕ →₀ ZMod 2,
        u ∈ Submodule.span (ZMod 2) (Set.range fun i : R => f₁ i.1) →
        L₁ u = 0 → u = 0 ∨ u = Finsupp.single x (1 : ZMod 2) := by
    intro u hu_span hL₁
    have hu_supp : projOn S.cheapCoords u = u := by
      have hmem : u ∈ LinearMap.ker (projOn S.cheapCoords - LinearMap.id) := by
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c _ _ ha => Submodule.smul_mem _ c ha) hu_span
        rintro _ ⟨i, rfl⟩
        have hidem : (projOn S.cheapCoords).comp (projOn S.cheapCoords) = projOn S.cheapCoords := by
          rw [projOn_comp, Finset.inter_self]
        have h1 := LinearMap.congr_fun hidem (S.wireImpulse i.1)
        dsimp [f₁] at h1 ⊢
        change projOn S.cheapCoords (projOn S.cheapCoords (S.wireImpulse i.1)) -
          projOn S.cheapCoords (S.wireImpulse i.1) = 0
        rw [h1, sub_self]
      exact sub_eq_zero.mp hmem
    rcases zmod_two_eq_zero_or_one (u x) with hux0 | hux1
    · left
      ext q
      by_cases hqc : q ∈ S.cheapCoords
      · by_cases hqx : q = x
        · subst hqx; exact hux0
        · have h0 : L₁ u q = 0 := by rw [hL₁]; rfl
          rw [projOn_apply] at h0
          simpa [Finset.mem_erase.mpr ⟨hqx, hqc⟩] using h0
      · rw [← hu_supp, projOn_apply]; simp [hqc]
    · right
      ext q
      by_cases hqx : q = x
      · subst hqx; simpa using hux1
      · rw [Finsupp.single_eq_of_ne hqx]
        by_cases hqc : q ∈ S.cheapCoords
        · have h0 : L₁ u q = 0 := by rw [hL₁]; rfl
          rw [projOn_apply] at h0
          simpa [Finset.mem_erase.mpr ⟨hqx, hqc⟩] using h0
        · rw [← hu_supp, projOn_apply]; simp [hqc]
  rcases exists_subset_linearIndependent_of_ker_le_singleton f₁ hspan.2 L₁
      (Finsupp.single x (1 : ZMod 2)) hker₁ with
    ⟨R₁, hR₁_sub, hsdiff₁, hli₁⟩
  have hLf₁_eq :
      (fun i : R₁ => L₁ (f₁ i.1)) =
        (fun i : R₁ => projOn (S.cheapCoords.erase x) (S.wireImpulse i.1)) := by
    ext i q
    dsimp [L₁, f₁]
    have hcomp1 : (projOn (S.cheapCoords.erase x)).comp (projOn S.cheapCoords) =
        projOn (S.cheapCoords.erase x) := by
      rw [projOn_comp, Finset.inter_eq_left.mpr (Finset.erase_subset x S.cheapCoords)]
    exact congrArg (fun v => v q) (LinearMap.congr_fun hcomp1 (S.wireImpulse i.1))
  rw [hLf₁_eq] at hli₁
  let f₂ : ℕ → ℕ →₀ ZMod 2 := fun z => projOn (S.cheapCoords.erase x) (S.wireImpulse z)
  let L₂ : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) := projOn ((S.cheapCoords.erase x).erase y)
  have hker₂ :
      ∀ u : ℕ →₀ ZMod 2,
        u ∈ Submodule.span (ZMod 2) (Set.range fun i : R₁ => f₂ i.1) →
        L₂ u = 0 → u = 0 ∨ u = Finsupp.single y (1 : ZMod 2) := by
    intro u hu_span hL₂
    have hu_supp : projOn (S.cheapCoords.erase x) u = u := by
      have hmem : u ∈ LinearMap.ker (projOn (S.cheapCoords.erase x) - LinearMap.id) := by
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c _ _ ha => Submodule.smul_mem _ c ha) hu_span
        rintro _ ⟨i, rfl⟩
        have hidem :
            (projOn (S.cheapCoords.erase x)).comp (projOn (S.cheapCoords.erase x)) =
              projOn (S.cheapCoords.erase x) := by
          rw [projOn_comp, Finset.inter_self]
        have h1 := LinearMap.congr_fun hidem (S.wireImpulse i.1)
        dsimp [f₂] at h1 ⊢
        change projOn (S.cheapCoords.erase x) (projOn (S.cheapCoords.erase x) (S.wireImpulse i.1)) -
          projOn (S.cheapCoords.erase x) (S.wireImpulse i.1) = 0
        rw [h1, sub_self]
      exact sub_eq_zero.mp hmem
    rcases zmod_two_eq_zero_or_one (u y) with huy0 | huy1
    · left
      ext q
      by_cases hqc : q ∈ S.cheapCoords.erase x
      · by_cases hqy : q = y
        · subst hqy; exact huy0
        · have h0 : L₂ u q = 0 := by rw [hL₂]; rfl
          rw [projOn_apply] at h0
          simpa [Finset.mem_erase.mpr ⟨hqy, hqc⟩] using h0
      · rw [← hu_supp, projOn_apply]; simp [hqc]
    · right
      ext q
      by_cases hqy : q = y
      · subst hqy; simpa using huy1
      · rw [Finsupp.single_eq_of_ne hqy]
        by_cases hqc : q ∈ S.cheapCoords.erase x
        · have h0 : L₂ u q = 0 := by rw [hL₂]; rfl
          rw [projOn_apply] at h0
          simpa [Finset.mem_erase.mpr ⟨hqy, hqc⟩] using h0
        · rw [← hu_supp, projOn_apply]; simp [hqc]
  rcases exists_subset_linearIndependent_of_ker_le_singleton f₂ hli₁ L₂
      (Finsupp.single y (1 : ZMod 2)) hker₂ with
    ⟨R₀, hR₀_sub₁, hsdiff₂, hli₀⟩
  have hR₀_sub : R₀ ⊆ R := Finset.Subset.trans hR₀_sub₁ hR₁_sub
  have hsdiff_le : (R \ R₀).card ≤ 2 := by
    have hsub_u : R \ R₀ ⊆ (R \ R₁) ∪ (R₁ \ R₀) := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzR, hz0⟩
      by_cases hz1 : z ∈ R₁
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz1, hz0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzR, hz1⟩)
    have hcu := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
    omega
  have hspan₀ : S'.CheapSpanIndep R₀ := by
    refine ⟨hu0_eq ▸ Finset.Subset.trans hR₀_sub hspan.1, ?_⟩
    have hLf₂_eq :
        (fun i : R₀ => L₂ (f₂ i.1)) =
          (fun i : R₀ => projOn S'.cheapCoords (S'.wireImpulse i.1)) := by
      ext i q
      have hi_base : i.1 ∈ S.baseVars :=
        S.u0Vars_subset_baseVars (hspan.1 (hR₀_sub i.2))
      rw [himp_eq i.1 hi_base, hcheap']
      dsimp [L₂, f₂]
      have hcomp2 :
          (projOn ((S.cheapCoords.erase x).erase y)).comp (projOn (S.cheapCoords.erase x)) =
            projOn ((S.cheapCoords.erase x).erase y) := by
        rw [projOn_comp, Finset.inter_eq_left.mpr (Finset.erase_subset y _)]
      exact congrArg (fun v => v q) (LinearMap.congr_fun hcomp2 (S.wireImpulse i.1))
    rwa [← hLf₂_eq]
  have helive_eq : S'.eLive R₀ = S.eLive R₀ := by
    unfold eLive quotLiveSpace
    rw [hlive_eq]
    rfl
  have helive_le : S'.eLive R₀ ≤ S.eLive R + (R \ R₀).card := by
    rw [helive_eq]
    exact S.eLive_le_add_card_sdiff hR₀_sub hspan.1
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree rk0 rkOn
    rw [hu0_eq]
    rfl
  have hqhf_eq : S'.qHomFree = S.qHomFree := by
    unfold qHomFree
    congr 1
    unfold homFreeHalfPairs
    classical
    ext q
    simp only [Finset.mem_filter]
    have hquot : S'.quotLiveSpace S'.u0Vars = S.quotLiveSpace S.u0Vars := by
      unfold quotLiveSpace; rw [hu0_eq, hlive_eq]; rfl
    have hdeg : ∀ w, S'.gateOutDeg w = S.gateOutDeg w := fun _ => rfl
    rw [hquot]
    constructor
    · rintro ⟨hq_hp', hd1, hd2, hq0⟩
      rcases Finset.mem_filter.mp hq_hp' with ⟨hq_pv', hq_lt'⟩
      have hdeg_q : S.gateOutDeg q = 0 := hd1
      have hqx : q ≠ x := fun h => by rw [h] at hdeg_q; omega
      have hqy : q ≠ y := fun h => by rw [h] at hdeg_q; omega
      have hpart_q : S'.partner q = S.partner q := by
        dsimp [S', createPair]; simp [hqx, hqy]
      rw [hpart_q] at hq_lt' hd2 hq0
      have hq_pv : q ∈ S.pairedVars := by
        have hmem : q ∈ insert x (insert y S.pairedVars) := hq_pv'
        simpa [hqx, hqy] using hmem
      exact ⟨Finset.mem_filter.mpr ⟨hq_pv, hq_lt'⟩, hd1, hd2, hq0⟩
    · rintro ⟨hq_hp, hd1, hd2, hq0⟩
      rcases Finset.mem_filter.mp hq_hp with ⟨hq_pv, hq_lt⟩
      have hqx : q ≠ x := fun h => hx_not_pv (h ▸ hq_pv)
      have hqy : q ≠ y := fun h => hy_not_pv (h ▸ hq_pv)
      have hpart_q : S'.partner q = S.partner q := by
        dsimp [S', createPair]; simp [hqx, hqy]
      have hq_pv' : q ∈ S'.pairedVars :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq_pv)
      have hq_hp' : q ∈ S'.halfPairs :=
        Finset.mem_filter.mpr ⟨hq_pv', hpart_q.symm ▸ hq_lt⟩
      rw [hpart_q]
      exact ⟨hq_hp', hd1, hd2, hq0⟩
  have hnp : S'.numPairs = S.numPairs + 1 := hspec.2.2.2.2.1
  have heff : S'.effDim + 1 = S.effDim := hspec.2.2.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hgates : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨R₀, hR₀_sub, hsdiff_le, hspec.1, hspan₀, hu0_eq, ?_, ?_⟩
  · unfold psiPotential
    omega
  · unfold fullMeasure
    have hstep_eq : S'.stepMeasure = S.stepMeasure := by
      unfold stepMeasure
      have hp_card : S'.params.card = S.params.card := hspec.2.2.2.1
      have hsize : S'.semiSize = S.semiSize := hspec.2.2.2.2.2.2.1
      rw [hp_card, hsize, hgates]
    omega

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
