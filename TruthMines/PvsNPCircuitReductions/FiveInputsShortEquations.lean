import TruthMines.PvsNPCircuitReductions.FiveInputsCascadeAndMacroSteps

/-!
# Short-Equation Elimination, Unused Non-`HomFree` Pair Reduction, and Clean-Reduced Descendants

This module completes the equation-level clean-reduction calculus and structural normal form for the
`5n + 7 u₀ + 5 ≤ |C| + 12 d` general `B₂` circuit lower bound:

* **Section A — Exact Subspace & Impulse Calculus for `deleteShortEquation`**:
  - `eqRow_eq_substTargetVec_of_short`, `eqRowSpace_deleteShortEquation`
    (`S'.eqRowSpace = S.eqRowSpace ⊓ ker (projOn {vElim})`), and
    `wireImpulse_deleteShortEquation` (`S'.wireImpulse w = S.wireImpulse w` for all
    `w ∈ S'.baseVars`).
* **Section B — `cheapCoords`-Preserving `deleteShortEquation` Monotonicity (Cases S1, S2a, S2b)**:
  - `deleteShortEquation_u0_psi_step`: eliminating `vElim ∈ S.u0Vars` (`S.gateOutDeg vElim = 0`)
    satisfies `S'.kFree = S.kFree`, `S'.CheapSpanIndep (R.erase vElim)`, and `ΔΨ ≤ 0`.
  - `deleteShortEquation_live_u0Target_psi_step`: eliminating `vElim ∈ S.liveVars` against
    `target = some t` with `t ∈ S.u0Vars` satisfies `S'.kFree = S.kFree`,
    `S'.CheapSpanIndep (R.erase t)`, and `ΔΨ ≤ 0`.
  - `deleteShortEquation_live_strict_psi_step`: eliminating `vElim ∈ S.liveVars` when
    `∀ t ∈ target, t ∈ S.liveVars ∧ ¬ (t ∈ S.pairedVars ∧ S.gateOutDeg t = 0 ∧
    1 ≤ S.gateOutDeg (S.partner t))` satisfies `S'.CheapSpanIndep R` and strict potential drop
    `S'.psiPotential R + 1 ≤ S.psiPotential R` (`ΔΨ ≤ -1`).
* **Section C — Unused Non-`HomFree` Half-Pair Reduction, Clean Equation Normal Form & Descendants**:
  - `unusedNonHomFreeHalfPair_psi_step` (`ΔΨ ≤ -3`),
  - `psiCleanReduced_no_deg1_u0Vars`, `psiCleanReduced_eqTerms_three_or_alias`, and
  - `exists_psiCleanReduced_descendant` (well-founded `Ψ`-nonincreasing saturation to a
    `Ψ`-clean-reduced descendant).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

namespace FairSemiCircuit

/-! ## Section A: Exact Subspace & Impulse Calculus for `deleteShortEquation` -/

/-- When `(S.eqTerms eElim).erase vElim = optToFinset target` with `vElim ∈ S.eqTerms eElim`,
the eliminated equation row `S.eqRow eElim` coincides with `substTargetVec vElim target`. -/
lemma eqRow_eq_substTargetVec_of_short {n : ℕ} (S : FairSemiCircuit n)
    {eElim vElim : ℕ} {target : Option ℕ}
    (hv_in : vElim ∈ S.eqTerms eElim)
    (htarget_ne : ∀ w ∈ target, w ≠ vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) :
    S.eqRow eElim = substTargetVec vElim target := by
  ext q
  rw [eqRow, finsetVec_apply]
  cases htar : target with
  | none =>
      rw [htar] at htarget_eq
      dsimp [optToFinset] at htarget_eq
      dsimp [substTargetVec]
      by_cases hqv : q = vElim
      · subst hqv
        simp [hv_in]
      · have hnot : q ∉ S.eqTerms eElim := fun hq => by
          have her : q ∈ (S.eqTerms eElim).erase vElim := Finset.mem_erase.mpr ⟨hqv, hq⟩
          rw [htarget_eq] at her
          exact Finset.notMem_empty q her
        simp [hnot, Finsupp.single_eq_of_ne hqv]
  | some t =>
      have ht_ne : t ≠ vElim := htarget_ne t htar
      rw [htar] at htarget_eq
      dsimp [optToFinset] at htarget_eq
      dsimp [substTargetVec]
      by_cases hqv : q = vElim
      · subst hqv
        simp [hv_in, Finsupp.single_eq_of_ne ht_ne.symm]
      · have hmem_iff : q ∈ S.eqTerms eElim ↔ q = t := by
          have h1 : q ∈ (S.eqTerms eElim).erase vElim ↔ q = t := by
            rw [htarget_eq]
            exact Finset.mem_singleton
          exact ⟨fun hq => h1.mp (Finset.mem_erase.mpr ⟨hqv, hq⟩),
            fun hqt => (Finset.mem_erase.mp (h1.mpr hqt)).2⟩
        by_cases hqt : q = t
        · subst hqt
          have hin : q ∈ S.eqTerms eElim := hmem_iff.mpr rfl
          simp [hin, Finsupp.single_eq_of_ne hqv]
        · have hnot : q ∉ S.eqTerms eElim := fun h => hqt (hmem_iff.mp h)
          simp [hnot, Finsupp.single_eq_of_ne hqv, Finsupp.single_eq_of_ne hqt]

/-- **Exact Equation-Row Subspace Identity for `deleteShortEquation`**:
eliminating `vElim ∈ S.eqTerms eElim ∩ S.auxVars` via `deleteShortEquation` restricts
`S.eqRowSpace` to the hyperplane `S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim})`. -/
theorem eqRowSpace_deleteShortEquation {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) :
    (S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq).eqRowSpace =
      S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim}) := by
  let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  change S'.eqRowSpace = S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim})
  have hv_in : vElim ∈ S.eqTerms eElim := (Finset.mem_inter.mp hv).1
  have htarget_ne : ∀ w ∈ target, w ≠ vElim := fun w hw =>
    (Finset.mem_erase.mp (htarget_mem w hw)).1
  have heElim_row : S.eqRow eElim = substTargetVec vElim target :=
    S.eqRow_eq_substTargetVec_of_short hv_in htarget_ne htarget_eq
  have heElim_mem : S.eqRow eElim ∈ S.eqRowSpace :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he))
  have hrow' : ∀ e, S'.eqRow e = substLin vElim target (S.eqRow e) := fun e =>
    finsetVec_substEqTerms vElim htarget_ne (S.eqTerms e)
  apply le_antisymm
  · rw [eqRowSpace, Submodule.span_le]
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_er, rfl⟩
    have he_old : e ∈ S.eqIds := Finset.erase_subset _ _ he_er
    refine ⟨?_, ?_⟩
    · rw [hrow' e]
      change S.eqRow e + (S.eqRow e vElim) • substTargetVec vElim target ∈ S.eqRowSpace
      rw [← heElim_row]
      exact Submodule.add_mem _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he_old)))
        (Submodule.smul_mem _ _ heElim_mem)
    · change S'.eqRow e ∈ LinearMap.ker (projOn {vElim})
      rw [mem_ker_projOn_iff]
      intro z hz
      rw [Finset.mem_singleton.mp hz, hrow' e]
      exact substLin_apply_src vElim htarget_ne (S.eqRow e)
  · have hmap_le : S.eqRowSpace.map (substLin vElim target) ≤ S'.eqRowSpace := by
      rw [eqRowSpace, Submodule.map_span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_old, rfl⟩
      by_cases hee : e = eElim
      · subst hee
        have hv1 : S.eqRow e vElim = 1 := by
          rw [eqRow, finsetVec_apply]; simp [hv_in]
        have hzero : substLin vElim target (S.eqRow e) = 0 := by
          change S.eqRow e + (S.eqRow e vElim) • substTargetVec vElim target = 0
          rw [hv1, one_smul, ← heElim_row]
          ext q; exact zmod_two_add_self _
        rw [hzero]
        exact Submodule.zero_mem _
      · rw [← hrow' e]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem S'.eqRow (Finset.mem_erase.mpr ⟨hee, he_old⟩)))
    intro y hy
    have hyv0 : y vElim = 0 :=
      (mem_ker_projOn_iff {vElim} y).mp hy.2 vElim (Finset.mem_singleton_self _)
    have hfix : substLin vElim target y = y := by
      change y + (y vElim) • substTargetVec vElim target = y
      rw [hyv0, zero_smul, add_zero]
    rw [← hfix]
    exact hmap_le (Submodule.mem_map_of_mem hy.1)

lemma baseVars_deleteShortEquation {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) :
    (S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq).baseVars =
      S.baseVars.erase vElim := by
  have hv_aux : vElim ∈ S.auxVars := (Finset.mem_inter.mp hv).2
  have hv_not_p : vElim ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
  ext x
  simp only [deleteShortEquation, baseVars, Finset.mem_union, Finset.mem_erase]
  constructor
  · rintro (hxp | ⟨hne, hxa⟩)
    · exact ⟨fun h => hv_not_p (h ▸ hxp), Or.inl hxp⟩
    · exact ⟨hne, Or.inr hxa⟩
  · rintro ⟨hne, hxp | hxa⟩
    · exact Or.inl hxp
    · exact Or.inr ⟨hne, hxa⟩

/-- `deleteShortEquation` preserves `wireImpulse` on every surviving base variable. -/
theorem wireImpulse_deleteShortEquation {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) :
    let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
    ∀ w ∈ S'.baseVars, S'.wireImpulse w = S.wireImpulse w := by
  intro S' w hw
  have heq_sub : S'.eqRowSpace ≤ S.eqRowSpace := by
    rw [S.eqRowSpace_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq]
    exact inf_le_left
  exact (wireImpulse_eq_of_eqRowSpace_mono S' S rfl (Finset.erase_subset _ _)
    (fun z h1 h2 hzb => by
      rw [S.baseVars_deleteShortEquation] at hzb
      exact h2 (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzb).1, h1⟩)) heq_sub w hw).symm

/-! ## Section B: `cheapCoords`-Preserving `deleteShortEquation` Monotonicity -/

lemma gateOutDeg_deleteShortEquation_of_deg_zero {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target)
    (hdeg0 : S.gateOutDeg vElim = 0) :
    let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
    ∀ z : ℕ, S'.gateOutDeg z = S.gateOutDeg z := by
  intro S' z
  rcases (S.gateOutDeg_eq_zero_iff vElim).mp hdeg0 with ⟨hch_emp, hout_ne⟩
  have hno_pin : ∀ g ∈ S.gateVars,
      (S.gates g).left ≠ some vElim ∧ (S.gates g).right ≠ some vElim := by
    intro g hg
    refine ⟨fun hl => ?_, fun hr => ?_⟩
    · have hm : g ∈ S.gateChildren vElim := Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
      rw [hch_emp] at hm; exact Finset.notMem_empty g hm
    · have hm : g ∈ S.gateChildren vElim := Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
      rw [hch_emp] at hm; exact Finset.notMem_empty g hm
  have hl_eq : S'.gateVars.filter (fun g => (S'.gates g).left = some z) =
      S.gateVars.filter (fun g => (S.gates g).left = some z) := by
    ext g
    simp only [Finset.mem_filter]
    have hgv : S'.gateVars = S.gateVars := rfl
    rw [hgv]
    refine and_congr_right fun hg => ?_
    rcases hno_pin g hg with ⟨hnl, _⟩
    dsimp [S', deleteShortEquation, rerouteSemiGate]
    simp [hnl]
  have hr_eq : S'.gateVars.filter (fun g => (S'.gates g).right = some z) =
      S.gateVars.filter (fun g => (S.gates g).right = some z) := by
    ext g
    simp only [Finset.mem_filter]
    have hgv : S'.gateVars = S.gateVars := rfl
    rw [hgv]
    refine and_congr_right fun hg => ?_
    rcases hno_pin g hg with ⟨_, hnr⟩
    dsimp [S', deleteShortEquation, rerouteSemiGate]
    simp [hnr]
  have hout_eq : S'.output.wire = S.output.wire := by
    dsimp [S', deleteShortEquation, rerouteSemiOutput]
    simp [hout_ne]
  unfold gateOutDeg
  rw [hl_eq, hr_eq, hout_eq]

lemma gateOutDeg_deleteShortEquation_of_ne {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target)
    {z : ℕ} (hzv : z ≠ vElim) (hzt : ∀ t ∈ target, z ≠ t) :
    (S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq).gateOutDeg z =
      S.gateOutDeg z := by
  let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  change S'.gateOutDeg z = S.gateOutDeg z
  have htar_ne : target ≠ some z := by
    intro h; subst h; exact hzt z rfl rfl
  have hl_eq : S'.gateVars.filter (fun g => (S'.gates g).left = some z) =
      S.gateVars.filter (fun g => (S.gates g).left = some z) := by
    ext g
    simp only [Finset.mem_filter]
    have hgv : S'.gateVars = S.gateVars := rfl
    rw [hgv]
    refine and_congr_right fun _ => ?_
    dsimp [S', deleteShortEquation, rerouteSemiGate]
    by_cases hc : (S.gates g).left = some vElim
    · simp only [hc, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => (htar_ne h).elim, fun h => (hzv h.symm).elim⟩
    · simp [hc]
  have hr_eq : S'.gateVars.filter (fun g => (S'.gates g).right = some z) =
      S.gateVars.filter (fun g => (S.gates g).right = some z) := by
    ext g
    simp only [Finset.mem_filter]
    have hgv : S'.gateVars = S.gateVars := rfl
    rw [hgv]
    refine and_congr_right fun _ => ?_
    dsimp [S', deleteShortEquation, rerouteSemiGate]
    by_cases hc : (S.gates g).right = some vElim
    · simp only [hc, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => (htar_ne h).elim, fun h => (hzv h.symm).elim⟩
    · simp [hc]
  have hout_iff : (S'.output.wire = some z) ↔ (S.output.wire = some z) := by
    dsimp [S', deleteShortEquation, rerouteSemiOutput]
    by_cases hc : S.output.wire = some vElim
    · simp only [hc, ↓reduceIte, Option.some.injEq]
      exact ⟨fun h => (htar_ne h).elim, fun h => (hzv h.symm).elim⟩
    · simp [hc]
  unfold gateOutDeg
  rw [hl_eq, hr_eq]
  by_cases ho : S.output.wire = some z
  · have ho' : S'.output.wire = some z := hout_iff.mpr ho
    simp [ho, ho']
  · have ho' : S'.output.wire ≠ some z := fun h => ho (hout_iff.mp h)
    simp [ho, ho']

lemma one_le_gateOutDeg_deleteShortEquation_target {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (t : ℕ)
    (htarget_mem : ∀ w ∈ (some t : Option ℕ), w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset (some t))
    (hpos : 1 ≤ S.gateOutDeg vElim ∨ 1 ≤ S.gateOutDeg t) :
    1 ≤ (S.deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq).gateOutDeg t := by
  let S' := S.deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq
  change 1 ≤ S'.gateOutDeg t
  have ht_ne : t ≠ vElim := (Finset.mem_erase.mp (htarget_mem t rfl)).1
  by_contra hlt
  have hd0' : S'.gateOutDeg t = 0 := by omega
  rcases (S'.gateOutDeg_eq_zero_iff t).mp hd0' with ⟨hch0', hout0'⟩
  rcases hpos with hv1 | ht1
  · have hv0 : S.gateOutDeg vElim = 0 := by
      apply (S.gateOutDeg_eq_zero_iff vElim).mpr
      refine ⟨?_, ?_⟩
      · ext g
        simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hg hlr
        have hm' : g ∈ S'.gateChildren t := by
          refine Finset.mem_filter.mpr ⟨hg, ?_⟩
          dsimp [S', deleteShortEquation, rerouteSemiGate]
          rcases hlr with hl | hr
          · left; simp [hl]
          · right; simp [hr]
        rw [hch0'] at hm'
        exact Finset.notMem_empty g hm'
      · intro hout_v
        apply hout0'
        dsimp [S', deleteShortEquation, rerouteSemiOutput]
        simp [hout_v]
    omega
  · have ht0 : S.gateOutDeg t = 0 := by
      apply (S.gateOutDeg_eq_zero_iff t).mpr
      refine ⟨?_, ?_⟩
      · ext g
        simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hg hlr
        have hm' : g ∈ S'.gateChildren t := by
          refine Finset.mem_filter.mpr ⟨hg, ?_⟩
          dsimp [S', deleteShortEquation, rerouteSemiGate]
          rcases hlr with hl | hr
          · left; simp [hl, ht_ne]
          · right; simp [hr, ht_ne]
        rw [hch0'] at hm'
        exact Finset.notMem_empty g hm'
      · intro hout_t
        apply hout0'
        dsimp [S', deleteShortEquation, rerouteSemiOutput]
        simp [hout_t, ht_ne]
    omega

/-- **Case S1 (`vElim ∈ S.u0Vars`, i.e., `S.gateOutDeg vElim = 0`)**:
eliminating a `≤ 2`-term equation on a `U₀` auxiliary wire `vElim` preserves `CheapSpanIndep` on
`R.erase vElim`, preserves `kFree` and `qHomFree`, satisfies `ΔΨ ≤ 0`, and strictly decreases
`fullMeasure`. -/
theorem deleteShortEquation_u0_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target)
    (hdeg0 : S.gateOutDeg vElim = 0) :
    let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep (R.erase vElim) ∧
    S'.psiPotential (R.erase vElim) ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  let R' := R.erase vElim
  have hspec := S.deleteShortEquation_spec hcomp eElim vElim he hv target htarget_mem htarget_eq
  rcases Finset.mem_inter.mp hv with ⟨hv_in, hv_aux⟩
  have hv_not_p : vElim ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
  have hv_not_pv : vElim ∉ S.pairedVars := fun hpv => hv_not_p (S.paired_sub hpv)
  have hv_u0 : vElim ∈ S.u0Vars :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv_aux, hv_not_pv⟩, hdeg0⟩
  have hbase' : S'.baseVars = S.baseVars.erase vElim :=
    S.baseVars_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have hdeg_all : ∀ z, S'.gateOutDeg z = S.gateOutDeg z :=
    S.gateOutDeg_deleteShortEquation_of_deg_zero eElim vElim he hv target htarget_mem htarget_eq hdeg0
  have hu0' : S'.u0Vars = S.u0Vars.erase vElim := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hbase', hdeg_all z]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    rw [hpv']
    constructor
    · rintro ⟨⟨⟨hne, hzb⟩, hnpv⟩, hdz⟩
      exact ⟨hne, ⟨hzb, hnpv⟩, hdz⟩
    · rintro ⟨hne, ⟨hzb, hnpv⟩, hdz⟩
      exact ⟨⟨⟨hne, hzb⟩, hnpv⟩, hdz⟩
  have hlive' : S'.liveVars = S.liveVars := by
    ext z
    simp only [liveVars, Finset.mem_sdiff, hbase', hu0', Finset.mem_erase]
    constructor
    · rintro ⟨⟨hne, hzb⟩, hnot⟩
      exact ⟨hzb, fun hu => hnot ⟨hne, hu⟩⟩
    · rintro ⟨hzb, hnot⟩
      have hne : z ≠ vElim := fun h => hnot (h ▸ hv_u0)
      exact ⟨⟨hne, hzb⟩, fun h => hnot h.2⟩
  have hba' : S'.bothActivePairedVars = S.bothActivePairedVars := by
    ext z
    simp only [bothActivePairedVars, Finset.mem_filter]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    have hpart' : S'.partner = S.partner := rfl
    rw [hpv', hpart', hdeg_all z, hdeg_all (S.partner z)]
  have hcheap' : S'.cheapCoords = S.cheapCoords := by
    unfold cheapCoords; rw [hba']; rfl
  have himp' := S.wireImpulse_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have hR'_sub : R' ⊆ S'.u0Vars := by
    rw [hu0']
    exact Finset.erase_subset_erase vElim hspan.1
  have hspan' : S'.CheapSpanIndep R' := by
    refine ⟨hR'_sub, ?_⟩
    have hfun :
        (fun i : R' => projOn S'.cheapCoords (S'.wireImpulse i.1)) =
        (fun i : R' => projOn S.cheapCoords (S.wireImpulse i.1)) := by
      ext i q
      rw [hcheap', himp' i.1 (S'.u0Vars_subset_baseVars (hR'_sub i.2))]
    rw [hfun]
    exact (S.cheapSpanIndep_mono (Finset.erase_subset vElim R) hspan).2
  have heqSpace' : S'.eqRowSpace = S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim}) :=
    S.eqRowSpace_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have htarget_ne : ∀ w ∈ target, w ≠ vElim := fun w hw =>
    (Finset.mem_erase.mp (htarget_mem w hw)).1
  have heElim_row : S.eqRow eElim = substTargetVec vElim target :=
    S.eqRow_eq_substTargetVec_of_short hv_in htarget_ne htarget_eq
  have heElim_mem : S.eqRow eElim ∈ S.eqRowSpace :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he))
  -- Exact rk0 identity: S'.rk0 + 1 = S.rk0
  have hrk0_add : S'.rk0 + 1 = S.rk0 := by
    let W := S.eqRowSpace.map (projOn S.u0Vars)
    have : Module.Finite (ZMod 2) W :=
      finiteDimensional_of_le_range_projOn S.u0Vars W
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    let e₁ : ℕ →₀ ZMod 2 := projOn S.u0Vars (S.eqRow eElim)
    have he₁_mem : e₁ ∈ W := Submodule.mem_map_of_mem heElim_mem
    have he₁_v : e₁ vElim = 1 := by
      dsimp [e₁]; rw [projOn_apply, eqRow, finsetVec_apply]; simp [hv_u0, hv_in]
    let fShear : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
      { toFun := fun y => projOn (S.u0Vars.erase vElim) (y + (y vElim) • e₁)
        map_add' := fun a b => by
          simp only [Finsupp.coe_add, Pi.add_apply, add_smul, map_add]
          abel
        map_smul' := fun c a => by
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            RingHom.id_apply, smul_add, map_add, map_smul] }
    have hmap_eq : W.map fShear = S'.eqRowSpace.map (projOn S'.u0Vars) := by
      rw [hu0']
      apply le_antisymm
      · rintro _ ⟨_, ⟨v, hvE, rfl⟩, rfl⟩
        let v' : ℕ →₀ ZMod 2 := v + (v vElim) • S.eqRow eElim
        have hv'_mem : v' ∈ S'.eqRowSpace := by
          rw [heqSpace']
          refine ⟨Submodule.add_mem _ hvE (Submodule.smul_mem _ _ heElim_mem), ?_⟩
          change v' ∈ LinearMap.ker (projOn {vElim})
          rw [mem_ker_projOn_iff]
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          dsimp [v']
          have hv1 : S.eqRow eElim vElim = 1 := by
            rw [eqRow, finsetVec_apply]; simp [hv_in]
          simp [hv1, zmod_two_add_self]
        refine ⟨v', hv'_mem, ?_⟩
        ext q
        change projOn (S.u0Vars.erase vElim) v' q =
          projOn (S.u0Vars.erase vElim)
            (projOn S.u0Vars v + ((projOn S.u0Vars v) vElim) • e₁) q
        simp only [projOn_apply, v', e₁, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hq : q ∈ S.u0Vars.erase vElim
        · have hqu : q ∈ S.u0Vars := Finset.erase_subset _ _ hq
          simp [hq, hqu, hv_u0]
        · simp [hq]
      · rintro _ ⟨v', hv'E, rfl⟩
        rw [heqSpace'] at hv'E
        have hv'0 : v' vElim = 0 :=
          (mem_ker_projOn_iff {vElim} v').mp hv'E.2 vElim (Finset.mem_singleton_self _)
        refine ⟨projOn S.u0Vars v', Submodule.mem_map_of_mem hv'E.1, ?_⟩
        ext q
        change projOn (S.u0Vars.erase vElim)
            (projOn S.u0Vars v' + ((projOn S.u0Vars v') vElim) • e₁) q =
          projOn (S.u0Vars.erase vElim) v' q
        have hpv0 : (projOn S.u0Vars v') vElim = 0 := by
          rw [projOn_apply]; simp [hv_u0, hv'0]
        rw [hpv0, zero_smul, add_zero]
        simp only [projOn_apply]
        by_cases hq : q ∈ S.u0Vars.erase vElim
        · simp [hq, Finset.erase_subset _ _ hq]
        · simp [hq]
    have hker_eq :
        W ⊓ LinearMap.ker fShear = Submodule.span (ZMod 2) ({e₁} : Set (ℕ →₀ ZMod 2)) := by
      apply le_antisymm
      · rintro y ⟨⟨v, _, rfl⟩, hy_ker⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨(projOn S.u0Vars v) vElim, ?_⟩
        have hzero : projOn S.u0Vars v + ((projOn S.u0Vars v) vElim) • e₁ = 0 := by
          ext q
          by_cases hqu : q ∈ S.u0Vars
          · by_cases hqv : q = vElim
            · subst hqv
              simp [he₁_v, zmod_two_add_self]
            · have hq_er : q ∈ S.u0Vars.erase vElim := Finset.mem_erase.mpr ⟨hqv, hqu⟩
              have hf0 : fShear (projOn S.u0Vars v) q = 0 := by
                rw [LinearMap.mem_ker.mp hy_ker]; rfl
              change (projOn S.u0Vars v + ((projOn S.u0Vars v) vElim) • e₁) q = 0
              have hpr : fShear (projOn S.u0Vars v) q =
                  (projOn S.u0Vars v + ((projOn S.u0Vars v) vElim) • e₁) q := by
                change projOn (S.u0Vars.erase vElim) _ q = _
                rw [projOn_apply]; simp [hq_er]
              exact hpr.symm.trans hf0
          · change (projOn S.u0Vars v) q + ((projOn S.u0Vars v) vElim) * (e₁ q) = 0
            have h1 : (projOn S.u0Vars v) q = 0 := by rw [projOn_apply]; simp [hqu]
            have h2 : e₁ q = 0 := by dsimp [e₁]; rw [projOn_apply]; simp [hqu]
            rw [h1, h2, mul_zero, add_zero]
        ext q
        have hq0 : (projOn S.u0Vars v + ((projOn S.u0Vars v) vElim) • e₁) q = 0 := by
          rw [hzero]; rfl
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply] at hq0 ⊢
        have hadd := congrArg (fun x => x + ((projOn S.u0Vars v) vElim) • e₁ q) hq0
        simpa [add_assoc, zmod_two_add_self] using hadd.symm
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨he₁_mem, LinearMap.mem_ker.mpr ?_⟩
        change projOn (S.u0Vars.erase vElim) (e₁ + (e₁ vElim) • e₁) = 0
        have he11 : e₁ + (e₁ vElim) • e₁ = 0 := by
          rw [he₁_v, one_smul]; ext q; exact zmod_two_add_self _
        rw [he11, map_zero]
    have he₁_ne : e₁ ≠ 0 := fun h => by
      have h1 := he₁_v; rw [h] at h1; exact one_ne_zero h1.symm
    have hrn := finrank_map_add_finrank_inf_ker W fShear
    rw [hmap_eq, hker_eq, finrank_span_singleton he₁_ne] at hrn
    exact hrn
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree
    have hcard_u0 : S'.u0Vars.card + 1 = S.u0Vars.card := by
      rw [hu0']; exact Finset.card_erase_add_one hv_u0
    omega
  have hract_eq : S'.rAct = S.rAct := by
    have h1 := S'.kFree_add_rAct_add_numPairs
    have h2 := S.kFree_add_rAct_add_numPairs
    have hnp : S'.numPairs = S.numPairs := rfl
    have heff : S'.effDim = S.effDim := hspec.2.1
    omega
  have hker_inf : ∀ T : Finset ℕ,
      S'.eqRowSpace ⊓ LinearMap.ker (projOn (T.erase vElim)) =
        S.eqRowSpace ⊓ LinearMap.ker (projOn (insert vElim T)) := by
    intro T
    rw [heqSpace']
    ext y
    simp only [Submodule.mem_inf, mem_ker_projOn_iff, Finset.mem_singleton,
      Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hyE, hyv⟩, hyT⟩
      refine ⟨hyE, ?_⟩
      intro q hq_ins
      rcases hq_ins with rfl | hqT
      · exact hyv q rfl
      · by_cases hqv : q = vElim
        · subst hqv; exact hyv q rfl
        · exact hyT q ⟨hqv, hqT⟩
    · rintro ⟨hyE, hyT⟩
      refine ⟨⟨hyE, fun q hq => hyT q (Or.inl hq)⟩, fun q hq => hyT q (Or.inr hq.2)⟩
  have hquot_u0 : S'.quotLiveSpace S'.u0Vars = S.quotLiveSpace S.u0Vars := by
    unfold quotLiveSpace
    rw [hlive', hu0', hker_inf S.u0Vars, Finset.insert_eq_of_mem hv_u0]
  have hqhf_eq : S'.qHomFree = S.qHomFree := by
    unfold qHomFree homFreeHalfPairs
    classical
    have hhp : S'.halfPairs = S.halfPairs := rfl
    have hpart : S'.partner = S.partner := rfl
    congr 1
    ext q
    simp only [Finset.mem_filter, hhp, hpart, hdeg_all q, hdeg_all (S.partner q), hquot_u0]
  have helive_le : S'.eLive R' ≤ S.eLive R := by
    have hquot_sub : S'.quotLiveSpace R' ≤ S.quotLiveSpace R := by
      unfold quotLiveSpace
      rw [hlive', hker_inf R]
      exact Submodule.map_mono (inf_le_inf_left _
        (ker_projOn_antitone (Finset.subset_insert vElim R)))
    have : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
      finiteDimensional_of_le_range_projOn S.liveVars (S.quotLiveSpace R)
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    exact Submodule.finrank_mono hquot_sub
  refine ⟨hspec.1, hspan', ?_, ?_⟩
  · change S'.psiPotential R' ≤ S.psiPotential R
    unfold psiPotential
    have hg : S'.gateVars.card = S.gateVars.card := rfl
    have hnp : S'.numPairs = S.numPairs := rfl
    have hqb := S.qHomFree_le_numPairs
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega

/-- **Case S2a (`1 ≤ S.gateOutDeg vElim` and `target = some t` with `t ∈ S.u0Vars`)**:
eliminating a 2-term equation `{vElim, t}` linking a live auxiliary wire `vElim` to a `U₀` wire `t`
moves `t` into `S'.liveVars` (`S'.u0Vars = S.u0Vars.erase t`), preserves `S'.cheapCoords =
S.cheapCoords` and `S'.kFree = S.kFree`, satisfies `S'.CheapSpanIndep (R.erase t)` and `ΔΨ ≤ 0`,
and strictly decreases `fullMeasure`. -/
theorem deleteShortEquation_live_u0Target_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (eElim vElim t : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (htarget_mem : ∀ w ∈ (some t : Option ℕ), w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset (some t))
    (hdeg_v : 1 ≤ S.gateOutDeg vElim)
    (ht_u0 : t ∈ S.u0Vars) :
    let S' := S.deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep (R.erase t) ∧
    S'.psiPotential (R.erase t) ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  let R' := R.erase t
  have hspec := S.deleteShortEquation_spec hcomp eElim vElim he hv (some t) htarget_mem htarget_eq
  rcases Finset.mem_inter.mp hv with ⟨hv_in, hv_aux⟩
  have hv_base : vElim ∈ S.baseVars := Finset.mem_union_right _ hv_aux
  have hv_not_u0 : vElim ∉ S.u0Vars := fun hu => by
    have hd0 := (Finset.mem_filter.mp hu).2; omega
  have hv_live : vElim ∈ S.liveVars := Finset.mem_sdiff.mpr ⟨hv_base, hv_not_u0⟩
  have ht_ne_v : t ≠ vElim := (Finset.mem_erase.mp (htarget_mem t rfl)).1
  have ht_not_pv : t ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht_u0).1).2
  have ht_base : t ∈ S.baseVars := S.u0Vars_subset_baseVars ht_u0
  have hbase' : S'.baseVars = S.baseVars.erase vElim :=
    S.baseVars_deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq
  have hdeg_t' : 1 ≤ S'.gateOutDeg t :=
    S.one_le_gateOutDeg_deleteShortEquation_target eElim vElim he hv t htarget_mem htarget_eq
      (Or.inl hdeg_v)
  have hdeg_other : ∀ z, z ≠ vElim → z ≠ t → S'.gateOutDeg z = S.gateOutDeg z := fun z hzv hzt =>
    S.gateOutDeg_deleteShortEquation_of_ne eElim vElim he hv (some t) htarget_mem htarget_eq hzv
      (fun w hw => by simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hzt)
  have hu0' : S'.u0Vars = S.u0Vars.erase t := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hbase']
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    rw [hpv']
    constructor
    · rintro ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz'⟩
      have hzt : z ≠ t := fun h => by rw [h] at hdz'; omega
      rw [hdeg_other z hzv hzt] at hdz'
      exact ⟨hzt, ⟨hzb, hnpv⟩, hdz'⟩
    · rintro ⟨hzt, ⟨hzb, hnpv⟩, hdz⟩
      have hzv : z ≠ vElim := fun h => by rw [h] at hdz; omega
      rw [hdeg_other z hzv hzt]
      exact ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz⟩
  have hlive' : S'.liveVars = insert t (S.liveVars.erase vElim) := by
    ext z
    simp only [liveVars, Finset.mem_sdiff, hbase', hu0', Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hzv, hzb⟩, hnot⟩
      by_cases hzt : z = t
      · exact Or.inl hzt
      · exact Or.inr ⟨hzv, hzb, fun hu => hnot ⟨hzt, hu⟩⟩
    · rintro (rfl | ⟨hzv, hzb, hnot_u0⟩)
      · exact ⟨⟨ht_ne_v, ht_base⟩, fun h => h.1 rfl⟩
      · exact ⟨⟨hzv, hzb⟩, fun h => hnot_u0 h.2⟩
  have hba' : S'.bothActivePairedVars = S.bothActivePairedVars := by
    ext z
    simp only [bothActivePairedVars, Finset.mem_filter]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    have hpart' : S'.partner = S.partner := rfl
    rw [hpv', hpart']
    refine and_congr_right fun hz_pv => ?_
    have hz_p : z ∈ S.params := S.paired_sub hz_pv
    have hzv : z ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ hz_p) hv_aux
    have hzt : z ≠ t := fun h => ht_not_pv (h ▸ hz_pv)
    have hrz_pv : S.partner z ∈ S.pairedVars := S.partner_mem z hz_pv
    have hrz_v : S.partner z ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hrz_pv) hv_aux
    have hrz_t : S.partner z ≠ t := fun h => ht_not_pv (h ▸ hrz_pv)
    rw [hdeg_other z hzv hzt, hdeg_other (S.partner z) hrz_v hrz_t]
  have hcheap' : S'.cheapCoords = S.cheapCoords := by
    unfold cheapCoords; rw [hba']; rfl
  have himp' := S.wireImpulse_deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq
  have hR'_sub : R' ⊆ S'.u0Vars := by
    rw [hu0']; exact Finset.erase_subset_erase t hspan.1
  have hspan' : S'.CheapSpanIndep R' := by
    refine ⟨hR'_sub, ?_⟩
    have hfun :
        (fun i : R' => projOn S'.cheapCoords (S'.wireImpulse i.1)) =
        (fun i : R' => projOn S.cheapCoords (S.wireImpulse i.1)) := by
      ext i q
      rw [hcheap', himp' i.1 (S'.u0Vars_subset_baseVars (hR'_sub i.2))]
    rw [hfun]
    exact (S.cheapSpanIndep_mono (Finset.erase_subset t R) hspan).2
  have heqSpace' : S'.eqRowSpace = S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim}) :=
    S.eqRowSpace_deleteShortEquation eElim vElim he hv (some t) htarget_mem htarget_eq
  have htarget_ne : ∀ w ∈ (some t : Option ℕ), w ≠ vElim := fun w hw => by
    simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact ht_ne_v
  have heElim_row : S.eqRow eElim = Finsupp.single vElim 1 + Finsupp.single t 1 :=
    S.eqRow_eq_substTargetVec_of_short hv_in htarget_ne htarget_eq
  have heElim_mem : S.eqRow eElim ∈ S.eqRowSpace :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he))
  -- Exact rk0 identity: S'.rk0 + 1 = S.rk0
  have hrk0_add : S'.rk0 + 1 = S.rk0 := by
    let W := S.eqRowSpace.map (projOn S.u0Vars)
    have : Module.Finite (ZMod 2) W :=
      finiteDimensional_of_le_range_projOn S.u0Vars W
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    let fProj := projOn (S.u0Vars.erase t)
    have hmap_eq : W.map fProj = S'.eqRowSpace.map (projOn S'.u0Vars) := by
      rw [hu0']
      apply le_antisymm
      · rintro _ ⟨_, ⟨v, hvE, rfl⟩, rfl⟩
        let v' : ℕ →₀ ZMod 2 := v + (v vElim) • S.eqRow eElim
        have hv'_mem : v' ∈ S'.eqRowSpace := by
          rw [heqSpace']
          refine ⟨Submodule.add_mem _ hvE (Submodule.smul_mem _ _ heElim_mem), ?_⟩
          change v' ∈ LinearMap.ker (projOn {vElim})
          rw [mem_ker_projOn_iff]
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          dsimp [v']
          rw [heElim_row]
          simp [Finsupp.single_eq_of_ne ht_ne_v.symm, zmod_two_add_self]
        refine ⟨v', hv'_mem, ?_⟩
        ext q
        dsimp [fProj, v']
        simp only [projOn_apply, heElim_row, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hq : q ∈ S.u0Vars.erase t
        · rcases Finset.mem_erase.mp hq with ⟨hqt, hqu⟩
          have hqv : q ≠ vElim := fun h => hv_not_u0 (h ▸ hqu)
          simp [hq, hqu, Finsupp.single_eq_of_ne hqv, Finsupp.single_eq_of_ne hqt]
        · simp [hq]
      · rintro _ ⟨v', hv'E, rfl⟩
        rw [heqSpace'] at hv'E
        refine ⟨projOn S.u0Vars v', Submodule.mem_map_of_mem hv'E.1, ?_⟩
        ext q
        dsimp [fProj]
        simp only [projOn_apply]
        by_cases hq : q ∈ S.u0Vars.erase t
        · simp [hq, Finset.erase_subset _ _ hq]
        · simp [hq]
    have hst_eq : projOn S.u0Vars (S.eqRow eElim) = Finsupp.single t (1 : ZMod 2) := by
      ext q
      rw [projOn_apply, heElim_row]
      by_cases hqt : q = t
      · subst hqt
        simp [ht_u0, Finsupp.single_eq_of_ne ht_ne_v]
      · by_cases hqu : q ∈ S.u0Vars
        · have hqv : q ≠ vElim := fun h => hv_not_u0 (h ▸ hqu)
          simp [hqu, Finsupp.single_eq_of_ne hqv, Finsupp.single_eq_of_ne hqt]
        · simp [hqu, Finsupp.single_eq_of_ne hqt]
    have hker_eq :
        W ⊓ LinearMap.ker fProj =
          Submodule.span (ZMod 2) ({Finsupp.single t (1 : ZMod 2)} : Set (ℕ →₀ ZMod 2)) := by
      apply le_antisymm
      · rintro y ⟨⟨v, _, rfl⟩, hy_ker⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨(projOn S.u0Vars v) t, ?_⟩
        ext q
        by_cases hqt : q = t
        · subst hqt; simp
        · simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_eq_of_ne hqt, mul_zero]
          by_cases hqu : q ∈ S.u0Vars
          · have hq_er : q ∈ S.u0Vars.erase t := Finset.mem_erase.mpr ⟨hqt, hqu⟩
            have hf0 : fProj (projOn S.u0Vars v) q = 0 := by
              rw [LinearMap.mem_ker.mp hy_ker]; rfl
            dsimp [fProj] at hf0
            rw [projOn_apply] at hf0
            simpa [hq_er] using hf0.symm
          · simp [projOn_apply, hqu]
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨hst_eq ▸ Submodule.mem_map_of_mem heElim_mem, LinearMap.mem_ker.mpr ?_⟩
        ext q
        dsimp [fProj]
        rw [projOn_apply]
        by_cases hq : q ∈ S.u0Vars.erase t
        · simp [hq, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hq).1]
        · simp [hq]
    have hst_ne : (Finsupp.single t (1 : ZMod 2)) ≠ 0 :=
      Finsupp.single_ne_zero.mpr one_ne_zero
    have hrn := finrank_map_add_finrank_inf_ker W fProj
    rw [hmap_eq, hker_eq, finrank_span_singleton hst_ne] at hrn
    exact hrn
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree
    have hcard_u0 : S'.u0Vars.card + 1 = S.u0Vars.card := by
      rw [hu0']; exact Finset.card_erase_add_one ht_u0
    omega
  have hract_eq : S'.rAct = S.rAct := by
    have h1 := S'.kFree_add_rAct_add_numPairs
    have h2 := S.kFree_add_rAct_add_numPairs
    have hnp : S'.numPairs = S.numPairs := rfl
    have heff : S'.effDim = S.effDim := hspec.2.1
    omega
  -- Coordinate-renaming injection σ : (t ↦ vElim) on quotLiveSpace
  let σ : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
    { toFun := fun y =>
        projOn (S.liveVars.erase vElim) y + (y t) • Finsupp.single vElim (1 : ZMod 2)
      map_add' := fun a b => by
        simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul]
        abel
      map_smul' := fun c a => by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add] }
  have hσ_map : ∀ T : Finset ℕ, T ⊆ S.u0Vars →
      (S'.quotLiveSpace (T.erase t)).map σ ≤ S.quotLiveSpace T := by
    intro T hT_u0
    rintro _ ⟨_, ⟨v', hv'T, rfl⟩, rfl⟩
    rcases hv'T with ⟨hv'E, hv'ker⟩
    rw [heqSpace'] at hv'E
    have hv'0 : v' vElim = 0 :=
      (mem_ker_projOn_iff {vElim} v').mp hv'E.2 vElim (Finset.mem_singleton_self _)
    let w : ℕ →₀ ZMod 2 := v' + (v' t) • S.eqRow eElim
    have hw_mem : w ∈ S.eqRowSpace ⊓ LinearMap.ker (projOn T) := by
      refine ⟨Submodule.add_mem _ hv'E.1 (Submodule.smul_mem _ _ heElim_mem), ?_⟩
      change w ∈ LinearMap.ker (projOn T)
      rw [mem_ker_projOn_iff]
      intro z hzT
      dsimp [w]
      rw [heElim_row]
      have hzv : z ≠ vElim := fun h => hv_not_u0 (h ▸ hT_u0 hzT)
      by_cases hzt : z = t
      · subst hzt
        simp [Finsupp.single_eq_of_ne hzv, zmod_two_add_self]
      · have hz_er : z ∈ T.erase t := Finset.mem_erase.mpr ⟨hzt, hzT⟩
        have hv'z : v' z = 0 := (mem_ker_projOn_iff (T.erase t) v').mp hv'ker z hz_er
        simp [hv'z, Finsupp.single_eq_of_ne hzv, Finsupp.single_eq_of_ne hzt]
    refine ⟨w, hw_mem, ?_⟩
    ext q
    change projOn S.liveVars w q =
      (projOn (S.liveVars.erase vElim) (projOn S'.liveVars v') +
        ((projOn S'.liveVars v') t) • Finsupp.single vElim (1 : ZMod 2)) q
    have ht_live' : t ∈ S'.liveVars := by rw [hlive']; exact Finset.mem_insert_self _ _
    have hpt : (projOn S'.liveVars v') t = v' t := by
      rw [projOn_apply]; simp [ht_live']
    rw [hpt]
    simp only [projOn_apply, w, heElim_row, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hqv : q = vElim
    · subst hqv
      have hnot_er : q ∉ S.liveVars.erase q := Finset.notMem_erase q _
      simp [hv_live, hnot_er, hv'0, Finsupp.single_eq_of_ne ht_ne_v.symm]
    · simp only [Finsupp.single_eq_of_ne hqv, mul_zero, add_zero]
      by_cases hql : q ∈ S.liveVars
      · have hq_er : q ∈ S.liveVars.erase vElim := Finset.mem_erase.mpr ⟨hqv, hql⟩
        have hql' : q ∈ S'.liveVars := by rw [hlive']; exact Finset.mem_insert_of_mem hq_er
        have hqt : q ≠ t := fun h => (Finset.mem_sdiff.mp hql).2 (h ▸ ht_u0)
        simp [hql, hq_er, hql', Finsupp.single_eq_of_ne hqt]
      · have hnot_er : q ∉ S.liveVars.erase vElim := fun h => hql (Finset.erase_subset _ _ h)
        simp [hql, hnot_er]
  have helive_le : S'.eLive R' ≤ S.eLive R := by
    let Q' := S'.quotLiveSpace R'
    have : Module.Finite (ZMod 2) Q' :=
      finiteDimensional_of_le_range_projOn S'.liveVars Q'
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have : Module.Finite (ZMod 2) (S.quotLiveSpace R) :=
      finiteDimensional_of_le_range_projOn S.liveVars (S.quotLiveSpace R)
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hker0 : Q' ⊓ LinearMap.ker σ = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨v', _, rfl⟩, hy_ker⟩
      rw [Submodule.mem_bot]
      have hσ0 : σ (projOn S'.liveVars v') = 0 := LinearMap.mem_ker.mp hy_ker
      have hyt0 : (projOn S'.liveVars v') t = 0 := by
        have hv0 : σ (projOn S'.liveVars v') vElim = 0 := by rw [hσ0]; rfl
        change (projOn (S.liveVars.erase vElim) (projOn S'.liveVars v') vElim +
          ((projOn S'.liveVars v') t) * (Finsupp.single vElim (1 : ZMod 2) vElim)) = 0 at hv0
        rw [projOn_apply] at hv0
        simpa [Finset.notMem_erase vElim S.liveVars] using hv0
      ext q
      by_cases hql' : q ∈ S'.liveVars
      · rw [hlive'] at hql'
        rcases Finset.mem_insert.mp hql' with rfl | hq_er
        · exact hyt0
        · have hq0 : σ (projOn S'.liveVars v') q = 0 := by rw [hσ0]; rfl
          have hqv : q ≠ vElim := (Finset.mem_erase.mp hq_er).1
          change (projOn (S.liveVars.erase vElim) (projOn S'.liveVars v') q +
            ((projOn S'.liveVars v') t) * (Finsupp.single vElim (1 : ZMod 2) q)) = 0 at hq0
          rw [hyt0, zero_mul, add_zero, projOn_apply] at hq0
          simpa [hq_er] using hq0
      · rw [projOn_apply]; simp [hql']
    have hrn := finrank_map_add_finrank_inf_ker Q' σ
    rw [hker0, finrank_bot, add_zero] at hrn
    change Module.finrank (ZMod 2) Q' ≤ Module.finrank (ZMod 2) (S.quotLiveSpace R)
    rw [← hrn]
    exact Submodule.finrank_mono (hσ_map R hspan.1)
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro q hq
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    unfold homFreeHalfPairs at hq ⊢
    classical
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hdq, hdrq, hq0⟩
    have hqv : q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hq_pv) hv_aux
    have hqt : q ≠ t := fun h => ht_not_pv (h ▸ hq_pv)
    have hrq_pv : S.partner q ∈ S.pairedVars := S.partner_mem q hq_pv
    have hrqv : S.partner q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hrq_pv) hv_aux
    have hrqt : S.partner q ≠ t := fun h => ht_not_pv (h ▸ hrq_pv)
    refine Finset.mem_filter.mpr ⟨hq_hp, ?_, ?_, ?_⟩
    · exact (hdeg_other q hqv hqt).trans hdq
    · exact (hdeg_other (S.partner q) hrqv hrqt).trans hdrq
    · intro y hy'
      rw [hu0'] at hy'
      have hσy : σ y ∈ S.quotLiveSpace S.u0Vars :=
        hσ_map S.u0Vars (Finset.Subset.refl _) (Submodule.mem_map_of_mem hy')
      rcases hq0 (σ y) hσy with ⟨h1, h2⟩
      have hq_live : q ∈ S.liveVars :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hq_pv),
          fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hq_pv⟩
      have hrq_live : S.partner q ∈ S.liveVars :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hrq_pv),
          fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hrq_pv⟩
      have hq_er : q ∈ S.liveVars.erase vElim := Finset.mem_erase.mpr ⟨hqv, hq_live⟩
      have hrq_er : S.partner q ∈ S.liveVars.erase vElim := Finset.mem_erase.mpr ⟨hrqv, hrq_live⟩
      have hσ_q : (σ y) q = y q := by
        change projOn (S.liveVars.erase vElim) y q +
          (y t) * (Finsupp.single vElim (1 : ZMod 2) q) = y q
        rw [projOn_apply, Finsupp.single_eq_of_ne hqv]; simp [hq_er]
      have hσ_rq : (σ y) (S.partner q) = y (S.partner q) := by
        change projOn (S.liveVars.erase vElim) y (S.partner q) +
          (y t) * (Finsupp.single vElim (1 : ZMod 2) (S.partner q)) = y (S.partner q)
        rw [projOn_apply, Finsupp.single_eq_of_ne hrqv]; simp [hrq_er]
      exact ⟨hσ_q.symm.trans h1, hσ_rq.symm.trans h2⟩
  refine ⟨hspec.1, hspan', ?_, ?_⟩
  · change S'.psiPotential R' ≤ S.psiPotential R
    unfold psiPotential
    have hg : S'.gateVars.card = S.gateVars.card := rfl
    have hnp : S'.numPairs = S.numPairs := rfl
    have hqb := S.qHomFree_le_numPairs
    have hqb' := S'.qHomFree_le_numPairs
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega

/-- **Case S2b (`1 ≤ S.gateOutDeg vElim` and `target` in `liveVars` preserving `cheapCoords`)**:
eliminating a `≤ 2`-term live equation whose optional target `t` lies in `S.liveVars` and is not a
`deg = 0` half of a `(0, ≥ 1)` pair preserves `S'.u0Vars = S.u0Vars`, `S'.cheapCoords =
S.cheapCoords`, `S'.kFree = S.kFree`, and `S'.CheapSpanIndep R`, and **strictly decreases**
`eLive` and `psiPotential` by at least `1` (`S'.psiPotential R + 1 ≤ S.psiPotential R`). -/
theorem deleteShortEquation_live_strict_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target)
    (hdeg_v : 1 ≤ S.gateOutDeg vElim)
    (htarget_live : ∀ t ∈ target,
      t ∈ S.liveVars ∧
      ¬ (t ∈ S.pairedVars ∧ S.gateOutDeg t = 0 ∧ 1 ≤ S.gateOutDeg (S.partner t))) :
    let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep R ∧
    S'.u0Vars = S.u0Vars ∧
    S'.psiPotential R + 1 ≤ S.psiPotential R ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.deleteShortEquation_spec hcomp eElim vElim he hv target htarget_mem htarget_eq
  rcases Finset.mem_inter.mp hv with ⟨hv_in, hv_aux⟩
  have hv_base : vElim ∈ S.baseVars := Finset.mem_union_right _ hv_aux
  have hv_not_u0 : vElim ∉ S.u0Vars := fun hu => by
    have hd0 := (Finset.mem_filter.mp hu).2; omega
  have hv_live : vElim ∈ S.liveVars := Finset.mem_sdiff.mpr ⟨hv_base, hv_not_u0⟩
  have hbase' : S'.baseVars = S.baseVars.erase vElim :=
    S.baseVars_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have hdeg_other : ∀ z, z ≠ vElim → (∀ t ∈ target, z ≠ t) → S'.gateOutDeg z = S.gateOutDeg z :=
    fun z hzv hzt =>
      S.gateOutDeg_deleteShortEquation_of_ne eElim vElim he hv target htarget_mem htarget_eq hzv hzt
  have hu0' : S'.u0Vars = S.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, hbase', Finset.mem_erase]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    rw [hpv']
    constructor
    · rintro ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz'⟩
      have hzt : ∀ t ∈ target, z ≠ t := by
        intro t ht hEq
        subst hEq
        cases target with
        | none => simp at ht
        | some w =>
            simp only [Option.mem_def, Option.some.injEq] at ht
            subst ht
            have hd1' : 1 ≤ S'.gateOutDeg w :=
              S.one_le_gateOutDeg_deleteShortEquation_target eElim vElim he hv w
                htarget_mem htarget_eq (Or.inl hdeg_v)
            omega
      rw [hdeg_other z hzv hzt] at hdz'
      exact ⟨⟨hzb, hnpv⟩, hdz'⟩
    · rintro ⟨⟨hzb, hnpv⟩, hdz⟩
      have hzv : z ≠ vElim := fun h => by rw [h] at hdz; omega
      have hzt : ∀ t ∈ target, z ≠ t := fun t ht hEq =>
        (Finset.mem_sdiff.mp (htarget_live t ht).1).2
          (hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzb, hnpv⟩, hdz⟩)
      rw [hdeg_other z hzv hzt]
      exact ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz⟩
  have hlive' : S'.liveVars = S.liveVars.erase vElim := by
    ext z
    simp only [liveVars, Finset.mem_sdiff, hbase', hu0', Finset.mem_erase]
    constructor
    · rintro ⟨⟨hzv, hzb⟩, hnot⟩; exact ⟨hzv, hzb, hnot⟩
    · rintro ⟨hzv, hzb, hnot⟩; exact ⟨⟨hzv, hzb⟩, hnot⟩
  have hba' : S'.bothActivePairedVars = S.bothActivePairedVars := by
    ext z
    simp only [bothActivePairedVars, Finset.mem_filter]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    have hpart' : S'.partner = S.partner := rfl
    rw [hpv', hpart']
    refine and_congr_right fun hz_pv => ?_
    have hzv : z ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hz_pv) hv_aux
    have hrz_pv : S.partner z ∈ S.pairedVars := S.partner_mem z hz_pv
    have hrzv : S.partner z ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hrz_pv) hv_aux
    cases target with
    | none =>
        have h1 := hdeg_other z hzv (by simp)
        have h2 := hdeg_other (S.partner z) hrzv (by simp)
        rw [h1, h2]
    | some t =>
        have ht_mem : t ∈ (some t : Option ℕ) := rfl
        have ht_no_alias := (htarget_live t ht_mem).2
        by_cases hzt : z = t
        · subst hzt
          have hrz_ne_t : S.partner z ≠ z := S.partner_ne z hz_pv
          have hdeg_rz : S'.gateOutDeg (S.partner z) = S.gateOutDeg (S.partner z) :=
            hdeg_other (S.partner z) hrzv (fun w hw => by
              simp only [Option.mem_def, Option.some.injEq] at hw
              subst hw; exact hrz_ne_t)
          have hdeg_z' : 1 ≤ S'.gateOutDeg z :=
            S.one_le_gateOutDeg_deleteShortEquation_target eElim vElim he hv z
              htarget_mem htarget_eq (Or.inl hdeg_v)
          rw [hdeg_rz]
          constructor
          · rintro ⟨_, hdr⟩
            refine ⟨?_, hdr⟩
            by_contra hlt
            have hd0 : S.gateOutDeg z = 0 := by omega
            exact ht_no_alias ⟨hz_pv, hd0, hdr⟩
          · rintro ⟨_, hdr⟩
            exact ⟨hdeg_z', hdr⟩
        · by_cases hrzt : S.partner z = t
          · have hdeg_z : S'.gateOutDeg z = S.gateOutDeg z :=
              hdeg_other z hzv (fun w hw => by
                simp only [Option.mem_def, Option.some.injEq] at hw
                subst hw; exact hzt)
            have hdeg_rz' : 1 ≤ S'.gateOutDeg (S.partner z) := by
              rw [hrzt]
              exact S.one_le_gateOutDeg_deleteShortEquation_target eElim vElim he hv t
                htarget_mem htarget_eq (Or.inl hdeg_v)
            rw [hdeg_z]
            constructor
            · rintro ⟨hdz, _⟩
              refine ⟨hdz, ?_⟩
              by_contra hlt
              have hdr0 : S.gateOutDeg (S.partner z) = 0 := by omega
              apply ht_no_alias
              rw [← hrzt]
              refine ⟨hrz_pv, hdr0, ?_⟩
              rw [S.partner_invol z hz_pv]
              exact hdz
            · rintro ⟨hdz, _⟩
              exact ⟨hdz, hdeg_rz'⟩
          · have h1 := hdeg_other z hzv (fun w hw => by
              simp only [Option.mem_def, Option.some.injEq] at hw
              subst hw; exact hzt)
            have h2 := hdeg_other (S.partner z) hrzv (fun w hw => by
              simp only [Option.mem_def, Option.some.injEq] at hw
              subst hw; exact hrzt)
            rw [h1, h2]
  have hcheap' : S'.cheapCoords = S.cheapCoords := by
    unfold cheapCoords; rw [hba']; rfl
  have himp' := S.wireImpulse_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have hspan' : S'.CheapSpanIndep R := by
    refine ⟨hu0' ▸ hspan.1, ?_⟩
    have hfun :
        (fun i : R => projOn S'.cheapCoords (S'.wireImpulse i.1)) =
        (fun i : R => projOn S.cheapCoords (S.wireImpulse i.1)) := by
      ext (i : R) (q : ℕ)
      rw [hcheap', himp' i.1 (S'.u0Vars_subset_baseVars (hu0' ▸ hspan.1 i.2))]
    rw [hfun]
    exact hspan.2
  have heqSpace' : S'.eqRowSpace = S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim}) :=
    S.eqRowSpace_deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have htarget_ne : ∀ w ∈ target, w ≠ vElim := fun w hw =>
    (Finset.mem_erase.mp (htarget_mem w hw)).1
  have heElim_row : S.eqRow eElim = substTargetVec vElim target :=
    S.eqRow_eq_substTargetVec_of_short hv_in htarget_ne htarget_eq
  have heElim_mem : S.eqRow eElim ∈ S.eqRowSpace :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he))
  -- S.eqRow eElim vanishes on all of S.u0Vars (since {vElim} U target <= S.liveVars)
  have heElim_u0_zero : ∀ u ∈ S.u0Vars, S.eqRow eElim u = 0 := by
    intro u hu
    have huv : u ≠ vElim := fun h => hv_not_u0 (h ▸ hu)
    have hut : ∀ t ∈ target, u ≠ t := fun t ht h =>
      (Finset.mem_sdiff.mp (htarget_live t ht).1).2 (h ▸ hu)
    rw [heElim_row]
    exact substTargetVec_apply_of_ne vElim target huv hut
  have hrk0_eq : S'.rk0 = S.rk0 := by
    have hsub_eq : S'.eqRowSpace.map (projOn S'.u0Vars) = S.eqRowSpace.map (projOn S.u0Vars) := by
      rw [hu0']
      apply le_antisymm
      · rw [heqSpace']
        exact Submodule.map_mono inf_le_left
      · rintro _ ⟨v, hvE, rfl⟩
        let v' : ℕ →₀ ZMod 2 := v + (v vElim) • S.eqRow eElim
        have hv'_mem : v' ∈ S'.eqRowSpace := by
          rw [heqSpace']
          refine ⟨Submodule.add_mem _ hvE (Submodule.smul_mem _ _ heElim_mem), ?_⟩
          change v' ∈ LinearMap.ker (projOn {vElim})
          rw [mem_ker_projOn_iff]
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          dsimp [v']
          have hv1 : S.eqRow eElim vElim = 1 := by
            rw [eqRow, finsetVec_apply]; simp [hv_in]
          simp [hv1, zmod_two_add_self]
        refine ⟨v', hv'_mem, ?_⟩
        ext q
        simp only [projOn_apply, v', Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hqu : q ∈ S.u0Vars
        · simp [hqu, heElim_u0_zero q hqu]
        · simp [hqu]
    unfold rk0 rkOn
    rw [hsub_eq]
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree; rw [hu0', hrk0_eq]
  have hract_eq : S'.rAct = S.rAct := by
    have h1 := S'.kFree_add_rAct_add_numPairs
    have h2 := S.kFree_add_rAct_add_numPairs
    have hnp : S'.numPairs = S.numPairs := rfl
    have heff : S'.effDim = S.effDim := hspec.2.1
    omega
  -- QuotLiveSpace inclusion: S'.quotLiveSpace T <= S.quotLiveSpace T for every T
  have hquot_sub : ∀ T : Finset ℕ, S'.quotLiveSpace T ≤ S.quotLiveSpace T := by
    intro T
    rintro _ ⟨v', ⟨hv'E, hv'T⟩, rfl⟩
    rw [heqSpace'] at hv'E
    have hv'0 : v' vElim = 0 :=
      (mem_ker_projOn_iff {vElim} v').mp hv'E.2 vElim (Finset.mem_singleton_self _)
    refine ⟨v', ⟨hv'E.1, hv'T⟩, ?_⟩
    ext q
    simp only [projOn_apply, hlive', Finset.mem_erase]
    by_cases hqv : q = vElim
    · subst hqv; simp [hv'0]
    · simp [hqv]
  -- Strict drop S'.eLive R + 1 <= S.eLive R via S.eqRow eElim in S.quotLiveSpace R \ S'.quotLiveSpace R
  have helive_strict : S'.eLive R + 1 ≤ S.eLive R := by
    let Q := S.quotLiveSpace R
    let Q' := S'.quotLiveSpace R
    have : Module.Finite (ZMod 2) Q :=
      finiteDimensional_of_le_range_projOn S.liveVars Q
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hQ'_le_ker : Q' ≤ Q ⊓ LinearMap.ker (projOn {vElim}) := by
      intro y hy'
      refine ⟨hquot_sub R hy', ?_⟩
      rcases hy' with ⟨v', _, rfl⟩
      change projOn S'.liveVars v' ∈ LinearMap.ker (projOn {vElim})
      rw [mem_ker_projOn_iff]
      intro z hz
      rw [Finset.mem_singleton.mp hz, projOn_apply, hlive']
      simp [Finset.notMem_erase vElim S.liveVars]
    have he₁_in_Q : projOn S.liveVars (S.eqRow eElim) ∈ Q := by
      refine ⟨S.eqRow eElim, ⟨heElim_mem, ?_⟩, rfl⟩
      change S.eqRow eElim ∈ LinearMap.ker (projOn R)
      rw [mem_ker_projOn_iff]
      intro u huR
      exact heElim_u0_zero u (hspan.1 huR)
    have hmap_pos : 1 ≤ Module.finrank (ZMod 2) (Q.map (projOn {vElim})) := by
      have hsing_le :
          Submodule.span (ZMod 2) ({Finsupp.single vElim (1 : ZMod 2)} : Set (ℕ →₀ ZMod 2)) ≤
            Q.map (projOn {vElim}) := by
        rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨projOn S.liveVars (S.eqRow eElim), he₁_in_Q, ?_⟩
        ext q
        rw [projOn_apply, projOn_apply]
        by_cases hqv : q = vElim
        · subst hqv
          rw [eqRow, finsetVec_apply]
          simp [hv_live, hv_in]
        · simp [Finset.mem_singleton, hqv, Finsupp.single_eq_of_ne hqv]
      have : Module.Finite (ZMod 2) (Q.map (projOn {vElim})) :=
        finiteDimensional_of_le_range_projOn {vElim} (Q.map (projOn {vElim}))
          (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
      have hne : (Finsupp.single vElim (1 : ZMod 2)) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : 1 = Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({Finsupp.single vElim (1 : ZMod 2)} : Set (ℕ →₀ ZMod 2))) :=
        (finrank_span_singleton hne).symm
      rw [h1]
      exact Submodule.finrank_mono hsing_le
    have hrn := finrank_map_add_finrank_inf_ker Q (projOn {vElim})
    have hle_inf : Module.finrank (ZMod 2) Q' ≤
        Module.finrank (ZMod 2) ↥(Q ⊓ LinearMap.ker (projOn {vElim})) := by
      have : Module.Finite (ZMod 2) ↥(Q ⊓ LinearMap.ker (projOn {vElim})) :=
        finiteDimensional_of_le_range_projOn S.liveVars (Q ⊓ LinearMap.ker (projOn {vElim}))
          (le_trans inf_le_left (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩))
      exact Submodule.finrank_mono hQ'_le_ker
    change Module.finrank (ZMod 2) Q' + 1 ≤ Module.finrank (ZMod 2) Q
    omega
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro q hq
    have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq).1
    unfold homFreeHalfPairs at hq ⊢
    classical
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hdq, hdrq, hq0⟩
    have hqv : q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hq_pv) hv_aux
    have hrq_pv : S.partner q ∈ S.pairedVars := S.partner_mem q hq_pv
    have hrqv : S.partner q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hrq_pv) hv_aux
    have he₁_u0 : projOn S.liveVars (S.eqRow eElim) ∈ S.quotLiveSpace S.u0Vars := by
      refine ⟨S.eqRow eElim, ⟨heElim_mem, ?_⟩, rfl⟩
      change S.eqRow eElim ∈ LinearMap.ker (projOn S.u0Vars)
      rw [mem_ker_projOn_iff]
      exact heElim_u0_zero
    rcases hq0 (projOn S.liveVars (S.eqRow eElim)) he₁_u0 with ⟨he₁_q0, he₁_rq0⟩
    have hqt : ∀ t ∈ target, q ≠ t := by
      intro t ht hEq
      subst hEq
      have hq_live : q ∈ S.liveVars := (htarget_live q ht).1
      rw [projOn_apply] at he₁_q0
      simp only [hq_live, ↓reduceIte] at he₁_q0
      have hq_in : q ∈ S.eqTerms eElim := Finset.erase_subset _ _ (htarget_mem q ht)
      rw [eqRow, finsetVec_apply] at he₁_q0
      simp [hq_in] at he₁_q0
    have hrqt : ∀ t ∈ target, S.partner q ≠ t := by
      intro t ht hEq
      have ht_live : t ∈ S.liveVars := (htarget_live t ht).1
      rw [hEq, projOn_apply] at he₁_rq0
      simp only [ht_live, ↓reduceIte] at he₁_rq0
      have ht_in : t ∈ S.eqTerms eElim := Finset.erase_subset _ _ (htarget_mem t ht)
      rw [eqRow, finsetVec_apply] at he₁_rq0
      simp [ht_in] at he₁_rq0
    refine Finset.mem_filter.mpr ⟨hq_hp, (hdeg_other q hqv hqt).trans hdq,
      (hdeg_other (S.partner q) hrqv hrqt).trans hdrq, ?_⟩
    intro y hy'
    rw [hu0'] at hy'
    exact hq0 y (hquot_sub S.u0Vars hy')
  refine ⟨hspec.1, hspan', hu0', ?_, ?_⟩
  · unfold psiPotential
    have hg : S'.gateVars.card = S.gateVars.card := rfl
    have hnp : S'.numPairs = S.numPairs := rfl
    have hqb := S.qHomFree_le_numPairs
    have hqb' := S'.qHomFree_le_numPairs
    omega
  · unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega

/-! ## Section C: Unused Non-`HomFree` Half-Pair Reduction, Clean Equation Normal Form & Descendants -/

/-- **Unused Non-`HomFree` Half-Pair Elimination (`ΔΨ ≤ -3`)**:
if `p ∈ S.pairedVars` belongs to a non-`homFree` pair `{p, S.partner p}` and has
`S.gateOutDeg p = 0` and `S.eqChildren p = ∅`, then fixing `S.partner p := 0` increases `kFree` by
at least `1` while ejecting at most `1` wire from `R`, decreasing `Ψ` by at least `3` (`ΔΨ ≤ -3`)
and strictly decreasing `fullMeasure`. -/
theorem unusedNonHomFreeHalfPair_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hspan : S.CheapSpanIndep R)
    (p : ℕ) (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs)
    (hdeg_p0 : S.gateOutDeg p = 0) (heq_p0 : S.eqChildren p = ∅) :
    let r := S.partner p
    let hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
    let S' := S.fixPairedZero r hr_pv
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S'.psiPotential R₀ + 3 ≤ S.psiPotential R ∧
      S'.fullMeasure < S.fullMeasure := by
  intro r hr_pv S'
  have hpart_r : S.partner r = p := S.partner_invol p hp
  rcases S.fixPairedZero_nonHomFree_psi_raw R hcomp hspan r hr_pv hr_nhf
      (hpart_r.symm ▸ hp_nhf) with
    ⟨R₀, hR₀_sub, hsdiff_le, hcomp', hspan₀, _, hu0_r0, _, hpsi_raw, hmeas'⟩
  have hu0' : S'.u0Vars = insert p S.u0Vars := by
    have h1 : S'.u0Vars = insert (S.partner r) S.u0Vars := hu0_r0 (hpart_r.symm ▸ hdeg_p0)
    rwa [hpart_r] at h1
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hcard_u0' : S'.u0Vars.card = S.u0Vars.card + 1 := by
    rw [hu0']; exact Finset.card_insert_of_notMem hp_not_u0
  -- Every equation in S' has 0 at coordinate p because S.eqChildren p = empty!
  have hp_zero_in_S' : ∀ v' ∈ S'.eqRowSpace, v' p = 0 := by
    intro v' hv'
    have hker : S'.eqRowSpace ≤ LinearMap.ker (projOn {p}) := by
      rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
      change S'.eqRow e ∈ LinearMap.ker (projOn {p})
      rw [mem_ker_projOn_iff]
      intro z hz
      rw [Finset.mem_singleton.mp hz, eqRow, finsetVec_apply]
      have hnot_old : p ∉ S.eqTerms e := fun hpe => by
        have hm : e ∈ S.eqChildren p := Finset.mem_filter.mpr ⟨he, hpe⟩
        rw [heq_p0] at hm; exact Finset.notMem_empty e hm
      have hnot_new : p ∉ S'.eqTerms e := by
        dsimp [S', fixPairedZero]
        unfold substEqTerms
        by_cases hre : r ∈ S.eqTerms e
        · simp [hre, Finset.mem_erase, hnot_old]
        · simp [hre, hnot_old]
      simp [hnot_new]
    exact (mem_ker_projOn_iff {p} v').mp (hker hv') p (Finset.mem_singleton_self _)
  have hrk0_le : S'.rk0 ≤ S.rk0 := by
    have hmap_eq : S'.eqRowSpace.map (projOn S'.u0Vars) = S'.eqRowSpace.map (projOn S.u0Vars) := by
      rw [hu0']
      apply le_antisymm
      · rintro _ ⟨v', hv', rfl⟩
        refine ⟨v', hv', ?_⟩
        ext q
        simp only [projOn_apply, Finset.mem_insert]
        by_cases hqp : q = p
        · subst hqp; simp [hp_not_u0, hp_zero_in_S' v' hv']
        · simp [hqp]
      · rintro _ ⟨v', hv', rfl⟩
        refine ⟨v', hv', ?_⟩
        ext q
        simp only [projOn_apply, Finset.mem_insert]
        by_cases hqp : q = p
        · subst hqp; simp [hp_not_u0, hp_zero_in_S' v' hv']
        · simp [hqp]
    have hmap_le : S'.eqRowSpace.map (projOn S.u0Vars) ≤ S.eqRowSpace.map (projOn S.u0Vars) := by
      have heq_le : S'.eqRowSpace ≤ (S.eqRowSpace.map (substLin r none)) := by
        rw [eqRowSpace, Submodule.span_le]
        intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
        have hrow : S'.eqRow e = substLin r none (S.eqRow e) :=
          finsetVec_substEqTerms r (by simp) (S.eqTerms e)
        rw [hrow]
        exact Submodule.mem_map_of_mem
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he)))
      rintro _ ⟨v', hv', rfl⟩
      rcases heq_le hv' with ⟨v, hvE, rfl⟩
      refine ⟨v, hvE, ?_⟩
      ext q
      rw [projOn_apply, projOn_apply]
      by_cases hqu : q ∈ S.u0Vars
      · have hqr : q ≠ r := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqu).1).2 (h ▸ hr_pv)
        have hsub_q : (substLin r none v) q = v q := by
          change v q + (v r) * (Finsupp.single r (1 : ZMod 2) q) = v q
          simp [Finsupp.single_eq_of_ne hqr]
        simp [hqu, hsub_q]
      · simp [hqu]
    unfold rk0 rkOn
    rw [hmap_eq]
    have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0Vars)) :=
      finiteDimensional_of_le_range_projOn S.u0Vars (S.eqRowSpace.map (projOn S.u0Vars))
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    exact Submodule.finrank_mono hmap_le
  have hkfree_inc : S.kFree + 1 ≤ S'.kFree := by
    unfold kFree
    have hb := S.rk0_le_card_u0Vars
    omega
  refine ⟨R₀, hR₀_sub, hcomp', hspan₀, ?_, hmeas'⟩
  change S'.psiPotential R₀ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
    S.psiPotential R + 3 + ((R \ R₀).card : ℤ) at hpsi_raw
  omega

lemma psiCleanReduced_no_unused_nonHomFree_halfPair {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {p : ℕ} (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs)
    (hdeg_p0 : S.gateOutDeg p = 0) :
    (S.eqChildren p).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  rcases S.unusedNonHomFreeHalfPair_psi_step R hcomp hspan p hp hp_nhf hr_nhf hdeg_p0 hemp with
    ⟨R₀, _, hc', hs', hp', hm'⟩
  exact hred ⟨_, R₀, hc', hs', by omega, hm'⟩

/-- In any `Ψ`-clean-reduced state, no `u ∈ S.u0Vars` (whether auxiliary or parameter) has
equation-degree `1`. -/
lemma psiCleanReduced_no_deg1_u0Vars {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {u : ℕ} (hu : u ∈ S.u0Vars) :
    (S.eqChildren u).card ≠ 1 := by
  rcases Finset.mem_union.mp (S.u0Vars_subset_baseVars hu) with hu_p | hu_a
  · intro hcard1
    have hu_npv : u ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
    have hu_unp : u ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hu_p, hu_npv⟩
    rcases Finset.card_eq_one.mp hcard1 with ⟨e, he_only⟩
    have he_ch : e ∈ S.eqChildren u := by rw [he_only]; exact Finset.mem_singleton_self e
    rcases Finset.mem_filter.mp he_ch with ⟨he_id, hu_in⟩
    -- Sum of wireImpulses over eqTerms e at coordinate u is 0, while u contributes 1:
    have hsum0 : (∑ w ∈ S.eqTerms e, S.wireImpulse w u) = 0 := by
      have h0 := congrArg (fun v : ℕ →₀ ZMod 2 => v u) (S.sum_eqTerms_wireImpulse he_id)
      simpa using h0
    have hex_aux : ∃ qAux ∈ S.auxVars, S.homImpulse u qAux = 1 := by
      by_contra hno
      push Not at hno
      have hrest0 : ∀ w ∈ (S.eqTerms e).erase u, S.wireImpulse w u = 0 := by
        intro w hw
        rcases Finset.mem_erase.mp hw with ⟨hwu, hw_in⟩
        rcases Finset.mem_union.mp (S.eqTerms_sub e he_id hw_in) with hwp | hwa
        · rw [S.wireImpulse_apply]; simp [hu_p, hwp, hwu.symm]
        · have hw_np : w ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp hwa
          rw [S.wireImpulse_apply]
          simp only [hu_p, hw_np, hwa, ↓reduceIte]
          rcases zmod_two_eq_zero_or_one (S.homImpulse u w) with h0 | h1
          · exact h0
          · exact (hno w hwa h1).elim
      rw [← Finset.insert_erase hu_in, Finset.sum_insert (Finset.notMem_erase u _),
        Finset.sum_eq_zero hrest0, add_zero, S.wireImpulse_apply] at hsum0
      simp [hu_p] at hsum0
    rcases hex_aux with ⟨qAux, hq_aux, hdep⟩
    rcases S.swapParamAux_psi_eq R hcomp u qAux hu_unp hq_aux hdep with
      ⟨hc₁, hspan_fn, hpsi₁, hmeas₁⟩
    let S₁ := S.swapParamAux u qAux hu_unp hq_aux hdep
    have hred₁ : S₁.IsPsiCleanReduced R f := hred.of_le (le_of_eq hpsi₁) (le_of_eq hmeas₁)
    have hu_aux₁ : u ∈ S₁.auxVars := Finset.mem_insert_self u _
    have hu_u0₁ : u ∈ S₁.u0Vars := (S.u0Vars_swapParamAux u qAux hu_unp hq_aux hdep).1.symm ▸ hu
    have hge2 := S₁.psiCleanReduced_two_le_eqChildren_u0Aux R hc₁ (hspan_fn hspan) hred₁
      hu_aux₁ hu_u0₁
    have heq_ch_same : S₁.eqChildren u = S.eqChildren u := rfl
    rw [heq_ch_same, hcard1] at hge2
    omega
  · have hge2 := S.psiCleanReduced_two_le_eqChildren_u0Aux R hcomp hspan hred hu_a hu
    omega

/-- **Clean Equation Normal Form in `Ψ`-Clean-Reduced States**:
every equation `e ∈ S.eqIds` in a `Ψ`-clean-reduced state either has exact arity `3`
(`(S.eqTerms e).card = 3`), or is a 2-term live alias `S.eqTerms e = {v, p}` linking a live
auxiliary wire `v ∈ S.auxVars` (`1 ≤ S.gateOutDeg v`) to the `deg = 0` half `p ∈ S.pairedVars` of a
`(0, ≥ 1)` active pair. -/
theorem psiCleanReduced_eqTerms_three_or_alias {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    {e : ℕ} (he : e ∈ S.eqIds) :
    (S.eqTerms e).card = 3 ∨
      ∃ v p : ℕ,
        v ∈ S.auxVars ∧
        1 ≤ S.gateOutDeg v ∧
        p ∈ S.pairedVars ∧
        S.gateOutDeg p = 0 ∧
        1 ≤ S.gateOutDeg (S.partner p) ∧
        S.eqTerms e = {v, p} := by
  have hle3 : (S.eqTerms e).card ≤ 3 := S.eqTerms_card e he
  by_cases hcard3 : (S.eqTerms e).card = 3
  · exact Or.inl hcard3
  · right
    have hshort : (S.eqTerms e).card ≤ 2 := by omega
    rcases S.exists_auxVar_in_equation he with ⟨v, hv, _⟩
    have hv_in : v ∈ S.eqTerms e := (Finset.mem_inter.mp hv).1
    have hv_aux : v ∈ S.auxVars := (Finset.mem_inter.mp hv).2
    rcases S.short_equation_target_exists he hshort hv with ⟨target, htarget_mem, htarget_eq⟩
    by_cases hdeg0 : S.gateOutDeg v = 0
    · rcases S.deleteShortEquation_u0_psi_step R hcomp hspan e v he hv target
          htarget_mem htarget_eq hdeg0 with
        ⟨hc', hs', hp', hm'⟩
      exact (hred ⟨_, R.erase v, hc', hs', hp', hm'⟩).elim
    · have hdeg1 : 1 ≤ S.gateOutDeg v := by omega
      cases htar : target with
      | none =>
          rcases S.deleteShortEquation_live_strict_psi_step R hcomp hspan e v he hv none
              (htar ▸ htarget_mem) (htar ▸ htarget_eq) hdeg1 (by simp) with
            ⟨hc', hs', _, hp', hm'⟩
          exact (hred ⟨_, R, hc', hs', by omega, hm'⟩).elim
      | some p =>
          have hmem' : ∀ w ∈ (some p : Option ℕ), w ∈ (S.eqTerms e).erase v := htar ▸ htarget_mem
          have heq' : (S.eqTerms e).erase v = optToFinset (some p) := htar ▸ htarget_eq
          have hp_er : p ∈ (S.eqTerms e).erase v := hmem' p rfl
          have hp_base : p ∈ S.baseVars :=
            S.eqTerms_sub e he (Finset.erase_subset _ _ hp_er)
          by_cases hp_u0 : p ∈ S.u0Vars
          · rcases S.deleteShortEquation_live_u0Target_psi_step R hcomp hspan e v p he hv
                hmem' heq' hdeg1 hp_u0 with
              ⟨hc', hs', hp', hm'⟩
            exact (hred ⟨_, R.erase p, hc', hs', hp', hm'⟩).elim
          · have hp_live : p ∈ S.liveVars := Finset.mem_sdiff.mpr ⟨hp_base, hp_u0⟩
            by_cases halias :
                p ∈ S.pairedVars ∧ S.gateOutDeg p = 0 ∧ 1 ≤ S.gateOutDeg (S.partner p)
            · rcases halias with ⟨hp_pv, hdp0, hdr1⟩
              refine ⟨v, p, hv_aux, hdeg1, hp_pv, hdp0, hdr1, ?_⟩
              have hins := Finset.insert_erase hv_in
              rw [heq'] at hins
              exact hins.symm
            · rcases S.deleteShortEquation_live_strict_psi_step R hcomp hspan e v he hv (some p)
                  hmem' heq' hdeg1 (fun t ht => by
                    simp only [Option.mem_def, Option.some.injEq] at ht
                    subst ht; exact ⟨hp_live, halias⟩) with
                ⟨hc', hs', _, hp', hm'⟩
              exact (hred ⟨_, R, hc', hs', by omega, hm'⟩).elim

/-- **Well-Founded Saturation to a `Ψ`-Clean-Reduced Descendant**:
every valid state `(S₁, R₁)` computing `f` on `Z(P₁)` with `S₁.CheapSpanIndep R₁` admits a
`Ψ`-clean-reduced descendant `(S₂, R₂)` with `S₂.psiPotential R₂ ≤ S₁.psiPotential R₁` and
`S₂.fullMeasure ≤ S₁.fullMeasure`. -/
theorem exists_psiCleanReduced_descendant {n : ℕ}
    (S₁ : FairSemiCircuit n) (R₁ : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp₁ : S₁.ComputesOnPairs f) (hspan₁ : S₁.CheapSpanIndep R₁) :
    ∃ (S₂ : FairSemiCircuit n) (R₂ : Finset ℕ),
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep R₂ ∧
      S₂.IsPsiCleanReduced R₂ f ∧
      S₂.psiPotential R₂ ≤ S₁.psiPotential R₁ ∧
      S₂.fullMeasure ≤ S₁.fullMeasure := by
  have hrec :
      ∀ (μ : ℕ) (S : FairSemiCircuit n) (R : Finset ℕ),
        S.fullMeasure = μ →
        S.ComputesOnPairs f →
        S.CheapSpanIndep R →
        ∃ (S₂ : FairSemiCircuit n) (R₂ : Finset ℕ),
          S₂.ComputesOnPairs f ∧
          S₂.CheapSpanIndep R₂ ∧
          S₂.IsPsiCleanReduced R₂ f ∧
          S₂.psiPotential R₂ ≤ S.psiPotential R ∧
          S₂.fullMeasure ≤ S.fullMeasure := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro S R hμ hc hs
      by_cases hred : S.IsPsiCleanReduced R f
      · exact ⟨S, R, hc, hs, hred, le_rfl, le_rfl⟩
      · unfold IsPsiCleanReduced at hred
        push Not at hred
        rcases hred with ⟨S', R', hc', hs', hp', hm'⟩
        rcases ih S'.fullMeasure (hμ ▸ hm') S' R' rfl hc' hs' with
          ⟨S₂, R₂, hc₂, hs₂, hred₂, hp₂, hm₂⟩
        exact ⟨S₂, R₂, hc₂, hs₂, hred₂, le_trans hp₂ hp', le_trans hm₂ (le_of_lt hm')⟩
  exact hrec S₁.fullMeasure S₁ R₁ rfl hcomp₁ hspan₁

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
