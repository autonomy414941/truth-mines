import TruthMines.PvsNPCircuitReductions.FiveInputsShortEquations

/-!
# Quotient-Coset Pair Creation, Live-Alias Elimination, Multi-Pair Flip Unrolling, and Fan-In-2 DAG Constant-Closure Handshaking

This module develops the discharging layer on top of `FiveInputsShortEquations` under strict
Born-Only Broken-Pair Cashing (`old_cash = 0`):

* **Section A (`zeroEjectionCreatePair_psi_step`, `twoUnpairedIndep_swapToPins_exists`,
  `psiCleanReduced_two_unpaired_minimal_gate_deg_ge_two`)**:
  polarity normalization of any minimal nonlinear gate on two unpaired coordinates via
  `complementUnpairedParam` (`ΔΨ = 0`) turns `g` into a pure constant on `Z(P')` after
  `createPair`, so `deletePureAndConstGates_exists` eliminates `{g} ∪ gateChildren g` (`≥ 2` gates,
  `Δ|G| ≤ -2`). Whenever at least one of the two coordinates has no remaining gate occurrences
  outside `{g} ∪ gateChildren g`, the new pair is not both-active in the post-cascade circuit
  (`S.cheapCoords ⊆ S₃.cheapCoords`), yielding `0` ejections from `R` and `ΔΨ ≤ 0`. Combining this
  with `2 × 2` `𝔽₂` parameter-auxiliary exchange (`swapParamAux`) proves that in any
  `Ψ`-clean-reduced state, every minimal gate with linearly independent `unpairedParams`-impulses
  has both pins feeding gates outside `{g} ∪ gateChildren g` (`gateOutDeg ≥ 2` on both pins).
* **Section B (`bothActiveFlipUnroll_cascade_psi_step`)**:
  one-hot parity-flip multi-pair unrolling (`AzcFlip` / `AsymFlip` / `Piv1`) on
  `P ⊆ S.halfPairs ∩ S.bothActivePairedVars` with `0` ejections from `R`
  (`Ψ(S₂, R ∪ B) + |K_all| + |B| ≤ Ψ(S, R) + 3 |P| + 5`).
* **Section C (`cheapSpanSpace`, `ker_projOn_erase_pair_eq_linear_comb`,
  `generalCreatePair_of_cheapSpan_psi_step`, `disjointSpanCreatePair_psi_step`,
  `oneEjectionCreatePair_psi_step`, `psiCleanReduced_emptyBank_pairedVars_nonempty`)**:
  exact `𝔽₂` quotient-coset ejection accounting for `createPair` across `swapParamAux`, yielding
  `0` ejections whenever the 2D impulse plane of `(vL, vR)` intersects `S.cheapSpanSpace R`
  trivially (in particular, in every `R = ∅` state, forcing `1 ≤ S.numPairs` in all
  `Ψ`-clean-reduced empty-bank states) and `≤ 1` ejection whenever not both pin impulses lie in
  `S.cheapSpanSpace R`.
* **Section D (`deleteShortEquation_alias_psi_step`, `fixUnpairedConst_cascade_psi_step`,
  `card_const_union_children_ge_two_mul_minimal`)**:
  2-term live-alias elimination (`ΔΨ ≤ 0` whenever not both pair coordinates lie in
  `S.cheapSpanSpace R`, eliminating all 2-term equations when `R = ∅` or `R ⊆ unpairedParams`),
  zero-ejection unpaired constant cascade (`ΔΨ ≤ 5 - |K_all|` outside `S.cheapSpanSpace R`), and
  Euler's fan-in-2 DAG constant-closure handshaking bound (`2 * M₀.card ≤ |K₀ ∪ gateChildren(K₀)|`).
* **Section E (`transitiveConstClosure_exists`, `exists_constClosure_ge_two_mul_minimal_add_pin`,
  `exists_half_selector_covering_second_matching`)**:
  automatic 2-pin transitive constant closure yielding
  `2 * M₀.card + (K_pin \ K_*).card ≤ |K_* ∪ K_pin ∪ gateChildren(K_*)|` for any dimension-`d`
  affine disperser (`d ≤ S.effDim`), together with the universal 2-matching bipartite half-selector
  vertex-cover theorem (`MatchCover_0`) on `(V, partner, adj)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

noncomputable instance instFactPrimeTwoDischarging : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Polarity-Normalized Zero-Ejection Pair Creation & Two-Unpaired Minimal Gates -/

/-- Polarity normalization of a nonlinear gate `g ∈ S.gateVars` (`anfQuad (S.gates g).op = 1`)
reading two distinct unpaired parameters `x, y ∈ S.unpairedParams`: at most two applications of
`complementUnpairedParam` (`ΔΨ = 0`, `ΔfullMeasure = 0`) yield `S_norm` preserving all structural
sets, pins, and degrees with `(S_norm.gates g).op a b = a * b + γ` for a fixed constant `γ`. -/
lemma complementUnpairedToPureAnd_exists {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {g x y : ℕ} (_hg : g ∈ S.gateVars)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some x) (hr : (S.gates g).right = some y)
    (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams) (hne : x ≠ y) :
    ∃ (S_norm : FairSemiCircuit n) (γ : ZMod 2),
      S_norm.ComputesOnPairs f ∧
      S_norm.CheapSpanIndep R ∧
      S_norm.psiPotential R = S.psiPotential R ∧
      S_norm.fullMeasure = S.fullMeasure ∧
      S_norm.params = S.params ∧
      S_norm.pairedVars = S.pairedVars ∧
      S_norm.partner = S.partner ∧
      S_norm.auxVars = S.auxVars ∧
      S_norm.eqRowSpace = S.eqRowSpace ∧
      S_norm.gateVars = S.gateVars ∧
      (∀ z, (S_norm.gates z).left = (S.gates z).left ∧
        (S_norm.gates z).right = (S.gates z).right) ∧
      S_norm.output.wire = S.output.wire ∧
      (∀ z, S_norm.gateChildren z = S.gateChildren z) ∧
      (∀ z, S_norm.gateOutDeg z = S.gateOutDeg z) ∧
      (∀ a b : ZMod 2, (S_norm.gates g).op a b = a * b + γ) := by
  let op₀ := (S.gates g).op
  let α := anfRight op₀
  let β := anfLeft op₀
  let γ := anfConst op₀ + anfLeft op₀ * anfRight op₀
  have hand : ∀ a b : ZMod 2, op₀ a b = (a + α) * (b + β) + γ := by
    rcases binaryOp_affine_or_andForm op₀ with ⟨hq0, _⟩ | ⟨_, hform⟩
    · rw [hquad] at hq0; exact absurd hq0 one_ne_zero
    · exact hform
  -- Step 1: normalize left shift `α` using `x`
  have hstep₁ :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.CheapSpanIndep R ∧
        S₁.psiPotential R = S.psiPotential R ∧
        S₁.fullMeasure = S.fullMeasure ∧
        S₁.params = S.params ∧
        S₁.pairedVars = S.pairedVars ∧
        S₁.partner = S.partner ∧
        S₁.auxVars = S.auxVars ∧
        S₁.eqRowSpace = S.eqRowSpace ∧
        S₁.gateVars = S.gateVars ∧
        (∀ z, (S₁.gates z).left = (S.gates z).left ∧
          (S₁.gates z).right = (S.gates z).right) ∧
        S₁.output.wire = S.output.wire ∧
        (∀ a b : ZMod 2, (S₁.gates g).op a b = a * (b + β) + γ) := by
    rcases zmod_two_eq_zero_or_one α with hα0 | hα1
    · refine ⟨S, hcomp, hspan, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, rfl, fun a b => ?_⟩
      change op₀ a b = a * (b + β) + γ
      rw [hand a b, hα0, add_zero]
    · rcases S.complementUnpairedParam_psi_eq R hcomp x hx with ⟨hc₁, hs₁, hp₁, hm₁⟩
      let S₁ := S.complementUnpairedParam x hx
      have hnr_x : (S.gates g).right ≠ some x := by
        rw [hr]; exact fun h => hne (Option.some.inj h).symm
      refine ⟨S₁, hc₁, hs₁ hspan, hp₁, hm₁, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, rfl, fun a b => ?_⟩
      dsimp [S₁, complementUnpairedParam]
      simp only [hl, hnr_x, ↓reduceIte]
      change op₀ (a + 1) b = a * (b + β) + γ
      rw [hand (a + 1) b, hα1]
      have h11 : (a + 1) + 1 = a := by
        calc
          (a + 1) + 1 = a + ((1 : ZMod 2) + 1) := by ring
          _ = a + 0 := by rw [zmod_two_add_self]
          _ = a := add_zero a
      rw [h11]
  rcases hstep₁ with
    ⟨S₁, hc₁, hs₁, hp₁, hm₁, hpar₁, hpv₁, hpart₁, haux₁, heq₁, hgv₁, hpins₁, hout₁, hop₁⟩
  have hy₁ : y ∈ S₁.unpairedParams := by
    unfold unpairedParams; rwa [hpar₁, hpv₁]
  -- Step 2: normalize right shift `β` using `y`
  have hstep₂ :
      ∃ S₂ : FairSemiCircuit n,
        S₂.ComputesOnPairs f ∧
        S₂.CheapSpanIndep R ∧
        S₂.psiPotential R = S₁.psiPotential R ∧
        S₂.fullMeasure = S₁.fullMeasure ∧
        S₂.params = S₁.params ∧
        S₂.pairedVars = S₁.pairedVars ∧
        S₂.partner = S₁.partner ∧
        S₂.auxVars = S₁.auxVars ∧
        S₂.eqRowSpace = S₁.eqRowSpace ∧
        S₂.gateVars = S₁.gateVars ∧
        (∀ z, (S₂.gates z).left = (S₁.gates z).left ∧
          (S₂.gates z).right = (S₁.gates z).right) ∧
        S₂.output.wire = S₁.output.wire ∧
        (∀ a b : ZMod 2, (S₂.gates g).op a b = a * b + γ) := by
    rcases zmod_two_eq_zero_or_one β with hβ0 | hβ1
    · refine ⟨S₁, hc₁, hs₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, rfl, fun a b => ?_⟩
      rw [hop₁ a b, hβ0, add_zero]
    · rcases S₁.complementUnpairedParam_psi_eq R hc₁ y hy₁ with ⟨hc₂, hs₂, hp₂, hm₂⟩
      let S₂ := S₁.complementUnpairedParam y hy₁
      have hl₁ : (S₁.gates g).left = some x := (hpins₁ g).1.trans hl
      have hr₁ : (S₁.gates g).right = some y := (hpins₁ g).2.trans hr
      have hnl_y : (S₁.gates g).left ≠ some y := by
        rw [hl₁]; exact fun h => hne (Option.some.inj h)
      refine ⟨S₂, hc₂, hs₂ hs₁, hp₂, hm₂, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ => ⟨rfl, rfl⟩, rfl, fun a b => ?_⟩
      dsimp [S₂, complementUnpairedParam]
      simp only [hnl_y, hr₁, ↓reduceIte]
      rw [hop₁ a (b + 1), hβ1]
      have h11 : (b + 1) + 1 = b := by
        calc
          (b + 1) + 1 = b + ((1 : ZMod 2) + 1) := by ring
          _ = b + 0 := by rw [zmod_two_add_self]
          _ = b := add_zero b
      rw [h11]
  rcases hstep₂ with
    ⟨S₂, hc₂, hs₂, hp₂, hm₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, hgv₂, hpins₂, hout₂, hop₂⟩
  have hpins_all : ∀ z, (S₂.gates z).left = (S.gates z).left ∧
      (S₂.gates z).right = (S.gates z).right := fun z =>
    ⟨(hpins₂ z).1.trans (hpins₁ z).1, (hpins₂ z).2.trans (hpins₁ z).2⟩
  have hgv_all : S₂.gateVars = S.gateVars := hgv₂.trans hgv₁
  have hout_all : S₂.output.wire = S.output.wire := hout₂.trans hout₁
  have hch_all : ∀ z, S₂.gateChildren z = S.gateChildren z := by
    intro z
    ext w
    simp only [gateChildren, Finset.mem_filter, hgv_all, (hpins_all w).1, (hpins_all w).2]
  have hdeg_all : ∀ z, S₂.gateOutDeg z = S.gateOutDeg z := by
    intro z
    unfold gateOutDeg
    simp only [hgv_all, (hpins_all _).1, (hpins_all _).2, hout_all]
  exact ⟨S₂, γ, hc₂, hs₂, hp₂.trans hp₁, hm₂.trans hm₁,
    hpar₂.trans hpar₁, hpv₂.trans hpv₁, hpart₂.trans hpart₁, haux₂.trans haux₁,
    heq₂.trans heq₁, hgv_all, hpins_all, hout_all, hch_all, hdeg_all, hop₂⟩

/-- **Zero-Ejection Pair-Creation & Two-Gate Cascade Step (`zeroEjectionCreatePair_psi_step`)**:
if `g ∈ S.gateVars` (`(S.gateChildren g).Nonempty`) is a nonlinear gate
(`anfQuad (S.gates g).op = 1`) reading two distinct unpaired parameters `x, y ∈ S.unpairedParams`,
`S.output.wire = some wOut` for some `wOut ∈ S.gateVars`, and at least one of `x, y` feeds no gate
other than `g` (`S.gateChildren x ⊆ {g} ∨ S.gateChildren y ⊆ {g}`, i.e.
`S.gateOutDeg x = 1 ∨ S.gateOutDeg y = 1`), then polarity-normalized `createPair x y` followed by
`deletePureAndConstGates_exists` (`K₀ = {g}`) eliminates `K_all = insert g (S.gateChildren g)`
(`|K_all| ≥ 2`), preserves `CheapSpanIndep R` with **zero** ejections, strictly decreases
`fullMeasure`, and obeys
`S₃.psiPotential R + ((insert g (S.gateChildren g)).card : ℤ) ≤ S.psiPotential R + 2`
(in particular `S₃.psiPotential R ≤ S.psiPotential R`). -/
theorem zeroEjectionCreatePair_psi_step {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {wOut g x y : ℕ} (hwOut : wOut ∈ S.gateVars) (hout : S.output.wire = some wOut)
    (hg : g ∈ S.gateVars) (hch_ne : (S.gateChildren g).Nonempty)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some x) (hr : (S.gates g).right = some y)
    (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams) (hne : x ≠ y)
    (hiso_one : S.gateChildren x ⊆ {g} ∨ S.gateChildren y ⊆ {g}) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep R ∧
      S₃.psiPotential R + ((insert g (S.gateChildren g)).card : ℤ) ≤ S.psiPotential R + 2 ∧
      S₃.psiPotential R ≤ S.psiPotential R ∧
      S₃.fullMeasure < S.fullMeasure := by
  classical
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hy_param : y ∈ S.params := (Finset.mem_sdiff.mp hy).1
  have hx_npv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hy_npv : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
  have hout_ne_x : S.output.wire ≠ some x := by
    rw [hout]
    intro h
    exact Finset.disjoint_left.mp S.disj_params_gates hx_param ((Option.some.inj h) ▸ hwOut)
  have hout_ne_y : S.output.wire ≠ some y := by
    rw [hout]
    intro h
    exact Finset.disjoint_left.mp S.disj_params_gates hy_param ((Option.some.inj h) ▸ hwOut)
  rcases S.complementUnpairedToPureAnd_exists R hcomp hspan hg hquad hl hr hx hy hne with
    ⟨S_norm, γ, hc_n, hs_n, hp_n, hm_n, hpar_n, hpv_n, hpart_n, haux_n, heq_n, hgv_n, hpins_n,
      hout_n, hch_n, hdeg_n, hop_n⟩
  have hx_n : x ∈ S_norm.unpairedParams := by unfold unpairedParams; rwa [hpar_n, hpv_n]
  have hy_n : y ∈ S_norm.unpairedParams := by unfold unpairedParams; rwa [hpar_n, hpv_n]
  have hg_n : g ∈ S_norm.gateVars := hgv_n ▸ hg
  have hl_n : (S_norm.gates g).left = some x := (hpins_n g).1.trans hl
  have hr_n : (S_norm.gates g).right = some y := (hpins_n g).2.trans hr
  have hx_deg_n : 1 ≤ S_norm.gateOutDeg x := by
    rw [hdeg_n x]
    by_contra h0
    have hd0 : S.gateOutDeg x = 0 := by omega
    have hmem : g ∈ S.gateChildren x := Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
    rw [((S.gateOutDeg_eq_zero_iff x).mp hd0).1] at hmem
    exact Finset.notMem_empty _ hmem
  have hy_deg_n : 1 ≤ S_norm.gateOutDeg y := by
    rw [hdeg_n y]
    by_contra h0
    have hd0 : S.gateOutDeg y = 0 := by omega
    have hmem : g ∈ S.gateChildren y := Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
    rw [((S.gateOutDeg_eq_zero_iff y).mp hd0).1] at hmem
    exact Finset.notMem_empty _ hmem
  let S_pair := S_norm.createPair x y hx_n hy_n hne
  have hspec_p := S_norm.createPair_spec hc_n x y hx_n hy_n hne
  have hnp_p : S_pair.numPairs = S_norm.numPairs + 1 := hspec_p.2.2.2.2.1
  have heff_p : S_pair.effDim + 1 = S_norm.effDim := hspec_p.2.2.2.2.2.1
  have hmeas_p : S_pair.fullMeasure < S_norm.fullMeasure := by
    unfold fullMeasure
    have hstep_eq : S_pair.stepMeasure = S_norm.stepMeasure := rfl
    omega
  have hu0_p : S_pair.u0Vars = S_norm.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff]
    have hbase : S_pair.baseVars = S_norm.baseVars := rfl
    have hdeg : S_pair.gateOutDeg z = S_norm.gateOutDeg z := rfl
    have hpv' : S_pair.pairedVars = insert x (insert y S_norm.pairedVars) := rfl
    rw [hbase, hdeg, hpv']
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨hzb, _, _, hz_np⟩, hzd⟩; exact ⟨⟨hzb, hz_np⟩, hzd⟩
    · rintro ⟨⟨hzb, hz_np⟩, hzd⟩
      have hzx : z ≠ x := fun h => by rw [h] at hzd; omega
      have hzy : z ≠ y := fun h => by rw [h] at hzd; omega
      exact ⟨⟨hzb, hzx, hzy, hz_np⟩, hzd⟩
  have hlive_p : S_pair.liveVars = S_norm.liveVars := by
    unfold liveVars
    have hbase : S_pair.baseVars = S_norm.baseVars := rfl
    rw [hbase, hu0_p]
  have helive_p : S_pair.eLive R = S_norm.eLive R := by
    unfold eLive quotLiveSpace
    have heq_p : S_pair.eqRowSpace = S_norm.eqRowSpace := rfl
    rw [heq_p, hlive_p]
  have hkfree_p : S_pair.kFree = S_norm.kFree := by
    unfold kFree rk0 rkOn
    have heq_p : S_pair.eqRowSpace = S_norm.eqRowSpace := rfl
    rw [hu0_p, heq_p]
  have hqhf_p : S_norm.qHomFree ≤ S_pair.qHomFree := by
    unfold qHomFree
    refine Finset.card_le_card ?_
    intro q hq
    unfold homFreeHalfPairs at hq ⊢
    classical
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, hq0⟩
    have hq_pv : q ∈ S_norm.pairedVars := (Finset.mem_filter.mp hq_hp).1
    have hqlt : q < S_norm.partner q := (Finset.mem_filter.mp hq_hp).2
    have hqx : q ≠ x := fun h => hx_npv (hpv_n ▸ (h ▸ hq_pv))
    have hqy : q ≠ y := fun h => hy_npv (hpv_n ▸ (h ▸ hq_pv))
    have hpart_q : S_pair.partner q = S_norm.partner q := by
      dsimp [S_pair, createPair]; simp [hqx, hqy]
    have hq_hp' : q ∈ S_pair.halfPairs := by
      refine Finset.mem_filter.mpr ⟨?_, hpart_q.symm ▸ hqlt⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq_pv)
    have hqls : S_pair.quotLiveSpace S_pair.u0Vars = S_norm.quotLiveSpace S_norm.u0Vars := by
      unfold quotLiveSpace
      have heq_p : S_pair.eqRowSpace = S_norm.eqRowSpace := rfl
      rw [heq_p, hu0_p, hlive_p]
    refine Finset.mem_filter.mpr ⟨hq_hp', hd1, hpart_q.symm ▸ hd2, ?_⟩
    rw [hpart_q, hqls]; exact hq0
  have hpsi_p : S_pair.psiPotential R ≤ S_norm.psiPotential R + 2 := by
    have hgv_p : S_pair.gateVars.card = S_norm.gateVars.card := rfl
    have hpart1 := S_norm.kFree_add_rAct_add_numPairs
    have hpart2 := S_pair.kFree_add_rAct_add_numPairs
    have hqb1 := S_norm.qHomFree_le_numPairs
    have hqb2 := S_pair.qHomFree_le_numPairs
    unfold psiPotential
    omega
  -- On `Z(P_pair)`, `u x * u y = 0`, so `g` evaluates identically to `γ`!
  have hg_const_p :
      ∀ g' ∈ ({g} : Finset ℕ), ∃ γ' : ZMod 2,
        ∀ u : ℕ → ZMod 2, S_pair.inPairZeroSet u → S_pair.evalVar u g' = γ' := by
    intro g' hg'
    rw [Finset.mem_singleton] at hg'
    subst hg'
    refine ⟨γ, fun u hu_pz => ?_⟩
    have hx_pv_p : x ∈ S_pair.pairedVars := Finset.mem_insert_self x _
    have hpart_x_p : S_pair.partner x = y := by dsimp [S_pair, createPair]; simp
    have hmul0 : u x * u y = 0 := by
      have h0 := hu_pz x hx_pv_p
      rwa [hpart_x_p] at h0
    have hg_p : g' ∈ S_pair.gateVars := hg_n
    rw [S_pair.evalVar_gate u hg_p]
    have hl_p : (S_pair.gates g').left = some x := hl_n
    have hr_p : (S_pair.gates g').right = some y := hr_n
    have hx_par_p : x ∈ S_pair.params := hpar_n ▸ hx_param
    have hy_par_p : y ∈ S_pair.params := hpar_n ▸ hy_param
    rw [hl_p, hr_p]
    dsimp [evalOpt]
    rw [S_pair.evalVar_param u hx_par_p, S_pair.evalVar_param u hy_par_p]
    change (S_norm.gates g').op (u x) (u y) = γ
    rw [hop_n (u x) (u y), hmul0, zero_add]
  rcases S_pair.deletePureAndConstGates_exists hspec_p.1 {g} ∅
      (Finset.singleton_subset_iff.mpr hg_n) hg_const_p (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃, _, hcard₃, hdeg0₃, hiso₃, hmeas_le₃, _⟩
  have hKall_eq :
      ({g} ∪ ∅ ∪ ({g} : Finset ℕ).biUnion S_pair.gateChildren) =
        insert g (S.gateChildren g) := by
    have hch_p : S_pair.gateChildren g = S.gateChildren g := hch_n g
    ext z
    simp [hch_p]
  rw [hKall_eq] at hcard₃
  have hg_not_ch : g ∉ S.gateChildren g := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hlr⟩
    rcases hlr with hlg | hrg
    · exact Nat.lt_irrefl _ ((S.gate_left_valid g hg g hlg).2 hg)
    · exact Nat.lt_irrefl _ ((S.gate_right_valid g hg g hrg).2 hg)
  have hcard_ins : (insert g (S.gateChildren g)).card = (S.gateChildren g).card + 1 :=
    Finset.card_insert_of_notMem hg_not_ch
  have hch_pos : 1 ≤ (S.gateChildren g).card := Finset.card_pos.mpr hch_ne
  have hKall_ge2 : 2 ≤ (insert g (S.gateChildren g)).card := by omega
  -- Zero-degree preservation master bound from `S_pair` to `S₃` at `R`:
  have hR_u0_p : R ⊆ S_pair.u0Vars := hu0_p.symm ▸ hs_n.1
  rcases S_pair.psiPotential_sub_gates_le_of_same_base_sub_eqRow S₃ R
      hpar₃ hpv₃ (fun p _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃ with
    ⟨hu0_sub₃, _, _, _, _, _, hpsi_diff₃⟩
  -- Prove `S₃.gateOutDeg x = 0 ∨ S₃.gateOutDeg y = 0` from `hiso_one` and `hiso₃`:
  have hdeg0_xy : S₃.gateOutDeg x = 0 ∨ S₃.gateOutDeg y = 0 := by
    rcases hiso_one with hx_sub | hy_sub
    · left
      apply hiso₃ x (Finset.mem_union_left _ (hpar_n ▸ hx_param))
        (fun h => hout_ne_x (hout_n.symm.trans h))
      have hch_px : S_pair.gateChildren x = S.gateChildren x := hch_n x
      rwa [hch_px]
    · right
      apply hiso₃ y (Finset.mem_union_left _ (hpar_n ▸ hy_param))
        (fun h => hout_ne_y (hout_n.symm.trans h))
      have hch_py : S_pair.gateChildren y = S.gateChildren y := hch_n y
      rwa [hch_py]
  -- Consequently `{x, y}` is NOT in `S₃.bothActivePairedVars`, so `S_norm.cheapCoords ⊆ S₃.cheapCoords`:
  have hcheap_sub₃ : S_norm.cheapCoords ⊆ S₃.cheapCoords := by
    have hba_sub : S₃.bothActivePairedVars ⊆ S_norm.bothActivePairedVars := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_pv₃, hdz₁, hdpz₁⟩
      rw [hpv₃] at hz_pv₃
      have hpart_x₃ : S₃.partner x = y := by
        rw [hpart₃]; dsimp [S_pair, createPair]; simp
      have hpart_y₃ : S₃.partner y = x := by
        rw [hpart₃]; dsimp [S_pair, createPair]; simp [hne.symm]
      rcases Finset.mem_insert.mp hz_pv₃ with rfl | hzy
      · rw [hpart_x₃] at hdpz₁; rcases hdeg0_xy with h0 | h0 <;> omega
      · rcases Finset.mem_insert.mp hzy with rfl | hz_pv_n
        · rw [hpart_y₃] at hdpz₁; rcases hdeg0_xy with h0 | h0 <;> omega
        · have hzx : z ≠ x := fun h => hx_npv (hpv_n ▸ (h ▸ hz_pv_n))
          have hzy' : z ≠ y := fun h => hy_npv (hpv_n ▸ (h ▸ hz_pv_n))
          have hpart_z₃ : S₃.partner z = S_norm.partner z := by
            rw [hpart₃]; dsimp [S_pair, createPair]; simp [hzx, hzy']
          rw [hpart_z₃] at hdpz₁
          have hz_base_p : z ∈ S_pair.baseVars :=
            Finset.mem_union_left _ (S_norm.paired_sub hz_pv_n)
          have hpz_base_p : S_norm.partner z ∈ S_pair.baseVars :=
            Finset.mem_union_left _ (S_norm.paired_sub (S_norm.partner_mem z hz_pv_n))
          have hdz_n : 1 ≤ S_norm.gateOutDeg z := by
            by_contra h0
            have hd0 : S_pair.gateOutDeg z = 0 := by change S_norm.gateOutDeg z = 0; omega
            have hd0₃ := hdeg0₃ z hz_base_p hd0
            omega
          have hdpz_n : 1 ≤ S_norm.gateOutDeg (S_norm.partner z) := by
            by_contra h0
            have hd0 : S_pair.gateOutDeg (S_norm.partner z) = 0 := by
              change S_norm.gateOutDeg (S_norm.partner z) = 0; omega
            have hd0₃ := hdeg0₃ (S_norm.partner z) hpz_base_p hd0
            omega
          exact Finset.mem_filter.mpr ⟨hz_pv_n, hdz_n, hdpz_n⟩
    intro c hc
    rcases Finset.mem_sdiff.mp hc with ⟨hc_par, hc_nba⟩
    refine Finset.mem_sdiff.mpr ⟨?_, fun hba => hc_nba (hba_sub hba)⟩
    rw [hpar₃]; exact hc_par
  have hspan₃ : S₃.CheapSpanIndep R := by
    refine ⟨Finset.Subset.trans hR_u0_p hu0_sub₃, ?_⟩
    have himp_R :
        (fun w : R => projOn S_norm.cheapCoords (S₃.wireImpulse w.1)) =
        (fun w : R => projOn S_norm.cheapCoords (S_norm.wireImpulse w.1)) := by
      ext w c
      have hw_base_p : w.1 ∈ S_pair.baseVars := S_pair.u0Vars_subset_baseVars (hR_u0_p w.2)
      have hw_imp_p : S_pair.wireImpulse w.1 = S_norm.wireImpulse w.1 :=
        wireImpulse_eq_of_eqRowSpace_mono S_norm S_pair rfl (Finset.Subset.refl _)
          (fun _ h1 h2 => (h2 h1).elim) le_rfl w.1 hw_base_p
      rw [himp₃ w.1 hw_base_p, hw_imp_p]
    have hli_n : LinearIndependent (ZMod 2)
        (fun w : R => projOn S_norm.cheapCoords (S₃.wireImpulse w.1)) := by
      rw [himp_R]; exact hs_n.2
    exact linearIndependent_projOn_mono hcheap_sub₃ hli_n
  have hpsi_bound :
      S₃.psiPotential R + ((insert g (S.gateChildren g)).card : ℤ) ≤ S.psiPotential R + 2 := by
    have hgv_p : S_pair.gateVars = S_norm.gateVars := rfl
    rw [← hp_n]
    omega
  refine ⟨S₃, hc₃, hspan₃, hpsi_bound, by omega, ?_⟩
  exact hm_n ▸ lt_of_le_of_lt hmeas_le₃ hmeas_p

/-- **`2 × 2` `𝔽₂` Parameter-Auxiliary Pin Exchange (`twoUnpairedIndep_swapToPins_exists`)**:
if `vL, vR ∈ S.baseVars` (`vL ≠ vR`) have `𝔽₂`-linearly independent `unpairedParams`-impulses
(`projOn S.unpairedParams (S.wireImpulse vL) ≠ 0`,
`projOn S.unpairedParams (S.wireImpulse vR) ≠ 0`, and
`projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR)`), then at
most two applications of `swapParamAux` (`ΔΨ = 0`, `ΔfullMeasure = 0`) yield `(S₂, R)` preserving
`gateVars`, `gates`, `output`, `gateChildren`, and `gateOutDeg` identically while placing both
`vL ∈ S₂.unpairedParams` and `vR ∈ S₂.unpairedParams`. -/
theorem twoUnpairedIndep_swapToPins_exists {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {vL vR : ℕ} (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) (hne : vL ≠ vR)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR)) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep R ∧
      S₂.psiPotential R = S.psiPotential R ∧
      S₂.fullMeasure = S.fullMeasure ∧
      S₂.gateVars = S.gateVars ∧
      S₂.gates = S.gates ∧
      S₂.output = S.output ∧
      S₂.baseVars = S.baseVars ∧
      S₂.params ⊆ insert vL (insert vR S.params) ∧
      S₂.pairedVars = S.pairedVars ∧
      S₂.partner = S.partner ∧
      S₂.bothActivePairedVars = S.bothActivePairedVars ∧
      S₂.eqRowSpace = S.eqRowSpace ∧
      S₂.u0Vars = S.u0Vars ∧
      vL ∈ S₂.unpairedParams ∧
      vR ∈ S₂.unpairedParams := by
  -- Step 1: ensure `vL ∈ S₁.unpairedParams`, while `S₁.wireImpulse vR` retains an unpaired
  -- support coordinate `y ∈ S₁.unpairedParams` with `y ≠ vL`.
  have hstep₁ :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.CheapSpanIndep R ∧
        S₁.psiPotential R = S.psiPotential R ∧
        S₁.fullMeasure = S.fullMeasure ∧
        S₁.gateVars = S.gateVars ∧
        S₁.gates = S.gates ∧
        S₁.output = S.output ∧
        S₁.baseVars = S.baseVars ∧
        S₁.params ⊆ insert vL S.params ∧
        S₁.pairedVars = S.pairedVars ∧
        S₁.partner = S.partner ∧
        S₁.bothActivePairedVars = S.bothActivePairedVars ∧
        S₁.eqRowSpace = S.eqRowSpace ∧
        S₁.u0Vars = S.u0Vars ∧
        vL ∈ S₁.unpairedParams ∧
        vR ∈ S₁.baseVars ∧
        ∃ y ∈ S₁.unpairedParams, y ≠ vL ∧ S₁.wireImpulse vR y = 1 := by
    have hex_x : ∃ x ∈ S.unpairedParams, S.wireImpulse vL x = 1 := by
      by_contra hno
      push Not at hno
      apply hL_ne0
      ext z
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hzu : z ∈ S.unpairedParams
      · simp only [hzu, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (S.wireImpulse vL z) with h0 | h1
        · exact h0
        · exact (hno z hzu h1).elim
      · simp [hzu]
    rcases hex_x with ⟨x, hx_unp, hLx1⟩
    rcases Finset.mem_union.mp hvL with hvL_par | hvL_aux
    · have hvL_eq_x : vL = x := by
        have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
        rw [S.wireImpulse_apply] at hLx1
        simp only [hx_par, hvL_par, ↓reduceIte] at hLx1
        by_contra hneq
        simp [Ne.symm hneq] at hLx1
      subst hvL_eq_x
      have hex_y : ∃ y ∈ S.unpairedParams, y ≠ vL ∧ S.wireImpulse vR y = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ y ∈ S.unpairedParams, y ≠ vL → S.wireImpulse vR y = 0 := by
          intro y hy hne_y
          rcases zmod_two_eq_zero_or_one (S.wireImpulse vR y) with h0 | h1
          · exact h0
          · exact (hno y hy hne_y h1).elim
        rcases zmod_two_eq_zero_or_one (S.wireImpulse vR vL) with hRvL0 | hRvL1
        · apply hR_ne0
          ext z
          rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hzu : z ∈ S.unpairedParams
          · by_cases hzvL : z = vL
            · subst hzvL; simp [hzu, hRvL0]
            · simp [hzu, hall0 z hzu hzvL]
          · simp [hzu]
        · apply hLR_ne
          ext z
          rw [projOn_apply, projOn_apply]
          by_cases hzu : z ∈ S.unpairedParams
          · simp only [hzu, ↓reduceIte]
            by_cases hzvL : z = vL
            · subst hzvL; rw [hLx1, hRvL1]
            · rw [hall0 z hzu hzvL, S.wireImpulse_apply]
              simp [(Finset.mem_sdiff.mp hzu).1, hvL_par, hzvL]
          · simp [hzu]
      exact ⟨S, hcomp, hspan, rfl, rfl, rfl, rfl, rfl, rfl, Finset.subset_insert _ _,
        rfl, rfl, rfl, rfl, rfl, hx_unp, hvR, hex_y⟩
    · have hvL_not_par : vL ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hvL_aux
      have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      have hdep_x : S.homImpulse x vL = 1 := by
        rw [S.wireImpulse_apply] at hLx1
        simpa [hx_par, hvL_not_par, hvL_aux] using hLx1
      rcases S.swapParamAux_psi_eq R hcomp x vL hx_unp hvL_aux hdep_x with
        ⟨hc₁, hs₁, hp₁, hm₁⟩
      let S₁ := S.swapParamAux x vL hx_unp hvL_aux hdep_x
      have hvL_unp₁ : vL ∈ S₁.unpairedParams := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self vL _, ?_⟩
        intro hpv
        exact hvL_not_par (S.paired_sub hpv)
      have hb_eq₁ : S₁.baseVars = S.baseVars := by
        ext z
        simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx; simp [hx_par]
        · by_cases hzv : z = vL
          · subst hzv; simp [hvL_aux]
          · simp [hzx, hzv]
      have hvR_base₁ : vR ∈ S₁.baseVars := hb_eq₁.symm ▸ hvR
      have hex_y₁ : ∃ y ∈ S₁.unpairedParams, y ≠ vL ∧ S₁.wireImpulse vR y = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ y ∈ S₁.unpairedParams, y ≠ vL → S₁.wireImpulse vR y = 0 := by
          intro y hy hne_y
          rcases zmod_two_eq_zero_or_one (S₁.wireImpulse vR y) with h0 | h1
          · exact h0
          · exact (hno y hy hne_y h1).elim
        have heq_eq : S₁.eqRowSpace = S.eqRowSpace := rfl
        have hrow_R₁ : Finsupp.single vR 1 + S₁.wireImpulse vR ∈ S.eqRowSpace :=
          heq_eq ▸ S₁.single_add_wireImpulse_mem_eqRowSpace hvR_base₁
        have hrow_R₀ : Finsupp.single vR 1 + S.wireImpulse vR ∈ S.eqRowSpace :=
          S.single_add_wireImpulse_mem_eqRowSpace hvR
        have hdiff_R : S₁.wireImpulse vR + S.wireImpulse vR ∈ S.eqRowSpace := by
          have hsum := Submodule.add_mem S.eqRowSpace hrow_R₁ hrow_R₀
          have hcancel :
              (Finsupp.single vR (1 : ZMod 2) + S₁.wireImpulse vR) +
                (Finsupp.single vR 1 + S.wireImpulse vR) =
              S₁.wireImpulse vR + S.wireImpulse vR := by
            ext z
            simp only [Finsupp.coe_add, Pi.add_apply]
            have h2 : Finsupp.single vR (1 : ZMod 2) z + Finsupp.single vR 1 z = 0 :=
              zmod_two_add_self _
            calc
              (Finsupp.single vR (1 : ZMod 2) z + S₁.wireImpulse vR z) +
                  (Finsupp.single vR 1 z + S.wireImpulse vR z)
                  = (Finsupp.single vR 1 z + Finsupp.single vR 1 z) +
                      (S₁.wireImpulse vR z + S.wireImpulse vR z) := by ring
              _ = S₁.wireImpulse vR z + S.wireImpulse vR z := by rw [h2, zero_add]
          rwa [hcancel] at hsum
        rcases zmod_two_eq_zero_or_one (S₁.wireImpulse vR vL) with hRvL0 | hRvL1
        · -- `S₁.wireImpulse vR + S.wireImpulse vR` vanishes on ALL of `S.auxVars`!
          have hzero_diff : S₁.wireImpulse vR + S.wireImpulse vR = 0 := by
            apply S.eq_zero_of_mem_eqRowSpace_of_aux_zero hdiff_R
            intro w hw_aux
            have hw_np : w ∉ S.params := fun hp =>
              Finset.disjoint_left.mp S.disj_params_aux hp hw_aux
            have hw0 : S.wireImpulse vR w = 0 := by
              rw [S.wireImpulse_apply]; simp [hw_np]
            have hw1 : S₁.wireImpulse vR w = 0 := by
              by_cases hwvL : w = vL
              · subst hwvL; exact hRvL0
              · have hw_np₁ : w ∉ S₁.params := by
                  dsimp [S₁, swapParamAux]
                  simp [hwvL, hw_np]
                rw [S₁.wireImpulse_apply]; simp [hw_np₁]
            simp [hw1, hw0]
          have himp_same : S.wireImpulse vR = S₁.wireImpulse vR := by
            ext z
            have hz0 : (S₁.wireImpulse vR + S.wireImpulse vR) z = 0 := by
              rw [hzero_diff]; rfl
            simp only [Finsupp.coe_add, Pi.add_apply] at hz0
            calc
              S.wireImpulse vR z
                  = (S₁.wireImpulse vR z + S₁.wireImpulse vR z) + S.wireImpulse vR z := by
                      rw [zmod_two_add_self, zero_add]
              _ = S₁.wireImpulse vR z + (S₁.wireImpulse vR z + S.wireImpulse vR z) := by ring
              _ = S₁.wireImpulse vR z := by rw [hz0, add_zero]
          apply hR_ne0
          ext z
          rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hzu : z ∈ S.unpairedParams
          · simp only [hzu, ↓reduceIte, himp_same]
            by_cases hzx : z = x
            · subst hzx
              have hx_np₁ : z ∉ S₁.params := by
                dsimp [S₁, swapParamAux]
                have hxvL : z ≠ vL := fun h => hvL_not_par (h ▸ hx_par)
                simp [hxvL]
              rw [S₁.wireImpulse_apply]; simp [hx_np₁]
            · have hz_unp₁ : z ∈ S₁.unpairedParams := by
                rcases Finset.mem_sdiff.mp hzu with ⟨hzp, hz_npv⟩
                exact Finset.mem_sdiff.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzp⟩), hz_npv⟩
              have hzvL : z ≠ vL := fun h => hvL_not_par (h ▸ (Finset.mem_sdiff.mp hzu).1)
              exact hall0 z hz_unp₁ hzvL
          · simp [hzu]
        · -- `S₁.wireImpulse vR + (e_{vL} + S.wireImpulse vL) + S.wireImpulse vR` vanishes on `S.auxVars`!
          have hrow_L₀ : Finsupp.single vL 1 + S.wireImpulse vL ∈ S.eqRowSpace :=
            S.single_add_wireImpulse_mem_eqRowSpace hvL
          have hcomb := Submodule.add_mem S.eqRowSpace hdiff_R hrow_L₀
          have hzero_comb :
              (S₁.wireImpulse vR + S.wireImpulse vR) + (Finsupp.single vL 1 + S.wireImpulse vL) =
                0 := by
            apply S.eq_zero_of_mem_eqRowSpace_of_aux_zero hcomb
            intro w hw_aux
            have hw_np : w ∉ S.params := fun hp =>
              Finset.disjoint_left.mp S.disj_params_aux hp hw_aux
            have hwR0 : S.wireImpulse vR w = 0 := by rw [S.wireImpulse_apply]; simp [hw_np]
            have hwL0 : S.wireImpulse vL w = 0 := by rw [S.wireImpulse_apply]; simp [hw_np]
            simp only [Finsupp.coe_add, Pi.add_apply, hwR0, hwL0, add_zero]
            by_cases hwvL : w = vL
            · subst hwvL
              rw [hRvL1, Finsupp.single_eq_same, zmod_two_add_self]
            · have hw_np₁ : w ∉ S₁.params := by
                dsimp [S₁, swapParamAux]; simp [hwvL, hw_np]
              have hw1 : S₁.wireImpulse vR w = 0 := by
                rw [S₁.wireImpulse_apply]; simp [hw_np₁]
              rw [hw1, Finsupp.single_eq_of_ne hwvL, add_zero]
          apply hLR_ne
          ext z
          rw [projOn_apply, projOn_apply]
          by_cases hzu : z ∈ S.unpairedParams
          · simp only [hzu, ↓reduceIte]
            have hzvL : z ≠ vL := fun h => hvL_not_par (h ▸ (Finset.mem_sdiff.mp hzu).1)
            have hz_val :
                ((S₁.wireImpulse vR + S.wireImpulse vR +
                  (Finsupp.single vL (1 : ZMod 2) + S.wireImpulse vL)) : ℕ →₀ ZMod 2) z = 0 := by
              rw [hzero_comb]; rfl
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hzvL,
              zero_add] at hz_val
            have hz1_0 : S₁.wireImpulse vR z = 0 := by
              by_cases hzx : z = x
              · subst hzx
                have hx_np₁ : z ∉ S₁.params := by
                  dsimp [S₁, swapParamAux]; simp [hzvL]
                rw [S₁.wireImpulse_apply]; simp [hx_np₁]
              · have hz_unp₁ : z ∈ S₁.unpairedParams := by
                  rcases Finset.mem_sdiff.mp hzu with ⟨hzp, hz_npv⟩
                  exact Finset.mem_sdiff.mpr
                    ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzp⟩), hz_npv⟩
                exact hall0 z hz_unp₁ hzvL
            rw [hz1_0, zero_add] at hz_val
            calc
              S.wireImpulse vL z
                  = (S.wireImpulse vR z + S.wireImpulse vR z) + S.wireImpulse vL z := by
                      rw [zmod_two_add_self, zero_add]
              _ = S.wireImpulse vR z + (S.wireImpulse vR z + S.wireImpulse vL z) := by ring
              _ = S.wireImpulse vR z := by rw [hz_val, add_zero]
          · simp [hzu]
      exact ⟨S₁, hc₁, hs₁ hspan, hp₁, hm₁, rfl, rfl, rfl, hb_eq₁,
        Finset.insert_subset_insert vL (Finset.erase_subset x S.params),
        rfl, rfl, rfl, rfl, (S.u0Vars_swapParamAux x vL hx_unp hvL_aux hdep_x).1,
        hvL_unp₁, hvR_base₁, hex_y₁⟩
  rcases hstep₁ with
    ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hb₁, hpar_sub₁, hpv₁, hpart₁, hba₁, heq₁,
      hu0₁, hvL_unp₁, hvR_base₁, y, hy_unp₁, hyvL, hyR1⟩
  -- Step 2: ensure `vR ∈ S₂.unpairedParams` without displacing `vL ∈ S₁.unpairedParams`.
  rcases Finset.mem_union.mp hvR_base₁ with hvR_par₁ | hvR_aux₁
  · have hvR_eq_y : vR = y := by
      have hy_par₁ : y ∈ S₁.params := (Finset.mem_sdiff.mp hy_unp₁).1
      rw [S₁.wireImpulse_apply] at hyR1
      simp only [hy_par₁, hvR_par₁, ↓reduceIte] at hyR1
      by_contra hneq
      simp [Ne.symm hneq] at hyR1
    subst hvR_eq_y
    have hpar_sub₂ : S₁.params ⊆ insert vL (insert vR S.params) := by
      intro z hz
      rcases Finset.mem_insert.mp (hpar_sub₁ hz) with rfl | hzs
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzs)
    exact ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hb₁, hpar_sub₂,
      hpv₁, hpart₁, hba₁, heq₁, hu0₁, hvL_unp₁, hy_unp₁⟩
  · have hvR_not_par₁ : vR ∉ S₁.params := fun hp =>
      Finset.disjoint_left.mp S₁.disj_params_aux hp hvR_aux₁
    have hy_par₁ : y ∈ S₁.params := (Finset.mem_sdiff.mp hy_unp₁).1
    have hdep_y : S₁.homImpulse y vR = 1 := by
      rw [S₁.wireImpulse_apply] at hyR1
      simpa [hy_par₁, hvR_not_par₁, hvR_aux₁] using hyR1
    rcases S₁.swapParamAux_psi_eq R hc₁ y vR hy_unp₁ hvR_aux₁ hdep_y with
      ⟨hc₂, hs₂, hp₂, hm₂⟩
    let S₂ := S₁.swapParamAux y vR hy_unp₁ hvR_aux₁ hdep_y
    have hvL_unp₂ : vL ∈ S₂.unpairedParams := by
      rcases Finset.mem_sdiff.mp hvL_unp₁ with ⟨hvL_p₁, hvL_npv₁⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyvL.symm, hvL_p₁⟩), hvL_npv₁⟩
    have hvR_unp₂ : vR ∈ S₂.unpairedParams :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self vR _,
        fun hpv => hvR_not_par₁ (S₁.paired_sub hpv)⟩
    have hb₂ : S₂.baseVars = S.baseVars := by
      rw [← hb₁]
      ext z
      simp only [S₂, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hzy : z = y
      · subst hzy; simp [hy_par₁]
      · by_cases hzv : z = vR
        · subst hzv; simp [hvR_aux₁]
        · simp [hzy, hzv]
    have hpar_sub₂ : S₂.params ⊆ insert vL (insert vR S.params) := by
      intro z hz
      dsimp [S₂, swapParamAux] at hz
      rcases Finset.mem_insert.mp hz with rfl | hz_er
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rcases Finset.mem_insert.mp (hpar_sub₁ (Finset.erase_subset y _ hz_er)) with rfl | hzs
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzs)
    have hba₂ : S₂.bothActivePairedVars = S.bothActivePairedVars := by
      change S₁.bothActivePairedVars = S.bothActivePairedVars
      exact hba₁
    have hu0₂ : S₂.u0Vars = S.u0Vars :=
      (S₁.u0Vars_swapParamAux y vR hy_unp₁ hvR_aux₁ hdep_y).1.trans hu0₁
    exact ⟨S₂, hc₂, hs₂ hs₁, hp₂.trans hp₁, hm₂.trans hm₁,
      hgv₁, hgates₁, hout₁, hb₂, hpar_sub₂, hpv₁, hpart₁, hba₂, heq₁, hu0₂,
      hvL_unp₂, hvR_unp₂⟩

/-- **Degree Lower Bound on Two-Unpaired Minimal Gates in `Ψ`-Clean-Reduced States**:
in any `Ψ`-clean-reduced state `(S, R)` (`d + 1 ≤ S.effDim`), if a minimal gate `g ∈ S.gateVars`
(`(S.gates g).left = some vL`, `(S.gates g).right = some vR`, `vL, vR ∈ S.baseVars`) has
`𝔽₂`-linearly independent `unpairedParams`-impulses on `vL` and `vR`, then neither `vL` nor `vR`
feeds only `g`: `2 ≤ (S.gateChildren vL).card` and `2 ≤ (S.gateChildren vR).card`
(hence `2 ≤ S.gateOutDeg vL` and `2 ≤ S.gateOutDeg vR`). -/
theorem psiCleanReduced_two_unpaired_minimal_gate_deg_ge_two {n d : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsPsiCleanReduced R f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR)) :
    2 ≤ (S.gateChildren vL).card ∧ 2 ≤ (S.gateChildren vR).card := by
  rcases S.psiCleanReduced_minimal_gate_exists R hdisp hcomp hspan heff hred with
    ⟨_, wOut, _, _, _, hwOut, hout, _⟩
  have hne : vL ≠ vR := fun h =>
    S.psiCleanReduced_base_inputs_wireImpulse_ne R hcomp hspan hred hg hl hr hvL hvR (h ▸ rfl)
  have hquad : anfQuad (S.gates g).op = 1 :=
    S.psiCleanReduced_no_minimal_affine R hcomp hspan hred hg
      (fun v hv => by rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL)
      (fun v hv => by rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR)
  have hg_ne_out : S.output.wire ≠ some g := by
    intro hout_g
    rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
      ⟨wOut', _, hout', hnonmin⟩
    have hgw : wOut' = g := Option.some.inj (hout'.symm.trans hout_g)
    subst hgw
    apply hnonmin
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL
    · rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR
  have hch_g : (S.gateChildren g).Nonempty :=
    S.psiCleanReduced_no_dead_gate R hcomp hspan hred hg hg_ne_out
  rcases S.twoUnpairedIndep_swapToPins_exists R hcomp hspan hvL hvR hne hL_ne0 hR_ne0 hLR_ne with
    ⟨S₂, hc₂, hs₂, hp₂, hm₂, hgv₂, hgates₂, hout₂, _, _, _, _, _, _, _, hvL₂, hvR₂⟩
  have hch_eq : ∀ z, S₂.gateChildren z = S.gateChildren z := by
    intro z
    ext w
    simp [gateChildren, hgv₂, hgates₂]
  have hnot_sub : ¬ (S.gateChildren vL ⊆ {g} ∨ S.gateChildren vR ⊆ {g}) := by
    intro hsub
    have hsub₂ : S₂.gateChildren vL ⊆ {g} ∨ S₂.gateChildren vR ⊆ {g} := by
      rwa [hch_eq vL, hch_eq vR]
    rcases S₂.zeroEjectionCreatePair_psi_step R hc₂ hs₂
        (hgv₂ ▸ hwOut) (hout₂ ▸ hout) (hgv₂ ▸ hg) ((hch_eq g).symm ▸ hch_g)
        (hgates₂ ▸ hquad) (hgates₂ ▸ hl) (hgates₂ ▸ hr) hvL₂ hvR₂ hne hsub₂ with
      ⟨S₃, hc₃, hs₃, _, hpsi₃, hmeas₃⟩
    exact hred ⟨S₃, R, hc₃, hs₃, hp₂ ▸ hpsi₃, hm₂ ▸ hmeas₃⟩
  have hg_in_L : g ∈ S.gateChildren vL := Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
  have hg_in_R : g ∈ S.gateChildren vR := Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
  have hge2 : ∀ v : ℕ, g ∈ S.gateChildren v → ¬ S.gateChildren v ⊆ {g} →
      2 ≤ (S.gateChildren v).card := by
    intro v hgin hnsub
    rcases Finset.not_subset.mp hnsub with ⟨g', hg'_in, hg'_ne⟩
    rw [Finset.mem_singleton] at hg'_ne
    have hpair_sub : ({g, g'} : Finset ℕ) ⊆ S.gateChildren v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hgin
      · rw [Finset.mem_singleton.mp hz']; exact hg'_in
    have h2 : ({g, g'} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm hg'_ne)
    exact h2 ▸ Finset.card_le_card hpair_sub
  exact ⟨hge2 vL hg_in_L (fun h => hnot_sub (Or.inl h)),
    hge2 vR hg_in_R (fun h => hnot_sub (Or.inr h))⟩

/-! ## Section B: One-Hot Parity-Flip Multi-Pair Unroll -/

/-- **One-Hot Parity-Flip Multi-Pair Unroll + Two-Phase Cascade + Batch Born-`U₀` Credit
(`bothActiveFlipUnroll_cascade_psi_step`)**:
given `S_mid` produced by `bothActiveFinsetUnroll_exists` on
`P ⊆ S.halfPairs ∩ S.bothActivePairedVars` and a designated pair `qStar ∈ P` whose surviving
partner `rStar := S.survVar mode qStar` satisfies `1 ≤ S_mid.gateOutDeg rStar`, fixing
`rStar := cFlip` (`S_flip := S_mid.fixUnpairedConst rStar hrStar cFlip`) causes **zero** ejections
from `R` (since `rStar ∉ S.cheapCoords`), and deleting
`K_all := K₀ ∪ K_pin ∪ K₀.biUnion S_flip.gateChildren` while cashing all gate-isolated surviving
partners `B := (P.erase qStar).image (S.survVar mode) ∩ S₂.u0Vars` yields `S₂.CheapSpanIndep (R ∪ B)`,
`S₂.fullMeasure < S.fullMeasure`, and
`S₂.psiPotential (R ∪ B) + |K_all| + |B| ≤ S.psiPotential R + 3 * |P| + 5`. -/
theorem bothActiveFlipUnroll_cascade_psi_step {n : ℕ}
    (S S_mid : FairSemiCircuit n) (R P : Finset ℕ) (mode : ℕ → PairUnrollMode)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hspan : S.CheapSpanIndep R)
    (hP : P ⊆ S.halfPairs ∩ S.bothActivePairedVars)
    {qStar : ℕ} (hqStar : qStar ∈ P) (cFlip : ZMod 2)
    (hcomp_m : S_mid.ComputesOnPairs f)
    (haux_m : S_mid.auxVars = S.auxVars)
    (hpv_m : S_mid.pairedVars =
      S.pairedVars \ (P.image (S.elimVar mode) ∪ P.image (S.survVar mode)))
    (hpart_m : S_mid.partner = S.partner)
    (hu0_m : S_mid.u0Vars = S.u0Vars)
    (hcheap_m : S.cheapCoords ⊆ S_mid.cheapCoords)
    (hprojR_m : ∀ w ∈ R,
      projOn S.cheapCoords (S_mid.wireImpulse w) = projOn S.cheapCoords (S.wireImpulse w))
    (hunp_m : P.image (S.survVar mode) ⊆ S_mid.unpairedParams)
    (hdisj_c_m : Disjoint (P.image (S.survVar mode)) S.cheapCoords)
    (hpsi_m : S_mid.psiPotential R ≤ S.psiPotential R + 3 * (P.card : ℤ))
    (hmeas_le_m : S_mid.fullMeasure ≤ S.fullMeasure)
    (hrStar_deg : 1 ≤ S_mid.gateOutDeg (S.survVar mode qStar)) :
    let rStar := S.survVar mode qStar
    have hrStar_unp : rStar ∈ S_mid.unpairedParams := hunp_m (Finset.mem_image_of_mem _ hqStar)
    let S_flip := S_mid.fixUnpairedConst rStar hrStar_unp cFlip
    ∀ (K₀ K_pin : Finset ℕ),
      K₀ ⊆ S_flip.gateVars →
      (∀ g ∈ K₀, ∃ γ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S_flip.inPairZeroSet u → S_flip.evalVar u g = γ) →
      K_pin ⊆ S_flip.gateVars →
      (∀ g ∈ K_pin, (S_flip.gates g).left = none ∨ (S_flip.gates g).right = none) →
      let K_all := K₀ ∪ K_pin ∪ K₀.biUnion S_flip.gateChildren
      ∃ (S₂ : FairSemiCircuit n) (B : Finset ℕ),
        S₂.ComputesOnPairs f ∧
        B = (P.erase qStar).image (S.survVar mode) ∩ S₂.u0Vars ∧
        S₂.CheapSpanIndep (R ∪ B) ∧
        (∀ q ∈ P.erase qStar, S_flip.output.wire ≠ some (S.survVar mode q) →
          S_flip.gateChildren (S.survVar mode q) ⊆ K₀ → S.survVar mode q ∈ B) ∧
        S₂.psiPotential (R ∪ B) + (K_all.card : ℤ) + (B.card : ℤ) ≤
          S.psiPotential R + 3 * (P.card : ℤ) + 5 ∧
        S₂.fullMeasure < S.fullMeasure := by
  classical
  intro rStar hrStar_unp S_flip K₀ K_pin hK₀_sub hK₀_val hKpin_sub hKpin_const K_all
  have hrStar_par_m : rStar ∈ S_mid.params := (Finset.mem_sdiff.mp hrStar_unp).1
  have hrStar_npv_m : rStar ∉ S_mid.pairedVars := (Finset.mem_sdiff.mp hrStar_unp).2
  have hrStar_not_u0_m : rStar ∉ S_mid.u0Vars := by
    intro hu0
    have hd0 : S_mid.gateOutDeg rStar = 0 := (Finset.mem_filter.mp hu0).2
    dsimp [rStar] at hd0
    omega
  have hrStar_not_cheap_S : rStar ∉ S.cheapCoords :=
    Finset.disjoint_left.mp hdisj_c_m (Finset.mem_image_of_mem _ hqStar)
  have hspec_f := S_mid.fixUnpairedConst_spec hcomp_m rStar hrStar_unp cFlip
  have hcore_f := S_mid.substSpecialization_core S_flip rStar none cFlip
    hrStar_par_m (by simp) rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl
    (by
      dsimp [S_flip, fixUnpairedConst]
      intro z hz; exact Finset.mem_erase.mpr ⟨fun h => hrStar_npv_m (h ▸ hz), hz⟩)
    (fun _ _ => rfl) hrStar_not_u0_m (by simp)
  rcases hcore_f with
    ⟨hbase_f, hdeg_ne_f, _, _, _, himp_f, hrk0_f, hkFree_le_f, helive_f, hhf_f⟩
  have hu0_f : S_flip.u0Vars = S_mid.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, hbase_f, Finset.mem_erase]
    have hpv_f : S_flip.pairedVars = S_mid.pairedVars := rfl
    rw [hpv_f]
    constructor
    · rintro ⟨⟨⟨hzr, hzb⟩, hz_npv⟩, hzd⟩
      exact ⟨⟨hzb, hz_npv⟩, (hdeg_ne_f z hzr (by simp)).symm.trans hzd⟩
    · rintro ⟨⟨hzb, hz_npv⟩, hzd⟩
      have hzr : z ≠ rStar := fun h => hrStar_not_u0_m (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzb, hz_npv⟩, hzd⟩)
      exact ⟨⟨⟨hzr, hzb⟩, hz_npv⟩, (hdeg_ne_f z hzr (by simp)).trans hzd⟩
  have hkFree_eq_f : S_flip.kFree = S_mid.kFree := by
    unfold kFree rk0
    rw [hu0_f, hrk0_f]
    rfl
  have hqhf_le_f : S_mid.qHomFree ≤ S_flip.qHomFree := by
    unfold qHomFree
    refine Finset.card_le_card fun q hq => ?_
    have hq_pv : q ∈ S_mid.pairedVars := (S_mid.mem_homFreeHalfPairs_sub hq).1
    exact hhf_f q hq hq_pv (by simp)
  have hR_u0_m : R ⊆ S_mid.u0Vars := hu0_m.symm ▸ hspan.1
  have hpsi_f : S_flip.psiPotential R ≤ S_mid.psiPotential R + 5 := by
    have hel := helive_f R hR_u0_m
    have hgv_f : S_flip.gateVars.card = S_mid.gateVars.card := rfl
    have hnp_f : S_flip.numPairs = S_mid.numPairs := hspec_f.2.2.1
    have heff_f : S_flip.effDim + 1 = S_mid.effDim := hspec_f.2.2.2.1
    have hpart1 := S_mid.kFree_add_rAct_add_numPairs
    have hpart2 := S_flip.kFree_add_rAct_add_numPairs
    have hqb1 := S_mid.qHomFree_le_numPairs
    have hqb2 := S_flip.qHomFree_le_numPairs
    unfold psiPotential
    omega
  have hmeas_lt_f : S_flip.fullMeasure < S_mid.fullMeasure := by
    unfold fullMeasure
    have heff_f : S_flip.effDim + 1 = S_mid.effDim := hspec_f.2.2.2.1
    have hstep_f : S_flip.stepMeasure < S_mid.stepMeasure := hspec_f.2.2.2.2.2.2.2.2
    omega
  -- `S.cheapCoords ⊆ S_flip.cheapCoords` because `rStar ∉ S.cheapCoords`:
  have hcheap_f : S.cheapCoords ⊆ S_flip.cheapCoords := by
    intro c hc
    have hc_ne_r : c ≠ rStar := fun h => hrStar_not_cheap_S (h ▸ hc)
    have hc_m : c ∈ S_mid.cheapCoords := hcheap_m hc
    rcases Finset.mem_sdiff.mp hc_m with ⟨hc_par_m, hc_nba_m⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hc_ne_r, hc_par_m⟩, ?_⟩
    intro hc_ba_f
    rcases Finset.mem_filter.mp hc_ba_f with ⟨hc_pv_f, hdc1, hdpc1⟩
    have hc_pv_m : c ∈ S_mid.pairedVars := hc_pv_f
    have hpc_ne_r : S_mid.partner c ≠ rStar :=
      fun h => hrStar_npv_m (h ▸ S_mid.partner_mem c hc_pv_m)
    rw [hdeg_ne_f c hc_ne_r (by simp)] at hdc1
    change 1 ≤ S_flip.gateOutDeg (S_mid.partner c) at hdpc1
    rw [hdeg_ne_f (S_mid.partner c) hpc_ne_r (by simp)] at hdpc1
    exact hc_nba_m (Finset.mem_filter.mpr ⟨hc_pv_m, hdc1, hdpc1⟩)
  -- `projOn S.cheapCoords (S_flip.wireImpulse w) = projOn S.cheapCoords (S.wireImpulse w)` for all `w ∈ R`:
  have hprojR_f :
      ∀ w ∈ R, projOn S.cheapCoords (S_flip.wireImpulse w) =
        projOn S.cheapCoords (S.wireImpulse w) := by
    intro w hw
    have hw_u0_f : w ∈ S_flip.u0Vars := hu0_f.symm ▸ hR_u0_m hw
    have hw_base_f : w ∈ S_flip.baseVars := S_flip.u0Vars_subset_baseVars hw_u0_f
    rw [← hprojR_m w hw, himp_f w hw_base_f]
    ext c
    rw [projOn_apply, projOn_apply]
    by_cases hc : c ∈ S.cheapCoords
    · have hc_ne_r : c ≠ rStar := fun h => hrStar_not_cheap_S (h ▸ hc)
      simp only [hc, ↓reduceIte]
      dsimp [substLin, substTargetVec, optToFinset]
      simp [Finsupp.single_eq_of_ne hc_ne_r]
    · simp [hc]
  -- Delete `K_all` in `S_flip` and batch-cash `B`:
  rcases S_flip.deletePureAndConstGates_exists hspec_f.1 K₀ K_pin
      hK₀_sub hK₀_val hKpin_sub hKpin_const with
    ⟨S₂, hcomp₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂, _, hcard₂, hdeg0₂, hiso₂,
      hmeas_le₂, _⟩
  let B : Finset ℕ := (P.erase qStar).image (S.survVar mode) ∩ S₂.u0Vars
  have hR_u0_f : R ⊆ S_flip.u0Vars := hu0_f.symm ▸ hR_u0_m
  have hunp_rest_f : (P.erase qStar).image (S.survVar mode) ⊆ S_flip.unpairedParams := by
    intro r hr_img
    rcases Finset.mem_image.mp hr_img with ⟨q, hq_er, rfl⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hq_ne, hqP⟩
    have hr_unp_m : S.survVar mode q ∈ S_mid.unpairedParams :=
      hunp_m (Finset.mem_image_of_mem _ hqP)
    have hr_ne_rStar : S.survVar mode q ≠ rStar := by
      intro hEq
      have hq_hp : q ∈ S.halfPairs := (Finset.mem_inter.mp (hP hqP)).1
      have hqS_hp : qStar ∈ S.halfPairs := (Finset.mem_inter.mp (hP hqStar)).1
      have hdisj := S.halfPairs_pair_disjoint hq_hp hqS_hp hq_ne
      have h1 : S.survVar mode q ∈ ({q, S.partner q} : Finset ℕ) := by
        rw [← S.elimVar_survVar_pair_eq mode (Finset.mem_filter.mp hq_hp).1]; simp
      have h2 : rStar ∈ ({qStar, S.partner qStar} : Finset ℕ) := by
        dsimp [rStar]
        rw [← S.elimVar_survVar_pair_eq mode (Finset.mem_filter.mp hqS_hp).1]; simp
      exact Finset.disjoint_left.mp hdisj h1 (hEq ▸ h2)
    rcases Finset.mem_sdiff.mp hr_unp_m with ⟨hr_par_m, hr_npv_m⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne_rStar, hr_par_m⟩, hr_npv_m⟩
  have hB_unp₂ : B ⊆ S₂.unpairedParams := by
    have hunp_eq₂ : S₂.unpairedParams = S_flip.unpairedParams := by
      unfold unpairedParams; rw [hpar₂, hpv₂]
    rw [hunp_eq₂]
    exact Finset.Subset.trans Finset.inter_subset_left hunp_rest_f
  have hB_born : B ⊆ S₂.u0Vars \ S_flip.u0Vars := by
    intro b hb
    rcases Finset.mem_inter.mp hb with ⟨hb_img, hb_u0₂⟩
    refine Finset.mem_sdiff.mpr ⟨hb_u0₂, ?_⟩
    rw [hu0_f, hu0_m]
    intro hb_u0_S
    rcases Finset.mem_image.mp hb_img with ⟨q, hq_er, rfl⟩
    have hq_ba : q ∈ S.bothActivePairedVars :=
      (Finset.mem_inter.mp (hP (Finset.erase_subset _ _ hq_er))).2
    have hr_pv : S.survVar mode q ∈ S.pairedVars :=
      (Finset.mem_filter.mp (S.survVar_mem_bothActive mode hq_ba)).1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb_u0_S).1).2 hr_pv
  rcases born_u0_batch_credit S_flip S₂ R B hpar₂ hpv₂
      (fun p _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂ hR_u0_f hB_born with
    ⟨hu0_sub₂, hcheap_sub₂, _, _, _, _, _, hbatch⟩
  have hli_S₂_old :
      LinearIndependent (ZMod 2) (fun x : R => projOn S.cheapCoords (S₂.wireImpulse x.1)) := by
    have hfun_eq :
        (fun x : R => projOn S.cheapCoords (S₂.wireImpulse x.1)) =
        (fun x : R => projOn S.cheapCoords (S.wireImpulse x.1)) := by
      ext x c
      have hx_base_f : x.1 ∈ S_flip.baseVars := S_flip.u0Vars_subset_baseVars (hR_u0_f x.2)
      rw [himp₂ x.1 hx_base_f, hprojR_f x.1 x.2]
    rw [hfun_eq]; exact hspan.2
  have hdisj_B_cheap : Disjoint B S.cheapCoords := by
    refine Disjoint.mono_left (Finset.Subset.trans Finset.inter_subset_left ?_) hdisj_c_m
    exact Finset.image_subset_image (Finset.erase_subset _ _)
  have hspan_RB : S₂.CheapSpanIndep (R ∪ B) :=
    S₂.cheapSpanIndep_union_unpaired_sdiff S.cheapCoords R B
      (Finset.Subset.trans hcheap_f hcheap_sub₂)
      (Finset.Subset.trans hR_u0_f hu0_sub₂)
      hli_S₂_old hB_unp₂ Finset.inter_subset_right hdisj_B_cheap
  have hiso_in_B :
      ∀ q ∈ P.erase qStar, S_flip.output.wire ≠ some (S.survVar mode q) →
        S_flip.gateChildren (S.survVar mode q) ⊆ K₀ → S.survVar mode q ∈ B := by
    intro q hq_er hout_ne hsub_K₀
    let r := S.survVar mode q
    have hr_img : r ∈ (P.erase qStar).image (S.survVar mode) := Finset.mem_image_of_mem _ hq_er
    have hr_unp_f : r ∈ S_flip.unpairedParams := hunp_rest_f hr_img
    have hr_par_f : r ∈ S_flip.params := (Finset.mem_sdiff.mp hr_unp_f).1
    have hr_npv_f : r ∉ S_flip.pairedVars := (Finset.mem_sdiff.mp hr_unp_f).2
    have hr_base_f : r ∈ S_flip.baseVars := Finset.mem_union_left _ hr_par_f
    have hdeg_r₂ : S₂.gateOutDeg r = 0 := hiso₂ r hr_base_f hout_ne hsub_K₀
    have hr_u0₂ : r ∈ S₂.u0Vars := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hpv₂ ▸ hr_npv_f⟩, hdeg_r₂⟩
      exact Finset.mem_union_left _ (hpar₂ ▸ hr_par_f)
    exact Finset.mem_inter.mpr ⟨hr_img, hr_u0₂⟩
  refine ⟨S₂, B, hcomp₂, rfl, hspan_RB, hiso_in_B, ?_,
    lt_of_le_of_lt hmeas_le₂ (lt_of_lt_of_le hmeas_lt_f hmeas_le_m)⟩
  dsimp only [K_all] at hcard₂ ⊢
  have _ := haux_m
  have _ := hpv_m
  have _ := hpart_m
  omega

/-! ## Section C: Quotient-Coset `cheapSpanSpace` Pair Creation & Empty-Bank Pair Saturation -/

/-- The `𝔽₂`-linear subspace of `ℕ →₀ ZMod 2` spanned by the `cheapCoords`-projected impulses
`{projOn S.cheapCoords (S.wireImpulse w) | w ∈ R}`. -/
noncomputable def cheapSpanSpace {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ) :
    Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range fun x : R => projOn S.cheapCoords (S.wireImpulse x.1))

lemma cheapSpanSpace_empty {n : ℕ} (S : FairSemiCircuit n) :
    S.cheapSpanSpace ∅ = ⊥ := by
  unfold cheapSpanSpace
  have hempty : (Set.range fun x : (∅ : Finset ℕ) =>
      projOn S.cheapCoords (S.wireImpulse x.1)) = ∅ := by
    ext y
    simp
  rw [hempty, Submodule.span_empty]

lemma mem_cheapSpanSpace_iff_exists_sum {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    (v : ℕ →₀ ZMod 2) :
    v ∈ S.cheapSpanSpace R ↔
      ∃ c : ℕ → ZMod 2,
        (∑ w ∈ R, c w • projOn S.cheapCoords (S.wireImpulse w)) = v := by
  classical
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨w, hwR⟩, rfl⟩
      dsimp only
      refine ⟨fun z => if z = w then 1 else 0, ?_⟩
      rw [← Finset.insert_erase hwR, Finset.sum_insert (Finset.notMem_erase w R)]
      simp only [↓reduceIte, one_smul]
      have h0 : ∑ z ∈ R.erase w, (if z = w then (1 : ZMod 2) else 0) •
          projOn S.cheapCoords (S.wireImpulse z) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        simp [(Finset.mem_erase.mp hz).1]
      rw [h0, add_zero]
    · exact ⟨fun _ => 0, by simp⟩
    · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      refine ⟨fun z => c₁ z + c₂ z, ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => add_smul (c₁ z) (c₂ z) _
    · rintro a x _ ⟨c, rfl⟩
      refine ⟨fun z => a * c z, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [mul_smul]
  · rintro ⟨c, rfl⟩
    rw [← Finset.sum_attach R (fun w => c w • projOn S.cheapCoords (S.wireImpulse w))]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ (c x.1) (Submodule.subset_span ⟨x, rfl⟩)

/-- Over `𝔽₂`, if a submodule `W` does not contain both `v₁` and `v₂`, then at most one nonzero
coefficient pair `(α₀, β₀) ∈ (ZMod 2) × (ZMod 2)` satisfies `α • v₁ + β • v₂ ∈ W`. -/
lemma exists_unique_coeff_of_not_both_mem_submodule
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W : Submodule (ZMod 2) V) (v₁ v₂ : V)
    (hnot_both : ¬ (v₁ ∈ W ∧ v₂ ∈ W)) :
    ∃ α₀ β₀ : ZMod 2,
      ∀ α β : ZMod 2,
        α • v₁ + β • v₂ ∈ W → (α = 0 ∧ β = 0) ∨ (α = α₀ ∧ β = β₀) := by
  by_cases h10 : v₁ ∈ W
  · have hnot01 : v₂ ∉ W := fun h01 => hnot_both ⟨h10, h01⟩
    have hnot11 : v₁ + v₂ ∉ W := by
      intro h11
      have hsub := Submodule.add_mem W h10 h11
      have h2v₁ : v₁ + (v₁ + v₂) = v₂ := by
        calc
          v₁ + (v₁ + v₂) = ((1 : ZMod 2) + 1) • v₁ + v₂ := by
            rw [add_smul, one_smul, add_assoc]
          _ = v₂ := by rw [zmod_two_add_self, zero_smul, zero_add]
      exact hnot01 (h2v₁ ▸ hsub)
    refine ⟨1, 0, fun α β hmem => ?_⟩
    rcases zmod_two_eq_zero_or_one α with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one β with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at hmem
      exact (hnot01 hmem).elim
    · exact Or.inr ⟨rfl, rfl⟩
    · simp only [one_smul] at hmem
      exact (hnot11 hmem).elim
  · by_cases h01 : v₂ ∈ W
    · have hnot11 : v₁ + v₂ ∉ W := by
        intro h11
        have hsub := Submodule.add_mem W h11 h01
        have h2v₂ : (v₁ + v₂) + v₂ = v₁ := by
          calc
            (v₁ + v₂) + v₂ = v₁ + ((1 : ZMod 2) + 1) • v₂ := by
              rw [add_smul, one_smul, add_assoc]
            _ = v₁ := by rw [zmod_two_add_self, zero_smul, add_zero]
        exact h10 (h2v₂ ▸ hsub)
      refine ⟨0, 1, fun α β hmem => ?_⟩
      rcases zmod_two_eq_zero_or_one α with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one β with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · simp only [one_smul, zero_smul, add_zero] at hmem
        exact (h10 hmem).elim
      · simp only [one_smul] at hmem
        exact (hnot11 hmem).elim
    · refine ⟨1, 1, fun α β hmem => ?_⟩
      rcases zmod_two_eq_zero_or_one α with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one β with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · simp only [zero_smul, one_smul, zero_add] at hmem
        exact (h01 hmem).elim
      · simp only [one_smul, zero_smul, add_zero] at hmem
        exact (h10 hmem).elim
      · exact Or.inr ⟨rfl, rfl⟩

/-- **Exact `𝔽₂` Kernel Transfer Across Two-Pin `swapParamAux`
(`ker_projOn_erase_pair_eq_linear_comb`)**:
whenever `S₂` is obtained from `S` by swapping `vL, vR ∈ S.baseVars` (`vL ≠ vR`) into
`S₂.unpairedParams` while preserving `baseVars`, `bothActivePairedVars`, `eqRowSpace`, and `u0Vars`
with `S₂.params ⊆ insert vL (insert vR S.params)`, any linear combination `∑ w ∈ R, c w • ...`
(`R ⊆ S.u0Vars`) whose `S₂.cheapCoords`-projection vanishes on `(S₂.cheapCoords.erase vL).erase vR`
has `S.cheapCoords`-projection equal to
`α • projOn S.cheapCoords (S.wireImpulse vL) + β • projOn S.cheapCoords (S.wireImpulse vR)`,
where `α = ∑ w ∈ R, c w * S₂.wireImpulse w vL` and `β = ∑ w ∈ R, c w * S₂.wireImpulse w vR`. -/
lemma ker_projOn_erase_pair_eq_linear_comb {n : ℕ}
    (S S₂ : FairSemiCircuit n) {R : Finset ℕ} (hR : R ⊆ S.u0Vars)
    {vL vR : ℕ} (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) (hne : vL ≠ vR)
    (hb₂ : S₂.baseVars = S.baseVars)
    (hpar_sub₂ : S₂.params ⊆ insert vL (insert vR S.params))
    (hba₂ : S₂.bothActivePairedVars = S.bothActivePairedVars)
    (heq₂ : S₂.eqRowSpace = S.eqRowSpace)
    (c : ℕ → ZMod 2)
    (hker : projOn ((S₂.cheapCoords.erase vL).erase vR)
      (∑ w ∈ R, c w • projOn S₂.cheapCoords (S₂.wireImpulse w)) = 0) :
    let α : ZMod 2 := ∑ w ∈ R, c w * S₂.wireImpulse w vL
    let β : ZMod 2 := ∑ w ∈ R, c w * S₂.wireImpulse w vR
    (∑ w ∈ R, c w • projOn S.cheapCoords (S.wireImpulse w)) =
      α • projOn S.cheapCoords (S.wireImpulse vL) +
        β • projOn S.cheapCoords (S.wireImpulse vR) := by
  intro α β
  let δ : ℕ →₀ ZMod 2 :=
    (∑ w ∈ R, c w • (S₂.wireImpulse w + S.wireImpulse w)) +
      α • (Finsupp.single vL 1 + S.wireImpulse vL) +
      β • (Finsupp.single vR 1 + S.wireImpulse vR)
  have hδ_mem : δ ∈ S.eqRowSpace := by
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun w hwR => Submodule.smul_mem _ (c w) ?_
      have hw_base : w ∈ S.baseVars := S.u0Vars_subset_baseVars (hR hwR)
      have h1 : Finsupp.single w 1 + S.wireImpulse w ∈ S.eqRowSpace :=
        S.single_add_wireImpulse_mem_eqRowSpace hw_base
      have h2 : Finsupp.single w 1 + S₂.wireImpulse w ∈ S.eqRowSpace :=
        heq₂ ▸ S₂.single_add_wireImpulse_mem_eqRowSpace (hb₂.symm ▸ hw_base)
      have hadd := Submodule.add_mem S.eqRowSpace h2 h1
      have hcancel :
          (Finsupp.single w (1 : ZMod 2) + S₂.wireImpulse w) +
            (Finsupp.single w 1 + S.wireImpulse w) =
          S₂.wireImpulse w + S.wireImpulse w := by
        ext z
        simp only [Finsupp.coe_add, Pi.add_apply]
        calc
          (Finsupp.single w (1 : ZMod 2) z + S₂.wireImpulse w z) +
              (Finsupp.single w 1 z + S.wireImpulse w z)
              = (Finsupp.single w (1 : ZMod 2) z + Finsupp.single w 1 z) +
                  (S₂.wireImpulse w z + S.wireImpulse w z) := by ring
          _ = S₂.wireImpulse w z + S.wireImpulse w z := by rw [zmod_two_add_self, zero_add]
      exact hcancel ▸ hadd
    · exact Submodule.smul_mem _ α (S.single_add_wireImpulse_mem_eqRowSpace hvL)
    · exact Submodule.smul_mem _ β (S.single_add_wireImpulse_mem_eqRowSpace hvR)
  have hδ_zero : δ = 0 := by
    apply S.eq_zero_of_mem_eqRowSpace_of_aux_zero hδ_mem
    intro a ha_aux
    have ha_np : a ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
    have hS_zero : ∀ y : ℕ, S.wireImpulse y a = 0 := by
      intro y; rw [S.wireImpulse_apply]; simp [ha_np]
    dsimp [δ]
    simp only [Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hS_zero, add_zero]
    by_cases haL : a = vL
    · subst haL
      simp only [Finsupp.single_eq_same, mul_one, Finsupp.single_eq_of_ne hne, mul_zero, add_zero]
      exact zmod_two_add_self α
    · by_cases haR : a = vR
      · subst haR
        simp only [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero, add_zero,
          Finsupp.single_eq_same, mul_one]
        exact zmod_two_add_self β
      · simp only [Finsupp.single_eq_of_ne haL, Finsupp.single_eq_of_ne haR,
          mul_zero, add_zero]
        have ha_np₂ : a ∉ S₂.params := by
          intro hp₂
          rcases Finset.mem_insert.mp (hpar_sub₂ hp₂) with rfl | hrest
          · exact haL rfl
          · rcases Finset.mem_insert.mp hrest with rfl | hsp
            · exact haR rfl
            · exact ha_np hsp
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [S₂.wireImpulse_apply]; simp [ha_np₂]
  have hker_eval :
      ∀ z ∈ (S₂.cheapCoords.erase vL).erase vR,
        (∑ w ∈ R, c w * S₂.wireImpulse w z) = 0 := by
    intro z hz
    have hz_c₂ : z ∈ S₂.cheapCoords :=
      Finset.erase_subset vL _ (Finset.erase_subset vR _ hz)
    have h0 :
        (projOn ((S₂.cheapCoords.erase vL).erase vR)
          (∑ w ∈ R, c w • projOn S₂.cheapCoords (S₂.wireImpulse w))) z = 0 := by
      rw [hker]; rfl
    rw [projOn_apply] at h0
    simp only [hz, ↓reduceIte, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, projOn_apply, hz_c₂] at h0
    exact h0
  ext z
  simp only [Finsupp.coe_finsetSum, Finsupp.coe_add, Finsupp.coe_smul, Finset.sum_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, projOn_apply]
  by_cases hzc : z ∈ S.cheapCoords
  · simp only [hzc, ↓reduceIte]
    have hδz : δ z = 0 := by rw [hδ_zero]; rfl
    dsimp [δ] at hδz
    simp only [Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hδz
    have hsplit :
        (∑ w ∈ R, c w * (S₂.wireImpulse w z + S.wireImpulse w z)) =
          (∑ w ∈ R, c w * S₂.wireImpulse w z) + (∑ w ∈ R, c w * S.wireImpulse w z) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => mul_add (c w) _ _
    rw [hsplit] at hδz
    have hsum₂_cancel :
        (∑ w ∈ R, c w * S₂.wireImpulse w z) +
          (α * Finsupp.single vL 1 z + β * Finsupp.single vR 1 z) = 0 := by
      by_cases hzL : z = vL
      · subst hzL
        simp only [Finsupp.single_eq_same, mul_one, Finsupp.single_eq_of_ne hne, mul_zero,
          add_zero]
        exact zmod_two_add_self α
      · by_cases hzR : z = vR
        · subst hzR
          simp only [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero, zero_add,
            Finsupp.single_eq_same, mul_one]
          exact zmod_two_add_self β
        · simp only [Finsupp.single_eq_of_ne hzL, Finsupp.single_eq_of_ne hzR,
            mul_zero, add_zero]
          by_cases hzp₂ : z ∈ S₂.params
          · have hz_nba₂ : z ∉ S₂.bothActivePairedVars :=
              hba₂.symm ▸ (Finset.mem_sdiff.mp hzc).2
            have hz_er : z ∈ (S₂.cheapCoords.erase vL).erase vR :=
              Finset.mem_erase.mpr ⟨hzR, Finset.mem_erase.mpr ⟨hzL,
                Finset.mem_sdiff.mpr ⟨hzp₂, hz_nba₂⟩⟩⟩
            exact hker_eval z hz_er
          · refine Finset.sum_eq_zero fun w _ => ?_
            rw [S₂.wireImpulse_apply]; simp [hzp₂]
    have hzero_sum :
        (∑ w ∈ R, c w * S.wireImpulse w z) +
          (α * S.wireImpulse vL z + β * S.wireImpulse vR z) = 0 := by
      have hrearr :
          ((∑ w ∈ R, c w * S₂.wireImpulse w z) + (∑ w ∈ R, c w * S.wireImpulse w z)) +
            α * (Finsupp.single vL 1 z + S.wireImpulse vL z) +
            β * (Finsupp.single vR 1 z + S.wireImpulse vR z) =
          ((∑ w ∈ R, c w * S₂.wireImpulse w z) +
            (α * Finsupp.single vL 1 z + β * Finsupp.single vR 1 z)) +
          ((∑ w ∈ R, c w * S.wireImpulse w z) +
            (α * S.wireImpulse vL z + β * S.wireImpulse vR z)) := by
        ring
      rw [hrearr, hsum₂_cancel, zero_add] at hδz
      exact hδz
    calc
      (∑ w ∈ R, c w * S.wireImpulse w z)
          = (∑ w ∈ R, c w * S.wireImpulse w z) +
              ((α * S.wireImpulse vL z + β * S.wireImpulse vR z) +
               (α * S.wireImpulse vL z + β * S.wireImpulse vR z)) := by
            rw [zmod_two_add_self, add_zero]
      _ = ((∑ w ∈ R, c w * S.wireImpulse w z) +
            (α * S.wireImpulse vL z + β * S.wireImpulse vR z)) +
            (α * S.wireImpulse vL z + β * S.wireImpulse vR z) := by ring
      _ = α * S.wireImpulse vL z + β * S.wireImpulse vR z := by rw [hzero_sum, zero_add]
  · simp [hzc]

/-- **Quotient-Coset Minimal-Gate Pair Creation + Two-Phase Cascade
(`generalCreatePair_of_cheapSpan_psi_step`)**:
for any minimal nonlinear gate `g ∈ S.gateVars` (`anfQuad = 1`) reading `vL, vR ∈ S.baseVars` with
`𝔽₂`-linearly independent `unpairedParams`-impulses, swapping `(vL, vR)` into `unpairedParams`,
normalizing polarity (`(gates g).op a b = a * b + γ`), running `createPair vL vR`, and deleting
`K_all := ({g} ∪ K₀_extra) ∪ K_pin ∪ ({g} ∪ K₀_extra).biUnion gateChildren` yields `(S₃, R₀)` with
`R₀ ⊆ R`, `S₃.CheapSpanIndep R₀`, `S₃.fullMeasure < S.fullMeasure`,
`S₃.psiPotential R₀ + |K_all| ≤ S.psiPotential R + 2 + |R \ R₀|`, and exact coset ejection bounds:
* `(R \ R₀).card = 0` whenever `span {imp_cheap(vL), imp_cheap(vR)} ∩ S.cheapSpanSpace R = {0}`;
* `(R \ R₀).card ≤ 1` whenever `¬ (imp_cheap(vL) ∈ S.cheapSpanSpace R ∧ imp_cheap(vR) ∈ S.cheapSpanSpace R)`;
* `(R \ R₀).card ≤ 2` unconditionally. -/
theorem generalCreatePair_of_cheapSpan_psi_step {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR)) :
    ∃ (S₃ : FairSemiCircuit n) (R₀ : Finset ℕ),
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 2 ∧
      ((∀ α β : ZMod 2,
          α • projOn S.cheapCoords (S.wireImpulse vL) +
            β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R →
          α = 0 ∧ β = 0) →
        R₀ = R) ∧
      (¬ (projOn S.cheapCoords (S.wireImpulse vL) ∈ S.cheapSpanSpace R ∧
          projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R) →
        (R \ R₀).card ≤ 1) ∧
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep R₀ ∧
      S₃.gateVars = S.gateVars \ ({g} ∪ S.gateChildren g) ∧
      S₃.psiPotential R₀ + (({g} ∪ S.gateChildren g).card : ℤ) ≤
        S.psiPotential R + 2 + ((R \ R₀).card : ℤ) ∧
      S₃.fullMeasure < S.fullMeasure := by
  classical
  have hne : vL ≠ vR := by
    intro hEq
    subst hEq
    exact hLR_ne rfl
  rcases S.twoUnpairedIndep_swapToPins_exists R hcomp hspan hvL hvR hne hL_ne0 hR_ne0 hLR_ne with
    ⟨S₂, hc₂, hs₂, hp₂, hm₂, hgv₂, hgates₂, hout₂, hb₂, hpar_sub₂, hpv₂, hpart₂, hba₂, heq₂,
      hu0₂, hvL₂, hvR₂⟩
  have hg₂ : g ∈ S₂.gateVars := hgv₂ ▸ hg
  have hquad₂ : anfQuad (S₂.gates g).op = 1 := hgates₂ ▸ hquad
  have hl₂ : (S₂.gates g).left = some vL := hgates₂ ▸ hl
  have hr₂ : (S₂.gates g).right = some vR := hgates₂ ▸ hr
  rcases S₂.complementUnpairedToPureAnd_exists R hc₂ hs₂ hg₂ hquad₂ hl₂ hr₂ hvL₂ hvR₂ hne with
    ⟨S_norm, γ, hcn, hsn, hpn, hmn, hparn, hpvn, hpartn, hauxn, heqn, hgvn, hpinsn, houtn,
      hchn, hdegn, hopn⟩
  have hvL_n : vL ∈ S_norm.unpairedParams := by
    unfold unpairedParams; rw [hparn, hpvn]; exact hvL₂
  have hvR_n : vR ∈ S_norm.unpairedParams := by
    unfold unpairedParams; rw [hparn, hpvn]; exact hvR₂
  have hdeg_vL_n : 1 ≤ S_norm.gateOutDeg vL := by
    have hmem : g ∈ S_norm.gateVars.filter (fun z => (S_norm.gates z).left = some vL) :=
      Finset.mem_filter.mpr ⟨hgvn ▸ hg₂, (hpinsn g).1.trans hl₂⟩
    have hpos : 1 ≤ (S_norm.gateVars.filter (fun z => (S_norm.gates z).left = some vL)).card :=
      Finset.card_pos.mpr ⟨g, hmem⟩
    unfold gateOutDeg
    omega
  have hdeg_vR_n : 1 ≤ S_norm.gateOutDeg vR := by
    have hmem : g ∈ S_norm.gateVars.filter (fun z => (S_norm.gates z).right = some vR) :=
      Finset.mem_filter.mpr ⟨hgvn ▸ hg₂, (hpinsn g).2.trans hr₂⟩
    have hpos : 1 ≤ (S_norm.gateVars.filter (fun z => (S_norm.gates z).right = some vR)).card :=
      Finset.card_pos.mpr ⟨g, hmem⟩
    unfold gateOutDeg
    omega
  let S' := S_norm.createPair vL vR hvL_n hvR_n hne
  have hbn : S_norm.baseVars = S₂.baseVars := by
    unfold baseVars; rw [hparn, hauxn]
  have hban : S_norm.bothActivePairedVars = S₂.bothActivePairedVars := by
    ext z
    simp only [bothActivePairedVars, Finset.mem_filter, hpvn, hpartn, hdegn]
  have hcheap_n : S_norm.cheapCoords = S₂.cheapCoords := by
    unfold cheapCoords; rw [hparn, hban]
  have himp_n : ∀ w ∈ S₂.baseVars, S_norm.wireImpulse w = S₂.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono S₂ S_norm hparn (le_of_eq hauxn.symm)
      (fun _ h1 h2 => (h2 (hauxn ▸ h1)).elim) (le_of_eq heqn.symm)
  -- `S'` properties:
  have hcheap' : S'.cheapCoords = (S₂.cheapCoords.erase vL).erase vR := by
    have hba' : S'.bothActivePairedVars = insert vL (insert vR S_norm.bothActivePairedVars) := by
      ext z
      have hpv' : S'.pairedVars = insert vL (insert vR S_norm.pairedVars) := rfl
      have hdeg' : ∀ w, S'.gateOutDeg w = S_norm.gateOutDeg w := fun _ => rfl
      have hvL_npv : vL ∉ S_norm.pairedVars := (Finset.mem_sdiff.mp hvL_n).2
      have hvR_npv : vR ∉ S_norm.pairedVars := (Finset.mem_sdiff.mp hvR_n).2
      simp only [bothActivePairedVars, hpv', hdeg', Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hmem, hd1, hd2⟩
        rcases hmem with hL | hR | hz_pv
        · exact Or.inl hL
        · exact Or.inr (Or.inl hR)
        · refine Or.inr (Or.inr ⟨hz_pv, hd1, ?_⟩)
          have h1 : z ≠ vL := fun h => hvL_npv (h ▸ hz_pv)
          have h2 : z ≠ vR := fun h => hvR_npv (h ▸ hz_pv)
          have hpart' : S'.partner z = S_norm.partner z := by
            dsimp [S', createPair]; simp [h1, h2]
          exact hpart' ▸ hd2
      · rintro (hL | hR | ⟨hz_pv, hdz1, hdrz1⟩)
        · subst hL
          refine ⟨Or.inl rfl, hdeg_vL_n, ?_⟩
          have hpart_L : S'.partner z = vR := by dsimp [S', createPair]; simp
          rw [hpart_L]; exact hdeg_vR_n
        · subst hR
          refine ⟨Or.inr (Or.inl rfl), hdeg_vR_n, ?_⟩
          have hpart_R : S'.partner z = vL := by dsimp [S', createPair]; simp [hne.symm]
          rw [hpart_R]; exact hdeg_vL_n
        · have h1 : z ≠ vL := fun h => hvL_npv (h ▸ hz_pv)
          have h2 : z ≠ vR := fun h => hvR_npv (h ▸ hz_pv)
          have hpart' : S'.partner z = S_norm.partner z := by
            dsimp [S', createPair]; simp [h1, h2]
          exact ⟨Or.inr (Or.inr hz_pv), hdz1, hpart'.symm ▸ hdrz1⟩
    ext q
    have hp' : S'.params = S_norm.params := rfl
    simp only [cheapCoords, hp', hba', hparn, hban, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_insert, not_or]
    tauto
  have himp' : ∀ w ∈ S₂.baseVars, S'.wireImpulse w = S₂.wireImpulse w := by
    have himp_step : ∀ w ∈ S_norm.baseVars, S'.wireImpulse w = S_norm.wireImpulse w :=
      wireImpulse_eq_of_eqRowSpace_mono S_norm S' rfl (Finset.Subset.refl _)
        (fun _ h1 h2 => (h2 h1).elim) le_rfl
    intro w hw
    rw [himp_step w (hbn ▸ hw), himp_n w hw]
  -- Select `R₀ ⊆ R` with exact 0 / 1 / 2 ejection control:
  have hR_choice :
      ∃ R₀ : Finset ℕ,
        R₀ ⊆ R ∧
        (R \ R₀).card ≤ 2 ∧
        ((∀ α β : ZMod 2,
            α • projOn S.cheapCoords (S.wireImpulse vL) +
              β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R →
            α = 0 ∧ β = 0) →
          R₀ = R) ∧
        (¬ (projOn S.cheapCoords (S.wireImpulse vL) ∈ S.cheapSpanSpace R ∧
            projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R) →
          (R \ R₀).card ≤ 1) ∧
        S'.ComputesOnPairs f ∧
        S'.CheapSpanIndep R₀ ∧
        S'.psiPotential R₀ ≤ S_norm.psiPotential R + 2 + ((R \ R₀).card : ℤ) ∧
        S'.fullMeasure < S_norm.fullMeasure := by
    rcases S_norm.createPair_psi_raw R hcn hsn vL vR hvL_n hvR_n hne hdeg_vL_n hdeg_vR_n with
      ⟨R₂, hR₂_sub, hR₂_card, hc', hs'_R₂, hu0', hpsi'_R₂, hmeas'⟩
    -- Helper turning any `R₀ ⊆ R` with `S'.CheapSpanIndep R₀` into the raw `Ψ` bound on `S'`:
    have hpsi_for_any :
        ∀ R₀ : Finset ℕ, R₀ ⊆ R → S'.CheapSpanIndep R₀ →
          S'.psiPotential R₀ ≤ S_norm.psiPotential R + 2 + ((R \ R₀).card : ℤ) := by
      intro R₀ hR₀_sub _
      -- `S'.psiPotential R ≤ S_norm.psiPotential R + 2`, and `S'.eLive R₀ ≤ S'.eLive R + |R \ R₀|`!
      have hspec' := S_norm.createPair_spec hcn vL vR hvL_n hvR_n hne
      have hlive' : S'.liveVars = S_norm.liveVars := by
        unfold liveVars
        have hb' : S'.baseVars = S_norm.baseVars := rfl
        rw [hb', hu0']
      have helive_R : S'.eLive R = S_norm.eLive R := by
        unfold eLive quotLiveSpace
        have heq' : S'.eqRowSpace = S_norm.eqRowSpace := rfl
        rw [hlive', heq']
      have hkfree' : S'.kFree = S_norm.kFree := by
        unfold kFree rk0 rkOn
        have heq' : S'.eqRowSpace = S_norm.eqRowSpace := rfl
        rw [hu0', heq']
      have hnp' : S'.numPairs = S_norm.numPairs + 1 := hspec'.2.2.2.2.1
      have heff' : S'.effDim + 1 = S_norm.effDim := hspec'.2.2.2.2.2.1
      have hpart1 := S_norm.kFree_add_rAct_add_numPairs
      have hpart2 := S'.kFree_add_rAct_add_numPairs
      have hqhf_le : S_norm.qHomFree ≤ S'.qHomFree := by
        unfold qHomFree
        refine Finset.card_le_card fun q hq => ?_
        rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, hqz⟩
        rcases Finset.mem_filter.mp hq_hp with ⟨hq_pv, hlt_q⟩
        have hq_ne_L : q ≠ vL := fun h => (Finset.mem_sdiff.mp hvL_n).2 (h ▸ hq_pv)
        have hq_ne_R : q ≠ vR := fun h => (Finset.mem_sdiff.mp hvR_n).2 (h ▸ hq_pv)
        have hpart_q : S'.partner q = S_norm.partner q := by
          dsimp [S', createPair]; simp [hq_ne_L, hq_ne_R]
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq_pv),
            hpart_q.symm ▸ hlt_q⟩, hd1, hpart_q.symm ▸ hd2, ?_⟩
        intro y hy
        have hy_old : y ∈ S_norm.quotLiveSpace S_norm.u0Vars := by
          unfold quotLiveSpace at hy ⊢
          have heq' : S'.eqRowSpace = S_norm.eqRowSpace := rfl
          rwa [hlive', hu0', heq'] at hy
        rw [hpart_q]
        exact hqz y hy_old
      have helive_R₀ : S'.eLive R₀ ≤ S'.eLive R + (R \ R₀).card :=
        S'.eLive_le_add_card_sdiff hR₀_sub (hu0' ▸ hsn.1)
      have hgv' : S'.gateVars = S_norm.gateVars := rfl
      have hqb1 := S_norm.qHomFree_le_numPairs
      have hqb2 := S'.qHomFree_le_numPairs
      unfold psiPotential
      rw [hgv']
      omega
    -- Now branch on 0-ejection / 1-ejection / general 2-ejection hypothesis:
    let f₂ : ℕ → ℕ →₀ ZMod 2 := fun w => projOn S₂.cheapCoords (S₂.wireImpulse w)
    let L : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) :=
      projOn ((S₂.cheapCoords.erase vL).erase vR)
    have hLf₂ : ∀ w ∈ R, L (f₂ w) = projOn S'.cheapCoords (S'.wireImpulse w) := by
      intro w hwR
      have hw_base₂ : w ∈ S₂.baseVars := S₂.u0Vars_subset_baseVars (hs₂.1 hwR)
      rw [hcheap', himp' w hw_base₂]
      ext z
      simp only [L, f₂, projOn_apply]
      by_cases hzer : z ∈ (S₂.cheapCoords.erase vL).erase vR
      · have hzc₂ : z ∈ S₂.cheapCoords :=
          Finset.erase_subset vL _ (Finset.erase_subset vR _ hzer)
        simp [hzer, hzc₂]
      · simp [hzer]
    have hvL_c₂ : vL ∈ S₂.cheapCoords := by
      rcases Finset.mem_sdiff.mp hvL₂ with ⟨hp, hnpv⟩
      exact Finset.mem_sdiff.mpr ⟨hp, fun hba => hnpv (Finset.mem_filter.mp hba).1⟩
    have hvR_c₂ : vR ∈ S₂.cheapCoords := by
      rcases Finset.mem_sdiff.mp hvR₂ with ⟨hp, hnpv⟩
      exact Finset.mem_sdiff.mpr ⟨hp, fun hba => hnpv (Finset.mem_filter.mp hba).1⟩
    by_cases hdisj :
        ∀ α β : ZMod 2,
          α • projOn S.cheapCoords (S.wireImpulse vL) +
            β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R →
          α = 0 ∧ β = 0
    · -- 0 ejections (`R₀ = R`):
      have hspan'_R : S'.CheapSpanIndep R := by
        refine ⟨hu0' ▸ hsn.1, ?_⟩
        have hfun :
            (fun x : R => projOn S'.cheapCoords (S'.wireImpulse x.1)) =
            (fun x : R => L (f₂ x.1)) := by
          ext x z
          rw [hLf₂ x.1 x.2]
        rw [hfun, (linearIndependent_finset_iff (fun w => L (f₂ w)))]
        intro c hsum w₀ hw₀
        have hker_c : L (∑ w ∈ R, c w • f₂ w) = 0 := by
          rw [map_sum]; simpa only [map_smul] using hsum
        have hcomb := ker_projOn_erase_pair_eq_linear_comb S S₂ hspan.1 hvL hvR hne
          hb₂ hpar_sub₂ hba₂ heq₂ c hker_c
        let α := ∑ w ∈ R, c w * S₂.wireImpulse w vL
        let β := ∑ w ∈ R, c w * S₂.wireImpulse w vR
        have hmem_W :
            α • projOn S.cheapCoords (S.wireImpulse vL) +
              β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R :=
          (S.mem_cheapSpanSpace_iff_exists_sum R _).mpr ⟨c, hcomb⟩
        rcases hdisj α β hmem_W with ⟨hα0, hβ0⟩
        have hu_zero : (∑ w ∈ R, c w • f₂ w) = 0 := by
          ext z
          simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, f₂, projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hzc₂ : z ∈ S₂.cheapCoords
          · simp only [hzc₂, ↓reduceIte]
            by_cases hzL : z = vL
            · subst hzL; exact hα0
            · by_cases hzR : z = vR
              · subst hzR; exact hβ0
              · have hzer : z ∈ (S₂.cheapCoords.erase vL).erase vR :=
                  Finset.mem_erase.mpr ⟨hzR, Finset.mem_erase.mpr ⟨hzL, hzc₂⟩⟩
                have hLz : (L (∑ w ∈ R, c w • f₂ w)) z = 0 := by rw [hker_c]; rfl
                rw [projOn_apply] at hLz
                simp only [hzer, ↓reduceIte, Finsupp.coe_finsetSum, Finsupp.coe_smul,
                  Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f₂, projOn_apply, hzc₂] at hLz
                exact hLz
          · simp [hzc₂]
        exact (linearIndependent_finset_iff f₂).mp hs₂.2 c hu_zero w₀ hw₀
      refine ⟨R, Finset.Subset.refl R, by simp, fun _ => rfl, fun _ => by simp,
        hc', hspan'_R, hpsi_for_any R (Finset.Subset.refl R) hspan'_R, hmeas'⟩
    · by_cases hnot_both :
          ¬ (projOn S.cheapCoords (S.wireImpulse vL) ∈ S.cheapSpanSpace R ∧
            projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R)
      · -- `≤ 1` ejection:
        rcases exists_unique_coeff_of_not_both_mem_submodule (S.cheapSpanSpace R)
            (projOn S.cheapCoords (S.wireImpulse vL))
            (projOn S.cheapCoords (S.wireImpulse vR)) hnot_both with
          ⟨α₀, β₀, huniq⟩
        let v₀ : ℕ →₀ ZMod 2 := α₀ • Finsupp.single vL 1 + β₀ • Finsupp.single vR 1
        rcases exists_subset_linearIndependent_of_ker_le_singleton f₂ hs₂.2 L v₀
            (fun u hu_span hLu => by
              have hu_mem_f₂ :
                  ∃ c : ℕ → ZMod 2, (∑ w ∈ R, c w • f₂ w) = u := by
                refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
                · rintro _ ⟨⟨w, hwR⟩, rfl⟩
                  dsimp only
                  refine ⟨fun z => if z = w then 1 else 0, ?_⟩
                  rw [← Finset.insert_erase hwR, Finset.sum_insert (Finset.notMem_erase w R)]
                  simp only [↓reduceIte, one_smul]
                  have h0 : ∑ z ∈ R.erase w, (if z = w then (1 : ZMod 2) else 0) • f₂ z = 0 := by
                    refine Finset.sum_eq_zero fun z hz => ?_
                    simp [(Finset.mem_erase.mp hz).1]
                  rw [h0, add_zero]
                · exact ⟨fun _ => 0, by simp⟩
                · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
                  refine ⟨fun z => c₁ z + c₂ z, ?_⟩
                  rw [← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun z _ => add_smul (c₁ z) (c₂ z) _
                · rintro a x _ ⟨c, rfl⟩
                  refine ⟨fun z => a * c z, ?_⟩
                  rw [Finset.smul_sum]
                  exact Finset.sum_congr rfl fun z _ => by rw [mul_smul]
              rcases hu_mem_f₂ with ⟨c, rfl⟩
              have hcomb := ker_projOn_erase_pair_eq_linear_comb S S₂ hspan.1 hvL hvR hne
                hb₂ hpar_sub₂ hba₂ heq₂ c hLu
              let α := ∑ w ∈ R, c w * S₂.wireImpulse w vL
              let β := ∑ w ∈ R, c w * S₂.wireImpulse w vR
              have hmem_W :
                  α • projOn S.cheapCoords (S.wireImpulse vL) +
                    β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R :=
                (S.mem_cheapSpanSpace_iff_exists_sum R _).mpr ⟨c, hcomb⟩
              have hu_supp :
                  (∑ w ∈ R, c w • f₂ w) = α • Finsupp.single vL 1 + β • Finsupp.single vR 1 := by
                ext z
                simp only [Finsupp.coe_finsetSum, Finsupp.coe_add, Finsupp.coe_smul,
                  Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₂, projOn_apply]
                by_cases hzc₂ : z ∈ S₂.cheapCoords
                · simp only [hzc₂, ↓reduceIte]
                  by_cases hzL : z = vL
                  · subst hzL
                    simp only [Finsupp.single_eq_same, mul_one, Finsupp.single_eq_of_ne hne,
                      mul_zero, add_zero]
                    rfl
                  · by_cases hzR : z = vR
                    · subst hzR
                      simp only [Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero, zero_add,
                        Finsupp.single_eq_same, mul_one]
                      rfl
                    · simp only [Finsupp.single_eq_of_ne hzL,
                        Finsupp.single_eq_of_ne hzR, mul_zero, add_zero]
                      have hzer : z ∈ (S₂.cheapCoords.erase vL).erase vR :=
                        Finset.mem_erase.mpr ⟨hzR, Finset.mem_erase.mpr ⟨hzL, hzc₂⟩⟩
                      have hLz : (L (∑ w ∈ R, c w • f₂ w)) z = 0 := by rw [hLu]; rfl
                      rw [projOn_apply] at hLz
                      simp only [hzer, ↓reduceIte, Finsupp.coe_finsetSum, Finsupp.coe_smul,
                        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f₂, projOn_apply, hzc₂] at hLz
                      exact hLz
                · have hneL : z ≠ vL := fun h => hzc₂ (h ▸ hvL_c₂)
                  have hneR : z ≠ vR := fun h => hzc₂ (h ▸ hvR_c₂)
                  simp [hzc₂, Finsupp.single_eq_of_ne hneL, Finsupp.single_eq_of_ne hneR]
              rcases huniq α β hmem_W with ⟨hα0, hβ0⟩ | ⟨hα, hβ⟩
              · left; rw [hu_supp, hα0, hβ0]; simp
              · right; rw [hu_supp, hα, hβ]) with
          ⟨R₁, hR₁_sub, hR₁_card, hli_R₁⟩
        have hspan'_R₁ : S'.CheapSpanIndep R₁ := by
          refine ⟨Finset.Subset.trans hR₁_sub (hu0' ▸ hsn.1), ?_⟩
          have hfun :
              (fun x : R₁ => projOn S'.cheapCoords (S'.wireImpulse x.1)) =
              (fun x : R₁ => L (f₂ x.1)) := by
            ext x z
            rw [hLf₂ x.1 (hR₁_sub x.2)]
          rw [hfun]; exact hli_R₁
        refine ⟨R₁, hR₁_sub, le_trans hR₁_card (by omega),
          fun h => (hdisj h).elim, fun _ => hR₁_card,
          hc', hspan'_R₁, hpsi_for_any R₁ hR₁_sub hspan'_R₁, hmeas'⟩
      · -- Unconditional `≤ 2` ejections:
        refine ⟨R₂, hR₂_sub, hR₂_card,
          fun h => (hdisj h).elim, fun h => (hnot_both h).elim,
          hc', hs'_R₂, hpsi'_R₂, hmeas'⟩
  rcases hR_choice with
    ⟨R₀, hR₀_sub, hR₀_le2, hR₀_eq, hR₀_le1, hc', hs'_R₀, hpsi'_R₀, hmeas'⟩
  -- Delete `{g} ∪ S'.gateChildren g` via `deletePureAndConstGates_exists` (`K₀ = {g}`, `K_pin = ∅`):
  have hg' : g ∈ S'.gateVars := hgvn ▸ hg₂
  have hK₀_val :
      ∀ z ∈ ({g} : Finset ℕ), ∃ γ₀ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S'.inPairZeroSet u → S'.evalVar u z = γ₀ := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    refine ⟨γ, fun u hu => ?_⟩
    rw [S'.evalVar_gate u hg']
    have hgl' : (S'.gates g).left = some vL := (hpinsn g).1.trans hl₂
    have hgr' : (S'.gates g).right = some vR := (hpinsn g).2.trans hr₂
    have hgob' : (S'.gates g).op = (S_norm.gates g).op := rfl
    rw [hgl', hgr', hgob']
    dsimp [evalOpt]
    rw [hopn (S'.evalVar u vL) (S'.evalVar u vR)]
    have hvL_par' : vL ∈ S'.params := (Finset.mem_sdiff.mp hvL_n).1
    have hvR_par' : vR ∈ S'.params := (Finset.mem_sdiff.mp hvR_n).1
    rw [S'.evalVar_param u hvL_par', S'.evalVar_param u hvR_par']
    have hvL_pv' : vL ∈ S'.pairedVars := Finset.mem_insert_self vL _
    have hpart_L' : S'.partner vL = vR := by dsimp [S', createPair]; simp
    have hprod0 : u vL * u vR = 0 := hpart_L' ▸ hu vL hvL_pv'
    rw [hprod0, zero_add]
  rcases S'.deletePureAndConstGates_exists hc' {g} ∅
      (Finset.singleton_subset_iff.mpr hg') hK₀_val
      (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim) with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃, hgv₃, hcard₃, hdeg0₃, _, hmeas_le₃, _⟩
  rcases psiPotential_sub_gates_le_of_same_base_sub_eqRow S' S₃ R₀ hpar₃ hpv₃
      (fun p _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃ with
    ⟨_, _, hs₃_fn, _, _, _, hpsi_diff₃⟩
  have hch_g_eq : S'.gateChildren g = S.gateChildren g := by
    change S_norm.gateChildren g = S.gateChildren g
    rw [hchn g]
    ext w
    simp [gateChildren, hgv₂, hgates₂]
  have hKall_eq :
      (({g} : Finset ℕ) ∪ ∅ ∪ ({g} : Finset ℕ).biUnion S'.gateChildren) =
        {g} ∪ S.gateChildren g := by
    simp [hch_g_eq]
  have hgv'_eq : S'.gateVars = S.gateVars := hgvn.trans hgv₂
  rw [hKall_eq] at hgv₃ hcard₃
  rw [hgv'_eq] at hgv₃
  have hs₃ : S₃.CheapSpanIndep R₀ :=
    hs₃_fn (fun w hw => himp₃ w (S'.u0Vars_subset_baseVars (hs'_R₀.1 hw))) hs'_R₀
  have hmeas_lt₃ : S₃.fullMeasure < S.fullMeasure := by
    refine lt_of_le_of_lt hmeas_le₃ ?_
    rw [← hm₂, ← hmn]
    exact hmeas'
  refine ⟨S₃, R₀, hR₀_sub, hR₀_le2, hR₀_eq, hR₀_le1, hc₃, hs₃, hgv₃, ?_, hmeas_lt₃⟩
  have _ := hp₂
  have _ := hpn
  omega

/-- **Subspace-Disjoint Zero-Ejection Minimal-Gate Pair Creation
(`disjointSpanCreatePair_psi_step`)**:
whenever a non-output minimal nonlinear gate `g ∈ S.gateVars` (`anfQuad = 1`,
`(S.gateChildren g).Nonempty`) reads `vL, vR ∈ S.baseVars` with `𝔽₂`-linearly independent
`unpairedParams`-impulses whose `cheapCoords`-impulse plane intersects `S.cheapSpanSpace R` only at
`0`, `generalCreatePair_of_cheapSpan_psi_step` preserves `R` with **zero** ejections and achieves
`S₃.psiPotential R ≤ S.psiPotential R` (`ΔΨ ≤ 0`) regardless of `gateOutDeg vL` and
`gateOutDeg vR`. -/
theorem disjointSpanCreatePair_psi_step {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars) (hch_g : (S.gateChildren g).Nonempty)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR))
    (hdisj :
      ∀ α β : ZMod 2,
        α • projOn S.cheapCoords (S.wireImpulse vL) +
          β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R →
        α = 0 ∧ β = 0) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep R ∧
      S₃.psiPotential R ≤ S.psiPotential R ∧
      S₃.fullMeasure < S.fullMeasure := by
  rcases S.generalCreatePair_of_cheapSpan_psi_step R hcomp hspan hg hquad hl hr hvL hvR
      hL_ne0 hR_ne0 hLR_ne with
    ⟨S₃, R₀, _, _, hR₀_eq, _, hc₃, hs₃, _, hpsi₃, hmeas₃⟩
  have hEq : R₀ = R := hR₀_eq hdisj
  rw [hEq] at hs₃ hpsi₃
  have hg_not_ch : g ∉ S.gateChildren g := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hl_self | hr_self⟩
    · exact absurd ((S.gate_left_valid g hg g hl_self).2 hg) (Nat.lt_irrefl _)
    · exact absurd ((S.gate_right_valid g hg g hr_self).2 hg) (Nat.lt_irrefl _)
  have hcard_ge2 : 2 ≤ ({g} ∪ S.gateChildren g).card := by
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hg_not_ch]
    have hpos : 1 ≤ (S.gateChildren g).card := Finset.card_pos.mpr hch_g
    omega
  have hsdiff0 : (R \ R).card = 0 := by simp
  rw [hsdiff0] at hpsi₃
  exact ⟨S₃, hc₃, hs₃, by omega, hmeas₃⟩

/-- **One-Ejection Minimal-Gate Pair Creation (`oneEjectionCreatePair_psi_step`)**:
whenever a minimal nonlinear gate `g ∈ S.gateVars` (`anfQuad = 1`) reads `vL, vR ∈ S.baseVars` with
`𝔽₂`-linearly independent `unpairedParams`-impulses not both in `S.cheapSpanSpace R` and
`2 ≤ (S.gateChildren g).card` (so `{g} ∪ gateChildren g` eliminates `≥ 3` gates),
`generalCreatePair_of_cheapSpan_psi_step` ejects `≤ 1` element from `R` and achieves `ΔΨ ≤ 0`. -/
theorem oneEjectionCreatePair_psi_step {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars) (hch_ge2 : 2 ≤ (S.gateChildren g).card)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR))
    (hnot_both :
      ¬ (projOn S.cheapCoords (S.wireImpulse vL) ∈ S.cheapSpanSpace R ∧
        projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace R)) :
    ∃ (S₃ : FairSemiCircuit n) (R₀ : Finset ℕ),
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep R₀ ∧
      S₃.psiPotential R₀ ≤ S.psiPotential R ∧
      S₃.fullMeasure < S.fullMeasure := by
  rcases S.generalCreatePair_of_cheapSpan_psi_step R hcomp hspan hg hquad hl hr hvL hvR
      hL_ne0 hR_ne0 hLR_ne with
    ⟨S₃, R₀, hR₀_sub, _, _, hR₀_le1, hc₃, hs₃, _, hpsi₃, hmeas₃⟩
  have hle1 := hR₀_le1 hnot_both
  have hg_not_ch : g ∉ S.gateChildren g := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hl_self | hr_self⟩
    · exact absurd ((S.gate_left_valid g hg g hl_self).2 hg) (Nat.lt_irrefl _)
    · exact absurd ((S.gate_right_valid g hg g hr_self).2 hg) (Nat.lt_irrefl _)
  have hcard_ge3 : 3 ≤ ({g} ∪ S.gateChildren g).card := by
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hg_not_ch]
    omega
  exact ⟨S₃, R₀, hR₀_sub, hle1, hc₃, hs₃, by omega, hmeas₃⟩

/-- **Empty-Bank Two-Unpaired Minimal-Gate Saturation
(`psiCleanReduced_emptyBank_no_two_unpaired_minimal_gate`)**:
in any `Ψ`-clean-reduced empty-bank state `(S, ∅)` (`d + 1 ≤ S.effDim`), **no** minimal gate
`g ∈ S.gateVars` (`vL, vR ∈ S.baseVars`) has `𝔽₂`-linearly independent `unpairedParams`-impulses;
that is, on every minimal gate, either `vL`, `vR`, or `vL ⊕ vR` is purely supported on
`S.pairedVars`. -/
theorem psiCleanReduced_emptyBank_no_two_unpaired_minimal_gate {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsPsiCleanReduced ∅ f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) :
    projOn S.unpairedParams (S.wireImpulse vL) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vR) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vL) = projOn S.unpairedParams (S.wireImpulse vR) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hL_ne0, hR_ne0, hLR_ne⟩
  have hspan0 : S.CheapSpanIndep ∅ := S.cheapSpanIndep_empty
  have hquad : anfQuad (S.gates g).op = 1 :=
    S.psiCleanReduced_no_minimal_affine ∅ hcomp hspan0 hred hg
      (fun v hv => by rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL)
      (fun v hv => by rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR)
  have hg_ne_out : S.output.wire ≠ some g := by
    intro hout_g
    rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
      ⟨wOut', _, hout', hnonmin⟩
    have hgw : wOut' = g := Option.some.inj (hout'.symm.trans hout_g)
    subst hgw
    apply hnonmin
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL
    · rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR
  have hch_g : (S.gateChildren g).Nonempty :=
    S.psiCleanReduced_no_dead_gate ∅ hcomp hspan0 hred hg hg_ne_out
  have hL_cheap_ne0 : projOn S.cheapCoords (S.wireImpulse vL) ≠ 0 := by
    intro h0
    apply hL_ne0
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hz0 : (projOn S.cheapCoords (S.wireImpulse vL)) z = 0 := by rw [h0]; rfl
      rw [projOn_apply] at hz0
      simpa [hzu, hzc] using hz0
    · simp [hzu]
  have hR_cheap_ne0 : projOn S.cheapCoords (S.wireImpulse vR) ≠ 0 := by
    intro h0
    apply hR_ne0
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hz0 : (projOn S.cheapCoords (S.wireImpulse vR)) z = 0 := by rw [h0]; rfl
      rw [projOn_apply] at hz0
      simpa [hzu, hzc] using hz0
    · simp [hzu]
  have hLR_cheap_ne :
      projOn S.cheapCoords (S.wireImpulse vL) ≠ projOn S.cheapCoords (S.wireImpulse vR) := by
    intro hEq
    apply hLR_ne
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hzEq : (projOn S.cheapCoords (S.wireImpulse vL)) z =
          (projOn S.cheapCoords (S.wireImpulse vR)) z := by rw [hEq]
      rw [projOn_apply, projOn_apply] at hzEq
      simpa [hzu, hzc] using hzEq
    · simp [hzu]
  have hdisj0 :
      ∀ α β : ZMod 2,
        α • projOn S.cheapCoords (S.wireImpulse vL) +
          β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace ∅ →
        α = 0 ∧ β = 0 := by
    intro α β hmem
    rw [S.cheapSpanSpace_empty, Submodule.mem_bot] at hmem
    rcases zmod_two_eq_zero_or_one α with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one β with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at hmem
      exact (hR_cheap_ne0 hmem).elim
    · simp only [one_smul, zero_smul, add_zero] at hmem
      exact (hL_cheap_ne0 hmem).elim
    · simp only [one_smul] at hmem
      have hEq : projOn S.cheapCoords (S.wireImpulse vL) =
          projOn S.cheapCoords (S.wireImpulse vR) := by
        ext z
        have hz0 : (projOn S.cheapCoords (S.wireImpulse vL) +
            projOn S.cheapCoords (S.wireImpulse vR)) z = 0 := by rw [hmem]; rfl
        simp only [Finsupp.coe_add, Pi.add_apply] at hz0
        calc
          (projOn S.cheapCoords (S.wireImpulse vL)) z
              = ((projOn S.cheapCoords (S.wireImpulse vR)) z +
                  (projOn S.cheapCoords (S.wireImpulse vR)) z) +
                (projOn S.cheapCoords (S.wireImpulse vL)) z := by
                  rw [zmod_two_add_self, zero_add]
          _ = (projOn S.cheapCoords (S.wireImpulse vR)) z +
              ((projOn S.cheapCoords (S.wireImpulse vL)) z +
                (projOn S.cheapCoords (S.wireImpulse vR)) z) := by ring
          _ = (projOn S.cheapCoords (S.wireImpulse vR)) z := by rw [hz0, add_zero]
      exact (hLR_cheap_ne hEq).elim
  rcases S.disjointSpanCreatePair_psi_step ∅ hcomp hspan0 hg hch_g hquad hl hr hvL hvR
      hL_ne0 hR_ne0 hLR_ne hdisj0 with
    ⟨S₃, hc₃, hs₃, hpsi₃, hmeas₃⟩
  exact hred ⟨S₃, ∅, hc₃, hs₃, hpsi₃, hmeas₃⟩

/-- **Nonempty Active Pairs in `Ψ`-Clean-Reduced Empty-Bank States
(`psiCleanReduced_emptyBank_pairedVars_nonempty`)**:
every `Ψ`-clean-reduced state `(S, ∅)` computing a dimension-`d` affine disperser at
`d + 1 ≤ S.effDim` has at least one active pair (`S.pairedVars.Nonempty` and `1 ≤ S.numPairs`). -/
theorem psiCleanReduced_emptyBank_pairedVars_nonempty {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsPsiCleanReduced ∅ f) :
    S.pairedVars.Nonempty ∧ 1 ≤ S.numPairs := by
  rcases S.psiCleanReduced_minimal_gate_exists ∅ hdisp hcomp S.cheapSpanIndep_empty heff hred with
    ⟨_, _, gMin, vL, vR, _, _, hgMin, _, _, _, _, hl, hr, hvL, hvR, _,
      himpL_ne0, himpR_ne0, himpLR_ne, _⟩
  have hnot_emp : S.pairedVars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hunp_eq : S.unpairedParams = S.params := by
      unfold unpairedParams; rw [hemp, Finset.sdiff_empty]
    have hproj_id : ∀ v : ℕ, projOn S.params (S.wireImpulse v) = S.wireImpulse v := by
      intro v
      ext z
      rw [projOn_apply]
      by_cases hzp : z ∈ S.params
      · simp [hzp]
      · simp only [hzp, ↓reduceIte, S.wireImpulse_apply]
    rcases S.psiCleanReduced_emptyBank_no_two_unpaired_minimal_gate hdisp hcomp heff hred
        hgMin hl hr hvL hvR with h0L | h0R | hEq
    · rw [hunp_eq, hproj_id] at h0L; exact himpL_ne0 h0L
    · rw [hunp_eq, hproj_id] at h0R; exact himpR_ne0 h0R
    · rw [hunp_eq, hproj_id, hproj_id] at hEq; exact himpLR_ne hEq
  rcases hnot_emp with ⟨p, hp⟩
  have hne := Ne.symm (S.partner_ne p hp)
  have hhp_ne : S.halfPairs.Nonempty := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩⟩
    · refine ⟨S.partner p, Finset.mem_filter.mpr ⟨S.partner_mem p hp, ?_⟩⟩
      rw [S.partner_invol p hp]; exact hgt
  exact ⟨⟨p, hp⟩, Finset.card_pos.mpr hhp_ne⟩

/-! ## Section D: Two-Term Live Alias Deletion, Zero-Ejection Unpaired Constant Cascade, and Fan-In-2 DAG Constant-Closure Handshaking -/

/-- **Two-Term Live Alias Elimination (`deleteShortEquation_alias_psi_step`)**:
eliminates a 2-term live alias `S.eqTerms eElim = {vElim, p}` linking a live auxiliary wire
`vElim ∈ S.auxVars` (`1 ≤ S.gateOutDeg vElim`) to the `deg = 0` half `p ∈ S.pairedVars` of a
`(0, ≥ 1)` active pair (`S.gateOutDeg p = 0`, `1 ≤ S.gateOutDeg (S.partner p)`). Because
`deleteShortEquation` strictly reduces `eLive` by `1` (`S'.eLive R + 1 ≤ S.eLive R`) while moving
`{p, S.partner p}` into `S'.bothActivePairedVars`, whenever not both `single p 1` and
`single (S.partner p) 1` belong to `S.cheapSpanSpace R` (in particular whenever `R = ∅` or
`R ⊆ S.unpairedParams`), erasing `≤ 1` element `R₀ ⊆ R` preserves `S'.CheapSpanIndep R₀` and
achieves `S'.psiPotential R₀ ≤ S.psiPotential R` (`ΔΨ ≤ 0`) with `S'.fullMeasure < S.fullMeasure`. -/
theorem deleteShortEquation_alias_psi_step {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (eElim vElim p : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (htarget_mem : ∀ w ∈ (some p : Option ℕ), w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset (some p))
    (hdeg_v : 1 ≤ S.gateOutDeg vElim)
    (hp_pv : p ∈ S.pairedVars)
    (hdp0 : S.gateOutDeg p = 0)
    (hdr1 : 1 ≤ S.gateOutDeg (S.partner p))
    (hnot_both :
      ¬ (Finsupp.single p (1 : ZMod 2) ∈ S.cheapSpanSpace R ∧
        Finsupp.single (S.partner p) (1 : ZMod 2) ∈ S.cheapSpanSpace R)) :
    let S' := S.deleteShortEquation eElim vElim he hv (some p) htarget_mem htarget_eq
    ∃ R₀ : Finset ℕ,
      R₀ ⊆ R ∧
      (R \ R₀).card ≤ 1 ∧
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep R₀ ∧
      S'.u0Vars = S.u0Vars ∧
      S'.psiPotential R₀ ≤ S.psiPotential R ∧
      S'.fullMeasure < S.fullMeasure := by
  classical
  intro S'
  have hspec := S.deleteShortEquation_spec hcomp eElim vElim he hv (some p) htarget_mem htarget_eq
  rcases Finset.mem_inter.mp hv with ⟨hv_in, hv_aux⟩
  have hv_base : vElim ∈ S.baseVars := Finset.mem_union_right _ hv_aux
  have hv_not_u0 : vElim ∉ S.u0Vars := fun hu => by
    have hd0 := (Finset.mem_filter.mp hu).2; omega
  have hv_live : vElim ∈ S.liveVars := Finset.mem_sdiff.mpr ⟨hv_base, hv_not_u0⟩
  have hp_par : p ∈ S.params := S.paired_sub hp_pv
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp_pv
  let r := S.partner p
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp_pv
  have hr_par : r ∈ S.params := S.paired_sub hr_pv
  have hpr_ne : p ≠ r := Ne.symm (S.partner_ne p hp_pv)
  have hbase' : S'.baseVars = S.baseVars.erase vElim :=
    S.baseVars_deleteShortEquation eElim vElim he hv (some p) htarget_mem htarget_eq
  have hdeg_other : ∀ z, z ≠ vElim → z ≠ p → S'.gateOutDeg z = S.gateOutDeg z :=
    fun z hzv hzp =>
      S.gateOutDeg_deleteShortEquation_of_ne eElim vElim he hv (some p) htarget_mem htarget_eq
        hzv (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hzp)
  have hu0' : S'.u0Vars = S.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, hbase', Finset.mem_erase]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    rw [hpv']
    constructor
    · rintro ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz'⟩
      have hzp : z ≠ p := fun h => hnpv (h ▸ hp_pv)
      rw [hdeg_other z hzv hzp] at hdz'
      exact ⟨⟨hzb, hnpv⟩, hdz'⟩
    · rintro ⟨⟨hzb, hnpv⟩, hdz⟩
      have hzv : z ≠ vElim := fun h => by rw [h] at hdz; omega
      have hzp : z ≠ p := fun h => hnpv (h ▸ hp_pv)
      rw [hdeg_other z hzv hzp]
      exact ⟨⟨⟨hzv, hzb⟩, hnpv⟩, hdz⟩
  have hlive' : S'.liveVars = S.liveVars.erase vElim := by
    ext z
    simp only [liveVars, Finset.mem_sdiff, hbase', hu0', Finset.mem_erase]
    tauto
  have hdeg_p' : 1 ≤ S'.gateOutDeg p :=
    S.one_le_gateOutDeg_deleteShortEquation_target eElim vElim he hv p htarget_mem htarget_eq
      (Or.inl hdeg_v)
  have hr_ne_v : r ≠ vElim := fun h =>
    Finset.disjoint_left.mp S.disj_params_aux (h ▸ hr_par) hv_aux
  have hdeg_r' : S'.gateOutDeg r = S.gateOutDeg r := hdeg_other r hr_ne_v hpr_ne.symm
  have hba' : S'.bothActivePairedVars = insert p (insert r S.bothActivePairedVars) := by
    ext z
    simp only [bothActivePairedVars, Finset.mem_filter, Finset.mem_insert]
    have hpv' : S'.pairedVars = S.pairedVars := rfl
    have hpart' : S'.partner = S.partner := rfl
    rw [hpv', hpart']
    constructor
    · rintro ⟨hz_pv, hdz1', hdrz1'⟩
      by_cases hzp : z = p
      · exact Or.inl hzp
      · by_cases hzr : z = r
        · exact Or.inr (Or.inl hzr)
        · right; right
          have hzv : z ≠ vElim := fun h =>
            Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hz_pv) hv_aux
          have hrz_ne_v : S.partner z ≠ vElim := fun h =>
            Finset.disjoint_left.mp S.disj_params_aux
              (h ▸ S.paired_sub (S.partner_mem z hz_pv)) hv_aux
          have hrz_ne_p : S.partner z ≠ p := fun h => by
            have := congrArg S.partner h
            rw [S.partner_invol z hz_pv] at this
            exact hzr this
          rw [hdeg_other z hzv hzp] at hdz1'
          rw [hdeg_other (S.partner z) hrz_ne_v hrz_ne_p] at hdrz1'
          exact ⟨hz_pv, hdz1', hdrz1'⟩
    · rintro (rfl | rfl | ⟨hz_pv, hdz1, hdrz1⟩)
      · exact ⟨hp_pv, hdeg_p', by change 1 ≤ S'.gateOutDeg r; rw [hdeg_r']; exact hdr1⟩
      · refine ⟨hr_pv, ?_, ?_⟩
        · rw [hdeg_r']; exact hdr1
        · rw [S.partner_invol p hp_pv]; exact hdeg_p'
      · have hzp : z ≠ p := fun h => by subst h; omega
        have hzr : z ≠ r := fun h => by
          subst h
          rw [S.partner_invol p hp_pv] at hdrz1
          omega
        have hzv : z ≠ vElim := fun h =>
          Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hz_pv) hv_aux
        have hrz_ne_v : S.partner z ≠ vElim := fun h =>
          Finset.disjoint_left.mp S.disj_params_aux
            (h ▸ S.paired_sub (S.partner_mem z hz_pv)) hv_aux
        have hrz_ne_p : S.partner z ≠ p := fun h => by
          have := congrArg S.partner h
          rw [S.partner_invol z hz_pv] at this
          exact hzr this
        rw [hdeg_other z hzv hzp, hdeg_other (S.partner z) hrz_ne_v hrz_ne_p]
        exact ⟨hz_pv, hdz1, hdrz1⟩
  have hcheap' : S'.cheapCoords = (S.cheapCoords.erase p).erase r := by
    ext z
    have hp' : S'.params = S.params := rfl
    simp only [cheapCoords, hp', hba', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
      not_or]
    tauto
  have himp' := S.wireImpulse_deleteShortEquation eElim vElim he hv (some p) htarget_mem htarget_eq
  -- `p, r ∈ S.cheapCoords` because `S.gateOutDeg p = 0`:
  have hp_cheap : p ∈ S.cheapCoords := by
    refine Finset.mem_sdiff.mpr ⟨hp_par, fun hba => ?_⟩
    have hd1 := (Finset.mem_filter.mp hba).2.1
    omega
  have hr_cheap : r ∈ S.cheapCoords := by
    refine Finset.mem_sdiff.mpr ⟨hr_par, fun hba => ?_⟩
    have hd1 := (Finset.mem_filter.mp hba).2.2
    dsimp [r] at hd1
    rw [S.partner_invol p hp_pv] at hd1
    omega
  -- Choose `R₀ ⊆ R` with `(R \ R₀).card ≤ 1` and `S'.CheapSpanIndep R₀`:
  let f₀ : ℕ → ℕ →₀ ZMod 2 := fun w => projOn S.cheapCoords (S.wireImpulse w)
  let L : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (ℕ →₀ ZMod 2) := projOn ((S.cheapCoords.erase p).erase r)
  rcases exists_unique_coeff_of_not_both_mem_submodule (S.cheapSpanSpace R)
      (Finsupp.single p 1) (Finsupp.single r 1) hnot_both with
    ⟨α₀, β₀, huniq⟩
  let v₀ : ℕ →₀ ZMod 2 := α₀ • Finsupp.single p 1 + β₀ • Finsupp.single r 1
  rcases exists_subset_linearIndependent_of_ker_le_singleton f₀ hspan.2 L v₀
      (fun u hu_span hLu => by
        have hu_supp : u = (u p) • Finsupp.single p 1 + (u r) • Finsupp.single r 1 := by
          have hu_range : ∀ z ∉ S.cheapCoords, u z = 0 := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
            · rintro _ ⟨⟨w, _⟩, rfl⟩ z hzc
              dsimp [f₀]; rw [projOn_apply]; simp [hzc]
            · intro _ _; rfl
            · intro x y _ _ hx hy z hzc
              simp [hx z hzc, hy z hzc]
            · intro a x _ hx z hzc
              simp [hx z hzc]
          ext z
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hzc : z ∈ S.cheapCoords
          · by_cases hzp : z = p
            · subst hzp
              simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpr_ne]
            · by_cases hzr : z = r
              · subst hzr
                simp [Finsupp.single_eq_of_ne (Ne.symm hpr_ne), Finsupp.single_eq_same]
              · simp only [Finsupp.single_eq_of_ne hzp,
                  Finsupp.single_eq_of_ne hzr, mul_zero, add_zero]
                have hzer : z ∈ (S.cheapCoords.erase p).erase r :=
                  Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hzc⟩⟩
                have hLz : (L u) z = 0 := by rw [hLu]; rfl
                rw [projOn_apply] at hLz
                simpa [hzer] using hLz
          · have hzp : z ≠ p := fun h => hzc (h ▸ hp_cheap)
            have hzr : z ≠ r := fun h => hzc (h ▸ hr_cheap)
            simp [hu_range z hzc, Finsupp.single_eq_of_ne hzp,
              Finsupp.single_eq_of_ne hzr]
        have hmem_W :
            (u p) • Finsupp.single p 1 + (u r) • Finsupp.single r 1 ∈ S.cheapSpanSpace R :=
          hu_supp ▸ hu_span
        rcases huniq (u p) (u r) hmem_W with ⟨hα0, hβ0⟩ | ⟨hα, hβ⟩
        · left; rw [hu_supp, hα0, hβ0]; simp
        · right; rw [hu_supp, hα, hβ]) with
    ⟨R₀, hR₀_sub, hR₀_le1, hli_R₀⟩
  have hspan'_R₀ : S'.CheapSpanIndep R₀ := by
    refine ⟨Finset.Subset.trans hR₀_sub (hu0' ▸ hspan.1), ?_⟩
    have hfun :
        (fun x : R₀ => projOn S'.cheapCoords (S'.wireImpulse x.1)) =
        (fun x : R₀ => L (f₀ x.1)) := by
      ext x z
      have hx_base' : x.1 ∈ S'.baseVars :=
        S'.u0Vars_subset_baseVars (hu0' ▸ hspan.1 (hR₀_sub x.2))
      rw [hcheap', himp' x.1 hx_base']
      simp only [L, f₀, projOn_apply]
      by_cases hzer : z ∈ (S.cheapCoords.erase p).erase r
      · have hzc : z ∈ S.cheapCoords :=
          Finset.erase_subset p _ (Finset.erase_subset r _ hzer)
        simp [hzer, hzc]
      · simp [hzer]
    rw [hfun]; exact hli_R₀
  -- Accounting on `rk0`, `kFree`, `rAct`, `qHomFree`, and `S'.eLive R + 1 ≤ S.eLive R`:
  have heqSpace' : S'.eqRowSpace = S.eqRowSpace ⊓ LinearMap.ker (projOn {vElim}) :=
    S.eqRowSpace_deleteShortEquation eElim vElim he hv (some p) htarget_mem htarget_eq
  have htarget_ne : ∀ w ∈ (some p : Option ℕ), w ≠ vElim := fun w hw =>
    (Finset.mem_erase.mp (htarget_mem w hw)).1
  have heElim_row : S.eqRow eElim = substTargetVec vElim (some p) :=
    S.eqRow_eq_substTargetVec_of_short hv_in htarget_ne htarget_eq
  have heElim_mem : S.eqRow eElim ∈ S.eqRowSpace :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem S.eqRow he))
  have heElim_u0_zero : ∀ u ∈ S.u0Vars, S.eqRow eElim u = 0 := by
    intro u hu
    have huv : u ≠ vElim := fun h => hv_not_u0 (h ▸ hu)
    have hut : ∀ t ∈ (some p : Option ℕ), u ≠ t := fun t ht h => by
      simp only [Option.mem_def, Option.some.injEq] at ht
      subst ht; exact hp_not_u0 (h ▸ hu)
    rw [heElim_row]
    exact substTargetVec_apply_of_ne vElim (some p) huv hut
  have hrk0_eq : S'.rk0 = S.rk0 := by
    have hsub_eq : S'.eqRowSpace.map (projOn S'.u0Vars) = S.eqRowSpace.map (projOn S.u0Vars) := by
      rw [hu0']
      apply le_antisymm
      · rw [heqSpace']; exact Submodule.map_mono inf_le_left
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
        simp only [projOn_apply, v', Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        by_cases hqu : q ∈ S.u0Vars
        · simp [hqu, heElim_u0_zero q hqu]
        · simp [hqu]
    unfold rk0 rkOn; rw [hsub_eq]
  have hkfree_eq : S'.kFree = S.kFree := by
    unfold kFree; rw [hu0', hrk0_eq]
  have hract_eq : S'.rAct = S.rAct := by
    have h1 := S'.kFree_add_rAct_add_numPairs
    have h2 := S.kFree_add_rAct_add_numPairs
    have hnp : S'.numPairs = S.numPairs := rfl
    have heff : S'.effDim = S.effDim := hspec.2.1
    omega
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
      have hsing_ne : Finsupp.single vElim (1 : ZMod 2) ≠ 0 :=
        Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : 1 = Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ({Finsupp.single vElim (1 : ZMod 2)} : Set (ℕ →₀ ZMod 2))) :=
        (finrank_span_singleton hsing_ne).symm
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
    refine Finset.card_le_card fun q hq => ?_
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hdq0, hdrq0, hqz⟩
    rcases Finset.mem_filter.mp hq_hp with ⟨hq_pv, hlt_q⟩
    have hqv : q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (h ▸ S.paired_sub hq_pv) hv_aux
    have hrqv : S.partner q ≠ vElim := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux
        (h ▸ S.paired_sub (S.partner_mem q hq_pv)) hv_aux
    have hqp : q ≠ p := fun h => by subst h; omega
    have hrqp : S.partner q ≠ p := fun h => by
      have := congrArg S.partner h
      rw [S.partner_invol q hq_pv] at this
      subst this; omega
    refine Finset.mem_filter.mpr ⟨hq_hp, ?_, ?_, ?_⟩
    · rw [hdeg_other q hqv hqp]; exact hdq0
    · change S'.gateOutDeg (S.partner q) = 0
      rw [hdeg_other (S.partner q) hrqv hrqp]; exact hdrq0
    · intro y hy'
      exact hqz y (hquot_sub S.u0Vars (hu0' ▸ hy'))
  have helive_R₀ : S'.eLive R₀ ≤ S'.eLive R + (R \ R₀).card :=
    S'.eLive_le_add_card_sdiff hR₀_sub (hu0' ▸ hspan.1)
  have hgv' : S'.gateVars = S.gateVars := rfl
  have hnp' : S'.numPairs = S.numPairs := rfl
  have hqb1 := S.qHomFree_le_numPairs
  have hqb2 := S'.qHomFree_le_numPairs
  have hpsi_le : S'.psiPotential R₀ ≤ S.psiPotential R := by
    unfold psiPotential
    rw [hgv', hnp', hkfree_eq, hract_eq]
    omega
  have hmeas_lt : S'.fullMeasure < S.fullMeasure := by
    unfold fullMeasure
    have heff : S'.effDim = S.effDim := hspec.2.1
    have hstep : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2
    omega
  exact ⟨R₀, hR₀_sub, hR₀_le1, hspec.1, hspan'_R₀, hu0', hpsi_le, hmeas_lt⟩

/-- **Exact Arity-`3` Equation Invariant in `Ψ`-Clean-Reduced States Without `cheapSpanSpace` Pair
Saturation (`psiCleanReduced_eqTerms_card_three_of_no_pair_in_cheapSpan`)**:
whenever no `(0, ≥ 1)` pair `{p, S.partner p}` has both `single p 1` and `single (S.partner p) 1` in
`S.cheapSpanSpace R` (in particular whenever `R = ∅`), **every** equation `e ∈ S.eqIds` in a
`Ψ`-clean-reduced state `(S, R)` has exact arity `(S.eqTerms e).card = 3`. -/
theorem psiCleanReduced_eqTerms_card_three_of_no_pair_in_cheapSpan {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    (hred : S.IsPsiCleanReduced R f)
    (hno_pair : ∀ p ∈ S.pairedVars,
      S.gateOutDeg p = 0 → 1 ≤ S.gateOutDeg (S.partner p) →
      ¬ (Finsupp.single p (1 : ZMod 2) ∈ S.cheapSpanSpace R ∧
        Finsupp.single (S.partner p) (1 : ZMod 2) ∈ S.cheapSpanSpace R))
    {e : ℕ} (he : e ∈ S.eqIds) :
    (S.eqTerms e).card = 3 := by
  rcases S.psiCleanReduced_eqTerms_three_or_alias R hcomp hspan hred he with
    h3 | ⟨v, p, hv_aux, hdeg_v, hp_pv, hdp0, hdr1, heq_vp⟩
  · exact h3
  · have hv_ne_p : v ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hp_pv) (h ▸ hv_aux)
    have hv_inter : v ∈ S.eqTerms e ∩ S.auxVars :=
      Finset.mem_inter.mpr ⟨by rw [heq_vp]; exact Finset.mem_insert_self v {p}, hv_aux⟩
    have her_eq : (S.eqTerms e).erase v = optToFinset (some p) := by
      rw [heq_vp, Finset.erase_insert (by simp [hv_ne_p])]
      rfl
    have htar_mem : ∀ w ∈ (some p : Option ℕ), w ∈ (S.eqTerms e).erase v := by
      intro w hw
      simp only [Option.mem_def, Option.some.injEq] at hw
      subst hw
      rw [her_eq]; exact Finset.mem_singleton_self p
    rcases S.deleteShortEquation_alias_psi_step R hcomp hspan e v p he hv_inter htar_mem her_eq
        hdeg_v hp_pv hdp0 hdr1 (hno_pair p hp_pv hdp0 hdr1) with
      ⟨R₀, _, _, hc', hs', _, hp', hm'⟩
    exact (hred ⟨_, R₀, hc', hs', hp', hm'⟩).elim

/-- In any `Ψ`-clean-reduced empty-bank state `(S, ∅)`, every equation `e ∈ S.eqIds` has exact
arity `(S.eqTerms e).card = 3`. -/
theorem psiCleanReduced_emptyBank_eqTerms_card_three {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsPsiCleanReduced ∅ f)
    {e : ℕ} (he : e ∈ S.eqIds) :
    (S.eqTerms e).card = 3 := by
  refine S.psiCleanReduced_eqTerms_card_three_of_no_pair_in_cheapSpan ∅ hcomp
    S.cheapSpanIndep_empty hred (fun p _ _ _ ⟨hp_in, _⟩ => ?_) he
  rw [S.cheapSpanSpace_empty, Submodule.mem_bot] at hp_in
  exact Finsupp.single_ne_zero.mpr one_ne_zero hp_in

/-- **Quotient-Coset Unpaired Constant Specialization + Two-Phase Cascade
(`fixUnpairedConst_cascade_psi_step`)**:
for any active wire `v ∈ S.baseVars` (`1 ≤ S.gateOutDeg v`) with
`projOn S.unpairedParams (S.wireImpulse v) ≠ 0` and any `c : ZMod 2`, swapping `v` into
`unpairedParams` (if `v ∈ S.auxVars`), running `fixUnpairedConst v c`, and deleting
`K_all := K₀ ∪ K_pin ∪ K₀.biUnion gateChildren` yields `(S₃, R₀)` with `R₀ ⊆ R`,
`(R \ R₀).card ≤ 1` (`R₀ = R` — **zero** ejections — whenever
`projOn S.cheapCoords (S.wireImpulse v) ∉ S.cheapSpanSpace R`), `S₃.CheapSpanIndep R₀`,
`S₃.psiPotential R₀ + |K_all| ≤ S.psiPotential R + 5 + |R \ R₀|`, and
`S₃.fullMeasure < S.fullMeasure`. -/
theorem fixUnpairedConst_cascade_psi_step {n : ℕ}
    (S : FairSemiCircuit n) (R : Finset ℕ)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hspan : S.CheapSpanIndep R)
    {v : ℕ} (hv : v ∈ S.baseVars) (hdeg_v : 1 ≤ S.gateOutDeg v)
    (hv_ne0 : projOn S.unpairedParams (S.wireImpulse v) ≠ 0) (c : ZMod 2) :
    ∃ (S₁ : FairSemiCircuit n),
      S₁.ComputesOnPairs f ∧
      S₁.CheapSpanIndep R ∧
      S₁.psiPotential R = S.psiPotential R ∧
      S₁.fullMeasure = S.fullMeasure ∧
      S₁.gateVars = S.gateVars ∧
      S₁.gates = S.gates ∧
      S₁.output = S.output ∧
      ∃ hv₁ : v ∈ S₁.unpairedParams,
        let S_fix := S₁.fixUnpairedConst v hv₁ c
        ∀ (K₀ K_pin : Finset ℕ),
          K₀ ⊆ S_fix.gateVars →
          (∀ g ∈ K₀, ∃ γ : ZMod 2,
            ∀ u : ℕ → ZMod 2, S_fix.inPairZeroSet u → S_fix.evalVar u g = γ) →
          K_pin ⊆ S_fix.gateVars →
          (∀ g ∈ K_pin, (S_fix.gates g).left = none ∨ (S_fix.gates g).right = none) →
          let K_all := K₀ ∪ K_pin ∪ K₀.biUnion S_fix.gateChildren
          ∃ (S₃ : FairSemiCircuit n) (R₀ : Finset ℕ),
            R₀ ⊆ R ∧
            (R \ R₀).card ≤ 1 ∧
            (projOn S.cheapCoords (S.wireImpulse v) ∉ S.cheapSpanSpace R → R₀ = R) ∧
            S₃.ComputesOnPairs f ∧
            S₃.CheapSpanIndep R₀ ∧
            S₃.psiPotential R₀ + (K_all.card : ℤ) ≤
              S.psiPotential R + 5 + ((R \ R₀).card : ℤ) ∧
            S₃.fullMeasure < S.fullMeasure := by
  classical
  have hex_x : ∃ x ∈ S.unpairedParams, S.wireImpulse v x = 1 := by
    by_contra hno
    push Not at hno
    apply hv_ne0
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · simp only [hzu, ↓reduceIte]
      rcases zmod_two_eq_zero_or_one (S.wireImpulse v z) with h0 | h1
      · exact h0
      · exact (hno z hzu h1).elim
    · simp [hzu]
  rcases hex_x with ⟨x, hx_unp, hxv1⟩
  have hstep₁ :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.CheapSpanIndep R ∧
        S₁.psiPotential R = S.psiPotential R ∧
        S₁.fullMeasure = S.fullMeasure ∧
        S₁.gateVars = S.gateVars ∧
        S₁.gates = S.gates ∧
        S₁.output = S.output ∧
        S₁.baseVars = S.baseVars ∧
        S₁.params ⊆ insert v S.params ∧
        S₁.bothActivePairedVars = S.bothActivePairedVars ∧
        S₁.eqRowSpace = S.eqRowSpace ∧
        S₁.u0Vars = S.u0Vars ∧
        v ∈ S₁.unpairedParams := by
    rcases Finset.mem_union.mp hv with hv_par | hv_aux
    · have hv_eq_x : v = x := by
        have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
        rw [S.wireImpulse_apply] at hxv1
        simp only [hx_par, hv_par, ↓reduceIte] at hxv1
        by_contra hneq
        simp [Ne.symm hneq] at hxv1
      subst hv_eq_x
      exact ⟨S, hcomp, hspan, rfl, rfl, rfl, rfl, rfl, rfl,
        Finset.subset_insert v S.params, rfl, rfl, rfl, hx_unp⟩
    · have hv_not_par : v ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
      have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      have hdep_x : S.homImpulse x v = 1 := by
        rw [S.wireImpulse_apply] at hxv1
        simpa [hx_par, hv_not_par, hv_aux] using hxv1
      rcases S.swapParamAux_psi_eq R hcomp x v hx_unp hv_aux hdep_x with
        ⟨hc₁, hs₁, hp₁, hm₁⟩
      let S₁ := S.swapParamAux x v hx_unp hv_aux hdep_x
      have hv_unp₁ : v ∈ S₁.unpairedParams :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v _,
          fun hpv => hv_not_par (S.paired_sub hpv)⟩
      have hb₁ : S₁.baseVars = S.baseVars := by
        ext z
        simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx; simp [hx_par]
        · by_cases hzv : z = v
          · subst hzv; simp [hv_aux]
          · simp [hzx, hzv]
      exact ⟨S₁, hc₁, hs₁ hspan, hp₁, hm₁, rfl, rfl, rfl, hb₁,
        Finset.insert_subset_insert v (Finset.erase_subset x S.params),
        rfl, rfl, (S.u0Vars_swapParamAux x v hx_unp hv_aux hdep_x).1, hv_unp₁⟩
  rcases hstep₁ with
    ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hb₁, hpar_sub₁, hba₁, heq₁, hu0₁, hv₁⟩
  refine ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hv₁, ?_⟩
  intro S_fix K₀ K_pin hK₀_sub hK₀_val hKpin_sub hKpin_const K_all
  have hdeg_v₁ : 1 ≤ S₁.gateOutDeg v := by
    have hsame : S₁.gateOutDeg v = S.gateOutDeg v := by
      unfold gateOutDeg; rw [hgv₁, hgates₁, hout₁]
    rw [hsame]; exact hdeg_v
  rcases S₁.fixUnpairedConst_psi_raw R hc₁ hs₁ v hv₁ hdeg_v₁ c with
    ⟨R₁, hR₁_sub, hR₁_le1, hc_f, hs_f_R₁, hu0_f, hkfree_f, hract_f, hpsi_f_R₁, hmeas_f⟩
  -- When `projOn S.cheapCoords (S.wireImpulse v) ∉ S.cheapSpanSpace R`, 0 ejections (`R₀ = R`):
  have hR_choice :
      ∃ R₀ : Finset ℕ,
        R₀ ⊆ R ∧
        (R \ R₀).card ≤ 1 ∧
        (projOn S.cheapCoords (S.wireImpulse v) ∉ S.cheapSpanSpace R → R₀ = R) ∧
        S_fix.CheapSpanIndep R₀ ∧
        S_fix.psiPotential R₀ ≤ S₁.psiPotential R + 5 + ((R \ R₀).card : ℤ) := by
    by_cases hnot_mem : projOn S.cheapCoords (S.wireImpulse v) ∉ S.cheapSpanSpace R
    · have hv_par₁ : v ∈ S₁.params := (Finset.mem_sdiff.mp hv₁).1
      have hv_npv₁ : v ∉ S₁.pairedVars := (Finset.mem_sdiff.mp hv₁).2
      have hv_not_u0₁ : v ∉ S₁.u0Vars := hu0₁.symm ▸ fun hu => by
        have hd0 := (Finset.mem_filter.mp hu).2; omega
      rcases substSpecialization_core S₁ S_fix v none c hv_par₁ (by simp) rfl rfl rfl
          (fun _ => rfl) rfl (fun _ => rfl) rfl
          (fun q hq => Finset.mem_erase.mpr ⟨fun h => hv_npv₁ (h ▸ hq), hq⟩)
          (fun _ _ => rfl) hv_not_u0₁ (by simp) with
        ⟨_, hdeg_other, _, _, _, himp_f, _, _, helive_mono, hhf_pres⟩
      have hcheap_er : S₁.cheapCoords.erase v ⊆ S_fix.cheapCoords := by
        intro q hq
        rcases Finset.mem_erase.mp hq with ⟨hqv, hqc₁⟩
        rcases Finset.mem_sdiff.mp hqc₁ with ⟨hqp₁, hq_nba₁⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hqv, hqp₁⟩, ?_⟩
        intro hq_ba_f
        rcases Finset.mem_filter.mp hq_ba_f with ⟨hq_pv_f, hd1, hd2⟩
        have hq_pv₁ : q ∈ S₁.pairedVars := hq_pv_f
        have hrq_ne_v : S₁.partner q ≠ v := fun h => hv_npv₁ (h ▸ S₁.partner_mem q hq_pv₁)
        rw [hdeg_other q hqv (by simp)] at hd1
        change 1 ≤ S_fix.gateOutDeg (S₁.partner q) at hd2
        rw [hdeg_other (S₁.partner q) hrq_ne_v (by simp)] at hd2
        exact hq_nba₁ (Finset.mem_filter.mpr ⟨hq_pv₁, hd1, hd2⟩)
      have hspan_f_R : S_fix.CheapSpanIndep R := by
        refine ⟨hu0_f ▸ hs₁.1, ?_⟩
        apply linearIndependent_projOn_mono hcheap_er
        rw [(linearIndependent_finset_iff (fun w => projOn (S₁.cheapCoords.erase v)
          (S_fix.wireImpulse w)))]
        intro coeff hsum w₀ hw₀
        have hsum_S₁ :
            projOn (S₁.cheapCoords.erase v)
              (∑ w ∈ R, coeff w • projOn S₁.cheapCoords (S₁.wireImpulse w)) = 0 := by
          rw [map_sum]
          have hcongr :
              (∑ w ∈ R, projOn (S₁.cheapCoords.erase v)
                (coeff w • projOn S₁.cheapCoords (S₁.wireImpulse w))) =
              (∑ w ∈ R, coeff w • projOn (S₁.cheapCoords.erase v) (S_fix.wireImpulse w)) := by
            refine Finset.sum_congr rfl fun w hwR => ?_
            rw [map_smul]
            congr 1
            have hw_base_f : w ∈ S_fix.baseVars :=
              S_fix.u0Vars_subset_baseVars (hu0_f ▸ hs₁.1 hwR)
            rw [himp_f w hw_base_f]
            ext z
            simp only [projOn_apply]
            by_cases hzer : z ∈ S₁.cheapCoords.erase v
            · rcases Finset.mem_erase.mp hzer with ⟨hzv, hzc₁⟩
              simp [hzer, hzc₁, substLin, substTargetVec, Finsupp.single_eq_of_ne hzv]
            · simp [hzer]
          rw [hcongr]; exact hsum
        let α : ZMod 2 := ∑ w ∈ R, coeff w * S₁.wireImpulse w v
        let δ : ℕ →₀ ZMod 2 :=
          (∑ w ∈ R, coeff w • (S₁.wireImpulse w + S.wireImpulse w)) +
            α • (Finsupp.single v 1 + S.wireImpulse v)
        have hδ_mem : δ ∈ S.eqRowSpace := by
          refine Submodule.add_mem _ ?_
            (Submodule.smul_mem _ α (S.single_add_wireImpulse_mem_eqRowSpace hv))
          refine Submodule.sum_mem _ fun w hwR => Submodule.smul_mem _ (coeff w) ?_
          have hw_base : w ∈ S.baseVars := S.u0Vars_subset_baseVars (hspan.1 hwR)
          have h1 := S.single_add_wireImpulse_mem_eqRowSpace hw_base
          have h2 : Finsupp.single w 1 + S₁.wireImpulse w ∈ S.eqRowSpace :=
            heq₁ ▸ S₁.single_add_wireImpulse_mem_eqRowSpace (hb₁.symm ▸ hw_base)
          have hadd := Submodule.add_mem S.eqRowSpace h2 h1
          have hcancel :
              (Finsupp.single w (1 : ZMod 2) + S₁.wireImpulse w) +
                (Finsupp.single w 1 + S.wireImpulse w) =
              S₁.wireImpulse w + S.wireImpulse w := by
            ext z; simp only [Finsupp.coe_add, Pi.add_apply]
            calc
              (Finsupp.single w (1 : ZMod 2) z + S₁.wireImpulse w z) +
                  (Finsupp.single w 1 z + S.wireImpulse w z)
                  = (Finsupp.single w (1 : ZMod 2) z + Finsupp.single w 1 z) +
                      (S₁.wireImpulse w z + S.wireImpulse w z) := by ring
              _ = S₁.wireImpulse w z + S.wireImpulse w z := by rw [zmod_two_add_self, zero_add]
          exact hcancel ▸ hadd
        have hδ_zero : δ = 0 := by
          apply S.eq_zero_of_mem_eqRowSpace_of_aux_zero hδ_mem
          intro a ha_aux
          have ha_np : a ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
          have hS0 : ∀ y : ℕ, S.wireImpulse y a = 0 := by
            intro y; rw [S.wireImpulse_apply]; simp [ha_np]
          dsimp [δ]
          simp only [Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hS0, add_zero]
          by_cases hav : a = v
          · subst hav
            simp only [Finsupp.single_eq_same, mul_one]
            exact zmod_two_add_self α
          · simp only [Finsupp.single_eq_of_ne hav, mul_zero, add_zero]
            have ha_np₁ : a ∉ S₁.params := by
              intro hp₁
              rcases Finset.mem_insert.mp (hpar_sub₁ hp₁) with rfl | hsp
              · exact hav rfl
              · exact ha_np hsp
            refine Finset.sum_eq_zero fun w _ => ?_
            rw [S₁.wireImpulse_apply]; simp [ha_np₁]
        have hcomb :
            (∑ w ∈ R, coeff w • projOn S.cheapCoords (S.wireImpulse w)) =
              α • projOn S.cheapCoords (S.wireImpulse v) := by
          ext z
          simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, projOn_apply]
          by_cases hzc : z ∈ S.cheapCoords
          · simp only [hzc, ↓reduceIte]
            have hδz : δ z = 0 := by rw [hδ_zero]; rfl
            dsimp [δ] at hδz
            simp only [Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hδz
            have hsplit :
                (∑ w ∈ R, coeff w * (S₁.wireImpulse w z + S.wireImpulse w z)) =
                  (∑ w ∈ R, coeff w * S₁.wireImpulse w z) +
                  (∑ w ∈ R, coeff w * S.wireImpulse w z) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun w _ => mul_add (coeff w) _ _
            rw [hsplit] at hδz
            have hsum₁_cancel :
                (∑ w ∈ R, coeff w * S₁.wireImpulse w z) + α * Finsupp.single v 1 z = 0 := by
              by_cases hzv : z = v
              · subst hzv
                simp only [Finsupp.single_eq_same, mul_one]
                exact zmod_two_add_self α
              · simp only [Finsupp.single_eq_of_ne hzv, mul_zero, add_zero]
                by_cases hzp₁ : z ∈ S₁.params
                · have hzer : z ∈ S₁.cheapCoords.erase v :=
                    Finset.mem_erase.mpr ⟨hzv,
                      Finset.mem_sdiff.mpr ⟨hzp₁, hba₁.symm ▸ (Finset.mem_sdiff.mp hzc).2⟩⟩
                  have h0z :
                      (projOn (S₁.cheapCoords.erase v)
                        (∑ w ∈ R, coeff w • projOn S₁.cheapCoords (S₁.wireImpulse w))) z = 0 := by
                    rw [hsum_S₁]; rfl
                  rw [projOn_apply] at h0z
                  have hzc₁ : z ∈ S₁.cheapCoords := Finset.erase_subset v _ hzer
                  simp only [hzer, ↓reduceIte, Finsupp.coe_finsetSum, Finsupp.coe_smul,
                    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projOn_apply, hzc₁] at h0z
                  exact h0z
                · refine Finset.sum_eq_zero fun w _ => ?_
                  rw [S₁.wireImpulse_apply]; simp [hzp₁]
            have hzero_sum :
                (∑ w ∈ R, coeff w * S.wireImpulse w z) + α * S.wireImpulse v z = 0 := by
              have hrearr :
                  ((∑ w ∈ R, coeff w * S₁.wireImpulse w z) +
                    (∑ w ∈ R, coeff w * S.wireImpulse w z)) +
                    α * (Finsupp.single v 1 z + S.wireImpulse v z) =
                  ((∑ w ∈ R, coeff w * S₁.wireImpulse w z) + α * Finsupp.single v 1 z) +
                  ((∑ w ∈ R, coeff w * S.wireImpulse w z) + α * S.wireImpulse v z) := by ring
              rw [hrearr, hsum₁_cancel, zero_add] at hδz
              exact hδz
            calc
              (∑ w ∈ R, coeff w * S.wireImpulse w z)
                  = (∑ w ∈ R, coeff w * S.wireImpulse w z) +
                      (α * S.wireImpulse v z + α * S.wireImpulse v z) := by
                    rw [zmod_two_add_self, add_zero]
              _ = ((∑ w ∈ R, coeff w * S.wireImpulse w z) + α * S.wireImpulse v z) +
                    α * S.wireImpulse v z := by ring
              _ = α * S.wireImpulse v z := by rw [hzero_sum, zero_add]
          · simp [hzc]
        have hα0 : α = 0 := by
          rcases zmod_two_eq_zero_or_one α with h0 | h1
          · exact h0
          · rw [h1, one_smul] at hcomb
            exact (hnot_mem ((S.mem_cheapSpanSpace_iff_exists_sum R _).mpr ⟨coeff, hcomb⟩)).elim
        have hu_zero :
            (∑ w ∈ R, coeff w • projOn S₁.cheapCoords (S₁.wireImpulse w)) = 0 := by
          ext z
          simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
          by_cases hzc₁ : z ∈ S₁.cheapCoords
          · simp only [hzc₁, ↓reduceIte]
            by_cases hzv : z = v
            · subst hzv; exact hα0
            · have hzer : z ∈ S₁.cheapCoords.erase v := Finset.mem_erase.mpr ⟨hzv, hzc₁⟩
              have h0z :
                  (projOn (S₁.cheapCoords.erase v)
                    (∑ w ∈ R, coeff w • projOn S₁.cheapCoords (S₁.wireImpulse w))) z = 0 := by
                rw [hsum_S₁]; rfl
              rw [projOn_apply] at h0z
              simp only [hzer, ↓reduceIte, Finsupp.coe_finsetSum, Finsupp.coe_smul,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projOn_apply, hzc₁] at h0z
              exact h0z
          · simp [hzc₁]
        exact (linearIndependent_finset_iff
          (fun w => projOn S₁.cheapCoords (S₁.wireImpulse w))).mp hs₁.2 coeff hu_zero w₀ hw₀
      have hel_R : S_fix.eLive R ≤ S₁.eLive R := helive_mono R hs₁.1
      have hqhf_f : S₁.qHomFree ≤ S_fix.qHomFree := by
        unfold qHomFree
        refine Finset.card_le_card fun q hq => ?_
        exact hhf_pres q hq (S₁.mem_homFreeHalfPairs_sub hq).1 (by simp)
      have hgv_f : S_fix.gateVars = S₁.gateVars := rfl
      have hnp_f : S_fix.numPairs = S₁.numPairs := rfl
      have hqb1 := S₁.qHomFree_le_numPairs
      have hqb2 := S_fix.qHomFree_le_numPairs
      have hract_eq : S_fix.rAct + 1 = S₁.rAct := hract_f
      have hpsi_f_R : S_fix.psiPotential R ≤ S₁.psiPotential R + 5 + ((R \ R).card : ℤ) := by
        have hs0 : (R \ R).card = 0 := by simp
        rw [hs0]
        unfold psiPotential
        rw [hgv_f, hnp_f, hkfree_f]
        omega
      exact ⟨R, Finset.Subset.refl R, by simp, fun _ => rfl, hspan_f_R, hpsi_f_R⟩
    · exact ⟨R₁, hR₁_sub, hR₁_le1, fun h => (hnot_mem h).elim, hs_f_R₁, hpsi_f_R₁⟩
  rcases hR_choice with ⟨R₀, hR₀_sub, hR₀_le1, hR₀_eq, hs_f_R₀, hpsi_f_R₀⟩
  rcases S_fix.deletePureAndConstGates_exists hc_f K₀ K_pin
      hK₀_sub hK₀_val hKpin_sub hKpin_const with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃, _, hcard₃, hdeg0₃, _, hmeas_le₃, _⟩
  rcases psiPotential_sub_gates_le_of_same_base_sub_eqRow S_fix S₃ R₀ hpar₃ hpv₃
      (fun p _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃ with
    ⟨_, _, hs₃_fn, _, _, _, hpsi_diff₃⟩
  have hs₃ : S₃.CheapSpanIndep R₀ :=
    hs₃_fn (fun w hw => himp₃ w (S_fix.u0Vars_subset_baseVars (hs_f_R₀.1 hw))) hs_f_R₀
  refine ⟨S₃, R₀, hR₀_sub, hR₀_le1, hR₀_eq, hc₃, hs₃, ?_,
    lt_of_le_of_lt hmeas_le₃ (hm₁ ▸ hmeas_f)⟩
  dsimp only [K_all] at hcard₃ ⊢
  have _ := hp₁
  omega

/-- **Euler's Fan-In-2 DAG Constant-Closure Handshaking Bound
(`card_const_union_children_ge_two_mul_minimal`)**:
in any `S : FairSemiCircuit n`, if `K₀ ⊆ S.gateVars` is a set of non-dead gates
(`∀ u ∈ K₀, (S.gateChildren u).Nonempty`) closed under 2-pin dominance in `S.gateVars`
(no gate `g ∈ S.gateVars \ K₀` has both `left` and `right` in `some '' K₀`), and `M₀ ⊆ K₀`
consists of gates in `K₀` with neither `left` nor `right` in `some '' K₀` (such as minimal gates
in `K₀` reading `baseVars`), then
`2 * M₀.card ≤ (K₀ ∪ K₀.biUnion S.gateChildren).card`. -/
theorem card_const_union_children_ge_two_mul_minimal {n : ℕ}
    (S : FairSemiCircuit n) (K₀ M₀ : Finset ℕ)
    (hK₀_sub : K₀ ⊆ S.gateVars)
    (hM₀_sub : M₀ ⊆ K₀)
    (hnondead : ∀ u ∈ K₀, (S.gateChildren u).Nonempty)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ K₀, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ K₀, (S.gates g).right ≠ some u))
    (hclosed : ∀ g ∈ S.gateVars \ K₀,
      ¬ ((∃ u ∈ K₀, (S.gates g).left = some u) ∧
         (∃ u ∈ K₀, (S.gates g).right = some u))) :
    2 * M₀.card ≤ (K₀ ∪ K₀.biUnion S.gateChildren).card := by
  classical
  let K_ext : Finset ℕ := K₀ ∪ K₀.biUnion S.gateChildren
  have hK₀_ext : K₀ ⊆ K_ext := Finset.subset_union_left
  have hKext_sub : K_ext ⊆ S.gateVars := by
    refine Finset.union_subset hK₀_sub ?_
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, _, hgu⟩
    exact (Finset.mem_filter.mp hgu).1
  let leftFromK₀ : ℕ → ℕ := fun g => (K₀.filter fun u => (S.gates g).left = some u).card
  let rightFromK₀ : ℕ → ℕ := fun g => (K₀.filter fun u => (S.gates g).right = some u).card
  let pinCount : ℕ → ℕ := fun g => leftFromK₀ g + rightFromK₀ g
  have hleft_le1 : ∀ g : ℕ, leftFromK₀ g ≤ 1 := by
    intro g
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    exact Option.some.inj (h1.symm.trans h2)
  have hright_le1 : ∀ g : ℕ, rightFromK₀ g ≤ 1 := by
    intro g
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    exact Option.some.inj (h1.symm.trans h2)
  -- Double counting of pin edges between `u ∈ K₀` and `g ∈ K_ext`:
  have hswap_left :
      (∑ g ∈ K_ext, leftFromK₀ g) =
        ∑ u ∈ K₀, (K_ext.filter fun g => (S.gates g).left = some u).card := by
    simp only [leftFromK₀, Finset.card_filter]
    exact Finset.sum_comm
  have hswap_right :
      (∑ g ∈ K_ext, rightFromK₀ g) =
        ∑ u ∈ K₀, (K_ext.filter fun g => (S.gates g).right = some u).card := by
    simp only [rightFromK₀, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_ge_K₀ : K₀.card ≤ ∑ g ∈ K_ext, pinCount g := by
    dsimp [pinCount]
    rw [Finset.sum_add_distrib, hswap_left, hswap_right, ← Finset.sum_add_distrib]
    have hone : K₀.card = ∑ _u ∈ K₀, (1 : ℕ) := by simp
    rw [hone]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases hnondead u hu with ⟨g, hgu⟩
    have hg_ext : g ∈ K_ext :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hgu⟩)
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · have hpos : 1 ≤ (K_ext.filter fun z => (S.gates z).left = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hl⟩⟩
      omega
    · have hpos : 1 ≤ (K_ext.filter fun z => (S.gates z).right = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hr⟩⟩
      omega
  -- Upper bound by partitioning `K_ext = K₀ ∪ (K_ext \ K₀)` and `K₀ = M₀ ∪ (K₀ \ M₀)`:
  have hsum_M₀ : (∑ g ∈ M₀, pinCount g) = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    rcases hM₀_min g hg with ⟨hnoL, hnoR⟩
    have hL0 : leftFromK₀ g = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hnoL
    have hR0 : rightFromK₀ g = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact hnoR
    dsimp [pinCount]; omega
  have hsum_K₀_sdiff : (∑ g ∈ K₀ \ M₀, pinCount g) ≤ 2 * (K₀ \ M₀).card := by
    have h2 : 2 * (K₀ \ M₀).card = ∑ _g ∈ K₀ \ M₀, 2 := by simp [Nat.mul_comm]
    rw [h2]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 := hleft_le1 g
    have h2' := hright_le1 g
    dsimp [pinCount]; omega
  have hsum_buf : (∑ g ∈ K_ext \ K₀, pinCount g) ≤ (K_ext \ K₀).card := by
    have h1 : (K_ext \ K₀).card = ∑ _g ∈ K_ext \ K₀, 1 := by simp
    rw [h1]
    refine Finset.sum_le_sum fun g hg => ?_
    rcases Finset.mem_sdiff.mp hg with ⟨hg_ext, hg_not_K₀⟩
    have hg_sdiff : g ∈ S.gateVars \ K₀ := Finset.mem_sdiff.mpr ⟨hKext_sub hg_ext, hg_not_K₀⟩
    have hnot2 := hclosed g hg_sdiff
    by_contra hgt1
    have hL1 : 1 ≤ leftFromK₀ g := by
      have := hright_le1 g; dsimp [pinCount] at hgt1; omega
    have hR1 : 1 ≤ rightFromK₀ g := by
      have := hleft_le1 g; dsimp [pinCount] at hgt1; omega
    rcases Finset.card_pos.mp (by omega : 0 < leftFromK₀ g) with ⟨uL, huL⟩
    rcases Finset.card_pos.mp (by omega : 0 < rightFromK₀ g) with ⟨uR, huR⟩
    exact hnot2 ⟨⟨uL, (Finset.mem_filter.mp huL).1, (Finset.mem_filter.mp huL).2⟩,
      ⟨uR, (Finset.mem_filter.mp huR).1, (Finset.mem_filter.mp huR).2⟩⟩
  have hsplit_ext :
      (∑ g ∈ K_ext, pinCount g) =
        (∑ g ∈ K₀, pinCount g) + (∑ g ∈ K_ext \ K₀, pinCount g) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK₀_ext]
  have hsplit_K₀ :
      (∑ g ∈ K₀, pinCount g) =
        (∑ g ∈ M₀, pinCount g) + (∑ g ∈ K₀ \ M₀, pinCount g) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hM₀_sub]
  have hcard_K₀_sdiff : (K₀ \ M₀).card = K₀.card - M₀.card :=
    Finset.card_sdiff_of_subset hM₀_sub
  have hcard_ext_sdiff : (K_ext \ K₀).card = K_ext.card - K₀.card :=
    Finset.card_sdiff_of_subset hK₀_ext
  have hM₀_le : M₀.card ≤ K₀.card := Finset.card_le_card hM₀_sub
  have hK₀_le : K₀.card ≤ K_ext.card := Finset.card_le_card hK₀_ext
  rw [hsplit_ext, hsplit_K₀, hsum_M₀, zero_add] at hsum_ge_K₀
  dsimp only [K_ext] at hsum_ge_K₀ hsum_buf hcard_ext_sdiff hK₀_le ⊢
  omega

/-! ## Section E: Transitive 2-Pin Constant Closure and Two-Matching Bipartite Half-Selector (`MatchCover_0`) -/

/-- Whenever `S` computes a dimension-`d` affine disperser `f` on `Z(P)` at `d ≤ S.effDim`, the
output wire `wOut` (`S.output.wire = some wOut`) cannot evaluate to a fixed constant `γ` across
`S.inPairZeroSet`. -/
lemma output_not_constant_on_inPairZeroSet {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim)
    {wOut : ℕ} (hout : S.output.wire = some wOut)
    (γ : ZMod 2)
    (hconst : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u wOut = γ) :
    False := by
  have hfree : d ≤ S.freeCoords.card := by
    rw [S.card_freeCoords]; exact heff
  apply S.false_of_constant_on_freeCoords hdisp hcomp hfree (γ + S.output.neg)
  intro u hu_zero
  have hu_pz : S.inPairZeroSet u := by
    intro p hp
    have hne := Ne.symm (S.partner_ne p hp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_hp : p ∈ S.halfPairs := Finset.mem_filter.mpr ⟨hp, hlt⟩
      have hp_nf : p ∉ S.freeCoords := fun hf => (Finset.mem_sdiff.mp hf).2 hp_hp
      rw [hu_zero p hp_nf, zero_mul]
    · have hr_hp : S.partner p ∈ S.halfPairs := by
        refine Finset.mem_filter.mpr ⟨S.partner_mem p hp, ?_⟩
        rw [S.partner_invol p hp]; exact hgt
      have hr_nf : S.partner p ∉ S.freeCoords := fun hf => (Finset.mem_sdiff.mp hf).2 hr_hp
      rw [hu_zero (S.partner p) hr_nf, mul_zero]
  unfold eval
  rw [hout]
  dsimp [evalOpt]
  rw [hconst u hu_pz]

/-- **Transitive 2-Pin Constant Closure (`transitiveConstClosure_exists`)**:
for any initial subset `M₀ ⊆ S.gateVars` of gates that are constant on `Z(P)`, there exists a
superset `K_* ⊆ S.gateVars` (`M₀ ⊆ K_*`) of gates constant on `Z(P)` that is closed under 2-pin
dominance in `S.gateVars`: no gate `g ∈ S.gateVars \ K_*` has both `(S.gates g).left` and
`(S.gates g).right` in `some '' K_*`. -/
lemma transitiveConstClosure_exists {n : ℕ}
    (S : FairSemiCircuit n) (M₀ : Finset ℕ)
    (hM₀_sub : M₀ ⊆ S.gateVars)
    (hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) :
    ∃ K : Finset ℕ,
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      (∀ g ∈ K, ∃ γ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
      (∀ g ∈ S.gateVars \ K,
        ¬ ((∃ u ∈ K, (S.gates g).left = some u) ∧
           (∃ u ∈ K, (S.gates g).right = some u))) := by
  classical
  have hrec :
      ∀ (rem : ℕ) (K₀ : Finset ℕ),
        K₀ ⊆ S.gateVars →
        (S.gateVars \ K₀).card = rem →
        (∀ g ∈ K₀, ∃ γ : ZMod 2,
          ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) →
        ∃ K : Finset ℕ,
          K₀ ⊆ K ∧
          K ⊆ S.gateVars ∧
          (∀ g ∈ K, ∃ γ : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
          (∀ g ∈ S.gateVars \ K,
            ¬ ((∃ u ∈ K, (S.gates g).left = some u) ∧
               (∃ u ∈ K, (S.gates g).right = some u))) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro K₀ hK₀_sub hrem hK₀_val
      by_cases hex :
          ∃ g ∈ S.gateVars \ K₀,
            (∃ u ∈ K₀, (S.gates g).left = some u) ∧
            (∃ u ∈ K₀, (S.gates g).right = some u)
      · rcases hex with ⟨g, hg_sdiff, ⟨uL, huL_K, hl_g⟩, ⟨uR, huR_K, hr_g⟩⟩
        rcases Finset.mem_sdiff.mp hg_sdiff with ⟨hg_gv, hg_not_K⟩
        rcases hK₀_val uL huL_K with ⟨γL, hγL⟩
        rcases hK₀_val uR huR_K with ⟨γR, hγR⟩
        let K₁ : Finset ℕ := insert g K₀
        have hK₁_sub : K₁ ⊆ S.gateVars := Finset.insert_subset hg_gv hK₀_sub
        have hK₁_val : ∀ z ∈ K₁, ∃ γ : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u z = γ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz₀
          · refine ⟨(S.gates z).op γL γR, fun u hu => ?_⟩
            rw [S.evalVar_gate u hg_gv, hl_g, hr_g]
            dsimp [evalOpt]
            rw [hγL u hu, hγR u hu]
          · exact hK₀_val z hz₀
        have hsdiff_eq : S.gateVars \ K₁ = (S.gateVars \ K₀).erase g := by
          ext z
          simp only [K₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        have hcard_lt : (S.gateVars \ K₁).card < rem := by
          rw [hsdiff_eq, ← hrem]
          exact Finset.card_erase_lt_of_mem hg_sdiff
        rcases ih (S.gateVars \ K₁).card hcard_lt K₁ hK₁_sub rfl hK₁_val with
          ⟨K, hK₁_K, hK_sub, hK_val, hK_closed⟩
        exact ⟨K, Finset.Subset.trans (Finset.subset_insert g K₀) hK₁_K,
          hK_sub, hK_val, hK_closed⟩
      · refine ⟨K₀, Finset.Subset.refl K₀, hK₀_sub, hK₀_val, ?_⟩
        intro g hg hboth
        exact hex ⟨g, hg, hboth⟩
  exact hrec (S.gateVars \ M₀).card M₀ hM₀_sub rfl hM₀_val

/-- **Automatic Constant-Closure + Disjoint Minimal `none`-Pin Cascade Lower Bound
(`exists_constClosure_ge_two_mul_minimal_add_pin`)**:
if `S` computes a dimension-`d` affine disperser `f` on `Z(P)` at `d ≤ S.effDim` with no dead
non-output gates (`∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty`),
`M₀ ⊆ S.gateVars` is any set of constant minimal gates (constant on `Z(P)` with neither `left` nor
`right` in `some '' S.gateVars`), and `K_pin ⊆ S.gateVars` is any set of non-constant `none`-pin
minimal gates (`(S.gates g).left = none ∨ (S.gates g).right = none`, neither pin in
`some '' S.gateVars`, and `g` not constant on `Z(P)` — or more generally `Disjoint K_pin K_*`),
then `transitiveConstClosure_exists` produces `K_* ⊆ S.gateVars` constant on `Z(P)` such that
`2 * M₀.card + (K_pin \ K_*).card ≤ (K_* ∪ K_pin ∪ K_*.biUnion S.gateChildren).card`
(and `2 * M₀.card ≤ (K_* ∪ K_pin ∪ K_*.biUnion S.gateChildren).card` unconditionally). -/
theorem exists_constClosure_ge_two_mul_minimal_add_pin {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    (M₀ K_pin : Finset ℕ)
    (hM₀_sub : M₀ ⊆ S.gateVars)
    (hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (_hKpin_sub : K_pin ⊆ S.gateVars)
    (hKpin_min : ∀ g ∈ K_pin,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u)) :
    ∃ K : Finset ℕ,
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      (∀ g ∈ K, ∃ γ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
      2 * M₀.card + (K_pin \ K).card ≤
        (K ∪ K_pin ∪ K.biUnion S.gateChildren).card := by
  classical
  rcases S.transitiveConstClosure_exists M₀ hM₀_sub hM₀_val with
    ⟨K, hM₀_K, hK_sub, hK_val, hK_closed⟩
  have hK_nondead : ∀ u ∈ K, (S.gateChildren u).Nonempty := by
    intro u huK
    refine hno_dead u (hK_sub huK) fun hout_u => ?_
    rcases hK_val u huK with ⟨γ, hγ⟩
    exact S.output_not_constant_on_inPairZeroSet hdisp hcomp heff hout_u γ hγ
  have hM₀_min_K : ∀ g ∈ M₀,
      (∀ u ∈ K, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ K, (S.gates g).right ≠ some u) := fun g hg =>
    ⟨fun u hu => (hM₀_min g hg).1 u (hK_sub hu),
     fun u hu => (hM₀_min g hg).2 u (hK_sub hu)⟩
  have heuler := S.card_const_union_children_ge_two_mul_minimal K M₀
    hK_sub hM₀_K hK_nondead hM₀_min_K hK_closed
  -- `K_pin \ K` is disjoint from `K ∪ K.biUnion S.gateChildren` because `K_pin` gates are minimal:
  let K_ext : Finset ℕ := K ∪ K.biUnion S.gateChildren
  have hdisj_pin : Disjoint (K_pin \ K) K_ext := by
    rw [Finset.disjoint_left]
    intro g hg_pin hg_ext
    rcases Finset.mem_sdiff.mp hg_pin with ⟨hg_in_pin, hg_not_K⟩
    rcases Finset.mem_union.mp hg_ext with hg_K | hg_ch
    · exact hg_not_K hg_K
    · rcases Finset.mem_biUnion.mp hg_ch with ⟨u, huK, hgu⟩
      rcases (Finset.mem_filter.mp hgu).2 with hl | hr
      · exact (hKpin_min g hg_in_pin).1 u (hK_sub huK) hl
      · exact (hKpin_min g hg_in_pin).2 u (hK_sub huK) hr
  have hsub_all : (K_pin \ K) ∪ K_ext ⊆ K ∪ K_pin ∪ K.biUnion S.gateChildren := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg1).1)
    · rcases Finset.mem_union.mp hg2 with hgK | hgB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hgK)
      · exact Finset.mem_union_right _ hgB
  have hcard_union :
      ((K_pin \ K) ∪ K_ext).card = (K_pin \ K).card + K_ext.card :=
    Finset.card_union_of_disjoint hdisj_pin
  have hle_all : ((K_pin \ K) ∪ K_ext).card ≤
      (K ∪ K_pin ∪ K.biUnion S.gateChildren).card :=
    Finset.card_le_card hsub_all
  refine ⟨K, hM₀_K, hK_sub, hK_val, ?_⟩
  dsimp only [K_ext] at heuler hcard_union hle_all
  omega

/-- **Two-Matching Bipartite Half-Selector Theorem (`MatchCover_0` /
`exists_half_selector_covering_second_matching`)**:
for any finite set `V : Finset ℕ` equipped with a fixed-point-free involution `partner : ℕ → ℕ`
on `V` (Matching 1) and any symmetric relation `adj : ℕ → ℕ → Prop` of maximum degree `≤ 1` on `V`
(Matching 2), there exists a half-selector `U ⊆ V` choosing **exactly one** vertex from each
`{x, partner x}` pair (`∀ x ∈ V, x ∈ U ↔ partner x ∉ U`) that simultaneously forms a vertex cover
of all `adj`-edges in `V` (`∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj x y → x ∈ U ∨ y ∈ U`). -/
theorem exists_half_selector_covering_second_matching
    (V : Finset ℕ) (partner : ℕ → ℕ) (adj : ℕ → ℕ → Prop)
    (hpart_mem : ∀ x ∈ V, partner x ∈ V)
    (hpart_ne : ∀ x ∈ V, partner x ≠ x)
    (hpart_invol : ∀ x ∈ V, partner (partner x) = x)
    (hadj_symm : ∀ x y : ℕ, adj x y → adj y x)
    (hadj_deg1 : ∀ x ∈ V, ∀ y₁ ∈ V, ∀ y₂ ∈ V, adj x y₁ → adj x y₂ → y₁ = y₂) :
    ∃ U : Finset ℕ,
      U ⊆ V ∧
      (∀ x ∈ V, x ∈ U ↔ partner x ∉ U) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj x y → x ∈ U ∨ y ∈ U) := by
  classical
  revert adj hpart_mem hpart_ne hpart_invol hadj_symm hadj_deg1
  refine Nat.strong_induction_on (p := fun m =>
    ∀ (V : Finset ℕ), V.card = m →
      ∀ (adj : ℕ → ℕ → Prop),
        (∀ x ∈ V, partner x ∈ V) →
        (∀ x ∈ V, partner x ≠ x) →
        (∀ x ∈ V, partner (partner x) = x) →
        (∀ x y : ℕ, adj x y → adj y x) →
        (∀ x ∈ V, ∀ y₁ ∈ V, ∀ y₂ ∈ V, adj x y₁ → adj x y₂ → y₁ = y₂) →
        ∃ U : Finset ℕ,
          U ⊆ V ∧
          (∀ x ∈ V, x ∈ U ↔ partner x ∉ U) ∧
          (∀ x ∈ V, ∀ y ∈ V, x ≠ y → adj x y → x ∈ U ∨ y ∈ U))
    V.card ?_ V rfl
  intro m ih V hm adj hpm hpne hpinv hsymm hdeg1
  by_cases hemp : V = ∅
  · subst hemp
    exact ⟨∅, Finset.Subset.refl ∅, by simp, by simp⟩
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x₀, hx₀⟩
    -- Check whether some vertex `a ∈ V` has no external `adj`-neighbor in `(V.erase a).erase (partner a)`:
    by_cases hleaf : ∃ a ∈ V, ∀ y ∈ (V.erase a).erase (partner a), ¬ adj a y
    · rcases hleaf with ⟨a, haV, ha_no⟩
      let b := partner a
      have hbV : b ∈ V := hpm a haV
      have hab_ne : a ≠ b := Ne.symm (hpne a haV)
      let V' : Finset ℕ := (V.erase a).erase b
      have hV'_sub : V' ⊆ V :=
        Finset.Subset.trans (Finset.erase_subset b _) (Finset.erase_subset a V)
      have hV'_lt : V'.card < m := by
        rw [← hm]
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset b (V.erase a)))
          (Finset.card_erase_lt_of_mem haV)
      have hpm' : ∀ x ∈ V', partner x ∈ V' := by
        intro x hx'
        have hx_ne_b : x ≠ b := (Finset.mem_erase.mp hx').1
        have hx_ne_a : x ≠ a := (Finset.mem_erase.mp (Finset.erase_subset b _ hx')).1
        have hxV : x ∈ V := hV'_sub hx'
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hpm x hxV⟩⟩
        · intro hpb
          have := congrArg partner hpb
          rw [hpinv x hxV, hpinv a haV] at this
          exact hx_ne_a this
        · intro hpa
          have := congrArg partner hpa
          rw [hpinv x hxV] at this
          exact hx_ne_b this
      rcases ih V'.card hV'_lt V' rfl adj hpm'
          (fun x hx => hpne x (hV'_sub hx))
          (fun x hx => hpinv x (hV'_sub hx))
          hsymm
          (fun x hx y₁ hy₁ y₂ hy₂ => hdeg1 x (hV'_sub hx) y₁ (hV'_sub hy₁) y₂ (hV'_sub hy₂)) with
        ⟨U', hU'_sub, hU'_half, hU'_cov⟩
      have ha_not_U' : a ∉ U' := fun h =>
        (Finset.mem_erase.mp (Finset.erase_subset b _ (hU'_sub h))).1 rfl
      have hb_not_U' : b ∉ U' := fun h =>
        (Finset.mem_erase.mp (hU'_sub h)).1 rfl
      by_cases hb_uncov : ∃ z ∈ V', adj b z ∧ z ∉ U'
      · -- Insert `b` into `U'`:
        refine ⟨insert b U', Finset.insert_subset hbV (Finset.Subset.trans hU'_sub hV'_sub), ?_, ?_⟩
        · intro x hxV
          by_cases hxa : x = a
          · rw [hxa]; change a ∈ insert b U' ↔ b ∉ insert b U'
            simp [hab_ne, ha_not_U']
          · by_cases hxb : x = b
            · rw [hxb]
              have hpb : partner b = a := hpinv a haV
              rw [hpb]
              simp [hab_ne, ha_not_U']
            · have hx' : x ∈ V' :=
                Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
              have hpx' : partner x ∈ V' := hpm' x hx'
              have hpx_ne_b : partner x ≠ b := (Finset.mem_erase.mp hpx').1
              simp only [Finset.mem_insert, hxb, false_or, hpx_ne_b]
              exact hU'_half x hx'
        · intro x hxV y hyV hxy hadj_xy
          by_cases hxb : x = b
          · rw [hxb]; exact Or.inl (Finset.mem_insert_self _ _)
          · by_cases hyb : y = b
            · rw [hyb]; exact Or.inr (Finset.mem_insert_self _ _)
            · by_cases hxa : x = a
              · rw [hxa] at hadj_xy hxy
                have hy' : y ∈ V' :=
                  Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hxy.symm, hyV⟩⟩
                exact (ha_no y hy' hadj_xy).elim
              · by_cases hya : y = a
                · rw [hya] at hadj_xy hxy
                  have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxy, hxV⟩⟩
                  exact (ha_no x hx' (hsymm x a hadj_xy)).elim
                · have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
                  have hy' : y ∈ V' :=
                    Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hyV⟩⟩
                  rcases hU'_cov x hx' y hy' hxy hadj_xy with hxU | hyU
                  · exact Or.inl (Finset.mem_insert_of_mem hxU)
                  · exact Or.inr (Finset.mem_insert_of_mem hyU)
      · -- Every `adj`-neighbor of `b` in `V'` is already in `U'`; insert `a` into `U'`:
        push Not at hb_uncov
        refine ⟨insert a U', Finset.insert_subset haV (Finset.Subset.trans hU'_sub hV'_sub), ?_, ?_⟩
        · intro x hxV
          by_cases hxa : x = a
          · rw [hxa]; change a ∈ insert a U' ↔ b ∉ insert a U'
            simp [hab_ne.symm, hb_not_U']
          · by_cases hxb : x = b
            · rw [hxb]
              have hpb : partner b = a := hpinv a haV
              rw [hpb]
              simp [hab_ne.symm, hb_not_U']
            · have hx' : x ∈ V' :=
                Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
              have hpx' : partner x ∈ V' := hpm' x hx'
              have hpx_ne_a : partner x ≠ a :=
                (Finset.mem_erase.mp (Finset.erase_subset b _ hpx')).1
              simp only [Finset.mem_insert, hxa, false_or, hpx_ne_a]
              exact hU'_half x hx'
        · intro x hxV y hyV hxy hadj_xy
          by_cases hxa : x = a
          · rw [hxa]; exact Or.inl (Finset.mem_insert_self _ _)
          · by_cases hya : y = a
            · rw [hya]; exact Or.inr (Finset.mem_insert_self _ _)
            · by_cases hxb : x = b
              · rw [hxb] at hadj_xy hxy
                have hy' : y ∈ V' :=
                  Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_erase.mpr ⟨hya, hyV⟩⟩
                exact Or.inr (Finset.mem_insert_of_mem (hb_uncov y hy' hadj_xy))
              · by_cases hyb : y = b
                · rw [hyb] at hadj_xy hxy
                  have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
                  exact Or.inl (Finset.mem_insert_of_mem (hb_uncov x hx' (hsymm x b hadj_xy)))
                · have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxV⟩⟩
                  have hy' : y ∈ V' :=
                    Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hyV⟩⟩
                  rcases hU'_cov x hx' y hy' hxy hadj_xy with hxU | hyU
                  · exact Or.inl (Finset.mem_insert_of_mem hxU)
                  · exact Or.inr (Finset.mem_insert_of_mem hyU)
    · -- Every `a ∈ V` has an external `adj`-neighbor in `(V.erase a).erase (partner a)`:
      push Not at hleaf
      let r₀ := partner x₀
      have hr₀ : r₀ ∈ V := hpm x₀ hx₀
      have hxr_ne : x₀ ≠ r₀ := Ne.symm (hpne x₀ hx₀)
      let V' : Finset ℕ := (V.erase x₀).erase r₀
      have hV'_sub : V' ⊆ V :=
        Finset.Subset.trans (Finset.erase_subset r₀ _) (Finset.erase_subset x₀ V)
      have hV'_lt : V'.card < m := by
        rw [← hm]
        exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset r₀ (V.erase x₀)))
          (Finset.card_erase_lt_of_mem hx₀)
      rcases hleaf x₀ hx₀ with ⟨y₀, hy₀', hadj_xy₀⟩
      have hr₀_er_eq : (V.erase r₀).erase (partner r₀) = V' := by
        dsimp [V', r₀]; rw [hpinv x₀ hx₀]
        ext z; simp only [Finset.mem_erase]; tauto
      rcases hleaf r₀ hr₀ with ⟨w₀, hw₀_raw, hadj_rw₀⟩
      have hw₀' : w₀ ∈ V' := hr₀_er_eq ▸ hw₀_raw
      have hyw_ne : y₀ ≠ w₀ := by
        intro hEq
        subst hEq
        have hy₀V : y₀ ∈ V := hV'_sub hy₀'
        exact hxr_ne (hdeg1 y₀ hy₀V x₀ hx₀ r₀ hr₀ (hsymm x₀ y₀ hadj_xy₀) (hsymm r₀ y₀ hadj_rw₀))
      -- `y₀` and `w₀` have NO `adj`-neighbors inside `V'`:
      have hy₀_iso_V' : ∀ z ∈ V', ¬ adj y₀ z := by
        intro z hz' hadj_yz
        have hEq := hdeg1 y₀ (hV'_sub hy₀') z (hV'_sub hz') x₀ hx₀ hadj_yz (hsymm x₀ y₀ hadj_xy₀)
        exact (Finset.mem_erase.mp (Finset.erase_subset r₀ _ hz')).1 hEq
      have hw₀_iso_V' : ∀ z ∈ V', ¬ adj w₀ z := by
        intro z hz' hadj_wz
        have hEq := hdeg1 w₀ (hV'_sub hw₀') z (hV'_sub hz') r₀ hr₀ hadj_wz (hsymm r₀ w₀ hadj_rw₀)
        exact (Finset.mem_erase.mp hz').1 hEq
      -- Shortcut matching `adj'` on `V'` adding edge `{y₀, w₀}`:
      let adj' : ℕ → ℕ → Prop := fun u v =>
        (u ∈ V' ∧ v ∈ V' ∧ adj u v) ∨ (u = y₀ ∧ v = w₀) ∨ (u = w₀ ∧ v = y₀)
      have hpm' : ∀ x ∈ V', partner x ∈ V' := by
        intro x hx'
        have hx_ne_r : x ≠ r₀ := (Finset.mem_erase.mp hx').1
        have hx_ne_x : x ≠ x₀ := (Finset.mem_erase.mp (Finset.erase_subset r₀ _ hx')).1
        have hxV : x ∈ V := hV'_sub hx'
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hpm x hxV⟩⟩
        · intro hpr
          have := congrArg partner hpr
          rw [hpinv x hxV, hpinv x₀ hx₀] at this
          exact hx_ne_x this
        · intro hpx
          have := congrArg partner hpx
          rw [hpinv x hxV] at this
          exact hx_ne_r this
      have hsymm' : ∀ u v : ℕ, adj' u v → adj' v u := by
        intro u v huv
        rcases huv with ⟨hu, hv, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hv, hu, hsymm u v h⟩
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hdeg1' : ∀ u ∈ V', ∀ v₁ ∈ V', ∀ v₂ ∈ V', adj' u v₁ → adj' u v₂ → v₁ = v₂ := by
        intro u hu' v₁ hv₁' v₂ hv₂' h1 h2
        rcases h1 with ⟨_, _, ha1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h2 with ⟨_, _, ha2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hdeg1 u (hV'_sub hu') v₁ (hV'_sub hv₁') v₂ (hV'_sub hv₂') ha1 ha2
          · exact (hy₀_iso_V' v₁ hv₁' ha1).elim
          · exact (hw₀_iso_V' v₁ hv₁' ha1).elim
        · rcases h2 with ⟨_, _, ha2⟩ | ⟨_, rfl⟩ | ⟨hEq, _⟩
          · exact (hy₀_iso_V' v₂ hv₂' ha2).elim
          · rfl
          · exact (hyw_ne hEq).elim
        · rcases h2 with ⟨_, _, ha2⟩ | ⟨hEq, _⟩ | ⟨_, rfl⟩
          · exact (hw₀_iso_V' v₂ hv₂' ha2).elim
          · exact (hyw_ne hEq.symm).elim
          · rfl
      rcases ih V'.card hV'_lt V' rfl adj' hpm'
          (fun x hx => hpne x (hV'_sub hx))
          (fun x hx => hpinv x (hV'_sub hx))
          hsymm' hdeg1' with
        ⟨U', hU'_sub, hU'_half, hU'_cov⟩
      have hx₀_not_U' : x₀ ∉ U' := fun h =>
        (Finset.mem_erase.mp (Finset.erase_subset r₀ _ (hU'_sub h))).1 rfl
      have hr₀_not_U' : r₀ ∉ U' := fun h =>
        (Finset.mem_erase.mp (hU'_sub h)).1 rfl
      have hyw_cov : y₀ ∈ U' ∨ w₀ ∈ U' :=
        hU'_cov y₀ hy₀' w₀ hw₀' hyw_ne (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases hyw_cov with hy₀_U' | hw₀_U'
      · -- `y₀ ∈ U'`: insert `r₀` into `U'`!
        refine ⟨insert r₀ U', Finset.insert_subset hr₀ (Finset.Subset.trans hU'_sub hV'_sub), ?_, ?_⟩
        · intro x hxV
          by_cases hxx : x = x₀
          · rw [hxx]; change x₀ ∈ insert r₀ U' ↔ r₀ ∉ insert r₀ U'
            simp [hxr_ne, hx₀_not_U']
          · by_cases hxr : x = r₀
            · rw [hxr]
              have hpr : partner r₀ = x₀ := hpinv x₀ hx₀
              rw [hpr]; simp [hxr_ne, hx₀_not_U']
            · have hx' : x ∈ V' :=
                Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxx, hxV⟩⟩
              have hpx_ne_r : partner x ≠ r₀ := (Finset.mem_erase.mp (hpm' x hx')).1
              simp only [Finset.mem_insert, hxr, false_or, hpx_ne_r]
              exact hU'_half x hx'
        · intro x hxV y hyV hxy hadj_xy
          by_cases hxr : x = r₀
          · rw [hxr]; exact Or.inl (Finset.mem_insert_self _ _)
          · by_cases hyr : y = r₀
            · rw [hyr]; exact Or.inr (Finset.mem_insert_self _ _)
            · by_cases hxx : x = x₀
              · rw [hxx] at hadj_xy
                have hyEq : y = y₀ := hdeg1 x₀ hx₀ y hyV y₀ (hV'_sub hy₀') hadj_xy hadj_xy₀
                rw [hyEq]
                exact Or.inr (Finset.mem_insert_of_mem hy₀_U')
              · by_cases hyx : y = x₀
                · rw [hyx] at hadj_xy
                  have hxEq : x = y₀ :=
                    hdeg1 x₀ hx₀ x hxV y₀ (hV'_sub hy₀') (hsymm x x₀ hadj_xy) hadj_xy₀
                  rw [hxEq]
                  exact Or.inl (Finset.mem_insert_of_mem hy₀_U')
                · have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxx, hxV⟩⟩
                  have hy' : y ∈ V' :=
                    Finset.mem_erase.mpr ⟨hyr, Finset.mem_erase.mpr ⟨hyx, hyV⟩⟩
                  rcases hU'_cov x hx' y hy' hxy (Or.inl ⟨hx', hy', hadj_xy⟩) with hxU | hyU
                  · exact Or.inl (Finset.mem_insert_of_mem hxU)
                  · exact Or.inr (Finset.mem_insert_of_mem hyU)
      · -- `w₀ ∈ U'`: insert `x₀` into `U'`!
        refine ⟨insert x₀ U', Finset.insert_subset hx₀ (Finset.Subset.trans hU'_sub hV'_sub), ?_, ?_⟩
        · intro x hxV
          by_cases hxx : x = x₀
          · rw [hxx]; change x₀ ∈ insert x₀ U' ↔ r₀ ∉ insert x₀ U'
            simp [hxr_ne.symm, hr₀_not_U']
          · by_cases hxr : x = r₀
            · rw [hxr]
              have hpr : partner r₀ = x₀ := hpinv x₀ hx₀
              rw [hpr]; simp [hxr_ne.symm, hr₀_not_U']
            · have hx' : x ∈ V' :=
                Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxx, hxV⟩⟩
              have hpx_ne_x : partner x ≠ x₀ :=
                (Finset.mem_erase.mp (Finset.erase_subset r₀ _ (hpm' x hx'))).1
              simp only [Finset.mem_insert, hxx, false_or, hpx_ne_x]
              exact hU'_half x hx'
        · intro x hxV y hyV hxy hadj_xy
          by_cases hxx : x = x₀
          · rw [hxx]; exact Or.inl (Finset.mem_insert_self _ _)
          · by_cases hyx : y = x₀
            · rw [hyx]; exact Or.inr (Finset.mem_insert_self _ _)
            · by_cases hxr : x = r₀
              · rw [hxr] at hadj_xy
                have hyEq : y = w₀ := hdeg1 r₀ hr₀ y hyV w₀ (hV'_sub hw₀') hadj_xy hadj_rw₀
                rw [hyEq]
                exact Or.inr (Finset.mem_insert_of_mem hw₀_U')
              · by_cases hyr : y = r₀
                · rw [hyr] at hadj_xy
                  have hxEq : x = w₀ :=
                    hdeg1 r₀ hr₀ x hxV w₀ (hV'_sub hw₀') (hsymm x r₀ hadj_xy) hadj_rw₀
                  rw [hxEq]
                  exact Or.inl (Finset.mem_insert_of_mem hw₀_U')
                · have hx' : x ∈ V' :=
                    Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxx, hxV⟩⟩
                  have hy' : y ∈ V' :=
                    Finset.mem_erase.mpr ⟨hyr, Finset.mem_erase.mpr ⟨hyx, hyV⟩⟩
                  rcases hU'_cov x hx' y hy' hxy (Or.inl ⟨hx', hy', hadj_xy⟩) with hxU | hyU
                  · exact Or.inl (Finset.mem_insert_of_mem hxU)
                  · exact Or.inr (Finset.mem_insert_of_mem hyU)

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
