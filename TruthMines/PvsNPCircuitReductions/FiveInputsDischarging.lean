import TruthMines.PvsNPCircuitReductions.FiveInputsShortEquations

/-!
# Optimal-Bank Normalization, Zero-Ejection Pair Creation, and Multi-Pair Flip Discharging

This module develops the discharging layer on top of `FiveInputsShortEquations`:

* **Section A (`exists_optimal_cheapSpanIndep`, `IsPsiOptimalReduced`)**:
  finite optimization of `R ⊆ S.u0Vars` subject to `S.CheapSpanIndep R` lexicographically
  minimizing `(S.eLive R, R.card)`. Every `w ∈ R` in an optimal bank strictly decreases `eLive`
  (`S.eLive R + 1 = S.eLive (R.erase w)`) and witnesses an equation row `v ∈ S.eqRowSpace`
  vanishing on `R.erase w` with `v w = 1` and `projOn S.liveVars v ≠ 0`, while re-optimizing `R`
  after a pair-unroll captures all pre-existing `U₀`-relays unlocked when surviving partners enter
  `cheapCoords`.
* **Section B (`zeroEjectionCreatePair_psi_step`, `twoUnpairedIndep_swapToPins_exists`,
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
* **Section C (`bothActiveFlipUnroll_cascade_psi_step`,
  `bothActiveFinsetUnroll_optimalBank_psi_step`)**:
  one-hot parity-flip multi-pair unrolling (`AzcFlip` / `AsymFlip` / `Piv1`) on
  `P ⊆ S.halfPairs ∩ S.bothActivePairedVars` with `0` ejections from `R`
  (`Ψ(S₂, R ∪ B) + |K_all| + |B| ≤ Ψ(S, R) + 3 |P| + 5`), together with post-unroll clean
  saturation and optimal-bank re-indexing over `S₃.u0Vars`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PvsNPCircuitReductions

noncomputable instance instFactPrimeTwoDischarging : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Lexicographically Optimal `CheapSpanIndep` Banks -/

/-- A state `(S, R)` is `Ψ`-optimally clean-reduced for `f` if `(S, R)` is `Ψ`-clean-reduced and
`R` lexicographically minimizes `(S.eLive R, R.card)` over all `R' ⊆ S.u0Vars` satisfying
`S.CheapSpanIndep R'`. -/
def IsPsiOptimalReduced {n : ℕ} (S : FairSemiCircuit n) (R : Finset ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  S.IsPsiCleanReduced R f ∧
  ∀ R' : Finset ℕ, S.CheapSpanIndep R' →
    S.eLive R ≤ S.eLive R' ∧ (S.eLive R' ≤ S.eLive R → R.card ≤ R'.card)

/-- For every `S : FairSemiCircuit n` and every `R₀` satisfying `S.CheapSpanIndep R₀`, there exists
`R* ⊆ S.u0Vars` satisfying `S.CheapSpanIndep R*`, `S.psiPotential R* ≤ S.psiPotential R₀`, and
lexicographically minimizing `(S.eLive R*, R*.card)` over all `CheapSpanIndep` banks. -/
theorem exists_optimal_cheapSpanIndep {n : ℕ} (S : FairSemiCircuit n)
    {R₀ : Finset ℕ} (hspan₀ : S.CheapSpanIndep R₀) :
    ∃ R : Finset ℕ,
      S.CheapSpanIndep R ∧
      S.psiPotential R ≤ S.psiPotential R₀ ∧
      ∀ R' : Finset ℕ, S.CheapSpanIndep R' →
        S.eLive R ≤ S.eLive R' ∧ (S.eLive R' ≤ S.eLive R → R.card ≤ R'.card) := by
  classical
  let M : ℕ := S.u0Vars.card + 1
  let score : Finset ℕ → ℕ := fun R' => S.eLive R' * M + R'.card
  let cand : Finset (Finset ℕ) := S.u0Vars.powerset.filter fun R' => S.CheapSpanIndep R'
  have hR₀_mem : R₀ ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hspan₀.1, hspan₀⟩
  rcases cand.exists_min_image score ⟨R₀, hR₀_mem⟩ with ⟨R, hR_mem, hR_min⟩
  have hspanR : S.CheapSpanIndep R := (Finset.mem_filter.mp hR_mem).2
  have hR_card_lt : R.card < M := Nat.lt_succ_of_le (Finset.card_le_card hspanR.1)
  have hmin_prop :
      ∀ R' : Finset ℕ, S.CheapSpanIndep R' →
        S.eLive R ≤ S.eLive R' ∧ (S.eLive R' ≤ S.eLive R → R.card ≤ R'.card) := by
    intro R' hspan'
    have hR'_mem : R' ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hspan'.1, hspan'⟩
    have hsc : score R ≤ score R' := hR_min R' hR'_mem
    have hR'_card_lt : R'.card < M := Nat.lt_succ_of_le (Finset.card_le_card hspan'.1)
    dsimp [score] at hsc
    have hel : S.eLive R ≤ S.eLive R' := by
      by_contra hgt
      have h1 : S.eLive R' + 1 ≤ S.eLive R := by omega
      have hmul : (S.eLive R' + 1) * M ≤ S.eLive R * M := Nat.mul_le_mul_right M h1
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    refine ⟨hel, fun hle => ?_⟩
    have heq : S.eLive R = S.eLive R' := le_antisymm hel hle
    rw [heq] at hsc
    omega
  have hel₀ : S.eLive R ≤ S.eLive R₀ := (hmin_prop R₀ hspan₀).1
  have hpsi : S.psiPotential R ≤ S.psiPotential R₀ := by
    unfold psiPotential
    omega
  exact ⟨R, hspanR, hpsi, hmin_prop⟩

/-- Every element `w ∈ R` in a lexicographically optimal `CheapSpanIndep` bank strictly reduces
`eLive`: `S.eLive R + 1 = S.eLive (R.erase w)`. -/
lemma eLive_erase_eq_add_one_of_optimal {n : ℕ} (S : FairSemiCircuit n) {R : Finset ℕ}
    (hspan : S.CheapSpanIndep R)
    (hopt : ∀ R' : Finset ℕ, S.CheapSpanIndep R' →
      S.eLive R ≤ S.eLive R' ∧ (S.eLive R' ≤ S.eLive R → R.card ≤ R'.card))
    {w : ℕ} (hw : w ∈ R) :
    S.eLive R + 1 = S.eLive (R.erase w) := by
  have hsub : R.erase w ⊆ R := Finset.erase_subset w R
  have hspan_er : S.CheapSpanIndep (R.erase w) := S.cheapSpanIndep_mono hsub hspan
  have hcard_lt : (R.erase w).card < R.card := Finset.card_erase_lt_of_mem hw
  have hle : S.eLive R ≤ S.eLive (R.erase w) := (hopt (R.erase w) hspan_er).1
  have hnot_le : ¬ S.eLive (R.erase w) ≤ S.eLive R := by
    intro hle'
    have hcard_le := (hopt (R.erase w) hspan_er).2 hle'
    omega
  have hub := S.eLive_le_add_card_sdiff hsub hspan.1
  have hsdiff : R \ R.erase w = {w} := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hzR, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hzR⟩
    · rintro rfl
      exact ⟨hw, fun h => h.1 rfl⟩
  rw [hsdiff, Finset.card_singleton] at hub
  omega

/-! ## Section B: Polarity-Normalized Zero-Ejection Pair Creation & Two-Unpaired Minimal Gates -/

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
      exact ⟨S, hcomp, hspan, rfl, rfl, rfl, rfl, rfl, hx_unp, hvR, hex_y⟩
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
      have hvR_base₁ : vR ∈ S₁.baseVars := by
        have hb_eq : S₁.baseVars = S.baseVars := by
          ext z
          simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hx_par]
          · by_cases hzv : z = vL
            · subst hzv; simp [hvL_aux]
            · simp [hzx, hzv]
        rwa [hb_eq]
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
      exact ⟨S₁, hc₁, hs₁ hspan, hp₁, hm₁, rfl, rfl, rfl, hvL_unp₁, hvR_base₁, hex_y₁⟩
  rcases hstep₁ with
    ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hvL_unp₁, hvR_base₁, y, hy_unp₁, hyvL, hyR1⟩
  -- Step 2: ensure `vR ∈ S₂.unpairedParams` without displacing `vL ∈ S₁.unpairedParams`.
  rcases Finset.mem_union.mp hvR_base₁ with hvR_par₁ | hvR_aux₁
  · have hvR_eq_y : vR = y := by
      have hy_par₁ : y ∈ S₁.params := (Finset.mem_sdiff.mp hy_unp₁).1
      rw [S₁.wireImpulse_apply] at hyR1
      simp only [hy_par₁, hvR_par₁, ↓reduceIte] at hyR1
      by_contra hneq
      simp [Ne.symm hneq] at hyR1
    subst hvR_eq_y
    exact ⟨S₁, hc₁, hs₁, hp₁, hm₁, hgv₁, hgates₁, hout₁, hvL_unp₁, hy_unp₁⟩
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
    exact ⟨S₂, hc₂, hs₂ hs₁, hp₂.trans hp₁, hm₂.trans hm₁,
      hgv₁, hgates₁, hout₁, hvL_unp₂, hvR_unp₂⟩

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
    ⟨S₂, hc₂, hs₂, hp₂, hm₂, hgv₂, hgates₂, hout₂, hvL₂, hvR₂⟩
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

/-! ## Section C: One-Hot Parity-Flip Multi-Pair Unroll & Post-Unroll Optimal-Bank Saturation -/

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

/-- **Post-Unroll Clean Saturation + Optimal-Bank Re-Indexing
(`bothActiveFinsetUnroll_optimalBank_psi_step`)**:
combining `bothActiveFinsetUnroll_cascade_psi_step` (`P.Nonempty`) with
`exists_psiCleanReduced_descendant` and `exists_optimal_cheapSpanIndep` produces a
`Ψ`-optimally clean-reduced descendant `(S₃, R₃)` strictly below `S.fullMeasure` satisfying
`S₃.psiPotential R₃ + |K_all| + |B| ≤ S.psiPotential R + 3 * |P|`, capturing both all subsequent
short-equation / single-input-gate reductions and all pre-existing `U₀`-relays unlocked into
`S₃.cheapCoords`. -/
theorem bothActiveFinsetUnroll_optimalBank_psi_step {n : ℕ}
    (S S_mid : FairSemiCircuit n) (R P : Finset ℕ) (mode : ℕ → PairUnrollMode)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hspan : S.CheapSpanIndep R)
    (hP : P ⊆ S.halfPairs ∩ S.bothActivePairedVars)
    (hP_ne : P.Nonempty)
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
    ∃ (S₂ S₃ : FairSemiCircuit n) (B R₃ : Finset ℕ),
      S₂.ComputesOnPairs f ∧
      B = P.image (S.survVar mode) ∩ S₂.u0Vars ∧
      S₂.CheapSpanIndep (R ∪ B) ∧
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep R₃ ∧
      S₃.IsPsiOptimalReduced R₃ f ∧
      S₃.psiPotential R₃ ≤ S₂.psiPotential (R ∪ B) ∧
      S₃.psiPotential R₃ + (K_all.card : ℤ) + (B.card : ℤ) ≤
        S.psiPotential R + 3 * (P.card : ℤ) ∧
      S₃.fullMeasure < S.fullMeasure := by
  intro K_all
  rcases bothActiveFinsetUnroll_cascade_psi_step S S_mid R P mode hspan hP
      hcomp_m hu0_m hcheap_m hprojR_m hunp_m hdisj_c_m hpsi_m hmeas_le_m hmeas_lt_m
      K₀ K_pin hK₀_sub hK₀_val hKpin_sub hKpin_const with
    ⟨S₂, B, hc₂, hB_eq, hs₂, _, hpsi₂, _, hlt₂⟩
  rcases S₂.exists_psiCleanReduced_descendant (R ∪ B) hc₂ hs₂ with
    ⟨S₃, R_desc, hc₃, hs_desc, hred₃, hpsi_desc, hmeas_desc⟩
  rcases S₃.exists_optimal_cheapSpanIndep hs_desc with ⟨R₃, hs₃, hpsi_opt, hopt₃⟩
  have hred_opt : S₃.IsPsiCleanReduced R₃ f := hred₃.of_le hpsi_opt le_rfl
  exact ⟨S₂, S₃, B, R₃, hc₂, hB_eq, hs₂, hc₃, hs₃, ⟨hred_opt, hopt₃⟩,
    le_trans hpsi_opt hpsi_desc,
    by dsimp only [K_all] at hpsi₂ ⊢; omega,
    lt_of_le_of_lt hmeas_desc (hlt₂ (Or.inl hP_ne))⟩

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
