module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import TruthMines.Results.PvsNPCircuitReductions.FairSemiCircuitCore

/-!
# Atomic Reductions and Parameter-Space Transformations on Fair Semi-Circuits

Implements and verifies all nine atomic transformations required for Mishra–Santhanam Rev 1
parameter-space gate elimination and our `(4n - 10d + 6 u₀ + 7)` quantitative sharpening:

1. `deleteSingleInputGate` (`D1` / constant-or-literal gate rerouting on `Z(P)`),
2. `deleteUnusedGate` (`D2` / dead non-output gate deletion),
3. `deleteShortEquation` (`D3` / `≤ 2`-term affine equation elimination),
4. `moveAffineGate` (moving a minimal affine gate from `gateVars` into the affine equation layer),
5. `swapParamAux` (`AR` / bijective parameter-auxiliary role exchange),
6. `deleteUnitParamEquation` (`D4` / isolated equation-parameter elimination via `AR` + removal),
7. `fixUnpairedConst` (`UF` / fixing an unpaired parameter to a constant),
8. `fixPairedZero` and `fixPairedComplement` (`PF` / fixing a paired parameter along `p = 0` or
   `p = r + 1`),
9. `complementUnpairedParam` and `createPair` (`PC` / in-place unpaired negation and pair creation).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.Results.PvsNPCircuitReductions

namespace FairSemiCircuit

/-! ## Section A: Pin & Equation Rerouting Primitives -/

/-- Reroutes occurrences of variable `src` in `g : SemiGate` to `(target, offset)`. -/
def rerouteSemiGate (src : ℕ) (target : Option ℕ) (offset : ZMod 2) (g : SemiGate) : SemiGate where
  op := fun a b =>
    g.op (if g.left = some src then a + offset else a)
         (if g.right = some src then b + offset else b)
  left := if g.left = some src then target else g.left
  right := if g.right = some src then target else g.right

/-- Reroutes occurrences of variable `src` in `out : SemiOutput` to `(target, offset)`. -/
def rerouteSemiOutput (src : ℕ) (target : Option ℕ) (offset : ZMod 2) (out : SemiOutput) :
    SemiOutput :=
  if out.wire = some src then
    { wire := target, neg := out.neg + offset }
  else out

/-- Symmetric-difference substitution of `src ← target` (`none` or `some w` with `w ≠ src`) inside
an `𝔽₂`-linear equation term set `terms : Finset ℕ`. -/
def substEqTerms (src : ℕ) (target : Option ℕ) (terms : Finset ℕ) : Finset ℕ :=
  if src ∈ terms then
    match target with
    | none => terms.erase src
    | some w =>
        if w ∈ terms.erase src then (terms.erase src).erase w
        else insert w (terms.erase src)
  else terms

/-- Evaluates an `Option ℕ` pin under an arbitrary variable valuation `val : ℕ → ZMod 2`. -/
def optVal (val : ℕ → ZMod 2) : Option ℕ → ZMod 2
  | none => 0
  | some w => val w

/-- Converts an `Option ℕ` pin to its singleton-or-empty `Finset ℕ`. -/
def optToFinset : Option ℕ → Finset ℕ
  | none => ∅
  | some w => {w}

lemma zmod_two_eq_add_iff (a b c : ZMod 2) : a = b + c ↔ a + c = b := by
  revert a b c
  decide

/-- Updated equation RHS when substituting `src ← target + offset`. -/
def substEqRhs (src : ℕ) (offset : ZMod 2) (terms : Finset ℕ) (rhs : ZMod 2) : ZMod 2 :=
  if src ∈ terms then rhs + offset else rhs

lemma substEqTerms_notMem_src {src : ℕ} {target : Option ℕ}
    (ht : ∀ w ∈ target, w ≠ src) (terms : Finset ℕ) :
    src ∉ substEqTerms src target terms := by
  unfold substEqTerms
  by_cases hsrc : src ∈ terms
  · simp only [hsrc, ↓reduceIte]
    cases target with
    | none => exact Finset.notMem_erase src terms
    | some w =>
        have hwne : w ≠ src := ht w rfl
        dsimp only
        by_cases hw : w ∈ terms.erase src
        · simp only [hw, ↓reduceIte]
          intro hmem
          exact Finset.notMem_erase src terms (Finset.erase_subset w _ hmem)
        · simp only [hw, ↓reduceIte, Finset.mem_insert, not_or]
          exact ⟨hwne.symm, Finset.notMem_erase src terms⟩
  · simp [hsrc]

lemma substEqTerms_subset {src : ℕ} {target : Option ℕ} {S : Finset ℕ}
    (ht : ∀ w ∈ target, w ∈ S.erase src) {terms : Finset ℕ} (hsub : terms ⊆ S) :
    substEqTerms src target terms ⊆ S.erase src := by
  intro z hz
  have hnot_src : z ≠ src := fun h => substEqTerms_notMem_src
    (fun w hw heq => (Finset.mem_erase.mp (ht w hw)).1 heq) terms (h ▸ hz)
  refine Finset.mem_erase.mpr ⟨hnot_src, ?_⟩
  unfold substEqTerms at hz
  by_cases hsrc : src ∈ terms
  · simp only [hsrc, ↓reduceIte] at hz
    cases target with
    | none => exact hsub (Finset.erase_subset src terms hz)
    | some w =>
        dsimp only at hz
        by_cases hw : w ∈ terms.erase src
        · simp only [hw, ↓reduceIte] at hz
          exact hsub (Finset.erase_subset _ _ (Finset.erase_subset _ _ hz))
        · simp only [hw, ↓reduceIte, Finset.mem_insert] at hz
          rcases hz with rfl | hrest
          · exact (Finset.mem_erase.mp (ht z rfl)).2
          · exact hsub (Finset.erase_subset src terms hrest)
  · simp only [hsrc, ↓reduceIte] at hz
    exact hsub hz

lemma substEqTerms_card_le {src : ℕ} {target : Option ℕ} {terms : Finset ℕ} {k : ℕ}
    (hcard : terms.card ≤ k) :
    (substEqTerms src target terms).card ≤ k := by
  unfold substEqTerms
  by_cases hsrc : src ∈ terms
  · simp only [hsrc, ↓reduceIte]
    have her : (terms.erase src).card + 1 = terms.card := Finset.card_erase_add_one hsrc
    cases target with
    | none =>
        dsimp only
        omega
    | some w =>
        dsimp only
        by_cases hw : w ∈ terms.erase src
        · simp only [hw, ↓reduceIte]
          have her₂ := Finset.card_erase_le (s := terms.erase src) (a := w)
          omega
        · simp only [hw, ↓reduceIte, Finset.card_insert_of_notMem hw]
          omega
  · simp [hsrc, hcard]

/-- Algebraic soundness of `substEqTerms` and `substEqRhs` over `ZMod 2`. -/
lemma sum_substEqTerms_eq {src : ℕ} {target : Option ℕ} {offset : ZMod 2}
    (_ht : ∀ w ∈ target, w ≠ src) (terms : Finset ℕ) (rhs : ZMod 2) (val : ℕ → ZMod 2)
    (hval_src : val src = optVal val target + offset) :
    ((∑ z ∈ substEqTerms src target terms, val z) = substEqRhs src offset terms rhs) ↔
      ((∑ z ∈ terms, val z) = rhs) := by
  have hlin₁ : ∀ s r o : ZMod 2, (s = r + o) ↔ (o + s = r) := by
    intro s r o; revert s r o; decide
  have hlin₂ : ∀ w s r o : ZMod 2, (w + s = r + o) ↔ ((w + o) + s = r) := by
    intro w s r o; revert w s r o; decide
  unfold substEqTerms substEqRhs
  by_cases hsrc : src ∈ terms
  · simp only [hsrc, ↓reduceIte]
    have hsplit : (∑ z ∈ terms, val z) = val src + ∑ z ∈ terms.erase src, val z := by
      conv_lhs => rw [← Finset.insert_erase hsrc]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    rw [hsplit, hval_src]
    cases target with
    | none =>
        dsimp [optVal]
        rw [zero_add]
        exact hlin₁ _ _ _
    | some w =>
        dsimp [optVal]
        by_cases hw : w ∈ terms.erase src
        · simp only [hw, ↓reduceIte]
          have hw_split :
              (∑ z ∈ terms.erase src, val z) = val w + ∑ z ∈ (terms.erase src).erase w, val z := by
            conv_lhs => rw [← Finset.insert_erase hw]
            rw [Finset.sum_insert (Finset.notMem_erase _ _)]
          rw [hw_split]
          have hcancel :
              (val w + offset) + (val w + ∑ z ∈ (terms.erase src).erase w, val z) =
                offset + ∑ z ∈ (terms.erase src).erase w, val z := by
            have hcc : ∀ a b c : ZMod 2, (a + b) + (a + c) = b + c := by
              intro a b c; revert a b c; decide
            exact hcc _ _ _
          rw [hcancel]
          exact hlin₁ _ _ _
        · simp only [hw, ↓reduceIte, Finset.sum_insert hw]
          exact hlin₂ _ _ _ _
  · simp [hsrc]

/-! ## Section B: Gate Deletions (`D1` and `D2`) -/

/-- **`D1` (Deleting a Gate Computing a Constant or Input Literal on `Z(P)`)**:
Removes `gElim ∈ S.gateVars` and reroutes it to `(target, offset)` (`target` either `none` or one
of `gElim`'s own inputs), preserving `effDim` and `ComputesOnPairs`, strictly decreasing
`stepMeasure`, and decreasing `potential` by at least `1`. -/
def deleteSingleInputGate {n : ℕ} (S : FairSemiCircuit n)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (target : Option ℕ)
    (htarget : target = none ∨ target = (S.gates gElim).left ∨ target = (S.gates gElim).right)
    (offset : ZMod 2) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars.erase gElim
  gates := fun g => rerouteSemiGate gElim target offset (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput gElim target offset S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := S.disj_params_aux
  disj_params_gates := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_gates
  disj_aux_gates := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := S.eq_card
  eqTerms_sub := S.eqTerms_sub
  eqTerms_card := S.eqTerms_card
  homog_uniq := S.homog_uniq
  gate_left_valid := by
    intro g hg_er v hv
    have hg_mem : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
    have htarget_valid :
        ∀ w ∈ target,
          w ∈ S.params ∪ S.auxVars ∪ S.gateVars.erase gElim ∧
          (w ∈ S.gateVars → S.topo w < S.topo gElim) := by
      intro w hw
      rcases htarget with rfl | hleft | hright
      · simp at hw
      · rw [hleft] at hw
        rcases S.gate_left_valid gElim hg w hw with ⟨hmem, htop⟩
        refine ⟨?_, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hgw
        · exact Finset.mem_union_left _ hbase
        · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
      · rw [hright] at hw
        rcases S.gate_right_valid gElim hg w hw with ⟨hmem, htop⟩
        refine ⟨?_, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hgw
        · exact Finset.mem_union_left _ hbase
        · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).left = some gElim
    · simp only [heq, ↓reduceIte] at hv
      rcases htarget_valid v hv with ⟨hmem, htop_w⟩
      have htop_J : S.topo gElim < S.topo g :=
        (S.gate_left_valid g hg_mem gElim heq).2 hg
      exact ⟨hmem, fun hvg => Nat.lt_trans (htop_w (Finset.erase_subset _ _ hvg)) htop_J⟩
    · simp only [heq, ↓reduceIte] at hv
      rcases S.gate_left_valid g hg_mem v hv with ⟨hmem, htop⟩
      refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · exact Finset.mem_union_left _ hbase
      · have hv_ne : v ≠ gElim := fun h => heq (by simpa [h] using hv)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  gate_right_valid := by
    intro g hg_er v hv
    have hg_mem : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
    have htarget_valid :
        ∀ w ∈ target,
          w ∈ S.params ∪ S.auxVars ∪ S.gateVars.erase gElim ∧
          (w ∈ S.gateVars → S.topo w < S.topo gElim) := by
      intro w hw
      rcases htarget with rfl | hleft | hright
      · simp at hw
      · rw [hleft] at hw
        rcases S.gate_left_valid gElim hg w hw with ⟨hmem, htop⟩
        refine ⟨?_, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hgw
        · exact Finset.mem_union_left _ hbase
        · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
      · rw [hright] at hw
        rcases S.gate_right_valid gElim hg w hw with ⟨hmem, htop⟩
        refine ⟨?_, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hgw
        · exact Finset.mem_union_left _ hbase
        · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).right = some gElim
    · simp only [heq, ↓reduceIte] at hv
      rcases htarget_valid v hv with ⟨hmem, htop_w⟩
      have htop_J : S.topo gElim < S.topo g :=
        (S.gate_right_valid g hg_mem gElim heq).2 hg
      exact ⟨hmem, fun hvg => Nat.lt_trans (htop_w (Finset.erase_subset _ _ hvg)) htop_J⟩
    · simp only [heq, ↓reduceIte] at hv
      rcases S.gate_right_valid g hg_mem v hv with ⟨hmem, htop⟩
      refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · exact Finset.mem_union_left _ hbase
      · have hv_ne : v ≠ gElim := fun h => heq (by simpa [h] using hv)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  output_valid := by
    intro v hv
    dsimp [rerouteSemiOutput] at hv
    by_cases heq : S.output.wire = some gElim
    · simp only [heq, ↓reduceIte] at hv
      rcases htarget with rfl | hleft | hright
      · simp at hv
      · rw [hleft] at hv
        rcases S.gate_left_valid gElim hg v hv with ⟨hmem, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hvg
        · exact Finset.mem_union_left _ hbase
        · have hv_ne : v ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hvg)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
      · rw [hright] at hv
        rcases S.gate_right_valid gElim hg v hv with ⟨hmem, htop⟩
        rcases Finset.mem_union.mp hmem with hbase | hvg
        · exact Finset.mem_union_left _ hbase
        · have hv_ne : v ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hvg)
          exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
    · simp only [heq, ↓reduceIte] at hv
      have hmem := S.output_valid v hv
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · exact Finset.mem_union_left _ hbase
      · have hv_ne : v ≠ gElim := fun h => heq (by simpa [h] using hv)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  phi_inj := S.phi_inj

theorem deleteSingleInputGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (target : Option ℕ)
    (htarget : target = none ∨ target = (S.gates gElim).left ∨ target = (S.gates gElim).right)
    (offset : ZMod 2)
    (hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u gElim = S.evalOpt u target + offset) :
    let S' := S.deleteSingleInputGate gElim hg target htarget offset
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize + 1 = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
    S'.potential + 1 ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  let S' := S.deleteSingleInputGate gElim hg target htarget offset
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    symm
    apply S'.solveAux_unique u (S.solveAux u)
    · exact (S.solveAux_spec u).1
    · exact (S.solveAux_spec u).2
  have htarget_info :
      ∀ w ∈ target,
        w ∈ S.params ∪ S.auxVars ∪ S'.gateVars ∧
        (w ∈ S.gateVars → S.topo w < S.topo gElim) := by
    intro w hw
    rcases htarget with rfl | hleft | hright
    · simp at hw
    · rw [hleft] at hw
      rcases S.gate_left_valid gElim hg w hw with ⟨hmem, htop⟩
      refine ⟨?_, htop⟩
      rcases Finset.mem_union.mp hmem with hbase | hgw
      · exact Finset.mem_union_left _ hbase
      · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
    · rw [hright] at hw
      rcases S.gate_right_valid gElim hg w hw with ⟨hmem, htop⟩
      refine ⟨?_, htop⟩
      rcases Finset.mem_union.mp hmem with hbase | hgw
      · exact Finset.mem_union_left _ hbase
      · have hw_ne : w ≠ gElim := fun h => Nat.lt_irrefl _ (h ▸ htop hgw)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hgw⟩)
  have hbase_eq :
      ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
        S'.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u hva, hsolve u]
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2), S.inPairZeroSet u →
        ∀ (h : ℕ) (z : ℕ), z ∈ S'.gateVars → S.topo z = h →
          S'.evalVar u z = S.evalVar u z := by
    intro u hu h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      have hz_old : z ∈ S.gateVars := Finset.erase_subset _ _ hzg
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hz_old]
      have hleg :
          ∀ (pin : Option ℕ),
            (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧
              (w ∈ S.gateVars → S.topo w < S.topo z)) →
            (if pin = some gElim then
              S'.evalOpt u target + offset
             else
              S'.evalOpt u pin) = S.evalOpt u pin := by
        intro pin hpin
        by_cases heq : pin = some gElim
        · simp only [heq, ↓reduceIte]
          have htop_J : S.topo gElim < h := by
            rw [← htop]
            exact (hpin gElim heq).2 hg
          have ht_eq : S'.evalOpt u target = S.evalOpt u target := by
            cases ht : target with
            | none => rfl
            | some w =>
                dsimp [evalOpt]
                rcases htarget_info w ht with ⟨hw_mem, hw_top⟩
                rcases Finset.mem_union.mp hw_mem with hwb | hwg'
                · exact hbase_eq u w hwb
                · exact ih (S.topo w)
                    (Nat.lt_trans (hw_top (Finset.erase_subset _ _ hwg')) htop_J) w hwg' rfl
          rw [ht_eq]
          dsimp [evalOpt]
          exact (hsem u hu).symm
        · simp only [heq, ↓reduceIte]
          cases hp : pin with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hw_ne : w ≠ gElim := fun h => heq (by simpa [h] using hp)
              rcases hpin w hp with ⟨hw_mem, hw_top⟩
              rcases Finset.mem_union.mp hw_mem with hwb | hwg
              · exact hbase_eq u w hwb
              · have hwg' : w ∈ S'.gateVars := Finset.mem_erase.mpr ⟨hw_ne, hwg⟩
                exact ih (S.topo w) (htop ▸ hw_top hwg) w hwg' rfl
      have hl_val := hleg (S.gates z).left (S.gate_left_valid z hz_old)
      have hr_val := hleg (S.gates z).right (S.gate_right_valid z hz_old)
      change (S.gates z).op
        (if (S.gates z).left = some gElim then
          S'.evalOpt u (if (S.gates z).left = some gElim then target else (S.gates z).left) + offset
         else
          S'.evalOpt u (if (S.gates z).left = some gElim then target else (S.gates z).left))
        (if (S.gates z).right = some gElim then
          S'.evalOpt u (if (S.gates z).right = some gElim then target else (S.gates z).right) + offset
         else
          S'.evalOpt u (if (S.gates z).right = some gElim then target else (S.gates z).right)) = _
      have hl_simp :
          (if (S.gates z).left = some gElim then
            S'.evalOpt u (if (S.gates z).left = some gElim then target else (S.gates z).left) + offset
           else
            S'.evalOpt u (if (S.gates z).left = some gElim then target else (S.gates z).left)) =
          (if (S.gates z).left = some gElim then S'.evalOpt u target + offset
           else S'.evalOpt u (S.gates z).left) := by
        by_cases hc : (S.gates z).left = some gElim <;> simp [hc]
      have hr_simp :
          (if (S.gates z).right = some gElim then
            S'.evalOpt u (if (S.gates z).right = some gElim then target else (S.gates z).right) + offset
           else
            S'.evalOpt u (if (S.gates z).right = some gElim then target else (S.gates z).right)) =
          (if (S.gates z).right = some gElim then S'.evalOpt u target + offset
           else S'.evalOpt u (S.gates z).right) := by
        by_cases hc : (S.gates z).right = some gElim <;> simp [hc]
      rw [hl_simp, hr_simp, hl_val, hr_val]
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu
    have hzero : S.inPairZeroSet u := hu
    have hphi_eq : S'.phi u = S.phi u := rfl
    rw [hphi_eq, ← hcomp u hzero]
    unfold eval
    change S'.evalOpt u (rerouteSemiOutput gElim target offset S.output).wire +
      (rerouteSemiOutput gElim target offset S.output).neg =
      S.evalOpt u S.output.wire + S.output.neg
    unfold rerouteSemiOutput
    by_cases hout : S.output.wire = some gElim
    · simp only [hout, ↓reduceIte]
      have ht_eq : S'.evalOpt u target = S.evalOpt u target := by
        cases ht : target with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (htarget_info w ht).1 with hwb | hwg'
            · exact hbase_eq u w hwb
            · exact hgate_eq u hzero (S.topo w) w hwg' rfl
      rw [ht_eq]
      change S.evalOpt u target + (S.output.neg + offset) = S.evalVar u gElim + S.output.neg
      rw [hsem u hzero]
      ring
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hw_ne : w ≠ gElim := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · exact hbase_eq u w hwb
          · exact hgate_eq u hzero (S.topo w) w (Finset.mem_erase.mpr ⟨hw_ne, hwg⟩) rfl
  have hsize : S'.semiSize + 1 = S.semiSize := by
    dsimp [S', deleteSingleInputGate, semiSize]
    have her := Finset.card_erase_add_one hg
    omega
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    refine Finset.mem_filter.mpr ⟨hp_unp, ?_⟩
    by_cases heq_pos : 1 ≤ (S.eqChildren p).card
    · unfold varDeg; omega
    · have heq_zero : (S.eqChildren p).card = 0 := by omega
      have heq_same : S'.eqChildren p = S.eqChildren p := rfl
      have hgate_pos : 1 ≤ (S'.gateChildren p).card := by
        unfold varDeg at hp_deg
        rw [heq_same, heq_zero] at hp_deg
        omega
      rcases Finset.card_pos.mp (by omega : 0 < (S'.gateChildren p).card) with ⟨g, hg_ch⟩
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_er, hlr⟩
      have hg_old : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
      dsimp [S', deleteSingleInputGate, rerouteSemiGate] at hlr
      have hp_in_old : ∃ g₀ ∈ S.gateVars,
          (S.gates g₀).left = some p ∨ (S.gates g₀).right = some p := by
        rcases hlr with hl | hr
        · by_cases hc : (S.gates g).left = some gElim
          · simp only [hc, ↓reduceIte] at hl
            rcases htarget with hnone | hleft | hright
            · rw [hl] at hnone; simp at hnone
            · exact ⟨gElim, hg, Or.inl (hleft.symm.trans hl)⟩
            · exact ⟨gElim, hg, Or.inr (hright.symm.trans hl)⟩
          · simp only [hc, ↓reduceIte] at hl
            exact ⟨g, hg_old, Or.inl hl⟩
        · by_cases hc : (S.gates g).right = some gElim
          · simp only [hc, ↓reduceIte] at hr
            rcases htarget with hnone | hleft | hright
            · rw [hr] at hnone; simp at hnone
            · exact ⟨gElim, hg, Or.inl (hleft.symm.trans hr)⟩
            · exact ⟨gElim, hg, Or.inr (hright.symm.trans hr)⟩
          · simp only [hc, ↓reduceIte] at hr
            exact ⟨g, hg_old, Or.inr hr⟩
      rcases hp_in_old with ⟨g₀, hg₀_mem, hg₀_lr⟩
      have hmem_ch : g₀ ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hg₀_mem, hg₀_lr⟩
      have hpos_old : 1 ≤ (S.gateChildren p).card :=
        Finset.card_pos.mpr ⟨g₀, hmem_ch⟩
      unfold varDeg
      omega
  have hused_card : S'.usedUnpairedParams.card ≤ S.usedUnpairedParams.card :=
    Finset.card_le_card hused
  have hpot : S'.potential + 1 ≤ S.potential := by
    unfold potential
    have hpairs : S'.numPairs = S.numPairs := rfl
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    unfold stepMeasure
    have hp_card : S'.params.card = S.params.card := rfl
    have hg_card : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
    omega
  exact ⟨hcomp', rfl, rfl, hsize, hused, hpot, hmeas⟩


/-- **`D2` (Deleting an Unused Non-Output Gate)**:
Removes `gElim ∈ S.gateVars` with `S.gateChildren gElim = ∅` and `S.output.wire ≠ some gElim`. -/
def deleteUnusedGate {n : ℕ} (S : FairSemiCircuit n)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (hno_ch : S.gateChildren gElim = ∅)
    (hnot_out : S.output.wire ≠ some gElim) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars.erase gElim
  gates := S.gates
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := S.disj_params_aux
  disj_params_gates := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_gates
  disj_aux_gates := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := S.eq_card
  eqTerms_sub := S.eqTerms_sub
  eqTerms_card := S.eqTerms_card
  homog_uniq := S.homog_uniq
  gate_left_valid := by
    intro g hg_er v hv
    have hg_old : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
    rcases S.gate_left_valid g hg_old v hv with ⟨hmem, htop⟩
    refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
    rcases Finset.mem_union.mp hmem with hbase | hvg
    · exact Finset.mem_union_left _ hbase
    · have hv_ne : v ≠ gElim := by
        intro hveq
        subst hveq
        have hch : g ∈ S.gateChildren v :=
          Finset.mem_filter.mpr ⟨hg_old, Or.inl hv⟩
        rw [hno_ch] at hch
        exact Finset.notMem_empty _ hch
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  gate_right_valid := by
    intro g hg_er v hv
    have hg_old : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
    rcases S.gate_right_valid g hg_old v hv with ⟨hmem, htop⟩
    refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
    rcases Finset.mem_union.mp hmem with hbase | hvg
    · exact Finset.mem_union_left _ hbase
    · have hv_ne : v ≠ gElim := by
        intro hveq
        subst hveq
        have hch : g ∈ S.gateChildren v :=
          Finset.mem_filter.mpr ⟨hg_old, Or.inr hv⟩
        rw [hno_ch] at hch
        exact Finset.notMem_empty _ hch
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  output_valid := by
    intro v hv
    rcases Finset.mem_union.mp (S.output_valid v hv) with hbase | hvg
    · exact Finset.mem_union_left _ hbase
    · have hv_ne : v ≠ gElim := fun h => hnot_out (by simpa [h] using hv)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hvg⟩)
  phi_inj := S.phi_inj

theorem deleteUnusedGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (hno_ch : S.gateChildren gElim = ∅)
    (hnot_out : S.output.wire ≠ some gElim) :
    let S' := S.deleteUnusedGate gElim hg hno_ch hnot_out
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize + 1 = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
    S'.potential + 1 ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  let S' := S.deleteUnusedGate gElim hg hno_ch hnot_out
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    symm
    exact S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2
  have hbase_eq :
      ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
        S'.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u hva, hsolve u]
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2) (h : ℕ) (z : ℕ), z ∈ S'.gateVars → S.topo z = h →
        S'.evalVar u z = S.evalVar u z := by
    intro u h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      have hz_old : z ∈ S.gateVars := Finset.erase_subset _ _ hzg
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hz_old]
      change (S.gates z).op (S'.evalOpt u (S.gates z).left) (S'.evalOpt u (S.gates z).right) =
        (S.gates z).op (S.evalOpt u (S.gates z).left) (S.evalOpt u (S.gates z).right)
      congr 1
      · cases hl : (S.gates z).left with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_left_valid z hzg w hl).1 with hwb | hwg'
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (S'.gate_left_valid z hzg w hl).2 hwg') w hwg' rfl
      · cases hr : (S.gates z).right with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_right_valid z hzg w hr).1 with hwb | hwg'
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (S'.gate_right_valid z hzg w hr).2 hwg') w hwg' rfl
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu
    have hphi_eq : S'.phi u = S.phi u := rfl
    rw [hphi_eq, ← hcomp u hu]
    unfold eval
    change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
    congr 1
    cases hw : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (S'.output_valid w hw) with hwb | hwg'
        · exact hbase_eq u w hwb
        · exact hgate_eq u (S.topo w) w hwg' rfl
  have hsize : S'.semiSize + 1 = S.semiSize := by
    dsimp [S', deleteUnusedGate, semiSize]
    have her := Finset.card_erase_add_one hg
    omega
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    refine Finset.mem_filter.mpr ⟨hp_unp, ?_⟩
    have hsub_ch : S'.gateChildren p ⊆ S.gateChildren p := by
      intro g hg_ch
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_er, hlr⟩
      exact Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hg_er, hlr⟩
    have hle_ch := Finset.card_le_card hsub_ch
    have heq_ch : S'.eqChildren p = S.eqChildren p := rfl
    unfold varDeg at hp_deg ⊢
    rw [heq_ch] at hp_deg
    omega
  have hused_card := Finset.card_le_card hused
  have hpot : S'.potential + 1 ≤ S.potential := by
    unfold potential
    have hpairs : S'.numPairs = S.numPairs := rfl
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    unfold stepMeasure
    have hp_card : S'.params.card = S.params.card := rfl
    have hg_card : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
    omega
  exact ⟨hcomp', rfl, rfl, hsize, hused, hpot, hmeas⟩

/-! ## Section C: Short Equation Deletion (`D3`) and Moving Affine Gates -/

/-- Every equation `eElim ∈ S.eqIds` contains at least one auxiliary variable in `S.auxVars`. -/
lemma exists_auxVar_in_equation {n : ℕ} (S : FairSemiCircuit n)
    {eElim : ℕ} (he : eElim ∈ S.eqIds) :
    ∃ vElim ∈ S.eqTerms eElim ∩ S.auxVars, True := by
  by_contra hnot
  have hemp : S.eqTerms eElim ∩ S.auxVars = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact hnot ⟨v, hv, trivial⟩
  let target : S.eqIds → ZMod 2 := fun e => if e.val = eElim then 1 else 0
  rcases S.auxOp_bijective.2 target with ⟨vSub, hvSub⟩
  have hval := congrFun hvSub ⟨eElim, he⟩
  dsimp [auxOp, target] at hval
  simp only [↓reduceIte] at hval
  have hzero : (∑ z ∈ S.auxVars.attach, if z.val ∈ S.eqTerms eElim then vSub z else 0) = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have hnot_mem : z.val ∉ S.eqTerms eElim := fun hmem => by
      have hin : z.val ∈ S.eqTerms eElim ∩ S.auxVars := Finset.mem_inter.mpr ⟨hmem, z.property⟩
      rw [hemp] at hin
      exact Finset.notMem_empty _ hin
    simp [hnot_mem]
  rw [hzero] at hval
  exact zero_ne_one hval

/-- Given `eElim ∈ S.eqIds` with `(S.eqTerms eElim).card ≤ 2` and `vElim ∈ S.eqTerms eElim ∩ S.auxVars`,
extracts `target : Option ℕ` (`none` or `some w` from `(S.eqTerms eElim).erase vElim`) such that
`(S.eqTerms eElim).erase vElim = match target with | none => ∅ | some w => {w}`. -/
lemma short_equation_target_exists {n : ℕ} (S : FairSemiCircuit n)
    {eElim vElim : ℕ} (_he : eElim ∈ S.eqIds) (hshort : (S.eqTerms eElim).card ≤ 2)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars) :
    ∃ target : Option ℕ,
      (∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim) ∧
      ((S.eqTerms eElim).erase vElim = optToFinset target) := by
  have hv_in : vElim ∈ S.eqTerms eElim := (Finset.mem_inter.mp hv).1
  have hcard_le : ((S.eqTerms eElim).erase vElim).card ≤ 1 := by
    have her := Finset.card_erase_add_one hv_in
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with hzero | hone
  · refine ⟨none, by simp, Finset.card_eq_zero.mp hzero⟩
  · rcases Finset.card_eq_one.mp hone with ⟨w, hw_eq⟩
    refine ⟨some w, ?_, hw_eq⟩
    intro z hz
    simp only [Option.mem_def, Option.some.injEq] at hz
    subst hz
    rw [hw_eq]
    exact Finset.mem_singleton_self w

/-- **`D3` (Deleting an Equation with `≤ 2` Nonconstant Terms)**:
Eliminates `vElim ∈ S.eqTerms eElim ∩ S.auxVars` and `eElim ∈ S.eqIds` using `target`
(`(S.eqTerms eElim).erase vElim = optToFinset target`), decreasing `semiSize` and `potential` by `1`
while preserving `effDim` and `ComputesOnPairs`. -/
def deleteShortEquation {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars.erase vElim
  eqIds := S.eqIds.erase eElim
  eqTerms := fun e => substEqTerms vElim target (S.eqTerms e)
  eqRhs := fun e => substEqRhs vElim (S.eqRhs eElim) (S.eqTerms e) (S.eqRhs e)
  gateVars := S.gateVars
  gates := fun g => rerouteSemiGate vElim target (S.eqRhs eElim) (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput vElim target (S.eqRhs eElim) S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_aux
  disj_params_gates := S.disj_params_gates
  disj_aux_gates := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := by
    have h₁ := Finset.card_erase_add_one he
    have h₂ := Finset.card_erase_add_one (Finset.mem_inter.mp hv).2
    have h₃ := S.eq_card
    omega
  eqTerms_sub := by
    intro e he_er
    have he_old : e ∈ S.eqIds := Finset.erase_subset _ _ he_er
    have ht_base : ∀ w ∈ target, w ∈ (S.params ∪ S.auxVars).erase vElim := by
      intro w hw
      have hw_er := htarget_mem w hw
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1,
        S.eqTerms_sub eElim he (Finset.erase_subset _ _ hw_er)⟩
    have hsub₁ := substEqTerms_subset ht_base (S.eqTerms_sub e he_old)
    intro z hz
    rcases Finset.mem_erase.mp (hsub₁ hz) with ⟨hz_ne, hz_un⟩
    rcases Finset.mem_union.mp hz_un with hzp | hza
    · exact Finset.mem_union_left _ hzp
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hz_ne, hza⟩)
  eqTerms_card := by
    intro e he_er
    exact substEqTerms_card_le (S.eqTerms_card e (Finset.erase_subset _ _ he_er))
  homog_uniq := by
    intro v' hv'_supp hv'_eq
    let vExt : ℕ → ZMod 2 := fun z =>
      if z = vElim then
        optVal (fun w => if w ∈ S.auxVars.erase vElim then v' w else 0) target
      else v' z
    have hvExt_supp : ∀ z, z ∉ S.auxVars → vExt z = 0 := by
      intro z hz
      have hne : z ≠ vElim := fun h => hz (h ▸ (Finset.mem_inter.mp hv).2)
      have hz_er : z ∉ S.auxVars.erase vElim := fun h => hz (Finset.erase_subset _ _ h)
      simp [vExt, hne, hv'_supp z hz_er]
    have hval_vElim :
        vExt vElim =
          optVal (fun w => if w ∈ S.params then 0 else vExt w) target + 0 := by
      dsimp [vExt]
      rw [add_zero]
      simp only [↓reduceIte]
      cases ht : target with
      | none => rfl
      | some w =>
          dsimp [optVal]
          have hw_er := htarget_mem w ht
          have hw_ne : w ≠ vElim := (Finset.mem_erase.mp hw_er).1
          have hw_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hw_er)
          rcases Finset.mem_union.mp hw_sub with hwp | hwa
          · have hnot_aux : w ∉ S.auxVars.erase vElim := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux hwp (Finset.erase_subset _ _ h)
            simp [hwp, hnot_aux]
          · have hnot_p : w ∉ S.params := fun hwp =>
              Finset.disjoint_left.mp S.disj_params_aux hwp hwa
            have hin_er : w ∈ S.auxVars.erase vElim := Finset.mem_erase.mpr ⟨hw_ne, hwa⟩
            simp [hnot_p, hin_er, hw_ne]
    have hvExt_all : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, vExt z) = 0 := by
      intro e he_old
      have hrew :
          (∑ z ∈ S.eqTerms e ∩ S.auxVars, vExt z) =
          ∑ z ∈ S.eqTerms e, (if z ∈ S.params then 0 else vExt z) := by
        have hsub_e := S.eqTerms_sub e he_old
        conv_lhs => rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z hz => ?_
        rcases Finset.mem_union.mp (hsub_e hz) with hzp | hza
        · have hnot_a : z ∉ S.auxVars := fun ha =>
            Finset.disjoint_left.mp S.disj_params_aux hzp ha
          simp [hnot_a, hzp]
        · have hnot_p : z ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp hza
          simp [hza, hnot_p]
      rw [hrew]
      by_cases heE : e = eElim
      · subst heE
        have hv_in : vElim ∈ S.eqTerms e := (Finset.mem_inter.mp hv).1
        have hv_notp : vElim ∉ S.params := fun hp =>
          Finset.disjoint_left.mp S.disj_params_aux hp (Finset.mem_inter.mp hv).2
        rw [← Finset.insert_erase hv_in, Finset.sum_insert (Finset.notMem_erase _ _)]
        simp only [hv_notp, ↓reduceIte]
        rw [htarget_eq, hval_vElim, add_zero]
        cases target with
        | none => simp [optToFinset, optVal]
        | some w =>
            simp [optToFinset, optVal, zmod_two_add_self]
      · have he_er : e ∈ S.eqIds.erase eElim := Finset.mem_erase.mpr ⟨heE, he_old⟩
        let val0 : ℕ → ZMod 2 := fun z => if z ∈ S.params then 0 else vExt z
        have hval0_src : val0 vElim = optVal val0 target + 0 := by
          have hv_notp : vElim ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp (Finset.mem_inter.mp hv).2
          dsimp [val0]
          simp only [hv_notp, ↓reduceIte]
          exact hval_vElim
        have hiff := sum_substEqTerms_eq
          (fun w hw => (Finset.mem_erase.mp (htarget_mem w hw)).1)
          (S.eqTerms e) 0 val0 hval0_src
        have hrhs0 : substEqRhs vElim 0 (S.eqTerms e) 0 = 0 := by
          unfold substEqRhs; split_ifs <;> simp
        rw [hrhs0] at hiff
        apply hiff.mp
        have heq_v' := hv'_eq e he_er
        rw [← heq_v']
        have hsub' :
            substEqTerms vElim target (S.eqTerms e) ⊆ S.params ∪ S.auxVars.erase vElim := by
          have ht_base : ∀ w ∈ target, w ∈ (S.params ∪ S.auxVars).erase vElim := by
            intro w hw
            have hw_er := htarget_mem w hw
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1,
              S.eqTerms_sub eElim he (Finset.erase_subset _ _ hw_er)⟩
          intro z hz
          rcases Finset.mem_erase.mp (substEqTerms_subset ht_base (S.eqTerms_sub e he_old) hz) with
            ⟨hne, hun⟩
          rcases Finset.mem_union.mp hun with hzp | hza
          · exact Finset.mem_union_left _ hzp
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hza⟩)
        conv_rhs => rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z hz => ?_
        rcases Finset.mem_union.mp (hsub' hz) with hzp | hza
        · have hnot_a : z ∉ S.auxVars.erase vElim := fun ha =>
            Finset.disjoint_left.mp S.disj_params_aux hzp (Finset.erase_subset _ _ ha)
          simp [val0, hzp, hnot_a]
        · have hnot_p : z ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp (Finset.erase_subset _ _ hza)
          have hne : z ≠ vElim := (Finset.mem_erase.mp hza).1
          simp [val0, hnot_p, hza, vExt, hne]
    have hvExt_zero := S.homog_uniq vExt hvExt_supp hvExt_all
    ext z
    by_cases hze : z = vElim
    · subst hze
      exact hv'_supp z (Finset.notMem_erase _ _)
    · have hz0 : vExt z = 0 := congrFun hvExt_zero z
      simpa [vExt, hze] using hz0
  gate_left_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).left = some vElim
    · simp only [heq, ↓reduceIte] at hv
      have hv_er := htarget_mem v hv
      have hv_ne : v ≠ vElim := (Finset.mem_erase.mp hv_er).1
      have hv_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hv_er)
      have hv_base : v ∈ S.params ∪ S.auxVars.erase vElim := by
        rcases Finset.mem_union.mp hv_sub with hvp | hva
        · exact Finset.mem_union_left _ hvp
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩)
      have hv_notg : v ∉ S.gateVars := by
        rcases Finset.mem_union.mp hv_sub with hvp | hva
        · exact Finset.disjoint_left.mp S.disj_params_gates hvp
        · exact Finset.disjoint_left.mp S.disj_aux_gates hva
      exact ⟨Finset.mem_union_left _ hv_base, fun hvg => (hv_notg hvg).elim⟩
    · simp only [heq, ↓reduceIte] at hv
      rcases S.gate_left_valid g hg v hv with ⟨hmem, htop⟩
      refine ⟨?_, htop⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · have hv_ne : v ≠ vElim := fun h => heq (by simpa [h] using hv)
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩))
      · exact Finset.mem_union_right _ hvg
  gate_right_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).right = some vElim
    · simp only [heq, ↓reduceIte] at hv
      have hv_er := htarget_mem v hv
      have hv_ne : v ≠ vElim := (Finset.mem_erase.mp hv_er).1
      have hv_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hv_er)
      have hv_base : v ∈ S.params ∪ S.auxVars.erase vElim := by
        rcases Finset.mem_union.mp hv_sub with hvp | hva
        · exact Finset.mem_union_left _ hvp
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩)
      have hv_notg : v ∉ S.gateVars := by
        rcases Finset.mem_union.mp hv_sub with hvp | hva
        · exact Finset.disjoint_left.mp S.disj_params_gates hvp
        · exact Finset.disjoint_left.mp S.disj_aux_gates hva
      exact ⟨Finset.mem_union_left _ hv_base, fun hvg => (hv_notg hvg).elim⟩
    · simp only [heq, ↓reduceIte] at hv
      rcases S.gate_right_valid g hg v hv with ⟨hmem, htop⟩
      refine ⟨?_, htop⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · have hv_ne : v ≠ vElim := fun h => heq (by simpa [h] using hv)
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩))
      · exact Finset.mem_union_right _ hvg
  output_valid := by
    intro v hv
    dsimp [rerouteSemiOutput] at hv
    by_cases heq : S.output.wire = some vElim
    · simp only [heq, ↓reduceIte] at hv
      have hv_er := htarget_mem v hv
      have hv_ne : v ≠ vElim := (Finset.mem_erase.mp hv_er).1
      have hv_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hv_er)
      rcases Finset.mem_union.mp hv_sub with hvp | hva
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩))
    · simp only [heq, ↓reduceIte] at hv
      rcases Finset.mem_union.mp (S.output_valid v hv) with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · have hv_ne : v ≠ vElim := fun h => heq (by simpa [h] using hv)
          exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hv_ne, hva⟩))
      · exact Finset.mem_union_right _ hvg
  phi_inj := S.phi_inj


theorem deleteShortEquation_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds)
    (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars)
    (target : Option ℕ)
    (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
    (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target) :
    let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize + 1 = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
    S'.potential + 1 ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
  have hv_in : vElim ∈ S.eqTerms eElim := (Finset.mem_inter.mp hv).1
  have hv_aux : vElim ∈ S.auxVars := (Finset.mem_inter.mp hv).2
  have hv_notp : vElim ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
  have hval_vElim :
      ∀ u : ℕ → ZMod 2,
        S.solveAux u vElim = S.evalOpt u target + S.eqRhs eElim := by
    intro u
    have hfull := S.solveAux_full_eq u he
    rw [← Finset.insert_erase hv_in, Finset.sum_insert (Finset.notMem_erase _ _)] at hfull
    simp only [hv_notp, ↓reduceIte] at hfull
    rw [htarget_eq] at hfull
    cases ht : target with
    | none =>
        rw [ht] at hfull
        dsimp [evalOpt, optToFinset] at hfull ⊢
        simpa using hfull
    | some w =>
        rw [ht] at hfull
        dsimp [optToFinset] at hfull
        simp only [Finset.sum_singleton] at hfull
        have hw_er := htarget_mem w ht
        have hw_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hw_er)
        have heval_w :
            (if w ∈ S.params then u w else S.solveAux u w) = S.evalOpt u (some w) := by
          dsimp [evalOpt]
          rcases Finset.mem_union.mp hw_sub with hwp | hwa
          · simp [hwp, S.evalVar_param u hwp]
          · have hnotp : w ∉ S.params := fun hp =>
              Finset.disjoint_left.mp S.disj_params_aux hp hwa
            simp [hnotp, S.evalVar_aux u hwa]
        rw [heval_w] at hfull
        have hadd :
            S.solveAux u vElim + S.evalOpt u (some w) + S.evalOpt u (some w) =
            S.eqRhs eElim + S.evalOpt u (some w) :=
          congrArg (fun t => t + S.evalOpt u (some w)) hfull
        rw [add_assoc, zmod_two_add_self, add_zero, add_comm] at hadd
        exact hadd
  have hsolve :
      ∀ (u : ℕ → ZMod 2) (z : ℕ), z ∈ S.auxVars.erase vElim →
        S'.solveAux u z = S.solveAux u z := by
    intro u z hz
    let cand : ℕ → ZMod 2 := fun k => if k ∈ S.auxVars.erase vElim then S.solveAux u k else 0
    suffices hcand : cand = S'.solveAux u by
      have hz_eq := (congrFun hcand z).symm
      dsimp [cand] at hz_eq
      simp only [hz, ↓reduceIte] at hz_eq
      exact hz_eq
    apply S'.solveAux_unique u cand
    · intro k hk
      have hk_er : k ∉ S.auxVars.erase vElim := hk
      simp only [cand, hk_er, ↓reduceIte]
    · intro e he_er
      have he_old : e ∈ S.eqIds := Finset.erase_subset _ _ he_er
      let fullOld : ℕ → ZMod 2 := fun k => if k ∈ S.params then u k else S.solveAux u k
      have hfull_e := S.solveAux_full_eq u he_old
      have hsrc : fullOld vElim = optVal fullOld target + S.eqRhs eElim := by
        dsimp [fullOld]
        simp only [hv_notp, ↓reduceIte]
        rw [hval_vElim u]
        congr 1
        cases ht : target with
        | none => rfl
        | some w =>
            dsimp [evalOpt, optVal]
            have hw_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ (htarget_mem w ht))
            rcases Finset.mem_union.mp hw_sub with hwp | hwa
            · simp [hwp, S.evalVar_param u hwp]
            · have hnotp : w ∉ S.params := fun hp =>
                Finset.disjoint_left.mp S.disj_params_aux hp hwa
              simp [hnotp, S.evalVar_aux u hwa]
      have hsubst := (sum_substEqTerms_eq
        (fun w hw => (Finset.mem_erase.mp (htarget_mem w hw)).1)
        (S.eqTerms e) (S.eqRhs e) fullOld hsrc).mpr hfull_e
      have hsub_e' : S'.eqTerms e ⊆ S.params ∪ S'.auxVars := S'.eqTerms_sub e he_er
      have hunion :
          (S'.eqTerms e ∩ S.params) ∪ (S'.eqTerms e ∩ S'.auxVars) = S'.eqTerms e := by
        ext k
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk
          rcases Finset.mem_union.mp (hsub_e' hk) with hkp | hka
          · exact Or.inl ⟨hk, hkp⟩
          · exact Or.inr ⟨hk, hka⟩
      have hdisj : Disjoint (S'.eqTerms e ∩ S.params) (S'.eqTerms e ∩ S'.auxVars) := by
        rw [Finset.disjoint_left]
        intro k hkp hka
        exact Finset.disjoint_left.mp S'.disj_params_aux
          (Finset.mem_inter.mp hkp).2 (Finset.mem_inter.mp hka).2
      change (∑ k ∈ S'.eqTerms e ∩ S'.auxVars, cand k) =
        S'.eqRhs e + ∑ p ∈ S'.eqTerms e ∩ S.params, u p
      have hsplit_sum :
          (∑ k ∈ S'.eqTerms e, fullOld k) =
          (∑ p ∈ S'.eqTerms e ∩ S.params, u p) +
          (∑ k ∈ S'.eqTerms e ∩ S'.auxVars, cand k) := by
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp [fullOld, (Finset.mem_inter.mp hp).2]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk_aux' : k ∈ S.auxVars.erase vElim := (Finset.mem_inter.mp hk).2
          have hnotp : k ∉ S.params := fun hp =>
            Finset.disjoint_left.mp S.disj_params_aux hp (Finset.erase_subset _ _ hk_aux')
          simp only [fullOld, cand, hnotp, hk_aux', ↓reduceIte]
      have hsubst' : (∑ k ∈ S'.eqTerms e, fullOld k) = S'.eqRhs e := hsubst
      rw [hsplit_sum] at hsubst'
      have hadd :
          ((∑ p ∈ S'.eqTerms e ∩ S.params, u p) + ∑ k ∈ S'.eqTerms e ∩ S'.auxVars, cand k) +
            ∑ p ∈ S'.eqTerms e ∩ S.params, u p =
          S'.eqRhs e + ∑ p ∈ S'.eqTerms e ∩ S.params, u p :=
        congrArg (fun t => t + ∑ p ∈ S'.eqTerms e ∩ S.params, u p) hsubst'
      rw [add_comm (∑ p ∈ S'.eqTerms e ∩ S.params, u p),
        add_assoc, zmod_two_add_self, add_zero] at hadd
      exact hadd
  have hbase_eq :
      ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S'.auxVars →
        S'.evalVar u v = S.evalVar u v := by
    intro u v hv_mem
    rcases Finset.mem_union.mp hv_mem with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u (Finset.erase_subset _ _ hva), hsolve u v hva]
  have htarget_eval :
      ∀ u : ℕ → ZMod 2, S'.evalOpt u target = S.evalOpt u target := by
    intro u
    cases ht : target with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        have hw_er := htarget_mem w ht
        have hw_ne : w ≠ vElim := (Finset.mem_erase.mp hw_er).1
        have hw_sub := S.eqTerms_sub eElim he (Finset.erase_subset _ _ hw_er)
        have hw_base : w ∈ S.params ∪ S'.auxVars := by
          rcases Finset.mem_union.mp hw_sub with hwp | hwa
          · exact Finset.mem_union_left _ hwp
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hwa⟩)
        exact hbase_eq u w hw_base
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2) (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
        S'.evalVar u z = S.evalVar u z := by
    intro u h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hzg]
      have hleg :
          ∀ (pin : Option ℕ),
            (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧
              (w ∈ S.gateVars → S.topo w < S.topo z)) →
            (if pin = some vElim then
              S'.evalOpt u target + S.eqRhs eElim
             else
              S'.evalOpt u pin) = S.evalOpt u pin := by
        intro pin hpin
        by_cases heq : pin = some vElim
        · simp only [heq, ↓reduceIte]
          rw [htarget_eval u]
          change S.evalOpt u target + S.eqRhs eElim = S.evalVar u vElim
          rw [S.evalVar_aux u hv_aux, hval_vElim u]
        · simp only [heq, ↓reduceIte]
          cases hp : pin with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hw_ne : w ≠ vElim := fun h => heq (by simpa [h] using hp)
              rcases hpin w hp with ⟨hw_mem, hw_top⟩
              rcases Finset.mem_union.mp hw_mem with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eq u w (Finset.mem_union_left _ hwp)
                · exact hbase_eq u w (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hwa⟩))
              · exact ih (S.topo w) (htop ▸ hw_top hwg) w hwg rfl
      have hl_val := hleg (S.gates z).left (S.gate_left_valid z hzg)
      have hr_val := hleg (S.gates z).right (S.gate_right_valid z hzg)
      change (S.gates z).op
        (if (S.gates z).left = some vElim then
          S'.evalOpt u (if (S.gates z).left = some vElim then target else (S.gates z).left) +
            S.eqRhs eElim
         else
          S'.evalOpt u (if (S.gates z).left = some vElim then target else (S.gates z).left))
        (if (S.gates z).right = some vElim then
          S'.evalOpt u (if (S.gates z).right = some vElim then target else (S.gates z).right) +
            S.eqRhs eElim
         else
          S'.evalOpt u (if (S.gates z).right = some vElim then target else (S.gates z).right)) = _
      have hl_simp :
          (if (S.gates z).left = some vElim then
            S'.evalOpt u (if (S.gates z).left = some vElim then target else (S.gates z).left) +
              S.eqRhs eElim
           else
            S'.evalOpt u (if (S.gates z).left = some vElim then target else (S.gates z).left)) =
          (if (S.gates z).left = some vElim then S'.evalOpt u target + S.eqRhs eElim
           else S'.evalOpt u (S.gates z).left) := by
        by_cases hc : (S.gates z).left = some vElim <;> simp [hc]
      have hr_simp :
          (if (S.gates z).right = some vElim then
            S'.evalOpt u (if (S.gates z).right = some vElim then target else (S.gates z).right) +
              S.eqRhs eElim
           else
            S'.evalOpt u (if (S.gates z).right = some vElim then target else (S.gates z).right)) =
          (if (S.gates z).right = some vElim then S'.evalOpt u target + S.eqRhs eElim
           else S'.evalOpt u (S.gates z).right) := by
        by_cases hc : (S.gates z).right = some vElim <;> simp [hc]
      rw [hl_simp, hr_simp, hl_val, hr_val]
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu
    have hzero : S.inPairZeroSet u := hu
    have hphi_eq : S'.phi u = S.phi u := rfl
    rw [hphi_eq, ← hcomp u hzero]
    unfold eval
    change S'.evalOpt u (rerouteSemiOutput vElim target (S.eqRhs eElim) S.output).wire +
      (rerouteSemiOutput vElim target (S.eqRhs eElim) S.output).neg =
      S.evalOpt u S.output.wire + S.output.neg
    unfold rerouteSemiOutput
    by_cases hout : S.output.wire = some vElim
    · simp only [hout, ↓reduceIte]
      rw [htarget_eval u]
      change (S.evalOpt u target + (S.output.neg + S.eqRhs eElim)) =
        S.evalVar u vElim + S.output.neg
      rw [S.evalVar_aux u hv_aux, hval_vElim u]
      ring
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hw_ne : w ≠ vElim := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · rcases Finset.mem_union.mp hwb with hwp | hwa
            · exact hbase_eq u w (Finset.mem_union_left _ hwp)
            · exact hbase_eq u w (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hw_ne, hwa⟩))
          · exact hgate_eq u (S.topo w) w hwg rfl
  have hsize : S'.semiSize + 1 = S.semiSize := by
    dsimp [S', deleteShortEquation, semiSize]
    have her := Finset.card_erase_add_one he
    omega
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    refine Finset.mem_filter.mpr ⟨hp_unp, ?_⟩
    rcases Nat.lt_or_ge 0 (S'.eqChildren p).card with heq_pos | heq_zero
    · rcases Finset.card_pos.mp heq_pos with ⟨e, he_ch⟩
      rcases Finset.mem_filter.mp he_ch with ⟨he_er, hp_in_sub⟩
      have he_old : e ∈ S.eqIds := Finset.erase_subset _ _ he_er
      dsimp [S', deleteShortEquation] at hp_in_sub
      unfold substEqTerms at hp_in_sub
      have hp_old_eq : ∃ e₀ ∈ S.eqIds, p ∈ S.eqTerms e₀ := by
        by_cases hsrc : vElim ∈ S.eqTerms e
        · simp only [hsrc, ↓reduceIte] at hp_in_sub
          cases ht : target with
          | none =>
              rw [ht] at hp_in_sub
              exact ⟨e, he_old, Finset.erase_subset _ _ hp_in_sub⟩
          | some w =>
              rw [ht] at hp_in_sub
              dsimp only at hp_in_sub
              by_cases hw : w ∈ (S.eqTerms e).erase vElim
              · simp only [hw, ↓reduceIte] at hp_in_sub
                exact ⟨e, he_old, Finset.erase_subset _ _ (Finset.erase_subset _ _ hp_in_sub)⟩
              · simp only [hw, ↓reduceIte, Finset.mem_insert] at hp_in_sub
                rcases hp_in_sub with rfl | hrest
                · exact ⟨eElim, he, Finset.erase_subset _ _ (htarget_mem p ht)⟩
                · exact ⟨e, he_old, Finset.erase_subset _ _ hrest⟩
        · simp only [hsrc, ↓reduceIte] at hp_in_sub
          exact ⟨e, he_old, hp_in_sub⟩
      rcases hp_old_eq with ⟨e₀, he₀, hp₀⟩
      have hpos : 1 ≤ (S.eqChildren p).card :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hp₀⟩⟩
      unfold varDeg; omega
    · have hgate_pos : 0 < (S'.gateChildren p).card := by
        unfold varDeg at hp_deg; omega
      rcases Finset.card_pos.mp hgate_pos with ⟨g, hg_ch⟩
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_mem, hlr⟩
      dsimp [S', deleteShortEquation, rerouteSemiGate] at hlr
      have hp_old : (∃ e₀ ∈ S.eqIds, p ∈ S.eqTerms e₀) ∨
          (∃ g₀ ∈ S.gateVars, (S.gates g₀).left = some p ∨ (S.gates g₀).right = some p) := by
        rcases hlr with hl | hr
        · by_cases hc : (S.gates g).left = some vElim
          · simp only [hc, ↓reduceIte] at hl
            exact Or.inl ⟨eElim, he, Finset.erase_subset _ _ (htarget_mem p hl)⟩
          · simp only [hc, ↓reduceIte] at hl
            exact Or.inr ⟨g, hg_mem, Or.inl hl⟩
        · by_cases hc : (S.gates g).right = some vElim
          · simp only [hc, ↓reduceIte] at hr
            exact Or.inl ⟨eElim, he, Finset.erase_subset _ _ (htarget_mem p hr)⟩
          · simp only [hc, ↓reduceIte] at hr
            exact Or.inr ⟨g, hg_mem, Or.inr hr⟩
      rcases hp_old with ⟨e₀, he₀, hp₀⟩ | ⟨g₀, hg₀, hlr₀⟩
      · have hpos : 1 ≤ (S.eqChildren p).card :=
          Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hp₀⟩⟩
        unfold varDeg; omega
      · have hpos : 1 ≤ (S.gateChildren p).card :=
          Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, hlr₀⟩⟩
        unfold varDeg; omega
  have hused_card := Finset.card_le_card hused
  have hpot : S'.potential + 1 ≤ S.potential := by
    unfold potential
    have hpairs : S'.numPairs = S.numPairs := rfl
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    unfold stepMeasure
    have hp_card : S'.params.card = S.params.card := rfl
    have hg_card : S'.gateVars.card = S.gateVars.card := rfl
    omega
  exact ⟨hcomp', rfl, rfl, hsize, hused, hpot, hmeas⟩

/-- Toggle membership of optional variable `pin` when `coeff = 1` inside `terms : Finset ℕ`. -/
def toggleOptTerm (coeff : ZMod 2) (pin : Option ℕ) (terms : Finset ℕ) : Finset ℕ :=
  if coeff = 1 then
    match pin with
    | none => terms
    | some w => if w ∈ terms then terms.erase w else insert w terms
  else terms

lemma card_toggleOptTerm_le {coeff : ZMod 2} {pin : Option ℕ} {terms : Finset ℕ} :
    (toggleOptTerm coeff pin terms).card ≤ terms.card + 1 := by
  unfold toggleOptTerm
  by_cases hc : coeff = 1
  · simp only [hc, ↓reduceIte]
    cases pin with
    | none => dsimp only; omega
    | some w =>
        dsimp only
        by_cases hw : w ∈ terms
        · simp only [hw, ↓reduceIte]
          have her := Finset.card_erase_le (s := terms) (a := w)
          omega
        · simp only [hw, ↓reduceIte, Finset.card_insert_of_notMem hw]
          omega
  · simp [hc]

lemma sum_toggleOptTerm {coeff : ZMod 2} {pin : Option ℕ} {terms : Finset ℕ}
    (val : ℕ → ZMod 2) :
    (∑ z ∈ toggleOptTerm coeff pin terms, val z) =
      (∑ z ∈ terms, val z) + coeff * optVal val pin := by
  unfold toggleOptTerm
  rcases zmod_two_eq_zero_or_one coeff with rfl | rfl
  · simp
  · simp only [↓reduceIte, one_mul]
    cases pin with
    | none => simp [optVal]
    | some w =>
        dsimp [optVal]
        by_cases hw : w ∈ terms
        · simp only [hw, ↓reduceIte]
          have hsplit : (∑ z ∈ terms, val z) = val w + ∑ z ∈ terms.erase w, val z := by
            conv_lhs => rw [← Finset.insert_erase hw]
            rw [Finset.sum_insert (Finset.notMem_erase _ _)]
          rw [hsplit]
          have hcc : ∀ a b : ZMod 2, b = (a + b) + a := by
            intro a b; revert a b; decide
          exact hcc _ _
        · simp only [hw, ↓reduceIte, Finset.sum_insert hw]
          ring

/-- **Moving a Minimal Affine Gate into the Affine System**:
Moves `gMove ∈ S.gateVars` (`anfQuad op = 0`, both inputs in `none` or `some (params ∪ auxVars)`)
from `gateVars` to `auxVars`, adding one `≤ 3`-term affine equation, preserving `semiSize` and
`effDim`, non-increasing `potential`, and strictly decreasing `stepMeasure` by `1`. -/
def moveAffineGate {n : ℕ} (S : FairSemiCircuit n)
    (gMove : ℕ) (hg : gMove ∈ S.gateVars)
    (hl_base : ∀ v ∈ (S.gates gMove).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates gMove).right, v ∈ S.params ∪ S.auxVars) :
    FairSemiCircuit n :=
  let eNew : ℕ := (S.eqIds.sup id) + 1
  let op := (S.gates gMove).op
  let newTerms : Finset ℕ :=
    toggleOptTerm (anfRight op) (S.gates gMove).right
      (toggleOptTerm (anfLeft op) (S.gates gMove).left {gMove})
  { params := S.params
    pairedVars := S.pairedVars
    partner := S.partner
    auxVars := insert gMove S.auxVars
    eqIds := insert eNew S.eqIds
    eqTerms := fun e => if e = eNew then newTerms else S.eqTerms e
    eqRhs := fun e => if e = eNew then anfConst op else S.eqRhs e
    gateVars := S.gateVars.erase gMove
    gates := S.gates
    topo := S.topo
    output := S.output
    phiConst := S.phiConst
    phiCoeff := S.phiCoeff
    disj_params_aux := by
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hgp => Finset.disjoint_left.mp S.disj_params_gates hgp hg, S.disj_params_aux⟩
    disj_params_gates := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_gates
    disj_aux_gates := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase _ _, Disjoint.mono_right (Finset.erase_subset _ _) S.disj_aux_gates⟩
    paired_sub := S.paired_sub
    partner_mem := S.partner_mem
    partner_invol := S.partner_invol
    partner_ne := S.partner_ne
    eq_card := by
      have he_not : eNew ∉ S.eqIds := by
        intro hmem
        have hle : eNew ≤ S.eqIds.sup id := Finset.le_sup (f := id) hmem
        dsimp [eNew] at hle
        omega
      have hg_not : gMove ∉ S.auxVars := fun hga =>
        Finset.disjoint_left.mp S.disj_aux_gates hga hg
      rw [Finset.card_insert_of_notMem he_not, Finset.card_insert_of_notMem hg_not, S.eq_card]
    eqTerms_sub := by
      intro e he_ins
      by_cases heq : e = eNew
      · simp only [heq, ↓reduceIte]
        have hsub_toggle :
            ∀ (c : ZMod 2) (pin : Option ℕ) (T : Finset ℕ),
              (∀ v ∈ pin, v ∈ S.params ∪ S.auxVars) →
              T ⊆ S.params ∪ insert gMove S.auxVars →
              toggleOptTerm c pin T ⊆ S.params ∪ insert gMove S.auxVars := by
          intro c pin T hpin hT z hz
          unfold toggleOptTerm at hz
          by_cases hc : c = 1
          · simp only [hc, ↓reduceIte] at hz
            cases hp : pin with
            | none =>
                rw [hp] at hz
                exact hT hz
            | some w =>
                rw [hp] at hz
                dsimp only at hz
                by_cases hw : w ∈ T
                · simp only [hw, ↓reduceIte] at hz
                  exact hT (Finset.erase_subset _ _ hz)
                · simp only [hw, ↓reduceIte, Finset.mem_insert] at hz
                  rcases hz with rfl | hrest
                  · rcases Finset.mem_union.mp (hpin z hp) with hzp | hza
                    · exact Finset.mem_union_left _ hzp
                    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hza)
                  · exact hT hrest
          · simp only [hc, ↓reduceIte] at hz
            exact hT hz
        apply hsub_toggle _ _ _ hr_base
        apply hsub_toggle _ _ _ hl_base
        intro z hz
        rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · simp only [heq, ↓reduceIte]
        have he_old : e ∈ S.eqIds := (Finset.mem_insert.mp he_ins).resolve_left heq
        intro z hz
        rcases Finset.mem_union.mp (S.eqTerms_sub e he_old hz) with hzp | hza
        · exact Finset.mem_union_left _ hzp
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hza)
    eqTerms_card := by
      intro e he_ins
      by_cases heq : e = eNew
      · simp only [heq, ↓reduceIte]
        have hc₁ : ({gMove} : Finset ℕ).card = 1 := Finset.card_singleton gMove
        have hc₂ := card_toggleOptTerm_le (coeff := anfLeft op)
          (pin := (S.gates gMove).left) (terms := {gMove})
        have hc₃ := card_toggleOptTerm_le (coeff := anfRight op)
          (pin := (S.gates gMove).right)
          (terms := toggleOptTerm (anfLeft op) (S.gates gMove).left {gMove})
        dsimp [newTerms]
        omega
      · simp only [heq, ↓reduceIte]
        exact S.eqTerms_card e ((Finset.mem_insert.mp he_ins).resolve_left heq)
    homog_uniq := by
      intro v hv_supp hv_eq
      let vOld : ℕ → ZMod 2 := fun z => if z = gMove then 0 else v z
      have hvOld_supp : ∀ z, z ∉ S.auxVars → vOld z = 0 := by
        intro z hz
        by_cases hzg : z = gMove
        · simp [vOld, hzg]
        · exact by
            have hnot_ins : z ∉ insert gMove S.auxVars := by simp [hzg, hz]
            simp [vOld, hzg, hv_supp z hnot_ins]
      have hvOld_eq : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, vOld z) = 0 := by
        intro e he_old
        have he_ne : e ≠ eNew := by
          intro hEq
          subst hEq
          have hle : eNew ≤ S.eqIds.sup id := Finset.le_sup (f := id) he_old
          dsimp [eNew] at hle
          omega
        have he_ins := hv_eq e (Finset.mem_insert_of_mem he_old)
        simp only [he_ne, ↓reduceIte] at he_ins
        have hsame_inter :
            S.eqTerms e ∩ insert gMove S.auxVars = S.eqTerms e ∩ S.auxVars := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hz_t, rfl | hza⟩
            · exfalso
              rcases Finset.mem_union.mp (S.eqTerms_sub e he_old hz_t) with hzp | hza
              · exact Finset.disjoint_left.mp S.disj_params_gates hzp hg
              · exact Finset.disjoint_left.mp S.disj_aux_gates hza hg
            · exact ⟨hz_t, hza⟩
          · rintro ⟨hz_t, hza⟩
            exact ⟨hz_t, Or.inr hza⟩
        rw [hsame_inter] at he_ins
        rw [← he_ins]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzg : z ≠ gMove := fun h =>
          Finset.disjoint_left.mp S.disj_aux_gates (h ▸ (Finset.mem_inter.mp hz).2) hg
        simp [vOld, hzg]
      have hvOld_zero := S.homog_uniq vOld hvOld_supp hvOld_eq
      have hv_other : ∀ z, z ≠ gMove → v z = 0 := by
        intro z hne
        have hz0 : vOld z = 0 := congrFun hvOld_zero z
        simpa [vOld, hne] using hz0
      have hg_in_new : gMove ∈ newTerms := by
        have hnot_pin : ∀ (pin : Option ℕ),
            (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars) →
            ∀ (c : ZMod 2) (T : Finset ℕ), gMove ∈ T → gMove ∈ toggleOptTerm c pin T := by
          intro pin hpin c T hmem
          unfold toggleOptTerm
          by_cases hc : c = 1
          · simp only [hc, ↓reduceIte]
            cases hp : pin with
            | none => exact hmem
            | some w =>
                dsimp only
                have hw_ne : w ≠ gMove := by
                  intro hweq
                  rcases Finset.mem_union.mp (hpin w hp) with hwp | hwa
                  · exact Finset.disjoint_left.mp S.disj_params_gates (hweq ▸ hwp) hg
                  · exact Finset.disjoint_left.mp S.disj_aux_gates (hweq ▸ hwa) hg
                by_cases hw : w ∈ T
                · simp [hw, Finset.mem_erase, hw_ne.symm, hmem]
                · simp [hw, hmem]
          · simp [hc, hmem]
        exact hnot_pin _ hr_base _ _ (hnot_pin _ hl_base _ _ (Finset.mem_singleton_self gMove))
      have heNew_eq := hv_eq eNew (Finset.mem_insert_self _ _)
      simp only [↓reduceIte] at heNew_eq
      have hg_inter : gMove ∈ newTerms ∩ insert gMove S.auxVars :=
        Finset.mem_inter.mpr ⟨hg_in_new, Finset.mem_insert_self _ _⟩
      rw [← Finset.insert_erase hg_inter, Finset.sum_insert (Finset.notMem_erase _ _)] at heNew_eq
      have hrest_zero :
          (∑ z ∈ (newTerms ∩ insert gMove S.auxVars).erase gMove, v z) = 0 :=
        Finset.sum_eq_zero fun z hz => hv_other z (Finset.mem_erase.mp hz).1
      rw [hrest_zero, add_zero] at heNew_eq
      ext z
      by_cases hzg : z = gMove
      · subst hzg; exact heNew_eq
      · exact hv_other z hzg
    gate_left_valid := by
      intro g hg_er v hv
      have hg_old : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
      rcases S.gate_left_valid g hg_old v hv with ⟨hmem, htop⟩
      refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hva))
      · by_cases hvgM : v = gMove
        · subst hvgM
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvgM, hvg⟩)
    gate_right_valid := by
      intro g hg_er v hv
      have hg_old : g ∈ S.gateVars := Finset.erase_subset _ _ hg_er
      rcases S.gate_right_valid g hg_old v hv with ⟨hmem, htop⟩
      refine ⟨?_, fun hvg => htop (Finset.erase_subset _ _ hvg)⟩
      rcases Finset.mem_union.mp hmem with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hva))
      · by_cases hvgM : v = gMove
        · subst hvgM
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvgM, hvg⟩)
    output_valid := by
      intro v hv
      rcases Finset.mem_union.mp (S.output_valid v hv) with hbase | hvg
      · rcases Finset.mem_union.mp hbase with hvp | hva
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvp)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem hva))
      · by_cases hvgM : v = gMove
        · subst hvgM
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hvgM, hvg⟩)
    phi_inj := S.phi_inj }

theorem moveAffineGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gMove : ℕ) (hg : gMove ∈ S.gateVars)
    (haff : anfQuad (S.gates gMove).op = 0)
    (hl_base : ∀ v ∈ (S.gates gMove).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates gMove).right, v ∈ S.params ∪ S.auxVars) :
    let S' := S.moveAffineGate gMove hg hl_base hr_base
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
    S'.potential ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  let S' := S.moveAffineGate gMove hg hl_base hr_base
  let eNew : ℕ := (S.eqIds.sup id) + 1
  have he_not : eNew ∉ S.eqIds := by
    intro hmem
    have hle : eNew ≤ S.eqIds.sup id := Finset.le_sup (f := id) hmem
    dsimp [eNew] at hle
    omega
  have hg_not_p : gMove ∉ S.params := fun hgp =>
    Finset.disjoint_left.mp S.disj_params_gates hgp hg
  have hg_not_a : gMove ∉ S.auxVars := fun hga =>
    Finset.disjoint_left.mp S.disj_aux_gates hga hg
  have hsolve :
      ∀ u : ℕ → ZMod 2,
        (∀ z ∈ S.auxVars, S'.solveAux u z = S.solveAux u z) ∧
        S'.solveAux u gMove = S.evalVar u gMove := by
    intro u
    let cand : ℕ → ZMod 2 := fun z =>
      if z = gMove then S.evalVar u gMove else S.solveAux u z
    suffices hcand : cand = S'.solveAux u by
      refine ⟨fun z hz => ?_, ?_⟩
      · have hne : z ≠ gMove := fun h => hg_not_a (h ▸ hz)
        have hval := (congrFun hcand z).symm
        simpa [cand, hne] using hval
      · have hval := (congrFun hcand gMove).symm
        simpa [cand] using hval
    apply S'.solveAux_unique u cand
    · intro z hz
      have hne : z ≠ gMove := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hz_old : z ∉ S.auxVars := fun ha => hz (Finset.mem_insert_of_mem ha)
      simp [cand, hne, (S.solveAux_spec u).1 z hz_old]
    · intro e he_ins
      by_cases heq : e = eNew
      · subst heq
        let fullCand : ℕ → ZMod 2 := fun z => if z ∈ S.params then u z else cand z
        have hsub_new : S'.eqTerms eNew ⊆ S.params ∪ S'.auxVars :=
          S'.eqTerms_sub eNew (Finset.mem_insert_self _ _)
        have hunion :
            (S'.eqTerms eNew ∩ S.params) ∪ (S'.eqTerms eNew ∩ S'.auxVars) = S'.eqTerms eNew := by
          ext z
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
          · intro hz
            rcases Finset.mem_union.mp (hsub_new hz) with hzp | hza
            · exact Or.inl ⟨hz, hzp⟩
            · exact Or.inr ⟨hz, hza⟩
        have hdisj : Disjoint (S'.eqTerms eNew ∩ S.params) (S'.eqTerms eNew ∩ S'.auxVars) := by
          rw [Finset.disjoint_left]
          intro z hzp hza
          exact Finset.disjoint_left.mp S'.disj_params_aux
            (Finset.mem_inter.mp hzp).2 (Finset.mem_inter.mp hza).2
        have hsplit :
            (∑ z ∈ S'.eqTerms eNew, fullCand z) =
            (∑ p ∈ S'.eqTerms eNew ∩ S.params, u p) +
            (∑ z ∈ S'.eqTerms eNew ∩ S'.auxVars, cand z) := by
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_congr rfl fun p hp => by simp [fullCand, (Finset.mem_inter.mp hp).2]
          · refine Finset.sum_congr rfl fun z hz => by
              have hnotp : z ∉ S.params := fun hp =>
                Finset.disjoint_left.mp S'.disj_params_aux hp (Finset.mem_inter.mp hz).2
              simp [fullCand, hnotp]
        have heval_pin :
            ∀ (pin : Option ℕ), (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars) →
              optVal fullCand pin = S.evalOpt u pin := by
          intro pin hpin
          cases hp : pin with
          | none => rfl
          | some w =>
              dsimp [evalOpt, optVal, fullCand]
              rcases Finset.mem_union.mp (hpin w hp) with hwp | hwa
              · simp [hwp, S.evalVar_param u hwp]
              · have hnotp : w ∉ S.params := fun hp' =>
                  Finset.disjoint_left.mp S.disj_params_aux hp' hwa
                have hw_ne : w ≠ gMove := fun h => hg_not_a (h ▸ hwa)
                simp [hnotp, cand, hw_ne, S.evalVar_aux u hwa]
        have hsum_full : (∑ z ∈ S'.eqTerms eNew, fullCand z) = anfConst (S.gates gMove).op := by
          have hterms_new :
              S'.eqTerms eNew =
                toggleOptTerm (anfRight (S.gates gMove).op) (S.gates gMove).right
                  (toggleOptTerm (anfLeft (S.gates gMove).op) (S.gates gMove).left {gMove}) := by
            dsimp [S', moveAffineGate]
            simp [eNew]
          rw [hterms_new, sum_toggleOptTerm, sum_toggleOptTerm, Finset.sum_singleton,
            heval_pin _ hl_base, heval_pin _ hr_base]
          dsimp [fullCand, cand]
          simp only [hg_not_p, ↓reduceIte]
          rw [S.evalVar_gate u hg, binaryOp_anf_eq (S.gates gMove).op, haff]
          simp only [zero_mul, add_zero]
          calc
            (anfConst (S.gates gMove).op +
              anfLeft (S.gates gMove).op * S.evalOpt u (S.gates gMove).left +
              anfRight (S.gates gMove).op * S.evalOpt u (S.gates gMove).right) +
              anfLeft (S.gates gMove).op * S.evalOpt u (S.gates gMove).left +
              anfRight (S.gates gMove).op * S.evalOpt u (S.gates gMove).right
                = anfConst (S.gates gMove).op +
                  (anfLeft (S.gates gMove).op * S.evalOpt u (S.gates gMove).left +
                   anfLeft (S.gates gMove).op * S.evalOpt u (S.gates gMove).left) +
                  (anfRight (S.gates gMove).op * S.evalOpt u (S.gates gMove).right +
                   anfRight (S.gates gMove).op * S.evalOpt u (S.gates gMove).right) := by ring
            _ = anfConst (S.gates gMove).op := by
                  rw [zmod_two_add_self, zmod_two_add_self, add_zero, add_zero]
        have hrhs_new : S'.eqRhs eNew = anfConst (S.gates gMove).op := by
          dsimp [S', moveAffineGate]
          simp [eNew]
        change (∑ z ∈ S'.eqTerms eNew ∩ S'.auxVars, cand z) =
          S'.eqRhs eNew + ∑ p ∈ S'.eqTerms eNew ∩ S.params, u p
        rw [hrhs_new, ← hsum_full, hsplit]
        have hcc : ∀ a b : ZMod 2, b = (a + b) + a := by
          intro a b; revert a b; decide
        exact hcc _ _
      · have he_old : e ∈ S.eqIds := (Finset.mem_insert.mp he_ins).resolve_left heq
        have hterms_eq : S'.eqTerms e = S.eqTerms e := by
          dsimp [S', moveAffineGate]
          simp [eNew, heq]
        have hrhs_eq : S'.eqRhs e = S.eqRhs e := by
          dsimp [S', moveAffineGate]
          simp [eNew, heq]
        change (∑ z ∈ S'.eqTerms e ∩ S'.auxVars, cand z) =
          S'.eqRhs e + ∑ p ∈ S'.eqTerms e ∩ S.params, u p
        rw [hterms_eq, hrhs_eq]
        have hsame_inter : S.eqTerms e ∩ S'.auxVars = S.eqTerms e ∩ S.auxVars := by
          ext z
          simp only [S', moveAffineGate, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hzt, rfl | hza⟩
            · exfalso
              rcases Finset.mem_union.mp (S.eqTerms_sub e he_old hzt) with hzp | hza
              · exact hg_not_p hzp
              · exact hg_not_a hza
            · exact ⟨hzt, hza⟩
          · rintro ⟨hzt, hza⟩
            exact ⟨hzt, Or.inr hza⟩
        rw [hsame_inter, ← (S.solveAux_spec u).2 e he_old]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hne : z ≠ gMove := fun h => hg_not_a (h ▸ (Finset.mem_inter.mp hz).2)
        simp [cand, hne]
  have hbase_eq :
      ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S'.auxVars →
        S'.evalVar u v = S.evalVar u v := by
    intro u v hv_mem
    rcases Finset.mem_union.mp hv_mem with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva]
      rcases Finset.mem_insert.mp hva with rfl | hva_old
      · exact (hsolve u).2
      · rw [S.evalVar_aux u hva_old, (hsolve u).1 v hva_old]
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2) (h : ℕ) (z : ℕ), z ∈ S'.gateVars → S.topo z = h →
        S'.evalVar u z = S.evalVar u z := by
    intro u h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      have hz_old : z ∈ S.gateVars := Finset.erase_subset _ _ hzg
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hz_old]
      change (S.gates z).op (S'.evalOpt u (S.gates z).left) (S'.evalOpt u (S.gates z).right) =
        (S.gates z).op (S.evalOpt u (S.gates z).left) (S.evalOpt u (S.gates z).right)
      congr 1
      · cases hl : (S.gates z).left with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_left_valid z hzg w hl).1 with hwb | hwg'
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (S'.gate_left_valid z hzg w hl).2 hwg') w hwg' rfl
      · cases hr : (S.gates z).right with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_right_valid z hzg w hr).1 with hwb | hwg'
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (S'.gate_right_valid z hzg w hr).2 hwg') w hwg' rfl
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu
    have hphi_eq : S'.phi u = S.phi u := rfl
    rw [hphi_eq, ← hcomp u hu]
    unfold eval
    change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
    congr 1
    cases hw : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (S'.output_valid w hw) with hwb | hwg'
        · exact hbase_eq u w hwb
        · exact hgate_eq u (S.topo w) w hwg' rfl
  have hsize : S'.semiSize = S.semiSize := by
    dsimp [S', moveAffineGate, semiSize]
    rw [Finset.card_insert_of_notMem he_not]
    have her := Finset.card_erase_add_one hg
    omega
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    have hp_param : p ∈ S.params := (Finset.mem_sdiff.mp hp_unp).1
    refine Finset.mem_filter.mpr ⟨hp_unp, ?_⟩
    rcases Nat.lt_or_ge 0 (S'.gateChildren p).card with hgp | hgz
    · rcases Finset.card_pos.mp hgp with ⟨g, hg_ch⟩
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_er, hlr⟩
      have hpos : 1 ≤ (S.gateChildren p).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hg_er, hlr⟩⟩
      unfold varDeg; omega
    · have heq_pos : 0 < (S'.eqChildren p).card := by
        unfold varDeg at hp_deg; omega
      rcases Finset.card_pos.mp heq_pos with ⟨e, he_ch⟩
      rcases Finset.mem_filter.mp he_ch with ⟨he_ins, hp_in⟩
      by_cases heq : e = eNew
      · subst heq
        dsimp [S', moveAffineGate] at hp_in
        simp only [eNew, ↓reduceIte] at hp_in
        have hmem_toggle :
            ∀ (c : ZMod 2) (pin : Option ℕ) (T : Finset ℕ),
              p ∈ toggleOptTerm c pin T → p ∈ T ∨ pin = some p := by
          intro c pin T hmem
          unfold toggleOptTerm at hmem
          by_cases hc : c = 1
          · simp only [hc, ↓reduceIte] at hmem
            cases hp_pin : pin with
            | none =>
                rw [hp_pin] at hmem
                exact Or.inl hmem
            | some w =>
                rw [hp_pin] at hmem
                dsimp only at hmem
                by_cases hw : w ∈ T
                · simp only [hw, ↓reduceIte] at hmem
                  exact Or.inl (Finset.erase_subset _ _ hmem)
                · simp only [hw, ↓reduceIte, Finset.mem_insert] at hmem
                  rcases hmem with rfl | hrest
                  · exact Or.inr rfl
                  · exact Or.inl hrest
          · simp only [hc, ↓reduceIte] at hmem
            exact Or.inl hmem
        have hlr : (S.gates gMove).left = some p ∨ (S.gates gMove).right = some p := by
          rcases hmem_toggle _ _ _ hp_in with hmid | hr_eq
          · rcases hmem_toggle _ _ _ hmid with hsing | hl_eq
            · exfalso
              exact hg_not_p (Finset.mem_singleton.mp hsing ▸ hp_param)
            · exact Or.inl hl_eq
          · exact Or.inr hr_eq
        have hpos : 1 ≤ (S.gateChildren p).card :=
          Finset.card_pos.mpr ⟨gMove, Finset.mem_filter.mpr ⟨hg, hlr⟩⟩
        unfold varDeg; omega
      · have he_old : e ∈ S.eqIds := (Finset.mem_insert.mp he_ins).resolve_left heq
        dsimp [S', moveAffineGate] at hp_in
        simp only [eNew, heq, ↓reduceIte] at hp_in
        have hpos : 1 ≤ (S.eqChildren p).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he_old, hp_in⟩⟩
        unfold varDeg; omega
  have hused_card := Finset.card_le_card hused
  have hpot : S'.potential ≤ S.potential := by
    unfold potential
    have hpairs : S'.numPairs = S.numPairs := rfl
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    unfold stepMeasure
    have hp_card : S'.params.card = S.params.card := rfl
    have hg_card : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
    omega
  exact ⟨hcomp', rfl, rfl, hsize, hused, hpot, hmeas⟩

/-! ## Section D: Parameter Swap (`AR`), Unit Parameter Deletion (`D4`), Fixings (`UF`/`PF`), Complementation, and Pair Creation (`PC`) -/

/-- Every auxiliary variable `qAux ∈ S.auxVars` occurs in at least one equation `e ∈ S.eqIds`. -/
lemma eqChildren_aux_nonempty {n : ℕ} (S : FairSemiCircuit n)
    {qAux : ℕ} (hq : qAux ∈ S.auxVars) :
    (S.eqChildren qAux).Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  let v : ℕ → ZMod 2 := fun z => if z = qAux then 1 else 0
  have hv_supp : ∀ z, z ∉ S.auxVars → v z = 0 := by
    intro z hz
    have hne : z ≠ qAux := fun h => hz (h ▸ hq)
    simp [v, hne]
  have hv_eq : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, v z) = 0 := by
    intro e he
    refine Finset.sum_eq_zero fun z hz => ?_
    have hne : z ≠ qAux := by
      intro h
      subst h
      have hmem : e ∈ S.eqChildren z :=
        Finset.mem_filter.mpr ⟨he, (Finset.mem_inter.mp hz).1⟩
      rw [hnot] at hmem
      exact Finset.notMem_empty _ hmem
    simp [v, hne]
  have hzero := congrFun (S.homog_uniq v hv_supp hv_eq) qAux
  simp [v] at hzero

/-- If a parameter `x ∈ S.params` occurs in at least one equation, some auxiliary variable
`qAux ∈ S.auxVars` has homogeneous impulse coefficient `S.homImpulse x qAux = 1`. -/
lemma exists_homImpulse_one_of_eqChildren_nonempty {n : ℕ} (S : FairSemiCircuit n)
    {x : ℕ} (hx : x ∈ S.params) (hnon : (S.eqChildren x).Nonempty) :
    ∃ qAux ∈ S.auxVars, S.homImpulse x qAux = 1 := by
  rcases hnon with ⟨e, he_ch⟩
  rcases Finset.mem_filter.mp he_ch with ⟨he, hx_in⟩
  by_contra hnot
  simp only [not_exists, not_and] at hnot
  have hsum_zero : (∑ z ∈ S.eqTerms e ∩ S.auxVars, S.homImpulse x z) = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hz_aux : z ∈ S.auxVars := (Finset.mem_inter.mp hz).2
    rcases zmod_two_eq_zero_or_one (S.homImpulse x z) with h0 | h1
    · exact h0
    · exact (hnot z hz_aux h1).elim
  have hspec := (S.homImpulse_spec x).2 e he
  have hx_inter : x ∈ S.eqTerms e ∩ S.params := Finset.mem_inter.mpr ⟨hx_in, hx⟩
  simp only [hx_inter, ↓reduceIte] at hspec
  rw [hsum_zero] at hspec
  exact zero_ne_one hspec

/-- Conversely, if `S.homImpulse x qAux = 1`, then `x` occurs in at least one equation. -/
lemma eqChildren_nonempty_of_homImpulse_one {n : ℕ} (S : FairSemiCircuit n)
    {x qAux : ℕ} (_hx : x ∈ S.params) (hdep : S.homImpulse x qAux = 1) :
    (S.eqChildren x).Nonempty := by
  by_contra hnot
  rw [Finset.not_nonempty_iff_eq_empty] at hnot
  have hzero_eq : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, S.homImpulse x z) = 0 := by
    intro e he
    have hspec := (S.homImpulse_spec x).2 e he
    have hnot_inter : x ∉ S.eqTerms e ∩ S.params := by
      intro hinter
      have hmem : e ∈ S.eqChildren x :=
        Finset.mem_filter.mpr ⟨he, (Finset.mem_inter.mp hinter).1⟩
      rw [hnot] at hmem
      exact Finset.notMem_empty _ hmem
    simpa [hnot_inter] using hspec
  have hall_zero := S.homog_uniq (S.homImpulse x) (S.homImpulse_spec x).1 hzero_eq
  have hq0 : S.homImpulse x qAux = 0 := congrFun hall_zero qAux
  rw [hdep] at hq0
  exact one_ne_zero hq0

/-- Backward parameter bijection `τ` for `swapParamAux x qAux`, mapping new parameter assignments
`u'` (on `insert qAux (S.params.erase x)`) to old parameter assignments `u` (on `S.params`). -/
noncomputable def swapParamAuxBackMap {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (u' : ℕ → ZMod 2) (p : ℕ) : ZMod 2 :=
  if p = x then
    S.solveAux 0 qAux + u' qAux + ∑ r ∈ S.params.erase x, u' r * S.homImpulse r qAux
  else if p ∈ S.params.erase x then
    u' p
  else
    0

/-- **`AR` (Affine Reparameterization / Parameter-Auxiliary Swap, Mishra–Santhanam Rev 1 §3.2)**:
Exchanges unpaired parameter `x ∈ S.unpairedParams` with auxiliary variable `qAux ∈ S.auxVars`
satisfying `S.homImpulse x qAux = 1`, leaving all equations, gates, pairs, `effDim`, `semiSize`,
`stepMeasure`, and `potential` unchanged. -/
noncomputable def swapParamAux {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) : FairSemiCircuit n where
  params := insert qAux (S.params.erase x)
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := insert x (S.auxVars.erase qAux)
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := S.gates
  topo := S.topo
  output := S.output
  phiConst := S.phiConst + S.solveAux 0 qAux • S.phiCoeff x
  phiCoeff := fun z =>
    if z = qAux then S.phiCoeff x
    else if z ∈ S.params.erase x then S.phiCoeff z + S.homImpulse z qAux • S.phiCoeff x
    else 0
  disj_params_aux := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
    rw [Finset.disjoint_left]
    intro z hzp hza
    rcases Finset.mem_insert.mp hzp with rfl | hzp_er
    · rcases Finset.mem_insert.mp hza with hqx | hza_er
      · exact hx_not_aux (hqx ▸ hq)
      · exact (Finset.mem_erase.mp hza_er).1 rfl
    · rcases Finset.mem_insert.mp hza with rfl | hza_er
      · exact (Finset.mem_erase.mp hzp_er).1 rfl
      · exact Finset.disjoint_left.mp S.disj_params_aux
          (Finset.erase_subset _ _ hzp_er) (Finset.erase_subset _ _ hza_er)
  disj_params_gates := by
    rw [Finset.disjoint_left]
    intro z hzp hzg
    rcases Finset.mem_insert.mp hzp with rfl | hzp_er
    · exact Finset.disjoint_left.mp S.disj_aux_gates hq hzg
    · exact Finset.disjoint_left.mp S.disj_params_gates (Finset.erase_subset _ _ hzp_er) hzg
  disj_aux_gates := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    rw [Finset.disjoint_left]
    intro z hza hzg
    rcases Finset.mem_insert.mp hza with rfl | hza_er
    · exact Finset.disjoint_left.mp S.disj_params_gates hx_param hzg
    · exact Finset.disjoint_left.mp S.disj_aux_gates (Finset.erase_subset _ _ hza_er) hzg
  paired_sub := by
    have hx_not_paired : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
    intro p hp
    apply Finset.mem_insert_of_mem
    exact Finset.mem_erase.mpr ⟨fun hpx => hx_not_paired (hpx ▸ hp), S.paired_sub hp⟩
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hx_not_er : x ∉ S.auxVars.erase qAux := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux hx_param (Finset.erase_subset _ _ h)
    rw [Finset.card_insert_of_notMem hx_not_er, Finset.card_erase_add_one hq]
    exact S.eq_card
  eqTerms_sub := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    intro e he z hz
    rcases Finset.mem_union.mp (S.eqTerms_sub e he hz) with hzp | hza
    · by_cases hzx : z = x
      · subst hzx
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hzp⟩))
    · by_cases hzq : z = qAux
      · subst hzq
        exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzq, hza⟩))
  eqTerms_card := S.eqTerms_card
  homog_uniq := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
    intro w hw_supp hw_eq
    let d : ℕ → ZMod 2 := fun z =>
      (if z ∈ S.auxVars.erase qAux then w z else 0) + w x * S.homImpulse x z
    have hd_supp : ∀ z, z ∉ S.auxVars → d z = 0 := by
      intro z hz
      have hnot_er : z ∉ S.auxVars.erase qAux := fun h => hz (Finset.erase_subset _ _ h)
      simp only [d, hnot_er, ↓reduceIte, (S.homImpulse_spec x).1 z hz, mul_zero, add_zero]
    have hd_eq : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, d z) = 0 := by
      intro e he
      dsimp [d]
      rw [Finset.sum_add_distrib]
      have hmul :
          (∑ z ∈ S.eqTerms e ∩ S.auxVars, w x * S.homImpulse x z) =
          w x * (if x ∈ S.eqTerms e ∩ S.params then 1 else 0) := by
        rw [← Finset.mul_sum, (S.homImpulse_spec x).2 e he]
      rw [hmul]
      have hw_e := hw_eq e he
      have hrest :
          (∑ z ∈ S.eqTerms e ∩ S.auxVars, if z ∈ S.auxVars.erase qAux then w z else 0) =
          ∑ z ∈ S.eqTerms e ∩ (S.auxVars.erase qAux), w z := by
        conv_lhs => rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
        conv_rhs => rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzer : z ∈ S.auxVars.erase qAux
        · simp [hzer, Finset.erase_subset _ _ hzer]
        · by_cases hza : z ∈ S.auxVars <;> simp [hzer, hza]
      rw [hrest]
      by_cases hxin : x ∈ S.eqTerms e
      · have hx_in_new : x ∈ S.eqTerms e ∩ insert x (S.auxVars.erase qAux) :=
          Finset.mem_inter.mpr ⟨hxin, Finset.mem_insert_self _ _⟩
        have her_eq :
            (S.eqTerms e ∩ insert x (S.auxVars.erase qAux)).erase x =
            S.eqTerms e ∩ (S.auxVars.erase qAux) := by
          ext z
          simp only [Finset.mem_erase, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hne, hze, hzx | hzer⟩
            · exact (hne hzx).elim
            · exact ⟨hze, hzer⟩
          · rintro ⟨hze, hzer⟩
            exact ⟨fun hzx => hx_not_aux (hzx ▸ hzer.2), hze, Or.inr hzer⟩
        rw [← Finset.insert_erase hx_in_new, Finset.sum_insert (Finset.notMem_erase _ _),
          her_eq] at hw_e
        have hx_inter : x ∈ S.eqTerms e ∩ S.params := Finset.mem_inter.mpr ⟨hxin, hx_param⟩
        simp only [hx_inter, ↓reduceIte, mul_one]
        rw [add_comm] at hw_e
        exact hw_e
      · have hsame :
            S.eqTerms e ∩ insert x (S.auxVars.erase qAux) =
            S.eqTerms e ∩ (S.auxVars.erase qAux) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hze, rfl | hzer⟩
            · exact (hxin hze).elim
            · exact ⟨hze, hzer⟩
          · rintro ⟨hze, hzer⟩
            exact ⟨hze, Or.inr hzer⟩
        rw [hsame] at hw_e
        have hx_not_inter : x ∉ S.eqTerms e ∩ S.params := fun h =>
          hxin (Finset.mem_inter.mp h).1
        simp only [hx_not_inter, ↓reduceIte, mul_zero, add_zero]
        exact hw_e
    have hd_zero := S.homog_uniq d hd_supp hd_eq
    have hdq : d qAux = 0 := congrFun hd_zero qAux
    have hnot_er_q : qAux ∉ S.auxVars.erase qAux := Finset.notMem_erase _ _
    dsimp [d] at hdq
    simp only [hnot_er_q, ↓reduceIte, zero_add, hdep, mul_one] at hdq
    ext z
    by_cases hzx : z = x
    · subst hzx
      exact hdq
    · by_cases hzer : z ∈ S.auxVars.erase qAux
      · have hdz : d z = 0 := congrFun hd_zero z
        dsimp [d] at hdz
        simp only [hzer, ↓reduceIte, hdq, zero_mul, add_zero] at hdz
        exact hdz
      · have hnot_ins : z ∉ insert x (S.auxVars.erase qAux) := by
          simp [Finset.mem_insert, hzx, hzer]
        exact hw_supp z hnot_ins
  gate_left_valid := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hunion_eq :
        insert qAux (S.params.erase x) ∪ insert x (S.auxVars.erase qAux) =
        S.params ∪ S.auxVars := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hx_param]
      · by_cases hzq : z = qAux
        · subst hzq; simp [hq]
        · simp [Finset.mem_insert, Finset.mem_erase, hzx, hzq]
    intro g hg v hv
    rw [hunion_eq]
    exact S.gate_left_valid g hg v hv
  gate_right_valid := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hunion_eq :
        insert qAux (S.params.erase x) ∪ insert x (S.auxVars.erase qAux) =
        S.params ∪ S.auxVars := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hx_param]
      · by_cases hzq : z = qAux
        · subst hzq; simp [hq]
        · simp [Finset.mem_insert, Finset.mem_erase, hzx, hzq]
    intro g hg v hv
    rw [hunion_eq]
    exact S.gate_right_valid g hg v hv
  output_valid := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hunion_eq :
        insert qAux (S.params.erase x) ∪ insert x (S.auxVars.erase qAux) =
        S.params ∪ S.auxVars := by
      ext z
      by_cases hzx : z = x
      · subst hzx; simp [hx_param]
      · by_cases hzq : z = qAux
        · subst hzq; simp [hq]
        · simp [Finset.mem_insert, Finset.mem_erase, hzx, hzq]
    intro v hv
    rw [hunion_eq]
    exact S.output_valid v hv
  phi_inj := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hq_not_param : qAux ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp hq
    have hq_not_er : qAux ∉ S.params.erase x := fun h =>
      hq_not_param (Finset.erase_subset _ _ h)
    have hphi_back :
        ∀ u' : ℕ → ZMod 2,
          (S.phiConst + S.solveAux 0 qAux • S.phiCoeff x) +
            (∑ z ∈ insert qAux (S.params.erase x),
              u' z • (if z = qAux then S.phiCoeff x
                      else if z ∈ S.params.erase x then
                        S.phiCoeff z + S.homImpulse z qAux • S.phiCoeff x
                      else 0)) =
          S.phi (S.swapParamAuxBackMap x qAux u') := by
      intro u'
      ext i
      simp only [phi, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_insert hq_not_er]
      simp only [↓reduceIte]
      have hsum_er :
          (∑ z ∈ S.params.erase x,
            u' z * (if z = qAux then S.phiCoeff x
                    else if z ∈ S.params.erase x then
                      S.phiCoeff z + S.homImpulse z qAux • S.phiCoeff x
                    else 0) i) =
          (∑ z ∈ S.params.erase x, u' z * S.phiCoeff z i) +
          (∑ z ∈ S.params.erase x, u' z * S.homImpulse z qAux) * S.phiCoeff x i := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzne : z ≠ qAux := fun h => hq_not_er (h ▸ hz)
        simp only [hzne, ↓reduceIte, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum_er]
      conv_rhs => rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      have hback_x :
          S.swapParamAuxBackMap x qAux u' x =
            S.solveAux 0 qAux + u' qAux + ∑ r ∈ S.params.erase x, u' r * S.homImpulse r qAux := by
        simp [swapParamAuxBackMap]
      have hback_er :
          (∑ p ∈ S.params.erase x, S.swapParamAuxBackMap x qAux u' p * S.phiCoeff p i) =
          ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpne : p ≠ x := (Finset.mem_erase.mp hp).1
        simp [swapParamAuxBackMap, hpne, hp]
      rw [hback_x, hback_er]
      ring
    intro ua ub hua hub heq
    have hback_supp :
        ∀ (u' : ℕ → ZMod 2) (p : ℕ), p ∉ S.params →
          S.swapParamAuxBackMap x qAux u' p = 0 := by
      intro u' p hp
      have hpne : p ≠ x := fun h => hp (h ▸ hx_param)
      have hp_not_er : p ∉ S.params.erase x := fun h => hp (Finset.erase_subset _ _ h)
      simp [swapParamAuxBackMap, hpne, hp_not_er]
    rw [hphi_back ua, hphi_back ub] at heq
    have hback_eq := S.phi_inj _ _ (hback_supp ua) (hback_supp ub) heq
    have her_eq : ∀ r ∈ S.params.erase x, ua r = ub r := by
      intro r hr
      have hrne : r ≠ x := (Finset.mem_erase.mp hr).1
      have hval := congrFun hback_eq r
      simpa [swapParamAuxBackMap, hrne, hr] using hval
    have hsum_same :
        (∑ r ∈ S.params.erase x, ua r * S.homImpulse r qAux) =
        ∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [her_eq r hr]
    have hx_val := congrFun hback_eq x
    simp only [swapParamAuxBackMap, ↓reduceIte] at hx_val
    rw [hsum_same] at hx_val
    have hq_eq : ua qAux = ub qAux := by
      have h1 := congrArg (fun t =>
        S.solveAux 0 qAux + t + ∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux) hx_val
      have hsimp :
          ∀ val : ZMod 2,
            S.solveAux 0 qAux +
              (S.solveAux 0 qAux + val + ∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux) +
              (∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux) = val := by
        intro val
        calc
          S.solveAux 0 qAux +
              (S.solveAux 0 qAux + val + ∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux) +
              (∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux)
              = (S.solveAux 0 qAux + S.solveAux 0 qAux) + val +
                ((∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux) +
                 (∑ r ∈ S.params.erase x, ub r * S.homImpulse r qAux)) := by ring
          _ = val := by rw [zmod_two_add_self, zmod_two_add_self, zero_add, add_zero]
      simpa [hsimp] using h1
    ext z
    by_cases hzq : z = qAux
    · subst hzq; exact hq_eq
    · by_cases hzer : z ∈ S.params.erase x
      · exact her_eq z hzer
      · have hnot : z ∉ insert qAux (S.params.erase x) := by
          simp [Finset.mem_insert, hzq, hzer]
        rw [hua z hnot, hub z hnot]

@[simp] lemma swapParamAux_params {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).params = insert qAux (S.params.erase x) := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_pairedVars {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).pairedVars = S.pairedVars := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_partner {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).partner = S.partner := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_auxVars {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).auxVars = insert x (S.auxVars.erase qAux) := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_eqIds {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).eqIds = S.eqIds := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_eqTerms {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).eqTerms = S.eqTerms := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_eqRhs {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).eqRhs = S.eqRhs := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_gateVars {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).gateVars = S.gateVars := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_gates {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).gates = S.gates := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_topo {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).topo = S.topo := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_output {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).output = S.output := by
  unfold swapParamAux; rfl

@[simp] lemma swapParamAux_eqChildren {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) (z : ℕ) :
    (S.swapParamAux x qAux hx hq hdep).eqChildren z = S.eqChildren z := by
  unfold eqChildren; simp

@[simp] lemma swapParamAux_gateChildren {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) (z : ℕ) :
    (S.swapParamAux x qAux hx hq hdep).gateChildren z = S.gateChildren z := by
  unfold gateChildren; simp

@[simp] lemma swapParamAux_varDeg {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) (z : ℕ) :
    (S.swapParamAux x qAux hx hq hdep).varDeg z = S.varDeg z := by
  unfold varDeg; simp

/-- Forward parameter bijection inverse to `swapParamAuxBackMap` on `S.params`. -/
noncomputable def swapParamAuxFwdMap {n : ℕ} (S : FairSemiCircuit n)
    (x qAux : ℕ) (u : ℕ → ZMod 2) (z : ℕ) : ZMod 2 :=
  if z = qAux then S.solveAux u qAux
  else if z ∈ S.params.erase x then u z
  else 0

lemma swapParamAuxBackMap_fwd_eq {n : ℕ} (S : FairSemiCircuit n)
    {x qAux : ℕ} (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) (u : ℕ → ZMod 2) :
    ∀ p ∈ S.params, S.swapParamAuxBackMap x qAux (S.swapParamAuxFwdMap x qAux u) p = u p := by
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hq_not_param : qAux ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hq
  intro p hp
  by_cases hpx : p = x
  · subst hpx
    simp only [swapParamAuxBackMap, ↓reduceIte, swapParamAuxFwdMap]
    have hsum_er :
        (∑ r ∈ S.params.erase p,
          (if r = qAux then S.solveAux u qAux else if r ∈ S.params.erase p then u r else 0) *
            S.homImpulse r qAux) =
        ∑ r ∈ S.params.erase p, u r * S.homImpulse r qAux := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_ne_q : r ≠ qAux := fun h => hq_not_param (Finset.erase_subset _ _ (h ▸ hr))
      simp [hr_ne_q, hr]
    rw [hsum_er, S.solveAux_affine_decomp u qAux]
    conv_lhs =>
      arg 1; arg 2; arg 2
      rw [← Finset.insert_erase hx_param, Finset.sum_insert (Finset.notMem_erase _ _)]
    rw [hdep, mul_one]
    have hcancel :
        ∀ a b c : ZMod 2, a + (a + (b + c)) + c = b := by
      intro a b c
      calc
        a + (a + (b + c)) + c = (a + a) + b + (c + c) := by ring
        _ = b := by rw [zmod_two_add_self, zmod_two_add_self, zero_add, add_zero]
    exact hcancel _ _ _
  · have hp_er : p ∈ S.params.erase x := Finset.mem_erase.mpr ⟨hpx, hp⟩
    have hp_ne_q : p ≠ qAux := fun h => hq_not_param (h ▸ hp)
    simp [swapParamAuxBackMap, swapParamAuxFwdMap, hpx, hp_er, hp_ne_q]

/-- Full invariant, evaluation, and potential preservation theorem for `swapParamAux` (`AR`). -/
theorem swapParamAux_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    let S' := S.swapParamAux x qAux hx hq hdep
    S'.ComputesOnPairs f ∧
    S'.params.card = S.params.card ∧
    S'.numPairs = S.numPairs ∧
    S'.effDim = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.stepMeasure = S.stepMeasure ∧
    S'.potential = S.potential ∧
    (∀ u' : ℕ → ZMod 2, ∀ z ∈ S.params ∪ S.auxVars ∪ S.gateVars,
      S'.evalVar u' z = S.evalVar (S.swapParamAuxBackMap x qAux u') z) := by
  intro S'
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not_paired : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
  have hq_not_param : qAux ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp hq
  have hq_not_paired : qAux ∉ S.pairedVars := fun hp => hq_not_param (S.paired_sub hp)
  have hq_not_er : qAux ∉ S.params.erase x := fun h =>
    hq_not_param (Finset.erase_subset _ _ h)
  have hx_ne_q : x ≠ qAux := fun h => hx_not_aux (h ▸ hq)
  have hsolve_q_back :
      ∀ u' : ℕ → ZMod 2, S.solveAux (S.swapParamAuxBackMap x qAux u') qAux = u' qAux := by
    intro u'
    let u := S.swapParamAuxBackMap x qAux u'
    rw [S.solveAux_affine_decomp u qAux]
    conv_lhs =>
      arg 2
      rw [← Finset.insert_erase hx_param, Finset.sum_insert (Finset.notMem_erase _ _)]
    rw [hdep, mul_one]
    have hu_x :
        u x = S.solveAux 0 qAux + u' qAux + ∑ r ∈ S.params.erase x, u' r * S.homImpulse r qAux := by
      simp [u, swapParamAuxBackMap]
    have hu_er :
        (∑ r ∈ S.params.erase x, u r * S.homImpulse r qAux) =
        ∑ r ∈ S.params.erase x, u' r * S.homImpulse r qAux := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrne : r ≠ x := (Finset.mem_erase.mp hr).1
      simp [u, swapParamAuxBackMap, hrne, hr]
    rw [hu_x, hu_er]
    have hcancel :
        ∀ a b c : ZMod 2, a + (a + b + c + c) = b := by
      intro a b c
      calc
        a + (a + b + c + c) = (a + a) + b + (c + c) := by ring
        _ = b := by rw [zmod_two_add_self, zmod_two_add_self, zero_add, add_zero]
    exact hcancel _ _ _
  have hsolve_new :
      ∀ u' : ℕ → ZMod 2,
        S'.solveAux u' = fun z =>
          if z = x then S.swapParamAuxBackMap x qAux u' x
          else if z ∈ S.auxVars.erase qAux then S.solveAux (S.swapParamAuxBackMap x qAux u') z
          else 0 := by
    intro u'
    let u := S.swapParamAuxBackMap x qAux u'
    let cand : ℕ → ZMod 2 := fun z =>
      if z = x then u x else if z ∈ S.auxVars.erase qAux then S.solveAux u z else 0
    symm
    apply S'.solveAux_unique u' cand
    · intro z hz
      rw [S.swapParamAux_auxVars x qAux hx hq hdep] at hz
      have hzx : z ≠ x := fun h => hz (h ▸ Finset.mem_insert_self _ _)
      have hzer : z ∉ S.auxVars.erase qAux := fun h => hz (Finset.mem_insert_of_mem h)
      simp only [cand, hzx, hzer, ↓reduceIte]
    · intro e he
      have he_old : e ∈ S.eqIds := by
        simpa [S'] using he
      have hfull_old := S.solveAux_full_eq u he_old
      let fullVal : ℕ → ZMod 2 := fun z => if z ∈ S.params then u z else S.solveAux u z
      have hfull_eq :
          ∀ z ∈ S.eqTerms e,
            (if z ∈ S'.params then u' z else cand z) = fullVal z := by
        intro z hz
        rcases Finset.mem_union.mp (S.eqTerms_sub e he_old hz) with hzp | hza
        · by_cases hzx : z = x
          · subst hzx
            have hnot_p' : z ∉ S'.params := by
              rw [S.swapParamAux_params z qAux hx hq hdep]
              simp [hx_ne_q]
            simp only [hnot_p', ↓reduceIte, cand, fullVal, hx_param]
          · have hzp_er : z ∈ S.params.erase x := Finset.mem_erase.mpr ⟨hzx, hzp⟩
            have hzp' : z ∈ S'.params := by
              rw [S.swapParamAux_params x qAux hx hq hdep]
              exact Finset.mem_insert_of_mem hzp_er
            have hu_z : u z = u' z := by simp [u, swapParamAuxBackMap, hzx, hzp_er]
            simp only [hzp', ↓reduceIte, fullVal, hzp, hu_z]
        · by_cases hzq : z = qAux
          · subst hzq
            have hzp' : z ∈ S'.params := by
              rw [S.swapParamAux_params x z hx hq hdep]
              exact Finset.mem_insert_self _ _
            simp only [hzp', ↓reduceIte, fullVal, hq_not_param]
            exact (hsolve_q_back u').symm
          · have hza_er : z ∈ S.auxVars.erase qAux := Finset.mem_erase.mpr ⟨hzq, hza⟩
            have hnot_p : z ∉ S.params := fun hp =>
              Finset.disjoint_left.mp S.disj_params_aux hp hza
            have hnot_er : z ∉ S.params.erase x := fun h =>
              hnot_p (Finset.erase_subset _ _ h)
            have hnot_p' : z ∉ S'.params := by
              rw [S.swapParamAux_params x qAux hx hq hdep]
              simp only [Finset.mem_insert, hzq, hnot_er, or_self, not_false_eq_true]
            have hzx : z ≠ x := fun h => hx_not_aux (h ▸ hza)
            simp only [hnot_p', ↓reduceIte, cand, hzx, hza_er, fullVal, hnot_p]
      have hsub_e' : S.eqTerms e ⊆ S'.params ∪ S'.auxVars := by
        simpa [S'] using S'.eqTerms_sub e he
      have hunion' :
          (S.eqTerms e ∩ S'.params) ∪ (S.eqTerms e ∩ S'.auxVars) = S.eqTerms e := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
        · intro hz
          rcases Finset.mem_union.mp (hsub_e' hz) with hzp' | hza'
          · exact Or.inl ⟨hz, hzp'⟩
          · exact Or.inr ⟨hz, hza'⟩
      have hdisj' : Disjoint (S.eqTerms e ∩ S'.params) (S.eqTerms e ∩ S'.auxVars) := by
        rw [Finset.disjoint_left]
        intro z hzp' hza'
        exact Finset.disjoint_left.mp S'.disj_params_aux
          (Finset.mem_inter.mp hzp').2 (Finset.mem_inter.mp hza').2
      have hsum_new :
          (∑ z ∈ S.eqTerms e ∩ S'.params, u' z) +
            (∑ z ∈ S.eqTerms e ∩ S'.auxVars, cand z) =
          S.eqRhs e := by
        rw [← hfull_old]
        conv_rhs => rw [← hunion']
        rw [Finset.sum_union hdisj']
        congr 1
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hzp' : z ∈ S'.params := (Finset.mem_inter.mp hz).2
          have h := hfull_eq z (Finset.mem_inter.mp hz).1
          simpa [hzp', fullVal] using h
        · refine Finset.sum_congr rfl fun z hz => ?_
          have hnot_p' : z ∉ S'.params := fun hp' =>
            Finset.disjoint_left.mp S'.disj_params_aux hp' (Finset.mem_inter.mp hz).2
          have h := hfull_eq z (Finset.mem_inter.mp hz).1
          simpa [hnot_p', fullVal] using h
      have hadd := congrArg (fun t => t + ∑ z ∈ S.eqTerms e ∩ S'.params, u' z) hsum_new
      change ((∑ z ∈ S.eqTerms e ∩ S'.params, u' z) + ∑ z ∈ S.eqTerms e ∩ S'.auxVars, cand z) +
          ∑ z ∈ S.eqTerms e ∩ S'.params, u' z =
        S.eqRhs e + ∑ z ∈ S.eqTerms e ∩ S'.params, u' z at hadd
      rw [add_comm (∑ z ∈ S.eqTerms e ∩ S'.params, u' z),
        add_assoc, zmod_two_add_self, add_zero] at hadd
      simpa [S'] using hadd
  have hbase_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ S.params ∪ S.auxVars →
        S'.evalVar u' z = S.evalVar (S.swapParamAuxBackMap x qAux u') z := by
    intro u' z hz
    let u := S.swapParamAuxBackMap x qAux u'
    rcases Finset.mem_union.mp hz with hzp | hza
    · by_cases hzx : z = x
      · subst hzx
        have hza' : z ∈ S'.auxVars := by
          rw [S.swapParamAux_auxVars z qAux hx hq hdep]
          exact Finset.mem_insert_self _ _
        rw [S'.evalVar_aux u' hza', S.evalVar_param u hx_param, hsolve_new u']
        simp only [↓reduceIte]
        rfl
      · have hzp_er : z ∈ S.params.erase x := Finset.mem_erase.mpr ⟨hzx, hzp⟩
        have hzp' : z ∈ S'.params := by
          rw [S.swapParamAux_params x qAux hx hq hdep]
          exact Finset.mem_insert_of_mem hzp_er
        rw [S'.evalVar_param u' hzp', S.evalVar_param u hzp]
        simp [u, swapParamAuxBackMap, hzx, hzp_er]
    · by_cases hzq : z = qAux
      · subst hzq
        have hzp' : z ∈ S'.params := by
          rw [S.swapParamAux_params x z hx hq hdep]
          exact Finset.mem_insert_self _ _
        rw [S'.evalVar_param u' hzp', S.evalVar_aux u hq, hsolve_q_back u']
      · have hza_er : z ∈ S.auxVars.erase qAux := Finset.mem_erase.mpr ⟨hzq, hza⟩
        have hza' : z ∈ S'.auxVars := by
          rw [S.swapParamAux_auxVars x qAux hx hq hdep]
          exact Finset.mem_insert_of_mem hza_er
        have hzx : z ≠ x := fun h => hx_not_aux (h ▸ hza)
        rw [S'.evalVar_aux u' hza', S.evalVar_aux u hza, hsolve_new u']
        simp only [hzx, hza_er, ↓reduceIte]
        rfl
  have hgate_eval :
      ∀ (u' : ℕ → ZMod 2) (h z : ℕ), z ∈ S.gateVars → S.topo z = h →
        S'.evalVar u' z = S.evalVar (S.swapParamAuxBackMap x qAux u') z := by
    intro u' h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro z hzg htopo
      have hzg' : z ∈ S'.gateVars := by simpa [S'] using hzg
      rw [S'.evalVar_gate u' hzg', S.evalVar_gate _ hzg]
      simp only [S', swapParamAux_gates]
      congr 1
      · cases hl : (S.gates z).left with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_left_valid z hzg w hl).1 with hwb | hwg
            · exact hbase_eval u' w hwb
            · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid z hzg w hl).2 hwg) w hwg rfl
      · cases hr : (S.gates z).right with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_right_valid z hzg w hr).1 with hwb | hwg
            · exact hbase_eval u' w hwb
            · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid z hzg w hr).2 hwg) w hwg rfl
  have hall_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ S.params ∪ S.auxVars ∪ S.gateVars →
        S'.evalVar u' z = S.evalVar (S.swapParamAuxBackMap x qAux u') z := by
    intro u' z hz
    rcases Finset.mem_union.mp hz with hzb | hzg
    · exact hbase_eval u' z hzb
    · exact hgate_eval u' (S.topo z) z hzg rfl
  have hphi_eq :
      ∀ u' : ℕ → ZMod 2, S'.phi u' = S.phi (S.swapParamAuxBackMap x qAux u') := by
    intro u'
    ext i
    unfold S' swapParamAux phi
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_insert hq_not_er]
    simp only [↓reduceIte]
    have hsum_er :
        (∑ z ∈ S.params.erase x,
          u' z * (if z = qAux then S.phiCoeff x
                  else if z ∈ S.params.erase x then
                    S.phiCoeff z + S.homImpulse z qAux • S.phiCoeff x
                  else 0) i) =
        (∑ z ∈ S.params.erase x, u' z * S.phiCoeff z i) +
        (∑ z ∈ S.params.erase x, u' z * S.homImpulse z qAux) * S.phiCoeff x i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzne : z ≠ qAux := fun h => hq_not_er (h ▸ hz)
      simp only [hzne, ↓reduceIte, hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsum_er]
    conv_rhs => rw [← Finset.insert_erase hx_param]
    rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    have hback_x :
        S.swapParamAuxBackMap x qAux u' x =
          S.solveAux 0 qAux + u' qAux + ∑ r ∈ S.params.erase x, u' r * S.homImpulse r qAux := by
      simp [swapParamAuxBackMap]
    have hback_er :
        (∑ p ∈ S.params.erase x, S.swapParamAuxBackMap x qAux u' p * S.phiCoeff p i) =
        ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpne : p ≠ x := (Finset.mem_erase.mp hp).1
      simp [swapParamAuxBackMap, hpne, hp]
    rw [hback_x, hback_er]
    ring
  have hcomp' : S'.ComputesOnPairs f := by
    intro u' hu'
    let u := S.swapParamAuxBackMap x qAux u'
    have hu_zero : S.inPairZeroSet u := by
      intro p hp
      have hp_ne_x : p ≠ x := fun h => hx_not_paired (h ▸ hp)
      have hp_er : p ∈ S.params.erase x := Finset.mem_erase.mpr ⟨hp_ne_x, S.paired_sub hp⟩
      have hr : S.partner p ∈ S.pairedVars := S.partner_mem p hp
      have hr_ne_x : S.partner p ≠ x := fun h => hx_not_paired (h ▸ hr)
      have hr_er : S.partner p ∈ S.params.erase x :=
        Finset.mem_erase.mpr ⟨hr_ne_x, S.paired_sub hr⟩
      have hup : u p = u' p := by simp [u, swapParamAuxBackMap, hp_ne_x, hp_er]
      have hur : u (S.partner p) = u' (S.partner p) := by
        simp [u, swapParamAuxBackMap, hr_ne_x, hr_er]
      rw [hup, hur]
      have hp' : p ∈ S'.pairedVars := by simpa [S'] using hp
      simpa [S'] using hu' p hp'
    rw [hphi_eq u', ← hcomp u hu_zero]
    unfold eval
    rw [show S'.output = S.output by simp [S']]
    congr 1
    cases hw : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        exact hall_eval u' w (S.output_valid w hw)
  have hp_card : S'.params.card = S.params.card := by
    rw [show S'.params = insert qAux (S.params.erase x) by simp [S']]
    rw [Finset.card_insert_of_notMem hq_not_er, Finset.card_erase_add_one hx_param]
  have hnumPairs : S'.numPairs = S.numPairs := by
    unfold numPairs halfPairs
    simp [S']
  have heff : S'.effDim = S.effDim := by
    unfold effDim
    rw [hp_card, hnumPairs]
  have hsize : S'.semiSize = S.semiSize := by
    unfold semiSize
    simp [S']
  have hmeas : S'.stepMeasure = S.stepMeasure := by
    unfold stepMeasure
    rw [hp_card, hsize]
    simp [S']
  have hx_deg : 1 ≤ S.varDeg x := by
    rcases S.eqChildren_nonempty_of_homImpulse_one hx_param hdep with ⟨e, he⟩
    have hpos : 1 ≤ (S.eqChildren x).card := Finset.card_pos.mpr ⟨e, he⟩
    unfold varDeg; omega
  have hq_deg : 1 ≤ S.varDeg qAux := by
    rcases S.eqChildren_aux_nonempty hq with ⟨e, he⟩
    have hpos : 1 ≤ (S.eqChildren qAux).card := Finset.card_pos.mpr ⟨e, he⟩
    unfold varDeg; omega
  have hused_eq : S'.usedUnpairedParams = insert qAux (S.usedUnpairedParams.erase x) := by
    ext z
    simp only [usedUnpairedParams, unpairedParams, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_erase, S', swapParamAux_params, swapParamAux_pairedVars,
      swapParamAux_varDeg]
    constructor
    · rintro ⟨⟨rfl | ⟨hzx, hzp⟩, hznp⟩, hdeg⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hzx, ⟨hzp, hznp⟩, hdeg⟩
    · rintro (rfl | ⟨hzx, ⟨hzp, hznp⟩, hdeg⟩)
      · exact ⟨⟨Or.inl rfl, hq_not_paired⟩, hq_deg⟩
      · exact ⟨⟨Or.inr ⟨hzx, hzp⟩, hznp⟩, hdeg⟩
  have hused_card : S'.usedUnpairedParams.card = S.usedUnpairedParams.card := by
    have hx_used : x ∈ S.usedUnpairedParams := Finset.mem_filter.mpr ⟨hx, hx_deg⟩
    have hq_not_used_er : qAux ∉ S.usedUnpairedParams.erase x := fun h =>
      hq_not_param (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.erase_subset _ _ h)).1).1
    rw [hused_eq, Finset.card_insert_of_notMem hq_not_used_er, Finset.card_erase_add_one hx_used]
  have hpot : S'.potential = S.potential := by
    unfold potential
    rw [hsize, hnumPairs, hused_card]
  exact ⟨hcomp', hp_card, hnumPairs, heff, hsize, hmeas, hpot, hall_eval⟩

/-- Deletes an auxiliary variable `vElim ∈ S.auxVars` that appears ONLY in equation `eElim ∈ S.eqIds`
(`S.eqChildren vElim = {eElim}`, `S.gateChildren vElim = ∅`, `S.output.wire ≠ some vElim`),
together with `eElim`, leaving all other equations and gates untouched. -/
def deleteIsolatedAuxEquation {n : ℕ} (S : FairSemiCircuit n)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds) (hv : vElim ∈ S.auxVars)
    (heq_only : S.eqChildren vElim = {eElim})
    (hgate_empty : S.gateChildren vElim = ∅)
    (hout_ne : S.output.wire ≠ some vElim) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars.erase vElim
  eqIds := S.eqIds.erase eElim
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := S.gates
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_aux
  disj_params_gates := S.disj_params_gates
  disj_aux_gates := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := by
    have h₁ := Finset.card_erase_add_one he
    have h₂ := Finset.card_erase_add_one hv
    have h₃ := S.eq_card
    omega
  eqTerms_sub := by
    intro e he_er z hz
    rcases Finset.mem_erase.mp he_er with ⟨hne_e, he_old⟩
    rcases Finset.mem_union.mp (S.eqTerms_sub e he_old hz) with hzp | hza
    · exact Finset.mem_union_left _ hzp
    · have hzne : z ≠ vElim := by
        intro h
        subst h
        have hmem : e ∈ S.eqChildren z := Finset.mem_filter.mpr ⟨he_old, hz⟩
        rw [heq_only] at hmem
        exact hne_e (Finset.mem_singleton.mp hmem)
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzne, hza⟩)
  eqTerms_card := fun e he_er => S.eqTerms_card e (Finset.erase_subset _ _ he_er)
  homog_uniq := by
    intro w hw_supp hw_eq
    have hv_in_eElim : vElim ∈ S.eqTerms eElim ∩ S.auxVars := by
      have hmem : eElim ∈ S.eqChildren vElim := by
        rw [heq_only]; exact Finset.mem_singleton_self eElim
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hmem).2, hv⟩
    let vExt : ℕ → ZMod 2 := fun z =>
      if z = vElim then ∑ k ∈ (S.eqTerms eElim ∩ S.auxVars).erase vElim, w k
      else w z
    have hvExt_supp : ∀ z, z ∉ S.auxVars → vExt z = 0 := by
      intro z hz
      have hzne : z ≠ vElim := fun h => hz (h ▸ hv)
      have hz_not_er : z ∉ S.auxVars.erase vElim := fun h => hz (Finset.erase_subset _ _ h)
      simp [vExt, hzne, hw_supp z hz_not_er]
    have hvExt_eq : ∀ e ∈ S.eqIds, (∑ z ∈ S.eqTerms e ∩ S.auxVars, vExt z) = 0 := by
      intro e he_old
      by_cases heE : e = eElim
      · subst heE
        rw [← Finset.insert_erase hv_in_eElim, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hv_val :
            vExt vElim = ∑ k ∈ (S.eqTerms e ∩ S.auxVars).erase vElim, w k := by
          simp [vExt]
        have hrest_val :
            (∑ k ∈ (S.eqTerms e ∩ S.auxVars).erase vElim, vExt k) =
            ∑ k ∈ (S.eqTerms e ∩ S.auxVars).erase vElim, w k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp [vExt, (Finset.mem_erase.mp hk).1]
        rw [hv_val, hrest_val, zmod_two_add_self]
      · have he_er : e ∈ S.eqIds.erase eElim := Finset.mem_erase.mpr ⟨heE, he_old⟩
        have hv_not_in : vElim ∉ S.eqTerms e := by
          intro hin
          have hmem : e ∈ S.eqChildren vElim := Finset.mem_filter.mpr ⟨he_old, hin⟩
          rw [heq_only] at hmem
          exact heE (Finset.mem_singleton.mp hmem)
        have hsame_inter :
            S.eqTerms e ∩ S.auxVars = S.eqTerms e ∩ (S.auxVars.erase vElim) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hze, hza⟩
            exact ⟨hze, fun hzv => hv_not_in (hzv ▸ hze), hza⟩
          · rintro ⟨hze, _, hza⟩
            exact ⟨hze, hza⟩
        rw [hsame_inter]
        have hw_e := hw_eq e he_er
        rw [← hw_e]
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzne : z ≠ vElim := (Finset.mem_erase.mp (Finset.mem_inter.mp hz).2).1
        simp [vExt, hzne]
    have hvExt_zero := S.homog_uniq vExt hvExt_supp hvExt_eq
    ext z
    by_cases hzv : z = vElim
    · subst hzv
      exact hw_supp z (Finset.notMem_erase _ _)
    · have hz0 : vExt z = 0 := congrFun hvExt_zero z
      simpa [vExt, hzv] using hz0
  gate_left_valid := by
    intro g hg z hz
    rcases S.gate_left_valid g hg z hz with ⟨hun, hlt⟩
    refine ⟨?_, hlt⟩
    rcases Finset.mem_union.mp hun with hzb | hzg
    · rcases Finset.mem_union.mp hzb with hzp | hza
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzp)
      · have hzne : z ≠ vElim := by
          intro h
          subst h
          have hmem : g ∈ S.gateChildren z :=
            Finset.mem_filter.mpr ⟨hg, Or.inl (Option.mem_def.mp hz)⟩
          rw [hgate_empty] at hmem
          exact Finset.notMem_empty _ hmem
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzne, hza⟩))
    · exact Finset.mem_union_right _ hzg
  gate_right_valid := by
    intro g hg z hz
    rcases S.gate_right_valid g hg z hz with ⟨hun, hlt⟩
    refine ⟨?_, hlt⟩
    rcases Finset.mem_union.mp hun with hzb | hzg
    · rcases Finset.mem_union.mp hzb with hzp | hza
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzp)
      · have hzne : z ≠ vElim := by
          intro h
          subst h
          have hmem : g ∈ S.gateChildren z :=
            Finset.mem_filter.mpr ⟨hg, Or.inr (Option.mem_def.mp hz)⟩
          rw [hgate_empty] at hmem
          exact Finset.notMem_empty _ hmem
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzne, hza⟩))
    · exact Finset.mem_union_right _ hzg
  output_valid := by
    intro z hz
    rcases Finset.mem_union.mp (S.output_valid z hz) with hzb | hzg
    · rcases Finset.mem_union.mp hzb with hzp | hza
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hzp)
      · have hzne : z ≠ vElim := fun h => hout_ne (h ▸ Option.mem_def.mp hz)
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzne, hza⟩))
    · exact Finset.mem_union_right _ hzg
  phi_inj := S.phi_inj

theorem deleteIsolatedAuxEquation_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (eElim vElim : ℕ) (he : eElim ∈ S.eqIds) (hv : vElim ∈ S.auxVars)
    (heq_only : S.eqChildren vElim = {eElim})
    (hgate_empty : S.gateChildren vElim = ∅)
    (hout_ne : S.output.wire ≠ some vElim) :
    let S' := S.deleteIsolatedAuxEquation eElim vElim he hv heq_only hgate_empty hout_ne
    S'.ComputesOnPairs f ∧
    S'.params.card = S.params.card ∧
    S'.effDim = S.effDim ∧
    S'.semiSize + 1 = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
    S'.potential + 1 ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  intro S'
  have hsolve :
      ∀ (u : ℕ → ZMod 2) (z : ℕ), z ∈ S.auxVars.erase vElim →
        S'.solveAux u z = S.solveAux u z := by
    intro u z hz
    let cand : ℕ → ZMod 2 := fun k => if k ∈ S.auxVars.erase vElim then S.solveAux u k else 0
    suffices hcand : cand = S'.solveAux u by
      have hz_eq := (congrFun hcand z).symm
      dsimp [cand] at hz_eq
      simp only [hz, ↓reduceIte] at hz_eq
      exact hz_eq
    apply S'.solveAux_unique u cand
    · intro k hk
      have hk_er : k ∉ S.auxVars.erase vElim := hk
      simp only [cand, hk_er, ↓reduceIte]
    · intro e he_er
      rcases Finset.mem_erase.mp he_er with ⟨hne_e, he_old⟩
      have hv_not_in : vElim ∉ S.eqTerms e := by
        intro hin
        have hmem : e ∈ S.eqChildren vElim := Finset.mem_filter.mpr ⟨he_old, hin⟩
        rw [heq_only] at hmem
        exact hne_e (Finset.mem_singleton.mp hmem)
      have hsame_inter :
          S.eqTerms e ∩ (S.auxVars.erase vElim) = S.eqTerms e ∩ S.auxVars := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hke, _, hka⟩; exact ⟨hke, hka⟩
        · rintro ⟨hke, hka⟩; exact ⟨hke, fun hkv => hv_not_in (hkv ▸ hke), hka⟩
      change (∑ k ∈ S.eqTerms e ∩ (S.auxVars.erase vElim), cand k) =
        S.eqRhs e + ∑ p ∈ S.eqTerms e ∩ S.params, u p
      have hsum_eq :
          (∑ k ∈ S.eqTerms e ∩ (S.auxVars.erase vElim), cand k) =
          ∑ k ∈ S.eqTerms e ∩ S.auxVars, S.solveAux u k := by
        conv_rhs => rw [← hsame_inter]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_er : k ∈ S.auxVars.erase vElim := (Finset.mem_inter.mp hk).2
        simp only [cand, hk_er, ↓reduceIte]
      rw [hsum_eq]
      exact (S.solveAux_spec u).2 e he_old
  have hbase_eq :
      ∀ (u : ℕ → ZMod 2) (z : ℕ), z ∈ S.params ∪ S'.auxVars →
        S'.evalVar u z = S.evalVar u z := by
    intro u z hz
    rcases Finset.mem_union.mp hz with hzp | hza
    · rw [S'.evalVar_param u hzp, S.evalVar_param u hzp]
    · rw [S'.evalVar_aux u hza, S.evalVar_aux u (Finset.erase_subset _ _ hza), hsolve u z hza]
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S'.evalVar u g = S.evalVar u g := by
    intro u h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S'.evalVar_gate u hg, S.evalVar_gate u hg]
      change (S.gates g).op (S'.evalOpt u (S.gates g).left) (S'.evalOpt u (S.gates g).right) =
        (S.gates g).op (S.evalOpt u (S.gates g).left) (S.evalOpt u (S.gates g).right)
      congr 1
      · cases hl : (S.gates g).left with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_left_valid g hg w hl).1 with hwb | hwg
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      · cases hr : (S.gates g).right with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S'.gate_right_valid g hg w hr).1 with hwb | hwg
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu
    have hzero : S.inPairZeroSet u := hu
    have hphi_eq : S'.phi u = S.phi u := rfl
    rw [hphi_eq, ← hcomp u hzero]
    unfold eval
    change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
    congr 1
    cases hw : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (S'.output_valid w hw) with hwb | hwg
        · exact hbase_eq u w hwb
        · exact hgate_eq u (S.topo w) w hwg rfl
  have hsize : S'.semiSize + 1 = S.semiSize := by
    dsimp [S', deleteIsolatedAuxEquation, semiSize]
    have her := Finset.card_erase_add_one he
    omega
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    refine Finset.mem_filter.mpr ⟨hp_unp, ?_⟩
    have heq_sub : S'.eqChildren p ⊆ S.eqChildren p := by
      intro e he_ch
      rcases Finset.mem_filter.mp he_ch with ⟨he_er, hp_in⟩
      exact Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ he_er, hp_in⟩
    have heq_le := Finset.card_le_card heq_sub
    have hgate_card : (S'.gateChildren p).card = (S.gateChildren p).card := rfl
    unfold varDeg at hp_deg ⊢
    omega
  have hused_card := Finset.card_le_card hused
  have hpot : S'.potential + 1 ≤ S.potential := by
    unfold potential
    have hpairs : S'.numPairs = S.numPairs := rfl
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    unfold stepMeasure
    have hp_card : S'.params.card = S.params.card := rfl
    have hg_card : S'.gateVars.card = S.gateVars.card := rfl
    omega
  exact ⟨hcomp', rfl, rfl, hsize, hused, hpot, hmeas⟩

/-- **`D4` (Unit Parameter Deletion, Mishra–Santhanam Rev 1 §3.1)**:
Given an unpaired isolated parameter `x ∈ S.unpairedParams` whose unique child is equation
`eElim ∈ S.eqIds` (`S.eqChildren x = {eElim}`, `S.gateChildren x = ∅`, `S.output.wire ≠ some x`),
swaps `x` with a dependent auxiliary variable `qAux` via `AR` and deletes `(eElim, x)`, preserving
`effDim` while decreasing `semiSize` by `1`, `potential` by at least `1`, and `stepMeasure` strictly. -/
theorem deleteUnitParamEquation_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {x eElim : ℕ} (hx : x ∈ S.unpairedParams) (he : eElim ∈ S.eqIds)
    (heq_only : S.eqChildren x = {eElim})
    (hgate_empty : S.gateChildren x = ∅)
    (hout_ne : S.output.wire ≠ some x) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.params.card = S.params.card ∧
      S'.effDim = S.effDim ∧
      S'.semiSize + 1 = S.semiSize ∧
      S'.potential + 1 ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure := by
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hnon : (S.eqChildren x).Nonempty := by
    rw [heq_only]; exact Finset.singleton_nonempty eElim
  rcases S.exists_homImpulse_one_of_eqChildren_nonempty hx_param hnon with ⟨qAux, hq, hdep⟩
  let S₁ := S.swapParamAux x qAux hx hq hdep
  rcases S.swapParamAux_spec hcomp x qAux hx hq hdep with
    ⟨hcomp₁, hp_card₁, _, heff₁, hsize₁, hmeas₁, hpot₁, _⟩
  have hx_aux₁ : x ∈ S₁.auxVars := by
    rw [S.swapParamAux_auxVars x qAux hx hq hdep]
    exact Finset.mem_insert_self _ _
  have he₁ : eElim ∈ S₁.eqIds := by simpa [S₁] using he
  have heq_only₁ : S₁.eqChildren x = {eElim} := by simpa [S₁] using heq_only
  have hgate_empty₁ : S₁.gateChildren x = ∅ := by simpa [S₁] using hgate_empty
  have hout_ne₁ : S₁.output.wire ≠ some x := by simpa [S₁] using hout_ne
  let S₂ := S₁.deleteIsolatedAuxEquation eElim x he₁ hx_aux₁ heq_only₁ hgate_empty₁ hout_ne₁
  rcases S₁.deleteIsolatedAuxEquation_spec hcomp₁ eElim x he₁ hx_aux₁ heq_only₁ hgate_empty₁
      hout_ne₁ with
    ⟨hcomp₂, hp_card₂, heff₂, hsize₂, _, hpot₂, hmeas₂⟩
  change S₁.semiSize = S.semiSize at hsize₁
  change S₁.potential = S.potential at hpot₁
  change S₁.stepMeasure = S.stepMeasure at hmeas₁
  change S₂.semiSize + 1 = S₁.semiSize at hsize₂
  change S₂.potential + 1 ≤ S₁.potential at hpot₂
  change S₂.stepMeasure < S₁.stepMeasure at hmeas₂
  refine ⟨S₂, hcomp₂, hp_card₂.trans hp_card₁, heff₂.trans heff₁, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
/-- **`UF` (Fixing an Unpaired Parameter to a Constant `c : ZMod 2`, Mishra–Santhanam Rev 1 §2.4)**:
Fixes `x ∈ S.unpairedParams` to constant `c`, decreasing `params.card` and `effDim` by `1`,
preserving `semiSize` and `numPairs`, and removing `x` from `usedUnpairedParams` without increasing
the degree of any remaining parameter. -/
def fixUnpairedConst {n : ℕ} (S : FairSemiCircuit n)
    (x : ℕ) (hx : x ∈ S.unpairedParams) (c : ZMod 2) : FairSemiCircuit n where
  params := S.params.erase x
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := fun e => substEqTerms x none (S.eqTerms e)
  eqRhs := fun e => substEqRhs x c (S.eqTerms e) (S.eqRhs e)
  gateVars := S.gateVars
  gates := fun g => rerouteSemiGate x none c (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput x none c S.output
  phiConst := S.phiConst + c • S.phiCoeff x
  phiCoeff := S.phiCoeff
  disj_params_aux := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_aux
  disj_params_gates := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := by
    have hx_not_paired : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
    intro p hp
    exact Finset.mem_erase.mpr ⟨fun hpx => hx_not_paired (hpx ▸ hp), S.paired_sub hp⟩
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := S.eq_card
  eqTerms_sub := by
    intro e he z hz
    have hsub := substEqTerms_subset (target := none) (S := S.params ∪ S.auxVars) (by simp)
      (S.eqTerms_sub e he) hz
    rcases Finset.mem_erase.mp hsub with ⟨hzx, hun⟩
    rcases Finset.mem_union.mp hun with hzp | hza
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hzp⟩)
    · exact Finset.mem_union_right _ hza
  eqTerms_card := fun e he => substEqTerms_card_le (S.eqTerms_card e he)
  homog_uniq := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
    intro v hv_supp hv_eq
    apply S.homog_uniq v hv_supp
    intro e he
    have hsame : substEqTerms x none (S.eqTerms e) ∩ S.auxVars = S.eqTerms e ∩ S.auxVars := by
      ext z
      simp only [substEqTerms, Finset.mem_inter]
      by_cases hxin : x ∈ S.eqTerms e
      · simp only [hxin, ↓reduceIte, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hze⟩, hza⟩; exact ⟨hze, hza⟩
        · rintro ⟨hze, hza⟩; exact ⟨⟨fun hzx => hx_not_aux (hzx ▸ hza), hze⟩, hza⟩
      · simp [hxin]
    rw [← hsame]
    exact hv_eq e he
  gate_left_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).left = some x
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ x := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_left_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  gate_right_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).right = some x
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ x := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_right_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  output_valid := by
    intro v hv
    dsimp [rerouteSemiOutput] at hv
    by_cases heq : S.output.wire = some x
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ x := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases Finset.mem_union.mp (S.output_valid v hv) with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  phi_inj := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
    intro ua ub hua hub heq
    let extA : ℕ → ZMod 2 := fun p => if p = x then c else ua p
    let extB : ℕ → ZMod 2 := fun p => if p = x then c else ub p
    have hsuppA : ∀ p, p ∉ S.params → extA p = 0 := by
      intro p hp
      have hpne : p ≠ x := fun h => hp (h ▸ hx_param)
      have hp_er : p ∉ S.params.erase x := fun h => hp (Finset.erase_subset _ _ h)
      simp [extA, hpne, hua p hp_er]
    have hsuppB : ∀ p, p ∉ S.params → extB p = 0 := by
      intro p hp
      have hpne : p ≠ x := fun h => hp (h ▸ hx_param)
      have hp_er : p ∉ S.params.erase x := fun h => hp (Finset.erase_subset _ _ h)
      simp [extB, hpne, hub p hp_er]
    have hphi_ext :
        ∀ u' : ℕ → ZMod 2,
          (S.phiConst + c • S.phiCoeff x) + (∑ p ∈ S.params.erase x, u' p • S.phiCoeff p) =
          S.phi (fun p => if p = x then c else u' p) := by
      intro u'
      ext i
      simp only [phi, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [↓reduceIte]
      have hrest :
          (∑ p ∈ S.params.erase x, (if p = x then c else u' p) * S.phiCoeff p i) =
          ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [(Finset.mem_erase.mp hp).1]
      rw [hrest]
      ring
    rw [hphi_ext ua, hphi_ext ub] at heq
    have hext_eq := S.phi_inj extA extB hsuppA hsuppB heq
    ext p
    by_cases hpx : p = x
    · subst hpx
      rw [hua p (Finset.notMem_erase _ _), hub p (Finset.notMem_erase _ _)]
    · have hval := congrFun hext_eq p
      simpa [extA, extB, hpx] using hval

theorem fixUnpairedConst_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x : ℕ) (hx : x ∈ S.unpairedParams) (c : ZMod 2) :
    let S' := S.fixUnpairedConst x hx c
    S'.ComputesOnPairs f ∧
    S'.params.card + 1 = S.params.card ∧
    S'.numPairs = S.numPairs ∧
    S'.effDim + 1 = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.usedUnpairedParams ⊆ S.usedUnpairedParams.erase x ∧
    (x ∈ S.usedUnpairedParams → S'.potential + 5 ≤ S.potential) ∧
    S'.potential ≤ S.potential ∧
    S'.stepMeasure < S.stepMeasure := by
  intro S'
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not_paired : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hx_not_aux : x ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hx_param
  let extU : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun u' p => if p = x then c else u' p
  have hsolve :
      ∀ u' : ℕ → ZMod 2, S'.solveAux u' = S.solveAux (extU u') := by
    intro u'
    symm
    apply S'.solveAux_unique u' (S.solveAux (extU u'))
    · exact (S.solveAux_spec (extU u')).1
    · intro e he
      have hsame_aux :
          substEqTerms x none (S.eqTerms e) ∩ S.auxVars = S.eqTerms e ∩ S.auxVars := by
        ext z
        simp only [substEqTerms, Finset.mem_inter]
        by_cases hxin : x ∈ S.eqTerms e
        · simp only [hxin, ↓reduceIte, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hze⟩, hza⟩; exact ⟨hze, hza⟩
          · rintro ⟨hze, hza⟩; exact ⟨⟨fun hzx => hx_not_aux (hzx ▸ hza), hze⟩, hza⟩
        · simp [hxin]
      have hsame_param :
          substEqTerms x none (S.eqTerms e) ∩ (S.params.erase x) =
          (S.eqTerms e ∩ S.params).erase x := by
        ext z
        simp only [substEqTerms, Finset.mem_inter, Finset.mem_erase]
        by_cases hxin : x ∈ S.eqTerms e
        · simp only [hxin, ↓reduceIte, Finset.mem_erase]
          tauto
        · simp only [hxin, ↓reduceIte]
          tauto
      change (∑ z ∈ substEqTerms x none (S.eqTerms e) ∩ S.auxVars, S.solveAux (extU u') z) =
        substEqRhs x c (S.eqTerms e) (S.eqRhs e) +
          ∑ p ∈ substEqTerms x none (S.eqTerms e) ∩ (S.params.erase x), u' p
      rw [hsame_aux, hsame_param, (S.solveAux_spec (extU u')).2 e he]
      unfold substEqRhs
      by_cases hxin : x ∈ S.eqTerms e
      · simp only [hxin, ↓reduceIte]
        have hx_inter : x ∈ S.eqTerms e ∩ S.params := Finset.mem_inter.mpr ⟨hxin, hx_param⟩
        conv_lhs =>
          arg 2
          rw [← Finset.insert_erase hx_inter, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hext_x : extU u' x = c := by simp [extU]
        have hext_er :
            (∑ p ∈ (S.eqTerms e ∩ S.params).erase x, extU u' p) =
            ∑ p ∈ (S.eqTerms e ∩ S.params).erase x, u' p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp [extU, (Finset.mem_erase.mp hp).1]
        rw [hext_x, hext_er]
        ring
      · simp only [hxin, ↓reduceIte]
        have hx_not_inter : x ∉ S.eqTerms e ∩ S.params := fun h =>
          hxin (Finset.mem_inter.mp h).1
        rw [Finset.erase_eq_of_notMem hx_not_inter]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpne : p ≠ x := fun h => hx_not_inter (h ▸ hp)
        simp [extU, hpne]
  have hbase_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ (S.params.erase x) ∪ S.auxVars →
        S'.evalVar u' z = S.evalVar (extU u') z := by
    intro u' z hz
    rcases Finset.mem_union.mp hz with hzp | hza
    · rw [S'.evalVar_param u' hzp, S.evalVar_param _ (Finset.erase_subset _ _ hzp)]
      simp [extU, (Finset.mem_erase.mp hzp).1]
    · rw [S'.evalVar_aux u' hza, S.evalVar_aux _ hza, hsolve u']
  have hgate_eval :
      ∀ (u' : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S'.evalVar u' g = S.evalVar (extU u') g := by
    intro u' h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S'.evalVar_gate u' hg, S.evalVar_gate _ hg]
      change (rerouteSemiGate x none c (S.gates g)).op
          (S'.evalOpt u' (rerouteSemiGate x none c (S.gates g)).left)
          (S'.evalOpt u' (rerouteSemiGate x none c (S.gates g)).right) =
        (S.gates g).op (S.evalOpt (extU u') (S.gates g).left)
          (S.evalOpt (extU u') (S.gates g).right)
      have hl_val :
          (if (S.gates g).left = some x then S'.evalOpt u' none + c
           else S'.evalOpt u' (S.gates g).left) =
          S.evalOpt (extU u') (S.gates g).left := by
        by_cases heq : (S.gates g).left = some x
        · simp only [heq, ↓reduceIte, evalOpt, zero_add]
          rw [S.evalVar_param _ hx_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hl : (S.gates g).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ x := fun h => heq (by simpa [h] using hl)
              rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      have hr_val :
          (if (S.gates g).right = some x then S'.evalOpt u' none + c
           else S'.evalOpt u' (S.gates g).right) =
          S.evalOpt (extU u') (S.gates g).right := by
        by_cases heq : (S.gates g).right = some x
        · simp only [heq, ↓reduceIte, evalOpt, zero_add]
          rw [S.evalVar_param _ hx_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hr : (S.gates g).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ x := fun h => heq (by simpa [h] using hr)
              rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
      unfold rerouteSemiGate
      dsimp only
      have hl_simp :
          (if (S.gates g).left = some x then
             S'.evalOpt u' (if (S.gates g).left = some x then none else (S.gates g).left) + c
           else S'.evalOpt u' (if (S.gates g).left = some x then none else (S.gates g).left)) =
          (if (S.gates g).left = some x then S'.evalOpt u' none + c
           else S'.evalOpt u' (S.gates g).left) := by
        split_ifs <;> rfl
      have hr_simp :
          (if (S.gates g).right = some x then
             S'.evalOpt u' (if (S.gates g).right = some x then none else (S.gates g).right) + c
           else S'.evalOpt u' (if (S.gates g).right = some x then none else (S.gates g).right)) =
          (if (S.gates g).right = some x then S'.evalOpt u' none + c
           else S'.evalOpt u' (S.gates g).right) := by
        split_ifs <;> rfl
      rw [hl_simp, hr_simp, hl_val, hr_val]
  have hcomp' : S'.ComputesOnPairs f := by
    intro u' hu'
    have hu_zero : S.inPairZeroSet (extU u') := by
      intro p hp
      have hpne : p ≠ x := fun h => hx_not_paired (h ▸ hp)
      have hr : S.partner p ∈ S.pairedVars := S.partner_mem p hp
      have hrne : S.partner p ≠ x := fun h => hx_not_paired (h ▸ hr)
      simp only [extU, hpne, hrne, ↓reduceIte]
      exact hu' p hp
    have hphi_eq : S'.phi u' = S.phi (extU u') := by
      ext i
      simp only [S', fixUnpairedConst, phi, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      have hext_x : extU u' x = c := by simp [extU]
      have hext_er :
          (∑ p ∈ S.params.erase x, extU u' p * S.phiCoeff p i) =
          ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [extU, (Finset.mem_erase.mp hp).1]
      rw [hext_x, hext_er]
      ring
    rw [hphi_eq, ← hcomp (extU u') hu_zero]
    unfold eval
    change S'.evalOpt u' (rerouteSemiOutput x none c S.output).wire +
        (rerouteSemiOutput x none c S.output).neg =
      S.evalOpt (extU u') S.output.wire + S.output.neg
    unfold rerouteSemiOutput
    by_cases hout : S.output.wire = some x
    · simp only [hout, ↓reduceIte, evalOpt, zero_add]
      rw [S.evalVar_param _ hx_param]
      simp only [extU, ↓reduceIte]
      ring
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hwne : w ≠ x := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · rcases Finset.mem_union.mp hwb with hwp | hwa
            · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
            · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
          · exact hgate_eval u' (S.topo w) w hwg rfl
  have hp_card : S'.params.card + 1 = S.params.card := Finset.card_erase_add_one hx_param
  have hnumPairs : S'.numPairs = S.numPairs := rfl
  have hhalf_sub : S.halfPairs ⊆ S.params.erase x := by
    intro p hp
    have hp_paired : p ∈ S.pairedVars := (Finset.mem_filter.mp hp).1
    exact Finset.mem_erase.mpr ⟨fun hpx => hx_not_paired (hpx ▸ hp_paired), S.paired_sub hp_paired⟩
  have hpairs_le : S.numPairs ≤ (S.params.erase x).card := Finset.card_le_card hhalf_sub
  have her_card : (S.params.erase x).card + 1 = S.params.card := Finset.card_erase_add_one hx_param
  have heff : S'.effDim + 1 = S.effDim := by
    unfold effDim
    rw [hnumPairs]
    change (S.params.erase x).card - S.numPairs + 1 = S.params.card - S.numPairs
    omega
  have hsize : S'.semiSize = S.semiSize := rfl
  have hused : S'.usedUnpairedParams ⊆ S.usedUnpairedParams.erase x := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    rcases Finset.mem_sdiff.mp hp_unp with ⟨hp_er, hp_not_paired⟩
    rcases Finset.mem_erase.mp hp_er with ⟨hpx, hp_param⟩
    refine Finset.mem_erase.mpr ⟨hpx, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hp_param, hp_not_paired⟩, ?_⟩⟩
    have heq_sub : S'.eqChildren p ⊆ S.eqChildren p := by
      intro e he_ch
      rcases Finset.mem_filter.mp he_ch with ⟨he_id, hp_in⟩
      refine Finset.mem_filter.mpr ⟨he_id, ?_⟩
      dsimp only [S', fixUnpairedConst] at hp_in
      unfold substEqTerms at hp_in
      by_cases hxin : x ∈ S.eqTerms e
      · simp only [hxin, ↓reduceIte] at hp_in
        exact Finset.erase_subset _ _ hp_in
      · simpa [hxin] using hp_in
    have hgate_sub : S'.gateChildren p ⊆ S.gateChildren p := by
      intro g hg_ch
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr⟩
      refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
      dsimp [S', fixUnpairedConst, rerouteSemiGate] at hlr
      rcases hlr with hl | hr
      · by_cases hx_l : (S.gates g).left = some x
        · simp [hx_l] at hl
        · simp only [hx_l, ↓reduceIte] at hl
          exact Or.inl hl
      · by_cases hx_r : (S.gates g).right = some x
        · simp [hx_r] at hr
        · simp only [hx_r, ↓reduceIte] at hr
          exact Or.inr hr
    have h₁ := Finset.card_le_card heq_sub
    have h₂ := Finset.card_le_card hgate_sub
    unfold varDeg at hp_deg ⊢
    omega
  have hpot_used : x ∈ S.usedUnpairedParams → S'.potential + 5 ≤ S.potential := by
    intro hx_used
    have hcard_le := Finset.card_le_card hused
    have her := Finset.card_erase_add_one hx_used
    unfold potential
    rw [hsize, hnumPairs]
    omega
  have hpot_le : S'.potential ≤ S.potential := by
    have hcard_le := Finset.card_le_card
      (Finset.Subset.trans hused (Finset.erase_subset _ _))
    unfold potential
    rw [hsize, hnumPairs]
    omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    have hg_card : S'.gateVars.card = S.gateVars.card := rfl
    unfold stepMeasure
    omega
  exact ⟨hcomp', hp_card, hnumPairs, heff, hsize, hused, hpot_used, hpot_le, hmeas⟩

/-- Removing a partner pair `{p, partner p}` from `S.pairedVars` removes `min p (partner p)` from
`S.halfPairs` and decreases `numPairs` by `1`. -/
lemma halfPairs_erase_pair_card {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    (((S.pairedVars.erase p).erase (S.partner p)).filter
      fun q => q < S.partner q).card + 1 = S.numPairs := by
  let r := S.partner p
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_inv : S.partner r = p := S.partner_invol p hp
  have hne : r ≠ p := S.partner_ne p hp
  let m := min p r
  have hm_in : m ∈ S.halfPairs := by
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · have hm_eq : m = p := Nat.min_eq_left (le_of_lt hlt)
      rw [hm_eq]
      exact Finset.mem_filter.mpr ⟨hp, hlt⟩
    · have hm_eq : m = r := Nat.min_eq_right (le_of_lt hgt)
      rw [hm_eq]
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [hr_inv]
      exact hgt
  have hset_eq :
      (((S.pairedVars.erase p).erase r).filter fun q => q < S.partner q) =
      S.halfPairs.erase m := by
    ext q
    simp only [halfPairs, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hqr, hqp, hq_in⟩, hlt⟩
      refine ⟨?_, hq_in, hlt⟩
      intro hqm
      rcases min_choice p r with hmp | hmr
      · exact hqp (hqm.trans hmp)
      · exact hqr (hqm.trans hmr)
    · rintro ⟨hqm, hq_in, hlt⟩
      refine ⟨⟨?_, ?_, hq_in⟩, hlt⟩
      · intro hqr
        subst hqr
        rw [hr_inv] at hlt
        exact hqm (Nat.min_eq_right (le_of_lt hlt)).symm
      · intro hqp
        subst hqp
        exact hqm (Nat.min_eq_left (le_of_lt hlt)).symm
  rw [hset_eq]
  exact Finset.card_erase_add_one hm_in

/-- **`PF` Zero-Branch (`p ← 0` for `p ∈ S.pairedVars`, Mishra–Santhanam Rev 1 §2.4)**:
Fixes paired parameter `p` to `0` and dissolves pair `{p, partner p}`, decreasing `params.card` and
`numPairs` by `1`, preserving `effDim` and `semiSize`, strictly decreasing `stepMeasure`, and leaving
`partner p` as the only potentially newly unpaired parameter. -/
def fixPairedZero {n : ℕ} (S : FairSemiCircuit n)
    (p : ℕ) (hp : p ∈ S.pairedVars) : FairSemiCircuit n where
  params := S.params.erase p
  pairedVars := (S.pairedVars.erase p).erase (S.partner p)
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := fun e => substEqTerms p none (S.eqTerms e)
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun g => rerouteSemiGate p none 0 (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput p none 0 S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_aux
  disj_params_gates := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨_, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hqp, hq_paired⟩
    exact Finset.mem_erase.mpr ⟨hqp, S.paired_sub hq_paired⟩
  partner_mem := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqr, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hqp, hq_paired⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, S.partner_mem q hq_paired⟩⟩
    · intro hpart_r
      have hinv := congrArg S.partner hpart_r
      rw [S.partner_invol q hq_paired, S.partner_invol p hp] at hinv
      exact hqp hinv
    · intro hpart_p
      have hinv := congrArg S.partner hpart_p
      rw [S.partner_invol q hq_paired] at hinv
      exact hqr hinv
  partner_invol := fun q hq =>
    S.partner_invol q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hq))
  partner_ne := fun q hq =>
    S.partner_ne q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hq))
  eq_card := S.eq_card
  eqTerms_sub := by
    intro e he z hz
    have hsub := substEqTerms_subset (target := none) (S := S.params ∪ S.auxVars) (by simp)
      (S.eqTerms_sub e he) hz
    rcases Finset.mem_erase.mp hsub with ⟨hzp, hun⟩
    rcases Finset.mem_union.mp hun with hzp_in | hza
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzp, hzp_in⟩)
    · exact Finset.mem_union_right _ hza
  eqTerms_card := fun e he => substEqTerms_card_le (S.eqTerms_card e he)
  homog_uniq := by
    have hp_param : p ∈ S.params := S.paired_sub hp
    have hp_not_aux : p ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hp_param
    intro v hv_supp hv_eq
    apply S.homog_uniq v hv_supp
    intro e he
    have hsame : substEqTerms p none (S.eqTerms e) ∩ S.auxVars = S.eqTerms e ∩ S.auxVars := by
      ext z
      simp only [substEqTerms, Finset.mem_inter]
      by_cases hpin : p ∈ S.eqTerms e
      · simp only [hpin, ↓reduceIte, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hze⟩, hza⟩; exact ⟨hze, hza⟩
        · rintro ⟨hze, hza⟩; exact ⟨⟨fun hzp => hp_not_aux (hzp ▸ hza), hze⟩, hza⟩
      · simp [hpin]
    rw [← hsame]
    exact hv_eq e he
  gate_left_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).left = some p
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_left_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  gate_right_valid := by
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).right = some p
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_right_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  output_valid := by
    intro v hv
    dsimp [rerouteSemiOutput] at hv
    by_cases heq : S.output.wire = some p
    · simp [heq] at hv
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases Finset.mem_union.mp (S.output_valid v hv) with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  phi_inj := by
    have hp_param : p ∈ S.params := S.paired_sub hp
    intro ua ub hua hub heq
    have hphi_ext :
        ∀ (u' : ℕ → ZMod 2), (∀ z, z ∉ S.params.erase p → u' z = 0) →
          S.phiConst + (∑ z ∈ S.params.erase p, u' z • S.phiCoeff z) = S.phi u' := by
      intro u' hu'
      have hup0 : u' p = 0 := hu' p (Finset.notMem_erase _ _)
      ext i
      simp only [phi, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Finset.insert_erase hp_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _), hup0, zero_mul, zero_add]
    have hua_supp : ∀ z, z ∉ S.params → ua z = 0 :=
      fun z hz => hua z (fun h => hz (Finset.erase_subset _ _ h))
    have hub_supp : ∀ z, z ∉ S.params → ub z = 0 :=
      fun z hz => hub z (fun h => hz (Finset.erase_subset _ _ h))
    rw [hphi_ext ua hua, hphi_ext ub hub] at heq
    exact S.phi_inj ua ub hua_supp hub_supp heq

theorem fixPairedZero_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (p : ℕ) (hp : p ∈ S.pairedVars) :
    let S' := S.fixPairedZero p hp
    S'.ComputesOnPairs f ∧
    S'.params.card + 1 = S.params.card ∧
    S'.numPairs + 1 = S.numPairs ∧
    S'.effDim = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.unpairedParams = insert (S.partner p) S.unpairedParams ∧
    (∀ z, S'.varDeg z ≤ S.varDeg z) ∧
    S'.usedUnpairedParams ⊆ insert (S.partner p) S.usedUnpairedParams ∧
    S'.stepMeasure < S.stepMeasure := by
  intro S'
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hp_not_aux : p ∉ S.auxVars := Finset.disjoint_left.mp S.disj_params_aux hp_param
  let r := S.partner p
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_param : r ∈ S.params := S.paired_sub hr
  have hr_inv : S.partner r = p := S.partner_invol p hp
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  let extU : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun u' z => if z = p then 0 else u' z
  have hsolve :
      ∀ u' : ℕ → ZMod 2, S'.solveAux u' = S.solveAux (extU u') := by
    intro u'
    symm
    apply S'.solveAux_unique u' (S.solveAux (extU u'))
    · exact (S.solveAux_spec (extU u')).1
    · intro e he
      have hsame_aux :
          substEqTerms p none (S.eqTerms e) ∩ S.auxVars = S.eqTerms e ∩ S.auxVars := by
        ext z
        simp only [substEqTerms, Finset.mem_inter]
        by_cases hpin : p ∈ S.eqTerms e
        · simp only [hpin, ↓reduceIte, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hze⟩, hza⟩; exact ⟨hze, hza⟩
          · rintro ⟨hze, hza⟩; exact ⟨⟨fun hzp => hp_not_aux (hzp ▸ hza), hze⟩, hza⟩
        · simp [hpin]
      have hsame_param :
          substEqTerms p none (S.eqTerms e) ∩ (S.params.erase p) =
          (S.eqTerms e ∩ S.params).erase p := by
        ext z
        simp only [substEqTerms, Finset.mem_inter, Finset.mem_erase]
        by_cases hpin : p ∈ S.eqTerms e <;> simp [hpin] <;> tauto
      change (∑ z ∈ substEqTerms p none (S.eqTerms e) ∩ S.auxVars, S.solveAux (extU u') z) =
        S.eqRhs e + ∑ q ∈ substEqTerms p none (S.eqTerms e) ∩ (S.params.erase p), u' q
      rw [hsame_aux, hsame_param, (S.solveAux_spec (extU u')).2 e he]
      congr 1
      by_cases hpin : p ∈ S.eqTerms e
      · have hp_inter : p ∈ S.eqTerms e ∩ S.params := Finset.mem_inter.mpr ⟨hpin, hp_param⟩
        conv_lhs => rw [← Finset.insert_erase hp_inter]
        rw [Finset.sum_insert (Finset.notMem_erase _ _)]
        have hext_p : extU u' p = 0 := by simp [extU]
        rw [hext_p, zero_add]
        refine Finset.sum_congr rfl fun q hq => ?_
        simp [extU, (Finset.mem_erase.mp hq).1]
      · have hp_not_inter : p ∉ S.eqTerms e ∩ S.params := fun h =>
          hpin (Finset.mem_inter.mp h).1
        rw [Finset.erase_eq_of_notMem hp_not_inter]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqne : q ≠ p := fun h => hp_not_inter (h ▸ hq)
        simp [extU, hqne]
  have hbase_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ (S.params.erase p) ∪ S.auxVars →
        S'.evalVar u' z = S.evalVar (extU u') z := by
    intro u' z hz
    rcases Finset.mem_union.mp hz with hzp | hza
    · rw [S'.evalVar_param u' hzp, S.evalVar_param _ (Finset.erase_subset _ _ hzp)]
      simp [extU, (Finset.mem_erase.mp hzp).1]
    · rw [S'.evalVar_aux u' hza, S.evalVar_aux _ hza, hsolve u']
  have hgate_eval :
      ∀ (u' : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S'.evalVar u' g = S.evalVar (extU u') g := by
    intro u' h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S'.evalVar_gate u' hg, S.evalVar_gate _ hg]
      change (rerouteSemiGate p none 0 (S.gates g)).op
          (S'.evalOpt u' (rerouteSemiGate p none 0 (S.gates g)).left)
          (S'.evalOpt u' (rerouteSemiGate p none 0 (S.gates g)).right) =
        (S.gates g).op (S.evalOpt (extU u') (S.gates g).left)
          (S.evalOpt (extU u') (S.gates g).right)
      have hl_val :
          (if (S.gates g).left = some p then S'.evalOpt u' none + 0
           else S'.evalOpt u' (S.gates g).left) =
          S.evalOpt (extU u') (S.gates g).left := by
        by_cases heq : (S.gates g).left = some p
        · simp only [heq, ↓reduceIte, evalOpt, add_zero]
          rw [S.evalVar_param _ hp_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hl : (S.gates g).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ p := fun h => heq (by simpa [h] using hl)
              rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      have hr_val :
          (if (S.gates g).right = some p then S'.evalOpt u' none + 0
           else S'.evalOpt u' (S.gates g).right) =
          S.evalOpt (extU u') (S.gates g).right := by
        by_cases heq : (S.gates g).right = some p
        · simp only [heq, ↓reduceIte, evalOpt, add_zero]
          rw [S.evalVar_param _ hp_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hr : (S.gates g).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ p := fun h => heq (by simpa [h] using hr)
              rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
      unfold rerouteSemiGate
      dsimp only
      have hl_simp :
          (if (S.gates g).left = some p then
             S'.evalOpt u' (if (S.gates g).left = some p then none else (S.gates g).left) + 0
           else S'.evalOpt u' (if (S.gates g).left = some p then none else (S.gates g).left)) =
          (if (S.gates g).left = some p then S'.evalOpt u' none + 0
           else S'.evalOpt u' (S.gates g).left) := by
        split_ifs <;> rfl
      have hr_simp :
          (if (S.gates g).right = some p then
             S'.evalOpt u' (if (S.gates g).right = some p then none else (S.gates g).right) + 0
           else S'.evalOpt u' (if (S.gates g).right = some p then none else (S.gates g).right)) =
          (if (S.gates g).right = some p then S'.evalOpt u' none + 0
           else S'.evalOpt u' (S.gates g).right) := by
        split_ifs <;> rfl
      rw [hl_simp, hr_simp, hl_val, hr_val]
  have hcomp' : S'.ComputesOnPairs f := by
    intro u' hu'
    have hu_zero : S.inPairZeroSet (extU u') := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp [extU]
      · by_cases hqr : q = r
        · subst hqr
          rw [hr_inv]
          simp [extU]
        · have hq_new : q ∈ (S.pairedVars.erase p).erase r :=
            Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
          have hpart_new : S.partner q ∈ (S.pairedVars.erase p).erase r :=
            S'.partner_mem q hq_new
          have hpart_ne_p : S.partner q ≠ p :=
            (Finset.mem_erase.mp (Finset.erase_subset _ _ hpart_new)).1
          simp only [extU, hqp, hpart_ne_p, ↓reduceIte]
          exact hu' q hq_new
    have hphi_eq : S'.phi u' = S.phi (extU u') := by
      ext i
      simp only [S', fixPairedZero, phi, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← Finset.insert_erase hp_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      have hext_p : extU u' p = 0 := by simp [extU]
      rw [hext_p, zero_mul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [extU, (Finset.mem_erase.mp hq).1]
    rw [hphi_eq, ← hcomp (extU u') hu_zero]
    unfold eval
    change S'.evalOpt u' (rerouteSemiOutput p none 0 S.output).wire +
        (rerouteSemiOutput p none 0 S.output).neg =
      S.evalOpt (extU u') S.output.wire + S.output.neg
    unfold rerouteSemiOutput
    by_cases hout : S.output.wire = some p
    · simp only [hout, ↓reduceIte, evalOpt, add_zero]
      rw [S.evalVar_param _ hp_param]
      simp [extU]
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hwne : w ≠ p := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · rcases Finset.mem_union.mp hwb with hwp | hwa
            · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
            · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
          · exact hgate_eval u' (S.topo w) w hwg rfl
  have hp_card : S'.params.card + 1 = S.params.card := Finset.card_erase_add_one hp_param
  have hnumPairs : S'.numPairs + 1 = S.numPairs := S.halfPairs_erase_pair_card hp
  have hpairs_le : S'.numPairs ≤ S'.params.card := Finset.card_le_card S'.halfPairs_subset_params
  have heff : S'.effDim = S.effDim := by
    unfold effDim
    omega
  have hsize : S'.semiSize = S.semiSize := rfl
  have hunp_eq : S'.unpairedParams = insert r S.unpairedParams := by
    ext z
    simp only [S', fixPairedZero, unpairedParams, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨hzp, hz_param⟩, hnot_paired⟩
      by_cases hzr : z = r
      · exact Or.inl hzr
      · refine Or.inr ⟨hz_param, fun hz_paired => hnot_paired ⟨hzr, hzp, hz_paired⟩⟩
    · rintro (rfl | ⟨hz_param, hz_not_paired⟩)
      · exact ⟨⟨hr_ne_p, hr_param⟩, fun h => h.1 rfl⟩
      · refine ⟨⟨fun hzp => hz_not_paired (hzp ▸ hp), hz_param⟩, ?_⟩
        rintro ⟨_, _, hz_paired⟩
        exact hz_not_paired hz_paired
  have hdeg_le : ∀ z, S'.varDeg z ≤ S.varDeg z := by
    intro z
    have heq_sub : S'.eqChildren z ⊆ S.eqChildren z := by
      intro e he_ch
      rcases Finset.mem_filter.mp he_ch with ⟨he_id, hz_in⟩
      refine Finset.mem_filter.mpr ⟨he_id, ?_⟩
      dsimp only [S', fixPairedZero] at hz_in
      unfold substEqTerms at hz_in
      by_cases hpin : p ∈ S.eqTerms e
      · simp only [hpin, ↓reduceIte] at hz_in
        exact Finset.erase_subset _ _ hz_in
      · simpa [hpin] using hz_in
    have hgate_sub : S'.gateChildren z ⊆ S.gateChildren z := by
      intro g hg_ch
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr⟩
      refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
      dsimp [S', fixPairedZero, rerouteSemiGate] at hlr
      rcases hlr with hl | hr_side
      · by_cases hp_l : (S.gates g).left = some p
        · simp [hp_l] at hl
        · simp only [hp_l, ↓reduceIte] at hl
          exact Or.inl hl
      · by_cases hp_r : (S.gates g).right = some p
        · simp [hp_r] at hr_side
        · simp only [hp_r, ↓reduceIte] at hr_side
          exact Or.inr hr_side
    have h₁ := Finset.card_le_card heq_sub
    have h₂ := Finset.card_le_card hgate_sub
    unfold varDeg
    omega
  have hused : S'.usedUnpairedParams ⊆ insert r S.usedUnpairedParams := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_unp, hz_deg⟩
    rw [hunp_eq] at hz_unp
    rcases Finset.mem_insert.mp hz_unp with rfl | hz_old
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨hz_old, ?_⟩
      have hle := hdeg_le z
      omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    have hg_card : S'.gateVars.card = S.gateVars.card := rfl
    unfold stepMeasure
    omega
  exact ⟨hcomp', hp_card, hnumPairs, heff, hsize, hunp_eq, hdeg_le, hused, hmeas⟩
/-- **`PF` Complement-Branch (`p ← partner p + 1` for `p ∈ S.pairedVars`, Mishra–Santhanam Rev 1 §2.4)**:
Substitutes `p` by `partner p + 1` and dissolves pair `{p, partner p}`, decreasing `params.card`
and `numPairs` by `1`, preserving `effDim` and `semiSize`, strictly decreasing `stepMeasure`, and
leaving `varDeg z` unchanged for every parameter `z ∉ {p, partner p}`. -/
def fixPairedComplement {n : ℕ} (S : FairSemiCircuit n)
    (p : ℕ) (hp : p ∈ S.pairedVars) : FairSemiCircuit n where
  params := S.params.erase p
  pairedVars := (S.pairedVars.erase p).erase (S.partner p)
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := fun e => substEqTerms p (some (S.partner p)) (S.eqTerms e)
  eqRhs := fun e => substEqRhs p 1 (S.eqTerms e) (S.eqRhs e)
  gateVars := S.gateVars
  gates := fun g => rerouteSemiGate p (some (S.partner p)) 1 (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput p (some (S.partner p)) 1 S.output
  phiConst := S.phiConst + S.phiCoeff p
  phiCoeff := fun z =>
    if z = S.partner p then S.phiCoeff (S.partner p) + S.phiCoeff p else S.phiCoeff z
  disj_params_aux := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_aux
  disj_params_gates := Disjoint.mono_left (Finset.erase_subset _ _) S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨_, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hqp, hq_paired⟩
    exact Finset.mem_erase.mpr ⟨hqp, S.paired_sub hq_paired⟩
  partner_mem := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hqr, hq_er⟩
    rcases Finset.mem_erase.mp hq_er with ⟨hqp, hq_paired⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, S.partner_mem q hq_paired⟩⟩
    · intro hpart_r
      have hinv := congrArg S.partner hpart_r
      rw [S.partner_invol q hq_paired, S.partner_invol p hp] at hinv
      exact hqp hinv
    · intro hpart_p
      have hinv := congrArg S.partner hpart_p
      rw [S.partner_invol q hq_paired] at hinv
      exact hqr hinv
  partner_invol := fun q hq =>
    S.partner_invol q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hq))
  partner_ne := fun q hq =>
    S.partner_ne q (Finset.erase_subset _ _ (Finset.erase_subset _ _ hq))
  eq_card := S.eq_card
  eqTerms_sub := by
    have hr_param : S.partner p ∈ S.params := S.paired_sub (S.partner_mem p hp)
    have hr_ne_p : S.partner p ≠ p := S.partner_ne p hp
    have ht_mem : ∀ w ∈ (some (S.partner p) : Option ℕ), w ∈ (S.params ∪ S.auxVars).erase p := by
      intro w hw
      simp only [Option.mem_def, Option.some.injEq] at hw
      subst hw
      exact Finset.mem_erase.mpr ⟨hr_ne_p, Finset.mem_union_left _ hr_param⟩
    intro e he z hz
    rcases Finset.mem_erase.mp (substEqTerms_subset ht_mem (S.eqTerms_sub e he) hz) with
      ⟨hzp, hun⟩
    rcases Finset.mem_union.mp hun with hzp_in | hza
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzp, hzp_in⟩)
    · exact Finset.mem_union_right _ hza
  eqTerms_card := fun e he => substEqTerms_card_le (S.eqTerms_card e he)
  homog_uniq := by
    have hp_not_aux : p ∉ S.auxVars :=
      Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hp)
    have hr_not_aux : S.partner p ∉ S.auxVars :=
      Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub (S.partner_mem p hp))
    intro v hv_supp hv_eq
    apply S.homog_uniq v hv_supp
    intro e he
    have hsame :
        substEqTerms p (some (S.partner p)) (S.eqTerms e) ∩ S.auxVars =
        S.eqTerms e ∩ S.auxVars := by
      ext z
      simp only [substEqTerms, Finset.mem_inter]
      by_cases hpin : p ∈ S.eqTerms e
      · simp only [hpin, ↓reduceIte]
        by_cases hrin : S.partner p ∈ (S.eqTerms e).erase p
        · simp only [hrin, ↓reduceIte, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, _, hze⟩, hza⟩; exact ⟨hze, hza⟩
          · rintro ⟨hze, hza⟩
            exact ⟨⟨fun hzr => hr_not_aux (hzr ▸ hza),
              fun hzp => hp_not_aux (hzp ▸ hza), hze⟩, hza⟩
        · simp only [hrin, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hzr | ⟨_, hze⟩, hza⟩
            · exact (hr_not_aux (hzr ▸ hza)).elim
            · exact ⟨hze, hza⟩
          · rintro ⟨hze, hza⟩
            exact ⟨Or.inr ⟨fun hzp => hp_not_aux (hzp ▸ hza), hze⟩, hza⟩
      · simp [hpin]
    rw [← hsame]
    exact hv_eq e he
  gate_left_valid := by
    have hr_er : S.partner p ∈ S.params.erase p :=
      Finset.mem_erase.mpr ⟨S.partner_ne p hp, S.paired_sub (S.partner_mem p hp)⟩
    have hr_not_gate : S.partner p ∉ S.gateVars :=
      Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub (S.partner_mem p hp))
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).left = some p
    · simp only [heq, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hr_er),
        fun hg_in => (hr_not_gate hg_in).elim⟩
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_left_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  gate_right_valid := by
    have hr_er : S.partner p ∈ S.params.erase p :=
      Finset.mem_erase.mpr ⟨S.partner_ne p hp, S.paired_sub (S.partner_mem p hp)⟩
    have hr_not_gate : S.partner p ∉ S.gateVars :=
      Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub (S.partner_mem p hp))
    intro g hg v hv
    dsimp [rerouteSemiGate] at hv
    by_cases heq : (S.gates g).right = some p
    · simp only [heq, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hr_er),
        fun hg_in => (hr_not_gate hg_in).elim⟩
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases S.gate_right_valid g hg v hv with ⟨hun, hlt⟩
      refine ⟨?_, hlt⟩
      rcases Finset.mem_union.mp hun with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  output_valid := by
    have hr_er : S.partner p ∈ S.params.erase p :=
      Finset.mem_erase.mpr ⟨S.partner_ne p hp, S.paired_sub (S.partner_mem p hp)⟩
    intro v hv
    dsimp [rerouteSemiOutput] at hv
    by_cases heq : S.output.wire = some p
    · simp only [heq, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hr_er)
    · simp only [heq, ↓reduceIte] at hv
      have hv_ne : v ≠ p := fun h => heq (h ▸ Option.mem_def.mp hv)
      rcases Finset.mem_union.mp (S.output_valid v hv) with hzb | hzg
      · rcases Finset.mem_union.mp hzb with hzp | hza
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hv_ne, hzp⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hza)
      · exact Finset.mem_union_right _ hzg
  phi_inj := by
    let r := S.partner p
    have hp_param : p ∈ S.params := S.paired_sub hp
    have hr_er : r ∈ S.params.erase p :=
      Finset.mem_erase.mpr ⟨S.partner_ne p hp, S.paired_sub (S.partner_mem p hp)⟩
    have hphi_ext :
        ∀ u' : ℕ → ZMod 2,
          (S.phiConst + S.phiCoeff p) +
            (∑ z ∈ S.params.erase p,
              u' z • (if z = r then S.phiCoeff r + S.phiCoeff p else S.phiCoeff z)) =
          S.phi (fun z => if z = p then u' r + 1 else u' z) := by
      intro u'
      ext i
      simp only [phi, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; rw [← Finset.insert_erase hr_er]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [↓reduceIte, Pi.add_apply]
      have hl_rest :
          (∑ z ∈ (S.params.erase p).erase r,
            u' z * (if z = r then S.phiCoeff r + S.phiCoeff p else S.phiCoeff z) i) =
          ∑ z ∈ (S.params.erase p).erase r, u' z * S.phiCoeff z i := by
        refine Finset.sum_congr rfl fun z hz => ?_
        simp [(Finset.mem_erase.mp hz).1]
      rw [hl_rest]
      conv_rhs => rw [← Finset.insert_erase hp_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      conv_rhs => arg 2; arg 2; rw [← Finset.insert_erase hr_er]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      have hr_ne_p : r ≠ p := S.partner_ne p hp
      simp only [↓reduceIte, hr_ne_p]
      have hr_rest :
          (∑ z ∈ (S.params.erase p).erase r,
            (if z = p then u' r + 1 else u' z) * S.phiCoeff z i) =
          ∑ z ∈ (S.params.erase p).erase r, u' z * S.phiCoeff z i := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ hz)).1
        simp [hzp]
      rw [hr_rest]
      ring
    intro ua ub hua hub heq
    let extA : ℕ → ZMod 2 := fun z => if z = p then ua r + 1 else ua z
    let extB : ℕ → ZMod 2 := fun z => if z = p then ub r + 1 else ub z
    have hsuppA : ∀ z, z ∉ S.params → extA z = 0 := by
      intro z hz
      have hzp : z ≠ p := fun h => hz (h ▸ hp_param)
      simp [extA, hzp, hua z (fun h => hz (Finset.erase_subset _ _ h))]
    have hsuppB : ∀ z, z ∉ S.params → extB z = 0 := by
      intro z hz
      have hzp : z ≠ p := fun h => hz (h ▸ hp_param)
      simp [extB, hzp, hub z (fun h => hz (Finset.erase_subset _ _ h))]
    rw [hphi_ext ua, hphi_ext ub] at heq
    have hext_eq := S.phi_inj extA extB hsuppA hsuppB heq
    ext z
    by_cases hzp : z = p
    · subst hzp
      rw [hua z (Finset.notMem_erase _ _), hub z (Finset.notMem_erase _ _)]
    · have hval := congrFun hext_eq z
      simpa [extA, extB, hzp] using hval

theorem fixPairedComplement_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (p : ℕ) (hp : p ∈ S.pairedVars) :
    let S' := S.fixPairedComplement p hp
    S'.ComputesOnPairs f ∧
    S'.params.card + 1 = S.params.card ∧
    S'.numPairs + 1 = S.numPairs ∧
    S'.effDim = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.unpairedParams = insert (S.partner p) S.unpairedParams ∧
    S'.usedUnpairedParams ⊆ insert (S.partner p) S.usedUnpairedParams ∧
    S'.stepMeasure < S.stepMeasure := by
  intro S'
  let r := S.partner p
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_param : r ∈ S.params := S.paired_sub hr
  have hr_inv : S.partner r = p := S.partner_invol p hp
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hr_er : r ∈ S.params.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hr_param⟩
  let extU : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun u' z => if z = p then u' r + 1 else u' z
  have hsolve :
      ∀ u' : ℕ → ZMod 2, S'.solveAux u' = S.solveAux (extU u') := by
    intro u'
    symm
    apply S'.solveAux_unique u' (S.solveAux (extU u'))
    · exact (S.solveAux_spec (extU u')).1
    · intro e he
      let fullOld : ℕ → ZMod 2 := fun k =>
        if k ∈ S.params then extU u' k else S.solveAux (extU u') k
      have hfull_e := S.solveAux_full_eq (extU u') he
      have hsrc : fullOld p = optVal fullOld (some r) + 1 := by
        simp [fullOld, optVal, hp_param, hr_param, extU, hr_ne_p]
      have htarget_ne : ∀ w ∈ (some r : Option ℕ), w ≠ p := by
        intro w hw
        simp only [Option.mem_def, Option.some.injEq] at hw
        subst hw
        exact hr_ne_p
      have hsubst := (sum_substEqTerms_eq htarget_ne (S.eqTerms e) (S.eqRhs e)
        fullOld hsrc).mpr hfull_e
      have hsub_e' := S'.eqTerms_sub e he
      have hunion :
          (S'.eqTerms e ∩ S'.params) ∪ (S'.eqTerms e ∩ S.auxVars) = S'.eqTerms e := by
        ext k
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk
          rcases Finset.mem_union.mp (hsub_e' hk) with hkp | hka
          · exact Or.inl ⟨hk, hkp⟩
          · exact Or.inr ⟨hk, hka⟩
      have hdisj : Disjoint (S'.eqTerms e ∩ S'.params) (S'.eqTerms e ∩ S.auxVars) := by
        rw [Finset.disjoint_left]
        intro k hkp hka
        exact Finset.disjoint_left.mp S'.disj_params_aux
          (Finset.mem_inter.mp hkp).2 (Finset.mem_inter.mp hka).2
      change (∑ k ∈ S'.eqTerms e ∩ S.auxVars, S.solveAux (extU u') k) =
        S'.eqRhs e + ∑ q ∈ S'.eqTerms e ∩ S'.params, u' q
      have hsplit :
          (∑ k ∈ S'.eqTerms e, fullOld k) =
          (∑ q ∈ S'.eqTerms e ∩ S'.params, u' q) +
          (∑ k ∈ S'.eqTerms e ∩ S.auxVars, S.solveAux (extU u') k) := by
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union hdisj]
        congr 1
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hq_er : q ∈ S.params.erase p := (Finset.mem_inter.mp hq).2
          simp [fullOld, Finset.erase_subset _ _ hq_er, extU, (Finset.mem_erase.mp hq_er).1]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hnot_p : k ∉ S.params := fun hkp =>
            Finset.disjoint_left.mp S.disj_params_aux hkp (Finset.mem_inter.mp hk).2
          simp only [fullOld, hnot_p, ↓reduceIte]
      have hsubst' : (∑ k ∈ S'.eqTerms e, fullOld k) = S'.eqRhs e := hsubst
      rw [hsplit] at hsubst'
      have hadd :
          ((∑ q ∈ S'.eqTerms e ∩ S'.params, u' q) +
            ∑ k ∈ S'.eqTerms e ∩ S.auxVars, S.solveAux (extU u') k) +
            ∑ q ∈ S'.eqTerms e ∩ S'.params, u' q =
          S'.eqRhs e + ∑ q ∈ S'.eqTerms e ∩ S'.params, u' q :=
        congrArg (fun t => t + ∑ q ∈ S'.eqTerms e ∩ S'.params, u' q) hsubst'
      rw [add_comm (∑ q ∈ S'.eqTerms e ∩ S'.params, u' q),
        add_assoc, zmod_two_add_self, add_zero] at hadd
      exact hadd
  have hbase_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ (S.params.erase p) ∪ S.auxVars →
        S'.evalVar u' z = S.evalVar (extU u') z := by
    intro u' z hz
    rcases Finset.mem_union.mp hz with hzp | hza
    · rw [S'.evalVar_param u' hzp, S.evalVar_param _ (Finset.erase_subset _ _ hzp)]
      simp [extU, (Finset.mem_erase.mp hzp).1]
    · rw [S'.evalVar_aux u' hza, S.evalVar_aux _ hza, hsolve u']
  have hgate_eval :
      ∀ (u' : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S'.evalVar u' g = S.evalVar (extU u') g := by
    intro u' h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S'.evalVar_gate u' hg, S.evalVar_gate _ hg]
      change (rerouteSemiGate p (some r) 1 (S.gates g)).op
          (S'.evalOpt u' (rerouteSemiGate p (some r) 1 (S.gates g)).left)
          (S'.evalOpt u' (rerouteSemiGate p (some r) 1 (S.gates g)).right) =
        (S.gates g).op (S.evalOpt (extU u') (S.gates g).left)
          (S.evalOpt (extU u') (S.gates g).right)
      have hl_val :
          (if (S.gates g).left = some p then S'.evalOpt u' (some r) + 1
           else S'.evalOpt u' (S.gates g).left) =
          S.evalOpt (extU u') (S.gates g).left := by
        by_cases heq : (S.gates g).left = some p
        · simp only [heq, ↓reduceIte, evalOpt]
          rw [S'.evalVar_param u' hr_er, S.evalVar_param _ hp_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hl : (S.gates g).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ p := fun h => heq (by simpa [h] using hl)
              rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      have hr_val :
          (if (S.gates g).right = some p then S'.evalOpt u' (some r) + 1
           else S'.evalOpt u' (S.gates g).right) =
          S.evalOpt (extU u') (S.gates g).right := by
        by_cases heq : (S.gates g).right = some p
        · simp only [heq, ↓reduceIte, evalOpt]
          rw [S'.evalVar_param u' hr_er, S.evalVar_param _ hp_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hr_pin : (S.gates g).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ p := fun h => heq (by simpa [h] using hr_pin)
              rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr_pin).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr_pin).2 hwg) w hwg rfl
      unfold rerouteSemiGate
      dsimp only
      have hl_simp :
          (if (S.gates g).left = some p then
             S'.evalOpt u' (if (S.gates g).left = some p then some r else (S.gates g).left) + 1
           else S'.evalOpt u' (if (S.gates g).left = some p then some r else (S.gates g).left)) =
          (if (S.gates g).left = some p then S'.evalOpt u' (some r) + 1
           else S'.evalOpt u' (S.gates g).left) := by
        split_ifs <;> rfl
      have hr_simp :
          (if (S.gates g).right = some p then
             S'.evalOpt u' (if (S.gates g).right = some p then some r else (S.gates g).right) + 1
           else S'.evalOpt u' (if (S.gates g).right = some p then some r else (S.gates g).right)) =
          (if (S.gates g).right = some p then S'.evalOpt u' (some r) + 1
           else S'.evalOpt u' (S.gates g).right) := by
        split_ifs <;> rfl
      rw [hl_simp, hr_simp, hl_val, hr_val]
  have hcomp' : S'.ComputesOnPairs f := by
    have hmul_comp : ∀ b : ZMod 2, (b + 1) * b = 0 := by
      intro b; rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> decide
    intro u' hu'
    have hu_zero : S.inPairZeroSet (extU u') := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp
        have hpart_ne : S.partner q ≠ q := S.partner_ne q hq
        simp only [extU, ↓reduceIte, hpart_ne]
        exact hmul_comp (u' r)
      · by_cases hqr : q = r
        · subst hqr
          rw [hr_inv]
          simp only [extU, hqp, ↓reduceIte]
          rw [mul_comm]
          exact hmul_comp (u' r)
        · have hq_new : q ∈ (S.pairedVars.erase p).erase r :=
            Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq⟩⟩
          have hpart_new : S.partner q ∈ (S.pairedVars.erase p).erase r :=
            S'.partner_mem q hq_new
          have hpart_ne_p : S.partner q ≠ p :=
            (Finset.mem_erase.mp (Finset.erase_subset _ _ hpart_new)).1
          simp only [extU, hqp, hpart_ne_p, ↓reduceIte]
          exact hu' q hq_new
    have hphi_eq : S'.phi u' = S.phi (extU u') := by
      ext i
      simp only [S', fixPairedComplement, phi, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; rw [← Finset.insert_erase hr_er]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [r, ↓reduceIte, Pi.add_apply]
      have hl_rest :
          (∑ z ∈ (S.params.erase p).erase r,
            u' z * (if z = S.partner p then S.phiCoeff (S.partner p) + S.phiCoeff p
                    else S.phiCoeff z) i) =
          ∑ z ∈ (S.params.erase p).erase r, u' z * S.phiCoeff z i := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzr : z ≠ S.partner p := (Finset.mem_erase.mp hz).1
        simp [hzr]
      rw [hl_rest]
      conv_rhs => rw [← Finset.insert_erase hp_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      conv_rhs => arg 2; arg 2; rw [← Finset.insert_erase hr_er]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [extU, ↓reduceIte]
      have hr_ne_p' : S.partner p ≠ p := hr_ne_p
      simp only [r, hr_ne_p', ↓reduceIte]
      have hr_rest :
          (∑ z ∈ (S.params.erase p).erase (S.partner p),
            (if z = p then u' (S.partner p) + 1 else u' z) * S.phiCoeff z i) =
          ∑ z ∈ (S.params.erase p).erase (S.partner p), u' z * S.phiCoeff z i := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.erase_subset _ _ hz)).1
        simp [hzp]
      rw [hr_rest]
      ring
    rw [hphi_eq, ← hcomp (extU u') hu_zero]
    unfold eval
    change S'.evalOpt u' (rerouteSemiOutput p (some r) 1 S.output).wire +
        (rerouteSemiOutput p (some r) 1 S.output).neg =
      S.evalOpt (extU u') S.output.wire + S.output.neg
    unfold rerouteSemiOutput
    by_cases hout : S.output.wire = some p
    · simp only [hout, ↓reduceIte, evalOpt]
      rw [S'.evalVar_param u' hr_er, S.evalVar_param _ hp_param]
      simp only [extU, ↓reduceIte]
      ring
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hwne : w ≠ p := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · rcases Finset.mem_union.mp hwb with hwp | hwa
            · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
            · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
          · exact hgate_eval u' (S.topo w) w hwg rfl
  have hp_card : S'.params.card + 1 = S.params.card := Finset.card_erase_add_one hp_param
  have hnumPairs : S'.numPairs + 1 = S.numPairs := S.halfPairs_erase_pair_card hp
  have hpairs_le : S'.numPairs ≤ S'.params.card := Finset.card_le_card S'.halfPairs_subset_params
  have heff : S'.effDim = S.effDim := by
    unfold effDim
    omega
  have hsize : S'.semiSize = S.semiSize := rfl
  have hunp_eq : S'.unpairedParams = insert r S.unpairedParams := by
    ext z
    simp only [S', fixPairedComplement, unpairedParams, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨hzp, hz_param⟩, hnot_paired⟩
      by_cases hzr : z = r
      · exact Or.inl hzr
      · refine Or.inr ⟨hz_param, fun hz_paired => hnot_paired ⟨hzr, hzp, hz_paired⟩⟩
    · rintro (rfl | ⟨hz_param, hz_not_paired⟩)
      · exact ⟨⟨hr_ne_p, hr_param⟩, fun h => h.1 rfl⟩
      · refine ⟨⟨fun hzp => hz_not_paired (hzp ▸ hp), hz_param⟩, ?_⟩
        rintro ⟨_, _, hz_paired⟩
        exact hz_not_paired hz_paired
  have hused : S'.usedUnpairedParams ⊆ insert r S.usedUnpairedParams := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_unp, hz_deg⟩
    rw [hunp_eq] at hz_unp
    rcases Finset.mem_insert.mp hz_unp with rfl | hz_old
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      have hz_not_paired : z ∉ S.pairedVars := (Finset.mem_sdiff.mp hz_old).2
      have hzp : z ≠ p := fun h => hz_not_paired (h ▸ hp)
      have hzr : z ≠ r := fun h => hz_not_paired (h ▸ hr)
      have heq_sub : S'.eqChildren z ⊆ S.eqChildren z := by
        intro e he_ch
        rcases Finset.mem_filter.mp he_ch with ⟨he_id, hz_in⟩
        refine Finset.mem_filter.mpr ⟨he_id, ?_⟩
        dsimp only [S', fixPairedComplement] at hz_in
        unfold substEqTerms at hz_in
        by_cases hpin : p ∈ S.eqTerms e
        · simp only [hpin, ↓reduceIte] at hz_in
          by_cases hrin : S.partner p ∈ (S.eqTerms e).erase p
          · simp only [hrin, ↓reduceIte] at hz_in
            exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hz_in)
          · simp only [hrin, ↓reduceIte, Finset.mem_insert] at hz_in
            rcases hz_in with hzeq | hrest
            · exact (hzr hzeq).elim
            · exact Finset.erase_subset _ _ hrest
        · simpa [hpin] using hz_in
      have hgate_sub : S'.gateChildren z ⊆ S.gateChildren z := by
        intro g hg_ch
        rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr⟩
        refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
        dsimp [S', fixPairedComplement, rerouteSemiGate] at hlr
        rcases hlr with hl | hr_side
        · by_cases hp_l : (S.gates g).left = some p
          · simp only [hp_l, ↓reduceIte, Option.some.injEq] at hl
            exact (hzr hl.symm).elim
          · simp only [hp_l, ↓reduceIte] at hl
            exact Or.inl hl
        · by_cases hp_r : (S.gates g).right = some p
          · simp only [hp_r, ↓reduceIte, Option.some.injEq] at hr_side
            exact (hzr hr_side.symm).elim
          · simp only [hp_r, ↓reduceIte] at hr_side
            exact Or.inr hr_side
      have h₁ := Finset.card_le_card heq_sub
      have h₂ := Finset.card_le_card hgate_sub
      refine Finset.mem_filter.mpr ⟨hz_old, ?_⟩
      unfold varDeg at hz_deg ⊢
      omega
  have hmeas : S'.stepMeasure < S.stepMeasure := by
    have hg_card : S'.gateVars.card = S.gateVars.card := rfl
    unfold stepMeasure
    omega
  exact ⟨hcomp', hp_card, hnumPairs, heff, hsize, hunp_eq, hused, hmeas⟩

/-- **In-Place Unpaired Parameter Complementation (`x ← x + 1` for `x ∈ S.unpairedParams`)**:
Negates `x` in place across `phiConst`, `eqRhs`, `gates`, and `output`, leaving `params`,
`pairedVars`, `auxVars`, `eqIds`, `eqTerms`, `gateVars`, `varDeg`, `effDim`, `semiSize`,
`potential`, and `stepMeasure` definitionally identical. -/
def complementUnpairedParam {n : ℕ} (S : FairSemiCircuit n)
    (x : ℕ) (_hx : x ∈ S.unpairedParams) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := fun e => if x ∈ S.eqTerms e then S.eqRhs e + 1 else S.eqRhs e
  gateVars := S.gateVars
  gates := fun g =>
    let gOld := S.gates g
    { op := fun a b =>
        gOld.op (if gOld.left = some x then a + 1 else a)
                (if gOld.right = some x then b + 1 else b)
      left := gOld.left
      right := gOld.right }
  topo := S.topo
  output :=
    { wire := S.output.wire
      neg := if S.output.wire = some x then S.output.neg + 1 else S.output.neg }
  phiConst := S.phiConst + S.phiCoeff x
  phiCoeff := S.phiCoeff
  disj_params_aux := S.disj_params_aux
  disj_params_gates := S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := S.eq_card
  eqTerms_sub := S.eqTerms_sub
  eqTerms_card := S.eqTerms_card
  homog_uniq := S.homog_uniq
  gate_left_valid := S.gate_left_valid
  gate_right_valid := S.gate_right_valid
  output_valid := S.output_valid
  phi_inj := by
    have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp _hx).1
    have hphi_ext :
        ∀ u' : ℕ → ZMod 2,
          (S.phiConst + S.phiCoeff x) + (∑ p ∈ S.params, u' p • S.phiCoeff p) =
          S.phi (fun p => if p = x then u' x + 1 else u' p) := by
      intro u'
      ext i
      simp only [phi, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      conv_rhs => arg 2; rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [↓reduceIte]
      have hrest :
          (∑ p ∈ S.params.erase x, (if p = x then u' x + 1 else u' p) * S.phiCoeff p i) =
          ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [(Finset.mem_erase.mp hp).1]
      rw [hrest]
      ring
    intro ua ub hua hub heq
    let extA : ℕ → ZMod 2 := fun p => if p = x then ua x + 1 else ua p
    let extB : ℕ → ZMod 2 := fun p => if p = x then ub x + 1 else ub p
    have hsuppA : ∀ p, p ∉ S.params → extA p = 0 := by
      intro p hp
      have hpx : p ≠ x := fun h => hp (h ▸ hx_param)
      simp [extA, hpx, hua p hp]
    have hsuppB : ∀ p, p ∉ S.params → extB p = 0 := by
      intro p hp
      have hpx : p ≠ x := fun h => hp (h ▸ hx_param)
      simp [extB, hpx, hub p hp]
    rw [hphi_ext ua, hphi_ext ub] at heq
    have hext_eq := S.phi_inj extA extB hsuppA hsuppB heq
    ext p
    by_cases hpx : p = x
    · subst hpx
      have hval := congrFun hext_eq p
      dsimp [extA, extB] at hval
      simp only [↓reduceIte] at hval
      have hadd : ua p + 1 + 1 = ub p + 1 + 1 := congrArg (fun t => t + 1) hval
      rw [add_assoc, zmod_two_add_self, add_zero, add_assoc, zmod_two_add_self, add_zero] at hadd
      exact hadd
    · have hval := congrFun hext_eq p
      simpa [extA, extB, hpx] using hval

theorem complementUnpairedParam_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x : ℕ) (hx : x ∈ S.unpairedParams) :
    let S' := S.complementUnpairedParam x hx
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.potential = S.potential ∧
    S'.stepMeasure = S.stepMeasure := by
  intro S'
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not_paired : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  let extU : (ℕ → ZMod 2) → (ℕ → ZMod 2) := fun u' z => if z = x then u' x + 1 else u' z
  have hsolve :
      ∀ u' : ℕ → ZMod 2, S'.solveAux u' = S.solveAux (extU u') := by
    intro u'
    symm
    apply S'.solveAux_unique u' (S.solveAux (extU u'))
    · exact (S.solveAux_spec (extU u')).1
    · intro e he
      change (∑ z ∈ S.eqTerms e ∩ S.auxVars, S.solveAux (extU u') z) =
        (if x ∈ S.eqTerms e then S.eqRhs e + 1 else S.eqRhs e) +
          ∑ p ∈ S.eqTerms e ∩ S.params, u' p
      rw [(S.solveAux_spec (extU u')).2 e he]
      by_cases hxin : x ∈ S.eqTerms e
      · simp only [hxin, ↓reduceIte]
        have hx_inter : x ∈ S.eqTerms e ∩ S.params := Finset.mem_inter.mpr ⟨hxin, hx_param⟩
        conv_lhs =>
          arg 2
          rw [← Finset.insert_erase hx_inter, Finset.sum_insert (Finset.notMem_erase _ _)]
        conv_rhs =>
          arg 2
          rw [← Finset.insert_erase hx_inter, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hext_x : extU u' x = u' x + 1 := by simp [extU]
        have hext_er :
            (∑ p ∈ (S.eqTerms e ∩ S.params).erase x, extU u' p) =
            ∑ p ∈ (S.eqTerms e ∩ S.params).erase x, u' p := by
          refine Finset.sum_congr rfl fun p hp => ?_
          simp [extU, (Finset.mem_erase.mp hp).1]
        rw [hext_x, hext_er]
        ring
      · simp only [hxin, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpx : p ≠ x := fun h => hxin (h ▸ (Finset.mem_inter.mp hp).1)
        simp [extU, hpx]
  have hbase_eval :
      ∀ (u' : ℕ → ZMod 2) (z : ℕ), z ∈ (S.params.erase x) ∪ S.auxVars →
        S'.evalVar u' z = S.evalVar (extU u') z := by
    intro u' z hz
    rcases Finset.mem_union.mp hz with hzp | hza
    · rw [S'.evalVar_param u' (Finset.erase_subset _ _ hzp),
          S.evalVar_param _ (Finset.erase_subset _ _ hzp)]
      simp [extU, (Finset.mem_erase.mp hzp).1]
    · rw [S'.evalVar_aux u' hza, S.evalVar_aux _ hza, hsolve u']
  have hgate_eval :
      ∀ (u' : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S'.evalVar u' g = S.evalVar (extU u') g := by
    intro u' h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S'.evalVar_gate u' hg, S.evalVar_gate _ hg]
      change (S.gates g).op
          (if (S.gates g).left = some x then S'.evalOpt u' (S.gates g).left + 1
           else S'.evalOpt u' (S.gates g).left)
          (if (S.gates g).right = some x then S'.evalOpt u' (S.gates g).right + 1
           else S'.evalOpt u' (S.gates g).right) =
        (S.gates g).op (S.evalOpt (extU u') (S.gates g).left)
          (S.evalOpt (extU u') (S.gates g).right)
      congr 1
      · by_cases heq : (S.gates g).left = some x
        · simp only [heq, ↓reduceIte, evalOpt]
          rw [S'.evalVar_param u' hx_param, S.evalVar_param _ hx_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hl : (S.gates g).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ x := fun h => heq (by simpa [h] using hl)
              rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      · by_cases heq : (S.gates g).right = some x
        · simp only [heq, ↓reduceIte, evalOpt]
          rw [S'.evalVar_param u' hx_param, S.evalVar_param _ hx_param]
          simp [extU]
        · simp only [heq, ↓reduceIte]
          cases hr : (S.gates g).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hwne : w ≠ x := fun h => heq (by simpa [h] using hr)
              rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
              · rcases Finset.mem_union.mp hwb with hwp | hwa
                · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
                · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
              · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
  have hcomp' : S'.ComputesOnPairs f := by
    intro u' hu'
    have hu_zero : S.inPairZeroSet (extU u') := by
      intro p hp
      have hpx : p ≠ x := fun h => hx_not_paired (h ▸ hp)
      have hrx : S.partner p ≠ x := fun h => hx_not_paired (h ▸ S.partner_mem p hp)
      simp only [extU, hpx, hrx, ↓reduceIte]
      exact hu' p hp
    have hphi_eq : S'.phi u' = S.phi (extU u') := by
      ext i
      simp only [S', complementUnpairedParam, phi, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      conv_rhs => arg 2; rw [← Finset.insert_erase hx_param]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
      simp only [extU, ↓reduceIte]
      have hrest :
          (∑ p ∈ S.params.erase x, (if p = x then u' x + 1 else u' p) * S.phiCoeff p i) =
          ∑ p ∈ S.params.erase x, u' p * S.phiCoeff p i := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp [(Finset.mem_erase.mp hp).1]
      rw [hrest]
      ring
    rw [hphi_eq, ← hcomp (extU u') hu_zero]
    unfold eval
    change S'.evalOpt u' S.output.wire +
        (if S.output.wire = some x then S.output.neg + 1 else S.output.neg) =
      S.evalOpt (extU u') S.output.wire + S.output.neg
    by_cases hout : S.output.wire = some x
    · simp only [hout, ↓reduceIte, evalOpt]
      rw [S'.evalVar_param u' hx_param, S.evalVar_param _ hx_param]
      simp only [extU, ↓reduceIte]
      ring
    · simp only [hout, ↓reduceIte]
      congr 1
      cases hw : S.output.wire with
      | none => rfl
      | some w =>
          dsimp [evalOpt]
          have hwne : w ≠ x := fun h => hout (by simpa [h] using hw)
          rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
          · rcases Finset.mem_union.mp hwb with hwp | hwa
            · exact hbase_eval u' w (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwne, hwp⟩))
            · exact hbase_eval u' w (Finset.mem_union_right _ hwa)
          · exact hgate_eval u' (S.topo w) w hwg rfl
  exact ⟨hcomp', rfl, rfl, rfl, rfl⟩

/-- **`PC` (Adding a New Disjoint Parameter Pair `{x, y}`, Mishra–Santhanam Rev 1 §2.4)**:
Pairs two distinct unpaired parameters `x, y ∈ S.unpairedParams` (`x ≠ y`), leaving `params`,
`semiSize`, equations, gates, and `phi` unchanged while increasing `numPairs` by `1`, decreasing
`effDim` by `1`, and removing both `x` and `y` from `usedUnpairedParams`. -/
def createPair {n : ℕ} (S : FairSemiCircuit n)
    (x y : ℕ) (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams)
    (hne : x ≠ y) : FairSemiCircuit n where
  params := S.params
  pairedVars := insert x (insert y S.pairedVars)
  partner := fun z => if z = x then y else if z = y then x else S.partner z
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := S.gates
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := S.disj_params_aux
  disj_params_gates := S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · exact (Finset.mem_sdiff.mp hx).1
    · rcases Finset.mem_insert.mp hzy with rfl | hz_old
      · exact (Finset.mem_sdiff.mp hy).1
      · exact S.paired_sub hz_old
  partner_mem := by
    have hx_not : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
    have hy_not : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · simp
    · rcases Finset.mem_insert.mp hzy with rfl | hz_old
      · simp [hne.symm]
      · have hzx : z ≠ x := fun h => hx_not (h ▸ hz_old)
        have hzy' : z ≠ y := fun h => hy_not (h ▸ hz_old)
        simp only [hzx, hzy', ↓reduceIte]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (S.partner_mem z hz_old))
  partner_invol := by
    have hx_not : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
    have hy_not : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · simp [hne.symm]
    · rcases Finset.mem_insert.mp hzy with rfl | hz_old
      · simp [hne.symm]
      · have hzx : z ≠ x := fun h => hx_not (h ▸ hz_old)
        have hzy' : z ≠ y := fun h => hy_not (h ▸ hz_old)
        have hp_mem := S.partner_mem z hz_old
        have hpx : S.partner z ≠ x := fun h => hx_not (h ▸ hp_mem)
        have hpy : S.partner z ≠ y := fun h => hy_not (h ▸ hp_mem)
        simp [hzx, hzy', hpx, hpy, S.partner_invol z hz_old]
  partner_ne := by
    have hx_not : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
    have hy_not : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzy
    · simp [hne.symm]
    · rcases Finset.mem_insert.mp hzy with rfl | hz_old
      · simp [hne, hne.symm]
      · have hzx : z ≠ x := fun h => hx_not (h ▸ hz_old)
        have hzy' : z ≠ y := fun h => hy_not (h ▸ hz_old)
        simp [hzx, hzy', S.partner_ne z hz_old]
  eq_card := S.eq_card
  eqTerms_sub := S.eqTerms_sub
  eqTerms_card := S.eqTerms_card
  homog_uniq := S.homog_uniq
  gate_left_valid := S.gate_left_valid
  gate_right_valid := S.gate_right_valid
  output_valid := S.output_valid
  phi_inj := S.phi_inj

theorem createPair_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (x y : ℕ) (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams)
    (hne : x ≠ y) :
    let S' := S.createPair x y hx hy hne
    S'.ComputesOnPairs f ∧
    (∀ u : ℕ → ZMod 2, S'.inPairZeroSet u → S.inPairZeroSet u ∧ u x * u y = 0) ∧
    (∀ u : ℕ → ZMod 2, ∀ z, S'.evalVar u z = S.evalVar u z) ∧
    S'.params.card = S.params.card ∧
    S'.numPairs = S.numPairs + 1 ∧
    S'.effDim + 1 = S.effDim ∧
    S'.semiSize = S.semiSize ∧
    S'.usedUnpairedParams = (S.usedUnpairedParams.erase x).erase y ∧
    (x ∈ S.usedUnpairedParams → y ∈ S.usedUnpairedParams →
      S'.potential + 7 = S.potential) := by
  intro S'
  have hx_param : x ∈ S.params := (Finset.mem_sdiff.mp hx).1
  have hx_not : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx).2
  have hy_param : y ∈ S.params := (Finset.mem_sdiff.mp hy).1
  have hy_not : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
  have hzero_imp :
      ∀ u : ℕ → ZMod 2, S'.inPairZeroSet u → S.inPairZeroSet u ∧ u x * u y = 0 := by
    intro u hu'
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpx : p ≠ x := fun h => hx_not (h ▸ hp)
      have hpy : p ≠ y := fun h => hy_not (h ▸ hp)
      have hp_new : p ∈ S'.pairedVars :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
      have hval := hu' p hp_new
      dsimp [S', createPair] at hval
      simpa [hpx, hpy] using hval
    · have hx_new : x ∈ S'.pairedVars := Finset.mem_insert_self _ _
      have hval := hu' x hx_new
      dsimp [S', createPair] at hval
      simpa using hval
  have hsolve_eq : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := fun u =>
    (S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2).symm
  have hevalH_eq :
      ∀ (u v : ℕ → ZMod 2) (fuel z : ℕ),
        S'.evalByHeight u v fuel z = S.evalByHeight u v fuel z := by
    intro u v fuel
    induction fuel with
    | zero => intro z; rfl
    | succ fuel ih =>
        intro z
        unfold evalByHeight
        change (if z ∈ S.gateVars then
                  if S.topo z ≤ fuel then
                    (S.gates z).op
                      (match (S.gates z).left with | none => 0 | some w => S'.evalByHeight u v fuel w)
                      (match (S.gates z).right with | none => 0 | some w => S'.evalByHeight u v fuel w)
                  else 0
                else if z ∈ S.params then u z else if z ∈ S.auxVars then v z else 0) =
               (if z ∈ S.gateVars then
                  if S.topo z ≤ fuel then
                    (S.gates z).op
                      (match (S.gates z).left with | none => 0 | some w => S.evalByHeight u v fuel w)
                      (match (S.gates z).right with | none => 0 | some w => S.evalByHeight u v fuel w)
                  else 0
                else if z ∈ S.params then u z else if z ∈ S.auxVars then v z else 0)
        by_cases hzg : z ∈ S.gateVars
        · simp only [hzg, ↓reduceIte]
          by_cases hle : S.topo z ≤ fuel
          · simp only [hle, ↓reduceIte]
            congr 1
            · cases (S.gates z).left with
              | none => rfl
              | some w => exact ih w
            · cases (S.gates z).right with
              | none => rfl
              | some w => exact ih w
          · simp only [hle, ↓reduceIte]
        · simp only [hzg, ↓reduceIte]
  have heval_eq : ∀ (u : ℕ → ZMod 2) (z : ℕ), S'.evalVar u z = S.evalVar u z := by
    intro u z
    unfold evalVar
    rw [hsolve_eq u]
    exact hevalH_eq u (S.solveAux u) S.maxFuel z
  have hcomp' : S'.ComputesOnPairs f := by
    intro u hu'
    have hphi_same : S'.phi u = S.phi u := rfl
    rw [hphi_same, ← hcomp u (hzero_imp u hu').1]
    unfold eval
    change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
    congr 1
    cases S.output.wire with
    | none => rfl
    | some w => exact heval_eq u w
  let m := min x y
  have hm_not_half : m ∉ S.halfPairs := by
    intro hm
    have hm_paired : m ∈ S.pairedVars := (Finset.mem_filter.mp hm).1
    rcases min_choice x y with hmx | hmy
    · exact hx_not (hmx ▸ hm_paired)
    · exact hy_not (hmy ▸ hm_paired)
  have hhalf_eq : S'.halfPairs = insert m S.halfPairs := by
    ext q
    simp only [S', createPair, halfPairs, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hq_old, hlt⟩
      · simp only [↓reduceIte] at hlt
        exact Or.inl (Nat.min_eq_left (le_of_lt hlt)).symm
      · simp only [hne.symm, ↓reduceIte] at hlt
        exact Or.inl (Nat.min_eq_right (le_of_lt hlt)).symm
      · have hqx : q ≠ x := fun h => hx_not (h ▸ hq_old)
        have hqy : q ≠ y := fun h => hy_not (h ▸ hq_old)
        simp only [hqx, hqy, ↓reduceIte] at hlt
        exact Or.inr ⟨hq_old, hlt⟩
    · rintro (rfl | ⟨hq_old, hlt⟩)
      · rcases lt_or_gt_of_ne hne with hxy | hyx
        · have hm_eq : m = x := Nat.min_eq_left (le_of_lt hxy)
          rw [hm_eq]
          simp [hxy]
        · have hm_eq : m = y := Nat.min_eq_right (le_of_lt hyx)
          rw [hm_eq]
          simp [hne.symm, hyx]
      · have hqx : q ≠ x := fun h => hx_not (h ▸ hq_old)
        have hqy : q ≠ y := fun h => hy_not (h ▸ hq_old)
        refine ⟨Or.inr (Or.inr hq_old), ?_⟩
        simp [hqx, hqy, hlt]
  have hnumPairs : S'.numPairs = S.numPairs + 1 := by
    unfold numPairs
    rw [hhalf_eq, Finset.card_insert_of_notMem hm_not_half]
  have hpairs_le' : S'.numPairs ≤ S.params.card :=
    Finset.card_le_card S'.halfPairs_subset_params
  have heff : S'.effDim + 1 = S.effDim := by
    unfold effDim
    change S.params.card - S'.numPairs + 1 = S.params.card - S.numPairs
    omega
  have hused_eq : S'.usedUnpairedParams = (S.usedUnpairedParams.erase x).erase y := by
    ext z
    simp only [usedUnpairedParams, unpairedParams, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_erase]
    have hdeg_same : S'.varDeg z = S.varDeg z := rfl
    rw [hdeg_same]
    change (z ∈ S.params ∧ z ∉ insert x (insert y S.pairedVars)) ∧ 1 ≤ S.varDeg z ↔
      z ≠ y ∧ z ≠ x ∧ (z ∈ S.params ∧ z ∉ S.pairedVars) ∧ 1 ≤ S.varDeg z
    simp only [Finset.mem_insert]
    tauto
  have hpot :
      x ∈ S.usedUnpairedParams → y ∈ S.usedUnpairedParams →
        S'.potential + 7 = S.potential := by
    intro hx_used hy_used
    have hy_in_er : y ∈ S.usedUnpairedParams.erase x :=
      Finset.mem_erase.mpr ⟨hne.symm, hy_used⟩
    have hcard₁ := Finset.card_erase_add_one hy_in_er
    have hcard₂ := Finset.card_erase_add_one hx_used
    unfold potential
    have hsize : S'.semiSize = S.semiSize := rfl
    rw [hsize, hnumPairs, hused_eq]
    omega
  exact ⟨hcomp', hzero_imp, heval_eq, rfl, hnumPairs, heff, rfl, hused_eq, hpot⟩

end FairSemiCircuit

end TruthMines.Results.PvsNPCircuitReductions
