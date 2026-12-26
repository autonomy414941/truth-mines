module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import TruthMines.Results.PvsNPCircuitReductions.FairSemiCircuitOperations

/-!
# Improved `(4n - 9d + 5 u₀ + 5)` General Boolean Circuit Lower Bound via Third-Gate Dichotomy

Establishes a pure-kernel Lean 4 super-constant improvement over the general Boolean circuit size
lower bound of Mishra and Santhanam (`ECCC TR26-260`, Revision 1, November 3, 2026, Theorem 4.1:
`|C| ≥ 4n - 10d` for dimension-`d` affine dispersers over the complete 16-operation binary basis
`B₂`), lowering the dimension-penalty coefficient from `10d` to `9d`:

1. **Third-Gate Elimination Dichotomy in `Case 5 (k = 2)` (`caseFive_both_paired_core`)**:
   when both inputs `x, y` of the minimal `AND`-type gate `gMin` are paired variables with partners
   `rX, rY` and unique partner gate children `gRX, gRY`, Mishra–Santhanam Rev 1 eliminated only two
   gates (`gMin` and `gRX`, `Δs ≤ -2`), forcing potential weights `(1, 4, 6)` and a `10d` penalty.
   We prove that either `gRY ≠ gRX` (so `gRY` remains a distinct constant-input gate after `rY ← 0`
   and is also eliminated) or `gRY = gRX` (so `gRX` reads both parameters `rX, rY ∈ S.params`,
   cannot be the output gate by `output_is_nonminimal_gate_of_computes_affineDisperser`, becomes a
   pure constant gate after `rX, rY ← 0`, and cascades a constant input into at least one downstream
   gate child `gCh ∉ {gMin, gRX}`), establishing `Δs ≤ -3` unconditionally.
2. **Tightened Potential `W = s + 3q + 5I` and Terminal `14 ≤ W` Floor
   (`fourteen_le_potential_at_succ_dim`, `fourteen_add_nine_mul_sub_le_potential`)**:
   preserving `b - a = 5 - 3 = 2` across all same-dimension pair-breaking reductions while dropping
   `ΔW ≤ -9` per effective-dimension step (`Case 4`: `-2 + 3 - 10 = -9`; `Case 5, k = 1`:
   `-2 - 3 - 5 = -10`; `Case 5, k = 2`: `-3 - 6 = -9`), with terminal floor `14 ≤ W` at
   `effDim = d + 1`, proves `14 + 9 * (S.effDim - (d + 1)) ≤ S.potential` for all `d + 1 ≤ S.effDim`.
3. **Unconditional `4n - 9d + 5 u₀ + 5` General `B₂` Circuit Lower Bound
   (`four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser`)**:
   every unrestricted `C : FullBinaryCircuit n` with `u₀` syntactically unused inputs computing a
   dimension-`d` affine disperser (`d + 1 ≤ n`) satisfies
   `4 * n + 5 * u₀ + 5 ≤ C.numGates + 9 * d` (in particular `4 * n + 5 ≤ C.numGates + 9 * d`, a
   `+ d + 5` super-constant gain over `4n - 10d` that expands the non-trivial lower-bound regime
   from `d < (2/5) n` to `d < (4/9) n`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.Results.PvsNPCircuitReductions

namespace FairSemiCircuit

/-! ## Section A: Unused-Parameter Invariance, Monochromatic Line, and Terminal Subspace Refutations -/

/-- When `S.output.wire = some wOut` is a gate (`wOut ∈ S.gateVars`), `S.eval u` depends only on
the values of parameters `p ∈ S.params` with `1 ≤ S.varDeg p`. -/
lemma eval_eq_of_eq_on_positive_varDeg {n : ℕ} (S : FairSemiCircuit n)
    {wOut : ℕ} (hw_gate : wOut ∈ S.gateVars) (hw_out : S.output.wire = some wOut)
    {ua ub : ℕ → ZMod 2}
    (heq_pos : ∀ p ∈ S.params, 1 ≤ S.varDeg p → ua p = ub p) :
    S.eval ua = S.eval ub := by
  have hsolve : S.solveAux ua = S.solveAux ub := by
    apply S.solveAux_unique ub (S.solveAux ua) (S.solveAux_spec ua).1
    intro e he
    rw [(S.solveAux_spec ua).2 e he]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_inter.mp hp with ⟨hp_in, hp_param⟩
    have hpos : 1 ≤ S.varDeg p := by
      have hch : 1 ≤ (S.eqChildren p).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hp_in⟩⟩
      unfold varDeg; omega
    exact heq_pos p hp_param hpos
  have hgate :
      ∀ (h g : ℕ), g ∈ S.gateVars → S.topo g = h → S.evalVar ua g = S.evalVar ub g := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S.evalVar_gate ua hg, S.evalVar_gate ub hg]
      congr 1
      · cases hl : (S.gates g).left with
        | none => rfl
        | some v =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_left_valid g hg v hl).1 with hvb | hvg
            · rcases Finset.mem_union.mp hvb with hvp | hva
              · rw [S.evalVar_param ua hvp, S.evalVar_param ub hvp]
                apply heq_pos v hvp
                have hch : 1 ≤ (S.gateChildren v).card :=
                  Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩⟩
                unfold varDeg; omega
              · rw [S.evalVar_aux ua hva, S.evalVar_aux ub hva, hsolve]
            · exact ih (S.topo v) (htopo ▸ (S.gate_left_valid g hg v hl).2 hvg) v hvg rfl
      · cases hr : (S.gates g).right with
        | none => rfl
        | some v =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_right_valid g hg v hr).1 with hvb | hvg
            · rcases Finset.mem_union.mp hvb with hvp | hva
              · rw [S.evalVar_param ua hvp, S.evalVar_param ub hvp]
                apply heq_pos v hvp
                have hch : 1 ≤ (S.gateChildren v).card :=
                  Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩⟩
                unfold varDeg; omega
              · rw [S.evalVar_aux ua hva, S.evalVar_aux ub hva, hsolve]
            · exact ih (S.topo v) (htopo ▸ (S.gate_right_valid g hg v hr).2 hvg) v hvg rfl
  unfold eval
  rw [hw_out]
  dsimp [evalOpt]
  rw [hgate (S.topo wOut) wOut hw_gate rfl]

/-- Every two-bit Boolean function `F : ZMod 2 → ZMod 2 → ZMod 2` is constant along at least one
one-dimensional affine line `t ↦ (aBase + dA * t, bBase + dB * t)` in `𝔽₂²`. -/
lemma exists_monochromatic_line_on_pair (F : ZMod 2 → ZMod 2 → ZMod 2) :
    ∃ aBase bBase dA dB c : ZMod 2,
      (dA ≠ 0 ∨ dB ≠ 0) ∧
      ∀ t : ZMod 2, F (aBase + dA * t) (bBase + dB * t) = c := by
  by_cases h01 : F 0 0 = F 0 1
  · refine ⟨0, 0, 0, 1, F 0 0, Or.inr one_ne_zero, fun t => ?_⟩
    rcases zmod_two_eq_zero_or_one t with rfl | rfl
    · simp
    · simpa using h01.symm
  · by_cases h10 : F 0 0 = F 1 0
    · refine ⟨0, 0, 1, 0, F 0 0, Or.inl one_ne_zero, fun t => ?_⟩
      rcases zmod_two_eq_zero_or_one t with rfl | rfl
      · simp
      · simpa using h10.symm
    · have hdiag : F 0 1 = F 1 0 := by
        rcases zmod_two_eq_zero_or_one (F 0 0) with h0 | h0 <;>
          rcases zmod_two_eq_zero_or_one (F 0 1) with ha | ha <;>
          rcases zmod_two_eq_zero_or_one (F 1 0) with hb | hb
        all_goals
          try (exfalso; exact h01 (h0.trans ha.symm))
          try (exfalso; exact h10 (h0.trans hb.symm))
          try (exact ha.trans hb.symm)
      refine ⟨0, 1, 1, 1, F 0 1, Or.inl one_ne_zero, fun t => ?_⟩
      rcases zmod_two_eq_zero_or_one t with rfl | rfl
      · simp
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [zero_add, mul_one, h11]
        exact hdiag.symm

/-- If `S` computes a dimension-`d` affine disperser with `d ≤ S.effDim`, `S.numPairs = 0`,
`S.usedUnpairedParams = ∅`, and `S.output.wire` not equal to any parameter in `S.params`, then
`False` (as `S.eval` is globally constant on `𝔽₂^{S.params}`). -/
lemma false_of_zero_pairs_and_empty_used {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim) (hpairs : S.numPairs = 0)
    (hempty : S.usedUnpairedParams = ∅)
    (hout_not_param : ∀ p ∈ S.params, S.output.wire ≠ some p) :
    False := by
  have hpaired_empty : S.pairedVars = ∅ := by
    have hcard := S.two_mul_numPairs_eq_card_pairedVars
    rw [hpairs, mul_zero] at hcard
    exact Finset.card_eq_zero.mp hcard.symm
  have hall_deg_zero : ∀ p ∈ S.params, S.varDeg p = 0 := by
    intro p hp
    by_contra hnz
    have hpos : 1 ≤ S.varDeg p := Nat.pos_of_ne_zero hnz
    have hp_unp : p ∈ S.unpairedParams := by
      simp [unpairedParams, hpaired_empty, hp]
    have hp_used : p ∈ S.usedUnpairedParams := Finset.mem_filter.mpr ⟨hp_unp, hpos⟩
    rw [hempty] at hp_used
    exact Finset.notMem_empty _ hp_used
  have hsolve : ∀ u : ℕ → ZMod 2, S.solveAux u = S.solveAux 0 := by
    intro u
    symm
    apply S.solveAux_unique u (S.solveAux 0) (S.solveAux_spec 0).1
    intro e he
    rw [(S.solveAux_spec 0).2 e he]
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
    symm
    rw [add_eq_left]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Finset.mem_inter.mp hp with ⟨hp_in, hp_param⟩
    have hdeg := hall_deg_zero p hp_param
    have hch : 1 ≤ (S.eqChildren p).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hp_in⟩⟩
    unfold varDeg at hdeg
    omega
  have hgate :
      ∀ (u : ℕ → ZMod 2) (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        S.evalVar u g = S.evalVar 0 g := by
    intro u h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      rw [S.evalVar_gate u hg, S.evalVar_gate 0 hg]
      congr 1
      · cases hl : (S.gates g).left with
        | none => rfl
        | some v =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_left_valid g hg v hl).1 with hvb | hvg
            · rcases Finset.mem_union.mp hvb with hvp | hva
              · exfalso
                have hdeg := hall_deg_zero v hvp
                have hch : 1 ≤ (S.gateChildren v).card :=
                  Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩⟩
                unfold varDeg at hdeg; omega
              · rw [S.evalVar_aux u hva, S.evalVar_aux 0 hva, hsolve u]
            · exact ih (S.topo v) (htopo ▸ (S.gate_left_valid g hg v hl).2 hvg) v hvg rfl
      · cases hr : (S.gates g).right with
        | none => rfl
        | some v =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (S.gate_right_valid g hg v hr).1 with hvb | hvg
            · rcases Finset.mem_union.mp hvb with hvp | hva
              · exfalso
                have hdeg := hall_deg_zero v hvp
                have hch : 1 ≤ (S.gateChildren v).card :=
                  Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩⟩
                unfold varDeg at hdeg; omega
              · rw [S.evalVar_aux u hva, S.evalVar_aux 0 hva, hsolve u]
            · exact ih (S.topo v) (htopo ▸ (S.gate_right_valid g hg v hr).2 hvg) v hvg rfl
  apply S.false_of_constant_on_freeCoords hdisp hcomp
    (by rw [S.card_freeCoords]; exact heff) (S.eval 0)
  intro u _
  unfold eval
  congr 1
  cases hw : S.output.wire with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
      · rcases Finset.mem_union.mp hwb with hwp | hwa
        · exact (hout_not_param w hwp hw).elim
        · rw [S.evalVar_aux u hwa, S.evalVar_aux 0 hwa, hsolve u]
      · exact hgate u (S.topo w) w hwg rfl

/-- Refutes the terminal boundary state `(q = 0, I ≤ 2)` at `effDim = d + 1`: if `S.numPairs = 0`,
`S.output.wire = some wOut` (`wOut ∈ S.gateVars`), and `S.usedUnpairedParams ⊆ {x, y}` for two
distinct parameters `x, y ∈ S.params`, then `S.eval` is constant on a `d`-dimensional affine
subspace (a `1`-dimensional monochromatic line in `𝔽₂^{x,y}` times `𝔽₂^{params \ {x,y}}`),
contradicting `IsAffineDisperser d f`. -/
lemma false_of_zero_pairs_and_two_used {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : S.effDim = d + 1) (hpairs : S.numPairs = 0)
    {wOut : ℕ} (hw_gate : wOut ∈ S.gateVars) (hw_out : S.output.wire = some wOut)
    {x y : ℕ} (hx : x ∈ S.params) (hy : y ∈ S.params) (hne : x ≠ y)
    (hused_sub : S.usedUnpairedParams ⊆ {x, y}) :
    False := by
  have hpaired_empty : S.pairedVars = ∅ := by
    have hcard := S.two_mul_numPairs_eq_card_pairedVars
    rw [hpairs, mul_zero] at hcard
    exact Finset.card_eq_zero.mp hcard.symm
  have hp_card : S.params.card = d + 1 := by
    have h := heff
    unfold effDim at h
    rw [hpairs, Nat.sub_zero] at h
    exact h
  have hy_er : y ∈ S.params.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  let R := (S.params.erase x).erase y
  have hR_card_add : R.card + 2 = d + 1 := by
    have h₁ := Finset.card_erase_add_one hy_er
    have h₂ := Finset.card_erase_add_one hx
    dsimp [R]; omega
  have hd_pos : 1 ≤ d := by omega
  have hR_card : R.card = d - 1 := by omega
  let equivR : Fin (d - 1) ≃ R := (Fintype.equivFinOfCardEq (by simp [hR_card])).symm
  let Fpair : ZMod 2 → ZMod 2 → ZMod 2 := fun a b =>
    S.eval (fun p => if p = x then a else if p = y then b else 0)
  rcases exists_monochromatic_line_on_pair Fpair with
    ⟨aBase, bBase, dA, dB, c, hd_nz, hline⟩
  let uBase : ℕ → ZMod 2 := fun p =>
    if p = x then aBase else if p = y then bBase else 0
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w p =>
        if p = x then dA * w ⟨0, hd_pos⟩
        else if p = y then dB * w ⟨0, hd_pos⟩
        else if hpR : p ∈ R then
          w ⟨(equivR.symm ⟨p, hpR⟩).val + 1, by
              have hlt := (equivR.symm ⟨p, hpR⟩).isLt; omega⟩
        else 0
      map_add' := fun wa wb => by
        ext p
        dsimp only [Pi.add_apply]
        by_cases hpx : p = x
        · simp [hpx, mul_add]
        · simp only [hpx, ↓reduceIte]
          by_cases hpy : p = y
          · simp [hpy, mul_add]
          · by_cases hpR : p ∈ R <;> simp [hpy, hpR]
      map_smul' := fun r w => by
        ext p
        dsimp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        by_cases hpx : p = x
        · simp [hpx]; ring
        · simp only [hpx, ↓reduceIte]
          by_cases hpy : p = y
          · simp [hpy]; ring
          · by_cases hpR : p ∈ R <;> simp [hpy, hpR] }
  have hu_supp : ∀ p, p ∉ S.params → uBase p = 0 := by
    intro p hp
    have hpx : p ≠ x := fun h => hp (h ▸ hx)
    have hpy : p ≠ y := fun h => hp (h ▸ hy)
    simp [uBase, hpx, hpy]
  have hM_supp : ∀ (w : Fin d → ZMod 2) (p : ℕ), p ∉ S.params → M w p = 0 := by
    intro w p hp
    have hpx : p ≠ x := fun h => hp (h ▸ hx)
    have hpy : p ≠ y := fun h => hp (h ▸ hy)
    have hpR : p ∉ R := fun h => hp (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
    simp [M, hpx, hpy, hpR]
  have hMinj : Function.Injective M := by
    intro wa wb hM
    ext i
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hd_pos⟩ := Fin.ext hi0
      rw [hi_eq]
      rcases hd_nz with hdA | hdB
      · have hdA1 : dA = 1 := (zmod_two_eq_zero_or_one dA).resolve_left hdA
        have hval := congrFun hM x
        simpa [M, hdA1] using hval
      · have hdB1 : dB = 1 := (zmod_two_eq_zero_or_one dB).resolve_left hdB
        have hval := congrFun hM y
        simpa [M, hne.symm, hdB1] using hval
    · let j : Fin (d - 1) := ⟨i.val - 1, by have hlt := i.isLt; omega⟩
      let pSub := equivR j
      have hpR : pSub.val ∈ R := pSub.property
      have hpy : pSub.val ≠ y := (Finset.mem_erase.mp hpR).1
      have hpx : pSub.val ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hpR).2).1
      have hval := congrFun hM pSub.val
      dsimp [M] at hval
      simp only [hpx, hpy, hpR, ↓reduceIte, ↓reduceDIte] at hval
      have hsymm : equivR.symm ⟨pSub.val, hpR⟩ = j := equivR.symm_apply_apply j
      have hfin :
          (⟨(equivR.symm ⟨pSub.val, hpR⟩).val + 1,
            by have hlt := (equivR.symm ⟨pSub.val, hpR⟩).isLt; omega⟩ : Fin d) = i := by
        apply Fin.ext
        dsimp
        rw [hsymm]
        dsimp [j]
        omega
      simpa [hfin] using hval
  have hzero_all : ∀ w : Fin d → ZMod 2, S.inPairZeroSet (uBase + M w) := by
    intro _ p hp
    rw [hpaired_empty] at hp
    exact (Finset.notMem_empty _ hp).elim
  apply S.false_of_constant_on_param_subspace hdisp hcomp uBase M hu_supp hM_supp hMinj hzero_all c
  intro w
  let t := w ⟨0, hd_pos⟩
  rw [← hline t]
  dsimp [Fpair]
  apply S.eval_eq_of_eq_on_positive_varDeg hw_gate hw_out
  intro p hp hdeg
  have hp_unp : p ∈ S.unpairedParams := by simp [unpairedParams, hpaired_empty, hp]
  have hp_used : p ∈ S.usedUnpairedParams := Finset.mem_filter.mpr ⟨hp_unp, hdeg⟩
  have hp_xy := hused_sub hp_used
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_xy
  rcases hp_xy with rfl | rfl
  · simp [uBase, M, t]
  · simp [uBase, M, hne.symm, t]

/-! ## Section B: Constant-Input & Short-Equation Wrappers and Same-Dimension Irreducibility -/

/-- Any gate `gElim ∈ S.gateVars` with at least one `none` (`0`) input pin can be deleted by `D1`
(`deleteSingleInputGate`), decreasing `semiSize` and `potential` by at least `1`. -/
lemma deleteConstInputGate_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {gElim : ℕ} (hg : gElim ∈ S.gateVars)
    (hconst_in : (S.gates gElim).left = none ∨ (S.gates gElim).right = none) :
    ∃ (target : Option ℕ) (htarget : target = none ∨ target = (S.gates gElim).left ∨
        target = (S.gates gElim).right) (offset : ZMod 2),
      let S' := S.deleteSingleInputGate gElim hg target htarget offset
      S'.ComputesOnPairs f ∧
      S'.params.card = S.params.card ∧
      S'.effDim = S.effDim ∧
      S'.semiSize + 1 = S.semiSize ∧
      S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
      S'.potential + 1 ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure := by
  let op := (S.gates gElim).op
  rcases hconst_in with hl_none | hr_none
  · rcases zmod_two_eq_zero_or_one (anfRight op) with hr0 | hr1
    · refine ⟨none, Or.inl rfl, anfConst op, ?_⟩
      rcases S.deleteSingleInputGate_spec hcomp gElim hg none (Or.inl rfl) (anfConst op)
          (fun u _ => by
            rw [S.evalVar_gate u hg, hl_none, binaryOp_anf_eq (S.gates gElim).op]
            dsimp only [op] at hr0 ⊢
            dsimp only [evalOpt]
            rw [hr0]; ring) with
        ⟨hc, heff, _, hsize, hused, hpot, hmeas⟩
      exact ⟨hc, rfl, heff, hsize, hused, hpot, hmeas⟩
    · refine ⟨(S.gates gElim).right, Or.inr (Or.inr rfl), anfConst op, ?_⟩
      rcases S.deleteSingleInputGate_spec hcomp gElim hg (S.gates gElim).right
          (Or.inr (Or.inr rfl)) (anfConst op)
          (fun u _ => by
            rw [S.evalVar_gate u hg, hl_none, binaryOp_anf_eq (S.gates gElim).op]
            dsimp only [op] at hr1 ⊢
            dsimp only [evalOpt]
            rw [hr1]; ring) with
        ⟨hc, heff, _, hsize, hused, hpot, hmeas⟩
      exact ⟨hc, rfl, heff, hsize, hused, hpot, hmeas⟩
  · rcases zmod_two_eq_zero_or_one (anfLeft op) with hl0 | hl1
    · refine ⟨none, Or.inl rfl, anfConst op, ?_⟩
      rcases S.deleteSingleInputGate_spec hcomp gElim hg none (Or.inl rfl) (anfConst op)
          (fun u _ => by
            rw [S.evalVar_gate u hg, hr_none, binaryOp_anf_eq (S.gates gElim).op]
            dsimp only [op] at hl0 ⊢
            dsimp only [evalOpt]
            rw [hl0]; ring) with
        ⟨hc, heff, _, hsize, hused, hpot, hmeas⟩
      exact ⟨hc, rfl, heff, hsize, hused, hpot, hmeas⟩
    · refine ⟨(S.gates gElim).left, Or.inr (Or.inl rfl), anfConst op, ?_⟩
      rcases S.deleteSingleInputGate_spec hcomp gElim hg (S.gates gElim).left
          (Or.inr (Or.inl rfl)) (anfConst op)
          (fun u _ => by
            rw [S.evalVar_gate u hg, hr_none, binaryOp_anf_eq (S.gates gElim).op]
            dsimp only [op] at hl1 ⊢
            dsimp only [evalOpt]
            rw [hl1]; ring) with
        ⟨hc, heff, _, hsize, hused, hpot, hmeas⟩
      exact ⟨hc, rfl, heff, hsize, hused, hpot, hmeas⟩

/-- Any equation `eElim ∈ S.eqIds` with `(S.eqTerms eElim).card ≤ 2` can be deleted by `D3`
(`deleteShortEquation`), decreasing `semiSize` and `potential` by at least `1`. -/
lemma deleteShortEquation_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {eElim : ℕ} (he : eElim ∈ S.eqIds) (hshort : (S.eqTerms eElim).card ≤ 2) :
    ∃ (vElim : ℕ) (hv : vElim ∈ S.eqTerms eElim ∩ S.auxVars) (target : Option ℕ)
      (htarget_mem : ∀ w ∈ target, w ∈ (S.eqTerms eElim).erase vElim)
      (htarget_eq : (S.eqTerms eElim).erase vElim = optToFinset target),
      let S' := S.deleteShortEquation eElim vElim he hv target htarget_mem htarget_eq
      S'.ComputesOnPairs f ∧
      S'.params.card = S.params.card ∧
      S'.effDim = S.effDim ∧
      S'.semiSize + 1 = S.semiSize ∧
      S'.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
      S'.potential + 1 ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure := by
  rcases S.exists_auxVar_in_equation he with ⟨vElim, hv, _⟩
  rcases S.short_equation_target_exists he hshort hv with ⟨target, htarget_mem, htarget_eq⟩
  rcases S.deleteShortEquation_spec hcomp eElim vElim he hv target htarget_mem htarget_eq with
    ⟨hc, heff, _, hsize, hused, hpot, hmeas⟩
  exact ⟨vElim, hv, target, htarget_mem, htarget_eq, hc, rfl, heff, hsize, hused, hpot, hmeas⟩

lemma rerouteSemiOutput_wire (src : ℕ) (target : Option ℕ) (offset : ZMod 2) (out : SemiOutput) :
    (rerouteSemiOutput src target offset out).wire =
      if out.wire = some src then target else out.wire := by
  unfold rerouteSemiOutput
  split_ifs <;> rfl

lemma rerouteSemiOutput_wire_none_or_eq {src : ℕ} {offset : ZMod 2} {out : SemiOutput}
    {wOut : ℕ} (h : out.wire = none ∨ out.wire = some wOut) :
    (rerouteSemiOutput src none offset out).wire = none ∨
      (rerouteSemiOutput src none offset out).wire = some wOut := by
  rw [rerouteSemiOutput_wire]
  by_cases hc : out.wire = some src
  · simp [hc]
  · simpa [hc] using h

lemma rerouteSemiGate_const_of_mem {src : ℕ} {offset : ZMod 2} {g : SemiGate}
    (hpin : g.left = some src ∨ g.right = some src) :
    (rerouteSemiGate src none offset g).left = none ∨
      (rerouteSemiGate src none offset g).right = none := by
  rcases hpin with hl | hr
  · left; simp [rerouteSemiGate, hl]
  · right; simp [rerouteSemiGate, hr]

lemma rerouteSemiGate_preserves_const {src : ℕ} {offset : ZMod 2} {g : SemiGate}
    (hconst : g.left = none ∨ g.right = none) :
    (rerouteSemiGate src none offset g).left = none ∨
      (rerouteSemiGate src none offset g).right = none := by
  rcases hconst with hl | hr
  · left; simp [rerouteSemiGate, hl]
  · right; simp [rerouteSemiGate, hr]

lemma rerouteSemiGate_preserves_const_any {src : ℕ} {target : Option ℕ} {offset : ZMod 2}
    {g : SemiGate} (hconst : g.left = none ∨ g.right = none) :
    (rerouteSemiGate src target offset g).left = none ∨
      (rerouteSemiGate src target offset g).right = none := by
  rcases hconst with hl | hr
  · left; simp [rerouteSemiGate, hl]
  · right; simp [rerouteSemiGate, hr]

lemma eqChildren_subset_fixPairedZero {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.pairedVars) (z : ℕ) :
    (S.fixPairedZero p hp).eqChildren z ⊆ S.eqChildren z := by
  intro e he_ch
  rcases Finset.mem_filter.mp he_ch with ⟨he_id, hz_in⟩
  refine Finset.mem_filter.mpr ⟨he_id, ?_⟩
  change z ∈ substEqTerms p none (S.eqTerms e) at hz_in
  unfold substEqTerms at hz_in
  by_cases hpin : p ∈ S.eqTerms e
  · simp only [hpin, ↓reduceIte] at hz_in
    exact Finset.erase_subset _ _ hz_in
  · simpa [hpin] using hz_in

lemma eqChildren_subset_fixUnpairedConst {n : ℕ} (S : FairSemiCircuit n)
    {x : ℕ} (hx : x ∈ S.unpairedParams) (c : ZMod 2) (z : ℕ) :
    (S.fixUnpairedConst x hx c).eqChildren z ⊆ S.eqChildren z := by
  intro e he_ch
  rcases Finset.mem_filter.mp he_ch with ⟨he_id, hz_in⟩
  refine Finset.mem_filter.mpr ⟨he_id, ?_⟩
  change z ∈ substEqTerms x none (S.eqTerms e) at hz_in
  unfold substEqTerms at hz_in
  by_cases hxin : x ∈ S.eqTerms e
  · simp only [hxin, ↓reduceIte] at hz_in
    exact Finset.erase_subset _ _ hz_in
  · simpa [hxin] using hz_in

lemma gateChildren_subset_fixPairedZero {n : ℕ} (S : FairSemiCircuit n)
    {p : ℕ} (hp : p ∈ S.pairedVars) (z : ℕ) :
    (S.fixPairedZero p hp).gateChildren z ⊆ S.gateChildren z := by
  intro g hg_ch
  rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr⟩
  refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
  change (rerouteSemiGate p none 0 (S.gates g)).left = some z ∨
    (rerouteSemiGate p none 0 (S.gates g)).right = some z at hlr
  dsimp only [rerouteSemiGate] at hlr
  rcases hlr with hl | hr
  · by_cases h : (S.gates g).left = some p
    · simp [h] at hl
    · simp only [h, ↓reduceIte] at hl; exact Or.inl hl
  · by_cases h : (S.gates g).right = some p
    · simp [h] at hr
    · simp only [h, ↓reduceIte] at hr; exact Or.inr hr

lemma gateChildren_subset_fixUnpairedConst {n : ℕ} (S : FairSemiCircuit n)
    {x : ℕ} (hx : x ∈ S.unpairedParams) (c : ZMod 2) (z : ℕ) :
    (S.fixUnpairedConst x hx c).gateChildren z ⊆ S.gateChildren z := by
  intro g hg_ch
  rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr⟩
  refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
  change (rerouteSemiGate x none c (S.gates g)).left = some z ∨
    (rerouteSemiGate x none c (S.gates g)).right = some z at hlr
  dsimp only [rerouteSemiGate] at hlr
  rcases hlr with hl | hr
  · by_cases h : (S.gates g).left = some x
    · simp [h] at hl
    · simp only [h, ↓reduceIte] at hl; exact Or.inl hl
  · by_cases h : (S.gates g).right = some x
    · simp [h] at hr
    · simp only [h, ↓reduceIte] at hr; exact Or.inr hr

lemma gateChildren_subset_deleteSingleInputGate_none {n : ℕ} (S : FairSemiCircuit n)
    {gElim : ℕ} (hg : gElim ∈ S.gateVars) (offset : ZMod 2) (z : ℕ) :
    (S.deleteSingleInputGate gElim hg none (Or.inl rfl) offset).gateChildren z ⊆
      (S.gateChildren z).erase gElim := by
  intro g hg_ch
  rcases Finset.mem_filter.mp hg_ch with ⟨hg_er, hlr⟩
  rcases Finset.mem_erase.mp hg_er with ⟨hg_ne, hg_id⟩
  refine Finset.mem_erase.mpr ⟨hg_ne, Finset.mem_filter.mpr ⟨hg_id, ?_⟩⟩
  change (rerouteSemiGate gElim none offset (S.gates g)).left = some z ∨
    (rerouteSemiGate gElim none offset (S.gates g)).right = some z at hlr
  dsimp only [rerouteSemiGate] at hlr
  rcases hlr with hl | hr
  · by_cases h : (S.gates g).left = some gElim
    · simp [h] at hl
    · simp only [h, ↓reduceIte] at hl; exact Or.inl hl
  · by_cases h : (S.gates g).right = some gElim
    · simp [h] at hr
    · simp only [h, ↓reduceIte] at hr; exact Or.inr hr

/-- Same-dimension irreducibility predicate: no `FairSemiCircuit` step preserves `effDim`, does
not increase `potential`, and strictly decreases `stepMeasure`. -/
def IsIrreducibleSameDim {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ¬ ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.effDim = S.effDim ∧
      S'.potential ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure

lemma isIrreducibleSameDim_swapParamAux {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hirr : S.IsIrreducibleSameDim f)
    (x qAux : ℕ) (hx : x ∈ S.unpairedParams) (hq : qAux ∈ S.auxVars)
    (hdep : S.homImpulse x qAux = 1) :
    (S.swapParamAux x qAux hx hq hdep).IsIrreducibleSameDim f := by
  rcases S.swapParamAux_spec hcomp x qAux hx hq hdep with
    ⟨_, _, _, heff, _, hmeas, hpot, _⟩
  rintro ⟨S', hcomp', heff', hpot', hmeas'⟩
  exact hirr ⟨S', hcomp', heff'.trans heff, le_trans hpot' (le_of_eq hpot),
    by rw [← hmeas]; exact hmeas'⟩

lemma isIrreducibleSameDim_complementUnpairedParam {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hirr : S.IsIrreducibleSameDim f)
    (x : ℕ) (hx : x ∈ S.unpairedParams) :
    (S.complementUnpairedParam x hx).IsIrreducibleSameDim f := by
  rcases S.complementUnpairedParam_spec hcomp x hx with
    ⟨_, heff, _, hpot, hmeas⟩
  rintro ⟨S', hcomp', heff', hpot', hmeas'⟩
  exact hirr ⟨S', hcomp', heff'.trans heff, le_trans hpot' (le_of_eq hpot),
    by rw [← hmeas]; exact hmeas'⟩
/-! ## Section C: Preliminary Reductions (`Cases 1–3`) and Internal Gate-Pin Counting -/

/-- **No `Case 1`**: in a same-dimension-irreducible state, every paired parameter has `varDeg = 1`. -/
lemma varDeg_paired_eq_one_of_irreducible {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hirr : S.IsIrreducibleSameDim f) {p : ℕ} (hp : p ∈ S.pairedVars) :
    S.varDeg p = 1 := by
  let r := S.partner p
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_inv : S.partner r = p := S.partner_invol p hp
  by_cases hdeg0 : S.varDeg p = 0
  · exfalso
    let S₁ := S.fixPairedZero r hr
    rcases S.fixPairedZero_spec hcomp r hr with
      ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, hdeg_le₁, hused₁, hmeas₁⟩
    rw [hr_inv] at hused₁
    have hp_not_used₁ : p ∉ S₁.usedUnpairedParams := by
      intro hp_mem
      have hp_deg₁ := (Finset.mem_filter.mp hp_mem).2
      have hle := hdeg_le₁ p
      dsimp only [S₁] at hp_deg₁
      omega
    have hused_sub : S₁.usedUnpairedParams ⊆ S.usedUnpairedParams := by
      intro z hz
      rcases Finset.mem_insert.mp (hused₁ hz) with rfl | hz_old
      · exact (hp_not_used₁ hz).elim
      · exact hz_old
    have hused_card := Finset.card_le_card hused_sub
    have hpot₁ : S₁.potential ≤ S.potential := by
      unfold potential
      dsimp only [S₁] at *
      omega
    exact hirr ⟨S₁, hcomp₁, heff₁, hpot₁, hmeas₁⟩
  · by_cases hdeg1 : S.varDeg p = 1
    · exact hdeg1
    · exfalso
      have hdeg_ge : 2 ≤ S.varDeg p := by omega
      let S₁ := S.fixPairedZero p hp
      rcases S.fixPairedZero_spec hcomp p hp with
        ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, _, hused₁, hmeas₁⟩
      have hused_card₁ : S₁.usedUnpairedParams.card ≤ S.usedUnpairedParams.card + 1 := by
        calc
          S₁.usedUnpairedParams.card ≤ (insert r S.usedUnpairedParams).card :=
            Finset.card_le_card hused₁
          _ ≤ S.usedUnpairedParams.card + 1 := Finset.card_insert_le _ _
      have hpot₁ : S₁.potential ≤ S.potential + 2 := by
        unfold potential
        dsimp only [S₁] at *
        omega
      have hgate_const_in_S₁ :
          ∀ g ∈ S.gateChildren p, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
        intro g hg
        exact rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hg).2
      have heq_short_in_S₁ :
          ∀ e ∈ S.eqChildren p, (S₁.eqTerms e).card ≤ 2 := by
        intro e he_ch
        rcases Finset.mem_filter.mp he_ch with ⟨he_id, hp_in⟩
        have hle3 := S.eqTerms_card e he_id
        have her := Finset.card_erase_add_one hp_in
        have hdef : S₁.eqTerms e = (S.eqTerms e).erase p := by
          change substEqTerms p none (S.eqTerms e) = _
          simp [substEqTerms, hp_in]
        rw [hdef]
        omega
      by_cases hg2 : 2 ≤ (S.gateChildren p).card
      · rcases Finset.one_lt_card.mp (by omega : 1 < (S.gateChildren p).card) with
          ⟨gA, hgA, gB, hgB, hgAB⟩
        have hgA_mem : gA ∈ S₁.gateVars := (Finset.mem_filter.mp hgA).1
        rcases S₁.deleteConstInputGate_exists hcomp₁ hgA_mem (hgate_const_in_S₁ gA hgA) with
          ⟨tA, htA, offA, hcomp₂, _, heff₂, _, _, hpot₂, hmeas₂⟩
        let S₂ := S₁.deleteSingleInputGate gA hgA_mem tA htA offA
        have hgB_mem₂ : gB ∈ S₂.gateVars :=
          Finset.mem_erase.mpr ⟨hgAB.symm, (Finset.mem_filter.mp hgB).1⟩
        have hgB_const₂ : (S₂.gates gB).left = none ∨ (S₂.gates gB).right = none := by
          rcases hgate_const_in_S₁ gB hgB with hl0 | hr0
          · left
            change (rerouteSemiGate gA tA offA (S₁.gates gB)).left = none
            simp [rerouteSemiGate, hl0]
          · right
            change (rerouteSemiGate gA tA offA (S₁.gates gB)).right = none
            simp [rerouteSemiGate, hr0]
        rcases S₂.deleteConstInputGate_exists hcomp₂ hgB_mem₂ hgB_const₂ with
          ⟨tB, htB, offB, hcomp₃, _, heff₃, _, _, hpot₃, hmeas₃⟩
        let S₃ := S₂.deleteSingleInputGate gB hgB_mem₂ tB htB offB
        dsimp only [S₃, S₂, S₁] at *
        exact hirr ⟨_, hcomp₃, heff₃.trans (heff₂.trans heff₁), by omega, by omega⟩
      · by_cases hg1 : 1 ≤ (S.gateChildren p).card
        · have he1 : 1 ≤ (S.eqChildren p).card := by unfold varDeg at hdeg_ge; omega
          rcases Finset.card_pos.mp hg1 with ⟨gA, hgA⟩
          rcases Finset.card_pos.mp he1 with ⟨eB, heB⟩
          have hgA_mem : gA ∈ S₁.gateVars := (Finset.mem_filter.mp hgA).1
          rcases S₁.deleteConstInputGate_exists hcomp₁ hgA_mem (hgate_const_in_S₁ gA hgA) with
            ⟨tA, htA, offA, hcomp₂, _, heff₂, _, _, hpot₂, hmeas₂⟩
          let S₂ := S₁.deleteSingleInputGate gA hgA_mem tA htA offA
          have heB_mem₂ : eB ∈ S₂.eqIds := (Finset.mem_filter.mp heB).1
          have heB_short₂ : (S₂.eqTerms eB).card ≤ 2 := heq_short_in_S₁ eB heB
          rcases S₂.deleteShortEquation_exists hcomp₂ heB_mem₂ heB_short₂ with
            ⟨vB, hvB, tB, htB_mem, htB_eq, hcomp₃, _, heff₃, _, _, hpot₃, hmeas₃⟩
          let S₃ := S₂.deleteShortEquation eB vB heB_mem₂ hvB tB htB_mem htB_eq
          dsimp only [S₃, S₂, S₁] at *
          exact hirr ⟨_, hcomp₃, heff₃.trans (heff₂.trans heff₁), by omega, by omega⟩
        · have he2 : 2 ≤ (S.eqChildren p).card := by unfold varDeg at hdeg_ge; omega
          rcases Finset.one_lt_card.mp (by omega : 1 < (S.eqChildren p).card) with
            ⟨eA, heA, eB, heB, heAB⟩
          have heA_mem : eA ∈ S₁.eqIds := (Finset.mem_filter.mp heA).1
          rcases S₁.deleteShortEquation_exists hcomp₁ heA_mem (heq_short_in_S₁ eA heA) with
            ⟨vA, hvA, tA, htA_mem, htA_eq, hcomp₂, _, heff₂, _, _, hpot₂, hmeas₂⟩
          let S₂ := S₁.deleteShortEquation eA vA heA_mem hvA tA htA_mem htA_eq
          have heB_mem₂ : eB ∈ S₂.eqIds :=
            Finset.mem_erase.mpr ⟨heAB.symm, (Finset.mem_filter.mp heB).1⟩
          have heB_short₂ : (S₂.eqTerms eB).card ≤ 2 :=
            substEqTerms_card_le (heq_short_in_S₁ eB heB)
          rcases S₂.deleteShortEquation_exists hcomp₂ heB_mem₂ heB_short₂ with
            ⟨vB, hvB, tB, htB_mem, htB_eq, hcomp₃, _, heff₃, _, _, hpot₃, hmeas₃⟩
          let S₃ := S₂.deleteShortEquation eB vB heB_mem₂ hvB tB htB_mem htB_eq
          dsimp only [S₃, S₂, S₁] at *
          exact hirr ⟨_, hcomp₃, heff₃.trans (heff₂.trans heff₁), by omega, by omega⟩

/-- **No `Case 2`**: in a same-dimension-irreducible state, partner parameters `p` and `partner p`
cannot share a gate child or an equation child. -/
lemma disjoint_children_partner_of_irreducible {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hirr : S.IsIrreducibleSameDim f) {p : ℕ} (hp : p ∈ S.pairedVars) :
    Disjoint (S.eqChildren p) (S.eqChildren (S.partner p)) ∧
    Disjoint (S.gateChildren p) (S.gateChildren (S.partner p)) := by
  let r := S.partner p
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_inv : S.partner r = p := S.partner_invol p hp
  have hne : r ≠ p := S.partner_ne p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_param : r ∈ S.params := S.paired_sub hr
  have hdeg_p : S.varDeg p = 1 := S.varDeg_paired_eq_one_of_irreducible hcomp hirr hp
  have hdeg_r : S.varDeg r = 1 := S.varDeg_paired_eq_one_of_irreducible hcomp hirr hr
  constructor
  · rw [Finset.disjoint_left]
    intro e hep her
    have hep_id : e ∈ S.eqIds := (Finset.mem_filter.mp hep).1
    have hp_in_e : p ∈ S.eqTerms e := (Finset.mem_filter.mp hep).2
    have hr_in_e : r ∈ S.eqTerms e := (Finset.mem_filter.mp her).2
    have heq_p_card : (S.eqChildren p).card = 1 := by
      have hpos : 1 ≤ (S.eqChildren p).card := Finset.card_pos.mpr ⟨e, hep⟩
      unfold varDeg at hdeg_p; omega
    have hgate_p_empty : S.gateChildren p = ∅ := by
      apply Finset.card_eq_zero.mp
      unfold varDeg at hdeg_p; omega
    have heq_r_card : (S.eqChildren r).card = 1 := by
      have hpos : 1 ≤ (S.eqChildren r).card := Finset.card_pos.mpr ⟨e, her⟩
      unfold varDeg at hdeg_r; omega
    have hgate_r_empty : S.gateChildren r = ∅ := by
      apply Finset.card_eq_zero.mp
      unfold varDeg at hdeg_r; omega
    have heq_p_eq : S.eqChildren p = {e} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hep, fun e' he' => by
        rcases Finset.card_eq_one.mp heq_p_card with ⟨c, hc⟩
        rw [hc] at hep he'
        exact (Finset.mem_singleton.mp he').trans (Finset.mem_singleton.mp hep).symm⟩
    have heq_r_eq : S.eqChildren r = {e} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨her, fun e' he' => by
        rcases Finset.card_eq_one.mp heq_r_card with ⟨c, hc⟩
        rw [hc] at her he'
        exact (Finset.mem_singleton.mp he').trans (Finset.mem_singleton.mp her).symm⟩
    have hnot_short : ¬ (S.eqTerms e).card ≤ 2 := by
      intro hshort
      rcases S.deleteShortEquation_exists hcomp hep_id hshort with
        ⟨vE, hvE, tE, htE_mem, htE_eq, hcomp', _, heff', _, _, hpot', hmeas'⟩
      exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
    have hcard_e : (S.eqTerms e).card = 3 := by
      have hle := S.eqTerms_card e hep_id
      omega
    rcases S.exists_auxVar_in_equation hep_id with ⟨vElim, hvElim, _⟩
    rcases Finset.mem_inter.mp hvElim with ⟨hv_in_e, hv_aux⟩
    have hv_ne_p : vElim ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux hp_param (h ▸ hv_aux)
    have hv_ne_r : vElim ≠ r := fun h =>
      Finset.disjoint_left.mp S.disj_params_aux hr_param (h ▸ hv_aux)
    have htriple_sub : ({vElim, p, r} : Finset ℕ) ⊆ S.eqTerms e := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv_in_e
      · exact hp_in_e
      · exact hr_in_e
    have htriple_card : ({vElim, p, r} : Finset ℕ).card = 3 := by
      have hp_not_r : p ∉ ({r} : Finset ℕ) := by simp [hne.symm]
      have hv_not_pr : vElim ∉ ({p, r} : Finset ℕ) := by simp [hv_ne_p, hv_ne_r]
      rw [Finset.card_insert_of_notMem hv_not_pr, Finset.card_insert_of_notMem hp_not_r,
        Finset.card_singleton]
    have heqTerms_eq : S.eqTerms e = {vElim, p, r} :=
      (Finset.eq_of_subset_of_card_le htriple_sub (by omega)).symm
    let S₁ := S.fixPairedComplement p hp
    rcases S.fixPairedComplement_spec hcomp p hp with
      ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, hused₁, hmeas₁⟩
    have heqTerms₁ : S₁.eqTerms e = {vElim} := by
      change substEqTerms p (some r) (S.eqTerms e) = {vElim}
      rw [heqTerms_eq]
      unfold substEqTerms
      have hp_mem : p ∈ ({vElim, p, r} : Finset ℕ) := by simp
      simp only [hp_mem, ↓reduceIte]
      have her₁ : ({vElim, p, r} : Finset ℕ).erase p = {vElim, r} := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzp, rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact (hzp rfl).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hv_ne_p, Or.inl rfl⟩
          · exact ⟨hne, Or.inr (Or.inr rfl)⟩
      rw [her₁]
      have hr_mem : r ∈ ({vElim, r} : Finset ℕ) := by simp
      simp only [hr_mem, ↓reduceIte]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzr, rfl | rfl⟩
        · rfl
        · exact (hzr rfl).elim
      · rintro rfl
        exact ⟨hv_ne_r, Or.inl rfl⟩
    have hv₁ : vElim ∈ S₁.eqTerms e ∩ S₁.auxVars := by
      rw [heqTerms₁]
      exact Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hv_aux⟩
    have htarget_eq₁ : (S₁.eqTerms e).erase vElim = optToFinset none := by
      rw [heqTerms₁]
      simp [optToFinset]
    let S₂ := S₁.deleteShortEquation e vElim hep_id hv₁ none (by simp) htarget_eq₁
    rcases S₁.deleteShortEquation_spec hcomp₁ e vElim hep_id hv₁ none (by simp) htarget_eq₁ with
      ⟨hcomp₂, heff₂, _, hsize₂, hused₂, _, hmeas₂⟩
    have hr_not_used₂ : r ∉ S₂.usedUnpairedParams := by
      intro hr_used
      have hr_deg := (Finset.mem_filter.mp hr_used).2
      have heq_r₂ : S₂.eqChildren r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e' he'_ch
        rcases Finset.mem_filter.mp he'_ch with ⟨he'_er, hr_in₂⟩
        rcases Finset.mem_erase.mp he'_er with ⟨he'_ne, he'_old⟩
        have hr_not_old : r ∉ S.eqTerms e' := by
          intro hin
          have hmem : e' ∈ S.eqChildren r := Finset.mem_filter.mpr ⟨he'_old, hin⟩
          rw [heq_r_eq] at hmem
          exact he'_ne (Finset.mem_singleton.mp hmem)
        have hp_not_old : p ∉ S.eqTerms e' := by
          intro hin
          have hmem : e' ∈ S.eqChildren p := Finset.mem_filter.mpr ⟨he'_old, hin⟩
          rw [heq_p_eq] at hmem
          exact he'_ne (Finset.mem_singleton.mp hmem)
        have hr_in₁ : r ∈ S₁.eqTerms e' := by
          dsimp only [S₂, deleteShortEquation] at hr_in₂
          unfold substEqTerms at hr_in₂
          by_cases hvin : vElim ∈ S₁.eqTerms e'
          · simp only [hvin, ↓reduceIte] at hr_in₂
            exact Finset.erase_subset _ _ hr_in₂
          · simpa [hvin] using hr_in₂
        dsimp only [S₁, fixPairedComplement] at hr_in₁
        unfold substEqTerms at hr_in₁
        simp only [hp_not_old, ↓reduceIte] at hr_in₁
        exact hr_not_old hr_in₁
      have hgate_r₂ : S₂.gateChildren r = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g' hg'_ch
        rcases Finset.mem_filter.mp hg'_ch with ⟨hg'_id, hlr₂⟩
        have hp_not_g : (S.gates g').left ≠ some p ∧ (S.gates g').right ≠ some p := by
          constructor <;> intro hpin
          · have hmem : g' ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hg'_id, Or.inl hpin⟩
            rw [hgate_p_empty] at hmem; exact Finset.notMem_empty _ hmem
          · have hmem : g' ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hg'_id, Or.inr hpin⟩
            rw [hgate_p_empty] at hmem; exact Finset.notMem_empty _ hmem
        have hr_not_g : (S.gates g').left ≠ some r ∧ (S.gates g').right ≠ some r := by
          constructor <;> intro hpin
          · have hmem : g' ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hg'_id, Or.inl hpin⟩
            rw [hgate_r_empty] at hmem; exact Finset.notMem_empty _ hmem
          · have hmem : g' ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hg'_id, Or.inr hpin⟩
            rw [hgate_r_empty] at hmem; exact Finset.notMem_empty _ hmem
        dsimp only [S₂, deleteShortEquation, S₁, fixPairedComplement, rerouteSemiGate] at hlr₂
        simp only [hp_not_g.1, hp_not_g.2, ↓reduceIte] at hlr₂
        rcases hlr₂ with hl₂ | hr₂
        · by_cases hv_l : (S.gates g').left = some vElim
          · simp [hv_l] at hl₂
          · simp only [hv_l, ↓reduceIte] at hl₂
            exact hr_not_g.1 hl₂
        · by_cases hv_r : (S.gates g').right = some vElim
          · simp [hv_r] at hr₂
          · simp only [hv_r, ↓reduceIte] at hr₂
            exact hr_not_g.2 hr₂
      unfold varDeg at hr_deg
      rw [heq_r₂, hgate_r₂, Finset.card_empty] at hr_deg
      omega
    have hused_sub : S₂.usedUnpairedParams ⊆ S.usedUnpairedParams := by
      intro z hz
      rcases Finset.mem_insert.mp (hused₁ (hused₂ hz)) with rfl | hz_old
      · exact (hr_not_used₂ hz).elim
      · exact hz_old
    have hused_card := Finset.card_le_card hused_sub
    have hpairs₂ : S₂.numPairs = S₁.numPairs := rfl
    have hpot₂ : S₂.potential ≤ S.potential := by
      unfold potential
      dsimp only [S₂, S₁] at *
      omega
    dsimp only [S₂, S₁] at heff₂ hmeas₂ ⊢
    exact hirr ⟨_, hcomp₂, heff₂.trans heff₁, hpot₂, lt_trans hmeas₂ hmeas₁⟩
  · rw [Finset.disjoint_left]
    intro g hgp hgr
    have hg_id : g ∈ S.gateVars := (Finset.mem_filter.mp hgp).1
    have hgp_card : (S.gateChildren p).card = 1 := by
      have hpos : 1 ≤ (S.gateChildren p).card := Finset.card_pos.mpr ⟨g, hgp⟩
      unfold varDeg at hdeg_p; omega
    have heq_p_empty : S.eqChildren p = ∅ := by
      apply Finset.card_eq_zero.mp
      unfold varDeg at hdeg_p; omega
    have hgr_card : (S.gateChildren r).card = 1 := by
      have hpos : 1 ≤ (S.gateChildren r).card := Finset.card_pos.mpr ⟨g, hgr⟩
      unfold varDeg at hdeg_r; omega
    have heq_r_empty : S.eqChildren r = ∅ := by
      apply Finset.card_eq_zero.mp
      unfold varDeg at hdeg_r; omega
    have hgp_eq : S.gateChildren p = {g} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hgp, fun g' hg' => by
        rcases Finset.card_eq_one.mp hgp_card with ⟨c, hc⟩
        rw [hc] at hgp hg'
        exact (Finset.mem_singleton.mp hg').trans (Finset.mem_singleton.mp hgp).symm⟩
    have hgr_eq : S.gateChildren r = {g} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hgr, fun g' hg' => by
        rcases Finset.card_eq_one.mp hgr_card with ⟨c, hc⟩
        rw [hc] at hgr hg'
        exact (Finset.mem_singleton.mp hg').trans (Finset.mem_singleton.mp hgr).symm⟩
    have hpins :
        ((S.gates g).left = some p ∧ (S.gates g).right = some r) ∨
        ((S.gates g).left = some r ∧ (S.gates g).right = some p) := by
      rcases (Finset.mem_filter.mp hgp).2 with hpl | hpr
      · rcases (Finset.mem_filter.mp hgr).2 with hrl | hrr
        · exfalso; exact hne (Option.some.inj (hrl.symm.trans hpl))
        · exact Or.inl ⟨hpl, hrr⟩
      · rcases (Finset.mem_filter.mp hgr).2 with hrl | hrr
        · exact Or.inr ⟨hrl, hpr⟩
        · exfalso; exact hne (Option.some.inj (hrr.symm.trans hpr))
    let valPR : ZMod 2 → ZMod 2 → ZMod 2 := fun bp br =>
      if (S.gates g).left = some p then (S.gates g).op bp br else (S.gates g).op br bp
    by_cases h01 : valPR 0 0 = valPR 0 1
    · let S₁ := S.fixPairedZero p hp
      rcases S.fixPairedZero_spec hcomp p hp with
        ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, _, hused₁, hmeas₁⟩
      have hr_er : r ∈ S₁.params := Finset.mem_erase.mpr ⟨hne, hr_param⟩
      have hg_const₁ : ∀ u' : ℕ → ZMod 2, S₁.inPairZeroSet u' →
          S₁.evalVar u' g = S₁.evalOpt u' none + valPR 0 0 := by
        intro u' _
        rw [S₁.evalVar_gate u' hg_id]
        dsimp [evalOpt]
        rw [zero_add]
        change (rerouteSemiGate p none 0 (S.gates g)).op
            (S₁.evalOpt u' (rerouteSemiGate p none 0 (S.gates g)).left)
            (S₁.evalOpt u' (rerouteSemiGate p none 0 (S.gates g)).right) = valPR 0 0
        rcases hpins with ⟨hl_p, hr_r⟩ | ⟨hl_r, hr_p⟩
        · have hval : ∀ a b, valPR a b = (S.gates g).op a b := fun a b => by simp [valPR, hl_p]
          simp only [rerouteSemiGate, hl_p, hr_r, Option.some.injEq, hne, ↓reduceIte,
            evalOpt, add_zero]
          rw [S₁.evalVar_param u' hr_er]
          rcases zmod_two_eq_zero_or_one (u' r) with h0 | h1
          · rw [h0, hval]
          · rw [h1, ← hval 0 1]; exact h01.symm
        · have hval : ∀ a b, valPR a b = (S.gates g).op b a := fun a b => by
            simp [valPR, hl_r, Option.some.injEq, hne]
          simp only [rerouteSemiGate, hl_r, hr_p, Option.some.injEq, hne, ↓reduceIte,
            evalOpt, add_zero]
          rw [S₁.evalVar_param u' hr_er]
          rcases zmod_two_eq_zero_or_one (u' r) with h0 | h1
          · rw [h0, hval]
          · rw [h1, ← hval 0 1]; exact h01.symm
      let S₂ := S₁.deleteSingleInputGate g hg_id none (Or.inl rfl) (valPR 0 0)
      rcases S₁.deleteSingleInputGate_spec hcomp₁ g hg_id none (Or.inl rfl) (valPR 0 0)
          hg_const₁ with
        ⟨hcomp₂, heff₂, _, hsize₂, hused₂, _, hmeas₂⟩
      have hr_not_used₂ : r ∉ S₂.usedUnpairedParams := by
        intro hr_used
        have hr_deg₂ := (Finset.mem_filter.mp hr_used).2
        have heq_r₂ : S₂.eqChildren r = ∅ :=
          Finset.subset_empty.mp (heq_r_empty ▸ S.eqChildren_subset_fixPairedZero hp r)
        have hgate_r₂ : S₂.gateChildren r = ∅ := by
          have hsub : S₂.gateChildren r ⊆ (S.gateChildren r).erase g :=
            Finset.Subset.trans
              (S₁.gateChildren_subset_deleteSingleInputGate_none hg_id (valPR 0 0) r)
              (Finset.erase_subset_erase g (S.gateChildren_subset_fixPairedZero hp r))
          rw [hgr_eq, Finset.erase_singleton] at hsub
          exact Finset.subset_empty.mp hsub
        unfold varDeg at hr_deg₂
        rw [heq_r₂, hgate_r₂, Finset.card_empty] at hr_deg₂
        omega
      have hused_sub : S₂.usedUnpairedParams ⊆ S.usedUnpairedParams := by
        intro z hz
        rcases Finset.mem_insert.mp (hused₁ (hused₂ hz)) with rfl | hz_old
        · exact (hr_not_used₂ hz).elim
        · exact hz_old
      have hused_card := Finset.card_le_card hused_sub
      have hpairs₂ : S₂.numPairs = S₁.numPairs := rfl
      have hpot₂ : S₂.potential ≤ S.potential := by
        unfold potential
        dsimp only [S₂, S₁] at *
        omega
      dsimp only [S₂, S₁] at heff₂ hmeas₂ ⊢
      exact hirr ⟨_, hcomp₂, heff₂.trans heff₁, hpot₂, lt_trans hmeas₂ hmeas₁⟩
    · by_cases h10 : valPR 0 0 = valPR 1 0
      · let S₁ := S.fixPairedZero r hr
        rcases S.fixPairedZero_spec hcomp r hr with
          ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, _, hused₁, hmeas₁⟩
        rw [hr_inv] at hused₁
        have hp_er : p ∈ S₁.params := Finset.mem_erase.mpr ⟨hne.symm, hp_param⟩
        have hg_const₁ : ∀ u' : ℕ → ZMod 2, S₁.inPairZeroSet u' →
            S₁.evalVar u' g = S₁.evalOpt u' none + valPR 0 0 := by
          intro u' _
          rw [S₁.evalVar_gate u' hg_id]
          dsimp [evalOpt]
          rw [zero_add]
          change (rerouteSemiGate r none 0 (S.gates g)).op
              (S₁.evalOpt u' (rerouteSemiGate r none 0 (S.gates g)).left)
              (S₁.evalOpt u' (rerouteSemiGate r none 0 (S.gates g)).right) = valPR 0 0
          rcases hpins with ⟨hl_p, hr_r⟩ | ⟨hl_r, hr_p⟩
          · have hval : ∀ a b, valPR a b = (S.gates g).op a b := fun a b => by simp [valPR, hl_p]
            simp only [rerouteSemiGate, hl_p, hr_r, Option.some.injEq, hne.symm, ↓reduceIte,
              evalOpt, add_zero]
            rw [S₁.evalVar_param u' hp_er]
            rcases zmod_two_eq_zero_or_one (u' p) with h0 | h1
            · rw [h0, hval]
            · rw [h1, ← hval 1 0]; exact h10.symm
          · have hval : ∀ a b, valPR a b = (S.gates g).op b a := fun a b => by
              simp [valPR, hl_r, Option.some.injEq, hne]
            simp only [rerouteSemiGate, hl_r, hr_p, Option.some.injEq, hne.symm, ↓reduceIte,
              evalOpt, add_zero]
            rw [S₁.evalVar_param u' hp_er]
            rcases zmod_two_eq_zero_or_one (u' p) with h0 | h1
            · rw [h0, hval]
            · rw [h1, ← hval 1 0]; exact h10.symm
        let S₂ := S₁.deleteSingleInputGate g hg_id none (Or.inl rfl) (valPR 0 0)
        rcases S₁.deleteSingleInputGate_spec hcomp₁ g hg_id none (Or.inl rfl) (valPR 0 0)
            hg_const₁ with
          ⟨hcomp₂, heff₂, _, hsize₂, hused₂, _, hmeas₂⟩
        have hp_not_used₂ : p ∉ S₂.usedUnpairedParams := by
          intro hp_used
          have hp_deg₂ := (Finset.mem_filter.mp hp_used).2
          have heq_p₂ : S₂.eqChildren p = ∅ :=
            Finset.subset_empty.mp (heq_p_empty ▸ S.eqChildren_subset_fixPairedZero hr p)
          have hgate_p₂ : S₂.gateChildren p = ∅ := by
            have hsub : S₂.gateChildren p ⊆ (S.gateChildren p).erase g :=
              Finset.Subset.trans
                (S₁.gateChildren_subset_deleteSingleInputGate_none hg_id (valPR 0 0) p)
                (Finset.erase_subset_erase g (S.gateChildren_subset_fixPairedZero hr p))
            rw [hgp_eq, Finset.erase_singleton] at hsub
            exact Finset.subset_empty.mp hsub
          unfold varDeg at hp_deg₂
          rw [heq_p₂, hgate_p₂, Finset.card_empty] at hp_deg₂
          omega
        have hused_sub : S₂.usedUnpairedParams ⊆ S.usedUnpairedParams := by
          intro z hz
          rcases Finset.mem_insert.mp (hused₁ (hused₂ hz)) with rfl | hz_old
          · exact (hp_not_used₂ hz).elim
          · exact hz_old
        have hused_card := Finset.card_le_card hused_sub
        have hpairs₂ : S₂.numPairs = S₁.numPairs := rfl
        have hpot₂ : S₂.potential ≤ S.potential := by
          unfold potential
          dsimp only [S₂, S₁] at *
          omega
        dsimp only [S₂, S₁] at heff₂ hmeas₂ ⊢
        exact hirr ⟨_, hcomp₂, heff₂.trans heff₁, hpot₂, lt_trans hmeas₂ hmeas₁⟩
      · have hdiag : valPR 0 1 = valPR 1 0 := by
          rcases zmod_two_eq_zero_or_one (valPR 0 0) with h0 | h0 <;>
            rcases zmod_two_eq_zero_or_one (valPR 0 1) with ha | ha <;>
            rcases zmod_two_eq_zero_or_one (valPR 1 0) with hb | hb
          all_goals
            try (exfalso; exact h01 (h0.trans ha.symm))
            try (exfalso; exact h10 (h0.trans hb.symm))
            try (exact ha.trans hb.symm)
        let S₁ := S.fixPairedComplement p hp
        rcases S.fixPairedComplement_spec hcomp p hp with
          ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, _, hused₁, hmeas₁⟩
        have hr_er : r ∈ S₁.params := Finset.mem_erase.mpr ⟨hne, hr_param⟩
        have hg_const₁ : ∀ u' : ℕ → ZMod 2, S₁.inPairZeroSet u' →
            S₁.evalVar u' g = S₁.evalOpt u' none + valPR 0 1 := by
          intro u' _
          rw [S₁.evalVar_gate u' hg_id]
          dsimp [evalOpt]
          rw [zero_add]
          change (rerouteSemiGate p (some r) 1 (S.gates g)).op
              (S₁.evalOpt u' (rerouteSemiGate p (some r) 1 (S.gates g)).left)
              (S₁.evalOpt u' (rerouteSemiGate p (some r) 1 (S.gates g)).right) = valPR 0 1
          rcases hpins with ⟨hl_p, hr_r⟩ | ⟨hl_r, hr_p⟩
          · have hval : ∀ a b, valPR a b = (S.gates g).op a b := fun a b => by simp [valPR, hl_p]
            simp only [rerouteSemiGate, hl_p, hr_r, Option.some.injEq, hne, ↓reduceIte, evalOpt]
            rw [S₁.evalVar_param u' hr_er]
            rcases zmod_two_eq_zero_or_one (u' r) with h0 | h1
            · rw [h0, zero_add, ← hval 1 0]; exact hdiag.symm
            · rw [h1, zmod_two_add_self, hval]
          · have hval : ∀ a b, valPR a b = (S.gates g).op b a := fun a b => by
              simp [valPR, hl_r, Option.some.injEq, hne]
            simp only [rerouteSemiGate, hl_r, hr_p, Option.some.injEq, hne, ↓reduceIte, evalOpt]
            rw [S₁.evalVar_param u' hr_er]
            rcases zmod_two_eq_zero_or_one (u' r) with h0 | h1
            · rw [h0, zero_add, ← hval 1 0]; exact hdiag.symm
            · rw [h1, zmod_two_add_self, hval]
        let S₂ := S₁.deleteSingleInputGate g hg_id none (Or.inl rfl) (valPR 0 1)
        rcases S₁.deleteSingleInputGate_spec hcomp₁ g hg_id none (Or.inl rfl) (valPR 0 1)
            hg_const₁ with
          ⟨hcomp₂, heff₂, _, hsize₂, hused₂, _, hmeas₂⟩
        have hr_not_used₂ : r ∉ S₂.usedUnpairedParams := by
          intro hr_used
          have hr_deg₂ := (Finset.mem_filter.mp hr_used).2
          have heq_r₂ : S₂.eqChildren r = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he_ch
            rcases Finset.mem_filter.mp he_ch with ⟨he_id, hr_in⟩
            have hp_not_e : p ∉ S.eqTerms e := fun hin => by
              have hmem : e ∈ S.eqChildren p := Finset.mem_filter.mpr ⟨he_id, hin⟩
              rw [heq_p_empty] at hmem; exact Finset.notMem_empty _ hmem
            have hr_not_e : r ∉ S.eqTerms e := fun hin => by
              have hmem : e ∈ S.eqChildren r := Finset.mem_filter.mpr ⟨he_id, hin⟩
              rw [heq_r_empty] at hmem; exact Finset.notMem_empty _ hmem
            dsimp only [S₂, deleteSingleInputGate, S₁, fixPairedComplement] at hr_in
            unfold substEqTerms at hr_in
            simp only [hp_not_e, ↓reduceIte] at hr_in
            exact hr_not_e hr_in
          have hgate_r₂ : S₂.gateChildren r = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro g' hg'_ch
            rcases Finset.mem_filter.mp hg'_ch with ⟨hg'_er, hlr₂⟩
            rcases Finset.mem_erase.mp hg'_er with ⟨hg'_ne, hg'_id⟩
            have hp_not_g' : (S.gates g').left ≠ some p ∧ (S.gates g').right ≠ some p := by
              constructor <;> intro hpin
              · have hmem : g' ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hg'_id, Or.inl hpin⟩
                rw [hgp_eq] at hmem; exact hg'_ne (Finset.mem_singleton.mp hmem)
              · have hmem : g' ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hg'_id, Or.inr hpin⟩
                rw [hgp_eq] at hmem; exact hg'_ne (Finset.mem_singleton.mp hmem)
            have hr_not_g' : (S.gates g').left ≠ some r ∧ (S.gates g').right ≠ some r := by
              constructor <;> intro hpin
              · have hmem : g' ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hg'_id, Or.inl hpin⟩
                rw [hgr_eq] at hmem; exact hg'_ne (Finset.mem_singleton.mp hmem)
              · have hmem : g' ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hg'_id, Or.inr hpin⟩
                rw [hgr_eq] at hmem; exact hg'_ne (Finset.mem_singleton.mp hmem)
            dsimp only [S₂, deleteSingleInputGate, S₁, fixPairedComplement, rerouteSemiGate] at hlr₂
            simp only [hp_not_g'.1, hp_not_g'.2, ↓reduceIte] at hlr₂
            rcases hlr₂ with hl₂ | hr₂
            · by_cases hg_l : (S.gates g').left = some g
              · simp [hg_l] at hl₂
              · simp only [hg_l, ↓reduceIte] at hl₂; exact hr_not_g'.1 hl₂
            · by_cases hg_r : (S.gates g').right = some g
              · simp [hg_r] at hr₂
              · simp only [hg_r, ↓reduceIte] at hr₂; exact hr_not_g'.2 hr₂
          unfold varDeg at hr_deg₂
          rw [heq_r₂, hgate_r₂, Finset.card_empty] at hr_deg₂
          omega
        have hused_sub : S₂.usedUnpairedParams ⊆ S.usedUnpairedParams := by
          intro z hz
          rcases Finset.mem_insert.mp (hused₁ (hused₂ hz)) with rfl | hz_old
          · exact (hr_not_used₂ hz).elim
          · exact hz_old
        have hused_card := Finset.card_le_card hused_sub
        have hpairs₂ : S₂.numPairs = S₁.numPairs := rfl
        have hpot₂ : S₂.potential ≤ S.potential := by
          unfold potential
          dsimp only [S₂, S₁] at *
          omega
        dsimp only [S₂, S₁] at heff₂ hmeas₂ ⊢
        exact hirr ⟨_, hcomp₂, heff₂.trans heff₁, hpot₂, lt_trans hmeas₂ hmeas₁⟩

/-- **No `Case 3`**: in a same-dimension-irreducible state computing a dimension-`d` affine disperser
at `d + 1 ≤ S.effDim`, no paired parameter occurs in any equation (`S.eqChildren p = ∅`), and every
paired parameter has a unique gate child (`(S.gateChildren p).card = 1`). -/
lemma pairedVars_isolated_gate_of_irreducible {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    S.eqChildren p = ∅ ∧ (S.gateChildren p).card = 1 := by
  have hdeg_p : S.varDeg p = 1 := S.varDeg_paired_eq_one_of_irreducible hcomp hirr hp
  suffices hemp : S.eqChildren p = ∅ by
    refine ⟨hemp, ?_⟩
    unfold varDeg at hdeg_p
    rw [hemp, Finset.card_empty, zero_add] at hdeg_p
    exact hdeg_p
  by_contra hnot_emp
  rcases Finset.nonempty_iff_ne_empty.mpr hnot_emp with ⟨eP, heP_ch⟩
  have heP_id : eP ∈ S.eqIds := (Finset.mem_filter.mp heP_ch).1
  have hp_in_eP : p ∈ S.eqTerms eP := (Finset.mem_filter.mp heP_ch).2
  have heq_p_card : (S.eqChildren p).card = 1 := by
    have hpos : 1 ≤ (S.eqChildren p).card := Finset.card_pos.mpr ⟨eP, heP_ch⟩
    unfold varDeg at hdeg_p; omega
  have hgate_p_empty : S.gateChildren p = ∅ := by
    apply Finset.card_eq_zero.mp
    unfold varDeg at hdeg_p; omega
  have heq_p_eq : S.eqChildren p = {eP} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨heP_ch, fun e' he' => by
      rcases Finset.card_eq_one.mp heq_p_card with ⟨c, hc⟩
      rw [hc] at heP_ch he'
      exact (Finset.mem_singleton.mp he').trans (Finset.mem_singleton.mp heP_ch).symm⟩
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, _⟩
  let r := S.partner p
  have hr : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_inv : S.partner r = p := S.partner_invol p hp
  have hne : r ≠ p := S.partner_ne p hp
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hdeg_r : S.varDeg r = 1 := S.varDeg_paired_eq_one_of_irreducible hcomp hirr hr
  rcases S.disjoint_children_partner_of_irreducible hcomp hirr hp with ⟨hdisj_eq, _⟩
  have hr_not_eP : r ∉ S.eqTerms eP := fun hr_in =>
    Finset.disjoint_left.mp hdisj_eq heP_ch (Finset.mem_filter.mpr ⟨heP_id, hr_in⟩)
  let S₁ := S.fixPairedZero r hr
  rcases S.fixPairedZero_spec hcomp r hr with
    ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, hunp₁, _, hused₁, hmeas₁⟩
  rw [hr_inv] at hunp₁ hused₁
  have hp_unp₁ : p ∈ S₁.unpairedParams := by
    rw [hunp₁]; exact Finset.mem_insert_self _ _
  have hused_card₁ : S₁.usedUnpairedParams.card ≤ S.usedUnpairedParams.card + 1 :=
    le_trans (Finset.card_le_card hused₁) (Finset.card_insert_le _ _)
  have hpot₁ : S₁.potential ≤ S.potential + 2 := by
    unfold potential
    dsimp only [S₁] at *
    omega
  have hwOut_ne_r : wOut ≠ r := fun h =>
    Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hr) (h ▸ hwOut_gate)
  have hwOut_ne_p : wOut ≠ p := fun h =>
    Finset.disjoint_left.mp S.disj_params_gates hp_param (h ▸ hwOut_gate)
  have hout₁ : S₁.output.wire = some wOut := by
    change (rerouteSemiOutput r none 0 S.output).wire = some wOut
    rw [rerouteSemiOutput_wire, hwOut_wire]
    simp [Option.some.injEq, hwOut_ne_r]
  have heq_p₁ : S₁.eqChildren p = {eP} := by
    ext e
    simp only [eqChildren, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he_id, hp_in₁⟩
      have hmem := S.eqChildren_subset_fixPairedZero hr p (Finset.mem_filter.mpr ⟨he_id, hp_in₁⟩)
      rw [heq_p_eq] at hmem
      exact Finset.mem_singleton.mp hmem
    · rintro h_eq
      rw [h_eq]
      refine ⟨heP_id, ?_⟩
      change p ∈ substEqTerms r none (S.eqTerms eP)
      simp [substEqTerms, hr_not_eP, hp_in_eP]
  have hgate_p₁ : S₁.gateChildren p = ∅ :=
    Finset.subset_empty.mp (hgate_p_empty ▸ S.gateChildren_subset_fixPairedZero hr p)
  by_cases hg_r_pos : 1 ≤ (S.gateChildren r).card
  · rcases Finset.card_pos.mp hg_r_pos with ⟨gR, hgR_ch⟩
    have hgR_id : gR ∈ S₁.gateVars := (Finset.mem_filter.mp hgR_ch).1
    have hgR_const₁ : (S₁.gates gR).left = none ∨ (S₁.gates gR).right = none :=
      rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hgR_ch).2
    rcases S₁.deleteConstInputGate_exists hcomp₁ hgR_id hgR_const₁ with
      ⟨tR, htR, offR, hcomp₂, _, heff₂, _, _, hpot₂, hmeas₂⟩
    let S₂ := S₁.deleteSingleInputGate gR hgR_id tR htR offR
    have htR_ne_p : tR ≠ some p := by
      rcases htR with rfl | rfl | rfl
      · simp
      · intro h_eq
        have hmem : gR ∈ S₁.gateChildren p := Finset.mem_filter.mpr ⟨hgR_id, Or.inl h_eq⟩
        rw [hgate_p₁] at hmem; exact Finset.notMem_empty _ hmem
      · intro h_eq
        have hmem : gR ∈ S₁.gateChildren p := Finset.mem_filter.mpr ⟨hgR_id, Or.inr h_eq⟩
        rw [hgate_p₁] at hmem; exact Finset.notMem_empty _ hmem
    have heq_p₂ : S₂.eqChildren p = {eP} := heq_p₁
    have hgate_p₂ : S₂.gateChildren p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg_ch
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_er, hlr₂⟩
      have hg_id₁ : g ∈ S₁.gateVars := Finset.erase_subset _ _ hg_er
      have hnot : g ∉ S₁.gateChildren p := by rw [hgate_p₁]; exact Finset.notMem_empty g
      apply hnot
      refine Finset.mem_filter.mpr ⟨hg_id₁, ?_⟩
      dsimp only [S₂, deleteSingleInputGate, rerouteSemiGate] at hlr₂
      rcases hlr₂ with hl₂ | hr₂
      · by_cases h1 : (S₁.gates g).left = some gR
        · simp only [h1, ↓reduceIte] at hl₂; exact (htR_ne_p hl₂).elim
        · simp only [h1, ↓reduceIte] at hl₂; exact Or.inl hl₂
      · by_cases h1 : (S₁.gates g).right = some gR
        · simp only [h1, ↓reduceIte] at hr₂; exact (htR_ne_p hr₂).elim
        · simp only [h1, ↓reduceIte] at hr₂; exact Or.inr hr₂
    have hout_ne_p₂ : S₂.output.wire ≠ some p := by
      change (rerouteSemiOutput gR tR offR S₁.output).wire ≠ some p
      rw [rerouteSemiOutput_wire, hout₁]
      by_cases h : (some wOut : Option ℕ) = some gR
      · simp [h, htR_ne_p]
      · simp [h, Option.some.injEq, hwOut_ne_p]
    rcases S₂.deleteUnitParamEquation_exists hcomp₂ hp_unp₁ heP_id heq_p₂ hgate_p₂ hout_ne_p₂ with
      ⟨S₃, hcomp₃, _, heff₃, _, hpot₃, hmeas₃⟩
    dsimp only [S₂, S₁] at hpot₁ hpot₂ hpot₃ hmeas₁ hmeas₂ hmeas₃ heff₁ heff₂ heff₃ ⊢
    exact hirr ⟨S₃, hcomp₃, heff₃.trans (heff₂.trans heff₁), by omega, by omega⟩
  · have he_r_pos : 1 ≤ (S.eqChildren r).card := by unfold varDeg at hdeg_r; omega
    rcases Finset.card_pos.mp he_r_pos with ⟨eR, heR_ch⟩
    have heR_id : eR ∈ S₁.eqIds := (Finset.mem_filter.mp heR_ch).1
    have hr_in_eR : r ∈ S.eqTerms eR := (Finset.mem_filter.mp heR_ch).2
    have heR_ne_eP : eR ≠ eP := fun h =>
      Finset.disjoint_left.mp hdisj_eq heP_ch (h ▸ heR_ch)
    have heR_short₁ : (S₁.eqTerms eR).card ≤ 2 := by
      have hdef : S₁.eqTerms eR = (S.eqTerms eR).erase r := by
        change substEqTerms r none (S.eqTerms eR) = _
        simp [substEqTerms, hr_in_eR]
      have hle3 := S.eqTerms_card eR heR_id
      have her := Finset.card_erase_add_one hr_in_eR
      rw [hdef]; omega
    rcases S₁.deleteShortEquation_exists hcomp₁ heR_id heR_short₁ with
      ⟨vR, hvR, tR, htR_mem, htR_eq, hcomp₂, _, heff₂, _, _, hpot₂, hmeas₂⟩
    let S₂ := S₁.deleteShortEquation eR vR heR_id hvR tR htR_mem htR_eq
    have hvR_aux : vR ∈ S₁.auxVars := (Finset.mem_inter.mp hvR).2
    have hp_ne_vR : p ≠ vR := fun h =>
      Finset.disjoint_left.mp S₁.disj_params_aux (Finset.mem_sdiff.mp hp_unp₁).1 (h ▸ hvR_aux)
    have hp_not_eR₁ : p ∉ S₁.eqTerms eR := fun hin => by
      have hmem : eR ∈ S₁.eqChildren p := Finset.mem_filter.mpr ⟨heR_id, hin⟩
      rw [heq_p₁] at hmem
      exact heR_ne_eP (Finset.mem_singleton.mp hmem)
    have htR_ne_p : tR ≠ some p := by
      intro h_eq
      have hmem := Finset.erase_subset _ _ (htR_mem p (by simp [h_eq]))
      exact hp_not_eR₁ hmem
    have heP_id₂ : eP ∈ S₂.eqIds := Finset.mem_erase.mpr ⟨heR_ne_eP.symm, heP_id⟩
    have heq_p₂ : S₂.eqChildren p = {eP} := by
      ext e
      simp only [eqChildren, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨he_er, hp_in₂⟩
        rcases Finset.mem_erase.mp he_er with ⟨_, he_id₁⟩
        have hp_in₁ : p ∈ S₁.eqTerms e := by
          dsimp only [S₂, deleteShortEquation] at hp_in₂
          unfold substEqTerms at hp_in₂
          by_cases hvin : vR ∈ S₁.eqTerms e
          · simp only [hvin, ↓reduceIte] at hp_in₂
            cases ht : tR with
            | none =>
                rw [ht] at hp_in₂
                exact Finset.erase_subset _ _ hp_in₂
            | some w =>
                rw [ht] at hp_in₂
                dsimp only at hp_in₂
                have hw_ne_p : w ≠ p := fun h => htR_ne_p (by simp [ht, h])
                by_cases hwin : w ∈ (S₁.eqTerms e).erase vR
                · simp only [hwin, ↓reduceIte] at hp_in₂
                  exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hp_in₂)
                · simp only [hwin, ↓reduceIte, Finset.mem_insert] at hp_in₂
                  rcases hp_in₂ with hpw | hrest
                  · exact (hw_ne_p hpw.symm).elim
                  · exact Finset.erase_subset _ _ hrest
          · simpa [hvin] using hp_in₂
        have hmem : e ∈ S₁.eqChildren p := Finset.mem_filter.mpr ⟨he_id₁, hp_in₁⟩
        rw [heq_p₁] at hmem
        exact Finset.mem_singleton.mp hmem
      · rintro h_eq
        rw [h_eq]
        refine ⟨heP_id₂, ?_⟩
        have hp_in_eP₁ : p ∈ S₁.eqTerms eP := by
          have hmem : eP ∈ S₁.eqChildren p := by rw [heq_p₁]; exact Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp hmem).2
        change p ∈ substEqTerms vR tR (S₁.eqTerms eP)
        unfold substEqTerms
        by_cases hvin : vR ∈ S₁.eqTerms eP
        · simp only [hvin, ↓reduceIte]
          have hp_er : p ∈ (S₁.eqTerms eP).erase vR := Finset.mem_erase.mpr ⟨hp_ne_vR, hp_in_eP₁⟩
          cases ht : tR with
          | none => exact hp_er
          | some w =>
              dsimp only
              have hw_ne_p : p ≠ w := fun h => htR_ne_p (by simp [ht, h.symm])
              by_cases hwin : w ∈ (S₁.eqTerms eP).erase vR
              · simp only [hwin, ↓reduceIte]
                exact Finset.mem_erase.mpr ⟨hw_ne_p, hp_er⟩
              · simp only [hwin, ↓reduceIte]
                exact Finset.mem_insert_of_mem hp_er
        · simp [hvin, hp_in_eP₁]
    have hgate_p₂ : S₂.gateChildren p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg_ch
      rcases Finset.mem_filter.mp hg_ch with ⟨hg_id, hlr₂⟩
      have hnot : g ∉ S₁.gateChildren p := by rw [hgate_p₁]; exact Finset.notMem_empty g
      apply hnot
      refine Finset.mem_filter.mpr ⟨hg_id, ?_⟩
      dsimp only [S₂, deleteShortEquation, rerouteSemiGate] at hlr₂
      rcases hlr₂ with hl₂ | hr₂
      · by_cases h1 : (S₁.gates g).left = some vR
        · simp only [h1, ↓reduceIte] at hl₂; exact (htR_ne_p hl₂).elim
        · simp only [h1, ↓reduceIte] at hl₂; exact Or.inl hl₂
      · by_cases h1 : (S₁.gates g).right = some vR
        · simp only [h1, ↓reduceIte] at hr₂; exact (htR_ne_p hr₂).elim
        · simp only [h1, ↓reduceIte] at hr₂; exact Or.inr hr₂
    have hout_ne_p₂ : S₂.output.wire ≠ some p := by
      change (rerouteSemiOutput vR tR (S₁.eqRhs eR) S₁.output).wire ≠ some p
      rw [rerouteSemiOutput_wire, hout₁]
      have hwOut_ne_vR : (some wOut : Option ℕ) ≠ some vR := fun h =>
        Finset.disjoint_left.mp S.disj_aux_gates hvR_aux (Option.some.inj h ▸ hwOut_gate)
      simp [hwOut_ne_vR, Option.some.injEq, hwOut_ne_p]
    rcases S₂.deleteUnitParamEquation_exists hcomp₂ hp_unp₁ heP_id₂ heq_p₂ hgate_p₂ hout_ne_p₂ with
      ⟨S₃, hcomp₃, _, heff₃, _, hpot₃, hmeas₃⟩
    dsimp only [S₂, S₁] at hpot₁ hpot₂ hpot₃ hmeas₁ hmeas₂ hmeas₃ heff₁ heff₂ heff₃ ⊢
    exact hirr ⟨S₃, hcomp₃, heff₃.trans (heff₂.trans heff₁), by omega, by omega⟩

/-- At `d + 1 ≤ S.effDim`, every fair semi-circuit computing a dimension-`d` affine disperser has
at least `2` gates in `S.gateVars` (`wOut` plus at least one ancestor gate read by `wOut`). -/
lemma two_le_card_gateVars_of_computes_disperser {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) :
    2 ≤ S.gateVars.card := by
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, _, hnot_both_base⟩
  have hex_gate_in :
      ∃ gIn ∈ S.gateVars, gIn ≠ wOut := by
    by_cases hl_base : ∀ v ∈ (S.gates wOut).left, v ∈ S.params ∪ S.auxVars
    · have hr_not_base : ¬ (∀ v ∈ (S.gates wOut).right, v ∈ S.params ∪ S.auxVars) :=
        fun hr_base => hnot_both_base ⟨hl_base, hr_base⟩
      cases hr : (S.gates wOut).right with
      | none => exfalso; apply hr_not_base; intro _ hv; simp [hr] at hv
      | some v =>
          rcases S.gate_right_valid wOut hwOut_gate v hr with ⟨hun, hlt⟩
          rcases Finset.mem_union.mp hun with hvb | hvg
          · exfalso; apply hr_not_base; intro z hz
            rw [hr] at hz; simp only [Option.mem_def, Option.some.injEq] at hz
            exact hz ▸ hvb
          · refine ⟨v, hvg, fun heq => ?_⟩
            have htopo := hlt hvg
            rw [heq] at htopo
            exact Nat.lt_irrefl _ htopo
    · cases hl : (S.gates wOut).left with
      | none => exfalso; apply hl_base; intro _ hv; simp [hl] at hv
      | some v =>
          rcases S.gate_left_valid wOut hwOut_gate v hl with ⟨hun, hlt⟩
          rcases Finset.mem_union.mp hun with hvb | hvg
          · exfalso; apply hl_base; intro z hz
            rw [hl] at hz; simp only [Option.mem_def, Option.some.injEq] at hz
            exact hz ▸ hvb
          · refine ⟨v, hvg, fun heq => ?_⟩
            have htopo := hlt hvg
            rw [heq] at htopo
            exact Nat.lt_irrefl _ htopo
  rcases hex_gate_in with ⟨gIn, hgIn_gate, hne⟩
  have hsub : ({gIn, wOut} : Finset ℕ) ⊆ S.gateVars := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard2 : ({gIn, wOut} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

/-- **Internal Gate-Pin Counting Bound**: in a same-dimension-irreducible state computing a
dimension-`d` affine disperser (`d + 1 ≤ S.effDim`), all `2q` paired parameters and all
`|gateVars| - 1` non-output gates are read by gate input pins, so `2 * S.numPairs ≤ S.gateVars.card + 1`. -/
lemma two_mul_numPairs_le_card_gateVars_succ_of_irreducible {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f) :
    2 * S.numPairs ≤ S.gateVars.card + 1 := by
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, _⟩
  let T : Finset ℕ := S.pairedVars ∪ (S.gateVars.erase wOut)
  have hdisj : Disjoint S.pairedVars (S.gateVars.erase wOut) :=
    Disjoint.mono_left S.paired_sub
      (Disjoint.mono_right (Finset.erase_subset _ _) S.disj_params_gates)
  have hT_card : T.card + 1 = 2 * S.numPairs + S.gateVars.card := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hdisj, ← S.two_mul_numPairs_eq_card_pairedVars]
    have her := Finset.card_erase_add_one hwOut_gate
    omega
  let pins : Finset (ℕ × Bool) := S.gateVars ×ˢ (Finset.univ : Finset Bool)
  let pinVal : ℕ × Bool → Option ℕ := fun gb =>
    if gb.2 then (S.gates gb.1).left else (S.gates gb.1).right
  have hpins_card : pins.card = 2 * S.gateVars.card := by
    have hbool : (Finset.univ : Finset Bool).card = 2 := by decide
    calc
      pins.card = S.gateVars.card * (Finset.univ : Finset Bool).card :=
        Finset.card_product _ _
      _ = 2 * S.gateVars.card := by rw [hbool]; ring
  have hsub_img : T.image Option.some ⊆ pins.image pinVal := by
    intro opt hopt
    rcases Finset.mem_image.mp hopt with ⟨v, hvT, rfl⟩
    have hch_nonempty : (S.gateChildren v).Nonempty := by
      rcases Finset.mem_union.mp hvT with hvp | hvg_er
      · have hcard := (S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hvp).2
        exact Finset.card_pos.mp (by omega)
      · rcases Finset.mem_erase.mp hvg_er with ⟨hv_ne_out, hvg⟩
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        have hout_ne : S.output.wire ≠ some v := by
          rw [hwOut_wire]; exact fun h => hv_ne_out (Option.some.inj h).symm
        rcases S.deleteUnusedGate_spec hcomp v hvg hnot hout_ne with
          ⟨hcomp', heff', _, _, _, hpot', hmeas'⟩
        exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
    rcases hch_nonempty with ⟨g, hg_ch⟩
    rcases Finset.mem_filter.mp hg_ch with ⟨hg_gate, hlr⟩
    rcases hlr with hl | hr
    · refine Finset.mem_image.mpr ⟨(g, true), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hg_gate, Finset.mem_univ _⟩
      · simp [pinVal, hl]
    · refine Finset.mem_image.mpr ⟨(g, false), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hg_gate, Finset.mem_univ _⟩
      · simp [pinVal, hr]
  have hinj_some : Function.Injective (Option.some : ℕ → Option ℕ) := fun _ _ => Option.some.inj
  have hcard_chain : T.card ≤ 2 * S.gateVars.card := by
    calc
      T.card = (T.image Option.some).card := (Finset.card_image_of_injective T hinj_some).symm
      _ ≤ (pins.image pinVal).card := Finset.card_le_card hsub_img
      _ ≤ pins.card := Finset.card_image_le
      _ = 2 * S.gateVars.card := hpins_card
  omega
/-! ## Section D: Minimal AND Restructuring (`AR`) and Elimination (`Cases 4–5`) -/

/-- Every nonempty `Finset ℕ` contains an element minimizing `topo : ℕ → ℕ`. -/
lemma exists_min_topo_mem (G : Finset ℕ) (topo : ℕ → ℕ) (hnon : G.Nonempty) :
    ∃ gMin ∈ G, ∀ g ∈ G, topo gMin ≤ topo g := by
  induction G using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hnon).elim
  | @insert a s ha_not ih =>
      by_cases hs : s.Nonempty
      · rcases ih hs with ⟨m, hm, hmin⟩
        by_cases hle : topo a ≤ topo m
        · refine ⟨a, Finset.mem_insert_self _ _, fun g hg => ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hgs
          · exact le_rfl
          · exact le_trans hle (hmin g hgs)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun g hg => ?_⟩
          rcases Finset.mem_insert.mp hg with rfl | hgs
          · omega
          · exact hmin g hgs
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        refine ⟨a, Finset.mem_singleton_self a, fun g hg => ?_⟩
        rw [Finset.mem_singleton.mp hg]

/-- In any same-dimension-irreducible state computing a dimension-`d` affine disperser (`d + 1 ≤ effDim`),
any `topo`-minimal gate `gMin ∈ S.gateVars` is an `AND`-type gate (`anfQuad op = 1`) reading two
distinct variables `vL, vR ∈ S.params ∪ S.auxVars` whose homogeneous parameter coefficients are
both nonzero and distinct on `S.params`. -/
lemma minimal_gate_structure_of_irreducible {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f)
    {gMin : ℕ} (hgMin : gMin ∈ S.gateVars)
    (hmin_topo : ∀ g ∈ S.gateVars, S.topo gMin ≤ S.topo g) :
    ∃ (vL vR : ℕ),
      (S.gates gMin).left = some vL ∧
      (S.gates gMin).right = some vR ∧
      vL ∈ S.params ∪ S.auxVars ∧
      vR ∈ S.params ∪ S.auxVars ∧
      vL ≠ vR ∧
      anfQuad (S.gates gMin).op = 1 ∧
      S.output.wire ≠ some gMin ∧
      (S.gateChildren gMin).Nonempty ∧
      (vL ∈ S.auxVars → ∃ x ∈ S.unpairedParams, S.homImpulse x vL = 1) ∧
      (vL ∈ S.auxVars → vR ∈ S.params →
        ∃ x ∈ S.unpairedParams, x ≠ vR ∧ S.homImpulse x vL = 1) ∧
      (vR ∈ S.auxVars → vL ∈ S.params →
        ∃ x ∈ S.unpairedParams, x ≠ vL ∧ S.homImpulse x vR = 1) := by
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
  have hl_some : ∃ vL, (S.gates gMin).left = some vL := by
    cases hl : (S.gates gMin).left with
    | none =>
        exfalso
        rcases S.deleteConstInputGate_exists hcomp hgMin (Or.inl hl) with
          ⟨t, ht, off, hcomp', _, heff', _, _, hpot', hmeas'⟩
        exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
    | some vL => exact ⟨vL, rfl⟩
  have hr_some : ∃ vR, (S.gates gMin).right = some vR := by
    cases hr : (S.gates gMin).right with
    | none =>
        exfalso
        rcases S.deleteConstInputGate_exists hcomp hgMin (Or.inr hr) with
          ⟨t, ht, off, hcomp', _, heff', _, _, hpot', hmeas'⟩
        exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
    | some vR => exact ⟨vR, rfl⟩
  rcases hl_some with ⟨vL, hleft⟩
  rcases hr_some with ⟨vR, hright⟩
  have hvL_base : vL ∈ S.params ∪ S.auxVars := hl_base vL hleft
  have hvR_base : vR ∈ S.params ∪ S.auxVars := hr_base vR hright
  have hquad : anfQuad (S.gates gMin).op = 1 := by
    rcases zmod_two_eq_zero_or_one (anfQuad (S.gates gMin).op) with h0 | h1
    · exfalso
      rcases S.moveAffineGate_spec hcomp gMin hgMin h0 hl_base hr_base with
        ⟨hcomp', heff', _, _, _, hpot', hmeas'⟩
      exact hirr ⟨_, hcomp', heff', hpot', hmeas'⟩
    · exact h1
  have hop_and :
      ∀ a b : ZMod 2,
        (S.gates gMin).op a b =
          (a + anfRight (S.gates gMin).op) * (b + anfLeft (S.gates gMin).op) +
            (anfConst (S.gates gMin).op +
              anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op) := by
    rcases binaryOp_affine_or_andForm (S.gates gMin).op with ⟨hq0, _⟩ | ⟨_, hform⟩
    · rw [hquad] at hq0; exact (one_ne_zero hq0).elim
    · exact hform
  let α := anfRight (S.gates gMin).op
  let β := anfLeft (S.gates gMin).op
  let γ := anfConst (S.gates gMin).op + anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op
  have hno_d1 :
      ∀ (target : Option ℕ),
        (target = none ∨ target = (S.gates gMin).left ∨ target = (S.gates gMin).right) →
        ∀ offset : ZMod 2,
          ¬ (∀ u : ℕ → ZMod 2, S.evalVar u gMin = S.evalOpt u target + offset) := by
    intro target htarget offset hall
    rcases S.deleteSingleInputGate_spec hcomp gMin hgMin target htarget offset
      (fun u _ => hall u) with ⟨hcomp', heff', _, _, _, hpot', hmeas'⟩
    exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
  have hvL_ne_vR : vL ≠ vR := by
    intro heq
    subst heq
    have hsq : ∀ t : ZMod 2, t * t = t := by
      intro t; rcases zmod_two_eq_zero_or_one t with rfl | rfl <;> decide
    rcases zmod_two_eq_zero_or_one (1 + α + β) with hc0 | hc1
    · apply hno_d1 none (Or.inl rfl) (α * β + γ)
      intro u
      rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
      dsimp [evalOpt]
      have hid :
          (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ =
            S.evalVar u vL * (1 + α + β) + (α * β + γ) := by
        calc
          (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ
              = S.evalVar u vL * S.evalVar u vL + S.evalVar u vL * (α + β) + (α * β + γ) := by ring
          _ = S.evalVar u vL * (1 + α + β) + (α * β + γ) := by
              rw [hsq (S.evalVar u vL)]; ring
      change (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ = 0 + (α * β + γ)
      rw [hid, hc0, mul_zero]
    · apply hno_d1 (some vL) (Or.inr (Or.inl hleft.symm)) (α * β + γ)
      intro u
      rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
      dsimp [evalOpt]
      have hid :
          (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ =
            S.evalVar u vL * (1 + α + β) + (α * β + γ) := by
        calc
          (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ
              = S.evalVar u vL * S.evalVar u vL + S.evalVar u vL * (α + β) + (α * β + γ) := by ring
          _ = S.evalVar u vL * (1 + α + β) + (α * β + γ) := by
              rw [hsq (S.evalVar u vL)]; ring
      change (S.evalVar u vL + α) * (S.evalVar u vL + β) + γ = S.evalVar u vL + (α * β + γ)
      rw [hid, hc1, mul_one]
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, _, hwOut_wire, hnot_both_base⟩
  have hout_ne_gMin : S.output.wire ≠ some gMin := by
    intro hout
    have heq_out : wOut = gMin := Option.some.inj (hwOut_wire.symm.trans hout)
    subst heq_out
    exact hnot_both_base ⟨hl_base, hr_base⟩
  have hch_gMin : (S.gateChildren gMin).Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty] at hnot
    rcases S.deleteUnusedGate_spec hcomp gMin hgMin hnot hout_ne_gMin with
      ⟨hcomp', heff', _, _, _, hpot', hmeas'⟩
    exact hirr ⟨_, hcomp', heff', by omega, hmeas'⟩
  have hunpaired_of_homImpulse :
      ∀ {x q : ℕ}, x ∈ S.params → S.homImpulse x q = 1 → x ∈ S.unpairedParams := by
    intro x q hxp hdep
    refine Finset.mem_sdiff.mpr ⟨hxp, fun hx_paired => ?_⟩
    have hemp := (S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hx_paired).1
    rcases S.eqChildren_nonempty_of_homImpulse_one hxp hdep with ⟨e, he_ch⟩
    rw [hemp] at he_ch
    exact Finset.notMem_empty _ he_ch
  have hauxL_exists : vL ∈ S.auxVars → ∃ x ∈ S.unpairedParams, S.homImpulse x vL = 1 := by
    intro hvLa
    by_contra hnot
    simp only [not_exists, not_and] at hnot
    have hall0 : ∀ p ∈ S.params, S.homImpulse p vL = 0 := by
      intro p hp
      rcases zmod_two_eq_zero_or_one (S.homImpulse p vL) with h0 | h1
      · exact h0
      · exact (hnot p (hunpaired_of_homImpulse hp h1) h1).elim
    have hvL_const : ∀ u : ℕ → ZMod 2, S.evalVar u vL = S.solveAux 0 vL := by
      intro u
      rw [S.evalVar_aux u hvLa, S.solveAux_affine_decomp u vL]
      have hsum0 : (∑ p ∈ S.params, u p * S.homImpulse p vL) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [hall0 p hp, mul_zero]
      rw [hsum0, add_zero]
    rcases zmod_two_eq_zero_or_one (S.solveAux 0 vL + α) with hc0 | hc1
    · apply hno_d1 none (Or.inl rfl) γ
      intro u
      rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
      dsimp [evalOpt]
      rw [hvL_const u]
      change (S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ = 0 + γ
      rw [hc0, zero_mul]
    · apply hno_d1 (some vR) (Or.inr (Or.inr hright.symm)) (β + γ)
      intro u
      rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
      dsimp [evalOpt]
      rw [hvL_const u]
      change (S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ = S.evalVar u vR + (β + γ)
      rw [hc1, one_mul, add_assoc]
  have hauxL_ne_vR :
      vL ∈ S.auxVars → vR ∈ S.params →
        ∃ x ∈ S.unpairedParams, x ≠ vR ∧ S.homImpulse x vL = 1 := by
    intro hvLa hvRp
    by_contra hnot
    simp only [not_exists, not_and] at hnot
    have her0 : ∀ p ∈ S.params.erase vR, S.homImpulse p vL = 0 := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hpne, hpp⟩
      rcases zmod_two_eq_zero_or_one (S.homImpulse p vL) with h0 | h1
      · exact h0
      · exact (hnot p (hunpaired_of_homImpulse hpp h1) hpne h1).elim
    rcases zmod_two_eq_zero_or_one (S.homImpulse vR vL) with hr0 | hr1
    · rcases hauxL_exists hvLa with ⟨x, hx_unp, hx1⟩
      have hx_p : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      by_cases hxvR : x = vR
      · subst hxvR; rw [hr0] at hx1; exact zero_ne_one hx1
      · have h0 := her0 x (Finset.mem_erase.mpr ⟨hxvR, hx_p⟩)
        rw [h0] at hx1; exact zero_ne_one hx1
    · have hvL_eq : ∀ u : ℕ → ZMod 2, S.evalVar u vL = S.evalVar u vR + S.solveAux 0 vL := by
        intro u
        rw [S.evalVar_aux u hvLa, S.evalVar_param u hvRp, S.solveAux_affine_decomp u vL]
        rw [← Finset.insert_erase hvRp, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hrest0 : (∑ p ∈ S.params.erase vR, u p * S.homImpulse p vL) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [her0 p hp, mul_zero]
        rw [hr1, mul_one, hrest0, add_zero, add_comm]
      have hsq : ∀ t : ZMod 2, t * t = t := by
        intro t; rcases zmod_two_eq_zero_or_one t with rfl | rfl <;> decide
      let α' := S.solveAux 0 vL + α
      rcases zmod_two_eq_zero_or_one (1 + α' + β) with hc0 | hc1
      · apply hno_d1 none (Or.inl rfl) (α' * β + γ)
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvL_eq u]
        have hid :
            (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ =
              S.evalVar u vR * (1 + α' + β) + (α' * β + γ) := by
          calc
            (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ
                = (S.evalVar u vR + α') * (S.evalVar u vR + β) + γ := by dsimp [α']; ring
            _ = S.evalVar u vR * S.evalVar u vR + S.evalVar u vR * (α' + β) + (α' * β + γ) := by ring
            _ = S.evalVar u vR * (1 + α' + β) + (α' * β + γ) := by
                rw [hsq (S.evalVar u vR)]; ring
        change (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ = 0 + (α' * β + γ)
        rw [hid, hc0, mul_zero]
      · apply hno_d1 (some vR) (Or.inr (Or.inr hright.symm)) (α' * β + γ)
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvL_eq u]
        have hid :
            (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ =
              S.evalVar u vR * (1 + α' + β) + (α' * β + γ) := by
          calc
            (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ
                = (S.evalVar u vR + α') * (S.evalVar u vR + β) + γ := by dsimp [α']; ring
            _ = S.evalVar u vR * S.evalVar u vR + S.evalVar u vR * (α' + β) + (α' * β + γ) := by ring
            _ = S.evalVar u vR * (1 + α' + β) + (α' * β + γ) := by
                rw [hsq (S.evalVar u vR)]; ring
        change (S.evalVar u vR + S.solveAux 0 vL + α) * (S.evalVar u vR + β) + γ =
          S.evalVar u vR + (α' * β + γ)
        rw [hid, hc1, mul_one]
  have hauxR_ne_vL :
      vR ∈ S.auxVars → vL ∈ S.params →
        ∃ x ∈ S.unpairedParams, x ≠ vL ∧ S.homImpulse x vR = 1 := by
    intro hvRa hvLp
    have hauxR_exists : ∃ x ∈ S.unpairedParams, S.homImpulse x vR = 1 := by
      by_contra hnot
      simp only [not_exists, not_and] at hnot
      have hall0 : ∀ p ∈ S.params, S.homImpulse p vR = 0 := by
        intro p hp
        rcases zmod_two_eq_zero_or_one (S.homImpulse p vR) with h0 | h1
        · exact h0
        · exact (hnot p (hunpaired_of_homImpulse hp h1) h1).elim
      have hvR_const : ∀ u : ℕ → ZMod 2, S.evalVar u vR = S.solveAux 0 vR := by
        intro u
        rw [S.evalVar_aux u hvRa, S.solveAux_affine_decomp u vR]
        have hsum0 : (∑ p ∈ S.params, u p * S.homImpulse p vR) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [hall0 p hp, mul_zero]
        rw [hsum0, add_zero]
      rcases zmod_two_eq_zero_or_one (S.solveAux 0 vR + β) with hc0 | hc1
      · apply hno_d1 none (Or.inl rfl) γ
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvR_const u]
        change (S.evalVar u vL + α) * (S.solveAux 0 vR + β) + γ = 0 + γ
        rw [hc0, mul_zero]
      · apply hno_d1 (some vL) (Or.inr (Or.inl hleft.symm)) (α + γ)
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvR_const u]
        change (S.evalVar u vL + α) * (S.solveAux 0 vR + β) + γ = S.evalVar u vL + (α + γ)
        rw [hc1, mul_one, add_assoc]
    by_contra hnot
    simp only [not_exists, not_and] at hnot
    have her0 : ∀ p ∈ S.params.erase vL, S.homImpulse p vR = 0 := by
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hpne, hpp⟩
      rcases zmod_two_eq_zero_or_one (S.homImpulse p vR) with h0 | h1
      · exact h0
      · exact (hnot p (hunpaired_of_homImpulse hpp h1) hpne h1).elim
    rcases zmod_two_eq_zero_or_one (S.homImpulse vL vR) with hl0 | hl1
    · rcases hauxR_exists with ⟨x, hx_unp, hx1⟩
      have hx_p : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      by_cases hxvL : x = vL
      · subst hxvL; rw [hl0] at hx1; exact zero_ne_one hx1
      · have h0 := her0 x (Finset.mem_erase.mpr ⟨hxvL, hx_p⟩)
        rw [h0] at hx1; exact zero_ne_one hx1
    · have hvR_eq : ∀ u : ℕ → ZMod 2, S.evalVar u vR = S.evalVar u vL + S.solveAux 0 vR := by
        intro u
        rw [S.evalVar_aux u hvRa, S.evalVar_param u hvLp, S.solveAux_affine_decomp u vR]
        rw [← Finset.insert_erase hvLp, Finset.sum_insert (Finset.notMem_erase _ _)]
        have hrest0 : (∑ p ∈ S.params.erase vL, u p * S.homImpulse p vR) = 0 :=
          Finset.sum_eq_zero fun p hp => by rw [her0 p hp, mul_zero]
        rw [hl1, mul_one, hrest0, add_zero, add_comm]
      have hsq : ∀ t : ZMod 2, t * t = t := by
        intro t; rcases zmod_two_eq_zero_or_one t with rfl | rfl <;> decide
      let β' := S.solveAux 0 vR + β
      rcases zmod_two_eq_zero_or_one (1 + α + β') with hc0 | hc1
      · apply hno_d1 none (Or.inl rfl) (α * β' + γ)
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvR_eq u]
        have hid :
            (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ =
              S.evalVar u vL * (1 + α + β') + (α * β' + γ) := by
          calc
            (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ
                = (S.evalVar u vL + α) * (S.evalVar u vL + β') + γ := by dsimp [β']; ring
            _ = S.evalVar u vL * S.evalVar u vL + S.evalVar u vL * (α + β') + (α * β' + γ) := by ring
            _ = S.evalVar u vL * (1 + α + β') + (α * β' + γ) := by
                rw [hsq (S.evalVar u vL)]; ring
        change (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ = 0 + (α * β' + γ)
        rw [hid, hc0, mul_zero]
      · apply hno_d1 (some vL) (Or.inr (Or.inl hleft.symm)) (α * β' + γ)
        intro u
        rw [S.evalVar_gate u hgMin, hleft, hright, hop_and]
        dsimp [evalOpt]
        rw [hvR_eq u]
        have hid :
            (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ =
              S.evalVar u vL * (1 + α + β') + (α * β' + γ) := by
          calc
            (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ
                = (S.evalVar u vL + α) * (S.evalVar u vL + β') + γ := by dsimp [β']; ring
            _ = S.evalVar u vL * S.evalVar u vL + S.evalVar u vL * (α + β') + (α * β' + γ) := by ring
            _ = S.evalVar u vL * (1 + α + β') + (α * β' + γ) := by
                rw [hsq (S.evalVar u vL)]; ring
        change (S.evalVar u vL + α) * (S.evalVar u vL + S.solveAux 0 vR + β) + γ =
          S.evalVar u vL + (α * β' + γ)
        rw [hid, hc1, mul_one]
  exact ⟨vL, vR, hleft, hright, hvL_base, hvR_base, hvL_ne_vR, hquad, hout_ne_gMin, hch_gMin,
    hauxL_exists, hauxL_ne_vR, hauxR_ne_vL⟩

/-- **Mishra–Santhanam §4.2 Restructuring Lemma (`AR` Input Parameterization)**:
From any same-dimension-irreducible state `S` (`d + 1 ≤ S.effDim`) computing a dimension-`d` affine
disperser `f`, at most two `AR` swaps produce an equivalent state `S₂` with identical `effDim`,
`potential`, `stepMeasure`, `numPairs`, and `semiSize`, still satisfying `IsIrreducibleSameDim`,
whose `topo`-minimal gate `gMin` is an `AND`-type gate reading two distinct parameters `x, y ∈ S₂.params`. -/
lemma exists_minimal_and_gate_with_param_inputs {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f) :
    ∃ (S₂ : FairSemiCircuit n) (gMin x y : ℕ),
      S₂.ComputesOnPairs f ∧
      S₂.IsIrreducibleSameDim f ∧
      S₂.effDim = S.effDim ∧
      S₂.numPairs = S.numPairs ∧
      S₂.semiSize = S.semiSize ∧
      S₂.potential = S.potential ∧
      S₂.stepMeasure = S.stepMeasure ∧
      gMin ∈ S₂.gateVars ∧
      (∀ g ∈ S₂.gateVars, S₂.topo gMin ≤ S₂.topo g) ∧
      (S₂.gates gMin).left = some x ∧
      (S₂.gates gMin).right = some y ∧
      x ∈ S₂.params ∧
      y ∈ S₂.params ∧
      x ≠ y ∧
      anfQuad (S₂.gates gMin).op = 1 ∧
      S₂.output.wire ≠ some gMin ∧
      (S₂.gateChildren gMin).Nonempty := by
  have hcard_ge2 := S.two_le_card_gateVars_of_computes_disperser hdisp hcomp heff
  have hnon : S.gateVars.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_min_topo_mem S.gateVars S.topo hnon with ⟨gMin, hgMin, hmin_topo⟩
  rcases S.minimal_gate_structure_of_irreducible hdisp hcomp heff hirr hgMin hmin_topo with
    ⟨vL, vR, hleft, hright, hvL_base, hvR_base, hvL_ne_vR, hquad, hout_ne, hch,
     hauxL_ex, hauxL_ne, hauxR_ne⟩
  have hstep1 :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.IsIrreducibleSameDim f ∧
        S₁.effDim = S.effDim ∧
        S₁.numPairs = S.numPairs ∧
        S₁.semiSize = S.semiSize ∧
        S₁.potential = S.potential ∧
        S₁.stepMeasure = S.stepMeasure ∧
        S₁.gateVars = S.gateVars ∧
        S₁.gates = S.gates ∧
        S₁.topo = S.topo ∧
        vL ∈ S₁.params ∧
        vR ∈ S₁.params ∪ S₁.auxVars := by
    rcases Finset.mem_union.mp hvL_base with hvLp | hvLa
    · exact ⟨S, hcomp, hirr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvLp, hvR_base⟩
    · rcases Finset.mem_union.mp hvR_base with hvRp | hvRa
      · rcases hauxL_ne hvLa hvRp with ⟨x₁, hx₁, hx₁_ne, hdep₁⟩
        let S₁ := S.swapParamAux x₁ vL hx₁ hvLa hdep₁
        rcases S.swapParamAux_spec hcomp x₁ vL hx₁ hvLa hdep₁ with
          ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, hmeas₁, hpot₁, _⟩
        have hirr₁ := S.isIrreducibleSameDim_swapParamAux hcomp hirr x₁ vL hx₁ hvLa hdep₁
        have hvLp₁ : vL ∈ S₁.params := by
          rw [S.swapParamAux_params x₁ vL hx₁ hvLa hdep₁]
          exact Finset.mem_insert_self _ _
        have hvRp₁ : vR ∈ S₁.params := by
          rw [S.swapParamAux_params x₁ vL hx₁ hvLa hdep₁]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₁_ne.symm, hvRp⟩)
        exact ⟨S₁, hcomp₁, hirr₁, heff₁, hnum₁, hsize₁, hpot₁, hmeas₁,
          S.swapParamAux_gateVars x₁ vL hx₁ hvLa hdep₁,
          S.swapParamAux_gates x₁ vL hx₁ hvLa hdep₁,
          S.swapParamAux_topo x₁ vL hx₁ hvLa hdep₁,
          hvLp₁, Finset.mem_union_left _ hvRp₁⟩
      · rcases hauxL_ex hvLa with ⟨x₁, hx₁, hdep₁⟩
        let S₁ := S.swapParamAux x₁ vL hx₁ hvLa hdep₁
        rcases S.swapParamAux_spec hcomp x₁ vL hx₁ hvLa hdep₁ with
          ⟨hcomp₁, _, hnum₁, heff₁, hsize₁, hmeas₁, hpot₁, _⟩
        have hirr₁ := S.isIrreducibleSameDim_swapParamAux hcomp hirr x₁ vL hx₁ hvLa hdep₁
        have hvLp₁ : vL ∈ S₁.params := by
          rw [S.swapParamAux_params x₁ vL hx₁ hvLa hdep₁]
          exact Finset.mem_insert_self _ _
        have hvRa₁ : vR ∈ S₁.auxVars := by
          rw [S.swapParamAux_auxVars x₁ vL hx₁ hvLa hdep₁]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvL_ne_vR.symm, hvRa⟩)
        exact ⟨S₁, hcomp₁, hirr₁, heff₁, hnum₁, hsize₁, hpot₁, hmeas₁,
          S.swapParamAux_gateVars x₁ vL hx₁ hvLa hdep₁,
          S.swapParamAux_gates x₁ vL hx₁ hvLa hdep₁,
          S.swapParamAux_topo x₁ vL hx₁ hvLa hdep₁,
          hvLp₁, Finset.mem_union_right _ hvRa₁⟩
  rcases hstep1 with
    ⟨S₁, hcomp₁, hirr₁, heff₁, hnum₁, hsize₁, hpot₁, hmeas₁, hgv₁, hgates₁, htopo₁, hvLp₁, hvRb₁⟩
  have hgMin₁ : gMin ∈ S₁.gateVars := by rw [hgv₁]; exact hgMin
  have hmin₁ : ∀ g ∈ S₁.gateVars, S₁.topo gMin ≤ S₁.topo g := by
    rw [hgv₁, htopo₁]; exact hmin_topo
  have hleft₁ : (S₁.gates gMin).left = some vL := by rw [hgates₁]; exact hleft
  have hright₁ : (S₁.gates gMin).right = some vR := by rw [hgates₁]; exact hright
  rcases S₁.minimal_gate_structure_of_irreducible hdisp hcomp₁ (heff₁ ▸ heff) hirr₁ hgMin₁ hmin₁ with
    ⟨vL', vR', hleft', hright', _, _, _, hquad₁, hout_ne₁, hch₁, _, _, hauxR_ne₁⟩
  have hvL_eq : vL' = vL := Option.some.inj (hleft'.symm.trans hleft₁)
  have hvR_eq : vR' = vR := Option.some.inj (hright'.symm.trans hright₁)
  rw [hvL_eq, hvR_eq] at hauxR_ne₁
  rcases Finset.mem_union.mp hvRb₁ with hvRp₁ | hvRa₁
  · exact ⟨S₁, gMin, vL, vR, hcomp₁, hirr₁, heff₁, hnum₁, hsize₁, hpot₁, hmeas₁,
      hgMin₁, hmin₁, hleft₁, hright₁, hvLp₁, hvRp₁, hvL_ne_vR, hquad₁, hout_ne₁, hch₁⟩
  · rcases hauxR_ne₁ hvRa₁ hvLp₁ with ⟨x₂, hx₂, hx₂_ne, hdep₂⟩
    let S₂ := S₁.swapParamAux x₂ vR hx₂ hvRa₁ hdep₂
    rcases S₁.swapParamAux_spec hcomp₁ x₂ vR hx₂ hvRa₁ hdep₂ with
      ⟨hcomp₂, _, hnum₂, heff₂, hsize₂, hmeas₂, hpot₂, _⟩
    have hirr₂ := S₁.isIrreducibleSameDim_swapParamAux hcomp₁ hirr₁ x₂ vR hx₂ hvRa₁ hdep₂
    have hvLp₂ : vL ∈ S₂.params := by
      rw [S₁.swapParamAux_params x₂ vR hx₂ hvRa₁ hdep₂]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx₂_ne.symm, hvLp₁⟩)
    have hvRp₂ : vR ∈ S₂.params := by
      rw [S₁.swapParamAux_params x₂ vR hx₂ hvRa₁ hdep₂]
      exact Finset.mem_insert_self _ _
    have hgv₂ : S₂.gateVars = S₁.gateVars := S₁.swapParamAux_gateVars x₂ vR hx₂ hvRa₁ hdep₂
    have hgates₂ : S₂.gates = S₁.gates := S₁.swapParamAux_gates x₂ vR hx₂ hvRa₁ hdep₂
    have htopo₂ : S₂.topo = S₁.topo := S₁.swapParamAux_topo x₂ vR hx₂ hvRa₁ hdep₂
    have hout₂ : S₂.output = S₁.output := S₁.swapParamAux_output x₂ vR hx₂ hvRa₁ hdep₂
    have hgMin₂ : gMin ∈ S₂.gateVars := by rw [hgv₂]; exact hgMin₁
    have hmin₂ : ∀ g ∈ S₂.gateVars, S₂.topo gMin ≤ S₂.topo g := by
      rw [hgv₂, htopo₂]; exact hmin₁
    refine ⟨S₂, gMin, vL, vR, hcomp₂, hirr₂, heff₂.trans heff₁, hnum₂.trans hnum₁,
      hsize₂.trans hsize₁, hpot₂.trans hpot₁, hmeas₂.trans hmeas₁,
      hgMin₂, hmin₂, by rw [hgates₂]; exact hleft₁, by rw [hgates₂]; exact hright₁,
      hvLp₂, hvRp₂, hvL_ne_vR, by rw [hgates₂]; exact hquad₁,
      by rw [hout₂]; exact hout_ne₁,
      by simpa [S₂] using hch₁⟩
/-- **`Case 4` (`x, y ∈ S.unpairedParams`)**:
Complements `x` and `y` in place as needed so `gMin` computes `x * y + γ`, creates pair `{x, y}`
via `PC` (`ΔW = -7`), and deletes both `gMin` and one gate child of `gMin` via `D1` (`Δs = -2`),
achieving `ΔeffDim = -1`, `Δpotential ≤ -9`, and `ΔstepMeasure < 0`. -/
lemma caseFour_step_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {gMin x y : ℕ} (hgMin : gMin ∈ S.gateVars)
    (hleft : (S.gates gMin).left = some x)
    (hright : (S.gates gMin).right = some y)
    (hx : x ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams) (hne : x ≠ y)
    (hquad : anfQuad (S.gates gMin).op = 1)
    (hch : (S.gateChildren gMin).Nonempty) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.effDim + 1 = S.effDim ∧
      S'.potential + 9 ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure := by
  have hop_and :
      ∀ a b : ZMod 2,
        (S.gates gMin).op a b =
          (a + anfRight (S.gates gMin).op) * (b + anfLeft (S.gates gMin).op) +
            (anfConst (S.gates gMin).op +
              anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op) := by
    rcases binaryOp_affine_or_andForm (S.gates gMin).op with ⟨hq0, _⟩ | ⟨_, hform⟩
    · rw [hquad] at hq0; exact (one_ne_zero hq0).elim
    · exact hform
  let α := anfRight (S.gates gMin).op
  let β := anfLeft (S.gates gMin).op
  let γ := anfConst (S.gates gMin).op + anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op
  let S₁ : FairSemiCircuit n := if α = 1 then S.complementUnpairedParam x hx else S
  have hS₁ :
      S₁.ComputesOnPairs f ∧
      S₁.params = S.params ∧
      S₁.pairedVars = S.pairedVars ∧
      S₁.effDim = S.effDim ∧
      S₁.semiSize = S.semiSize ∧
      S₁.potential = S.potential ∧
      S₁.stepMeasure = S.stepMeasure ∧
      S₁.gateVars = S.gateVars ∧
      (∀ g, (S₁.gates g).left = (S.gates g).left ∧ (S₁.gates g).right = (S.gates g).right) ∧
      (∀ a b : ZMod 2, (S₁.gates gMin).op a b = a * (b + β) + γ) := by
    rcases zmod_two_eq_zero_or_one α with hα0 | hα1
    · have hdef : S₁ = S := by simp [S₁, hα0]
      rw [hdef]
      refine ⟨hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun a b => ?_⟩
      rw [hop_and a b]
      change (a + α) * (b + β) + γ = a * (b + β) + γ
      rw [hα0, add_zero]
    · have hdef : S₁ = S.complementUnpairedParam x hx := by simp [S₁, hα1]
      rw [hdef]
      rcases S.complementUnpairedParam_spec hcomp x hx with ⟨hc₁, he₁, hs₁, hp₁, hm₁⟩
      refine ⟨hc₁, rfl, rfl, he₁, hs₁, hp₁, hm₁, rfl, fun _ => ⟨rfl, rfl⟩, fun a b => ?_⟩
      have hnot_rx : (S.gates gMin).right ≠ some x := by
        rw [hright]; exact fun h => hne (Option.some.inj h).symm
      change (S.gates gMin).op
          (if (S.gates gMin).left = some x then a + 1 else a)
          (if (S.gates gMin).right = some x then b + 1 else b) = a * (b + β) + γ
      simp only [hleft, hnot_rx, ↓reduceIte]
      rw [hop_and (a + 1) b]
      change (a + 1 + α) * (b + β) + γ = a * (b + β) + γ
      rw [hα1, add_assoc a 1 1, zmod_two_add_self, add_zero]
  rcases hS₁ with ⟨hcomp₁, hpar₁, hpair₁, heff₁, hsize₁, hpot₁, hmeas₁, hgv₁, hpins₁, hop₁⟩
  have hx₁ : x ∈ S₁.unpairedParams := by simpa [unpairedParams, hpar₁, hpair₁] using hx
  have hy₁ : y ∈ S₁.unpairedParams := by simpa [unpairedParams, hpar₁, hpair₁] using hy
  let S₂ : FairSemiCircuit n := if β = 1 then S₁.complementUnpairedParam y hy₁ else S₁
  have hS₂ :
      S₂.ComputesOnPairs f ∧
      S₂.params = S.params ∧
      S₂.pairedVars = S.pairedVars ∧
      S₂.effDim = S.effDim ∧
      S₂.semiSize = S.semiSize ∧
      S₂.potential = S.potential ∧
      S₂.stepMeasure = S.stepMeasure ∧
      S₂.gateVars = S.gateVars ∧
      (∀ g, (S₂.gates g).left = (S.gates g).left ∧ (S₂.gates g).right = (S.gates g).right) ∧
      (∀ a b : ZMod 2, (S₂.gates gMin).op a b = a * b + γ) := by
    rcases zmod_two_eq_zero_or_one β with hβ0 | hβ1
    · have hdef : S₂ = S₁ := by simp [S₂, hβ0]
      rw [hdef]
      refine ⟨hcomp₁, hpar₁, hpair₁, heff₁, hsize₁, hpot₁, hmeas₁, hgv₁, hpins₁, fun a b => ?_⟩
      rw [hop₁ a b, hβ0, add_zero]
    · have hdef : S₂ = S₁.complementUnpairedParam y hy₁ := by simp [S₂, hβ1]
      rw [hdef]
      rcases S₁.complementUnpairedParam_spec hcomp₁ y hy₁ with ⟨hc₂, he₂, hs₂, hp₂, hm₂⟩
      refine ⟨hc₂, hpar₁, hpair₁, he₂.trans heff₁, hs₂.trans hsize₁, hp₂.trans hpot₁,
        hm₂.trans hmeas₁, hgv₁, fun g => ⟨(hpins₁ g).1, (hpins₁ g).2⟩, fun a b => ?_⟩
      have hl₁ : (S₁.gates gMin).left = some x := by rw [(hpins₁ gMin).1, hleft]
      have hr₁ : (S₁.gates gMin).right = some y := by rw [(hpins₁ gMin).2, hright]
      have hnot_ly : (S₁.gates gMin).left ≠ some y := by
        rw [hl₁]; exact fun h => hne (Option.some.inj h)
      change (S₁.gates gMin).op
          (if (S₁.gates gMin).left = some y then a + 1 else a)
          (if (S₁.gates gMin).right = some y then b + 1 else b) = a * b + γ
      simp only [hnot_ly, hr₁, ↓reduceIte]
      rw [hop₁ a (b + 1), hβ1, add_assoc b 1 1, zmod_two_add_self, add_zero]
  rcases hS₂ with ⟨hcomp₂, hpar₂, hpair₂, heff₂, hsize₂, hpot₂, hmeas₂, hgv₂, hpins₂, hop₂⟩
  have hx₂ : x ∈ S₂.unpairedParams := by simpa [unpairedParams, hpar₂, hpair₂] using hx
  have hy₂ : y ∈ S₂.unpairedParams := by simpa [unpairedParams, hpar₂, hpair₂] using hy
  have hgMin₂ : gMin ∈ S₂.gateVars := by rw [hgv₂]; exact hgMin
  have hl₂ : (S₂.gates gMin).left = some x := by rw [(hpins₂ gMin).1, hleft]
  have hr₂ : (S₂.gates gMin).right = some y := by rw [(hpins₂ gMin).2, hright]
  have hx_used₂ : x ∈ S₂.usedUnpairedParams := by
    refine Finset.mem_filter.mpr ⟨hx₂, ?_⟩
    have hpos : 1 ≤ (S₂.gateChildren x).card :=
      Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inl hl₂⟩⟩
    unfold varDeg; omega
  have hy_used₂ : y ∈ S₂.usedUnpairedParams := by
    refine Finset.mem_filter.mpr ⟨hy₂, ?_⟩
    have hpos : 1 ≤ (S₂.gateChildren y).card :=
      Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inr hr₂⟩⟩
    unfold varDeg; omega
  let S₃ := S₂.createPair x y hx₂ hy₂ hne
  rcases S₂.createPair_spec hcomp₂ x y hx₂ hy₂ hne with
    ⟨hcomp₃, hzero_imp₃, heval₃, _, _, heff₃, _, _, hpot_drop₃⟩
  have hpot₃ : S₃.potential + 7 = S₂.potential := hpot_drop₃ hx_used₂ hy_used₂
  have hmeas₃ : S₃.stepMeasure = S₂.stepMeasure := rfl
  have hgMin₃ : gMin ∈ S₃.gateVars := hgMin₂
  have hgMin_sem₃ :
      ∀ u : ℕ → ZMod 2, S₃.inPairZeroSet u → S₃.evalVar u gMin = S₃.evalOpt u none + γ := by
    intro u hu₃
    have hxy0 : u x * u y = 0 := (hzero_imp₃ u hu₃).2
    rw [heval₃ u gMin, S₂.evalVar_gate u hgMin₂, hl₂, hr₂]
    dsimp [evalOpt]
    rw [S₂.evalVar_param u ((Finset.mem_sdiff.mp hx₂).1),
      S₂.evalVar_param u ((Finset.mem_sdiff.mp hy₂).1), hop₂, hxy0]
  let S₄ := S₃.deleteSingleInputGate gMin hgMin₃ none (Or.inl rfl) γ
  rcases S₃.deleteSingleInputGate_spec hcomp₃ gMin hgMin₃ none (Or.inl rfl) γ hgMin_sem₃ with
    ⟨hcomp₄, heff₄, _, _, _, hpot₄, hmeas₄⟩
  rcases hch with ⟨gCh, hgCh⟩
  rcases Finset.mem_filter.mp hgCh with ⟨hgCh_id, hgCh_lr⟩
  have hgCh_ne : gCh ≠ gMin := by
    intro heq
    subst heq
    rcases hgCh_lr with hl_self | hr_self
    · exact Nat.lt_irrefl _ ((S.gate_left_valid gCh hgCh_id gCh hl_self).2 hgCh_id)
    · exact Nat.lt_irrefl _ ((S.gate_right_valid gCh hgCh_id gCh hr_self).2 hgCh_id)
  have hgCh₄ : gCh ∈ S₄.gateVars :=
    Finset.mem_erase.mpr ⟨hgCh_ne, by rw [show S₃.gateVars = S.gateVars from hgv₂]; exact hgCh_id⟩
  have hgCh_const₄ : (S₄.gates gCh).left = none ∨ (S₄.gates gCh).right = none := by
    rcases hgCh_lr with hl_g | hr_g
    · left
      have hl₃ : (S₃.gates gCh).left = some gMin := by
        change (S₂.gates gCh).left = some gMin
        rw [(hpins₂ gCh).1, hl_g]
      change (rerouteSemiGate gMin none γ (S₃.gates gCh)).left = none
      simp [rerouteSemiGate, hl₃]
    · right
      have hr₃ : (S₃.gates gCh).right = some gMin := by
        change (S₂.gates gCh).right = some gMin
        rw [(hpins₂ gCh).2, hr_g]
      change (rerouteSemiGate gMin none γ (S₃.gates gCh)).right = none
      simp [rerouteSemiGate, hr₃]
  rcases S₄.deleteConstInputGate_exists hcomp₄ hgCh₄ hgCh_const₄ with
    ⟨tCh, htCh, offCh, hcomp₅, _, heff₅, _, _, hpot₅, hmeas₅⟩
  let S₅ := S₄.deleteSingleInputGate gCh hgCh₄ tCh htCh offCh
  dsimp only [S₅, S₄, S₃] at *
  exact ⟨_, hcomp₅, by omega, by omega, by omega⟩

/-- **`Case 5` (`k = 1`, Exactly One Input of `gMin` Paired)**:
Produces both the intermediate state `S₅` (used to refute `(q = 1, I = 1)` at `effDim = d + 1`)
and the final state `S₆` achieving `ΔeffDim = -1`, `Δpotential ≤ -10`, and `ΔstepMeasure < 0`. -/
lemma caseFive_single_paired_core {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f)
    {gMin pPair pUnp : ℕ} (hgMin : gMin ∈ S.gateVars)
    (hpins : ((S.gates gMin).left = some pUnp ∧ (S.gates gMin).right = some pPair) ∨
             ((S.gates gMin).left = some pPair ∧ (S.gates gMin).right = some pUnp))
    (hpPair : pPair ∈ S.pairedVars) (hpUnp : pUnp ∈ S.unpairedParams)
    (hquad : anfQuad (S.gates gMin).op = 1) :
    (∃ S_mid : FairSemiCircuit n,
        S_mid.ComputesOnPairs f ∧
        S_mid.effDim + 1 = S.effDim ∧
        S_mid.numPairs + 1 = S.numPairs ∧
        S_mid.usedUnpairedParams.card + 1 ≤ S.usedUnpairedParams.card ∧
        (∀ p ∈ S_mid.params, S_mid.output.wire ≠ some p)) ∧
    (∃ S_fin : FairSemiCircuit n,
        S_fin.ComputesOnPairs f ∧
        S_fin.effDim + 1 = S.effDim ∧
        S_fin.potential + 10 ≤ S.potential ∧
        S_fin.stepMeasure < S.stepMeasure) := by
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, _⟩
  have hop_and :
      ∀ a b : ZMod 2,
        (S.gates gMin).op a b =
          (a + anfRight (S.gates gMin).op) * (b + anfLeft (S.gates gMin).op) +
            (anfConst (S.gates gMin).op +
              anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op) := by
    rcases binaryOp_affine_or_andForm (S.gates gMin).op with ⟨hq0, _⟩ | ⟨_, hform⟩
    · rw [hquad] at hq0; exact (one_ne_zero hq0).elim
    · exact hform
  let α := anfRight (S.gates gMin).op
  let β := anfLeft (S.gates gMin).op
  let γ := anfConst (S.gates gMin).op + anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op
  let annBit : ZMod 2 := if (S.gates gMin).left = some pUnp then α else β
  let r := S.partner pPair
  have hr : r ∈ S.pairedVars := S.partner_mem pPair hpPair
  have hr_inv : S.partner r = pPair := S.partner_invol pPair hpPair
  have hpUnp_ne_pair : pUnp ≠ pPair := fun h => (Finset.mem_sdiff.mp hpUnp).2 (h ▸ hpPair)
  have hpUnp_ne_r : pUnp ≠ r := fun h => (Finset.mem_sdiff.mp hpUnp).2 (h ▸ hr)
  have hr_ne_pair : r ≠ pPair := S.partner_ne pPair hpPair
  rcases S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hpPair with
    ⟨heq_pair_emp, hgate_pair_card⟩
  rcases S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hr with
    ⟨_, hgate_r_card⟩
  have hgMin_in_pair : gMin ∈ S.gateChildren pPair := by
    refine Finset.mem_filter.mpr ⟨hgMin, ?_⟩
    rcases hpins with ⟨_, hr_p⟩ | ⟨hl_p, _⟩
    · exact Or.inr hr_p
    · exact Or.inl hl_p
  have hgate_pair_eq : S.gateChildren pPair = {gMin} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hgMin_in_pair, fun g hg => by
      rcases Finset.card_eq_one.mp hgate_pair_card with ⟨c, hc⟩
      rw [hc] at hgMin_in_pair hg
      exact (Finset.mem_singleton.mp hg).trans (Finset.mem_singleton.mp hgMin_in_pair).symm⟩
  rcases Finset.card_eq_one.mp hgate_r_card with ⟨gR, hgR_eq⟩
  have hgR_ch : gR ∈ S.gateChildren r := by rw [hgR_eq]; exact Finset.mem_singleton_self _
  have hgR_id : gR ∈ S.gateVars := (Finset.mem_filter.mp hgR_ch).1
  have hgR_ne_gMin : gR ≠ gMin := fun h =>
    Finset.disjoint_left.mp (S.disjoint_children_partner_of_irreducible hcomp hirr hpPair).2
      hgMin_in_pair (h ▸ hgR_ch)
  have hpUnp_used : pUnp ∈ S.usedUnpairedParams := by
    refine Finset.mem_filter.mpr ⟨hpUnp, ?_⟩
    have hg_in : gMin ∈ S.gateChildren pUnp := by
      refine Finset.mem_filter.mpr ⟨hgMin, ?_⟩
      rcases hpins with ⟨hl_u, _⟩ | ⟨_, hr_u⟩
      · exact Or.inl hl_u
      · exact Or.inr hr_u
    have hpos : 1 ≤ (S.gateChildren pUnp).card := Finset.card_pos.mpr ⟨gMin, hg_in⟩
    unfold varDeg; omega
  let S₃ := S.fixPairedZero r hr
  rcases S.fixPairedZero_spec hcomp r hr with
    ⟨hcomp₃, _, hnum₃, heff₃, hsize₃, hunp₃, _, hused₃, hmeas₃⟩
  rw [hr_inv] at hunp₃ hused₃
  have hpUnp₃ : pUnp ∈ S₃.unpairedParams := by
    rw [hunp₃]; exact Finset.mem_insert_of_mem hpUnp
  let S₄ := S₃.fixUnpairedConst pUnp hpUnp₃ annBit
  rcases S₃.fixUnpairedConst_spec hcomp₃ pUnp hpUnp₃ annBit with
    ⟨hcomp₄, _, hnum₄, heff₄, hsize₄, hused₄, _, _, hmeas₄⟩
  have hgMin_sem₄ :
      ∀ u : ℕ → ZMod 2, S₄.inPairZeroSet u → S₄.evalVar u gMin = S₄.evalOpt u none + γ := by
    intro u _
    have hgMin₄ : gMin ∈ S₄.gateVars := hgMin
    rw [S₄.evalVar_gate u hgMin₄]
    dsimp [evalOpt]
    rw [zero_add]
    change (rerouteSemiGate pUnp none annBit (rerouteSemiGate r none 0 (S.gates gMin))).op
        (S₄.evalOpt u (rerouteSemiGate pUnp none annBit (rerouteSemiGate r none 0 (S.gates gMin))).left)
        (S₄.evalOpt u (rerouteSemiGate pUnp none annBit (rerouteSemiGate r none 0 (S.gates gMin))).right) = γ
    have hnot_u_r : (some pUnp : Option ℕ) ≠ some r := fun h => hpUnp_ne_r (Option.some.inj h)
    have hnot_p_r : (some pPair : Option ℕ) ≠ some r := fun h => hr_ne_pair.symm (Option.some.inj h)
    have hnot_p_u : (some pPair : Option ℕ) ≠ some pUnp := fun h => hpUnp_ne_pair.symm (Option.some.inj h)
    rcases hpins with ⟨hl_u, hr_p⟩ | ⟨hl_p, hr_u⟩
    · have hann : annBit = α := by simp [annBit, hl_u]
      simp only [rerouteSemiGate, hl_u, hr_p, hnot_u_r, hnot_p_r, hnot_p_u, ↓reduceIte,
        evalOpt, zero_add]
      rw [hann, hop_and α (S₄.evalVar u pPair)]
      change (α + α) * (S₄.evalVar u pPair + β) + γ = γ
      rw [zmod_two_add_self, zero_mul, zero_add]
    · have hann : annBit = β := by
        have hne_opt : (S.gates gMin).left ≠ some pUnp := by rw [hl_p]; exact hnot_p_u
        simp [annBit, hne_opt]
      simp only [rerouteSemiGate, hl_p, hr_u, hnot_u_r, hnot_p_r, hnot_p_u, ↓reduceIte,
        evalOpt, zero_add]
      rw [hann, hop_and (S₄.evalVar u pPair) β]
      change (S₄.evalVar u pPair + α) * (β + β) + γ = γ
      rw [zmod_two_add_self, mul_zero, zero_add]
  let S₅ := S₄.deleteSingleInputGate gMin hgMin none (Or.inl rfl) γ
  rcases S₄.deleteSingleInputGate_spec hcomp₄ gMin hgMin none (Or.inl rfl) γ hgMin_sem₄ with
    ⟨hcomp₅, heff₅, hnum₅_eq, hsize₅, hused₅, _, hmeas₅⟩
  have hpPair_not_used₅ : pPair ∉ S₅.usedUnpairedParams := by
    intro hp_used
    have hp_deg := (Finset.mem_filter.mp hp_used).2
    have heq_p₅ : S₅.eqChildren pPair = ∅ := by
      have hsub : S₅.eqChildren pPair ⊆ S.eqChildren pPair :=
        Finset.Subset.trans (S₃.eqChildren_subset_fixUnpairedConst hpUnp₃ annBit pPair)
          (S.eqChildren_subset_fixPairedZero hr pPair)
      rw [heq_pair_emp] at hsub
      exact Finset.subset_empty.mp hsub
    have hgate_p₅ : S₅.gateChildren pPair = ∅ := by
      have hsub : S₅.gateChildren pPair ⊆ (S.gateChildren pPair).erase gMin :=
        Finset.Subset.trans (S₄.gateChildren_subset_deleteSingleInputGate_none hgMin γ pPair)
          (Finset.erase_subset_erase gMin
            (Finset.Subset.trans (S₃.gateChildren_subset_fixUnpairedConst hpUnp₃ annBit pPair)
              (S.gateChildren_subset_fixPairedZero hr pPair)))
      rw [hgate_pair_eq, Finset.erase_singleton] at hsub
      exact Finset.subset_empty.mp hsub
    unfold varDeg at hp_deg
    rw [heq_p₅, hgate_p₅, Finset.card_empty] at hp_deg
    omega
  have hused_sub₅ : S₅.usedUnpairedParams ⊆ S.usedUnpairedParams.erase pUnp := by
    intro z hz
    have hz₄ := hused₄ (hused₅ hz)
    rcases Finset.mem_erase.mp hz₄ with ⟨hz_ne_unp, hz₃⟩
    rcases Finset.mem_insert.mp (hused₃ hz₃) with rfl | hz_old
    · exact (hpPair_not_used₅ hz).elim
    · exact Finset.mem_erase.mpr ⟨hz_ne_unp, hz_old⟩
  have hused_card₅ : S₅.usedUnpairedParams.card + 1 ≤ S.usedUnpairedParams.card := by
    have hle := Finset.card_le_card hused_sub₅
    have her := Finset.card_erase_add_one hpUnp_used
    omega
  have hout_not_param₅ : ∀ p ∈ S₅.params, S₅.output.wire ≠ some p := by
    intro p hp₅ hwire
    have hp_old : p ∈ S.params := Finset.erase_subset _ _ (Finset.erase_subset _ _ hp₅)
    have hp_ne_wOut : wOut ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hp_old (h ▸ hwOut_gate)
    have hwire₃ : S₃.output.wire = none ∨ S₃.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq (Or.inr hwOut_wire)
    have hwire₄ : S₄.output.wire = none ∨ S₄.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq hwire₃
    have hwire₅ : S₅.output.wire = none ∨ S₅.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq hwire₄
    rcases hwire₅ with hnone | hsome
    · rw [hnone] at hwire; cases hwire
    · rw [hsome] at hwire; exact hp_ne_wOut (Option.some.inj hwire)
  have hnum₅ : S₅.numPairs + 1 = S.numPairs := by
    dsimp only [S₅, S₄, S₃] at hnum₃ hnum₄ hnum₅_eq ⊢
    omega
  have heff_mid : S₅.effDim + 1 = S.effDim := by
    dsimp only [S₅, S₄, S₃] at heff₃ heff₄ heff₅ ⊢
    omega
  have hgR₅ : gR ∈ S₅.gateVars := Finset.mem_erase.mpr ⟨hgR_ne_gMin, hgR_id⟩
  have hgR_const₅ : (S₅.gates gR).left = none ∨ (S₅.gates gR).right = none :=
    rerouteSemiGate_preserves_const (rerouteSemiGate_preserves_const
      (rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hgR_ch).2))
  rcases S₅.deleteConstInputGate_exists hcomp₅ hgR₅ hgR_const₅ with
    ⟨tR, htR, offR, hcomp₆, _, heff₆, hsize₆, hused₆, _, hmeas₆⟩
  let S₆ := S₅.deleteSingleInputGate gR hgR₅ tR htR offR
  have hused_card₆ : S₆.usedUnpairedParams.card + 1 ≤ S.usedUnpairedParams.card := by
    have hle := Finset.card_le_card hused₆
    dsimp only [S₆] at *
    omega
  have hnum₆ : S₆.numPairs + 1 = S.numPairs := hnum₅
  have hpot₆ : S₆.potential + 10 ≤ S.potential := by
    unfold potential
    dsimp only [S₆, S₅, S₄, S₃] at hsize₃ hsize₄ hsize₅ hsize₆ hnum₆ hused_card₆ ⊢
    omega
  have hmeas_all : S₆.stepMeasure < S.stepMeasure := by
    dsimp only [S₆, S₅, S₄, S₃] at hmeas₃ hmeas₄ hmeas₅ hmeas₆ ⊢
    omega
  have heff_fin : S₆.effDim + 1 = S.effDim := by
    dsimp only [S₆] at heff₆ ⊢
    omega
  exact ⟨⟨S₅, hcomp₅, heff_mid, hnum₅, hused_card₅, hout_not_param₅⟩,
    ⟨S₆, hcomp₆, heff_fin, hpot₆, hmeas_all⟩⟩

/-- **`Case 5` (`k = 2`, Both Inputs of `gMin` Paired — Third-Gate Elimination Dichotomy)**:
Produces both the intermediate state `S₆` (used to refute `(q = 2, I = 0)` at `effDim = d + 1`)
and a 3-gate-eliminated final state `S_fin` (`ΔsemiSize = -3`, `ΔnumPairs = -2`) achieving
`ΔeffDim = -1`, `Δpotential ≤ -9`, and `ΔstepMeasure < 0`. -/
lemma caseFive_both_paired_core {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f)
    {gMin x y : ℕ} (hgMin : gMin ∈ S.gateVars)
    (hleft : (S.gates gMin).left = some x) (hright : (S.gates gMin).right = some y)
    (hx : x ∈ S.pairedVars) (hy : y ∈ S.pairedVars) (hne : x ≠ y)
    (hquad : anfQuad (S.gates gMin).op = 1) :
    2 ≤ S.numPairs ∧
    (∃ S_mid : FairSemiCircuit n,
        S_mid.ComputesOnPairs f ∧
        S_mid.effDim + 1 = S.effDim ∧
        S_mid.numPairs + 2 = S.numPairs ∧
        S_mid.usedUnpairedParams ⊆ S.usedUnpairedParams ∧
        (∀ p ∈ S_mid.params, S_mid.output.wire ≠ some p)) ∧
    (∃ S_fin : FairSemiCircuit n,
        S_fin.ComputesOnPairs f ∧
        S_fin.effDim + 1 = S.effDim ∧
        S_fin.potential + 9 ≤ S.potential ∧
        S_fin.stepMeasure < S.stepMeasure) := by
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, hnot_both_base⟩
  have hop_and :
      ∀ a b : ZMod 2,
        (S.gates gMin).op a b =
          (a + anfRight (S.gates gMin).op) * (b + anfLeft (S.gates gMin).op) +
            (anfConst (S.gates gMin).op +
              anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op) := by
    rcases binaryOp_affine_or_andForm (S.gates gMin).op with ⟨hq0, _⟩ | ⟨_, hform⟩
    · rw [hquad] at hq0; exact (one_ne_zero hq0).elim
    · exact hform
  let α := anfRight (S.gates gMin).op
  let β := anfLeft (S.gates gMin).op
  let γ := anfConst (S.gates gMin).op + anfLeft (S.gates gMin).op * anfRight (S.gates gMin).op
  let rX := S.partner x
  let rY := S.partner y
  have hrX : rX ∈ S.pairedVars := S.partner_mem x hx
  have hrY : rY ∈ S.pairedVars := S.partner_mem y hy
  have hrX_inv : S.partner rX = x := S.partner_invol x hx
  have hrY_inv : S.partner rY = y := S.partner_invol y hy
  have hgMin_in_x : gMin ∈ S.gateChildren x := Finset.mem_filter.mpr ⟨hgMin, Or.inl hleft⟩
  have hgMin_in_y : gMin ∈ S.gateChildren y := Finset.mem_filter.mpr ⟨hgMin, Or.inr hright⟩
  have hy_ne_rX : y ≠ rX := fun h => by
    have hin : gMin ∈ S.gateChildren (S.partner x) := by
      change gMin ∈ S.gateChildren rX
      rw [← h]
      exact hgMin_in_y
    exact Finset.disjoint_left.mp (S.disjoint_children_partner_of_irreducible hcomp hirr hx).2
      hgMin_in_x hin
  have hx_ne_rY : x ≠ rY := fun h => by
    have hinv := congrArg S.partner h
    rw [hrY_inv] at hinv
    exact hy_ne_rX hinv.symm
  have hrY_ne_rX : rY ≠ rX := fun h => by
    have hinv := congrArg S.partner h
    rw [hrY_inv, hrX_inv] at hinv
    exact hne hinv.symm
  have hrX_ne_x : rX ≠ x := S.partner_ne x hx
  have hrY_ne_y : rY ≠ y := S.partner_ne y hy
  rcases S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hy with
    ⟨heq_y_emp, hgate_y_card⟩
  rcases S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hrX with
    ⟨_, hgate_rX_card⟩
  have hgate_y_eq : S.gateChildren y = {gMin} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hgMin_in_y, fun g hg => by
      rcases Finset.card_eq_one.mp hgate_y_card with ⟨c, hc⟩
      rw [hc] at hgMin_in_y hg
      exact (Finset.mem_singleton.mp hg).trans (Finset.mem_singleton.mp hgMin_in_y).symm⟩
  rcases Finset.card_eq_one.mp hgate_rX_card with ⟨gRX, hgRX_eq⟩
  have hgRX_ch : gRX ∈ S.gateChildren rX := by rw [hgRX_eq]; exact Finset.mem_singleton_self _
  have hgRX_id : gRX ∈ S.gateVars := (Finset.mem_filter.mp hgRX_ch).1
  have hgRX_ne_gMin : gRX ≠ gMin := fun h =>
    Finset.disjoint_left.mp (S.disjoint_children_partner_of_irreducible hcomp hirr hx).2
      hgMin_in_x (h ▸ hgRX_ch)
  rcases S.pairedVars_isolated_gate_of_irreducible hdisp hcomp heff hirr hrY with
    ⟨_, hgate_rY_card⟩
  rcases Finset.card_eq_one.mp hgate_rY_card with ⟨gRY, hgRY_eq⟩
  have hgRY_ch : gRY ∈ S.gateChildren rY := by rw [hgRY_eq]; exact Finset.mem_singleton_self _
  have hgRY_id : gRY ∈ S.gateVars := (Finset.mem_filter.mp hgRY_ch).1
  have hgRY_ne_gMin : gRY ≠ gMin := fun h =>
    Finset.disjoint_left.mp (S.disjoint_children_partner_of_irreducible hcomp hirr hy).2
      hgMin_in_y (h ▸ hgRY_ch)
  let S₃ := S.fixPairedZero rX hrX
  rcases S.fixPairedZero_spec hcomp rX hrX with
    ⟨hcomp₃, _, hnum₃, heff₃, hsize₃, hunp₃, _, hused₃, hmeas₃⟩
  rw [hrX_inv] at hunp₃ hused₃
  have hrY₃ : rY ∈ S₃.pairedVars := by
    change rY ∈ (S.pairedVars.erase rX).erase (S.partner rX)
    rw [hrX_inv]
    exact Finset.mem_erase.mpr ⟨hx_ne_rY.symm, Finset.mem_erase.mpr ⟨hrY_ne_rX, hrY⟩⟩
  let S₄ := S₃.fixPairedZero rY hrY₃
  rcases S₃.fixPairedZero_spec hcomp₃ rY hrY₃ with
    ⟨hcomp₄, _, hnum₄, heff₄, hsize₄, hunp₄, _, hused₄, hmeas₄⟩
  have hrY_inv₃ : S₃.partner rY = y := hrY_inv
  rw [hrY_inv₃] at hunp₄ hused₄
  have htwo_le_pairs : 2 ≤ S.numPairs := by
    dsimp only [S₄, S₃] at hnum₃ hnum₄
    omega
  have hx₄ : x ∈ S₄.unpairedParams := by
    rw [hunp₄, hunp₃]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let S₅ := S₄.fixUnpairedConst x hx₄ α
  rcases S₄.fixUnpairedConst_spec hcomp₄ x hx₄ α with
    ⟨hcomp₅, _, hnum₅, heff₅, hsize₅, hused₅, _, _, hmeas₅⟩
  have hgMin_sem₅ :
      ∀ u : ℕ → ZMod 2, S₅.inPairZeroSet u → S₅.evalVar u gMin = S₅.evalOpt u none + γ := by
    intro u _
    have hgMin₅ : gMin ∈ S₅.gateVars := hgMin
    rw [S₅.evalVar_gate u hgMin₅]
    dsimp [evalOpt]
    rw [zero_add]
    change (rerouteSemiGate x none α (rerouteSemiGate rY none 0 (rerouteSemiGate rX none 0 (S.gates gMin)))).op
        (S₅.evalOpt u (rerouteSemiGate x none α (rerouteSemiGate rY none 0 (rerouteSemiGate rX none 0 (S.gates gMin)))).left)
        (S₅.evalOpt u (rerouteSemiGate x none α (rerouteSemiGate rY none 0 (rerouteSemiGate rX none 0 (S.gates gMin)))).right) = γ
    have hx_ne_rX_opt : (some x : Option ℕ) ≠ some rX := fun h => hrX_ne_x.symm (Option.some.inj h)
    have hx_ne_rY_opt : (some x : Option ℕ) ≠ some rY := fun h => hx_ne_rY (Option.some.inj h)
    have hy_ne_rX_opt : (some y : Option ℕ) ≠ some rX := fun h => hy_ne_rX (Option.some.inj h)
    have hy_ne_rY_opt : (some y : Option ℕ) ≠ some rY := fun h => hrY_ne_y.symm (Option.some.inj h)
    have hy_ne_x_opt : (some y : Option ℕ) ≠ some x := fun h => hne.symm (Option.some.inj h)
    simp only [rerouteSemiGate, hleft, hright, hx_ne_rX_opt, hx_ne_rY_opt, hy_ne_rX_opt,
      hy_ne_rY_opt, hy_ne_x_opt, ↓reduceIte, evalOpt, zero_add]
    rw [hop_and α (S₅.evalVar u y)]
    change (α + α) * (S₅.evalVar u y + β) + γ = γ
    rw [zmod_two_add_self, zero_mul, zero_add]
  let S₆ := S₅.deleteSingleInputGate gMin hgMin none (Or.inl rfl) γ
  rcases S₅.deleteSingleInputGate_spec hcomp₅ gMin hgMin none (Or.inl rfl) γ hgMin_sem₅ with
    ⟨hcomp₆, heff₆, hnum₆_eq, hsize₆, hused₆, _, hmeas₆⟩
  have hy_not_used₆ : y ∉ S₆.usedUnpairedParams := by
    intro hy_used
    have hy_deg := (Finset.mem_filter.mp hy_used).2
    have heq_y₆ : S₆.eqChildren y = ∅ := by
      have hsub : S₆.eqChildren y ⊆ S.eqChildren y :=
        Finset.Subset.trans (S₄.eqChildren_subset_fixUnpairedConst hx₄ α y)
          (Finset.Subset.trans (S₃.eqChildren_subset_fixPairedZero hrY₃ y)
            (S.eqChildren_subset_fixPairedZero hrX y))
      rw [heq_y_emp] at hsub
      exact Finset.subset_empty.mp hsub
    have hgate_y₆ : S₆.gateChildren y = ∅ := by
      have hsub : S₆.gateChildren y ⊆ (S.gateChildren y).erase gMin :=
        Finset.Subset.trans (S₅.gateChildren_subset_deleteSingleInputGate_none hgMin γ y)
          (Finset.erase_subset_erase gMin
            (Finset.Subset.trans (S₄.gateChildren_subset_fixUnpairedConst hx₄ α y)
              (Finset.Subset.trans (S₃.gateChildren_subset_fixPairedZero hrY₃ y)
                (S.gateChildren_subset_fixPairedZero hrX y))))
      rw [hgate_y_eq, Finset.erase_singleton] at hsub
      exact Finset.subset_empty.mp hsub
    unfold varDeg at hy_deg
    rw [heq_y₆, hgate_y₆, Finset.card_empty] at hy_deg
    omega
  have hused_sub₆ : S₆.usedUnpairedParams ⊆ S.usedUnpairedParams := by
    intro z hz
    have hz₅ := hused₅ (hused₆ hz)
    rcases Finset.mem_erase.mp hz₅ with ⟨hz_ne_x, hz₄⟩
    rcases Finset.mem_insert.mp (hused₄ hz₄) with rfl | hz₃
    · exact (hy_not_used₆ hz).elim
    · rcases Finset.mem_insert.mp (hused₃ hz₃) with rfl | hz_old
      · exact (hz_ne_x rfl).elim
      · exact hz_old
  have hout_not_param₆ : ∀ p ∈ S₆.params, S₆.output.wire ≠ some p := by
    intro p hp₆ hwire
    have hp_old : p ∈ S.params :=
      Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.erase_subset _ _ hp₆))
    have hp_ne_wOut : wOut ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hp_old (h ▸ hwOut_gate)
    have hwire₃ : S₃.output.wire = none ∨ S₃.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq (Or.inr hwOut_wire)
    have hwire₄ : S₄.output.wire = none ∨ S₄.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq hwire₃
    have hwire₅ : S₅.output.wire = none ∨ S₅.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq hwire₄
    have hwire₆ : S₆.output.wire = none ∨ S₆.output.wire = some wOut :=
      rerouteSemiOutput_wire_none_or_eq hwire₅
    rcases hwire₆ with hnone | hsome
    · rw [hnone] at hwire; cases hwire
    · rw [hsome] at hwire; exact hp_ne_wOut (Option.some.inj hwire)
  have hnum₆ : S₆.numPairs + 2 = S.numPairs := by
    dsimp only [S₆, S₅, S₄, S₃] at hnum₃ hnum₄ hnum₅ hnum₆_eq ⊢
    omega
  have heff_mid : S₆.effDim + 1 = S.effDim := by
    dsimp only [S₆, S₅, S₄, S₃] at heff₃ heff₄ heff₅ heff₆ ⊢
    omega
  have hgRX₆ : gRX ∈ S₆.gateVars := Finset.mem_erase.mpr ⟨hgRX_ne_gMin, hgRX_id⟩
  have hrY_ne_rX_opt : (some rY : Option ℕ) ≠ some rX :=
    fun h => hrY_ne_rX (Option.some.inj h)
  have hfin_exists :
      ∃ S_fin : FairSemiCircuit n,
        S_fin.ComputesOnPairs f ∧
        S_fin.effDim + 1 = S.effDim ∧
        S_fin.potential + 9 ≤ S.potential ∧
        S_fin.stepMeasure < S.stepMeasure := by
    by_cases hsameR : gRY = gRX
    · have hgRX_rY : gRX ∈ S.gateChildren rY := hsameR ▸ hgRY_ch
      have hpins_gRX :
          ((S.gates gRX).left = some rX ∧ (S.gates gRX).right = some rY) ∨
          ((S.gates gRX).left = some rY ∧ (S.gates gRX).right = some rX) := by
        rcases (Finset.mem_filter.mp hgRX_ch).2 with hlX | hrX_pin <;>
          rcases (Finset.mem_filter.mp hgRX_rY).2 with hlY | hrY_pin
        · exact False.elim (hrY_ne_rX_opt (hlY.symm.trans hlX))
        · exact Or.inl ⟨hlX, hrY_pin⟩
        · exact Or.inr ⟨hlY, hrX_pin⟩
        · exact False.elim (hrY_ne_rX_opt (hrY_pin.symm.trans hrX_pin))
      have hout_ne_gRX : S.output.wire ≠ some gRX := by
        intro hout_eq
        have hw_eq : wOut = gRX := Option.some.inj (hwOut_wire.symm.trans hout_eq)
        subst hw_eq
        apply hnot_both_base
        rcases hpins_gRX with ⟨hlX, hrY_pin⟩ | ⟨hlY, hrX_pin⟩
        · refine ⟨fun v hv => ?_, fun v hv => ?_⟩
          · rw [hlX] at hv
            simp only [Option.mem_def, Option.some.injEq] at hv
            exact hv ▸ Finset.mem_union_left _ (S.paired_sub hrX)
          · rw [hrY_pin] at hv
            simp only [Option.mem_def, Option.some.injEq] at hv
            exact hv ▸ Finset.mem_union_left _ (S.paired_sub hrY)
        · refine ⟨fun v hv => ?_, fun v hv => ?_⟩
          · rw [hlY] at hv
            simp only [Option.mem_def, Option.some.injEq] at hv
            exact hv ▸ Finset.mem_union_left _ (S.paired_sub hrY)
          · rw [hrX_pin] at hv
            simp only [Option.mem_def, Option.some.injEq] at hv
            exact hv ▸ Finset.mem_union_left _ (S.paired_sub hrX)
      have hch_gRX : (S.gateChildren gRX).Nonempty := by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        rcases S.deleteUnusedGate_spec hcomp gRX hgRX_id hnot hout_ne_gRX with
          ⟨hc', he', _, _, _, hp', hm'⟩
        exact hirr ⟨_, hc', he', by omega, hm'⟩
      rcases hch_gRX with ⟨gCh, hgCh⟩
      rcases Finset.mem_filter.mp hgCh with ⟨hgCh_id, hgCh_lr⟩
      have hgCh_ne_gMin : gCh ≠ gMin := by
        intro heq
        subst heq
        rcases hgCh_lr with hl_ch | hr_ch
        · have hgx : gRX = x := Option.some.inj (hl_ch.symm.trans hleft)
          exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hx) (hgx ▸ hgRX_id)
        · have hgy : gRX = y := Option.some.inj (hr_ch.symm.trans hright)
          exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hy) (hgy ▸ hgRX_id)
      have hgCh_ne_gRX : gCh ≠ gRX := by
        intro heq
        subst heq
        rcases hgCh_lr with hl_self | hr_self
        · exact Nat.lt_irrefl _ ((S.gate_left_valid gCh hgCh_id gCh hl_self).2 hgCh_id)
        · exact Nat.lt_irrefl _ ((S.gate_right_valid gCh hgCh_id gCh hr_self).2 hgCh_id)
      have hgRX_both_none₆ : (S₆.gates gRX).left = none ∧ (S₆.gates gRX).right = none := by
        change (rerouteSemiGate gMin none γ
          (rerouteSemiGate x none α
            (rerouteSemiGate rY none 0
              (rerouteSemiGate rX none 0 (S.gates gRX))))).left = none ∧
          (rerouteSemiGate gMin none γ
            (rerouteSemiGate x none α
              (rerouteSemiGate rY none 0
                (rerouteSemiGate rX none 0 (S.gates gRX))))).right = none
        rcases hpins_gRX with ⟨hlX, hrY_pin⟩ | ⟨hlY, hrX_pin⟩
        · simp [rerouteSemiGate, hlX, hrY_pin, hrY_ne_rX_opt]
        · simp [rerouteSemiGate, hlY, hrX_pin]
      let cRX : ZMod 2 := (S₆.gates gRX).op 0 0
      have hgRX_sem₆ :
          ∀ u : ℕ → ZMod 2, S₆.inPairZeroSet u →
            S₆.evalVar u gRX = S₆.evalOpt u none + cRX := by
        intro u _
        rw [S₆.evalVar_gate u hgRX₆, hgRX_both_none₆.1, hgRX_both_none₆.2]
        dsimp [evalOpt, cRX]
        rw [zero_add]
      let S₇ := S₆.deleteSingleInputGate gRX hgRX₆ none (Or.inl rfl) cRX
      rcases S₆.deleteSingleInputGate_spec hcomp₆ gRX hgRX₆ none (Or.inl rfl) cRX hgRX_sem₆ with
        ⟨hcomp₇, heff₇, _, hsize₇, hused₇, _, hmeas₇⟩
      have hgCh₇ : gCh ∈ S₇.gateVars :=
        Finset.mem_erase.mpr ⟨hgCh_ne_gRX, Finset.mem_erase.mpr ⟨hgCh_ne_gMin, hgCh_id⟩⟩
      have hgRX_ne_rX_opt : (some gRX : Option ℕ) ≠ some rX := fun h =>
        Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hrX)
          (Option.some.inj h ▸ hgRX_id)
      have hgRX_ne_rY_opt : (some gRX : Option ℕ) ≠ some rY := fun h =>
        Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hrY)
          (Option.some.inj h ▸ hgRX_id)
      have hgRX_ne_x_opt : (some gRX : Option ℕ) ≠ some x := fun h =>
        Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hx)
          (Option.some.inj h ▸ hgRX_id)
      have hgRX_ne_gMin_opt : (some gRX : Option ℕ) ≠ some gMin :=
        fun h => hgRX_ne_gMin (Option.some.inj h)
      have hgCh_in_gRX₆ : (S₆.gates gCh).left = some gRX ∨ (S₆.gates gCh).right = some gRX := by
        rcases hgCh_lr with hl_ch | hr_ch
        · left
          change (rerouteSemiGate gMin none γ
            (rerouteSemiGate x none α
              (rerouteSemiGate rY none 0
                (rerouteSemiGate rX none 0 (S.gates gCh))))).left = some gRX
          simp [rerouteSemiGate, hl_ch, hgRX_ne_rX_opt, hgRX_ne_rY_opt,
            hgRX_ne_x_opt, hgRX_ne_gMin_opt]
        · right
          change (rerouteSemiGate gMin none γ
            (rerouteSemiGate x none α
              (rerouteSemiGate rY none 0
                (rerouteSemiGate rX none 0 (S.gates gCh))))).right = some gRX
          simp [rerouteSemiGate, hr_ch, hgRX_ne_rX_opt, hgRX_ne_rY_opt,
            hgRX_ne_x_opt, hgRX_ne_gMin_opt]
      have hgCh_const₇ : (S₇.gates gCh).left = none ∨ (S₇.gates gCh).right = none :=
        rerouteSemiGate_const_of_mem hgCh_in_gRX₆
      rcases S₇.deleteConstInputGate_exists hcomp₇ hgCh₇ hgCh_const₇ with
        ⟨tCh, htCh, offCh, hcomp₈, _, heff₈, hsize₈, hused₈, _, hmeas₈⟩
      let S₈ := S₇.deleteSingleInputGate gCh hgCh₇ tCh htCh offCh
      have hused_card₈ : S₈.usedUnpairedParams.card ≤ S.usedUnpairedParams.card :=
        Finset.card_le_card (Finset.Subset.trans hused₈ (Finset.Subset.trans hused₇ hused_sub₆))
      have hnum₈ : S₈.numPairs + 2 = S.numPairs := hnum₆
      have hpot₈ : S₈.potential + 9 ≤ S.potential := by
        unfold potential
        dsimp only [S₈, S₇, S₆, S₅, S₄, S₃] at hsize₃ hsize₄ hsize₅ hsize₆ hsize₇ hsize₈ hnum₈ hused_card₈ ⊢
        omega
      have hmeas_all : S₈.stepMeasure < S.stepMeasure := by
        dsimp only [S₈, S₇, S₆, S₅, S₄, S₃] at hmeas₃ hmeas₄ hmeas₅ hmeas₆ hmeas₇ hmeas₈ ⊢
        omega
      have heff_fin : S₈.effDim + 1 = S.effDim := by
        dsimp only [S₈, S₇] at heff₇ heff₈ ⊢
        omega
      exact ⟨S₈, hcomp₈, heff_fin, hpot₈, hmeas_all⟩
    · have hgRX_const₆ : (S₆.gates gRX).left = none ∨ (S₆.gates gRX).right = none :=
        rerouteSemiGate_preserves_const (rerouteSemiGate_preserves_const
          (rerouteSemiGate_preserves_const
            (rerouteSemiGate_const_of_mem (Finset.mem_filter.mp hgRX_ch).2)))
      rcases S₆.deleteConstInputGate_exists hcomp₆ hgRX₆ hgRX_const₆ with
        ⟨tRX, htRX, offRX, hcomp₇, _, heff₇, hsize₇, hused₇, _, hmeas₇⟩
      let S₇ := S₆.deleteSingleInputGate gRX hgRX₆ tRX htRX offRX
      have hgRY₆ : gRY ∈ S₆.gateVars := Finset.mem_erase.mpr ⟨hgRY_ne_gMin, hgRY_id⟩
      have hgRY₇ : gRY ∈ S₇.gateVars := Finset.mem_erase.mpr ⟨hsameR, hgRY₆⟩
      have hgRY_in_rY₃ : (S₃.gates gRY).left = some rY ∨ (S₃.gates gRY).right = some rY := by
        rcases (Finset.mem_filter.mp hgRY_ch).2 with hlY | hrY_pin
        · left
          change (rerouteSemiGate rX none 0 (S.gates gRY)).left = some rY
          simp [rerouteSemiGate, hlY, hrY_ne_rX_opt]
        · right
          change (rerouteSemiGate rX none 0 (S.gates gRY)).right = some rY
          simp [rerouteSemiGate, hrY_pin, hrY_ne_rX_opt]
      have hgRY_const₇ : (S₇.gates gRY).left = none ∨ (S₇.gates gRY).right = none :=
        rerouteSemiGate_preserves_const_any
          (rerouteSemiGate_preserves_const_any
            (rerouteSemiGate_preserves_const_any
              (rerouteSemiGate_const_of_mem hgRY_in_rY₃)))
      rcases S₇.deleteConstInputGate_exists hcomp₇ hgRY₇ hgRY_const₇ with
        ⟨tRY, htRY, offRY, hcomp₈, _, heff₈, hsize₈, hused₈, _, hmeas₈⟩
      let S₈ := S₇.deleteSingleInputGate gRY hgRY₇ tRY htRY offRY
      have hused_card₈ : S₈.usedUnpairedParams.card ≤ S.usedUnpairedParams.card :=
        Finset.card_le_card (Finset.Subset.trans hused₈ (Finset.Subset.trans hused₇ hused_sub₆))
      have hnum₈ : S₈.numPairs + 2 = S.numPairs := hnum₆
      have hpot₈ : S₈.potential + 9 ≤ S.potential := by
        unfold potential
        dsimp only [S₈, S₇, S₆, S₅, S₄, S₃] at hsize₃ hsize₄ hsize₅ hsize₆ hsize₇ hsize₈ hnum₈ hused_card₈ ⊢
        omega
      have hmeas_all : S₈.stepMeasure < S.stepMeasure := by
        dsimp only [S₈, S₇, S₆, S₅, S₄, S₃] at hmeas₃ hmeas₄ hmeas₅ hmeas₆ hmeas₇ hmeas₈ ⊢
        omega
      have heff_fin : S₈.effDim + 1 = S.effDim := by
        dsimp only [S₈, S₇] at heff₇ heff₈ ⊢
        omega
      exact ⟨S₈, hcomp₈, heff_fin, hpot₈, hmeas_all⟩
  exact ⟨htwo_le_pairs,
    ⟨S₆, hcomp₆, heff_mid, hnum₆, hused_sub₆, hout_not_param₆⟩,
    hfin_exists⟩

/-! ## Section E: Terminal `14 ≤ potential` Floor, Master Induction, and `4n - 9d + 5 u₀ + 5` Theorems -/

/-- **Terminal Potential Floor Theorem (`14 ≤ S.potential` at `effDim = d + 1`)**:
Every same-dimension-irreducible `FairSemiCircuit` at `effDim = d + 1` computing a dimension-`d`
affine disperser has tightened potential `S.potential = s + 3q + 5I ≥ 14`. -/
theorem fourteen_le_potential_at_succ_dim {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : S.effDim = d + 1) (hirr : S.IsIrreducibleSameDim f) :
    14 ≤ S.potential := by
  rcases S.exists_minimal_and_gate_with_param_inputs hdisp hcomp (le_of_eq heff.symm) hirr with
    ⟨S₂, gMin, x, y, hcomp₂, hirr₂, heff₂, _, _, hpot₂, _,
     hgMin₂, _, hleft₂, hright₂, hx₂, hy₂, hne, hquad₂, _, _⟩
  rw [← hpot₂]
  have heff₂_eq : S₂.effDim = d + 1 := heff₂.trans heff
  have hgv_ge2 : 2 ≤ S₂.gateVars.card :=
    S₂.two_le_card_gateVars_of_computes_disperser hdisp hcomp₂ (le_of_eq heff₂_eq.symm)
  have hsize_ge_gv : S₂.gateVars.card ≤ S₂.semiSize := by unfold semiSize; omega
  have hpin_bound : 2 * S₂.numPairs ≤ S₂.gateVars.card + 1 :=
    S₂.two_mul_numPairs_le_card_gateVars_succ_of_irreducible hdisp hcomp₂
      (le_of_eq heff₂_eq.symm) hirr₂
  rcases S₂.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp₂
    (le_of_eq heff₂_eq.symm) with ⟨wOut, hwOut_gate, hwOut_wire, _⟩
  by_cases hq3 : 3 ≤ S₂.numPairs
  · unfold potential; omega
  · by_cases hI3 : 3 ≤ S₂.usedUnpairedParams.card
    · unfold potential; omega
    · by_cases hq2 : S₂.numPairs = 2
      · by_cases hI1 : 1 ≤ S₂.usedUnpairedParams.card
        · unfold potential; omega
        · exfalso
          have hI0 : S₂.usedUnpairedParams.card = 0 := by omega
          have hI_emp : S₂.usedUnpairedParams = ∅ := Finset.card_eq_zero.mp hI0
          have hx_pair : x ∈ S₂.pairedVars := by
            by_contra hx_not_p
            have hx_used : x ∈ S₂.usedUnpairedParams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx₂, hx_not_p⟩, ?_⟩
              have hpos : 1 ≤ (S₂.gateChildren x).card :=
                Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inl hleft₂⟩⟩
              unfold varDeg; omega
            rw [hI_emp] at hx_used; exact Finset.notMem_empty _ hx_used
          have hy_pair : y ∈ S₂.pairedVars := by
            by_contra hy_not_p
            have hy_used : y ∈ S₂.usedUnpairedParams := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hy₂, hy_not_p⟩, ?_⟩
              have hpos : 1 ≤ (S₂.gateChildren y).card :=
                Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inr hright₂⟩⟩
              unfold varDeg; omega
            rw [hI_emp] at hy_used; exact Finset.notMem_empty _ hy_used
          rcases (S₂.caseFive_both_paired_core hdisp hcomp₂ (le_of_eq heff₂_eq.symm) hirr₂
            hgMin₂ hleft₂ hright₂ hx_pair hy_pair hne hquad₂).2.1 with
            ⟨S_mid, hcomp_m, heff_m, hnum_m, hused_m, hout_m⟩
          rw [hI_emp] at hused_m
          exact S_mid.false_of_zero_pairs_and_empty_used hdisp hcomp_m (by omega) (by omega)
            (Finset.subset_empty.mp hused_m) hout_m
      · by_cases hq1 : S₂.numPairs = 1
        · by_cases hI2 : 2 ≤ S₂.usedUnpairedParams.card
          · unfold potential; omega
          · exfalso
            by_cases hx_pair : x ∈ S₂.pairedVars
            · by_cases hy_pair : y ∈ S₂.pairedVars
              · have hge2 := (S₂.caseFive_both_paired_core hdisp hcomp₂ (le_of_eq heff₂_eq.symm)
                  hirr₂ hgMin₂ hleft₂ hright₂ hx_pair hy_pair hne hquad₂).1
                omega
              · have hy_unp : y ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hy₂, hy_pair⟩
                rcases (S₂.caseFive_single_paired_core hdisp hcomp₂ (le_of_eq heff₂_eq.symm) hirr₂
                  hgMin₂ (Or.inr ⟨hleft₂, hright₂⟩) hx_pair hy_unp hquad₂).1 with
                  ⟨S_mid, hcomp_m, heff_m, hnum_m, hused_m, hout_m⟩
                have hemp_m : S_mid.usedUnpairedParams = ∅ :=
                  Finset.card_eq_zero.mp (by omega)
                exact S_mid.false_of_zero_pairs_and_empty_used hdisp hcomp_m (by omega) (by omega)
                  hemp_m hout_m
            · have hx_unp : x ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hx₂, hx_pair⟩
              by_cases hy_pair : y ∈ S₂.pairedVars
              · rcases (S₂.caseFive_single_paired_core hdisp hcomp₂ (le_of_eq heff₂_eq.symm) hirr₂
                  hgMin₂ (Or.inl ⟨hleft₂, hright₂⟩) hy_pair hx_unp hquad₂).1 with
                  ⟨S_mid, hcomp_m, heff_m, hnum_m, hused_m, hout_m⟩
                have hemp_m : S_mid.usedUnpairedParams = ∅ :=
                  Finset.card_eq_zero.mp (by omega)
                exact S_mid.false_of_zero_pairs_and_empty_used hdisp hcomp_m (by omega) (by omega)
                  hemp_m hout_m
              · have hy_unp : y ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hy₂, hy_pair⟩
                have hx_used : x ∈ S₂.usedUnpairedParams := by
                  refine Finset.mem_filter.mpr ⟨hx_unp, ?_⟩
                  have hpos : 1 ≤ (S₂.gateChildren x).card :=
                    Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inl hleft₂⟩⟩
                  unfold varDeg; omega
                have hy_used : y ∈ S₂.usedUnpairedParams := by
                  refine Finset.mem_filter.mpr ⟨hy_unp, ?_⟩
                  have hpos : 1 ≤ (S₂.gateChildren y).card :=
                    Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inr hright₂⟩⟩
                  unfold varDeg; omega
                have hsub_xy : ({x, y} : Finset ℕ) ⊆ S₂.usedUnpairedParams := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption
                have hcard_xy : ({x, y} : Finset ℕ).card = 2 := by
                  rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
                have hle_xy := Finset.card_le_card hsub_xy
                omega
        · exfalso
          have hq0 : S₂.numPairs = 0 := by omega
          have hpaired_emp : S₂.pairedVars = ∅ := by
            have hc := S₂.two_mul_numPairs_eq_card_pairedVars
            rw [hq0, mul_zero] at hc
            exact Finset.card_eq_zero.mp hc.symm
          have hx_used : x ∈ S₂.usedUnpairedParams := by
            refine Finset.mem_filter.mpr ⟨by simp [unpairedParams, hpaired_emp, hx₂], ?_⟩
            have hpos : 1 ≤ (S₂.gateChildren x).card :=
              Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inl hleft₂⟩⟩
            unfold varDeg; omega
          have hy_used : y ∈ S₂.usedUnpairedParams := by
            refine Finset.mem_filter.mpr ⟨by simp [unpairedParams, hpaired_emp, hy₂], ?_⟩
            have hpos : 1 ≤ (S₂.gateChildren y).card :=
              Finset.card_pos.mpr ⟨gMin, Finset.mem_filter.mpr ⟨hgMin₂, Or.inr hright₂⟩⟩
            unfold varDeg; omega
          have hsub_xy : ({x, y} : Finset ℕ) ⊆ S₂.usedUnpairedParams := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hcard_xy : ({x, y} : Finset ℕ).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
          have hused_eq : S₂.usedUnpairedParams = {x, y} :=
            (Finset.eq_of_subset_of_card_le hsub_xy (by omega)).symm
          exact S₂.false_of_zero_pairs_and_two_used hdisp hcomp₂ heff₂_eq hq0
            hwOut_gate hwOut_wire hx₂ hy₂ hne (le_of_eq hused_eq)

/-- Unified `ΔeffDim = -1`, `Δpotential ≤ -9`, `ΔstepMeasure < 0` step from any same-dimension
irreducible state at `d + 1 ≤ S.effDim`. -/
lemma dim_drop_nine_step_exists {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hirr : S.IsIrreducibleSameDim f) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.effDim + 1 = S.effDim ∧
      S'.potential + 9 ≤ S.potential ∧
      S'.stepMeasure < S.stepMeasure := by
  rcases S.exists_minimal_and_gate_with_param_inputs hdisp hcomp heff hirr with
    ⟨S₂, gMin, x, y, hcomp₂, hirr₂, heff₂, _, _, hpot₂, hmeas₂,
     hgMin₂, _, hleft₂, hright₂, hx₂, hy₂, hne, hquad₂, _, hch₂⟩
  have heff₂_ge : d + 1 ≤ S₂.effDim := heff₂.symm ▸ heff
  have hstep₂ :
      ∃ S' : FairSemiCircuit n,
        S'.ComputesOnPairs f ∧
        S'.effDim + 1 = S₂.effDim ∧
        S'.potential + 9 ≤ S₂.potential ∧
        S'.stepMeasure < S₂.stepMeasure := by
    by_cases hx_pair : x ∈ S₂.pairedVars
    · by_cases hy_pair : y ∈ S₂.pairedVars
      · exact (S₂.caseFive_both_paired_core hdisp hcomp₂ heff₂_ge hirr₂
          hgMin₂ hleft₂ hright₂ hx_pair hy_pair hne hquad₂).2.2
      · have hy_unp : y ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hy₂, hy_pair⟩
        rcases (S₂.caseFive_single_paired_core hdisp hcomp₂ heff₂_ge hirr₂
          hgMin₂ (Or.inr ⟨hleft₂, hright₂⟩) hx_pair hy_unp hquad₂).2 with
          ⟨S', hc', he', hp', hm'⟩
        exact ⟨S', hc', he', by omega, hm'⟩
    · have hx_unp : x ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hx₂, hx_pair⟩
      by_cases hy_pair : y ∈ S₂.pairedVars
      · rcases (S₂.caseFive_single_paired_core hdisp hcomp₂ heff₂_ge hirr₂
          hgMin₂ (Or.inl ⟨hleft₂, hright₂⟩) hy_pair hx_unp hquad₂).2 with
          ⟨S', hc', he', hp', hm'⟩
        exact ⟨S', hc', he', by omega, hm'⟩
      · have hy_unp : y ∈ S₂.unpairedParams := Finset.mem_sdiff.mpr ⟨hy₂, hy_pair⟩
        exact S₂.caseFour_step_exists hcomp₂ hgMin₂ hleft₂ hright₂ hx_unp hy_unp hne hquad₂ hch₂
  rcases hstep₂ with ⟨S', hc', he', hp', hm'⟩
  exact ⟨S', hc', he'.trans heff₂, by omega, by rw [← hmeas₂]; exact hm'⟩

/-- **Master Parameter-Space Gate-Elimination Potential Theorem (`W ≥ 14 + 9 (effDim - (d + 1))`)**:
Every valid `FairSemiCircuit n` computing a dimension-`d` affine disperser `f` on `Z(P)` with
`d + 1 ≤ S.effDim` satisfies `14 + 9 * (S.effDim - (d + 1)) ≤ S.potential`. -/
theorem fourteen_add_nine_mul_sub_le_potential {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) :
    14 + 9 * (S.effDim - (d + 1)) ≤ S.potential := by
  suffices hmain :
      ∀ (μ : ℕ) (T : FairSemiCircuit n),
        T.stepMeasure = μ →
        T.ComputesOnPairs f →
        d + 1 ≤ T.effDim →
        14 + 9 * (T.effDim - (d + 1)) ≤ T.potential from
    hmain S.stepMeasure S rfl hcomp heff
  intro μ
  induction μ using Nat.strong_induction_on with
  | h μ ih =>
    intro T hμ hcompT heffT
    by_cases hirr : T.IsIrreducibleSameDim f
    · by_cases hbase : T.effDim = d + 1
      · have h14 := T.fourteen_le_potential_at_succ_dim hdisp hcompT hbase hirr
        rw [hbase]
        omega
      · have hgt : d + 2 ≤ T.effDim := by omega
        rcases T.dim_drop_nine_step_exists hdisp hcompT heffT hirr with
          ⟨T', hcomp', heff', hpot', hmeas'⟩
        have hih := ih T'.stepMeasure (hμ ▸ hmeas') T' rfl hcomp' (by omega)
        omega
    · unfold IsIrreducibleSameDim at hirr
      rcases Classical.not_not.mp hirr with ⟨T', hcomp', heff', hpot', hmeas'⟩
      have hih := ih T'.stepMeasure (hμ ▸ hmeas') T' rfl hcomp' (heff' ▸ heffT)
      rw [heff'] at hih
      exact le_trans hih hpot'

end FairSemiCircuit

/-- **Improved `(4n - 9d + 5 u₀ + 5)` Unrestricted General Boolean Circuit Lower Bound**:
Every unrestricted fan-in-two, unbounded-fan-out Boolean circuit `C : FullBinaryCircuit n` over
the complete sixteen-operation basis `B₂` that computes a dimension-`d` affine disperser
`f : (Fin n → ZMod 2) → ZMod 2` (`d + 1 ≤ n`) satisfies
`4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d`
(equivalently `|C| ≥ 4n - 9d + 5u₀ + 5`, achieving a `+ d + 5` super-constant gain over
Mishra–Santhanam `ECCC TR26-260` Rev 1 Theorem 4.1's `4n - 10d` bound and expanding the
non-trivial lower-bound regime from `d < (2/5) n` to `d < (4/9) n`). -/
theorem four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser_aux
    {n d : ℕ} (hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x) :
    4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d := by
  let S₀ := FairSemiCircuit.ofFullBinaryCircuit C
  have hcomp₀ : S₀.ComputesOnPairs f := FairSemiCircuit.ofFullBinaryCircuit_computes C hcomp
  have heff₀ : S₀.effDim = n := FairSemiCircuit.ofFullBinaryCircuit_effDim C
  have hpot_le : S₀.potential ≤ C.numGates + 5 * (n - C.syntacticUnusedInputs.card) :=
    FairSemiCircuit.ofFullBinaryCircuit_potential_le C
  have hunused_le : C.syntacticUnusedInputs.card ≤ n := by
    have hpart := C.card_syntacticUsed_add_unused
    omega
  have hpot_lb : 14 + 9 * (S₀.effDim - (d + 1)) ≤ S₀.potential :=
    S₀.fourteen_add_nine_mul_sub_le_potential hdisp hcomp₀ (by rw [heff₀]; exact hd)
  rw [heff₀] at hpot_lb
  omega

/-- Direct `(4n - 9d + 5)` general `B₂` circuit lower bound for every unrestricted
`FullBinaryCircuit n` computing a dimension-`d` affine disperser (`d + 1 ≤ n`). -/
theorem four_mul_inputs_add_five_le_of_affineDisperser_aux
    {n d : ℕ} (hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x) :
    4 * n + 5 ≤ C.numGates + 9 * d := by
  have h := four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser_aux hd C hdisp hcomp
  omega

/-- Direct linear-variety corollary: because every `d`-dimensional affine subspace of `𝔽₂ⁿ` is cut
out by `n - d` linear (hence degree `≤ 2`) equations and has cardinality `2^d`, every
`(n, n - d, 2^d)`-quadratic disperser is a dimension-`d` affine disperser and therefore requires
at least `4n - 9d + 5` gates over `B₂`. -/
theorem four_mul_inputs_add_five_le_of_quadraticDisperser_aux
    {n d : ℕ} (hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hq : IsQuadraticDisperser (n - d) (2 ^ d) f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x) :
    4 * n + 5 ≤ C.numGates + 9 * d :=
  four_mul_inputs_add_five_le_of_affineDisperser_aux hd C
    (isAffineDisperser_of_isQuadraticDisperser (by omega) hq) hcomp

end TruthMines.Results.PvsNPCircuitReductions
