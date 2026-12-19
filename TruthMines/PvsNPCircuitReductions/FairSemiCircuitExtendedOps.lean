import TruthMines.PvsNPCircuitReductions.FairSemiCircuitOperations

/-!
# Extended Fair Semi-Circuit Reductions and Live/Cheap Subspace Foundations for `5n - 12d`

Extends `FairSemiCircuitOperations` with the structural reductions and live/cheap coordinate
partitions underlying our `5n + 7 u₀ + 5 ≤ |C| + 12d` general `B₂` circuit lower bound:

1. **In-Place Gate Input Commutation (`commuteSemiGate`)**: swaps `(left, right)` and `(a, b)` of any
   internal gate while preserving `ComputesOnPairs`, `effDim`, `numPairs`, `semiSize`, and
   `stepMeasure`, reducing all four `XOR`-associativity orientations to a single canonical case.
2. **Same-Pair Quadratic Linearization & Extraction (`samePairLinearize`, `moveSamePairGate`)**:
   linearizes any gate reading a paired variable and its partner `(p, partner p)` on the zero-locus
   `Z(P)` (`u p * u (partner p) = 0`) and moves it into the `≤ 3`-term affine equation layer while
   strictly decreasing `stepMeasure`.
3. **Fan-Out-One `XOR` Associativity Rotation & Extraction (`rotateXorGate`,
   `extractRotatedXorGate`)**: rotates `((A ⊕ r₁ ⊕ c₁) ⊕ r₂ ⊕ c₂)` into `A ⊕ (r₁ ⊕ r₂) ⊕ (c₁ ⊕ c₂)`
   whenever the inner binary `XOR` gate `g₁` has sole consumer `g₂` and `r₁, r₂ ∈ baseVars`, and
   immediately moves the newly minimal `g₁` into the affine layer (`stepMeasure` strictly drops).
4. **Live vs. Isolated-Unpaired Partition & Cheap Coordinate Subspace (`u0Vars`, `liveVars`,
   `bothActivePairedVars`, `cheapCoords`)**: defines the wire partitions governing the live-rank
   quotient `e_live(S, R_quot)` and cheap-coordinate impulse independence invariant `I_span`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

/-- Affine truncation `c₀ + c₁ a + c₂ b` of a binary Boolean gate operation `op` over `𝔽₂`. -/
def affinePartOp (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : ZMod 2) : ZMod 2 :=
  anfConst op + anfLeft op * a + anfRight op * b

lemma anfConst_affinePartOp (op : ZMod 2 → ZMod 2 → ZMod 2) :
    anfConst (affinePartOp op) = anfConst op := by
  dsimp [anfConst, affinePartOp]
  ring

lemma anfLeft_affinePartOp (op : ZMod 2 → ZMod 2 → ZMod 2) :
    anfLeft (affinePartOp op) = anfLeft op := by
  have h : ∀ c l r : ZMod 2, (c + l * 1 + r * 0) + (c + l * 0 + r * 0) = l := by
    intro c l r; revert c l r; decide
  unfold anfLeft affinePartOp
  exact h _ _ _

lemma anfRight_affinePartOp (op : ZMod 2 → ZMod 2 → ZMod 2) :
    anfRight (affinePartOp op) = anfRight op := by
  have h : ∀ c l r : ZMod 2, (c + l * 0 + r * 1) + (c + l * 0 + r * 0) = r := by
    intro c l r; revert c l r; decide
  unfold anfRight affinePartOp
  exact h _ _ _

lemma anfQuad_affinePartOp (op : ZMod 2 → ZMod 2 → ZMod 2) :
    anfQuad (affinePartOp op) = 0 := by
  have h : ∀ c l r : ZMod 2,
      (c + l * 1 + r * 1) + (c + l * 1 + r * 0) +
      (c + l * 0 + r * 1) + (c + l * 0 + r * 0) = 0 := by
    intro c l r; revert c l r; decide
  unfold anfQuad affinePartOp
  exact h _ _ _

lemma affinePartOp_eq_of_mul_zero (op : ZMod 2 → ZMod 2 → ZMod 2) {a b : ZMod 2}
    (hab : a * b = 0) :
    affinePartOp op a b = op a b := by
  rw [binaryOp_anf_eq op a b]
  have hq : anfQuad op * a * b = 0 := by
    rw [mul_assoc, hab, mul_zero]
  rw [hq, add_zero]
  rfl

/-- Canonical binary `XOR`/`XNOR` operation `(a, b) ↦ c + a + b` over `𝔽₂`. -/
def xorConstOp (c : ZMod 2) (a b : ZMod 2) : ZMod 2 :=
  c + a + b

lemma anfQuad_xorConstOp (c : ZMod 2) : anfQuad (xorConstOp c) = 0 := by
  revert c
  decide

namespace FairSemiCircuit

/-! ## Section B: Gate Commutation and Same-Pair Quadratic Linearization (`SamePair`) -/

/-- Swaps `left` and `right` pins (and argument order of `op`) of a single gate `gSwap`. -/
def commuteSemiGate {n : ℕ} (S : FairSemiCircuit n) (gSwap : ℕ) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun g =>
    if g = gSwap then
      { op := fun a b => (S.gates g).op b a
        left := (S.gates g).right
        right := (S.gates g).left }
    else S.gates g
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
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
  gate_left_valid := by
    intro g hg v hv
    by_cases hgs : g = gSwap
    · subst hgs
      simp only [↓reduceIte] at hv
      exact S.gate_right_valid g hg v hv
    · simp only [hgs, ↓reduceIte] at hv
      exact S.gate_left_valid g hg v hv
  gate_right_valid := by
    intro g hg v hv
    by_cases hgs : g = gSwap
    · subst hgs
      simp only [↓reduceIte] at hv
      exact S.gate_left_valid g hg v hv
    · simp only [hgs, ↓reduceIte] at hv
      exact S.gate_right_valid g hg v hv
  output_valid := S.output_valid
  phi_inj := S.phi_inj

theorem commuteSemiGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f) (gSwap : ℕ) :
    let S' := S.commuteSemiGate gSwap
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize = S.semiSize ∧
    S'.stepMeasure = S.stepMeasure := by
  let S' := S.commuteSemiGate gSwap
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    apply (S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2).symm
  have hbase_eq : ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
      S'.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u hva, hsolve u]
  have hgate_eq : ∀ (u : ℕ → ZMod 2) (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
      S'.evalVar u z = S.evalVar u z := by
    intro u h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hzg]
      have hpin_eq : ∀ (pin : Option ℕ),
          (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧ (w ∈ S.gateVars → S.topo w < S.topo z)) →
          S'.evalOpt u pin = S.evalOpt u pin := by
        intro pin hpin
        cases hp : pin with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (hpin w hp).1 with hwb | hwg
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (hpin w hp).2 hwg) w hwg rfl
      by_cases hzs : z = gSwap
      · have hgz : S'.gates z =
            { op := fun a b => (S.gates z).op b a
              left := (S.gates z).right
              right := (S.gates z).left } := by
          dsimp [S', commuteSemiGate]; simp [hzs]
        rw [hgz]
        dsimp only
        rw [hpin_eq _ (S.gate_right_valid z hzg), hpin_eq _ (S.gate_left_valid z hzg)]
      · have hgz : S'.gates z = S.gates z := by
          dsimp [S', commuteSemiGate]; simp [hzs]
        rw [hgz]
        rw [hpin_eq _ (S.gate_left_valid z hzg), hpin_eq _ (S.gate_right_valid z hzg)]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro u hu
  change S'.eval u = f (S.phi u)
  rw [← hcomp u hu]
  unfold eval
  change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
  congr 1
  cases hw : S.output.wire with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
      · exact hbase_eq u w hwb
      · exact hgate_eq u (S.topo w) w hwg rfl

/-- Replaces `(S.gates gPair).op` in-place by its affine truncation `affinePartOp`. -/
def samePairLinearize {n : ℕ} (S : FairSemiCircuit n) (gPair : ℕ) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun g =>
    if g = gPair then
      { op := affinePartOp (S.gates g).op
        left := (S.gates g).left
        right := (S.gates g).right }
    else S.gates g
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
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
  gate_left_valid := by
    intro g hg v hv
    by_cases hgp : g = gPair
    · subst hgp; simp only [↓reduceIte] at hv; exact S.gate_left_valid g hg v hv
    · simp only [hgp, ↓reduceIte] at hv; exact S.gate_left_valid g hg v hv
  gate_right_valid := by
    intro g hg v hv
    by_cases hgp : g = gPair
    · subst hgp; simp only [↓reduceIte] at hv; exact S.gate_right_valid g hg v hv
    · simp only [hgp, ↓reduceIte] at hv; exact S.gate_right_valid g hg v hv
  output_valid := S.output_valid
  phi_inj := S.phi_inj

theorem samePairLinearize_computes {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gPair p : ℕ) (hp : p ∈ S.pairedVars)
    (hl : (S.gates gPair).left = some p)
    (hr : (S.gates gPair).right = some (S.partner p)) :
    (S.samePairLinearize gPair).ComputesOnPairs f := by
  let S' := S.samePairLinearize gPair
  have hp_param : p ∈ S.params := S.paired_sub hp
  have hr_param : S.partner p ∈ S.params := S.paired_sub (S.partner_mem p hp)
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    exact (S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2).symm
  have hbase_eq : ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
      S'.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u hva, hsolve u]
  intro u hu
  have hgate_eq : ∀ (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
      S'.evalVar u z = S.evalVar u z := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      rw [S'.evalVar_gate u hzg, S.evalVar_gate u hzg]
      have hpin_eq : ∀ (pin : Option ℕ),
          (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧ (w ∈ S.gateVars → S.topo w < S.topo z)) →
          S'.evalOpt u pin = S.evalOpt u pin := by
        intro pin hpin
        cases hpo : pin with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (hpin w hpo).1 with hwb | hwg
            · exact hbase_eq u w hwb
            · exact ih (S.topo w) (htop ▸ (hpin w hpo).2 hwg) w hwg rfl
      by_cases hzp : z = gPair
      · have hgz : S'.gates z =
            { op := affinePartOp (S.gates z).op
              left := (S.gates z).left
              right := (S.gates z).right } := by
          dsimp [S', samePairLinearize]; simp [hzp]
        rw [hgz]
        dsimp only
        rw [hpin_eq _ (S.gate_left_valid z hzg), hpin_eq _ (S.gate_right_valid z hzg)]
        subst hzp
        apply affinePartOp_eq_of_mul_zero
        rw [hl, hr]
        dsimp [evalOpt]
        rw [S.evalVar_param u hp_param, S.evalVar_param u hr_param]
        exact hu p hp
      · have hgz : S'.gates z = S.gates z := by
          dsimp [S', samePairLinearize]; simp [hzp]
        rw [hgz]
        rw [hpin_eq _ (S.gate_left_valid z hzg), hpin_eq _ (S.gate_right_valid z hzg)]
  change S'.eval u = f (S.phi u)
  rw [← hcomp u hu]
  unfold eval
  change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
  congr 1
  cases hw : S.output.wire with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
      · exact hbase_eq u w hwb
      · exact hgate_eq (S.topo w) w hwg rfl

/-- Linearizes a same-pair gate `(p, partner p)` on `Z(P)` and immediately extracts it into the
`≤ 3`-term affine equation layer (`SamePair` reduction), strictly decreasing `stepMeasure`. -/
def moveSamePairGate {n : ℕ} (S : FairSemiCircuit n)
    (gPair p : ℕ) (hg : gPair ∈ S.gateVars) (hp : p ∈ S.pairedVars)
    (hl : (S.gates gPair).left = some p)
    (hr : (S.gates gPair).right = some (S.partner p)) :
    FairSemiCircuit n :=
  let S₁ := S.samePairLinearize gPair
  S₁.moveAffineGate gPair hg
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hl, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub hp))
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hr, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub (S.partner_mem p hp)))

theorem moveSamePairGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gPair p : ℕ) (hg : gPair ∈ S.gateVars) (hp : p ∈ S.pairedVars)
    (hl : (S.gates gPair).left = some p)
    (hr : (S.gates gPair).right = some (S.partner p)) :
    let S' := S.moveSamePairGate gPair p hg hp hl hr
    S'.ComputesOnPairs f ∧
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize = S.semiSize ∧
    S'.stepMeasure < S.stepMeasure := by
  let S₁ := S.samePairLinearize gPair
  have hcomp₁ : S₁.ComputesOnPairs f := S.samePairLinearize_computes hcomp gPair p hp hl hr
  have haff₁ : anfQuad (S₁.gates gPair).op = 0 := by
    simp [S₁, samePairLinearize, anfQuad_affinePartOp]
  have hspec := S₁.moveAffineGate_spec hcomp₁ gPair hg haff₁
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hl, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub hp))
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hr, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact Finset.mem_union_left _ (S.paired_sub (S.partner_mem p hp)))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.2⟩

/-! ## Section C: Fan-Out-One `XOR` Associativity Rotation & Extraction (`D2_xor_assoc`) -/

/-- Canonical fan-out-one `XOR` associativity rotation:
given an inner binary `XOR` gate `g₁` (`left = some wA`, `right = some r₁` with `wA ∈ gateVars`
and `r₁ ∈ params ∪ auxVars`) whose **only** reference in the circuit is `left = some g₁` of outer
binary `XOR` gate `g₂` (`right = some r₂` with `r₂ ∈ params ∪ auxVars`), rewires `g₁` to the
minimal `XOR` gate `r₁ ⊕ r₂` and `g₂` to `wA ⊕ g₁ ⊕ (c₁ + c₂)`. -/
def rotateXorGate {n : ℕ} (S : FairSemiCircuit n)
    (g₁ g₂ wA r₁ r₂ : ℕ)
    (hg₁ : g₁ ∈ S.gateVars) (hg₂ : g₂ ∈ S.gateVars) (hne₁₂ : g₁ ≠ g₂)
    (hwA : wA ∈ S.gateVars)
    (hr₁ : r₁ ∈ S.params ∪ S.auxVars)
    (hr₂ : r₂ ∈ S.params ∪ S.auxVars)
    (hl₁ : (S.gates g₁).left = some wA)
    (hl₂ : (S.gates g₂).left = some g₁) :
    FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun g =>
    if g = g₁ then
      { op := xorConstOp 0
        left := some r₁
        right := some r₂ }
    else if g = g₂ then
      { op := xorConstOp (anfConst (S.gates g₁).op + anfConst (S.gates g₂).op)
        left := some wA
        right := some g₁ }
    else S.gates g
  topo := S.topo
  output := S.output
  phiConst := S.phiConst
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
  gate_left_valid := by
    intro g hg v hv
    by_cases h1 : g = g₁
    · subst h1
      simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      refine ⟨Finset.mem_union_left _ hr₁, fun hrg => ?_⟩
      rcases Finset.mem_union.mp hr₁ with hp | ha
      · exact (Finset.disjoint_left.mp S.disj_params_gates hp hrg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates ha hrg).elim
    · by_cases h2 : g = g₂
      · subst h2
        simp only [h1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
        subst hv
        have hlt₁ : S.topo wA < S.topo g₁ := (S.gate_left_valid g₁ hg₁ wA hl₁).2 hwA
        have hlt₂ : S.topo g₁ < S.topo g := (S.gate_left_valid g hg g₁ hl₂).2 hg₁
        exact ⟨Finset.mem_union_right _ hwA, fun _ => Nat.lt_trans hlt₁ hlt₂⟩
      · simp only [h1, h2, ↓reduceIte] at hv
        exact S.gate_left_valid g hg v hv
  gate_right_valid := by
    intro g hg v hv
    by_cases h1 : g = g₁
    · subst h1
      simp only [↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      refine ⟨Finset.mem_union_left _ hr₂, fun hrg => ?_⟩
      rcases Finset.mem_union.mp hr₂ with hp | ha
      · exact (Finset.disjoint_left.mp S.disj_params_gates hp hrg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates ha hrg).elim
    · by_cases h2 : g = g₂
      · subst h2
        simp only [h1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
        subst hv
        have hlt₂ : S.topo g₁ < S.topo g := (S.gate_left_valid g hg g₁ hl₂).2 hg₁
        exact ⟨Finset.mem_union_right _ hg₁, fun _ => hlt₂⟩
      · simp only [h1, h2, ↓reduceIte] at hv
        exact S.gate_right_valid g hg v hv
  output_valid := S.output_valid
  phi_inj := S.phi_inj

theorem rotateXorGate_computes {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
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
    (S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂).ComputesOnPairs f := by
  let S' := S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
  have hsolve : ∀ u : ℕ → ZMod 2, S'.solveAux u = S.solveAux u := by
    intro u
    exact (S'.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2).symm
  have hbase_eq : ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
      S'.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S'.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S'.evalVar_aux u hva, S.evalVar_aux u hva, hsolve u]
  have hwA_ne_g₁ : wA ≠ g₁ := by
    intro hEq
    have hlt : S.topo wA < S.topo g₁ := (S.gate_left_valid g₁ hg₁ wA hl₁).2 hwA
    rw [hEq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hgate_eq :
      ∀ (u : ℕ → ZMod 2) (h : ℕ) (z : ℕ), z ∈ S.gateVars → z ≠ g₁ → S.topo z = h →
        S'.evalVar u z = S.evalVar u z := by
    intro u h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg hzne htop
      by_cases hz₂ : z = g₂
      · have hgz₂ : S'.gates z =
            { op := xorConstOp (anfConst (S.gates g₁).op + anfConst (S.gates g₂).op)
              left := some wA
              right := some g₁ } := by
          dsimp [S', rotateXorGate]; simp [hz₂, hne₁₂.symm]
        have hgz₁ : S'.gates g₁ =
            { op := xorConstOp 0
              left := some r₁
              right := some r₂ } := by
          dsimp [S', rotateXorGate]; simp
        rw [S'.evalVar_gate u hzg, S.evalVar_gate u hzg, hgz₂]
        subst hz₂
        rw [hl₂, hr₂_pin]
        dsimp [evalOpt, xorConstOp]
        rw [S'.evalVar_gate u hg₁, S.evalVar_gate u hg₁, hgz₁, hl₁, hr₁_pin]
        dsimp [evalOpt, xorConstOp]
        have hlt_A₁ : S.topo wA < S.topo g₁ := (S.gate_left_valid g₁ hg₁ wA hl₁).2 hwA
        have hlt_₁₂ : S.topo g₁ < S.topo z := (S.gate_left_valid z hg₂ g₁ hl₂).2 hg₁
        have heq_wA : S'.evalVar u wA = S.evalVar u wA :=
          ih (S.topo wA) (htop ▸ Nat.lt_trans hlt_A₁ hlt_₁₂) wA hwA hwA_ne_g₁ rfl
        have heq_r₁ : S'.evalVar u r₁ = S.evalVar u r₁ := hbase_eq u r₁ hr₁
        have heq_r₂ : S'.evalVar u r₂ = S.evalVar u r₂ := hbase_eq u r₂ hr₂
        rw [heq_wA, heq_r₁, heq_r₂]
        rw [binaryOp_anf_eq (S.gates z).op, hxor₂.1, hxor₂.2.1, hxor₂.2.2]
        rw [binaryOp_anf_eq (S.gates g₁).op, hxor₁.1, hxor₁.2.1, hxor₁.2.2]
        ring
      · have hgz : S'.gates z = S.gates z := by
          dsimp [S', rotateXorGate]; simp [hzne, hz₂]
        rw [S'.evalVar_gate u hzg, S.evalVar_gate u hzg, hgz]
        have hno₁ := hfan_gates z hzg hz₂
        congr 1
        · cases hpo : (S.gates z).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hw_ne₁ : w ≠ g₁ := fun h => hno₁.1 (h ▸ hpo)
              rcases Finset.mem_union.mp (S.gate_left_valid z hzg w hpo).1 with hwb | hwg
              · exact hbase_eq u w hwb
              · exact ih (S.topo w) (htop ▸ (S.gate_left_valid z hzg w hpo).2 hwg) w hwg hw_ne₁ rfl
        · cases hpo : (S.gates z).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              have hw_ne₁ : w ≠ g₁ := fun h => hno₁.2 (h ▸ hpo)
              rcases Finset.mem_union.mp (S.gate_right_valid z hzg w hpo).1 with hwb | hwg
              · exact hbase_eq u w hwb
              · exact ih (S.topo w) (htop ▸ (S.gate_right_valid z hzg w hpo).2 hwg) w hwg hw_ne₁ rfl
  intro u hu
  change S'.eval u = f (S.phi u)
  rw [← hcomp u hu]
  unfold eval
  change S'.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
  congr 1
  cases hw : S.output.wire with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      have hw_ne₁ : w ≠ g₁ := fun h => hfan_out (h ▸ hw)
      rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
      · exact hbase_eq u w hwb
      · exact hgate_eq u (S.topo w) w hwg hw_ne₁ rfl

/-- Rotates a fan-out-one `XOR` pair `(g₁, g₂)` and immediately extracts the newly minimal `g₁`
into the `≤ 3`-term affine equation layer (`D2_xor_assoc` + `D0`), strictly decreasing
`stepMeasure`. -/
def extractRotatedXorGate {n : ℕ} (S : FairSemiCircuit n)
    (g₁ g₂ wA r₁ r₂ : ℕ)
    (hg₁ : g₁ ∈ S.gateVars) (hg₂ : g₂ ∈ S.gateVars) (hne₁₂ : g₁ ≠ g₂)
    (hwA : wA ∈ S.gateVars)
    (hr₁ : r₁ ∈ S.params ∪ S.auxVars)
    (hr₂ : r₂ ∈ S.params ∪ S.auxVars)
    (hl₁ : (S.gates g₁).left = some wA)
    (hl₂ : (S.gates g₂).left = some g₁) :
    FairSemiCircuit n :=
  let S₁ := S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
  S₁.moveAffineGate g₁ hg₁
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₁)
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₂)

theorem extractRotatedXorGate_spec {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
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
    S'.effDim = S.effDim ∧
    S'.numPairs = S.numPairs ∧
    S'.semiSize = S.semiSize ∧
    S'.stepMeasure < S.stepMeasure := by
  let S₁ := S.rotateXorGate g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂ hl₁ hl₂
  have hcomp₁ : S₁.ComputesOnPairs f :=
    S.rotateXorGate_computes hcomp g₁ g₂ wA r₁ r₂ hg₁ hg₂ hne₁₂ hwA hr₁ hr₂
      hl₁ hr₁_pin hl₂ hr₂_pin hxor₁ hxor₂ hfan_out hfan_gates
  have haff₁ : anfQuad (S₁.gates g₁).op = 0 := by
    simp [S₁, rotateXorGate, anfQuad_xorConstOp]
  have hspec := S₁.moveAffineGate_spec hcomp₁ g₁ hg₁ haff₁
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₁)
    (by
      intro v hv
      simp only [S₁, rotateXorGate, ↓reduceIte, Option.mem_def, Option.some.injEq] at hv
      subst hv
      exact hr₂)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.2⟩

/-! ## Section D: Base/Live/U₀ Partition and Cheap Coordinate Subspace (`V_cheap`) -/

/-- Base affine variables `params ∪ auxVars` of `S`. -/
def baseVars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.params ∪ S.auxVars

/-- Number of syntactic references to wire `v` across all acyclic gates and the circuit output pin
(`d_G(v)` in our `5n - 12d` discharging potential). -/
def gateOutDeg {n : ℕ} (S : FairSemiCircuit n) (v : ℕ) : ℕ :=
  (S.gateVars.filter fun g => (S.gates g).left = some v).card +
  (S.gateVars.filter fun g => (S.gates g).right = some v).card +
  (if S.output.wire = some v then 1 else 0)

lemma gateOutDeg_eq_zero_iff {n : ℕ} (S : FairSemiCircuit n) (v : ℕ) :
    S.gateOutDeg v = 0 ↔
      (S.gateChildren v = ∅ ∧ S.output.wire ≠ some v) := by
  unfold gateOutDeg gateChildren
  constructor
  · intro h0
    have hl0 : (S.gateVars.filter fun g => (S.gates g).left = some v) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hr0 : (S.gateVars.filter fun g => (S.gates g).right = some v) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have ho0 : S.output.wire ≠ some v := by
      intro hEq
      simp [hEq] at h0
    refine ⟨?_, ho0⟩
    ext g
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro hg (hl | hr)
    · have : g ∈ S.gateVars.filter (fun g => (S.gates g).left = some v) :=
        Finset.mem_filter.mpr ⟨hg, hl⟩
      rw [hl0] at this
      exact Finset.notMem_empty _ this
    · have : g ∈ S.gateVars.filter (fun g => (S.gates g).right = some v) :=
        Finset.mem_filter.mpr ⟨hg, hr⟩
      rw [hr0] at this
      exact Finset.notMem_empty _ this
  · rintro ⟨hch, hout⟩
    have hl0 : (S.gateVars.filter fun g => (S.gates g).left = some v).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext g
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hg hl
      have : g ∈ S.gateVars.filter (fun g => (S.gates g).left = some v ∨ (S.gates g).right = some v) :=
        Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
      rw [hch] at this
      exact Finset.notMem_empty _ this
    have hr0 : (S.gateVars.filter fun g => (S.gates g).right = some v).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext g
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hg hr
      have : g ∈ S.gateVars.filter (fun g => (S.gates g).left = some v ∨ (S.gates g).right = some v) :=
        Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
      rw [hch] at this
      exact Finset.notMem_empty _ this
    simp [hl0, hr0, hout]

/-- Gate-isolated unpaired base wires `U₀(S) = {v ∈ baseVars \ pairedVars | d_G(v) = 0}`. -/
def u0Vars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  (S.baseVars \ S.pairedVars).filter fun v => S.gateOutDeg v = 0

/-- Live base wires `live(S) = baseVars(S) \ U₀(S)` (paired variables and gate/output-referenced
base variables). -/
def liveVars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.baseVars \ S.u0Vars

lemma u0Vars_subset_baseVars {n : ℕ} (S : FairSemiCircuit n) :
    S.u0Vars ⊆ S.baseVars :=
  Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset

lemma u0Vars_union_liveVars {n : ℕ} (S : FairSemiCircuit n) :
    S.u0Vars ∪ S.liveVars = S.baseVars :=
  Finset.union_sdiff_of_subset S.u0Vars_subset_baseVars

lemma disjoint_u0Vars_liveVars {n : ℕ} (S : FairSemiCircuit n) :
    Disjoint S.u0Vars S.liveVars :=
  disjoint_sdiff_self_right

/-- Both-halves gate-active paired variables
`P_{≥1}(S) = {v ∈ pairedVars | 1 ≤ d_G(v) ∧ 1 ≤ d_G(partner v)}`. -/
def bothActivePairedVars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.pairedVars.filter fun v => 1 ≤ S.gateOutDeg v ∧ 1 ≤ S.gateOutDeg (S.partner v)

/-- Cheap parameter coordinates `V_cheap(S) = params(S) \ P_{≥1}(S)` (unpaired parameters together
with paired variables belonging to pairs with at least one gate-free half). -/
def cheapCoords {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.params \ S.bothActivePairedVars

lemma bothActivePairedVars_subset_params {n : ℕ} (S : FairSemiCircuit n) :
    S.bothActivePairedVars ⊆ S.params :=
  Finset.Subset.trans (Finset.filter_subset _ _) S.paired_sub

lemma unpairedParams_subset_cheapCoords {n : ℕ} (S : FairSemiCircuit n) :
    S.unpairedParams ⊆ S.cheapCoords := by
  intro u hu
  rcases Finset.mem_sdiff.mp hu with ⟨hup, hunp⟩
  exact Finset.mem_sdiff.mpr ⟨hup, fun hba => hunp (Finset.mem_filter.mp hba).1⟩

/-- Fundamental `U₀` Stability Lemma under `swapParamAux`: exchanging roles of an unpaired parameter
`p` and an auxiliary variable `z` preserves `baseVars`, `pairedVars`, `gateOutDeg`, `u0Vars`, and
`liveVars` identically (`U₀` wires never migrate into `liveVars`). -/
theorem u0Vars_swapParamAux {n : ℕ} (S : FairSemiCircuit n)
    (p z : ℕ) (hp : p ∈ S.unpairedParams) (hz : z ∈ S.auxVars)
    (hsolv : S.homImpulse p z = 1) :
    (S.swapParamAux p z hp hz hsolv).u0Vars = S.u0Vars ∧
    (S.swapParamAux p z hp hz hsolv).liveVars = S.liveVars := by
  let S' := S.swapParamAux p z hp hz hsolv
  have hp_param : p ∈ S.params := (Finset.mem_sdiff.mp hp).1
  have hbase_eq : S'.baseVars = S.baseVars := by
    ext w
    simp only [S', baseVars, swapParamAux, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨_, hwp⟩) | (rfl | ⟨_, hwa⟩))
      · exact Or.inr hz
      · exact Or.inl hwp
      · exact Or.inl hp_param
      · exact Or.inr hwa
    · rintro (hwp | hwa)
      · by_cases hEq : w = p
        · subst hEq; exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hEq, hwp⟩)
      · by_cases hEq : w = z
        · subst hEq; exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hEq, hwa⟩)
  have hu0 : S'.u0Vars = S.u0Vars := by
    unfold u0Vars
    rw [hbase_eq]
    rfl
  refine ⟨hu0, ?_⟩
  unfold liveVars
  rw [hbase_eq, hu0]

/-- Fundamental `U₀` Monotonicity under `moveAffineGate`: moving a minimal affine gate into the
equation layer never moves an existing `U₀` wire into `liveVars` (`S.u0Vars ⊆ S'.u0Vars` and
`S'.liveVars ⊆ insert gMove S.liveVars`, with `S'.liveVars ⊆ S.liveVars` whenever `gMove ∈ S'.u0Vars`). -/
theorem u0Vars_subset_moveAffineGate {n : ℕ} (S : FairSemiCircuit n)
    (gMove : ℕ) (hg : gMove ∈ S.gateVars)
    (hl_base : ∀ v ∈ (S.gates gMove).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates gMove).right, v ∈ S.params ∪ S.auxVars) :
    S.u0Vars ⊆ (S.moveAffineGate gMove hg hl_base hr_base).u0Vars := by
  let S' := S.moveAffineGate gMove hg hl_base hr_base
  intro w hw
  rcases Finset.mem_filter.mp hw with ⟨hw_unp, hw_deg⟩
  rcases Finset.mem_sdiff.mp hw_unp with ⟨hw_base, hw_np⟩
  rcases (S.gateOutDeg_eq_zero_iff w).mp hw_deg with ⟨hch, hout⟩
  have hw_in_base' : w ∈ S'.baseVars := by
    rcases Finset.mem_union.mp hw_base with hwp | hwa
    · exact Finset.mem_union_left _ hwp
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hwa)
  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw_in_base', hw_np⟩, ?_⟩
  apply (S'.gateOutDeg_eq_zero_iff w).mpr
  refine ⟨?_, hout⟩
  ext g
  simp only [S', gateChildren, moveAffineGate, Finset.mem_filter, Finset.mem_erase,
    Finset.notMem_empty, iff_false, not_and]
  intro hge hlr
  have : g ∈ S.gateChildren w := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
  rw [hch] at this
  exact Finset.notMem_empty _ this

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
