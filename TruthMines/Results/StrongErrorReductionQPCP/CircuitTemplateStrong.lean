module

public import TruthMines.Results.StrongErrorReductionQPCP.Statement
public import TruthMines.PerfectCompletenessQPCP.UniformCompilerTM

/-!
# Type Bridge to `PerfectCompletenessQPCP` and Deferred-Measurement Bell-Teleportation Circuit Templates

Establishes:
1. Exact syntactic, serialization, and matrix-semantic equivalences between
   `StrongErrorReductionQPCP.{UnivGate, CircuitSym, GateAdaptiveVerifier, GateNonAdaptiveVerifier}`
   and `PerfectCompletenessQPCP.{UnivGate, CircuitSym, GateAdaptiveVerifier, GateNonAdaptiveVerifier}`,
   yielding `encodeGateAdaptive_injective` and `encodeGateNonAdaptive_injective`.
2. Explicit wire layout and verifier-independent `TemplateCircuit` definitions
   (`selectTemplateStrong`, `fullDummyTrialCircuit`, `mwStepTemplate`, `verifyTemplateStrong`)
   implementing witness-preserving `R = 2^{r₀}` dummy path sampling, `T`-trial first-hit Bell-pair
   postselected teleportation, and `2 * N_half` deferred-measurement Marriott–Watrous alternating
   projections with reversible `stayCount` thresholding.
3. Gate-level compiler `compileGateStrong`, duplicate-free query validity
   (`validDistinctQueriesNA_compileGateStrong`), and explicit `{+, *}`-monotone polynomial bounds
   on workspace width and elementary `UnivGate` circuit sizes.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Syntactic, Serialization, and Matrix-Semantic Bridge to `PerfectCompletenessQPCP` -/

/-- Convert `StrongErrorReductionQPCP.UnivGate N` to `PerfectCompletenessQPCP.UnivGate N`. -/
def toPCUnivGate {N : ℕ} : UnivGate N → PerfectCompletenessQPCP.UnivGate N
  | .hadamard a => .hadamard a
  | .phaseS a => .phaseS a
  | .phaseSdg a => .phaseSdg a
  | .phaseT a => .phaseT a
  | .phaseTdg a => .phaseTdg a
  | .pauliX a => .pauliX a
  | .pauliZ a => .pauliZ a
  | .cnot c t h => .cnot c t h
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => .toffoli c₁ c₂ t h₁₂ h₁t h₂t

/-- Convert `PerfectCompletenessQPCP.UnivGate N` to `StrongErrorReductionQPCP.UnivGate N`. -/
def ofPCUnivGate {N : ℕ} : PerfectCompletenessQPCP.UnivGate N → UnivGate N
  | .hadamard a => .hadamard a
  | .phaseS a => .phaseS a
  | .phaseSdg a => .phaseSdg a
  | .phaseT a => .phaseT a
  | .phaseTdg a => .phaseTdg a
  | .pauliX a => .pauliX a
  | .pauliZ a => .pauliZ a
  | .cnot c t h => .cnot c t h
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t => .toffoli c₁ c₂ t h₁₂ h₁t h₂t

@[simp]
lemma ofPCUnivGate_toPCUnivGate {N : ℕ} (g : UnivGate N) :
    ofPCUnivGate (toPCUnivGate g) = g := by
  cases g <;> rfl

@[simp]
lemma toPCUnivGate_ofPCUnivGate {N : ℕ} (g : PerfectCompletenessQPCP.UnivGate N) :
    toPCUnivGate (ofPCUnivGate g) = g := by
  cases g <;> rfl

@[simp]
lemma evalUnivGate_toPCUnivGate {N : ℕ} (g : UnivGate N) :
    PerfectCompletenessQPCP.evalUnivGate (toPCUnivGate g) = evalUnivGate g := by
  cases g <;> rfl

@[simp]
lemma evalUnivGate_ofPCUnivGate {N : ℕ} (g : PerfectCompletenessQPCP.UnivGate N) :
    evalUnivGate (ofPCUnivGate g) = PerfectCompletenessQPCP.evalUnivGate g := by
  cases g <;> rfl

lemma evalUnivCircuit_map_toPCUnivGate {N : ℕ} (C : List (UnivGate N)) :
    PerfectCompletenessQPCP.evalUnivCircuit (C.map toPCUnivGate) = evalUnivCircuit C := by
  unfold PerfectCompletenessQPCP.evalUnivCircuit evalUnivCircuit
  suffices h : ∀ acc : Matrix (QubitBasis N) (QubitBasis N) ℂ,
      (C.map toPCUnivGate).foldl (fun a g => PerfectCompletenessQPCP.evalUnivGate g * a) acc =
        C.foldl (fun a g => evalUnivGate g * a) acc from h 1
  induction C with
  | nil => intro acc; rfl
  | cons g rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, evalUnivGate_toPCUnivGate]
      exact ih _

lemma evalUnivCircuit_map_ofPCUnivGate {N : ℕ} (C : List (PerfectCompletenessQPCP.UnivGate N)) :
    evalUnivCircuit (C.map ofPCUnivGate) = PerfectCompletenessQPCP.evalUnivCircuit C := by
  have h := evalUnivCircuit_map_toPCUnivGate (C.map ofPCUnivGate)
  rw [List.map_map] at h
  have hid : (toPCUnivGate ∘ @ofPCUnivGate N) = id := by
    funext g; exact toPCUnivGate_ofPCUnivGate g
  rw [hid, List.map_id] at h
  exact h.symm

/-- Equivalence between `StrongErrorReductionQPCP.CircuitSym` and `PerfectCompletenessQPCP.CircuitSym`. -/
def toPCCircuitSym : CircuitSym → PerfectCompletenessQPCP.CircuitSym
  | .tick => .tick
  | .sep => .sep
  | .stageSep => .stageSep
  | .opH => .opH
  | .opS => .opS
  | .opSdg => .opSdg
  | .opT => .opT
  | .opTdg => .opTdg
  | .opX => .opX
  | .opZ => .opZ
  | .opCNOT => .opCNOT
  | .opToffoli => .opToffoli

/-- Inverse equivalence from `PerfectCompletenessQPCP.CircuitSym` to `StrongErrorReductionQPCP.CircuitSym`. -/
def ofPCCircuitSym : PerfectCompletenessQPCP.CircuitSym → CircuitSym
  | .tick => .tick
  | .sep => .sep
  | .stageSep => .stageSep
  | .opH => .opH
  | .opS => .opS
  | .opSdg => .opSdg
  | .opT => .opT
  | .opTdg => .opTdg
  | .opX => .opX
  | .opZ => .opZ
  | .opCNOT => .opCNOT
  | .opToffoli => .opToffoli

@[simp]
lemma ofPCCircuitSym_toPCCircuitSym (s : CircuitSym) :
    ofPCCircuitSym (toPCCircuitSym s) = s := by
  cases s <;> rfl

@[simp]
lemma toPCCircuitSym_ofPCCircuitSym (s : PerfectCompletenessQPCP.CircuitSym) :
    toPCCircuitSym (ofPCCircuitSym s) = s := by
  cases s <;> rfl

lemma toPCCircuitSym_injective : Function.Injective toPCCircuitSym := fun a b h => by
  have h' := congrArg ofPCCircuitSym h
  simpa using h'

@[simp]
lemma encodeNatField_map_toPCCircuitSym (n : ℕ) :
    (encodeNatField n).map toPCCircuitSym = PerfectCompletenessQPCP.encodeNatField n := by
  simp [encodeNatField, PerfectCompletenessQPCP.encodeNatField, List.map_replicate, toPCCircuitSym]

@[simp]
lemma encodeNatField_map_ofPCCircuitSym (n : ℕ) :
    (PerfectCompletenessQPCP.encodeNatField n).map ofPCCircuitSym = encodeNatField n := by
  simp [encodeNatField, PerfectCompletenessQPCP.encodeNatField, List.map_replicate, ofPCCircuitSym]

@[simp]
lemma encodeUnivGate_map_toPCCircuitSym {N : ℕ} (g : UnivGate N) :
    (encodeUnivGate g).map toPCCircuitSym = PerfectCompletenessQPCP.encodeUnivGate (toPCUnivGate g) := by
  cases g <;> simp [encodeUnivGate, PerfectCompletenessQPCP.encodeUnivGate, toPCUnivGate, toPCCircuitSym]

@[simp]
lemma encodeUnivGate_map_ofPCCircuitSym {N : ℕ} (g : PerfectCompletenessQPCP.UnivGate N) :
    (PerfectCompletenessQPCP.encodeUnivGate g).map ofPCCircuitSym = encodeUnivGate (ofPCUnivGate g) := by
  cases g <;> simp [encodeUnivGate, PerfectCompletenessQPCP.encodeUnivGate, ofPCUnivGate, ofPCCircuitSym]

/-- Convert `GateAdaptiveVerifier q` to `PerfectCompletenessQPCP.GateAdaptiveVerifier q`. -/
def toPCGateAdaptive {q : ℕ} (D : GateAdaptiveVerifier q) : PerfectCompletenessQPCP.GateAdaptiveVerifier q where
  M := D.M
  w := D.w
  L := D.L
  hML := D.hML
  stageGates t := (D.stageGates t).map toPCUnivGate

/-- Convert `PerfectCompletenessQPCP.GateAdaptiveVerifier q` to `GateAdaptiveVerifier q`. -/
def ofPCGateAdaptive {q : ℕ} (D : PerfectCompletenessQPCP.GateAdaptiveVerifier q) : GateAdaptiveVerifier q where
  M := D.M
  w := D.w
  L := D.L
  hML := D.hML
  stageGates t := (D.stageGates t).map ofPCUnivGate

@[simp]
lemma ofPCGateAdaptive_toPCGateAdaptive {q : ℕ} (D : GateAdaptiveVerifier q) :
    ofPCGateAdaptive (toPCGateAdaptive D) = D := by
  rcases D with ⟨M, w, L, hML, stageGates⟩
  simp only [toPCGateAdaptive, ofPCGateAdaptive, GateAdaptiveVerifier.mk.injEq, true_and]
  apply heq_of_eq
  funext t
  induction stageGates t with
  | nil => rfl
  | cons g gs ih => simp [ih]

/-- Convert `PerfectCompletenessQPCP.GateNonAdaptiveVerifier` to `GateNonAdaptiveVerifier`. -/
def ofPCGateNonAdaptive (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier) : GateNonAdaptiveVerifier where
  M := G.M
  q' := G.q'
  w' := G.w'
  L' := G.L'
  hML := G.hML
  selectGates := G.selectGates.map ofPCUnivGate
  verifyGates := G.verifyGates.map ofPCUnivGate

/-- Convert `GateNonAdaptiveVerifier` to `PerfectCompletenessQPCP.GateNonAdaptiveVerifier`. -/
def toPCGateNonAdaptive (G : GateNonAdaptiveVerifier) : PerfectCompletenessQPCP.GateNonAdaptiveVerifier where
  M := G.M
  q' := G.q'
  w' := G.w'
  L' := G.L'
  hML := G.hML
  selectGates := G.selectGates.map toPCUnivGate
  verifyGates := G.verifyGates.map toPCUnivGate

@[simp]
lemma ofPCGateNonAdaptive_toPCGateNonAdaptive (G : GateNonAdaptiveVerifier) :
    ofPCGateNonAdaptive (toPCGateNonAdaptive G) = G := by
  cases G
  have hid1 : ∀ N, (@ofPCUnivGate N ∘ @toPCUnivGate N) = id := fun _ => by funext g; simp
  simp [toPCGateNonAdaptive, ofPCGateNonAdaptive, List.map_map, hid1]

lemma encodeGateAdaptive_map_toPCCircuitSym {q : ℕ} (D : GateAdaptiveVerifier q) :
    (encodeGateAdaptive D).map toPCCircuitSym = PerfectCompletenessQPCP.encodeGateAdaptive (toPCGateAdaptive D) := by
  simp only [encodeGateAdaptive, PerfectCompletenessQPCP.encodeGateAdaptive, toPCGateAdaptive, List.map_append,
    encodeNatField_map_toPCCircuitSym, List.map_flatMap, List.append_assoc]
  refine congrArg _ ( congrArg _ ( congrArg _ (List.flatMap_congr fun t _ => ?_)))
  simp [List.flatMap_map, toPCCircuitSym]

lemma encodeGateNonAdaptive_map_ofPCCircuitSym (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier) :
    (PerfectCompletenessQPCP.encodeGateNonAdaptive G).map ofPCCircuitSym =
      encodeGateNonAdaptive (ofPCGateNonAdaptive G) := by
  simp [PerfectCompletenessQPCP.encodeGateNonAdaptive, encodeGateNonAdaptive, ofPCGateNonAdaptive,
    List.map_append, List.map_flatMap, List.flatMap_map, ofPCCircuitSym, List.append_assoc]

lemma encodeGateNonAdaptive_map_toPCCircuitSym (G : GateNonAdaptiveVerifier) :
    (encodeGateNonAdaptive G).map toPCCircuitSym =
      PerfectCompletenessQPCP.encodeGateNonAdaptive (toPCGateNonAdaptive G) := by
  simp [PerfectCompletenessQPCP.encodeGateNonAdaptive, encodeGateNonAdaptive, toPCGateNonAdaptive,
    List.map_append, List.map_flatMap, List.flatMap_map, toPCCircuitSym, List.append_assoc]

/-- Injectivity of `encodeGateAdaptive`. -/
theorem encodeGateAdaptive_injective {q : ℕ} :
    Function.Injective (@encodeGateAdaptive q) := by
  intro D₁ D₂ h
  have hmap := congrArg (List.map toPCCircuitSym) h
  rw [encodeGateAdaptive_map_toPCCircuitSym, encodeGateAdaptive_map_toPCCircuitSym] at hmap
  have hpc := PerfectCompletenessQPCP.encodeGateAdaptive_injective hmap
  have h' := congrArg ofPCGateAdaptive hpc
  simpa using h'

/-- Injectivity of `encodeGateNonAdaptive`. -/
theorem encodeGateNonAdaptive_injective :
    Function.Injective encodeGateNonAdaptive := by
  intro G₁ G₂ h
  have hmap := congrArg (List.map toPCCircuitSym) h
  rw [encodeGateNonAdaptive_map_toPCCircuitSym, encodeGateNonAdaptive_map_toPCCircuitSym] at hmap
  have hpc := PerfectCompletenessQPCP.encodeGateNonAdaptive_injective hmap
  have h' := congrArg ofPCGateNonAdaptive hpc
  simpa using h'

@[simp]
lemma totalStageGates_toPCGateAdaptive {q : ℕ} (D : GateAdaptiveVerifier q) :
    PerfectCompletenessQPCP.totalStageGates (toPCGateAdaptive D) = totalStageGates D := by
  simp [PerfectCompletenessQPCP.totalStageGates, totalStageGates, toPCGateAdaptive]

/-! ### Exact Matrix-Semantic Equivalence Between `StrongErrorReductionQPCP` and `PC` -/

lemma stageUnitary_eq_pc {q : ℕ} (D : GateAdaptiveVerifier q) (t : Fin (q + 1)) :
    D.stageUnitary t = (toPCGateAdaptive D).toVerifier.stage t := by
  ext p₁ p₂
  change evalUnivCircuit (D.stageGates t)
      (encodeAdaptiveWires D.L D.w t.val p₁) (encodeAdaptiveWires D.L D.w t.val p₂) =
    (Matrix.reindex (PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv D.L D.w t.val)
      (PerfectCompletenessQPCP.decodeAdaptiveWiresEquiv D.L D.w t.val)
      (PerfectCompletenessQPCP.evalUnivCircuit ((D.stageGates t).map toPCUnivGate))) p₁ p₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, evalUnivCircuit_map_toPCUnivGate]
  rfl

lemma adaptivePrefixOp_eq_pc {q : ℕ} (D : GateAdaptiveVerifier q) :
    ∀ (t : ℕ) (ht : t ≤ q) (wires : Fin t ↪ Fin D.M),
      adaptivePrefixOp D t ht wires =
        PerfectCompletenessQPCP.adaptivePrefixOp (toPCGateAdaptive D).toVerifier t ht wires
  | 0, _, _ => rfl
  | t + 1, ht, wires => by
      simp only [adaptivePrefixOp, PerfectCompletenessQPCP.adaptivePrefixOp]
      rw [stageUnitary_eq_pc, adaptivePrefixOp_eq_pc D t (Nat.le_of_lt ht)]
      rfl

lemma validDistinctQueries_iff_pc {q : ℕ} (D : GateAdaptiveVerifier q) :
    D.ValidDistinctQueries ↔ PerfectCompletenessQPCP.ValidDistinctQueries (toPCGateAdaptive D).toVerifier := by
  unfold GateAdaptiveVerifier.ValidDistinctQueries PerfectCompletenessQPCP.ValidDistinctQueries
  refine and_congr Iff.rfl (forall_congr' fun t => forall_congr' fun ht =>
    forall_congr' fun wires => forall_congr' fun b => imp_congr Iff.rfl ?_)
  rw [stageUnitary_eq_pc, adaptivePrefixOp_eq_pc]
  rfl

lemma adaptiveOutcomeOp_eq_pc {q : ℕ} (D : GateAdaptiveVerifier q)
    (wires : Fin q ↪ Fin D.M) (accept : Bool) :
    adaptiveOutcomeOp D wires accept =
      PerfectCompletenessQPCP.adaptiveOutcomeOp (toPCGateAdaptive D).toVerifier wires accept := by
  unfold adaptiveOutcomeOp PerfectCompletenessQPCP.adaptiveOutcomeOp
  rw [stageUnitary_eq_pc, adaptivePrefixOp_eq_pc]
  rfl

lemma acceptProb_eq_pc {q : ℕ} (D : GateAdaptiveVerifier q)
    (ξ : DensityMatrix (QubitBasis D.M)) :
    D.acceptProb ξ = (toPCGateAdaptive D).toVerifier.acceptProb ξ.mat := by
  unfold GateAdaptiveVerifier.acceptProb PerfectCompletenessQPCP.AdaptiveQPCPVerifier.acceptProb
    PerfectCompletenessQPCP.AdaptiveQPCPVerifier.pathOutcomeProb
  refine Finset.sum_congr rfl fun wires _ => ?_
  dsimp only
  rw [adaptiveOutcomeOp_eq_pc]
  rfl

lemma selectUnitary_ofPC_eq (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier) :
    (ofPCGateNonAdaptive G).selectUnitary = G.toVerifier.selectUnitary := by
  ext ws₁ ws₂
  dsimp only [ofPCGateNonAdaptive] at ws₁ ws₂
  change evalUnivCircuit (G.selectGates.map ofPCUnivGate)
      (encodeNAWorkspaceWires G.q' G.L' G.w' ws₁)
      (encodeNAWorkspaceWires G.q' G.L' G.w' ws₂) =
    (PerfectCompletenessQPCP.evalUnivCircuit G.selectGates)
      ((PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv G.q' G.L' G.w').symm ws₁)
      ((PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv G.q' G.L' G.w').symm ws₂)
  rw [evalUnivCircuit_map_ofPCUnivGate]
  refine congrArg₂ _ ?_ ?_ <;>
    (funext k; dsimp [encodeNAWorkspaceWires, PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv])

lemma verifyUnitary_ofPC_eq (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier) :
    (ofPCGateNonAdaptive G).verifyUnitary = G.toVerifier.verifyUnitary := by
  ext p₁ p₂
  dsimp only [ofPCGateNonAdaptive] at p₁ p₂
  change evalUnivCircuit (G.verifyGates.map ofPCUnivGate)
      (encodeNAVerifyWires G.q' G.L' G.w' p₁)
      (encodeNAVerifyWires G.q' G.L' G.w' p₂) =
    (PerfectCompletenessQPCP.evalUnivCircuit G.verifyGates)
      ((PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv G.q' G.L' G.w').symm p₁)
      ((PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv G.q' G.L' G.w').symm p₂)
  rw [evalUnivCircuit_map_ofPCUnivGate]
  refine congrArg₂ _ ?_ ?_ <;>
    (funext k;
      unfold PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv
        PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv;
      simp only [Equiv.coe_fn_symm_mk];
      dsimp only [encodeNAVerifyWires, encodeNAWorkspaceWires])

lemma validDistinctQueriesNA_ofPC_iff (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier) :
    (ofPCGateNonAdaptive G).ValidDistinctQueriesNA ↔ PerfectCompletenessQPCP.ValidDistinctQueriesNA G.toVerifier := by
  unfold GateNonAdaptiveVerifier.ValidDistinctQueriesNA PerfectCompletenessQPCP.ValidDistinctQueriesNA
  have hsel := selectUnitary_ofPC_eq G
  dsimp only [ofPCGateNonAdaptive] at hsel ⊢
  refine and_congr Iff.rfl (forall_congr' fun raw => imp_congr Iff.rfl (forall_congr' fun s => ?_))
  rw [hsel]
  rfl

lemma naOutcomeOp_ofPC_eq (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier)
    (J : Fin G.q' ↪ Fin G.M) (accept : Bool) :
    naOutcomeOp (ofPCGateNonAdaptive G) J accept = PerfectCompletenessQPCP.naOutcomeOp G.toVerifier J accept := by
  have hsel := selectUnitary_ofPC_eq G
  have hver := verifyUnitary_ofPC_eq G
  unfold naOutcomeOp PerfectCompletenessQPCP.naOutcomeOp
  dsimp only [ofPCGateNonAdaptive] at hsel hver ⊢
  rw [hsel, hver]
  rfl

lemma acceptProbNA_ofPC_eq (G : PerfectCompletenessQPCP.GateNonAdaptiveVerifier)
    (ξ : DensityMatrix (QubitBasis G.M)) :
    (ofPCGateNonAdaptive G).acceptProbNA ξ = G.toVerifier.acceptProbNA ξ.mat := by
  unfold GateNonAdaptiveVerifier.acceptProbNA PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier.acceptProbNA
  change (∑ J : Fin G.q' ↪ Fin G.M, _) = _
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  rw [naOutcomeOp_ofPC_eq G J true]
  rfl

/-! ## 2. Explicit Disjoint Wire Layout for `selectTemplateStrong` and `verifyTemplateStrong` -/

/-- Prefix wire width `W₀ = selTotalWires M q w L (2 ^ r₀) 0` inherited from `PerfectCompletenessQPCP.selectTemplate`. -/
abbrev baseSelWires (M q w L r₀ : ℕ) : ℕ :=
  PerfectCompletenessQPCP.selTotalWires M q w L (2 ^ r₀) 0

/-- Marriott–Watrous active Stinespring ancilla register width (`mwWork`, tested for all-`false`
by `P₀`): `r₀` round-index bits, `T` Bell-pair dummy trials, `T` path-hit bits, `T` first-hit bits,
`1` accepting-hit bit, and `2 * q` active Bell-pair bits (`q` ref + `q` proof). -/
def mwWorkWidth (q w L r₀ T : ℕ) : ℕ :=
  r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L + T + T + 1 + 2 * q

/-- Clean scratch register width (`cleanScratch`, always restored to `false` after every classical
compute-act-uncompute subcircuit on every basis state). -/
def mwCleanScrWidth (q w L r₀ T : ℕ) : ℕ :=
  (r₀ + 1) + q * L + (2 * (q * L) + 1) + (T + 1) + (2 * L + 1) + 1 +
    (2 * q + 1) + (mwWorkWidth q w L r₀ T + 1)

/-- Deferred-measurement outcome, stay-indicator, and one-hot popcount DP register width for
`2 * N_half` alternating Marriott–Watrous steps. -/
def mwDeferredWidth (N_half : ℕ) : ℕ :=
  (2 * N_half) + (2 * N_half) + (2 * N_half + 1) * (2 * N_half + 1)

/-- Total extra workspace width appended after `PerfectCompletenessQPCP.compiledWorkspaceWidth M q w L (2 ^ r₀) 0`. -/
def extraStrongWidth (q w L r₀ T N_half : ℕ) : ℕ :=
  mwWorkWidth q w L r₀ T + mwCleanScrWidth q w L r₀ T + mwDeferredWidth N_half

/-- Total internal workspace width `w'` of the compiled strong-error-reduction non-adaptive verifier. -/
def strongWorkspaceWidth (M q w L r₀ T N_half : ℕ) : ℕ :=
  PerfectCompletenessQPCP.compiledWorkspaceWidth M q w L (2 ^ r₀) 0 + extraStrongWidth q w L r₀ T N_half

/-- Total selection circuit wire count `q' * L + 1 + w'`. -/
abbrev strongSelTotalWires (M q w L r₀ T N_half : ℕ) : ℕ :=
  PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀) * L + 1 + strongWorkspaceWidth M q w L r₀ T N_half

/-- Total verification circuit wire count `q' * L + 1 + w' + q'`. -/
abbrev strongVerTotalWires (M q w L r₀ T N_half : ℕ) : ℕ :=
  strongSelTotalWires M q w L r₀ T N_half + PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)

lemma strongSelTotalWires_eq_base_add_extra (M q w L r₀ T N_half : ℕ) :
    strongSelTotalWires M q w L r₀ T N_half =
      baseSelWires M q w L r₀ + extraStrongWidth q w L r₀ T N_half := by
  unfold strongSelTotalWires strongWorkspaceWidth baseSelWires PerfectCompletenessQPCP.selTotalWires
  omega

lemma baseSelWires_le_strongSel (M q w L r₀ T N_half : ℕ) :
    baseSelWires M q w L r₀ ≤ strongSelTotalWires M q w L r₀ T N_half := by
  rw [strongSelTotalWires_eq_base_add_extra]; omega

lemma strongSel_le_strongVer (M q w L r₀ T N_half : ℕ) :
    strongSelTotalWires M q w L r₀ T N_half ≤ strongVerTotalWires M q w L r₀ T N_half :=
  Nat.le_add_right _ _

lemma baseSelWires_le_strongVer (M q w L r₀ T N_half : ℕ) :
    baseSelWires M q w L r₀ ≤ strongVerTotalWires M q w L r₀ T N_half :=
  le_trans (baseSelWires_le_strongSel M q w L r₀ T N_half)
    (strongSel_le_strongVer M q w L r₀ T N_half)

/-- Canonical prefix embedding `Fin W₀ ↪ Fin strongSelTotalWires`. -/
def embBaseToStrongSel (M q w L r₀ T N_half : ℕ) :
    Fin (baseSelWires M q w L r₀) ↪ Fin (strongSelTotalWires M q w L r₀ T N_half) :=
  Fin.castLEEmb (baseSelWires_le_strongSel M q w L r₀ T N_half)

/-- Canonical prefix embedding `Fin strongSelTotalWires ↪ Fin strongVerTotalWires`. -/
def embStrongSelToVer (M q w L r₀ T N_half : ℕ) :
    Fin (strongSelTotalWires M q w L r₀ T N_half) ↪
      Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  Fin.castLEEmb (strongSel_le_strongVer M q w L r₀ T N_half)

/-- Canonical prefix embedding `Fin W₀ ↪ Fin strongVerTotalWires`. -/
def embBaseToStrongVer (M q w L r₀ T N_half : ℕ) :
    Fin (baseSelWires M q w L r₀) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  Fin.castLEEmb (baseSelWires_le_strongVer M q w L r₀ T N_half)

section StrongOffsets

variable (M q w L r₀ T N_half : ℕ)

-- Offsets inside `mwWork` `[baseSelWires, baseSelWires + mwWorkWidth)`
abbrev offMwWork : ℕ := baseSelWires M q w L r₀
abbrev offMwIdx : ℕ := offMwWork M q w L r₀
abbrev offMwTrials : ℕ := offMwIdx M q w L r₀ + r₀
abbrev offMwPathHit : ℕ := offMwTrials M q w L r₀ + T * PerfectCompletenessQPCP.dummyTrialWidth q w L
abbrev offMwFirstHit : ℕ := offMwPathHit M q w L r₀ T + T
abbrev offMwGoodAcc : ℕ := offMwFirstHit M q w L r₀ T + T
abbrev offMwActBell : ℕ := offMwGoodAcc M q w L r₀ T + 1

-- Offsets inside `cleanScratch` `[offMwWork + mwWorkWidth, + mwCleanScrWidth)`
abbrev offCleanScr : ℕ := offMwWork M q w L r₀ + mwWorkWidth q w L r₀ T
abbrev offScrPrefR0 : ℕ := offCleanScr M q w L r₀ T
abbrev offScrCurPath : ℕ := offScrPrefR0 M q w L r₀ T + (r₀ + 1)
abbrev offScrEqQL : ℕ := offScrCurPath M q w L r₀ T + q * L
abbrev offScrPrefT : ℕ := offScrEqQL M q w L r₀ T + (2 * (q * L) + 1)
abbrev offScrEqL : ℕ := offScrPrefT M q w L r₀ T + (T + 1)
abbrev offScrRouteMatch : ℕ := offScrEqL M q w L r₀ T + (2 * L + 1)
abbrev offScrGood : ℕ := offScrRouteMatch M q w L r₀ T + 1
abbrev offScrZero : ℕ := offScrGood M q w L r₀ T + (2 * q + 1)

-- Offsets inside `mwDeferred` `[offCleanScr + mwCleanScrWidth, strongSelTotalWires)`
abbrev offMwDeferred : ℕ := offCleanScr M q w L r₀ T + mwCleanScrWidth q w L r₀ T
abbrev offMwMeas : ℕ := offMwDeferred M q w L r₀ T
abbrev offMwStay : ℕ := offMwMeas M q w L r₀ T + 2 * N_half
abbrev offMwDP : ℕ := offMwStay M q w L r₀ T N_half + 2 * N_half

lemma offMwActBell_end :
    offMwActBell M q w L r₀ T + 2 * q = offCleanScr M q w L r₀ T := by
  unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials offMwIdx
    offCleanScr mwWorkWidth
  omega

lemma offScrZero_end :
    offScrZero M q w L r₀ T + (mwWorkWidth q w L r₀ T + 1) = offMwDeferred M q w L r₀ T := by
  unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
    offScrCurPath offScrPrefR0 offMwDeferred mwCleanScrWidth
  omega

lemma offMwDP_end :
    offMwDP M q w L r₀ T N_half + (2 * N_half + 1) * (2 * N_half + 1) =
      strongSelTotalWires M q w L r₀ T N_half := by
  rw [strongSelTotalWires_eq_base_add_extra]
  unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork
    extraStrongWidth mwDeferredWidth
  omega

lemma strongSel_lt_strongVer_bound :
    strongSelTotalWires M q w L r₀ T N_half ≤ strongVerTotalWires M q w L r₀ T N_half :=
  Nat.le_add_right _ _

/-- Control-synthesis scratch wire in `strongSelTotalWires`. -/
abbrev strongSelCtrlScratchWire : Fin (strongSelTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongSel M q w L r₀ T N_half (PerfectCompletenessQPCP.selCtrlScratchWire M q w L (2 ^ r₀) 0)

/-- Control-synthesis scratch wire in `strongVerTotalWires`. -/
abbrev strongVerCtrlScratchWire : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongVer M q w L r₀ T N_half (PerfectCompletenessQPCP.selCtrlScratchWire M q w L (2 ^ r₀) 0)

/-- Non-adaptive query index wire `(a, bit)` in `strongVerTotalWires`. -/
abbrev strongVerNAQueryWire (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) (bit : Fin L) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongVer M q w L r₀ T N_half (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit)

/-- Non-adaptive binary output wire in `strongVerTotalWires`. -/
abbrev strongVerNAOutWire : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongVer M q w L r₀ T N_half (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0)

/-- Dedicated `|1⟩`-toggle control wire in `strongVerTotalWires`. -/
abbrev strongVerOneWire : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongVer M q w L r₀ T N_half (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0)

/-- Sampled path wire `(r, s, bit)` (`r < 2 ^ r₀`) in `strongVerTotalWires`. -/
abbrev strongVerPathWire (r : Fin (2 ^ r₀)) (s : Fin q) (bit : Fin L) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  embBaseToStrongVer M q w L r₀ T N_half (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit)

/-- `i`-th wire (`i < mwWorkWidth`) of the `mwWork` Stinespring register in `strongVerTotalWires`. -/
abbrev mwWorkWire (i : Fin (mwWorkWidth q w L r₀ T)) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwWork M q w L r₀) (mwWorkWidth q w L r₀ T)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr at h2
      unfold strongVerTotalWires; omega)
    i.val i.isLt

/-- Round-index wire `b : Fin r₀` in `mwWork`. -/
abbrev mwIdxWire (b : Fin r₀) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwIdx M q w L r₀) r₀
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
      unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
      unfold strongVerTotalWires; omega)
    b.val b.isLt

/-- Sub-wire `u < dummyTrialWidth q w L` of Bell-pair dummy trial `t : Fin T` in `mwWork`. -/
abbrev mwTrialWire (t : Fin T) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwTrials M q w L r₀) (T * PerfectCompletenessQPCP.dummyTrialWidth q w L)
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
      unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
      unfold strongVerTotalWires; omega)
    (t.val * PerfectCompletenessQPCP.dummyTrialWidth q w L + u.val) (PerfectCompletenessQPCP.pairIdx_lt t.isLt u.isLt)

/-- Embedding of Bell-pair dummy trial `t : Fin T` into `strongVerTotalWires`. -/
abbrev mwTrialEmb (t : Fin T) :
    Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨mwTrialWire M q w L r₀ T N_half t, fun u₁ u₂ h => by
    have hv := PerfectCompletenessQPCP.mkBlockWire_inj h
    exact Fin.ext (by omega)⟩

/-- Flat path bit `k : Fin (q * L)` of Bell-pair dummy trial `t : Fin T`. -/
abbrev mwTrialPathFlatWire (t : Fin T) (k : Fin (q * L)) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  mwTrialWire M q w L r₀ T N_half t ⟨k.val, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩

/-- Output acceptance bit (`q * L + L`) of Bell-pair dummy trial `t : Fin T`. -/
abbrev mwTrialAccWire (t : Fin T) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  mwTrialWire M q w L r₀ T N_half t ⟨q * L + L, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩

/-- Bell reference half `s : Fin q` (`q * L + (L + 1 + w) + q + s`) of dummy trial `t : Fin T`. -/
abbrev mwTrialEnvWire (t : Fin T) (s : Fin q) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  mwTrialWire M q w L r₀ T N_half t
    ⟨q * L + (L + 1 + w) + q + s.val, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩

/-- Path-match indicator wire `t : Fin T` in `mwWork`. -/
abbrev mwPathHitWire (t : Fin T) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwPathHit M q w L r₀ T) T
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
      unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
      unfold strongVerTotalWires; omega)
    t.val t.isLt

/-- First-hit indicator wire `t : Fin T` in `mwWork`. -/
abbrev mwFirstHitWire (t : Fin T) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwFirstHit M q w L r₀ T) T
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwActBell offMwGoodAcc at h0
      unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
      unfold strongVerTotalWires; omega)
    t.val t.isLt

/-- Accepting first-hit flag (`1` wire) in `mwWork`. -/
abbrev mwGoodAccWire : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwGoodAcc M q w L r₀ T) 1
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwActBell at h0
      unfold offMwDP offMwStay offMwMeas offMwDeferred at h2
      unfold strongVerTotalWires; omega)
    0 Nat.zero_lt_one

/-- Contiguous `2 * q` active Bell-measurement wires (`0..q-1` = ref, `q..2*q-1` = pf) in `mwWork`. -/
abbrev mwActBellWire (k : Fin (2 * q)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwActBell M q w L r₀ T) (2 * q)
    (by
      have h0 := offMwActBell_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr at h2
      unfold offCleanScr at h0
      unfold strongVerTotalWires; omega)
    k.val k.isLt

/-- Active Bell reference wire `s : Fin q` (`mwActBellWire s`). -/
abbrev mwActRefWire (s : Fin q) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  mwActBellWire M q w L r₀ T N_half ⟨s.val, by omega⟩

/-- Active routed proof wire `s : Fin q` (`mwActBellWire (q + s)`). -/
abbrev mwActPfWire (s : Fin q) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  mwActBellWire M q w L r₀ T N_half ⟨q + s.val, by omega⟩

-- Clean scratch wire accessors
abbrev scrPrefR0Wire (s : Fin (r₀ + 1)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrPrefR0 M q w L r₀ T) (r₀ + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
        offScrCurPath at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrPrefR0Emb : Fin (r₀ + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨scrPrefR0Wire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩

abbrev scrCurPathFlatWire (k : Fin (q * L)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrCurPath M q w L r₀ T) (q * L)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    k.val k.isLt

abbrev scrCurPathWire (s : Fin q) (bit : Fin L) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  scrCurPathFlatWire M q w L r₀ T N_half ⟨s.val * L + bit.val, PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt⟩

abbrev scrEqQLWire (s : Fin (2 * (q * L) + 1)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrEqQL M q w L r₀ T) (2 * (q * L) + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrEqQLEmb : Fin (2 * (q * L) + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨scrEqQLWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩

abbrev scrPrefTWire (s : Fin (T + 1)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrPrefT M q w L r₀ T) (T + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood offScrRouteMatch offScrEqL at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrEqLWire (s : Fin (2 * L + 1)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrEqL M q w L r₀ T) (2 * L + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood offScrRouteMatch at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrEqLEmb : Fin (2 * L + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨scrEqLWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩

abbrev scrRouteMatchWire : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrRouteMatch M q w L r₀ T) 1
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero offScrGood at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    0 Nat.zero_lt_one

abbrev scrGoodWire (s : Fin (2 * q + 1)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrGood M q w L r₀ T) (2 * q + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offScrZero at h1
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrGoodEmb : Fin (2 * q + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨scrGoodWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩

abbrev scrZeroWire (s : Fin (mwWorkWidth q w L r₀ T + 1)) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offScrZero M q w L r₀ T) (mwWorkWidth q w L r₀ T + 1)
    (by
      have h1 := offScrZero_end M q w L r₀ T
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP offMwStay offMwMeas at h2
      unfold strongVerTotalWires; omega)
    s.val s.isLt

abbrev scrZeroEmb :
    Fin (mwWorkWidth q w L r₀ T + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨scrZeroWire M q w L r₀ T N_half, fun _ _ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩

-- Deferred Marriott–Watrous measurement, stay, DP, and real-proof wires
abbrev mwMeasWire (step : Fin (2 * N_half)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwMeas M q w L r₀ T) (2 * N_half)
    (by
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP offMwStay at h2
      unfold strongVerTotalWires; omega)
    step.val step.isLt

abbrev mwStayWire (step : Fin (2 * N_half)) : Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwStay M q w L r₀ T N_half) (2 * N_half)
    (by
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold offMwDP at h2
      unfold strongVerTotalWires; omega)
    step.val step.isLt

abbrev mwDPWire (p : Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mkBlockWire (offMwDP M q w L r₀ T N_half) ((2 * N_half + 1) * (2 * N_half + 1))
    (by
      have h2 := offMwDP_end M q w L r₀ T N_half
      unfold strongVerTotalWires; omega)
    (p.1.val * (2 * N_half + 1) + p.2.val) (PerfectCompletenessQPCP.pairIdx_lt p.1.isLt p.2.isLt)

abbrev mwDPEmb :
    (Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) ↪
      Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨mwDPWire M q w L r₀ T N_half, fun p₁ p₂ h => by
    obtain ⟨h1, h2⟩ := PerfectCompletenessQPCP.pairIdx_inj p₁.2.isLt p₂.2.isLt (PerfectCompletenessQPCP.mkBlockWire_inj h)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)⟩

/-- Active `q'`-qubit proof register wire `a : Fin (compiledQueryCount M q (2 ^ r₀))`. -/
abbrev strongVerProofWire (a : Fin (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))) :
    Fin (strongVerTotalWires M q w L r₀ T N_half) :=
  ⟨strongSelTotalWires M q w L r₀ T N_half + a.val, by unfold strongVerTotalWires; omega⟩

@[simp] lemma mwTrialEmb_apply (t : Fin T) (u : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    mwTrialEmb M q w L r₀ T N_half t u = mwTrialWire M q w L r₀ T N_half t u := rfl

@[simp] lemma scrPrefR0Emb_apply (s : Fin (r₀ + 1)) :
    scrPrefR0Emb M q w L r₀ T N_half s = scrPrefR0Wire M q w L r₀ T N_half s := rfl

@[simp] lemma scrEqQLEmb_apply (s : Fin (2 * (q * L) + 1)) :
    scrEqQLEmb M q w L r₀ T N_half s = scrEqQLWire M q w L r₀ T N_half s := rfl

@[simp] lemma scrEqLEmb_apply (s : Fin (2 * L + 1)) :
    scrEqLEmb M q w L r₀ T N_half s = scrEqLWire M q w L r₀ T N_half s := rfl

@[simp] lemma scrGoodEmb_apply (s : Fin (2 * q + 1)) :
    scrGoodEmb M q w L r₀ T N_half s = scrGoodWire M q w L r₀ T N_half s := rfl

@[simp] lemma scrZeroEmb_apply (s : Fin (mwWorkWidth q w L r₀ T + 1)) :
    scrZeroEmb M q w L r₀ T N_half s = scrZeroWire M q w L r₀ T N_half s := rfl

@[simp] lemma mwDPEmb_apply (p : Fin (2 * N_half + 1) × Fin (2 * N_half + 1)) :
    mwDPEmb M q w L r₀ T N_half p = mwDPWire M q w L r₀ T N_half p := rfl

end StrongOffsets

/-! ## 3. Verifier-Independent Circuit Templates (`selectTemplateStrong`, `verifyTemplateStrong`) -/

lemma fin_ne_of_val_ne {N : ℕ} {a b : Fin N} (h : a.val ≠ b.val) : a ≠ b :=
  fun heq => h (congrArg Fin.val heq)

/-- Full accepting/rejecting Bell-pair dummy trial circuit: runs `PerfectCompletenessQPCP.dummyTrialCircuit` (Bell-pair
prep + stages `0 .. q - 1` + path-history copy) followed by the final decision stage `q` on
`(dummyWS, bellSys 0 .. q - 1)`. -/
def fullDummyTrialCircuit {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) : PerfectCompletenessQPCP.TemplateCircuit q L w N :=
  let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  let stageWires : Fin (L + 1 + w + tLast.val) ↪ Fin N :=
    ⟨fun idx => blk ⟨q * L + idx.val, by unfold PerfectCompletenessQPCP.dummyTrialWidth; omega⟩,
     fun i₁ i₂ h => Fin.ext (by
       have hv := congrArg Fin.val (blk.injective h)
       dsimp at hv; omega)⟩
  PerfectCompletenessQPCP.dummyTrialCircuit oneW blk hone ++
    [.ctrlStage tLast false oneW stageWires (fun idx => hone _)]

/-- Selection circuit template for strong error reduction: lifts `PerfectCompletenessQPCP.selectTemplate M q w L (2^r₀) 0`
onto the prefix `[0, baseSelWires)` of `strongSelTotalWires`. -/
def selectTemplateStrong (M q w L r₀ T N_half : ℕ) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongSelTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mapTemplateCircuit (embBaseToStrongSel M q w L r₀ T N_half)
    (PerfectCompletenessQPCP.selectTemplate M q w L (2 ^ r₀) 0)

section VerifyStrongTemplates

variable (M q w L r₀ T N_half : ℕ)

/-- Reversible multiplexer XORing `selPathWire r s bit` (`r = bitVecToNat mwIdx`) into
`scrCurPathWire s bit`, restoring `scrPrefR0Wire` to `false` and `mwIdxWire` to its input value. -/
def compCurPathCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange (2 ^ r₀)).flatMap fun r =>
    let flipR : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      (List.finRange r₀).flatMap fun b =>
        if r.val.testBit b.val then [.pauliX (mwIdxWire M q w L r₀ T N_half b)] else []
    let pmZero : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      PerfectCompletenessQPCP.prefixMatchCircuit
        (mwIdxWire M q w L r₀ T N_half)
        (fun _ => false)
        (scrPrefR0Emb M q w L r₀ T N_half)
        (fun b s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit offMwTrials at h0
          simp only [scrPrefR0Emb_apply, mwIdxWire, scrPrefR0Wire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offScrPrefR0; omega))
    let compR := flipR ++ pmZero
    let ctrlR := scrPrefR0Wire M q w L r₀ T N_half (Fin.last r₀)
    let copyR : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      (List.finRange q).flatMap fun s =>
        (List.finRange L).map fun bit =>
          .toffoli ctrlR
            (strongVerPathWire M q w L r₀ T N_half r s bit)
            (scrCurPathWire M q w L r₀ T N_half s bit)
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              dsimp only [ctrlR]
              simp only [scrPrefR0Wire, PerfectCompletenessQPCP.mkBlockWire_val]
              unfold offScrPrefR0 offCleanScr offMwWork; omega))
            (fin_ne_of_val_ne (by
              dsimp only [ctrlR]
              simp only [scrPrefR0Wire, scrCurPathWire, scrCurPathFlatWire, PerfectCompletenessQPCP.mkBlockWire_val]
              unfold offScrCurPath; omega))
            (fin_ne_of_val_ne (by
              have hp : (strongVerPathWire M q w L r₀ T N_half r s bit).val < baseSelWires M q w L r₀ :=
                (PerfectCompletenessQPCP.selPathWire M q w L (2 ^ r₀) 0 r s bit).isLt
              simp only [scrCurPathWire, scrCurPathFlatWire, PerfectCompletenessQPCP.mkBlockWire_val]
              unfold offScrCurPath offScrPrefR0 offCleanScr offMwWork; omega))
    compR ++ copyR ++ compR.reverse

/-- Step (a) of `mwRoutingMiddleCircuit`: compute `mwPathHitWire t ^= (mwTrialPath t == scrCurPath)`. -/
def mwPathHitCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange T).flatMap fun t =>
    PerfectCompletenessQPCP.eqBitBlockCircuit
      (mwTrialPathFlatWire M q w L r₀ T N_half t)
      (scrCurPathFlatWire M q w L r₀ T N_half)
      (scrEqQLEmb M q w L r₀ T N_half)
      (mwPathHitWire M q w L r₀ T N_half t)
      (fun k s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt (show k.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
          unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
        unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit at h0
        simp only [scrEqQLEmb_apply, mwTrialPathFlatWire, mwTrialWire, scrEqQLWire,
          PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega))
      (fun k s => fin_ne_of_val_ne (by
        simp only [scrEqQLEmb_apply, scrCurPathFlatWire, scrEqQLWire,
          PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqQL; omega))
      (fun k => fin_ne_of_val_ne (by
        have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt (show k.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
          unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
        simp only [mwTrialPathFlatWire, mwTrialWire, mwPathHitWire,
          PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwPathHit; omega))
      (fun k => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
        simp only [scrCurPathFlatWire, mwPathHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrCurPath offScrPrefR0; omega))
      (fun s => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
        simp only [scrEqQLEmb_apply, scrEqQLWire, mwPathHitWire,
          PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrEqQL offScrCurPath offScrPrefR0; omega))

/-- Step (b) of `mwRoutingMiddleCircuit`: compute first-hit flags
`mwFirstHitWire t ^= (mwPathHit t && ∀ t' < t, mwPathHit t' == false)`. -/
def mwFirstHitCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange T).flatMap fun (t : Fin T) =>
    let subAcc : Fin (t.val + 1) ↪ Fin (strongVerTotalWires M q w L r₀ T N_half) :=
      ⟨fun s => scrPrefTWire M q w L r₀ T N_half ⟨s.val, by omega⟩,
       fun s₁ s₂ h => Fin.ext (PerfectCompletenessQPCP.mkBlockWire_inj h)⟩
    have hsub : ∀ v : Fin (t.val + 1),
        (subAcc v).val = offScrPrefT M q w L r₀ T + v.val := fun _ => rfl
    let pmPrev : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      PerfectCompletenessQPCP.prefixMatchCircuit
        (fun i : Fin t.val => mwPathHitWire M q w L r₀ T N_half ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (fun _ => false)
        subAcc
        (fun i s => fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          rw [hsub s]
          simp only [mwPathHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
    let writeFirst : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      [.toffoli (subAcc (Fin.last t.val))
        (mwPathHitWire M q w L r₀ T N_half t)
        (mwFirstHitWire M q w L r₀ T N_half t)
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc offMwFirstHit at h0
          rw [hsub (Fin.last t.val)]
          simp only [mwPathHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
        (fin_ne_of_val_ne (by
          have h0 := offMwActBell_end M q w L r₀ T
          unfold offMwActBell offMwGoodAcc at h0
          rw [hsub (Fin.last t.val)]
          simp only [mwFirstHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offScrPrefT offScrEqQL offScrCurPath offScrPrefR0; omega))
        (fin_ne_of_val_ne (by
          simp only [mwPathHitWire, mwFirstHitWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwFirstHit; omega))]
    pmPrev ++ writeFirst ++ pmPrev.reverse

/-- Step (c) of `mwRoutingMiddleCircuit`: controlled on `mwFirstHitWire t`, XOR `mwTrialAccWire t`
into `mwGoodAccWire` and CSWAP `mwTrialEnvWire t s ↔ mwActRefWire s`. -/
def mwSelectTrialRefCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange T).flatMap fun t =>
    let copyAcc : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      [.toffoli (mwFirstHitWire M q w L r₀ T N_half t)
        (mwTrialAccWire M q w L r₀ T N_half t)
        (mwGoodAccWire M q w L r₀ T N_half)
        (fin_ne_of_val_ne (by
          have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt (show q * L + L < PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
          simp only [mwFirstHitWire, mwTrialAccWire, mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwFirstHit offMwPathHit; omega))
        (fin_ne_of_val_ne (by
          simp only [mwFirstHitWire, mwGoodAccWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwGoodAcc; omega))
        (fin_ne_of_val_ne (by
          have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt (show q * L + L < PerfectCompletenessQPCP.dummyTrialWidth q w L by
            unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
          simp only [mwTrialAccWire, mwTrialWire, mwGoodAccWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwGoodAcc offMwFirstHit offMwPathHit; omega))]
    let swapEnv : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
      (List.finRange q).flatMap fun s =>
        PerfectCompletenessQPCP.cswapCircuit
          (mwFirstHitWire M q w L r₀ T N_half t)
          (mwTrialEnvWire M q w L r₀ T N_half t s)
          (mwActRefWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            simp only [mwFirstHitWire, mwTrialEnvWire, mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwFirstHit offMwPathHit; omega))
          (fin_ne_of_val_ne (by
            simp only [mwFirstHitWire, mwActRefWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwActBell offMwGoodAcc; omega))
          (fin_ne_of_val_ne (by
            have htu := PerfectCompletenessQPCP.pairIdx_lt t.isLt
              (show q * L + (L + 1 + w) + q + s.val < PerfectCompletenessQPCP.dummyTrialWidth q w L by
                unfold PerfectCompletenessQPCP.dummyTrialWidth; omega)
            simp only [mwTrialEnvWire, mwTrialWire, mwActRefWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwActBell offMwGoodAcc offMwFirstHit offMwPathHit; omega))
    copyAcc ++ swapEnv

/-- Step (d) of `mwRoutingMiddleCircuit`: for each `s < q` and `a < q'`, CSWAP
`strongVerProofWire a ↔ mwActPfWire s` whenever `scrCurPath s == strongVerNAQuery a`. -/
def mwRouteProofCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let q' := PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)
  (List.finRange q).flatMap fun s =>
    (List.finRange q').flatMap fun a =>
      let eqSA : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
        PerfectCompletenessQPCP.eqBitBlockCircuit
          (scrCurPathWire M q w L r₀ T N_half s)
          (strongVerNAQueryWire M q w L r₀ T N_half a)
          (scrEqLEmb M q w L r₀ T N_half)
          (scrRouteMatchWire M q w L r₀ T N_half)
          (fun bit u => fin_ne_of_val_ne (by
            have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            simp only [scrEqLEmb_apply, scrCurPathWire, scrCurPathFlatWire, scrEqLWire,
              PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrEqL offScrPrefT offScrEqQL; omega))
          (fun bit u => fin_ne_of_val_ne (by
            have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
              (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
            simp only [scrEqLEmb_apply, scrEqLWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0 offCleanScr
              offMwWork; omega))
          (fun bit => fin_ne_of_val_ne (by
            have hsb := PerfectCompletenessQPCP.pairIdx_lt s.isLt bit.isLt
            simp only [scrCurPathWire, scrCurPathFlatWire, scrRouteMatchWire,
              PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL; omega))
          (fun bit => fin_ne_of_val_ne (by
            have ha : (strongVerNAQueryWire M q w L r₀ T N_half a bit).val < baseSelWires M q w L r₀ :=
              (PerfectCompletenessQPCP.selNAQueryWire M q w L (2 ^ r₀) 0 a bit).isLt
            simp only [scrRouteMatchWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
              offCleanScr offMwWork; omega))
          (fun u => fin_ne_of_val_ne (by
            simp only [scrEqLEmb_apply, scrEqLWire, scrRouteMatchWire,
              PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrRouteMatch; omega))
      let swapSA : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
        PerfectCompletenessQPCP.cswapCircuit
          (scrRouteMatchWire M q w L r₀ T N_half)
          (strongVerProofWire M q w L r₀ T N_half a)
          (mwActPfWire M q w L r₀ T N_half s)
          (fin_ne_of_val_ne (by
            have h1 := offScrZero_end M q w L r₀ T
            have h2 := offMwDP_end M q w L r₀ T N_half
            unfold offScrZero offScrGood at h1
            unfold offMwDP offMwStay offMwMeas at h2
            dsimp only [scrRouteMatchWire, strongVerProofWire]
            simp only [PerfectCompletenessQPCP.mkBlockWire_val]
            omega))
          (fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            dsimp only [scrRouteMatchWire, mwActPfWire, mwActBellWire]
            simp only [PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath offScrPrefR0
            omega))
          (fin_ne_of_val_ne (by
            have h0 := offMwActBell_end M q w L r₀ T
            have h1 := offScrZero_end M q w L r₀ T
            have h2 := offMwDP_end M q w L r₀ T N_half
            unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
              offScrCurPath offScrPrefR0 at h1
            unfold offMwDP offMwStay offMwMeas at h2
            dsimp only [strongVerProofWire, mwActPfWire, mwActBellWire]
            simp only [PerfectCompletenessQPCP.mkBlockWire_val]
            omega))
      eqSA ++ swapSA ++ eqSA.reverse

/-- Combined classical routing block inside `mwStepTemplate` (conjugating `mwPathHit`, `mwFirstHit`,
`mwSelectTrialRef`, and `mwRouteProof` by `compCurPathCircuit`). -/
def mwRoutingFullCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  compCurPathCircuit M q w L r₀ T N_half ++
    (mwPathHitCircuit M q w L r₀ T N_half ++
     mwFirstHitCircuit M q w L r₀ T N_half ++
     mwSelectTrialRefCircuit M q w L r₀ T N_half ++
     mwRouteProofCircuit M q w L r₀ T N_half) ++
    (compCurPathCircuit M q w L r₀ T N_half).reverse

/-- `q`-pair Bell-basis rotation `CNOT (mwActRef s) (mwActPf s); H (mwActRef s)` mapping
`|Φ⁺⟩^{⊗ q}` to `|0^{2q}⟩`. -/
def mwBellRotCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange q).flatMap fun s =>
    [.cnot (mwActRefWire M q w L r₀ T N_half s) (mwActPfWire M q w L r₀ T N_half s)
      (fin_ne_of_val_ne (by
        simp only [mwActRefWire, mwActPfWire, mwActBellWire, PerfectCompletenessQPCP.mkBlockWire_val]; omega)),
     .hadamard (mwActRefWire M q w L r₀ T N_half s)]

/-- Full single-step Stinespring Bell-teleportation circuit `W_step` (`mwStepTemplate`):
1. toggles `strongVerOneWire` (`false → true`);
2. prepares `H^{⊗ r₀}` on `mwIdx` and runs `T` independent `fullDummyTrialCircuit` blocks;
3. toggles `strongVerOneWire` back (`true → false`);
4. executes `mwRoutingFullCircuit` and `mwBellRotCircuit`. -/
def mwStepTemplate :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let idxHad : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange r₀).map fun b => .hadamard (mwIdxWire M q w L r₀ T N_half b)
  let trials : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange T).flatMap fun t =>
      fullDummyTrialCircuit
        (strongVerOneWire M q w L r₀ T N_half)
        (mwTrialEmb M q w L r₀ T N_half t)
        (fun u => fin_ne_of_val_ne (by
          have hone : (strongVerOneWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
            (PerfectCompletenessQPCP.selOneWire M q w L (2 ^ r₀) 0).isLt
          simp only [mwTrialEmb_apply, mwTrialWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwTrials offMwIdx offMwWork; omega))
  [.pauliX (strongVerOneWire M q w L r₀ T N_half)] ++
    idxHad ++ trials ++
    [.pauliX (strongVerOneWire M q w L r₀ T N_half)] ++
    mwRoutingFullCircuit M q w L r₀ T N_half ++
    mwBellRotCircuit M q w L r₀ T N_half

/-- Reversible indicator circuit XORing `decide (mwGoodAcc == true ∧ ∀ k < 2q, mwActBell k == false)`
into `mwMeasWire step` while restoring `scrGoodWire` to `false`. -/
def mwMeasGoodCopyCircuit (step : Fin (2 * N_half)) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let pmBell : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    PerfectCompletenessQPCP.prefixMatchCircuit
      (mwActBellWire M q w L r₀ T N_half)
      (fun _ => false)
      (scrGoodEmb M q w L r₀ T N_half)
      (fun k u => fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        simp only [scrGoodEmb_apply, mwActBellWire, scrGoodWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath
          offScrPrefR0; omega))
  let writeMeas : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    [.toffoli (scrGoodWire M q w L r₀ T N_half (Fin.last (2 * q)))
      (mwGoodAccWire M q w L r₀ T N_half)
      (mwMeasWire M q w L r₀ T N_half step)
      (fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        unfold offMwActBell at h0
        simp only [scrGoodWire, mwGoodAccWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL offScrCurPath
          offScrPrefR0; omega))
      (fin_ne_of_val_ne (by
        have h1 := offScrZero_end M q w L r₀ T
        unfold offScrZero at h1
        simp only [scrGoodWire, mwMeasWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwMeas; omega))
      (fin_ne_of_val_ne (by
        have h0 := offMwActBell_end M q w L r₀ T
        have h1 := offScrZero_end M q w L r₀ T
        unfold offMwActBell at h0
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0 at h1
        simp only [mwGoodAccWire, mwMeasWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwMeas; omega))]
  pmBell ++ writeMeas ++ pmBell.reverse

/-- Reversible indicator circuit XORing `decide (∀ i < mwWorkWidth, mwWorkWire i == false)` into
`mwMeasWire step` while restoring `scrZeroWire` to `false`. -/
def mwMeasZeroCopyCircuit (step : Fin (2 * N_half)) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let W_work := mwWorkWidth q w L r₀ T
  let pmWork : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    PerfectCompletenessQPCP.prefixMatchCircuit
      (mwWorkWire M q w L r₀ T N_half)
      (fun _ => false)
      (scrZeroEmb M q w L r₀ T N_half)
      (fun i u => fin_ne_of_val_ne (by
        simp only [scrZeroEmb_apply, mwWorkWire, scrZeroWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offScrZero offScrGood offScrRouteMatch offScrEqL offScrPrefT offScrEqQL
          offScrCurPath offScrPrefR0 offCleanScr; omega))
  let writeMeas : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    [.cnot (scrZeroWire M q w L r₀ T N_half (Fin.last W_work))
      (mwMeasWire M q w L r₀ T N_half step)
      (fin_ne_of_val_ne (by
        have h1 := offScrZero_end M q w L r₀ T
        simp only [scrZeroWire, mwMeasWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwMeas; omega))]
  pmWork ++ writeMeas ++ pmWork.reverse

/-- Single alternating Marriott–Watrous deferred projective measurement step `step < 2 * N_half`:
measures `P₁ = W_stepᴴ P_good W_step` when `step % 2 = 0` and `P₀` when `step % 2 = 1`. -/
def mwDeferredStepCircuit (step : Fin (2 * N_half)) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  if step.val % 2 = 0 then
    mwStepTemplate M q w L r₀ T N_half ++
      mwMeasGoodCopyCircuit M q w L r₀ T N_half step ++
      PerfectCompletenessQPCP.invertTemplateCircuit (mwStepTemplate M q w L r₀ T N_half)
  else
    mwMeasZeroCopyCircuit M q w L r₀ T N_half step

/-- Compute stay indicators `mwStayWire 0 = mwMeasWire 0` and
`mwStayWire (k + 1) = (mwMeasWire (k + 1) == mwMeasWire k)` (`0 ≤ k + 1 < 2 * N_half`). -/
def mwStayComputeCircuit :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  (List.finRange (2 * N_half)).flatMap fun step =>
    if h0 : step.val = 0 then
      [.cnot (mwMeasWire M q w L r₀ T N_half step) (mwStayWire M q w L r₀ T N_half step)
        (fin_ne_of_val_ne (by
          simp only [mwMeasWire, mwStayWire, PerfectCompletenessQPCP.mkBlockWire_val]
          unfold offMwStay; omega))]
    else
      let prev : Fin (2 * N_half) := ⟨step.val - 1, by omega⟩
      [.pauliX (mwStayWire M q w L r₀ T N_half step),
       .cnot (mwMeasWire M q w L r₀ T N_half prev) (mwStayWire M q w L r₀ T N_half step)
         (fin_ne_of_val_ne (by
           simp only [mwMeasWire, mwStayWire, PerfectCompletenessQPCP.mkBlockWire_val]
           unfold offMwStay; omega)),
       .cnot (mwMeasWire M q w L r₀ T N_half step) (mwStayWire M q w L r₀ T N_half step)
         (fin_ne_of_val_ne (by
           simp only [mwMeasWire, mwStayWire, PerfectCompletenessQPCP.mkBlockWire_val]
           unfold offMwStay; omega))]

/-- Complete verification circuit template `verifyTemplateStrong`:
1. executes `2 * N_half` alternating deferred Marriott–Watrous measurement steps;
2. computes the `2 * N_half` stay-indicator bits `mwStayWire`;
3. runs `PerfectCompletenessQPCP.oneHotCountCircuit` into `mwDPWire`;
4. XORs `∑_{c ≥ k_thresh} mwDPWire (2 * N_half, c)` into `strongVerNAOutWire`. -/
def verifyTemplateStrong (k_thresh : ℕ) :
    PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
  let m := 2 * N_half
  let allSteps : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange m).flatMap (mwDeferredStepCircuit M q w L r₀ T N_half)
  let popcount : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    PerfectCompletenessQPCP.oneHotCountCircuit
      (mwStayWire M q w L r₀ T N_half)
      (mwDPEmb M q w L r₀ T N_half)
      (fun step p => fin_ne_of_val_ne (by
        simp only [mwDPEmb_apply, mwStayWire, mwDPWire, PerfectCompletenessQPCP.mkBlockWire_val]
        unfold offMwDP; omega))
  let threshOut : PerfectCompletenessQPCP.TemplateCircuit q L w (strongVerTotalWires M q w L r₀ T N_half) :=
    (List.finRange (m + 1)).flatMap fun c =>
      if k_thresh ≤ c.val then
        [.cnot (mwDPWire M q w L r₀ T N_half (Fin.last m, c))
          (strongVerNAOutWire M q w L r₀ T N_half)
          (fin_ne_of_val_ne (by
            have hout : (strongVerNAOutWire M q w L r₀ T N_half).val < baseSelWires M q w L r₀ :=
              (PerfectCompletenessQPCP.selNAOutWire M q w L (2 ^ r₀) 0).isLt
            simp only [mwDPWire, PerfectCompletenessQPCP.mkBlockWire_val]
            unfold offMwDP offMwStay offMwMeas offMwDeferred offCleanScr offMwWork; omega))]
      else []
  allSteps ++ mwStayComputeCircuit M q w L r₀ T N_half ++ popcount ++ threshOut

end VerifyStrongTemplates

/-- Concrete `PerfectCompletenessQPCP.GateNonAdaptiveVerifier` compiled from `D : PerfectCompletenessQPCP.GateAdaptiveVerifier q` at schedule
parameters `(r₀, T, N_half, k_thresh)`. -/
def compilePCGateStrong {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : PerfectCompletenessQPCP.GateAdaptiveVerifier q) : PerfectCompletenessQPCP.GateNonAdaptiveVerifier where
  M := D.M
  q' := PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)
  w' := strongWorkspaceWidth D.M q D.w D.L r₀ T N_half
  L' := D.L
  hML := D.hML
  selectGates :=
    PerfectCompletenessQPCP.expandTemplateCircuitToUniv D
      (strongSelCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (selectTemplateStrong D.M q D.w D.L r₀ T N_half)
  verifyGates :=
    PerfectCompletenessQPCP.expandTemplateCircuitToUniv D
      (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half)
      (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh)

/-- Concrete `StrongErrorReductionQPCP.GateNonAdaptiveVerifier` compiled from
`D : GateAdaptiveVerifier q` at schedule parameters `(r₀, T, N_half, k_thresh)`. -/
def compileGateStrong {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) : GateNonAdaptiveVerifier :=
  ofPCGateNonAdaptive (compilePCGateStrong r₀ T N_half k_thresh (toPCGateAdaptive D))

/-! ## 4. `ctrlScratch` Disjointness, Template Equivalence, `ValidDistinctQueriesNA`, and Size Bounds -/

lemma stepDisjointWire_mapTemplateStep {q L w K N : ℕ} (emb : Fin K ↪ Fin N)
    (g : PerfectCompletenessQPCP.TemplateStep q L w K) (z : Fin K)
    (hz : PerfectCompletenessQPCP.stepDisjointWire g z) :
    PerfectCompletenessQPCP.stepDisjointWire (PerfectCompletenessQPCP.mapTemplateStep emb g) (emb z) := by
  cases g with
  | hadamard a => exact fun h => hz (emb.injective h)
  | pauliX a => exact fun h => hz (emb.injective h)
  | pauliZ a => exact fun h => hz (emb.injective h)
  | cnot c t _ => exact ⟨fun h => hz.1 (emb.injective h), fun h => hz.2 (emb.injective h)⟩
  | toffoli c₁ c₂ t _ _ _ =>
      exact ⟨fun h => hz.1 (emb.injective h),
             fun h => hz.2.1 (emb.injective h),
             fun h => hz.2.2 (emb.injective h)⟩
  | ctrlStage t inv ctrl wires _ =>
      exact ⟨fun h => hz.1 (emb.injective h),
             fun i h => hz.2 i (emb.injective h)⟩

lemma stepDisjointWire_invertTemplateStep {q L w N : ℕ}
    (g : PerfectCompletenessQPCP.TemplateStep q L w N) (z : Fin N) (hz : PerfectCompletenessQPCP.stepDisjointWire g z) :
    PerfectCompletenessQPCP.stepDisjointWire (PerfectCompletenessQPCP.invertTemplateStep g) z := by
  cases g <;> exact hz

lemma stepDisjointWire_invertTemplateCircuit {q L w N : ℕ}
    (C : PerfectCompletenessQPCP.TemplateCircuit q L w N) (z : Fin N)
    (hz : ∀ g ∈ C, PerfectCompletenessQPCP.stepDisjointWire g z) :
    ∀ g ∈ PerfectCompletenessQPCP.invertTemplateCircuit C, PerfectCompletenessQPCP.stepDisjointWire g z := by
  intro g hg
  unfold PerfectCompletenessQPCP.invertTemplateCircuit at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact stepDisjointWire_invertTemplateStep g₀ z (hz g₀ (List.mem_reverse.mp hg₀))

lemma stepDisjointWire_reverse_strong {q L w N : ℕ}
    (C : PerfectCompletenessQPCP.TemplateCircuit q L w N) (z : Fin N)
    (hz : ∀ g ∈ C, PerfectCompletenessQPCP.stepDisjointWire g z) :
    ∀ g ∈ C.reverse, PerfectCompletenessQPCP.stepDisjointWire g z :=
  fun g hg => hz g (List.mem_reverse.mp hg)

lemma stepDisjointWire_cswapCircuit_strong {q L w N : ℕ}
    (ctrl a b : Fin N) (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b)
    (z : Fin N) (hzc : z ≠ ctrl) (hza : z ≠ a) (hzb : z ≠ b) :
    ∀ g ∈ (PerfectCompletenessQPCP.cswapCircuit ctrl a b hca hcb hab : PerfectCompletenessQPCP.TemplateCircuit q L w N),
      PerfectCompletenessQPCP.stepDisjointWire g z := by
  intro g hg
  unfold PerfectCompletenessQPCP.cswapCircuit at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨hza, hzb⟩
  · exact ⟨hzc, hzb, hza⟩
  · exact ⟨hza, hzb⟩

lemma stepDisjointWire_dummyTrialCircuit_strong {q L w N : ℕ}
    (oneW : Fin N) (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) (z : Fin N)
    (hzo : z ≠ oneW) (hzb : ∀ u, z ≠ blk u) :
    ∀ g ∈ (PerfectCompletenessQPCP.dummyTrialCircuit oneW blk hone : PerfectCompletenessQPCP.TemplateCircuit q L w N),
      PerfectCompletenessQPCP.stepDisjointWire g z := by
  unfold PerfectCompletenessQPCP.dummyTrialCircuit
  refine PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ z fun s _ g hg => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hzb _
    · exact ⟨hzb _, hzb _⟩
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ z fun s _ => ?_
    refine PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hzo, fun idx => (hzb _).symm⟩
    · intro g hg
      rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
      exact ⟨hzb _, hzb _⟩

lemma stepDisjointWire_fullDummyTrialCircuit {q L w N : ℕ}
    (oneW : Fin N) (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N)
    (hone : ∀ u, blk u ≠ oneW) (z : Fin N)
    (hzo : z ≠ oneW) (hzb : ∀ u, z ≠ blk u) :
    ∀ g ∈ (fullDummyTrialCircuit oneW blk hone : PerfectCompletenessQPCP.TemplateCircuit q L w N),
      PerfectCompletenessQPCP.stepDisjointWire g z := by
  unfold fullDummyTrialCircuit
  refine PerfectCompletenessQPCP.stepDisjointWire_append
    (stepDisjointWire_dummyTrialCircuit_strong oneW blk hone z hzo hzb) ?_
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact ⟨hzo, fun _ => (hzb _).symm⟩

theorem stepDisjointWire_selectTemplateStrong_ctrlScratch (M q w L r₀ T N_half : ℕ) :
    ∀ g ∈ selectTemplateStrong M q w L r₀ T N_half,
      PerfectCompletenessQPCP.stepDisjointWire g (strongSelCtrlScratchWire M q w L r₀ T N_half) := by
  intro g hg
  unfold selectTemplateStrong PerfectCompletenessQPCP.mapTemplateCircuit at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact stepDisjointWire_mapTemplateStep
    (embBaseToStrongSel M q w L r₀ T N_half) g₀
    (PerfectCompletenessQPCP.selCtrlScratchWire M q w L (2 ^ r₀) 0)
    (PerfectCompletenessQPCP.stepDisjointWire_selectTemplate_ctrlScratch M q w L (2 ^ r₀) 0 g₀ hg₀)

theorem stepDisjointWire_verifyTemplateStrong_ctrlScratch (M q w L r₀ T N_half k_thresh : ℕ) :
    ∀ g ∈ verifyTemplateStrong M q w L r₀ T N_half k_thresh,
      PerfectCompletenessQPCP.stepDisjointWire g (strongVerCtrlScratchWire M q w L r₀ T N_half) := by
  let scr := strongVerCtrlScratchWire M q w L r₀ T N_half
  have hscr_val : scr.val = PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀) * L + 2 := by
    simp [scr, strongVerCtrlScratchWire, embBaseToStrongVer, PerfectCompletenessQPCP.selCtrlScratchWire,
      PerfectCompletenessQPCP.offCtrlConsts, PerfectCompletenessQPCP.offNAOut]
  have hbase_gt : PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀) * L + 2 < baseSelWires M q w L r₀ := by
    have hlt := (PerfectCompletenessQPCP.selCtrlScratchWire M q w L (2 ^ r₀) 0).isLt
    simp only [PerfectCompletenessQPCP.selCtrlScratchWire, PerfectCompletenessQPCP.mkBlockWire_val,
      PerfectCompletenessQPCP.offCtrlConsts, PerfectCompletenessQPCP.offNAOut] at hlt
    exact hlt
  have hne_ge_base : ∀ {u : Fin (strongVerTotalWires M q w L r₀ T N_half)},
      baseSelWires M q w L r₀ ≤ u.val → scr ≠ u :=
    fun hu => fin_ne_of_val_ne (by rw [hscr_val]; omega)
  have hne_one : scr ≠ strongVerOneWire M q w L r₀ T N_half :=
    fin_ne_of_val_ne (by
      simp [hscr_val, strongVerOneWire, embBaseToStrongVer, PerfectCompletenessQPCP.selOneWire,
        PerfectCompletenessQPCP.offCtrlConsts, PerfectCompletenessQPCP.offNAOut])
  have hne_out : scr ≠ strongVerNAOutWire M q w L r₀ T N_half :=
    fin_ne_of_val_ne (by
      simp [hscr_val, strongVerNAOutWire, embBaseToStrongVer, PerfectCompletenessQPCP.selNAOutWire, PerfectCompletenessQPCP.offNAOut])
  have hne_naq : ∀ a bit, scr ≠ strongVerNAQueryWire M q w L r₀ T N_half a bit :=
    fun a bit => fin_ne_of_val_ne (by
      have hlt := PerfectCompletenessQPCP.pairIdx_lt a.isLt bit.isLt
      simp [hscr_val, strongVerNAQueryWire, embBaseToStrongVer, PerfectCompletenessQPCP.selNAQueryWire]
      omega)
  have hne_path : ∀ r s bit, scr ≠ strongVerPathWire M q w L r₀ T N_half r s bit :=
    fun r s bit => fin_ne_of_val_ne (by
      simp [hscr_val, strongVerPathWire, embBaseToStrongVer, PerfectCompletenessQPCP.selPathWire,
        PerfectCompletenessQPCP.selDummyBlockWire, PerfectCompletenessQPCP.offSelDummy, PerfectCompletenessQPCP.offCtrlConsts, PerfectCompletenessQPCP.offNAOut]
      omega)
  have h0_end := offMwActBell_end M q w L r₀ T
  have h1_end := offScrZero_end M q w L r₀ T
  have h2_end := offMwDP_end M q w L r₀ T N_half
  have hge_idx : ∀ b, baseSelWires M q w L r₀ ≤ (mwIdxWire M q w L r₀ T N_half b).val :=
    fun _ => by simp [mwIdxWire, offMwIdx, offMwWork]
  have hge_tr : ∀ t u, baseSelWires M q w L r₀ ≤ (mwTrialWire M q w L r₀ T N_half t u).val :=
    fun _ _ => by simp [mwTrialWire, offMwTrials, offMwIdx, offMwWork]; omega
  have hge_ph : ∀ t, baseSelWires M q w L r₀ ≤ (mwPathHitWire M q w L r₀ T N_half t).val :=
    fun _ => by simp [mwPathHitWire, offMwPathHit, offMwTrials, offMwIdx, offMwWork]; omega
  have hge_fh : ∀ t, baseSelWires M q w L r₀ ≤ (mwFirstHitWire M q w L r₀ T N_half t).val :=
    fun _ => by
      simp [mwFirstHitWire, offMwFirstHit, offMwPathHit, offMwTrials, offMwIdx, offMwWork]; omega
  have hge_ga : baseSelWires M q w L r₀ ≤ (mwGoodAccWire M q w L r₀ T N_half).val := by
    simp [mwGoodAccWire, offMwGoodAcc, offMwFirstHit, offMwPathHit, offMwTrials, offMwIdx,
      offMwWork]; omega
  have hge_ab : ∀ k, baseSelWires M q w L r₀ ≤ (mwActBellWire M q w L r₀ T N_half k).val :=
    fun _ => by
      simp [mwActBellWire, offMwActBell, offMwGoodAcc, offMwFirstHit, offMwPathHit, offMwTrials,
        offMwIdx, offMwWork]; omega
  have hge_wk : ∀ i, baseSelWires M q w L r₀ ≤ (mwWorkWire M q w L r₀ T N_half i).val :=
    fun _ => by simp [mwWorkWire, offMwWork]
  have hge_pr0 : ∀ s, baseSelWires M q w L r₀ ≤ (scrPrefR0Wire M q w L r₀ T N_half s).val :=
    fun _ => by simp [scrPrefR0Wire, offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_cp : ∀ k, baseSelWires M q w L r₀ ≤ (scrCurPathFlatWire M q w L r₀ T N_half k).val :=
    fun _ => by
      simp [scrCurPathFlatWire, offScrCurPath, offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_eqql : ∀ s, baseSelWires M q w L r₀ ≤ (scrEqQLWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [scrEqQLWire, offScrEqQL, offScrCurPath, offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_pt : ∀ s, baseSelWires M q w L r₀ ≤ (scrPrefTWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [scrPrefTWire, offScrPrefT, offScrEqQL, offScrCurPath, offScrPrefR0, offCleanScr,
        offMwWork]; omega
  have hge_eql : ∀ s, baseSelWires M q w L r₀ ≤ (scrEqLWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [scrEqLWire, offScrEqL, offScrPrefT, offScrEqQL, offScrCurPath, offScrPrefR0,
        offCleanScr, offMwWork]; omega
  have hge_rm : baseSelWires M q w L r₀ ≤ (scrRouteMatchWire M q w L r₀ T N_half).val := by
    simp [scrRouteMatchWire, offScrRouteMatch, offScrEqL, offScrPrefT, offScrEqQL, offScrCurPath,
      offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_gd : ∀ s, baseSelWires M q w L r₀ ≤ (scrGoodWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [scrGoodWire, offScrGood, offScrRouteMatch, offScrEqL, offScrPrefT, offScrEqQL,
        offScrCurPath, offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_zr : ∀ s, baseSelWires M q w L r₀ ≤ (scrZeroWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [scrZeroWire, offScrZero, offScrGood, offScrRouteMatch, offScrEqL, offScrPrefT,
        offScrEqQL, offScrCurPath, offScrPrefR0, offCleanScr, offMwWork]; omega
  have hge_ms : ∀ s, baseSelWires M q w L r₀ ≤ (mwMeasWire M q w L r₀ T N_half s).val :=
    fun _ => by simp [mwMeasWire, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hge_st : ∀ s, baseSelWires M q w L r₀ ≤ (mwStayWire M q w L r₀ T N_half s).val :=
    fun _ => by
      simp [mwStayWire, offMwStay, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hge_dp : ∀ p, baseSelWires M q w L r₀ ≤ (mwDPWire M q w L r₀ T N_half p).val :=
    fun _ => by
      simp [mwDPWire, offMwDP, offMwStay, offMwMeas, offMwDeferred, offCleanScr, offMwWork]; omega
  have hge_pf : ∀ a, baseSelWires M q w L r₀ ≤ (strongVerProofWire M q w L r₀ T N_half a).val :=
    fun _ => le_trans (baseSelWires_le_strongSel M q w L r₀ T N_half) (by simp)
  have hCompCur : ∀ g ∈ compCurPathCircuit M q w L r₀ T N_half, PerfectCompletenessQPCP.stepDisjointWire g scr := by
    unfold compCurPathCircuit
    refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun r _ => ?_
    dsimp only
    refine PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append ?hcomp ?_)
      (stepDisjointWire_reverse_strong _ scr ?hcomp)
    case hcomp =>
      refine PerfectCompletenessQPCP.stepDisjointWire_append ?_
        (PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ scr
          (fun b => hne_ge_base (hge_idx b)) (fun s => hne_ge_base (hge_pr0 s)))
      refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun b _ g hg => ?_
      split_ifs at hg
      · simp only [List.mem_singleton] at hg; subst hg; exact hne_ge_base (hge_idx b)
      · exact False.elim (List.not_mem_nil hg)
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun s _ g hg => ?_
      rcases List.mem_map.mp hg with ⟨bit, _, rfl⟩
      exact ⟨hne_ge_base (hge_pr0 _), hne_path r s bit, hne_ge_base (hge_cp _)⟩
  have hStep : ∀ g ∈ mwStepTemplate M q w L r₀ T N_half, PerfectCompletenessQPCP.stepDisjointWire g scr := by
    unfold mwStepTemplate
    refine PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append
      (PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_) ?_) ?_
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hne_one
    · intro g hg; rcases List.mem_map.mp hg with ⟨b, _, rfl⟩; exact hne_ge_base (hge_idx b)
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun t _ =>
        stepDisjointWire_fullDummyTrialCircuit _ _ _ scr hne_one
          (fun u => hne_ge_base (hge_tr t u))
    · intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact hne_one
    · unfold mwRoutingFullCircuit
      refine PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append hCompCur ?_)
        (stepDisjointWire_reverse_strong _ scr hCompCur)
      refine PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_
      · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun t _ =>
          PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ scr
            (fun k => hne_ge_base (hge_tr t _)) (fun k => hne_ge_base (hge_cp k))
            (fun s => hne_ge_base (hge_eqql s)) (hne_ge_base (hge_ph t))
      · unfold mwFirstHitCircuit
        refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun t _ => ?_
        dsimp only
        refine PerfectCompletenessQPCP.stepDisjointWire_append
          (PerfectCompletenessQPCP.stepDisjointWire_append ?hpm ?_)
          (stepDisjointWire_reverse_strong _ scr ?hpm)
        case hpm =>
          exact PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ scr
            (fun i => hne_ge_base (hge_ph _)) (fun s => hne_ge_base (hge_pt _))
        · intro g hg; simp only [List.mem_singleton] at hg; subst hg
          exact ⟨hne_ge_base (hge_pt _), hne_ge_base (hge_ph t), hne_ge_base (hge_fh t)⟩
      · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun t _ =>
          PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_
        · intro g hg; simp only [List.mem_singleton] at hg; subst hg
          exact ⟨hne_ge_base (hge_fh t), hne_ge_base (hge_tr t _), hne_ge_base hge_ga⟩
        · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun s _ =>
            stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ scr
              (hne_ge_base (hge_fh t)) (hne_ge_base (hge_tr t _)) (hne_ge_base (hge_ab _))
      · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun s _ =>
          PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun a _ => ?_
        dsimp only
        refine PerfectCompletenessQPCP.stepDisjointWire_append
          (PerfectCompletenessQPCP.stepDisjointWire_append ?heq ?_)
          (stepDisjointWire_reverse_strong _ scr ?heq)
        case heq =>
          exact PerfectCompletenessQPCP.stepDisjointWire_eqBitBlockCircuit _ _ _ _ _ _ _ _ _ scr
            (fun bit => hne_ge_base (hge_cp _)) (fun bit => hne_naq a bit)
            (fun u => hne_ge_base (hge_eql u)) (hne_ge_base hge_rm)
        · exact stepDisjointWire_cswapCircuit_strong _ _ _ _ _ _ scr
            (hne_ge_base hge_rm) (hne_ge_base (hge_pf a)) (hne_ge_base (hge_ab _))
    · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun s _ g hg => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨hne_ge_base (hge_ab _), hne_ge_base (hge_ab _)⟩
      · exact hne_ge_base (hge_ab _)
  unfold verifyTemplateStrong
  refine PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append
    (PerfectCompletenessQPCP.stepDisjointWire_append ?_ ?_) ?_) ?_
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun step _ => ?_
    unfold mwDeferredStepCircuit
    split_ifs
    · refine PerfectCompletenessQPCP.stepDisjointWire_append (PerfectCompletenessQPCP.stepDisjointWire_append hStep ?_)
        (stepDisjointWire_invertTemplateCircuit _ scr hStep)
      unfold mwMeasGoodCopyCircuit
      dsimp only
      refine PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?hpm1 ?_)
        (stepDisjointWire_reverse_strong _ scr ?hpm1)
      case hpm1 =>
        exact PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ scr
          (fun k => hne_ge_base (hge_ab k)) (fun u => hne_ge_base (hge_gd u))
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hne_ge_base (hge_gd _), hne_ge_base hge_ga, hne_ge_base (hge_ms step)⟩
    · unfold mwMeasZeroCopyCircuit
      dsimp only
      refine PerfectCompletenessQPCP.stepDisjointWire_append
        (PerfectCompletenessQPCP.stepDisjointWire_append ?hpm2 ?_)
        (stepDisjointWire_reverse_strong _ scr ?hpm2)
      case hpm2 =>
        exact PerfectCompletenessQPCP.stepDisjointWire_prefixMatchCircuit _ _ _ _ scr
          (fun i => hne_ge_base (hge_wk i)) (fun u => hne_ge_base (hge_zr u))
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg
        exact ⟨hne_ge_base (hge_zr _), hne_ge_base (hge_ms step)⟩
  · unfold mwStayComputeCircuit
    refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun step _ g hg => ?_
    split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hne_ge_base (hge_ms step), hne_ge_base (hge_st step)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hne_ge_base (hge_st step)
      · exact ⟨hne_ge_base (hge_ms _), hne_ge_base (hge_st step)⟩
      · exact ⟨hne_ge_base (hge_ms step), hne_ge_base (hge_st step)⟩
  · exact PerfectCompletenessQPCP.stepDisjointWire_oneHotCountCircuit _ _ _ scr
      (fun s => hne_ge_base (hge_st s)) (fun p => hne_ge_base (hge_dp p))
  · refine PerfectCompletenessQPCP.stepDisjointWire_flatMap _ _ scr fun c _ g hg => ?_
    split_ifs at hg
    · simp only [List.mem_singleton] at hg; subst hg
      exact ⟨hne_ge_base (hge_dp _), hne_out⟩
    · exact False.elim (List.not_mem_nil hg)

/-- Template-level `PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier` obtained by evaluating `(selectTemplateStrong,
verifyTemplateStrong)` against `V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L`. -/
noncomputable def compileTemplateStrong {M q w L : ℕ} (r₀ T N_half k_thresh : ℕ)
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) :
    PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier M (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))
      (strongWorkspaceWidth M q w L r₀ T N_half) L where
  hML := V.hML
  selectUnitary :=
    let e := PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half)
    Matrix.reindex e e (PerfectCompletenessQPCP.evalTemplateCircuit V (selectTemplateStrong M q w L r₀ T N_half))
  select_unitary := by
    let e := PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half)
    have hU := PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V (selectTemplateStrong M q w L r₀ T N_half)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (PerfectCompletenessQPCP.evalTemplateCircuit V (selectTemplateStrong M q w L r₀ T N_half))ᴴ *
        PerfectCompletenessQPCP.evalTemplateCircuit V (selectTemplateStrong M q w L r₀ T N_half) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff, e.symm_apply_apply] using hentry
  verifyUnitary :=
    let e := PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half)
    Matrix.reindex e e
      (PerfectCompletenessQPCP.evalTemplateCircuit V (verifyTemplateStrong M q w L r₀ T N_half k_thresh))
  verify_unitary := by
    let e := PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) L
      (strongWorkspaceWidth M q w L r₀ T N_half)
    have hU := PerfectCompletenessQPCP.evalTemplateCircuit_mem_unitaryGroup V
      (verifyTemplateStrong M q w L r₀ T N_half k_thresh)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (PerfectCompletenessQPCP.evalTemplateCircuit V (verifyTemplateStrong M q w L r₀ T N_half k_thresh))ᴴ *
        PerfectCompletenessQPCP.evalTemplateCircuit V (verifyTemplateStrong M q w L r₀ T N_half k_thresh) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff, e.symm_apply_apply] using hentry

/-- Exact output bit-configuration produced by `selectTemplateStrong` on valid dummy outcomes `d`. -/
def strongSelFinalBits (M q w L r₀ T N_half : ℕ)
    (d : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L)) :
    QubitBasis (strongSelTotalWires M q w L r₀ T N_half) :=
  PerfectCompletenessQPCP.mergeWires (embBaseToStrongSel M q w L r₀ T N_half)
    (PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d) (fun _ => false)

/-- Complete matrix semantics of `selectTemplateStrong` starting from `zeroQubits`. -/
theorem evalTemplateCircuit_selectTemplateStrong {M q w L : ℕ} (r₀ T N_half : ℕ)
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (hvalid : PerfectCompletenessQPCP.ValidDistinctQueries V)
    (x : QubitBasis (strongSelTotalWires M q w L r₀ T N_half)) :
    let emb := embBaseToStrongSel M q w L r₀ T N_half
    let d_x : Fin (2 ^ r₀) → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
      fun r u => x (emb (PerfectCompletenessQPCP.selDummyBlockWire M q w L (2 ^ r₀) 0 r u))
    PerfectCompletenessQPCP.evalTemplateCircuit V (selectTemplateStrong M q w L r₀ T N_half)
        x (PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires M q w L r₀ T N_half)) =
      if (∀ r : Fin (2 ^ r₀), PerfectCompletenessQPCP.ValidDummyOutcome M (d_x r)) ∧
          x = strongSelFinalBits M q w L r₀ T N_half d_x then
        ∏ r : Fin (2 ^ r₀), PerfectCompletenessQPCP.dummyTrialAmp V (d_x r)
      else 0 := by
  classical
  intro emb d_x
  obtain ⟨⟨u₁, v₁⟩, hx⟩ := (PerfectCompletenessQPCP.splitWiresEquiv emb).surjective x
  change PerfectCompletenessQPCP.mergeWires emb u₁ v₁ = x at hx
  have hzero : PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires M q w L r₀ T N_half) =
      PerfectCompletenessQPCP.mergeWires emb (PerfectCompletenessQPCP.zeroQubits (baseSelWires M q w L r₀)) (fun _ => false) := by
    obtain ⟨⟨u₀, v₀⟩, hz⟩ := (PerfectCompletenessQPCP.splitWiresEquiv emb).surjective
      (PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires M q w L r₀ T N_half))
    change PerfectCompletenessQPCP.mergeWires emb u₀ v₀ = _ at hz
    rw [← hz, PerfectCompletenessQPCP.mergeWires_inj]
    refine ⟨funext fun i => ?_, funext fun j => ?_⟩
    · have hi := congrFun hz (emb i); rw [PerfectCompletenessQPCP.mergeWires_wires] at hi; exact hi
    · have hj := congrFun hz j.1; rw [PerfectCompletenessQPCP.mergeWires_compl] at hj; exact hj
  have hdx : d_x = fun r u => u₁ (PerfectCompletenessQPCP.selDummyBlockWire M q w L (2 ^ r₀) 0 r u) := by
    funext r u
    dsimp [d_x]
    rw [← hx, PerfectCompletenessQPCP.mergeWires_wires]
  rw [← hx, hzero]
  unfold selectTemplateStrong
  rw [PerfectCompletenessQPCP.evalTemplateCircuit_mapTemplateCircuit,
    PerfectCompletenessQPCP.evalTemplateCircuit_selectTemplate V hvalid u₁, ← hdx]
  unfold strongSelFinalBits
  have hinj :
      (PerfectCompletenessQPCP.mergeWires emb u₁ v₁ =
        PerfectCompletenessQPCP.mergeWires (embBaseToStrongSel M q w L r₀ T N_half)
          (PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x) (fun _ => false)) ↔
      (u₁ = PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x ∧ v₁ = (fun _ => false)) :=
    PerfectCompletenessQPCP.mergeWires_inj emb
  by_cases hv : v₁ = (fun _ => false)
  · by_cases hcond : (∀ r : Fin (2 ^ r₀), PerfectCompletenessQPCP.ValidDummyOutcome M (d_x r)) ∧
        u₁ = PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x
    · have hm : PerfectCompletenessQPCP.mergeWires emb u₁ v₁ =
          PerfectCompletenessQPCP.mergeWires (embBaseToStrongSel M q w L r₀ T N_half)
            (PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x) (fun _ => false) :=
        hinj.mpr ⟨hcond.2, hv⟩
      rw [ite_eq_left_iff.mpr fun h => False.elim (h hv),
        ite_eq_left_iff.mpr fun h => False.elim (h hcond),
        ite_eq_left_iff.mpr fun h => False.elim (h ⟨hcond.1, hm⟩)]
    · have hnm : ¬ ((∀ r : Fin (2 ^ r₀), PerfectCompletenessQPCP.ValidDummyOutcome M (d_x r)) ∧
          PerfectCompletenessQPCP.mergeWires emb u₁ v₁ =
            PerfectCompletenessQPCP.mergeWires (embBaseToStrongSel M q w L r₀ T N_half)
              (PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x) (fun _ => false)) :=
        fun ⟨h1, h2⟩ => hcond ⟨h1, (hinj.mp h2).1⟩
      rw [ite_eq_left_iff.mpr fun h => False.elim (h hv),
        ite_eq_right_iff.mpr fun h => False.elim (hcond h),
        ite_eq_right_iff.mpr fun h => False.elim (hnm h)]
  · have hnm : ¬ ((∀ r : Fin (2 ^ r₀), PerfectCompletenessQPCP.ValidDummyOutcome M (d_x r)) ∧
        PerfectCompletenessQPCP.mergeWires emb u₁ v₁ =
          PerfectCompletenessQPCP.mergeWires (embBaseToStrongSel M q w L r₀ T N_half)
            (PerfectCompletenessQPCP.selFinalBits M q w L (2 ^ r₀) 0 d_x) (fun _ => false)) :=
      fun ⟨_, h2⟩ => hv (hinj.mp h2).2
    rw [ite_eq_right_iff.mpr fun h => False.elim (hv h),
      ite_eq_right_iff.mpr fun h => False.elim (hnm h)]

theorem selectUnitary_compilePCGateStrong_init {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : PerfectCompletenessQPCP.GateAdaptiveVerifier q)
    (ws : PerfectCompletenessQPCP.NAWorkspace (PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)) D.L
      (strongWorkspaceWidth D.M q D.w D.L r₀ T N_half)) :
    (compilePCGateStrong r₀ T N_half k_thresh D).toVerifier.selectUnitary ws
      (PerfectCompletenessQPCP.initNAWorkspace (PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)) D.L
        (strongWorkspaceWidth D.M q D.w D.L r₀ T N_half)) =
    (compileTemplateStrong r₀ T N_half k_thresh D.toVerifier).selectUnitary ws
      (PerfectCompletenessQPCP.initNAWorkspace (PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)) D.L
        (strongWorkspaceWidth D.M q D.w D.L r₀ T N_half)) := by
  let q' := PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)
  let w' := strongWorkspaceWidth D.M q D.w D.L r₀ T N_half
  let e_ws := PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' D.L w'
  have hinit : e_ws.symm (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') =
      PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires D.M q D.w D.L r₀ T N_half) := by
    apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
  change (Matrix.reindex e_ws e_ws
      (PerfectCompletenessQPCP.evalUnivCircuit (compilePCGateStrong r₀ T N_half k_thresh D).selectGates))
      ws (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') =
    (Matrix.reindex e_ws e_ws
      (PerfectCompletenessQPCP.evalTemplateCircuit D.toVerifier
        (selectTemplateStrong D.M q D.w D.L r₀ T N_half)))
      ws (PerfectCompletenessQPCP.initNAWorkspace q' D.L w')
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    hinit]
  exact PerfectCompletenessQPCP.evalUnivCircuit_expandTemplateCircuitToUniv D
    (strongSelCtrlScratchWire D.M q D.w D.L r₀ T N_half)
    (selectTemplateStrong D.M q D.w D.L r₀ T N_half)
    (stepDisjointWire_selectTemplateStrong_ctrlScratch D.M q D.w D.L r₀ T N_half)
    (e_ws.symm ws) (PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires D.M q D.w D.L r₀ T N_half)) rfl

theorem validDistinctQueriesNA_compileTemplateStrong {M q w L : ℕ} (r₀ T N_half k_thresh : ℕ)
    (V : PerfectCompletenessQPCP.AdaptiveQPCPVerifier M q w L) (hvalid : PerfectCompletenessQPCP.ValidDistinctQueries V) :
    PerfectCompletenessQPCP.ValidDistinctQueriesNA (compileTemplateStrong r₀ T N_half k_thresh V) := by
  classical
  refine ⟨Nat.min_le_right (2 ^ r₀ * q) M, fun raw hbad s => ?_⟩
  let R := 2 ^ r₀
  let q' := PerfectCompletenessQPCP.compiledQueryCount M q R
  let w' := strongWorkspaceWidth M q w L r₀ T N_half
  let e := PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' L w'
  rw [PerfectCompletenessQPCP.naRawTupleProj, Matrix.diagonal_mul]
  by_cases hs : s.1 = raw
  · simp only [hs, ↓reduceIte, one_mul]
    change (Matrix.reindex e e
        (PerfectCompletenessQPCP.evalTemplateCircuit V (selectTemplateStrong M q w L r₀ T N_half)))
        s (PerfectCompletenessQPCP.initNAWorkspace q' L w') = 0
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinit : e.symm (PerfectCompletenessQPCP.initNAWorkspace q' L w') =
        PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires M q w L r₀ T N_half) := by
      apply e.injective; rw [e.apply_symm_apply]; rfl
    rw [hinit, evalTemplateCircuit_selectTemplateStrong r₀ T N_half V hvalid]
    set x := e.symm s
    let emb := embBaseToStrongSel M q w L r₀ T N_half
    let d_x : Fin R → QubitBasis (PerfectCompletenessQPCP.dummyTrialWidth q w L) :=
      fun r u => x (emb (PerfectCompletenessQPCP.selDummyBlockWire M q w L R 0 r u))
    by_cases hcond : (∀ r : Fin R, PerfectCompletenessQPCP.ValidDummyOutcome M (d_x r)) ∧
        x = strongSelFinalBits M q w L r₀ T N_half d_x
    · exfalso
      rcases hcond with ⟨hdx_val, hx_eq⟩
      have hs_eq : s = PerfectCompletenessQPCP.decodeNAWorkspaceWires q' L w' x := (e.apply_symm_apply s).symm
      have hraw : raw = fun a => PerfectCompletenessQPCP.natToBitVec L
          ((PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_x hdx_val) a).val := by
        rw [← hs, hs_eq, hx_eq, ← PerfectCompletenessQPCP.selFinalBits_naQuery_eq 0 V.hML d_x hdx_val]
        funext a bit
        dsimp [PerfectCompletenessQPCP.decodeNAWorkspaceWires, strongSelFinalBits]
        have hlt : a.val * L + bit.val < baseSelWires M q w L r₀ := by
          have := (PerfectCompletenessQPCP.selNAQueryWire M q w L R 0 a bit).isLt
          simpa [PerfectCompletenessQPCP.selNAQueryWire] using this
        have h1 : (⟨a.val * L + bit.val, _⟩ : Fin (q' * L + 1 + w')) =
            emb ⟨a.val * L + bit.val, hlt⟩ := rfl
        rw [h1, PerfectCompletenessQPCP.mergeWires_wires]
      have hdecode_raw : ∀ a : Fin q',
          PerfectCompletenessQPCP.bitVecToNat (raw a) = ((PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_x hdx_val) a).val := by
        intro a; rw [hraw]
        exact PerfectCompletenessQPCP.bitVecToNat_natToBitVec
          (Nat.lt_of_lt_of_le ((PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_x hdx_val) a).isLt V.hML)
      rcases hbad with ⟨a, ha⟩ | hninj
      · rw [hdecode_raw a] at ha
        exact Nat.not_le_of_gt ((PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_x hdx_val) a).isLt ha
      · apply hninj
        intro a₁ a₂ heq; dsimp at heq
        rw [hdecode_raw a₁, hdecode_raw a₂] at heq
        exact (PerfectCompletenessQPCP.selQueryTupleOf 0 V.hML d_x hdx_val).injective (Fin.ext heq)
    · exact ite_eq_right_iff.mpr fun hn => False.elim (hcond hn)
  · simp [hs]

theorem validDistinctQueriesNA_compileGateStrong {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : D.ValidDistinctQueries) :
    (compileGateStrong r₀ T N_half k_thresh D).ValidDistinctQueriesNA := by
  classical
  unfold compileGateStrong
  rw [validDistinctQueriesNA_ofPC_iff]
  have hpc := (validDistinctQueries_iff_pc D).mp hvalid
  have hbase := validDistinctQueriesNA_compileTemplateStrong r₀ T N_half k_thresh
    (toPCGateAdaptive D).toVerifier hpc
  refine ⟨hbase.1, fun raw hbad s => ?_⟩
  have h0 := hbase.2 raw hbad s
  have hsel := selectUnitary_compilePCGateStrong_init r₀ T N_half k_thresh (toPCGateAdaptive D) s
  let G := compilePCGateStrong r₀ T N_half k_thresh (toPCGateAdaptive D)
  let q' := PerfectCompletenessQPCP.compiledQueryCount (toPCGateAdaptive D).M q (2 ^ r₀)
  let L' := (toPCGateAdaptive D).L
  let w' := strongWorkspaceWidth (toPCGateAdaptive D).M q (toPCGateAdaptive D).w
    (toPCGateAdaptive D).L r₀ T N_half
  have hdiag1 :
      (PerfectCompletenessQPCP.naRawTupleProj G.q' G.L' G.w' raw *
        G.toVerifier.selectUnitary) s
        (PerfectCompletenessQPCP.initNAWorkspace G.q' G.L' G.w') =
      (if s.1 = raw then 1 else 0) *
        G.toVerifier.selectUnitary s
        (PerfectCompletenessQPCP.initNAWorkspace G.q' G.L' G.w') := by
    simp [PerfectCompletenessQPCP.naRawTupleProj, Matrix.diagonal_mul]
  let raw' : Fin q' → PerfectCompletenessQPCP.QubitBasis L' := raw
  let s' : PerfectCompletenessQPCP.NAWorkspace q' L' w' := s
  have hdiag2 :
      (PerfectCompletenessQPCP.naRawTupleProj q' L' w' raw' *
        (compileTemplateStrong r₀ T N_half k_thresh (toPCGateAdaptive D).toVerifier).selectUnitary) s'
        (PerfectCompletenessQPCP.initNAWorkspace q' L' w') =
      (if s'.1 = raw' then 1 else 0) *
        (compileTemplateStrong r₀ T N_half k_thresh (toPCGateAdaptive D).toVerifier).selectUnitary s'
        (PerfectCompletenessQPCP.initNAWorkspace q' L' w') := by
    simp [PerfectCompletenessQPCP.naRawTupleProj, Matrix.diagonal_mul]
  change (PerfectCompletenessQPCP.naRawTupleProj G.q' G.L' G.w' raw *
      G.toVerifier.selectUnitary) s
      (PerfectCompletenessQPCP.initNAWorkspace G.q' G.L' G.w') = 0
  rw [hdiag1]
  have hsel' :
      G.toVerifier.selectUnitary s (PerfectCompletenessQPCP.initNAWorkspace G.q' G.L' G.w') =
      (compileTemplateStrong r₀ T N_half k_thresh (toPCGateAdaptive D).toVerifier).selectUnitary s'
        (PerfectCompletenessQPCP.initNAWorkspace q' L' w') := hsel
  have h0' :
      (PerfectCompletenessQPCP.naRawTupleProj q' L' w' raw' *
        (compileTemplateStrong r₀ T N_half k_thresh (toPCGateAdaptive D).toVerifier).selectUnitary) s'
        (PerfectCompletenessQPCP.initNAWorkspace q' L' w') = 0 := h0
  have hcond_eq : (if s.1 = raw then (1 : ℂ) else 0) = (if s'.1 = raw' then 1 else 0) := rfl
  rw [hsel', hcond_eq, ← hdiag2]
  exact h0'

theorem naOutcomeOp_compilePCGateStrong_eq {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : PerfectCompletenessQPCP.GateAdaptiveVerifier q) (hvalid : PerfectCompletenessQPCP.ValidDistinctQueries D.toVerifier)
    (J : Fin (PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)) ↪ Fin D.M) (accept : Bool) :
    PerfectCompletenessQPCP.naOutcomeOp
      ((compilePCGateStrong r₀ T N_half k_thresh D).toVerifier :
        PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier D.M (PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀))
          (strongWorkspaceWidth D.M q D.w D.L r₀ T N_half) D.L)
      J accept =
      PerfectCompletenessQPCP.naOutcomeOp (compileTemplateStrong r₀ T N_half k_thresh D.toVerifier) J accept := by
  let q' := PerfectCompletenessQPCP.compiledQueryCount D.M q (2 ^ r₀)
  let w' := strongWorkspaceWidth D.M q D.w D.L r₀ T N_half
  let V_G : PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier D.M q' w' D.L :=
    (compilePCGateStrong r₀ T N_half k_thresh D).toVerifier
  let V_T : PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier D.M q' w' D.L :=
    compileTemplateStrong r₀ T N_half k_thresh D.toVerifier
  let e_ws := PerfectCompletenessQPCP.decodeNAWorkspaceWiresEquiv q' D.L w'
  let e_ver := PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv q' D.L w'
  have hS_eq :
      ((PerfectCompletenessQPCP.naTupleProj q' D.L w' J * V_G.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        PerfectCompletenessQPCP.workspaceInitEmbed (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') D.M =
      ((PerfectCompletenessQPCP.naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
        (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        PerfectCompletenessQPCP.workspaceInitEmbed (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') D.M := by
    ext ⟨ws_m, pm⟩ p_in
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ⟨w₀, q₀⟩ _ => ?_
    by_cases hw₀ : w₀ = PerfectCompletenessQPCP.initNAWorkspace q' D.L w'
    · subst hw₀
      simp only [Matrix.kroneckerMap_apply, PerfectCompletenessQPCP.naTupleProj, PerfectCompletenessQPCP.naRawTupleProj, Matrix.diagonal_mul]
      have hsel := selectUnitary_compilePCGateStrong_init r₀ T N_half k_thresh D ws_m
      change (if ws_m.1 = _ then 1 else 0) *
          (compilePCGateStrong r₀ T N_half k_thresh D).toVerifier.selectUnitary ws_m _ * _ * _ = _
      rw [hsel]
    · simp [PerfectCompletenessQPCP.workspaceInitEmbed, hw₀]
  suffices hUV :
      PerfectCompletenessQPCP.embedLocalOp J V_G.verifyUnitary *
        (((PerfectCompletenessQPCP.naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          PerfectCompletenessQPCP.workspaceInitEmbed (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') D.M) =
      PerfectCompletenessQPCP.embedLocalOp J V_T.verifyUnitary *
        (((PerfectCompletenessQPCP.naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          PerfectCompletenessQPCP.workspaceInitEmbed (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') D.M) by
    change PerfectCompletenessQPCP.naOutcomeOp V_G J accept = PerfectCompletenessQPCP.naOutcomeOp V_T J accept
    unfold PerfectCompletenessQPCP.naOutcomeOp
    rw [hS_eq, Matrix.mul_assoc, Matrix.mul_assoc, hUV]
  ext ⟨ws_out, p_out⟩ p_in
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ⟨ws_m, pm⟩ _ => ?_
  by_cases hscr0 : (e_ws.symm ws_m)
      (strongSelCtrlScratchWire D.M q D.w D.L r₀ T N_half) = false
  · congr 1
    unfold PerfectCompletenessQPCP.embedLocalOp
    simp only [Matrix.of_apply]
    by_cases hcompl : ∀ j : Fin D.M, (∀ a : Fin q', J a ≠ j) → p_out j = pm j
    · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl),
          ite_eq_left_iff.mpr fun hn => False.elim (hn hcompl)]
      change (Matrix.reindex e_ver e_ver
          (PerfectCompletenessQPCP.evalUnivCircuit (compilePCGateStrong r₀ T N_half k_thresh D).verifyGates))
          (ws_out, fun a => p_out (J a)) (ws_m, fun a => pm (J a)) =
        (Matrix.reindex e_ver e_ver
          (PerfectCompletenessQPCP.evalTemplateCircuit D.toVerifier
            (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh)))
          (ws_out, fun a => p_out (J a)) (ws_m, fun a => pm (J a))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hy_scr : (e_ver.symm (ws_m, fun a => pm (J a)))
          (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half) = false := by
        dsimp only [e_ver, PerfectCompletenessQPCP.decodeNAVerifyWiresEquiv, Equiv.coe_fn_symm_mk]
        have hlt : (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half).val <
            q' * D.L + 1 + w' :=
          (strongSelCtrlScratchWire D.M q D.w D.L r₀ T N_half).isLt
        split_ifs with hlt'
        · exact hscr0
        · exact False.elim (hlt' hlt)
      exact PerfectCompletenessQPCP.evalUnivCircuit_expandTemplateCircuitToUniv D
        (strongVerCtrlScratchWire D.M q D.w D.L r₀ T N_half)
        (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh)
        (stepDisjointWire_verifyTemplateStrong_ctrlScratch D.M q D.w D.L r₀ T N_half k_thresh)
        (e_ver.symm (ws_out, fun a => p_out (J a)))
        (e_ver.symm (ws_m, fun a => pm (J a))) hy_scr
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hcompl hn)]
  · have hr0 :
        ((((PerfectCompletenessQPCP.naTupleProj q' D.L w' J * V_T.selectUnitary) ⊗ₖ
          (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
          PerfectCompletenessQPCP.workspaceInitEmbed (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') D.M)) (ws_m, pm) p_in = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (PerfectCompletenessQPCP.initNAWorkspace q' D.L w')
        (fun w₀ _ hw₀ => Finset.sum_eq_zero fun q₀ _ => by simp [PerfectCompletenessQPCP.workspaceInitEmbed, hw₀])
        (by simp)]
      rw [Finset.sum_eq_single p_in
        (fun q₀ _ hq₀ => by simp [PerfectCompletenessQPCP.workspaceInitEmbed, hq₀])
        (by simp)]
      simp only [PerfectCompletenessQPCP.workspaceInitEmbed, Matrix.of_apply, true_and, ↓reduceIte, mul_one,
        Matrix.kroneckerMap_apply, PerfectCompletenessQPCP.naTupleProj, PerfectCompletenessQPCP.naRawTupleProj, Matrix.diagonal_mul]
      have hinit : e_ws.symm (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') =
          PerfectCompletenessQPCP.zeroQubits (strongSelTotalWires D.M q D.w D.L r₀ T N_half) := by
        apply e_ws.injective; rw [e_ws.apply_symm_apply]; rfl
      have hsel : V_T.selectUnitary ws_m (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') = 0 := by
        change (Matrix.reindex e_ws e_ws
            (PerfectCompletenessQPCP.evalTemplateCircuit D.toVerifier
              (selectTemplateStrong D.M q D.w D.L r₀ T N_half)))
            ws_m (PerfectCompletenessQPCP.initNAWorkspace q' D.L w') = 0
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, hinit,
          evalTemplateCircuit_selectTemplateStrong r₀ T N_half D.toVerifier hvalid (e_ws.symm ws_m)]
        dsimp only
        refine ite_eq_right_iff.mpr fun hcond => False.elim (hscr0 ?_)
        rw [hcond.2]
        unfold strongSelFinalBits strongSelCtrlScratchWire
        rw [PerfectCompletenessQPCP.mergeWires_wires]
        exact (PerfectCompletenessQPCP.selFinalBits_props 0 rfl D.hML _ hcond.1).2.2.2.2.2.2.1
      rw [hsel]; simp
    rw [hr0, mul_zero, mul_zero]

@[simp]
theorem compileGateStrong_acceptProbNA_eq {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) (hvalid : D.ValidDistinctQueries)
    (ξ : DensityMatrix (QubitBasis D.M)) :
    (compileGateStrong r₀ T N_half k_thresh D).acceptProbNA ξ =
      (compileTemplateStrong r₀ T N_half k_thresh (toPCGateAdaptive D).toVerifier).acceptProbNA
        ξ.mat := by
  have hacc := acceptProbNA_ofPC_eq
    (compilePCGateStrong r₀ T N_half k_thresh (toPCGateAdaptive D)) ξ
  unfold compileGateStrong
  change (ofPCGateNonAdaptive (compilePCGateStrong r₀ T N_half k_thresh (toPCGateAdaptive D))).acceptProbNA ξ = _
  rw [hacc]
  unfold PerfectCompletenessQPCP.NonAdaptiveQPCPVerifier.acceptProbNA
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  rw [naOutcomeOp_compilePCGateStrong_eq r₀ T N_half k_thresh (toPCGateAdaptive D)
    ((validDistinctQueries_iff_pc D).mp hvalid) J true]
  rfl

/-! ### Explicit `{+, *}`-Monotone Workspace and Gate-Count Upper Bounds -/

private lemma length_flatMap_finRange_le' {α : Type*} (K B : ℕ) (f : Fin K → List α)
    (hf : ∀ i : Fin K, (f i).length ≤ B) :
    ((List.finRange K).flatMap f).length ≤ K * B := by
  have hgen : ∀ l : List (Fin K), (l.flatMap f).length ≤ l.length * B := by
    intro l
    induction l with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        calc (f i).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add (hf i) ih
          _ = (rest.length + 1) * B := by ring
  simpa using hgen (List.finRange K)

private lemma length_prefixMatch_le' {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s) :
    (PerfectCompletenessQPCP.prefixMatchCircuit inp pat acc hdisj : PerfectCompletenessQPCP.TemplateCircuit q L w N).length ≤ 1 + K * 3 := by
  unfold PerfectCompletenessQPCP.prefixMatchCircuit
  rw [List.length_append]
  have h1 : ([PerfectCompletenessQPCP.TemplateStep.pauliX (acc 0)] : PerfectCompletenessQPCP.TemplateCircuit q L w N).length = 1 := rfl
  rw [h1]
  refine Nat.add_le_add_left (length_flatMap_finRange_le' K 3 _ fun i => ?_) 1
  dsimp only [PerfectCompletenessQPCP.matchBitStep]
  cases pat i <;> simp

private lemma length_eqBitBlock_le' {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire) :
    (PerfectCompletenessQPCP.eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out :
      PerfectCompletenessQPCP.TemplateCircuit q L w N).length ≤ 12 * K + 3 := by
  unfold PerfectCompletenessQPCP.eqBitBlockCircuit
  dsimp only
  simp only [List.length_append, List.length_reverse, List.length_singleton]
  have h1 : ((List.finRange K).flatMap fun i : Fin K =>
      ([PerfectCompletenessQPCP.TemplateStep.pauliX (scr ⟨i.val, by omega⟩),
        .cnot (a i) (scr ⟨i.val, by omega⟩) (ha_scr i ⟨i.val, by omega⟩),
        .cnot (b i) (scr ⟨i.val, by omega⟩) (hb_scr i ⟨i.val, by omega⟩)] :
        PerfectCompletenessQPCP.TemplateCircuit q L w N)).length ≤ K * 3 :=
    length_flatMap_finRange_le' K 3 _ fun _ => le_refl 3
  have h2 : (PerfectCompletenessQPCP.prefixMatchCircuit
      (fun i : Fin K => scr ⟨i.val, by omega⟩) (fun _ => true)
      ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
        have hv := congrArg Fin.val (scr.injective h); dsimp at hv; exact Fin.ext (by omega)⟩
      (fun i s h => by have hv := congrArg Fin.val (scr.injective h); dsimp at hv; omega) :
      PerfectCompletenessQPCP.TemplateCircuit q L w N).length ≤ 1 + K * 3 :=
    length_prefixMatch_le' _ _ _ _
  linarith

private lemma length_oneHotCount_le' {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p) :
    (PerfectCompletenessQPCP.oneHotCountCircuit ind dp hdisj : PerfectCompletenessQPCP.TemplateCircuit q L w N).length ≤
      1 + C * ((C + 1) * 4) := by
  unfold PerfectCompletenessQPCP.oneHotCountCircuit
  rw [List.length_append]
  have h0 : ([PerfectCompletenessQPCP.TemplateStep.pauliX (dp (0, 0))] : PerfectCompletenessQPCP.TemplateCircuit q L w N).length = 1 := rfl
  rw [h0]
  refine Nat.add_le_add_left (length_flatMap_finRange_le' C ((C + 1) * 4) _ fun j => ?_) 1
  refine length_flatMap_finRange_le' (C + 1) 4 _ fun m => ?_
  unfold PerfectCompletenessQPCP.oneHotCellStep
  dsimp only
  split_ifs <;> simp

private lemma length_fullDummyTrial_le {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (PerfectCompletenessQPCP.dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW) :
    (fullDummyTrialCircuit oneW blk hone : PerfectCompletenessQPCP.TemplateCircuit q L w N).length ≤
      q * 2 + q * (1 + L) + 1 := by
  unfold fullDummyTrialCircuit PerfectCompletenessQPCP.dummyTrialCircuit
  simp only [List.length_append]
  refine Nat.add_le_add
    (Nat.add_le_add (length_flatMap_finRange_le' q 2 _ fun _ => le_refl 2)
      (length_flatMap_finRange_le' q (1 + L) _ fun _ => by simp))
    (le_refl 1)

/-- `{+, *}`-monotone polynomial upper bound on `strongWorkspaceWidth M q w L r₀ T N_half`
in terms of `(M, w, L, r₀, R, T, N_half)` where `R = 2 ^ r₀`. -/
def strongWorkspacePolyBound (q M w L r₀ R T N_half : ℕ) : ℕ :=
  let C := R * q + M
  let dum := q * L + (L + 1 + w) + 2 * q
  let rsim := (L + 1 + w) + q * L + q + 1
  let dedup := C * L + C * C + C + (C + 1) * (C + 1) + C * M + (2 * L + 1) + (C + 1)
  let verScr0 := 1 + (2 * (q * L) + 1) + 1 + ((L + 1 + w + q * L) + 1) + 1 + (R + 1)
  let mwW := r₀ + T * dum + T + T + 1 + 2 * q
  let mwScr := (r₀ + 1) + q * L + (2 * (q * L) + 1) + (T + 1) + (2 * L + 1) + 1 +
    (2 * q + 1) + (mwW + 1)
  let mwDef := (2 * N_half) + (2 * N_half) + (2 * N_half + 1) * (2 * N_half + 1)
  (2 + R * dum + dedup + R * rsim + verScr0) + (mwW + mwScr + mwDef)

lemma strongWorkspacePolyBound_mono (q : ℕ)
    {M₁ M₂ w₁ w₂ L₁ L₂ r₁ r₂ R₁ R₂ T₁ T₂ N₁ N₂ : ℕ}
    (hM : M₁ ≤ M₂) (hw : w₁ ≤ w₂) (hL : L₁ ≤ L₂)
    (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) (hT : T₁ ≤ T₂) (hN : N₁ ≤ N₂) :
    strongWorkspacePolyBound q M₁ w₁ L₁ r₁ R₁ T₁ N₁ ≤
      strongWorkspacePolyBound q M₂ w₂ L₂ r₂ R₂ T₂ N₂ := by
  unfold strongWorkspacePolyBound
  dsimp only
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hM | exact hw | exact hL | exact hr | exact hR | exact hT | exact hN | exact le_refl _

lemma strongWorkspaceWidth_le_polyBound (M q w L r₀ T N_half : ℕ) :
    strongWorkspaceWidth M q w L r₀ T N_half ≤
      strongWorkspacePolyBound q M w L r₀ (2 ^ r₀) T N_half := by
  unfold strongWorkspaceWidth extraStrongWidth mwCleanScrWidth mwWorkWidth mwDeferredWidth
    PerfectCompletenessQPCP.compiledWorkspaceWidth PerfectCompletenessQPCP.dedupScratchWidth
    PerfectCompletenessQPCP.verifyScratchWidth PerfectCompletenessQPCP.dummyTrialWidth
    PerfectCompletenessQPCP.roundSimWidth PerfectCompletenessQPCP.dedupCandCount
    strongWorkspacePolyBound
  dsimp only
  have hq' : PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀) ≤ M := Nat.min_le_right _ _
  have hC : ((2 ^ r₀ * q + M) * PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀)) ≤
      (2 ^ r₀ * q + M) * M := Nat.mul_le_mul_left _ hq'
  omega

/-- `{+, *}`-monotone polynomial upper bound on `(verifyTemplateStrong M q w L r₀ T N_half k_th).length`
in terms of `(M, w, L, r₀, R, T, N_half)` where `R = 2 ^ r₀`. -/
def verifyTemplateStrongPolyBound (q M w L r₀ R T N_half : ℕ) : ℕ :=
  let mwW := r₀ + T * (q * L + (L + 1 + w) + 2 * q) + T + T + 1 + 2 * q
  let compCur := R * (2 * (r₀ + (1 + r₀ * 3)) + q * L)
  let pathHit := T * (12 * (q * L) + 3)
  let firstHit := T * (2 * (1 + T * 3) + 1)
  let selRef := T * (1 + q * 3)
  let routePf := q * (M * (2 * (12 * L + 3) + 3))
  let wStep := 2 + r₀ + T * (q * 2 + q * (1 + L) + 1) +
    (2 * compCur + pathHit + firstHit + selRef + routePf) + q * 2
  let measGood := 2 * (1 + (2 * q) * 3) + 1
  let measZero := 2 * (1 + mwW * 3) + 1
  let defStep := 2 * wStep + measGood + measZero
  let m := 2 * N_half
  m * defStep + m * 3 + (1 + m * ((m + 1) * 4)) + (m + 1)

lemma verifyTemplateStrongPolyBound_mono (q : ℕ)
    {M₁ M₂ w₁ w₂ L₁ L₂ r₁ r₂ R₁ R₂ T₁ T₂ N₁ N₂ : ℕ}
    (hM : M₁ ≤ M₂) (hw : w₁ ≤ w₂) (hL : L₁ ≤ L₂)
    (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) (hT : T₁ ≤ T₂) (hN : N₁ ≤ N₂) :
    verifyTemplateStrongPolyBound q M₁ w₁ L₁ r₁ R₁ T₁ N₁ ≤
      verifyTemplateStrongPolyBound q M₂ w₂ L₂ r₂ R₂ T₂ N₂ := by
  unfold verifyTemplateStrongPolyBound
  dsimp only
  repeat first
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | exact hM | exact hw | exact hL | exact hr | exact hR | exact hT | exact hN | exact le_refl _

theorem length_selectTemplateStrong_le (M q w L r₀ T N_half : ℕ) :
    (selectTemplateStrong M q w L r₀ T N_half).length ≤
      PerfectCompletenessQPCP.selectTemplatePolyBound M q L (2 ^ r₀) := by
  unfold selectTemplateStrong PerfectCompletenessQPCP.mapTemplateCircuit
  rw [List.length_map]
  exact PerfectCompletenessQPCP.length_selectTemplate_le M q w L (2 ^ r₀) 0

theorem length_verifyTemplateStrong_le (M q w L r₀ T N_half k_thresh : ℕ) :
    (verifyTemplateStrong M q w L r₀ T N_half k_thresh).length ≤
      verifyTemplateStrongPolyBound q M w L r₀ (2 ^ r₀) T N_half := by
  have hcompCur : (compCurPathCircuit M q w L r₀ T N_half).length ≤
      (2 ^ r₀) * (2 * (r₀ + (1 + r₀ * 3)) + q * L) := by
    unfold compCurPathCircuit
    refine length_flatMap_finRange_le' (2 ^ r₀) _ _ fun r => ?_
    dsimp only
    simp only [List.length_append, List.length_reverse]
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (length_flatMap_finRange_le' r₀ 1 _ fun _ => by split_ifs <;> simp)
          (length_prefixMatch_le' _ _ _ _))
        (length_flatMap_finRange_le' q L _ fun _ => by simp))
      (Nat.add_le_add
        (length_flatMap_finRange_le' r₀ 1 _ fun _ => by split_ifs <;> simp)
        (length_prefixMatch_le' _ _ _ _))) ?_
    omega
  have hpathHit : (mwPathHitCircuit M q w L r₀ T N_half).length ≤ T * (12 * (q * L) + 3) :=
    length_flatMap_finRange_le' T _ _ fun _ => length_eqBitBlock_le' _ _ _ _ _ _ _ _ _
  have hfirstHit : (mwFirstHitCircuit M q w L r₀ T N_half).length ≤ T * (2 * (1 + T * 3) + 1) := by
    unfold mwFirstHitCircuit
    refine length_flatMap_finRange_le' T _ _ fun (t : Fin T) => ?_
    dsimp only
    simp only [List.length_append, List.length_reverse, List.length_singleton]
    have ht : t.val < T := t.isLt
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add (length_prefixMatch_le' _ _ _ _) (le_refl 1))
      (length_prefixMatch_le' _ _ _ _)) ?_
    omega
  have hselRef : (mwSelectTrialRefCircuit M q w L r₀ T N_half).length ≤ T * (1 + q * 3) := by
    unfold mwSelectTrialRefCircuit
    refine length_flatMap_finRange_le' T _ _ fun t => ?_
    dsimp only; rw [List.length_append]
    refine Nat.add_le_add (le_refl 1) (length_flatMap_finRange_le' q 3 _ fun _ => le_refl 3)
  have hroutePf : (mwRouteProofCircuit M q w L r₀ T N_half).length ≤
      q * (M * (2 * (12 * L + 3) + 3)) := by
    unfold mwRouteProofCircuit
    refine length_flatMap_finRange_le' q _ _ fun s => ?_
    calc ((List.finRange (PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀))).flatMap _).length
        ≤ PerfectCompletenessQPCP.compiledQueryCount M q (2 ^ r₀) * (2 * (12 * L + 3) + 3) :=
          length_flatMap_finRange_le' _ _ _ fun a => by
            dsimp only
            simp only [List.length_append, List.length_reverse, PerfectCompletenessQPCP.cswapCircuit,
              List.length_cons, List.length_nil]
            refine le_trans (Nat.add_le_add
              (Nat.add_le_add (length_eqBitBlock_le' _ _ _ _ _ _ _ _ _) (le_refl 3))
              (length_eqBitBlock_le' _ _ _ _ _ _ _ _ _)) ?_
            omega
      _ ≤ M * (2 * (12 * L + 3) + 3) := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  have hwStep : (mwStepTemplate M q w L r₀ T N_half).length ≤
      2 + r₀ + T * (q * 2 + q * (1 + L) + 1) +
        (2 * ((2 ^ r₀) * (2 * (r₀ + (1 + r₀ * 3)) + q * L)) +
          T * (12 * (q * L) + 3) + T * (2 * (1 + T * 3) + 1) +
          T * (1 + q * 3) + q * (M * (2 * (12 * L + 3) + 3))) + q * 2 := by
    unfold mwStepTemplate mwRoutingFullCircuit mwBellRotCircuit
    dsimp only
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_finRange,
      List.length_singleton]
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (le_refl 1) (le_refl r₀))
            (length_flatMap_finRange_le' T (q * 2 + q * (1 + L) + 1) _ fun _ =>
              length_fullDummyTrial_le _ _ _))
          (le_refl 1))
        (Nat.add_le_add
          (Nat.add_le_add hcompCur
            (Nat.add_le_add
              (Nat.add_le_add (Nat.add_le_add hpathHit hfirstHit) hselRef)
              hroutePf))
          hcompCur))
      (length_flatMap_finRange_le' q 2 _ fun _ => le_refl 2)) ?_
    omega
  unfold verifyTemplateStrong verifyTemplateStrongPolyBound
  dsimp only
  simp only [List.length_append]
  have hallSteps : ((List.finRange (2 * N_half)).flatMap
      (mwDeferredStepCircuit M q w L r₀ T N_half)).length ≤
      (2 * N_half) *
        (2 * (2 + r₀ + T * (q * 2 + q * (1 + L) + 1) +
          (2 * ((2 ^ r₀) * (2 * (r₀ + (1 + r₀ * 3)) + q * L)) +
            T * (12 * (q * L) + 3) + T * (2 * (1 + T * 3) + 1) +
            T * (1 + q * 3) + q * (M * (2 * (12 * L + 3) + 3))) + q * 2) +
          (2 * (1 + (2 * q) * 3) + 1) +
          (2 * (1 + (r₀ + T * (q * L + (L + 1 + w) + 2 * q) + T + T + 1 + 2 * q) * 3) + 1)) := by
    refine length_flatMap_finRange_le' (2 * N_half) _ _ fun step => ?_
    unfold mwDeferredStepCircuit
    split_ifs
    · simp only [List.length_append, PerfectCompletenessQPCP.invertTemplateCircuit_length]
      unfold mwMeasGoodCopyCircuit
      dsimp only; simp only [List.length_append, List.length_reverse, List.length_singleton]
      refine le_trans (Nat.add_le_add
        (Nat.add_le_add hwStep
          (Nat.add_le_add
            (Nat.add_le_add (length_prefixMatch_le' _ _ _ _) (le_refl 1))
            (length_prefixMatch_le' _ _ _ _)))
        hwStep) ?_
      omega
    · unfold mwMeasZeroCopyCircuit
      dsimp only; simp only [List.length_append, List.length_reverse, List.length_singleton]
      refine le_trans (Nat.add_le_add
        (Nat.add_le_add (length_prefixMatch_le' _ _ _ _) (le_refl 1))
        (length_prefixMatch_le' _ _ _ _)) ?_
      unfold mwWorkWidth PerfectCompletenessQPCP.dummyTrialWidth
      omega
  have hstay : (mwStayComputeCircuit M q w L r₀ T N_half).length ≤ (2 * N_half) * 3 := by
    unfold mwStayComputeCircuit
    refine length_flatMap_finRange_le' (2 * N_half) 3 _ fun step => ?_
    split_ifs <;> simp
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hallSteps hstay) (length_oneHotCount_le' _ _ _))
    (by simpa using (length_flatMap_finRange_le' (2 * N_half + 1) 1 _ fun _ => by split_ifs <;> simp))

theorem compileGateStrong_selectGates_length_le {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) :
    (compileGateStrong r₀ T N_half k_thresh D).selectGates.length ≤
      PerfectCompletenessQPCP.selectTemplatePolyBound D.M q D.L (2 ^ r₀) * (1 + 7 * totalStageGates D) := by
  unfold compileGateStrong ofPCGateNonAdaptive compilePCGateStrong
  simp only [List.length_map]
  calc (PerfectCompletenessQPCP.expandTemplateCircuitToUniv (toPCGateAdaptive D) _
        (selectTemplateStrong D.M q D.w D.L r₀ T N_half)).length
      ≤ (selectTemplateStrong D.M q D.w D.L r₀ T N_half).length *
          (1 + 7 * PerfectCompletenessQPCP.totalStageGates (toPCGateAdaptive D)) :=
        PerfectCompletenessQPCP.length_expandTemplateCircuitToUniv_le (toPCGateAdaptive D) _ _
    _ ≤ PerfectCompletenessQPCP.selectTemplatePolyBound D.M q D.L (2 ^ r₀) * (1 + 7 * totalStageGates D) := by
        rw [totalStageGates_toPCGateAdaptive]
        exact Nat.mul_le_mul_right _ (length_selectTemplateStrong_le D.M q D.w D.L r₀ T N_half)

theorem compileGateStrong_verifyGates_length_le {q : ℕ} (r₀ T N_half k_thresh : ℕ)
    (D : GateAdaptiveVerifier q) :
    (compileGateStrong r₀ T N_half k_thresh D).verifyGates.length ≤
      verifyTemplateStrongPolyBound q D.M D.w D.L r₀ (2 ^ r₀) T N_half *
        (1 + 7 * totalStageGates D) := by
  unfold compileGateStrong ofPCGateNonAdaptive compilePCGateStrong
  simp only [List.length_map]
  calc (PerfectCompletenessQPCP.expandTemplateCircuitToUniv (toPCGateAdaptive D) _
        (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh)).length
      ≤ (verifyTemplateStrong D.M q D.w D.L r₀ T N_half k_thresh).length *
          (1 + 7 * PerfectCompletenessQPCP.totalStageGates (toPCGateAdaptive D)) :=
        PerfectCompletenessQPCP.length_expandTemplateCircuitToUniv_le (toPCGateAdaptive D) _ _
    _ ≤ verifyTemplateStrongPolyBound q D.M D.w D.L r₀ (2 ^ r₀) T N_half *
          (1 + 7 * totalStageGates D) := by
        rw [totalStageGates_toPCGateAdaptive]
        exact Nat.mul_le_mul_right _
          (length_verifyTemplateStrong_le D.M q D.w D.L r₀ T N_half k_thresh)

end TruthMines.Results.StrongErrorReductionQPCP
end
