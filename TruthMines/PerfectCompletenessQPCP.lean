module

public import TruthMines.PerfectCompletenessQPCP.Defs
public import TruthMines.PerfectCompletenessQPCP.JordanAmplification
public import TruthMines.PerfectCompletenessQPCP.GateSemantics
public import TruthMines.PerfectCompletenessQPCP.ReversiblePrimitives
public import TruthMines.PerfectCompletenessQPCP.CircuitLayout
public import TruthMines.PerfectCompletenessQPCP.ClassicalSubcircuits
public import TruthMines.PerfectCompletenessQPCP.CircuitSemantics
public import TruthMines.PerfectCompletenessQPCP.SelectSemantics
public import TruthMines.PerfectCompletenessQPCP.RoundKraus
public import TruthMines.PerfectCompletenessQPCP.VerifySemantics
public import TruthMines.PerfectCompletenessQPCP.UniformGateCompiler
public import TruthMines.PerfectCompletenessQPCP.PolyTimeUniformity
public import TruthMines.PerfectCompletenessQPCP.UniformCompilerTM
public import TruthMines.PerfectCompletenessQPCP.AdaptiveToNonAdaptive
public import TruthMines.PerfectCompletenessQPCP.AdaptiveWitness

/-!
# Perfect-Completeness Quantum PCPs: Constant-Query Uniform Non-Adaptive Simulation

Root entry point for `TruthMines.PerfectCompletenessQPCP`, resolving the perfect-completeness
adaptive-vs.-non-adaptive simulation question of Buhrman, Helsen, and Weggemans (*Quantum* **9**,
1791 (July 11, 2025), `arXiv:2403.04841v3`, Section 1.4, p. 9, *"Quantum PCPs with perfect
completeness"*) in the per-instance hardcoded-input `UnivGate` model:

* **`uniform_adaptive_to_nonadaptive_perfect_completeness`**: every bitstring promise problem in
  `UniformAdaptiveQPCP1 q (fun _ => s)` (`q ≥ 1`, `0 ≤ s < 1`) lies in
  `UniformNonAdaptiveQPCP1 (amplificationRounds q s s' * q) (fun _ => s')` (`s' > 0`), with
  zero-error elementary gate synthesis over `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`,
  polynomial-time `TM2` circuit generation (`FinStackTM2ComputableInPolyTime`) over injective
  `CircuitSym` serialization, explicit `Polynomial ℕ` register and gate bounds in `n = x.length`,
  exact perfect completeness `c' = 1`, and untouched single-copy quantum witnesses
  (`outputWitnessState ξ = ξ`).
* **`compileGateNonAdaptive_simulation`** (together with the supporting template-level interface
  `qpcp_adaptive_perfect_completeness_to_nonadaptive_family`): concrete gate-level compilation of
  `(selectTemplate, verifyTemplate)` establishing pointwise single-state rejection lower bounds,
  single-copy witness restoration, and multi-round soundness amplification in the `c = 1` setting.
* **`adaptiveBasisSwitch_nonvacuity`**: infinite uniform non-vacuity and adaptivity witness family
  (`yes` and `no` both infinite, `pathProb = 1` vs `0` across every YES instance).
-/
