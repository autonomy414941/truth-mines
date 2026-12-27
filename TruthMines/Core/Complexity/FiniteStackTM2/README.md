# Finite-stack polynomial-time TM2 machines

These modules contain the existing general machine infrastructure used by the [perfect-completeness gate compiler](../../../Results/PerfectCompletenessQPCP/PolyTimeUniformity.lean). The Lean namespace is `TruthMines.Core.Complexity.FiniteStackTM2`. Import [Certificates](Certificates.lean) for the finite-alphabet interface; import its lower layers on their own when appropriate.

- [Simulation](Simulation.lean) proves an output-length polynomial for Mathlib machines, embeds subprograms into sums of dependent stacks, and transports actual step iterations through those embeddings.
- [StackTransfer](StackTransfer.lean) gives the verified reversing stack transfer, fixed-list push and duplicate transfer statements.
- [Composition](Composition.lean) constructs the composite machine and its polynomial running-time certificate from the original two machines. The intermediate alphabet is finite and inhabited.
- [Certificates](Certificates.lean) transports the existing additional finiteness field through composition, symbol mapping and change of encoding. The certificate contains Mathlib's `Turing.TM2ComputableInPolyTime` and a `Fintype` witness for every work alphabet, including work stacks other than the input.

The machine, transitions and step-counted computation are those of [Mathlib’s Turing-machine computability module](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html). This is a relocation of the checked machine code from [#997](https://github.com/tomato414941/truth-mines/pull/997), not another definition of polynomial-time computability or a new complexity result. Compiler-specific symbols, balanced-tree serialization and gate constructors stay in the application. Both the [uniform gate compiler](../../../Results/PerfectCompletenessQPCP/UniformCompilerTM.lean) and its [adaptive witness](../../../Results/PerfectCompletenessQPCP/AdaptiveWitness.lean) use this shared certificate directly.

- [Structured register programs](Structured/README.md) provides the verified structured-program compiler, finite-array register semantics, linear bounded-data overhead, and native time certificates.
