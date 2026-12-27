# Structured register programs on finite-stack Turing machines

This package implements a general structured imperative register-and-array
machine with a verified compiler to Mathlib's actual `Turing.FinTM2`.
It follows the standard programming-language and machine-simulation
frameworks in Neil D. Jones, *Computability and Complexity: From a
Programming Perspective* (MIT Press, 1997), Chapters 6–8 and
Section 16.4.3 (time semantics of WHILE programs), and C. H. Papadimitriou,
*Computational Complexity* (Addison-Wesley, 1994), Section 2.6
(Random Access Machines, especially the simulation in Theorem 2.5).
The construction here is the bounded-data variant using unary scalar
values and finite delimiter-separated arrays, not the unrestricted
binary RAM simulation of Papadimitriou's theorem. No new complexity
separation or unrestricted unit-cost integer arithmetic is claimed.

## Main results

The namespace is `TruthMines.Core.Complexity.FiniteStackTM2.Structured`.

- `Exec.compile` and `Exec.outputsInTime` lower arbitrary structured
  single-symbol source programs to finite labels and actual native
  TM2 transitions. A source step is a finite symbol instruction or
  control test; the continuation theorem preserves the exact step
  count, with one final halting instruction for complete programs.
- `Registers` and `RegCmd` give typed scalar and array states, a finite
  register instruction set (including in-range reads and writes), and
  sequential, conditional and while control. The unary scalar and
  delimiter-separated array representation is maintained by the
  proved source execution of every register primitive. There is no
  abstract unit-cost operation on an unbounded word in the compiled
  machine.
- `RegExec.compile` and `RegExec.outputs` prove the composed forward
  simulation for every terminating high-level execution, preserving
  the register state and the verified symbol-step upper bound.
- `RegExec.exists_boundedUnitExec` proves that every terminating run
  has a finite data bound and a corresponding finite unit-step run.
  `BoundedUnitExec.outputs` proves that an arbitrary fixed finite
  register program with a run of s unit instructions and maximum
  encoded data bound B has a native TM2 run of at most
  (30 B + 20) s + 1 steps. The compiler does not depend on the bound,
  execution or input. The logical bound B measures scalar magnitude
  and each array's encoded symbol length, not the bit length of an
  arbitrarily large integer. Array reads and writes require a valid
  index, and tail a nonempty array; the semantics represents exactly
  those defined operations.
- `boundedRegisterComputableInTime` and
  `boundedRegisterComputableInPolyTime` assemble the native Mathlib time
  certificates from executions on all inputs. The latter uses the
  explicit polynomial (30 B + 20) T + 1 in the data-size and unit-step
  polynomials. `boundedRegisterFinStackPolyTime` gives the existing
  stronger Core certificate with all work alphabets finite.

## Integration

`Structured.lean` compiles directly to the machine and configurations
used by the existing `Simulation.lean`. The existing `StackTransfer`
module contains its own low-level transfer statements and verification;
`StackMacros` and the array modules instead prove the operational
semantics of the structured source-language programs, which are then
composed by one syntax-directed compiler theorem. `TimeCertificates`
uses the existing `Certificates.lean` type, rather than creating a
parallel notion of computability. No new dependency or external
Lean code is used.
