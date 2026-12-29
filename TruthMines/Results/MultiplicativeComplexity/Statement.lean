module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Statements: Multiplicative Complexity Separation on Six Inputs

Self-contained definitions of XOR–AND circuits over `𝔽₂` and Obuchi's homogeneous quadratic map
`Qmap : 𝔽₂⁶ → 𝔽₂⁵`, matching the circuit model of Mirwald–Schnorr (1992), Boyar–Find (2014/2018),
and Obuchi (2026), together with the three closed `Claim.*` propositions proved in `Solution.lean`.
-/

@[expose] public section

namespace TruthMines.Results.MultiplicativeComplexity

/-- The field with two elements. -/
abbrev F := ZMod 2

/-- An affine combination of the inputs `I` and of `g` gate values. -/
structure Affine (I : Type) (g : ℕ) where
  const : F
  lin : I → F
  gat : Fin g → F

/-- A circuit with `size` fan-in-two AND gates; gate `r` may only read gates `j < r`
(entries of `gat` at indices `≥ r` are ignored). -/
structure Circuit (I O : Type) where
  size : ℕ
  left : Fin size → Affine I size
  right : Fin size → Affine I size
  out : O → Affine I size

variable {I O : Type} [Fintype I]

/-- Value of an affine combination, reading only gates `j` with `j < bound`. -/
def Affine.evalBelow {g : ℕ} (A : Affine I g) (x : I → F) (bound : ℕ)
    (v : (j : Fin g) → j.val < bound → F) : F :=
  A.const + ∑ i, A.lin i * x i + ∑ j : Fin g, (if h : j.val < bound then A.gat j * v j h else 0)

/-- The value of AND gate `r` on input `x`. -/
def Circuit.gateVal (C : Circuit I O) (x : I → F) (r : Fin C.size) : F :=
  (C.left r).evalBelow x r.val (fun j _ => C.gateVal x j) *
  (C.right r).evalBelow x r.val (fun j _ => C.gateVal x j)
termination_by r.val
decreasing_by all_goals assumption

/-- The value of output `o` on input `x`. -/
def Circuit.outVal (C : Circuit I O) (x : I → F) (o : O) : F :=
  (C.out o).evalBelow x C.size (fun j _ => C.gateVal x j)

/-- A circuit is quadratic if no AND gate reads another AND gate. -/
def Circuit.IsQuadratic (C : Circuit I O) : Prop :=
  ∀ r j, (C.left r).gat j = 0 ∧ (C.right r).gat j = 0

/-- The five quadratic forms from Obuchi (2026) (`x_{ij}` in 1-based notation corresponds to
`x (i - 1) * x (j - 1)` in 0-based `Fin 6` indices). -/
def Qmap (x : Fin 6 → F) : Fin 5 → F :=
  ![x 0 * x 1 + x 0 * x 2 + x 0 * x 3,
    x 0 * x 2 + x 0 * x 3 + x 2 * x 3,
    x 0 * x 1 + x 0 * x 2 + x 1 * x 2 + x 1 * x 3 + x 2 * x 3,
    x 0 * x 2 + x 1 * x 2 + x 0 * x 3 + x 2 * x 3 + x 0 * x 4 + x 2 * x 4 + x 3 * x 4 + x 1 * x 5 +
      x 3 * x 5,
    x 0 * x 2 + x 1 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 4 + x 3 * x 4 + x 3 * x 5]

/-- The circuit `C` computes the map `f`. -/
def Computes (C : Circuit I O) (f : (I → F) → O → F) : Prop :=
  ∀ x o, C.outVal x o = f x o

/-- Some XOR–AND circuit with at most `t` AND gates computes `f`. -/
def MCLe (f : (I → F) → O → F) (t : ℕ) : Prop :=
  ∃ C : Circuit I O, C.size ≤ t ∧ Computes C f

/-- Some quadratic circuit with at most `t` AND gates computes `f`. -/
def QMCLe (f : (I → F) → O → F) (t : ℕ) : Prop :=
  ∃ C : Circuit I O, C.IsQuadratic ∧ C.size ≤ t ∧ Computes C f

/-- A quadratic circuit computes `f`, and AND gates that read other AND gates save at least one
gate. -/
def Separates (f : (I → F) → O → F) : Prop :=
  (∃ t, QMCLe f t) ∧ ∃ t, MCLe f t ∧ ¬ QMCLe f t

/-- Obuchi's theorem: `MC(Qmap) = 6` and `qMC(Qmap) = 7`. -/
def Claim.six_vs_seven : Prop :=
  (∃ C : Circuit (Fin 6) (Fin 5), C.size = 6 ∧ Computes C Qmap) ∧
  (∀ C : Circuit (Fin 6) (Fin 5), Computes C Qmap → 6 ≤ C.size) ∧
  (∃ C : Circuit (Fin 6) (Fin 5), C.IsQuadratic ∧ C.size = 7 ∧ Computes C Qmap) ∧
  (∀ C : Circuit (Fin 6) (Fin 5), C.IsQuadratic → Computes C Qmap → 7 ≤ C.size)

/-- Obuchi's map on six inputs with five outputs separates `MC` from `qMC`. -/
def Claim.separates_Qmap : Prop :=
  Separates Qmap

/-- Up to a multiple of any nonzero direction `n`, six quadratic AND gates compute `Qmap`. -/
def Claim.qmcLe_six_modulo_direction : Prop :=
  ∀ n : Fin 5 → F, n ≠ 0 → ∃ e : (Fin 6 → F) → F, QMCLe (fun x a => Qmap x a + n a * e x) 6

end TruthMines.Results.MultiplicativeComplexity
