module

public import TruthMines.Core.Complexity.ArithmeticCircuit.BrentProgram
import Mathlib.Tactic.Ring

/-!
# Two coefficients on one genuine arithmetic circuit

A known multiplicative identity or additive zero is a tag, not an external scalar
wire and not an arithmetic instruction. All other coefficients are existing
primary or gate wires on one and the same DAG. Multiplication can therefore use
one previously computed intermediate in both outputs of an affine calculation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent

variable {K V : Type*} [CommRing K] {n : ℕ} {d : CircuitDag K V n}

/-- A distinguished known coefficient, or an actual live port with a deadline. -/
inductive Tagged (d : CircuitDag K V n) (unit : MvPolynomial V K) (ticks : ℕ) : MvPolynomial V K → Type _
  | trivial : Tagged d unit ticks unit
  | live {f : MvPolynomial V K} : Port d f ticks → Tagged d unit ticks f

variable {z a b f g : MvPolynomial V K} {w t s u w' t' : ℕ}

def Tagged.keep (A : Tagged d z t a) (E : Builder d) : Tagged E.dag z t a :=
  match A with
  | .trivial => .trivial
  | .live q => .live (q.keep E)

def Tagged.later (A : Tagged d z t a) (h : t ≤ u) : Tagged d z u a :=
  match A with
  | .trivial => .trivial
  | .live q => .live (q.later h)

/-- A program suffix with a possibly constant output coefficient. -/
structure TaggedBlock (d : CircuitDag K V n) (unit f : MvPolynomial V K) (w t : ℕ) where
  ext : Expansion d w t
  port : Tagged ext.dag unit t f

/-- Both outputs of a one-hole context share the *same* extension and gate clock. -/
structure AffineBlock (d : CircuitDag K V n) (a b : MvPolynomial V K) (w t : ℕ) where
  ext : Expansion d w t
  slope : Tagged ext.dag 1 t a
  bias : Tagged ext.dag 0 t b

/-- The empty path has two free tags and no arithmetic work. -/
noncomputable def AffineBlock.identity (d : CircuitDag K V n) : AffineBlock d 1 0 0 0 :=
  ⟨Expansion.ident d, .trivial, .trivial⟩

noncomputable def AffineBlock.relax (B : AffineBlock d a b w t) (hw : w ≤ w') (ht : t ≤ t') :
    AffineBlock d a b w' t' :=
  ⟨B.ext.relax hw ht, B.slope.later ht, B.bias.later ht⟩

def TaggedBlock.existing (A : Tagged d z t f) : TaggedBlock d z f 0 t :=
  ⟨(Expansion.ident d).relax le_rfl (Nat.zero_le _), A⟩

def TaggedBlock.relax (B : TaggedBlock d z f w t) (hw : w ≤ w') (ht : t ≤ t') :
    TaggedBlock d z f w' t' :=
  ⟨B.ext.relax hw ht, B.port.later ht⟩

def taggedOut (z : MvPolynomial V K) (B : ValueBlock d f w t) : TaggedBlock d z f w t :=
  ⟨B.ext, .live B.port⟩

/-- Multiply by a slope. A tagged one leaves the original wire unchanged. -/
noncomputable def scaleLive (A : Tagged d 1 t a) (X : Port d f u) :
    ValueBlock d (a * f) 1 (max t u + 1) := by
  cases A with
  | trivial => simpa using (ValueBlock.existing X).relax (w' := 1) (t' := max t u + 1) (by decide) (by omega)
  | live x => exact ValueBlock.gate .mul (by decide) x X

/-- Add a bias. A tagged zero does not add a gate. -/
noncomputable def addLive (X : Port d f t) (B : Tagged d 0 u b) :
    ValueBlock d (f + b) 1 (max t u + 1) := by
  cases B with
  | trivial => simpa using (ValueBlock.existing X).relax (w' := 1) (t' := max t u + 1) (by decide) (by omega)
  | live y => exact ValueBlock.gate .add (by decide) X y

/-- Multiply two slope coefficients, neither of which is stored as a scalar wire. -/
noncomputable def slopes (A : Tagged d 1 t a) (B : Tagged d 1 u b) :
    TaggedBlock d 1 (a * b) 1 (max t u + 1) := by
  cases A with
  | trivial => simpa using (TaggedBlock.existing B).relax (w' := 1) (t' := max t u + 1) (by decide) (by omega)
  | live x =>
    cases B with
    | trivial =>
      simpa using (taggedOut 1 (ValueBlock.existing x)).relax (w' := 1) (t' := max t u + 1) (by decide) (by omega)
    | live y => exact taggedOut 1 (ValueBlock.gate .mul (by decide) x y)

/-- Scale a possibly absent intercept, retaining the zero tag when appropriate. -/
noncomputable def scaleBias (A : Tagged d 1 t a) (B : Tagged d 0 u b) :
    TaggedBlock d 0 (a * b) 1 (max t u + 1) := by
  cases B with
  | trivial =>
    simpa using (TaggedBlock.existing (Tagged.trivial : Tagged d (0 : MvPolynomial V K) u 0)).relax
      (w' := 1) (t' := max t u + 1) (by decide) (by omega)
  | live y => exact taggedOut 0 (scaleLive A y)

/-- Add two intercepts, preserving the zero tag when both are zero. -/
noncomputable def biases (A : Tagged d 0 t a) (B : Tagged d 0 u b) :
    TaggedBlock d 0 (a + b) 1 (max t u + 1) := by
  cases A with
  | trivial => simpa using (TaggedBlock.existing B).relax (w' := 1) (t' := max t u + 1) (by decide) (by omega)
  | live x => exact taggedOut 0 (addLive x B)

/-- Use a computed value inside a computed affine context. This requires at most
two more arithmetic instructions; no copy of the value circuit is made. -/
noncomputable def applyAffine (A : Tagged d 1 t a) (B : Tagged d 0 t b) (X : Port d f u) :
    ValueBlock d (a * f + b) 2 (max t u + 2) := by
  let M := scaleLive A X
  let S := addLive M.port (B.keep M.ext.toBuilder)
  exact ⟨(M.ext.follow S.ext).relax (by decide) (by omega), S.port.later (by omega)⟩

/-- Trivial outer and inner contexts leave one input wire and one identity tag.
There is no gate even though a second coefficient is recorded. -/
def identityPairAdd (R : Port d f t) : AffineBlock d 1 f 0 t :=
  ⟨(Expansion.ident d).relax le_rfl (Nat.zero_le _), .trivial, .live R⟩

def identityPairMul (R : Port d f t) : AffineBlock d f 0 0 t :=
  ⟨(Expansion.ident d).relax le_rfl (Nat.zero_le _), .live R, .trivial⟩

/-- Extend the inner affine pair by summing with a side value, without an outer path. -/
noncomputable def innerAdd (A : Tagged d 1 t a) (B : Tagged d 0 t b) (R : Port d f u) :
    AffineBlock d a (b + f) 2 (max t u + 1) := by
  let S := addLive R B
  have hs : b + f = f + b := add_comm _ _
  refine ⟨S.ext.relax (by decide) (by omega), (A.keep S.ext.toBuilder).later (by omega), ?_⟩
  rw [hs]
  exact .live (S.port.later (by omega))

/-- Extend the inner affine pair by multiplying by a common sibling. The two
required products can run in the same tick and consume the same sibling port. -/
noncomputable def innerMul (A : Tagged d 1 t a) (B : Tagged d 0 t b) (R : Port d f u) :
    AffineBlock d (a * f) (b * f) 2 (max t u + 1) := by
  let X := scaleLive A R
  let Y := scaleBias (.live (R.keep X.ext.toBuilder)) (B.keep X.ext.toBuilder)
  refine ⟨(X.ext.follow Y.ext).relax (by decide) (by omega),
    .live ((X.port.keep Y.ext.toBuilder).later (by omega)), ?_⟩
  rw [mul_comm b f]
  exact Y.port.later (by omega)

end TruthMines.Core.Complexity.DivisionFree.Brent

/-! ## Joint affine composition on the same suffix -/

namespace TruthMines.Core.Complexity.DivisionFree.Brent

variable {K V : Type*} [CommRing K] {n : ℕ} {d : CircuitDag K V n}
variable {a b i j r f : MvPolynomial V K} {w t s u : ℕ}

def ValueBlock.prefixed (E : Expansion d s u) (B : ValueBlock E.dag f w t) :
    ValueBlock d f (s + w) (max u t) :=
  ⟨E.follow B.ext, B.port.later (le_max_right _ _)⟩

noncomputable def AffineBlock.prefixed (E : Expansion d s u) (B : AffineBlock E.dag a b w t) :
    AffineBlock d a b (s + w) (max u t) :=
  ⟨E.follow B.ext, B.slope.later (le_max_right _ _), B.bias.later (le_max_right _ _)⟩

/-- With identity inner context, the shifted slope stays unchanged. -/
noncomputable def outerAdd (A : Tagged d 1 t a) (B : Tagged d 0 t b) (R : Port d r u) :
    AffineBlock d a (a * r + b) 2 (max t u + 2) := by
  let F := applyAffine A B R
  exact ⟨F.ext, (A.keep F.ext.toBuilder).later (by omega), .live F.port⟩

/-- With identity inner context, multiplying the argument changes only the slope. -/
noncomputable def outerMul (A : Tagged d 1 t a) (B : Tagged d 0 t b) (R : Port d r u) :
    AffineBlock d (a * r) b 2 (max t u + 2) := by
  let F := scaleLive A R
  exact ⟨F.ext.relax (by decide) (by omega), .live (F.port.later (by omega)),
    (B.keep F.ext.toBuilder).later (by omega)⟩

/-- General additive split: both context pairs start by `t`, the side value
by `t+1`. The two resulting coefficients are available together at `t+4`. -/
noncomputable def composeAdd (A : Tagged d 1 t a) (B : Tagged d 0 t b)
    (I : Tagged d 1 t i) (J : Tagged d 0 t j) (R : Port d r (t + 1)) :
    AffineBlock d (a * i) (a * (j + r) + b) 4 (t + 4) := by
  let Q := addLive R J
  let M := scaleLive (A.keep Q.ext.toBuilder) Q.port
  let QM := Q.ext.follow M.ext
  let Y := addLive M.port (B.keep QM.toBuilder)
  let QMY := QM.follow Y.ext
  let X := slopes (A.keep QMY.toBuilder) (I.keep QMY.toBuilder)
  have heq : a * (j + r) + b = a * (r + j) + b := by ring
  refine ⟨(QMY.follow X.ext).relax (by decide) (by omega), X.port.later (by omega), ?_⟩
  rw [heq]
  exact .live ((Y.port.keep X.ext.toBuilder).later (by omega))

/-- General multiplicative split. `M.port` is a single computed wire for
`a*r`; the new slope and the scaled inner bias both use precisely that port. -/
noncomputable def composeMul (A : Tagged d 1 t a) (B : Tagged d 0 t b)
    (I : Tagged d 1 t i) (J : Tagged d 0 t j) (R : Port d r (t + 1)) :
    AffineBlock d (a * (i * r)) (a * (j * r) + b) 4 (t + 4) := by
  let M := scaleLive A R
  let X := scaleLive (I.keep M.ext.toBuilder) M.port
  let MX := M.ext.follow X.ext
  let Q := scaleBias (.live (M.port.keep X.ext.toBuilder)) (J.keep MX.toBuilder)
  let MXQ := MX.follow Q.ext
  let Y := biases Q.port (B.keep MXQ.toBuilder)
  have ha : a * (i * r) = i * (a * r) := by ring
  have hb : a * (j * r) + b = (a * r) * j + b := by ring
  refine ⟨(MXQ.follow Y.ext).relax (by decide) (by omega), ?_, ?_⟩
  · rw [ha]
    exact .live ((X.port.keep (Q.ext.follow Y.ext).toBuilder).later (by omega))
  · rw [hb]
    exact Y.port.later (by omega)

end TruthMines.Core.Complexity.DivisionFree.Brent
