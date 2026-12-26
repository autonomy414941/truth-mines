/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Weil

/-!
# The two spectral inputs

The scalar transform of Getz–Gu–Hsu, arXiv:2608.09446v2, Corollary 9.3, uses the
character gamma factors and a gamma factor for the auxiliary pair. For a principal
series auxiliary input the latter is a product of character factors.

We give the rule *more* information, allowing every angular weight in the
ramified Tate sums for both the given and dual inputs. See Tate's local constant
formula and induction in degree zero for the unramified quadratic extension.
The desired output uses the actual reverse characteristic polynomials on inertia
invariants, without prescribing a factorization or a list of their roots.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Core.NumberTheory

def untwisted : Quartic := ⟨1, one_pow _⟩

/-- The tensor of the moving GL₄ input and the dual of the fixed GL₄ input,
written canonically as Hom. -/
def pair (z : Quartic) : Artin ℂ Tame where
  V := (first untwisted).V →ₗ[ℂ] (first z).V
  ρ := (first untwisted).ρ.linHom (first z).ρ
  isOpen_ker := isOpen_discrete _

/-- The tensor with the unramified GL₃ parameter having three eigenvalues one. -/
def triple (z : Quartic) : Artin ℂ Tame :=
  (pair z).prod ((pair z).prod (pair z))

def euler (A : Artin ℂ Tame) : Polynomial ℂ :=
  A.eulerWith inertia frob frob_normalizes

/-- Level c = n+1. The ring modulo 19^c of the unramified quadratic extension
is written in coordinates u + iv with i² = -1. The first weight can be any
function of the residue in this ring. The second can be any function of its norm.
A nonzero w is the base quasi-character's unramified parameter, including any
shift in the complex argument. Allowing zero as well strengthens the obstruction. -/
structure TateTest where
  n : ℕ
  residue : ZMod 19 → ZMod 19 → ℂ
  normWeight : ZMod (19 ^ (n + 1)) → ℂ
  frequency : ZMod (19 ^ (n + 1))
  w : ℂ

/-- Angular part of the local constant on the units, normalized by
the inverse square root of the size of the quadratic ring. For character
tests the two weights are the inverse tame inducing character and the
inverse base unit character. The trace in the additive character is 2u.
In this family all character twists are ramified: the two inertia
eigencharacters are distinct and exchanged by Frobenius. -/
def angular (t : TateTest) : ℂ :=
  let c := t.n + 1
  let q := 19 ^ c
  let red : ZMod q →+* ZMod 19 := ZMod.castHom (dvd_pow_self _ (Nat.succ_ne_zero t.n)) _
  (∑ u : ZMod q, ∑ v : ZMod q,
      if (red u) ^ 2 + (red v) ^ 2 = 0 then 0 else
        t.residue (red u) (red v) * t.normWeight (u ^ 2 + v ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((t.frequency * (2 * u)).val : ℂ) / q)) / (19 : ℂ) ^ c

/-- The two copies give a square. The norm of a uniformizer of the
quadratic extension is 19², giving exponent 2c for the unramified twist
of each ramified local constant. -/
def characterFactor (z : ℂ) (t : TateTest) : ℂ :=
  ((z * t.w) ^ (2 * (t.n + 1)) * angular t) ^ 2

/-- The full determinant character and the two tables. The other two ranks
and the auxiliary principal series are fixed across the comparison. -/
structure FiberData where
  central : Tame → ℂ
  direct : TateTest → ℂ
  contragredient : TateTest → ℂ

def data (z : Quartic) : FiberData where
  central g := LinearMap.det ((first z).ρ g)
  direct := characterFactor z.val
  contragredient := characterFactor z.val⁻¹

end TruthMines.Results.TripleProductFiberObstruction
