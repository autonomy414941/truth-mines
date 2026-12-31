module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
Displaced cyclotomic Smith data, norm-compatible interpolation and
the simultaneous rank-four arithmetic presentation. The absolute
Galois cochain target uses the augmentation lattice at 5.
-/

@[expose] public section

namespace TruthMines.Results.HeckeRegulatorFamilies

noncomputable section

open scoped Padic
open Polynomial

variable {p : ℕ} [Fact p.Prime]

def ram (p j : ℕ) : ℕ :=
  if j = 0 then 1 else p ^ (j - 1) * (p - 1)

def layer (p j : ℕ) [Fact p.Prime] : Polynomial ℤ_[p] :=
  if j = 0 then X else
    ∑ i ∈ Finset.range p, (1 + X) ^ (i * p ^ (j - 1))

def countAbove (B : Finset ℕ) (j : ℕ) : ℕ := (B.filter (j < ·)).card

open Classical in
def capped (p : ℕ) [Fact p.Prime] (D : ℕ) (x : ℤ_[p]) : ℕ :=
  Nat.findGreatest (fun a => (p : ℤ_[p]) ^ a ∣ x) D

def predicted (p D : ℕ) [Fact p.Prime] (B : Finset ℕ) (Q : Polynomial ℤ_[p]) : ℕ :=
  ∑ j ∈ B,
    let d := D - countAbove B j
    if d = 0 then 0 else if j = 0 then capped p d (Q.eval 0)
    else min Q.natDegree (d * ram p j + ∑ b ∈ B.filter (· < j), ram p b)

def smithIdeal (p D : ℕ) [Fact p.Prime] (B : Finset ℕ) (Q : Polynomial ℤ_[p]) :
    Ideal (Polynomial ℤ_[p]) :=
  Ideal.span ({Q, ∏ j ∈ B, layer p j, (p : Polynomial ℤ_[p]) ^ D} : Set _)

/-- Lengths at all precisions determine the Smith factors, including
zero factors. The strict coefficient condition permits non-split Q. -/
def Claim.displaced : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : ℕ) (B : Finset ℕ) (Q : Polynomial ℤ_[p]),
    Q.Monic → 0 < Q.natDegree →
    (∀ b ∈ B, 0 < b → ∀ j < Q.natDegree,
      (p : ℤ_[p]) ^ ((Q.natDegree - j) / ram p b + 1) ∣ Q.coeff j) →
    Nat.card (Polynomial ℤ_[p] ⧸ smithIdeal p D B Q) = p ^ predicted p D B Q

section Translates

abbrev GroupRing (p h : ℕ) [Fact p.Prime] := AddMonoidAlgebra ℤ_[p] (ZMod (p ^ h))

def elt (p h : ℕ) [Fact p.Prime] (a : ZMod (p ^ h)) : GroupRing p h :=
  AddMonoidAlgebra.single a 1

def norm (p h : ℕ) [Fact p.Prime] : GroupRing p h :=
  ∑ a ∈ Finset.range (p ^ h), elt p h a

def shift (p h : ℕ) [Fact p.Prime] (y : ℤ_[p]) : GroupRing p h :=
  AddMonoidAlgebra.single (-1) (1+y) - 1

def dataAt {m : ℕ} (p h : ℕ) [Fact p.Prime] (y : Fin m → ℤ_[p])
    (F : ℕ → Polynomial ℤ_[p]) (U : Finset ℕ) (i : Fin m) : GroupRing p h :=
  ∑ a ∈ U, elt p h a * (F a).eval₂ (algebraMap ℤ_[p] (GroupRing p h)) (shift p h (y i))

def Occurs {m : ℕ} (p h D : ℕ) [Fact p.Prime] (y t : Fin m → ℤ_[p])
    (U : Finset ℕ) : Prop :=
  ∃ F : ℕ → Polynomial ℤ_[p],
    (∀ a ∈ U, (p : ℤ_[p]) ^ D ∣ (F a).eval 0) ∧
    ∀ i, dataAt p h y F U i = AddMonoidAlgebra.single 0 (t i) * norm p h

def RootsInDisc {m : ℕ} (p : ℕ) [Fact p.Prime] (y : Fin m → ℤ_[p]) : Prop :=
  Function.Injective y ∧ ∀ i, y i ≠ 0 ∧ (p : ℤ_[p]) ∣ y i

def threshold {m : ℕ} (p h D : ℕ) [Fact p.Prime] (y : Fin m → ℤ_[p]) : ℕ :=
  capped p (D-h) (∏ i, y i) +
  ((Finset.range (min h D)).filter
    (fun j => p ^ (h-j-1) * ((D-j)*(p-1)+1) ≤ m)).card

def Spans (p m : ℕ) (U : Finset ℕ) : Prop :=
  ∀ v : Fin m → ZMod p, ∃ w : ℕ → ZMod p,
    ∀ j : Fin m, v j = ∑ a ∈ U, w a * (a.choose j.val : ZMod p)

def Claim.allPositions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ h D m : ℕ, 0 < h → 0 < D → 0 < m →
    ∀ y t : Fin m → ℤ_[p], RootsInDisc p y →
    (Occurs p h D y t (Finset.range (p^h)) ↔
      ∃ g : Polynomial ℤ_[p], g.natDegree < m ∧ (∀ i, g.eval (y i) = t i) ∧
        (p : ℤ_[p]) ^ threshold p h D y ∣ g.eval 0)

def Claim.firstFailure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ h D m : ℕ, 0 < D → D ≤ h → 0 < m →
    ∀ y : Fin m → ℤ_[p], RootsInDisc p y →
    ∀ U : Finset ℕ, U ⊆ Finset.range (p^h) →
      ((∃ t : Fin m → ℤ_[p], Occurs p h D y t U ∧ ∀ i, IsUnit (t i)) ↔
        m < p ^ (h-D+1) ∧ Spans p m U)

def ExactCost {m : ℕ} (p h D : ℕ) [Fact p.Prime] (y : Fin m → ℤ_[p])
    (U : Finset ℕ) (a : ℕ) : Prop :=
  (∀ t, Occurs p h D y t U → ∀ i, (p : ℤ_[p]) ^ a ∣ t i) ∧
  (∃ t, Occurs p h D y t U ∧ ∀ i, ¬ (p : ℤ_[p]) ^ (a+1) ∣ t i)

def Claim.oneSystem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ h D m : ℕ, 0 < D → D ≤ h → 0 < m →
    ∀ y : Fin m → ℤ_[p], RootsInDisc p y →
      ExactCost p h D y {0} (h*(m-1))

def Claim.shortLists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ h D m k : ℕ, 0 < D → D ≤ h →
    0 < m → m < p → 0 < k → k ≤ p^h →
    ∀ y : Fin m → ℤ_[p], RootsInDisc p y →
    let a := h*((m-1)/k)
    (∀ U : Finset ℕ, U ⊆ Finset.range (p^h) → U.card = k →
      ∀ t, Occurs p h D y t U → ∀ i, (p : ℤ_[p]) ^ a ∣ t i) ∧
    (∃ U : Finset ℕ, U ⊆ Finset.range (p^h) ∧ U.card = k ∧ ExactCost p h D y U a)

end Translates

/-! ### The uniform column on actual Galois cohomology -/

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev A := AlgebraicClosure ℚ
abbrev O := integralClosure ℤ A
abbrev Gal := A ≃ₐ[ℚ] A
abbrev K (i : A) := IntermediateField.adjoin ℚ ({i} : Set A)
abbrev GK (i : A) := (K i).fixingSubgroup
abbrev Character (i : A) := GK i →* ℤ_[5]ˣ
abbrev Roots := Fin 5 → A
abbrev RingAt (h : ℕ) := GroupRing 5 h
abbrev Vec (h : ℕ) := Fin 5 → RingAt h
abbrev Cochains (i : A) (h : ℕ) := GK i → Vec h

def ListsRoots (r : Roots) : Prop :=
  Function.Injective r ∧
    ∀ x : A, x ^ 5 - 2*x ^ 3 - x ^ 2 + 1 = 0 ↔ ∃ j, r j = x

open Classical in
def idx (r : Roots) (x : A) : Fin 5 :=
  if h : ∃ j, r j = x then Classical.choose h else 0

def chi (g : Gal) : ℤ_[5] := (cyclotomicCharacter A 5 g.toRingEquiv).val

def Inertia (P : Ideal O) (g : Gal) : Prop :=
  ∀ x : O, ∃ z : O, z ∈ P ∧ z.val = g x.val - x.val

variable {i : A} {h : ℕ}

def Suitable (r : Roots) (ψ : Character i) : Prop :=
  Continuous ψ ∧ (∀ g, (5 : ℤ_[5]) ∣ (ψ g).val - 1) ∧
  (∀ P : Ideal O, P.IsPrime → (5 : O) ∉ P →
    ∀ g : GK i, Inertia P g.val → ψ g = 1) ∧
  ∀ (π : Equiv.Perm (Fin 5)) (u v : ℤ_[5]ˣ), (5 : ℤ_[5]) ∣ v.val - 1 →
    ∃ g : GK i, (∀ j, g.val (r j) = r (π j)) ∧ chi g.val = u.val ∧ ψ g = v

def LayerMap (ψ : Character i) (h : ℕ) (α : GK i → ZMod (5^h)) : Prop :=
  ∀ g, (5 : ℤ_[5]) ^ (h+1) ∣ (ψ g).val - 6 ^ (α g).val

def act (r : Roots) (ψ : Character i) (n b : ℕ) (α : GK i → ZMod (5^h))
    (g : GK i) (x : Vec h) : Vec h :=
  fun j => AddMonoidAlgebra.single (-(α g)) ((ψ g).val ^ b * chi g.val ^ n) *
    x (idx r (g.val.symm (r j)))

def TraceZero (x : Vec h) : Prop := (∑ j, x j) = 0

def Cocycle (r : Roots) (ψ : Character i) (n b : ℕ) (α : GK i → ZMod (5^h))
    (c : Cochains i h) : Prop :=
  (∀ j a, Continuous (fun g => (c g j).coeff a)) ∧ (∀ g, TraceZero (c g)) ∧
  (∀ g k : GK i, c (g*k) = c g + act r ψ n b α g (c k)) ∧
  ∀ P : Ideal O, P.IsPrime → (5*13*347 : O) ∉ P →
    ∀ g : GK i, Inertia P g.val → c g = 0

def Boundary (r : Roots) (ψ : Character i) (n b : ℕ) (α : GK i → ZMod (5^h))
    (c : Cochains i h) : Prop :=
  ∃ x : Vec h, TraceZero x ∧ ∀ g, c g = act r ψ n b α g x - x

def combination (c : Fin 5 → Cochains i h) (w : Vec h) : Cochains i h :=
  fun g j => ∑ a, w a * c a g j

def column (h b : ℕ) : Vec h :=
  fun a => if a = 0 then 5 else if a = 1 then shift 5 h (6^b-1) else 0

def Presents (r : Roots) (ψ : Character i) (n b : ℕ) (α : GK i → ZMod (5^h))
    (c : Fin 5 → Cochains i h) : Prop :=
  (∀ a, Cocycle r ψ n b α (c a)) ∧
  (∀ z, Cocycle r ψ n b α z → ∃ w, Boundary r ψ n b α (z - combination c w)) ∧
  (∀ w, Boundary r ψ n b α (combination c w) ↔
    ∃ x : RingAt h, ∀ j, w j = x * column h b j)

def Expands (f : ℕ → ℤ_[5]) (b : ℕ) (x : RingAt h) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ a ≥ N, (5 : RingAt h) ^ k ∣
    x - ∑ j ∈ Finset.range a, AddMonoidAlgebra.single 0 (f j) * shift 5 h (6^b-1) ^ j

def Simultaneous (r : Roots) (ψ : Character i) (n : ℕ) : Prop :=
  ∃ f : Fin 5 → GK i → Fin 5 → ℕ → ℤ_[5],
    (∀ a j k, Continuous (fun g => f a g j k)) ∧
    ∀ h b : ℕ, ∀ α : GK i → ZMod (5^h), LayerMap ψ h α →
      ∃ c : Fin 5 → Cochains i h, Presents r ψ n b α c ∧
        ∀ a g j, Expands (f a g j) b (c a g j)

/-- Includes existence, generation and the full module of relations.
The same five power-series cochains are used at every layer and power. -/
def Claim.quinticColumn : Prop :=
  ∀ i : A, i ^ 2 = -1 → ∀ r : Roots, ListsRoots r →
    (∃ ψ : Character i, Suitable r ψ) ∧
    ∀ ψ : Character i, Suitable r ψ →
      (∀ h : ℕ, ∃ α, LayerMap ψ h α) ∧
      ∀ n : ℕ, 2 ≤ n → 4 ∣ n → Simultaneous r ψ n

end

end TruthMines.Results.HeckeRegulatorFamilies
