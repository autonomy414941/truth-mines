module

public import TruthMines.Core.Probability.StatMech.ClusterExpansion.PartitionFunction
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Open-box elementary three-cube incompatibility graphs

The four side lengths count unit intervals, not periodic sites. A cube has
one omitted axis and three unit directions. Its omitted-axis position may
be on either boundary. A shared cell is an actual common boundary face
or edge, with its position and set of positive directions retained.
-/

@[expose] public section

namespace TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes

open Finset TruthMines.Core.Probability.StatMech

/-- Elementary coordinate three-cubes inside a closed rectangular lattice box. -/
abbrev OpenCube (box : Fin 4 → ℕ) :=
  Σ omit : Fin 4, (d : Fin 4) → Fin (box d + if d = omit then 1 else 0)

/-- Position and positive directions of a cubical cell (of any dimension). -/
abbrev OpenCell := (Fin 4 → ℕ) × Finset (Fin 4)

/-- A genuine k-cell in the boundary of a coordinate cube. -/
def boundaryCell {box : Fin 4 → ℕ} (k : ℕ) (c : OpenCube box)
    (f : OpenCell) : Prop :=
  f.2.card = k ∧ c.1 ∉ f.2 ∧
    ∀ d, if d = c.1 ∨ d ∈ f.2 then f.1 d = (c.2 d).val
      else f.1 d = (c.2 d).val ∨ f.1 d = (c.2 d).val + 1

/-- Incompatibility requires distinct cubes sharing an actual k-cell. -/
def cubeGraph (box : Fin 4 → ℕ) (k : ℕ) : SimpleGraph (OpenCube box) where
  Adj a b := a ≠ b ∧ ∃ f, boundaryCell k a f ∧ boundaryCell k b f
  symm := by
    rintro a b ⟨hne,f,ha,hb⟩
    exact ⟨hne.symm,f,hb,ha⟩
  loopless := by intro a h; exact h.1 rfl

/-- The actual face-sharing box in the phase-blind obstruction. -/
def plaquetteBox : Fin 4 → ℕ := fun _ => 2

/-- The actual long edge-sharing box in the phase-blind obstruction. -/
def linkBox : Fin 4 → ℕ := ![12,2,2,2]

theorem plaquetteBox_card : Fintype.card (OpenCube plaquetteBox) = 96 := by
  classical
  simp [OpenCube, Fintype.card_sigma, Fintype.card_pi, plaquetteBox,
    Fin.sum_univ_succ, Fin.prod_univ_succ] <;> decide

theorem linkBox_card : Fintype.card (OpenCube linkBox) = 536 := by
  classical
  simp [OpenCube, Fintype.card_sigma, Fintype.card_pi, linkBox,
    Fin.sum_univ_succ, Fin.prod_univ_succ] <;> decide

variable {P : Type*}

/-- The integer numerator of the constant negative-activity partition
function, with common denominator q to the number of vertices.
This is the expression independently evaluated by the exact certificate. -/
noncomputable def integerPartition (G : SimpleGraph P) (Λ : Finset P)
    (p q : ℤ) : ℤ := by
  classical
  exact ∑ I ∈ Λ.powerset with G.IsIndepSet (I : Set P),
    (-p)^I.card * q^(Λ.card-I.card)

theorem integerPartition_cast_eq (G : SimpleGraph P) (Λ : Finset P)
    (p q : ℤ) (hq : 0 < q) :
    (integerPartition G Λ p q : ℝ) =
      (q : ℝ)^Λ.card * polymerPartition G Λ (fun _ => -(p : ℝ)/(q : ℝ)) := by
  classical
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold integerPartition polymerPartition
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have hc : I.card ≤ Λ.card := card_le_card (mem_powerset.mp (mem_filter.mp hI).1)
  have hs : (q : ℝ)^Λ.card = (q : ℝ)^(Λ.card-I.card) * (q : ℝ)^I.card := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_neg, prod_const, hs, div_pow]
  field_simp

theorem polymerPartition_neg_of_integerPartition_neg (G : SimpleGraph P)
    (Λ : Finset P) (p q : ℤ) (hq : 0 < q)
    (h : integerPartition G Λ p q < 0) :
    polymerPartition G Λ (fun _ => -(p : ℝ)/(q : ℝ)) < 0 := by
  have he := integerPartition_cast_eq G Λ p q hq
  have hn : (integerPartition G Λ p q : ℝ) < 0 := by exact_mod_cast h
  rw [he] at hn
  exact neg_of_mul_neg_right hn (by positivity)

/-- The two finite expressions checked by the certificate, without any
axiomatized or assumed numerical sign. -/
noncomputable def plaquetteCubeNumerator : ℤ :=
  integerPartition (cubeGraph plaquetteBox 2) univ 117 2500

noncomputable def linkCubeNumerator : ℤ :=
  integerPartition (cubeGraph linkBox 1) univ 73 5000

end TruthMines.Results.YangMills4DMassGap.PhaseBlindCubes
