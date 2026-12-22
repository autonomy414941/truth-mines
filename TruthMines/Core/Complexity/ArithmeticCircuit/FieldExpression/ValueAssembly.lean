module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Stencils
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Packing

/-!
# Compiling the two homogeneous value coordinates

Both coordinate outputs of a binary source operation and both rows of a
matrix/vector application are allocated on the same gate array. Constants are
folded before charging a gate, including the exact one-gate two-atom base case.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

/-- The operation count of any compiled stencil is at most its ordinary binary
tree count; the compiler may fold neutral literals instead of emitting gates. -/
theorem work_le_tree {e : Expr} {n : ℕ} {f : MvPolynomial ℕ K}
    (H : Expression K e n f) (ks : ℕ → Kind) : (statistics ks e).work ≤ n-1 := by
  induction H with
  | atom i => exact le_rfl
  | add a b ha hb | mul a b ha hb =>
    have hl := a.leaves_pos
    have hr := b.leaves_pos
    simp only [statistics, Statistics.join]
    unfold price
    split <;> omega

/-- Independent local templates can start on any prefix and are charged for
every allocated gate. This is used for both two-coordinate operations. -/
theorem pack_stencils (N : ℕ) (e : Fin N → Expr) (n : Fin N → ℕ)
    (p : Fin N → MvPolynomial ℕ K) (tree : ∀ i, Expression K (e i) (n i) (p i))
    (r : Fin N → ℕ → Reg D) (T : ℕ)
    (ht : ∀ i, foldedDeadline (fun j => (r i j).kind) (fun j => (r i j).time) (e i) ≤ T) :
    Nonempty (Pack D (fun i => MvPolynomial.bind₁ (fun j => (r i j).value) (p i))
      (fun i => (statistics (fun j => (r i j).kind) (e i)).kind)
      (∑ i, (statistics (fun j => (r i j).kind) (e i)).work) T) := by
  apply pack_fin
  intro E i
  obtain ⟨P⟩ := realize_template (tree i) (fun j => (r i j).value) (fun j => (r i j).kind)
    (fun j => (r i j).time) E.dag (fun j => (r i j).keep E)
    (fun _ => Reg.keep_value _ _) (fun _ => rfl) (fun _ => (Reg.keep_time _ _).le)
  exact ⟨{P with ready := P.ready.trans (ht i), span := P.span.trans (max_le_max_left _ (ht i))}⟩

local instance : Add Expr := ⟨.add⟩
local instance : Mul Expr := ⟨.mul⟩

def coordinateExpr (o : Op 2) (i : Fin 2) : Expr :=
  let r := homogeneous o ![(Lean.Grind.CommRing.Expr.var 0, Lean.Grind.CommRing.Expr.var 1),(Lean.Grind.CommRing.Expr.var 2,Lean.Grind.CommRing.Expr.var 3)]
  ![r.1,r.2] i

noncomputable def coordinatePoly (K : Type*) [CommRing K] (o : Op 2) (i : Fin 2) :
    MvPolynomial ℕ K :=
  let r := homogeneous o ![(MvPolynomial.X 0, MvPolynomial.X 1),(MvPolynomial.X 2, MvPolynomial.X 3)]
  ![r.1,r.2] i

def coordinateLeaves (o : Op 2) (i : Fin 2) : ℕ :=
  match o with
  | .plus => if i=0 then 4 else 2
  | _ => 2

theorem supported_coordinate (K : Type*) [CommRing K] (o : Op 2) (i : Fin 2) :
    Expression K (coordinateExpr o i) (coordinateLeaves o i) (coordinatePoly K o i) := by
  let f := Expression.atom (K := K) 0; let g := Expression.atom (K := K) 1
  let h := Expression.atom (K := K) 2; let j := Expression.atom (K := K) 3
  cases o <;> fin_cases i
  · exact (f.mul j).add (h.mul g)
  · exact g.mul j
  · exact f.mul h
  · exact g.mul j
  · exact f.mul j
  · exact g.mul h

theorem bind_coordinate (o : Op 2) (i : Fin 2) (v : ℕ → MvPolynomial V K) :
    MvPolynomial.bind₁ v (coordinatePoly K o i) =
      asVec (homogeneous o ![(v 0,v 1),(v 2,v 3)]) i := by
  cases o <;> fin_cases i <;> simp [coordinatePoly, homogeneous, asVec]

theorem coordinate_cost (o : Op 2) (ks : ℕ → Kind) :
    (∑ i : Fin 2, (statistics ks (coordinateExpr o i)).work) ≤ 4 := by
  rw [Fin.sum_univ_two]
  have ha := work_le_tree (supported_coordinate ℤ o 0) ks
  have hb := work_le_tree (supported_coordinate ℤ o 1) ks
  cases o <;> simp [coordinateLeaves] at ha hb <;> omega

theorem coordinate_clock (o : Op 2) (i : Fin 2) (ts : ℕ → ℕ) (U : ℕ) (h : ∀ j, ts j ≤ U) :
    deadline ts (coordinateExpr o i) ≤ U+2 := by
  have h₀ := h 0; have h₁ := h 1; have h₂ := h 2; have h₃ := h 3
  cases o <;> fin_cases i <;> change _ ≤ U+2 <;>
    simp [coordinateExpr, homogeneous, deadline] <;> omega

/-- Congruent interpretations do not change a single register. -/
def Pack.relabel {O : Type*} {f g : O → MvPolynomial V K} {k l : O → Kind} {w t : ℕ}
    (P : Pack D f k w t) (hv : ∀ i, f i = g i) (hk : ∀ i, k i = l i) :
    Pack D g l w t :=
  { P with value := fun i => (P.value i).trans (hv i), kind := fun i => (P.kind i).trans (hk i) }

/-- Only the four source coordinate slots are read; all unused indices use
the denominator wire, so no free input or scalar is introduced. -/
def slots {α : Type*} (a b c d : α) : ℕ → α
  | 0 => a | 1 => b | 2 => c | _+3 => d

private theorem slots_bound {a b c d U : ℕ} (ha : a ≤ U) (hb : b ≤ U)
    (hc : c ≤ U) (hd : d ≤ U) (j : ℕ) : slots a b c d j ≤ U := by
  match j with | 0 => exact ha | 1 => exact hb | 2 => exact hc | _+3 => exact hd

theorem slots_map {α β : Type*} (h : α → β) (a b c d : α) (i : ℕ) :
    h (slots a b c d i) = slots (h a) (h b) (h c) (h d) i := by
  match i with | 0 | 1 | 2 | _+3 => rfl

private theorem entry_le_pair_sum (c : Fin 2 → ℕ) (i : Fin 2) : c i ≤ ∑ j, c j := by
  rw [Fin.sum_univ_two]
  have h : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases h with rfl | rfl <;> omega

/-- Both output values use the same physical array, with at most four
arithmetic gates and two new time levels. The exact-work/cheap-clock
alternative is used when the leaves have denominator one. -/
theorem realize_coordinates (o : Op 2) (a b c d : Reg D) (U : ℕ)
    (ha : a.time ≤ U) (hb : b.time ≤ U) (hc : c.time ≤ U) (hd : d.time ≤ U) :
    let r := slots a b c d
    let W := ∑ i : Fin 2, (statistics (fun j => (r j).kind) (coordinateExpr o i)).work
    Nonempty (Pack D (asVec (homogeneous o ![(a.value,b.value),(c.value,d.value)]))
      (fun _ => .general) W (min (U+2) (U+W))) := by
  let r := slots a b c d
  let k := fun j => (r j).kind
  let t := fun j => (r j).time
  let C := fun i => (statistics k (coordinateExpr o i)).work
  let W := ∑ i : Fin 2, C i
  have hT : ∀ j, t j ≤ U := by
    intro j
    rw [show t j = slots a.time b.time c.time d.time j from slots_map Reg.time a b c d j]
    exact slots_bound ha hb hc hd j
  obtain ⟨P⟩ := pack_stencils 2 (coordinateExpr o) (coordinateLeaves o) (coordinatePoly K o)
    (supported_coordinate K o) (fun _ => r) (min (U+2) (U+W)) (by
      intro i
      exact le_min ((folded_le (supported_coordinate K o i) k t).trans (coordinate_clock o i t U hT))
        ((folded_work (supported_coordinate K o i) k t U hT).trans
          (Nat.add_le_add_left (entry_le_pair_sum C i) U)))
  exact ⟨P.unmark.relabel (fun i => bind_coordinate o i (fun j => (r j).value)) (fun _ => rfl)⟩

/-- Specialize the actual work expression when both numerator wires are atoms
and both denominator wires are the literal one. -/
theorem two_atom_slots_cost (o : Op 2) :
    (∑ i : Fin 2, (statistics (slots .general .one .general .one) (coordinateExpr o i)).work) ≤ 1 := by
  rw [Fin.sum_univ_two]; cases o <;> decide

def dotExpr : Expr := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))

noncomputable def dotPoly (K : Type*) [CommRing K] : MvPolynomial ℕ K :=
  .X 0 * .X 2 + .X 1 * .X 3

theorem supported_dot (K : Type*) [CommRing K] : Expression K dotExpr 4 (dotPoly K) :=
  ((Expression.atom 0).mul (.atom 2)).add ((Expression.atom 1).mul (.atom 3))

/-- Apply an already computed matrix to the two actual coordinate registers.
The six new gates and two late ticks are uniform in the field and the given
prefix. -/
theorem realize_mulVec (A : Matrix (Fin 2) (Fin 2) (Reg D)) (x : Fin 2 → Reg D) (U : ℕ)
    (hA : ∀ i j, (A i j).time ≤ U) (hx : ∀ i, (x i).time ≤ U) :
    Nonempty (Pack D (Matrix.mulVec (fun i j => (A i j).value) (fun i => (x i).value))
      (fun _ => .general) 6 (U+2)) := by
  let r := fun i => slots (A i 0) (A i 1) (x 0) (x 1)
  obtain ⟨P⟩ := pack_stencils 2 (fun _ => dotExpr) (fun _ => 4) (fun _ => dotPoly K)
    (fun _ => supported_dot K) r (U+2) (by
      intro i
      apply (folded_le (supported_dot K) _ _).trans
      change max (max (A i 0).time (x 0).time + 1) (max (A i 1).time (x 1).time + 1) + 1 ≤ U + 2
      have h0 := hA i 0; have h1 := hA i 1; have h2 := hx 0; have h3 := hx 1
      omega)
  have hw : (∑ i : Fin 2, (statistics (fun j => (r i j).kind) dotExpr).work) ≤ 6 := by
    rw [Fin.sum_univ_two]
    have h0 := work_le_tree (supported_dot ℤ) (fun j => (r 0 j).kind)
    have h1 := work_le_tree (supported_dot ℤ) (fun j => (r 1 j).kind)
    omega
  refine ⟨(P.unmark.relax hw le_rfl).relabel (fun i => ?_) (fun _ => rfl)⟩
  simp [dotPoly, Matrix.mulVec, dotProduct, Fin.sum_univ_two, r, slots]

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
