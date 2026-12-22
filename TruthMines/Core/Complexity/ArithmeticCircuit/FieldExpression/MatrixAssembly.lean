module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Stencils
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Packing

/-!
# Realizing the four projective coefficients with the stated gate bounds

All four entries are appended on the same actual arithmetic circuit. Earlier
matrix/sibling registers are lifted along the extensions, never recomputed.
The 0, 8, 12, and 28 bounds refer to the physically added gates after
closed compilation-time folding of literal coefficients.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

private theorem map_six {α β : Type*} (h : α → β) (a b c d f g : α) (i : ℕ) :
    h (six a b c d f g i) = six (h a) (h b) (h c) (h d) (h f) (h g) i := by
  match i with | 0 | 1 | 2 | 3 | 4 | _+5 => rfl

private def Witness.later {f : MvPolynomial V K} {k : Kind} {w t u : ℕ}
    (P : Witness D f k w t) (ht : t ≤ u) : Witness D f k w u :=
  { P with ready := P.ready.trans ht, span := P.span.trans (max_le_max_left _ ht) }

/-- The cost table and the algebra identity hold of the same compiled entry. -/
theorem realize_entry (o : PathOp) (a b c d f g : Reg D) (u v : ℕ)
    (ha : a.time ≤ u) (hb : b.time ≤ u) (hc : c.time ≤ u) (hd : d.time ≤ u)
    (hf : f.time ≤ v) (hg : g.time ≤ v) :
    let ks := six a.kind b.kind c.kind d.kind f.kind g.kind
    Nonempty (Witness D (entryOver (·+·) (·*·) o a.value b.value c.value d.value f.value g.value)
      (statistics ks (entryExpr o)).kind (statistics ks (entryExpr o)).work
      (min (max (u+4) (v+2)) (max u v + (statistics ks (entryExpr o)).work))) := by
  let env := six a b c d f g
  let vals := six a.value b.value c.value d.value f.value g.value
  let ks := six a.kind b.kind c.kind d.kind f.kind g.kind
  let ts := six a.time b.time c.time d.time f.time g.time
  obtain ⟨n, h⟩ := supported_entry K o
  obtain ⟨P⟩ := realize_template h vals ks ts D env
    (map_six Reg.value a b c d f g) (map_six Reg.kind a b c d f g)
    (fun i => (map_six Reg.time a b c d f g i).le)
  have hval : MvPolynomial.bind₁ vals (entryPoly K o) =
      entryOver (·+·) (·*·) o a.value b.value c.value d.value f.value g.value := bind_entry o vals
  rw [hval] at P
  have tb : ∀ j, ts j ≤ max u v := by
    intro i
    match i with
    | 0 => exact ha.trans (le_max_left _ _)
    | 1 => exact hb.trans (le_max_left _ _)
    | 2 => exact hc.trans (le_max_left _ _)
    | 3 => exact hd.trans (le_max_left _ _)
    | 4 => exact hf.trans (le_max_right _ _)
    | _+5 => exact hg.trans (le_max_right _ _)
  exact ⟨P.later (le_min ((folded_le h ks ts).trans (deadline_entry o _ _ _ _ _ _ u v ha hb hc hd hf hg))
    (folded_work h ks ts _ tb))⟩

noncomputable def regMatrix (A : Matrix (Fin 2) (Fin 2) (Reg D)) : Matrix (Fin 2) (Fin 2) (MvPolynomial V K) :=
  fun i j => (A i j).value

private abbrev fourEquiv := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)

/-- The full matrix is computed with the actual limited work advertised in the
strong induction, using four early ticks for contexts and two late ticks for
the sibling. The returned matrix can be conservatively tagged generic. -/
theorem realize_four (o : PathOp) (A I : Matrix (Fin 2) (Fin 2) (Reg D)) (f g : Reg D)
    (sA sI : Shape) (atom : Bool) (u v : ℕ)
    (ha : ∀ i j, (A i j).kind = sA.tags i j) (hi : ∀ i j, (I i j).kind = sI.tags i j)
    (hf : f.kind = .general) (hg : g.kind = if atom then .one else .general)
    (hA : ∀ i j, (A i j).time ≤ u) (hI : ∀ i j, (I i j).time ≤ u)
    (hF : f.time ≤ v) (hG : g.time ≤ v) :
    Nonempty (Pack D (fun ij : Fin 2 × Fin 2 =>
      (regMatrix A * pathMatrix o (f.value,g.value) * regMatrix I) ij.1 ij.2)
      (fun _ => .general) (fourCost o sA sI atom)
      (min (max (u+4) (v+2)) (max u v + fourCost o sA sI atom))) := by
  let F := fun n : Fin 4 => let ij := fourEquiv.symm n
    lateEntry o (regMatrix A) (regMatrix I) (f.value,g.value) ij.1 ij.2
  let ks := fun n : Fin 4 => let ij := fourEquiv.symm n
    (statistics (six (sA.tags ij.1 0) (sA.tags ij.1 1)
      (sI.tags 0 ij.2) (sI.tags 1 ij.2) .general (if atom then .one else .general)) (entryExpr o)).kind
  let cost := fun n : Fin 4 => let ij := fourEquiv.symm n
    entryCost o sA sI atom ij.1 ij.2
  let T := min (max (u+4) (v+2)) (max u v + fourCost o sA sI atom)
  obtain ⟨P⟩ := pack_fin 4 D F ks cost T (by
    intro E n
    let i := (fourEquiv.symm n).1; let j := (fourEquiv.symm n).2
    obtain ⟨aux⟩ := realize_entry o ((A i 0).keep E) ((A i 1).keep E)
      ((I 0 j).keep E) ((I 1 j).keep E) (f.keep E) (g.keep E) u v
      ((Reg.keep_time _ _).le.trans (hA i 0)) ((Reg.keep_time _ _).le.trans (hA i 1))
      ((Reg.keep_time _ _).le.trans (hI 0 j)) ((Reg.keep_time _ _).le.trans (hI 1 j))
      ((Reg.keep_time _ _).le.trans hF) ((Reg.keep_time _ _).le.trans hG)
    have hlocal : (statistics (six ((A i 0).keep E).kind ((A i 1).keep E).kind
        ((I 0 j).keep E).kind ((I 1 j).keep E).kind (f.keep E).kind (g.keep E).kind)
        (entryExpr o)).work ≤ fourCost o sA sI atom := by
      simpa [entryCost, ha, hi, hf, hg] using entryCost_le_sum o sA sI atom i j
    have L := aux.later (u := T) (min_le_min_left _ (Nat.add_le_add_left hlocal (max u v)))
    exact ⟨by simpa [F, ks, cost, i, j, entryCost, lateEntry, regMatrix, ha, hi, hf, hg] using L⟩)
  have hp : (∑ n : Fin 4, cost n) ≤ fourCost o sA sI atom := by
    rw [Fin.sum_univ_four]
    change entryCost o sA sI atom 0 0 + entryCost o sA sI atom 0 1 +
      entryCost o sA sI atom 1 0 + entryCost o sA sI atom 1 1 ≤ _
    exact le_rfl
  have H := ((P.unmark.index fourEquiv).relax hp le_rfl)
  exact ⟨by simpa [F, T, Function.comp_def, lateEntry_eq] using H⟩

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
