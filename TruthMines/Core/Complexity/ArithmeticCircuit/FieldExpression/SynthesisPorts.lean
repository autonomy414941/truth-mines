module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.MatrixAssembly
public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.ValueAssembly

/-!
# Inductive port invariants on actual source terms and ordered paths

The only marked input of a context is its hole occurrence. Its finite shape
records literal identity/elementary registers exactly where the smallest work
allowances need them. No condition is imposed on a supplied field value.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

open FirstOrder

variable {K V : Type*} [CommRing K] {m : ℕ} {D : CircuitDag K V m}

noncomputable def input (v : V) : MvPolynomial V K × MvPolynomial V K := (.X v,1)

noncomputable def valueForm (K : Type*) [CommRing K] (e : Term V) : Fin 2 → MvPolynomial V K :=
  asVec (e.realize input)

noncomputable def pathForm (K : Type*) [CommRing K] (p : Path V) (ij : Fin 2 × Fin 2) : MvPolynomial V K :=
  contextMatrix input p ij.1 ij.2

def valueTag (n : ℕ) (i : Fin 2) : Kind := if i=1 ∧ n=1 then .one else .general

abbrev VPack (D : CircuitDag K V m) (e : Term V) (w t : ℕ) :=
  Pack D (valueForm K e) (valueTag (occurrences e)) w t

structure CPack (D : CircuitDag K V m) (p : Path V) (w t : ℕ) where
  shape : Shape
  repr : shape.representative = min (sideCount p + 1) 3
  data : Pack D (pathForm K p) (fun ij => shape.tags ij.1 ij.2) w t

noncomputable def CPack.relax {p : Path V} {w t s u : ℕ} (P : CPack D p w t) (hw : w ≤ s) (ht : t ≤ u) :
    CPack D p s u := ⟨P.shape,P.repr,P.data.relax hw ht⟩

/-- The two source leaf ports are its input and the literal one, on the
unaltered input array and both at time zero. -/
theorem atom_pack (D : CircuitDag K V m) (v : V) : Nonempty (VPack D (.var v) 0 0) := by
  let r : Fin 2 → Reg D := ![Reg.atom D v, Reg.literal D true]
  refine ⟨⟨SimpleExt.ident D, r, ?_, ?_, ?_, le_rfl, le_max_left _ _⟩⟩
  · intro i; fin_cases i
    · rfl
    · exact Reg.literal_one_value D
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-- Expose an actual identity matrix of fixed zero and one wires, without
allocating a gate or changing the previous prefix. -/
theorem empty_pack (D : CircuitDag K V m) : Nonempty (CPack D [] 0 0) := by
  let r := fun ij : Fin 2 × Fin 2 => if ij.1=ij.2 then Reg.literal D true else Reg.literal D false
  refine ⟨⟨.identity, rfl, ⟨SimpleExt.ident D, r, ?_, ?_, ?_, le_rfl, le_max_left _ _⟩⟩⟩
  · rintro ⟨i,j⟩; by_cases h : i=j <;> simp [r, pathForm, contextMatrix, Matrix.one_apply, h] <;> first | exact Reg.literal_one_value D | exact Reg.literal_zero_value D
  · rintro ⟨i,j⟩; by_cases h : i=j <;> simp [r, Shape.tags, h] <;> rfl
  · rintro ⟨i,j⟩; by_cases h : i=j <;> simp [r,h] <;> exact Reg.literal_time D _

def binaryCharge (l r : ℕ) := if l=1 ∧ r=1 then 1 else 4

/-- Build the actual binary node after its two child blocks. In the two-atom
case exactly the physical folding result, not the coarse time/work estimate,
is used. -/
theorem node_pack (o : Op 2) {l r : Term V} {wl wr tl tr : ℕ}
    (L : VPack D l wl tl) (R : VPack L.ext.dag r wr tr) :
    Nonempty (VPack D (node o l r)
      (wl+wr+binaryCharge (occurrences l) (occurrences r))
      (max tl tr + min 2 (binaryCharge (occurrences l) (occurrences r)))) := by
  let a := (L.get 0).keep R.ext
  let b := (L.get 1).keep R.ext
  let c := R.get 0
  let d := R.get 1
  let U := max tl tr
  obtain ⟨P⟩ := realize_coordinates o a b c d U
    ((Reg.keep_time _ _).le.trans ((L.ready 0).trans (le_max_left _ _)))
    ((Reg.keep_time _ _).le.trans ((L.ready 1).trans (le_max_left _ _)))
    ((R.ready 0).trans (le_max_right _ _)) ((R.ready 1).trans (le_max_right _ _))
  let C := binaryCharge (occurrences l) (occurrences r)
  let k := fun j => (slots a b c d j).kind
  let W := ∑ i : Fin 2, (statistics k (coordinateExpr o i)).work
  have hw : W ≤ C := by
    by_cases e : occurrences l=1 ∧ occurrences r=1
    · have eqk : k = slots .general .one .general .one := by
        funext j
        change (slots a b c d j).kind = _
        rw [slots_map Reg.kind]
        simp [a,b,c,d,L.kind,R.kind,valueTag,e.1,e.2]
      simpa [W,C,binaryCharge,e,eqk] using two_atom_slots_cost o
    · simpa [W,C,binaryCharge,e] using coordinate_cost o k
  have ht : min (U+2) (U+W) ≤ U + min 2 C := by omega
  let Q := P.relax hw ht
  have hnode : occurrences (node o l r) ≠ 1 := by
    rw [node_occurrences]; have hl := occurrences_pos l; have hr := occurrences_pos r; omega
  have hv : asVec (homogeneous o ![(a.value,b.value),(c.value,d.value)]) = valueForm K (node o l r) := by
    have ab : (a.value,b.value) = l.realize (input (K:=K)) := by
      apply Prod.ext
      · exact (Reg.keep_value _ _).trans (L.value 0)
      · exact (Reg.keep_value _ _).trans (L.value 1)
    have cd : (c.value,d.value) = r.realize (input (K:=K)) := Prod.ext (R.value 0) (R.value 1)
    rw [ab,cd]; exact (congrArg asVec (realize_node o l r input)).symm
  let N := Q.relabel (l := valueTag (occurrences (node o l r))) (congrFun hv) (fun i => (by exact (ite_eq_right (fun h : i=1 ∧ occurrences (node o l r)=1 => hnode h.2)).symm))
  have H := L.withPrefix (R.withPrefix N)
  exact ⟨H.relax (by omega) (by dsimp [U]; omega)⟩

theorem elementary_map {α β : Type*} (h : α → β) (zero a b : α) (e : PathOp) (i j : Fin 2) :
    h (elementaryMatrix zero e (a,b) i j) = elementaryMatrix (h zero) e (h a,h b) i j := by
  cases e <;> fin_cases i <;> fin_cases j <;> rfl

theorem elementary_bound {a b z T : ℕ} (ha : a≤T) (hb : b≤T) (hz : z≤T)
    (e : PathOp) (i j : Fin 2) : elementaryMatrix z e (a,b) i j ≤ T := by
  cases e <;> fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact hz

/-- The elementary context reuses a leaf or a long sibling: all four outputs
already occur among its two port wires and the zero literal. -/
noncomputable def oneFrame (f : Frame V) {w t : ℕ} (S : VPack D f.side w t) :
    CPack D [f] w t := by
  let e := f.pathOp
  let a := S.get 0; let b := S.get 1
  let r := elementaryMatrix (Reg.literal S.ext.dag false) e (a,b)
  let s := if occurrences f.side = 1 then Shape.elementary e else Shape.general
  let out := fun ij : Fin 2 × Fin 2 => if occurrences f.side = 1 then r ij.1 ij.2 else (r ij.1 ij.2).unmark
  have hv : ∀ ij : Fin 2 × Fin 2, (out ij).value = pathForm K [f] ij := by
    rintro ⟨i,j⟩
    have eqv : (a.value,b.value) = f.side.realize (input (K:=K)) := Prod.ext (S.value 0) (S.value 1)
    simp only [pathForm,contextMatrix, one_mul, ← eqv, pathMatrix]
    change (if occurrences f.side = 1 then r i j else (r i j).unmark).value = elementaryMatrix 0 e (a.value,b.value) i j
    split <;>
      change (Reg.value (elementaryMatrix (Reg.literal S.ext.dag false) e (a,b) i j)) = _ <;>
      rw [elementary_map Reg.value (Reg.literal S.ext.dag false) a b e i j,Reg.literal_zero_value]
  have hk : ∀ ij : Fin 2 × Fin 2, (out ij).kind = s.tags ij.1 ij.2 := by
    rintro ⟨i,j⟩
    by_cases hz : occurrences f.side=1
    · have ha : a.kind=.general := by simpa [a,valueTag] using S.kind 0
      have hb : b.kind=.one := by simpa [b,valueTag,hz] using S.kind 1
      simp only [out,s,ite_eq_left hz,Shape.tags]
      change Reg.kind (elementaryMatrix (Reg.literal S.ext.dag false) e (a,b) i j) = _
      rw [elementary_map Reg.kind (Reg.literal S.ext.dag false) a b e i j,ha,hb]; rfl
    · simp [out,s,hz,Shape.tags,Reg.unmark]
  have htime : ∀ ij : Fin 2 × Fin 2, (out ij).time ≤ t := by
    rintro ⟨i,j⟩
    dsimp only [out]
    split <;> change Reg.time (elementaryMatrix (Reg.literal S.ext.dag false) e (a,b) i j) ≤ t <;>
      rw [elementary_map Reg.time (Reg.literal S.ext.dag false) a b e i j,Reg.literal_time] <;> exact elementary_bound (S.ready 0) (S.ready 1) (Nat.zero_le t) e i j
  have hrep : s.representative = min (sideCount [f]+1) 3 := by
    have hp := occurrences_pos f.side
    by_cases hz : occurrences f.side=1 <;>
      simp [s,hz,Shape.representative] <;> omega
  exact ⟨s,hrep,{S with get := out, value := hv, kind := hk, ready := htime}⟩

/-- In particular the five-leaf identity/identity case with a four-leaf
side uses literally the entire previous array, not just its gate bound. -/
@[simp] theorem oneFrame_ext (f : Frame V) {w t : ℕ} (S : VPack D f.side w t) :
    (oneFrame f S).data.ext = S.ext := rfl

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
