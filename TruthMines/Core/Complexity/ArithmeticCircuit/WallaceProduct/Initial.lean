module

public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Cell
public import TruthMines.Core.Complexity.ArithmeticCircuit.WallaceProduct.Partial

/-!
# Start the actual carry-save array from the two given words

An original partial product is one AND of two original input atoms.
All other coordinates share the same real zero wire. The array is
built in topological order, but each new bit is already ready at tick 1.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.WallaceProduct
open BinaryAddition Brent

variable {n m w t : ℕ} {D : ADag n m}

def total (rs : List (Row D w t)) (x y : BitVec n) : ℕ :=
  (rs.map (fun r => r.value x y)).sum

@[simp] theorem total_nil (x y : BitVec n) : total ([] : List (Row D w t)) x y=0 := rfl

@[simp] theorem total_cons (r : Row D w t) (rs : List (Row D w t)) (x y : BitVec n) :
    total (r::rs) x y=r.value x y+total rs x y := rfl

@[simp] theorem total_keep (rs : List (Row D w t)) (E : Builder D) (x y : BitVec n) :
    total (rs.map (fun a => a.keep E)) x y=total rs x y := by
  induction rs with
  | nil => rfl
  | cons a as ih => simpa using congrArg (a.value x y+·) ih

@[simp] theorem total_later {u : ℕ} (rs : List (Row D w t)) (h : t≤u) (x y : BitVec n) :
    total (rs.map (fun a => a.later h)) x y=total rs x y := by
  induction rs with
  | nil => rfl
  | cons a as ih => simpa using congrArg (a.value x y+·) ih

theorem total_ofFn {k : ℕ} (r : Fin k → Row D w t) (x y : BitVec n) :
    total (List.ofFn r) x y=∑ i : Fin k, (r i).value x y := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [List.ofFn_succ,total_cons,Fin.sum_univ_succ,ih]

private theorem partialSignal (D : ADag n m) (z : Signal D (zeroMeaning n) 1)
    (j : Fin n) (i : Fin (2*n)) :
    ∃ E : Expansion D 1 1, Nonempty (Signal E.dag (fun x y => partialRow x y j i) 1) := by
  by_cases h : j.val ≤ i.val ∧ i.val-j.val<n
  · let k : Fin n := ⟨i.val-j.val,h.2⟩
    obtain ⟨E,⟨v⟩⟩ := andGate (Signal.input D false k) (Signal.input D true j)
    refine ⟨E,⟨v.relabel ?_⟩⟩
    intro x y
    simp [partialRow,h,k]
  · let E := (Expansion.ident D).relax (w':=1) (by decide) (t':=1) (by decide)
    exact ⟨E,⟨z.relabel (by intro x y; simp [partialRow,h,zeroMeaning])⟩⟩

private structure BuildingRow (D : ADag n m) (j : Fin n) (k : ℕ) where
  ext : Expansion D k 1
  out (i : Fin (2*n)) (h : i.val<k) : Signal ext.dag (fun x y => partialRow x y j i) 1

private theorem produceRow (D : ADag n m) (z : Signal D (zeroMeaning n) 1) (j : Fin n)
    (k : ℕ) (hk : k≤2*n) : Nonempty (BuildingRow D j k) := by
  induction k with
  | zero =>
    exact ⟨⟨(Expansion.ident D).relax le_rfl (by decide),fun i h => False.elim (by omega)⟩⟩
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let a : Fin (2*n) := ⟨k,by omega⟩
    obtain ⟨F,⟨v⟩⟩ := partialSignal P.ext.dag (z.keep P.ext.toBuilder) j a
    let E := P.ext.follow F
    refine ⟨⟨E,?_⟩⟩
    intro i hi
    by_cases h : i.val<k
    · exact (P.out i h).keep F.toBuilder
    · have e : i=a := Fin.ext (by dsimp [a]; omega)
      subst i
      exact v

private structure InitialRows (D : ADag n m) (k : ℕ) where
  ext : Expansion D (2*n*k) 1
  out (j : Fin n) (h : j.val<k) (i : Fin (2*n)) :
    Signal ext.dag (fun x y => partialRow x y j i) 1

private theorem produceRows (D : ADag n m) (z : Signal D (zeroMeaning n) 1)
    (k : ℕ) (hk : k≤n) : Nonempty (InitialRows D k) := by
  induction k with
  | zero =>
    exact ⟨⟨(Expansion.ident D).relax (by simp) (by decide),fun j h => False.elim (by omega)⟩⟩
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega)
    let a : Fin n := ⟨k,by omega⟩
    obtain ⟨F⟩ := produceRow P.ext.dag (z.keep P.ext.toBuilder) a (2*n) le_rfl
    let E := (P.ext.follow F.ext).relax (w':=2*n*(k+1))
      (by rw [Nat.mul_add,Nat.mul_one]) (t':=1) le_rfl
    refine ⟨⟨E,?_⟩⟩
    intro j hj i
    by_cases h : j.val<k
    · exact (P.out j h i).keep F.ext.toBuilder
    · have e : j=a := Fin.ext (by dsimp [a]; omega)
      subst j
      exact F.out i i.isLt

/-- At most n padded rows and one shared zero are needed. At width
one, the zero row also provides the second input to the final adder. -/
theorem initial (n : ℕ) (hn : 0<n) :
    ∃ (E : Expansion (.nil : ADag n 0) (1+2*n*n) 1)
      (_z : Signal E.dag (zeroMeaning n) 1) (rs : List (Row E.dag (2*n) 1)),
      rs.length=max 2 n ∧ ∀ x y, total rs x y=x.toNat*y.toNat := by
  let atom := Signal.input (.nil : ADag n 0) false ⟨0,hn⟩
  obtain ⟨F,⟨v⟩⟩ := xorGate atom atom
  let z : Signal F.dag (zeroMeaning n) 1 := v.relabel (by intro x y; simp [zeroMeaning])
  obtain ⟨P⟩ := produceRows F.dag z n le_rfl
  let E := F.follow P.ext
  let g := z.keep P.ext.toBuilder
  let rows (j : Fin n) : Row P.ext.dag (2*n) 1 :=
    ⟨fun i x y => partialRow x y j i,fun i => P.out j j.isLt i⟩
  have numerical (x y : BitVec n) : total (List.ofFn rows) x y=x.toNat*y.toNat := by
    rw [total_ofFn]
    exact partials_weight x y
  have hlen : (List.ofFn rows).length=n := List.length_ofFn
  by_cases h : n=1
  · let pad : Row P.ext.dag (2*n) 1 := Row.zeros g
    have hk : (pad::List.ofFn rows).length=max 2 n := by
      change (List.ofFn rows).length+1=max 2 n
      omega
    have hsum (x y : BitVec n) : total (pad::List.ofFn rows) x y=x.toNat*y.toNat := by
      change pad.value x y+total (List.ofFn rows) x y=_
      rw [show pad.value x y=0 from Row.value_zeros g x y,zero_add,numerical]
    exact ⟨E,g,pad::List.ofFn rows,hk,hsum⟩
  · exact ⟨E,g,List.ofFn rows,hlen.trans (max_eq_right (show 2≤n by omega)).symm,numerical⟩

end TruthMines.Core.Complexity.DivisionFree.WallaceProduct
