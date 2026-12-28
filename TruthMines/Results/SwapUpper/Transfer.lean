module

public import TruthMines.Results.SwapCodes.Lower
public import TruthMines.Results.SwapUpper.Upper

/-!
# Flattening the two address ranges

Translate the construction to the protocol type of the swap-only
lower bound. It has zero ternary addresses. Its choice type is Unit.
One step maps to one step, including every notification and test.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Function

noncomputable section

variable {n q m : ℕ} {A S : Type} [DecidableEq A] (P : Protocol n q A S)
  (E : (A ⊕ Fin n) ≃ Fin m) (a : Input n q)

def observations (op : Op n q A S) : Option (Fin q) :=
  match op with
  | .done v => some v
  | _ => none

def translate : SwapCodes.Protocol n m 0 q (Fin q × S) Unit where
  initial := (fun _ => finTwoEquiv.symm false,Fin.elim0)
  start _ d := (d,P.start)
  output i s := observations (P.next i s.1 s.2)
  next i s _ :=
    match P.next i s.1 s.2 with
    | .swap x b f => .bit (E (.inl x)) (finTwoEquiv.symm b) fun r => (s.1,f (finTwoEquiv r))
    | .signal j b f => .bit (E (.inr j)) (finTwoEquiv.symm b) fun r => (s.1,f (finTwoEquiv r))
    | .done _ => .internal s

def vec (E : (A ⊕ Fin n) ≃ Fin m) (u : A → Bool) (v : Fin n → Bool) :=
  fun x => finTwoEquiv.symm ((Sum.elim u v) (E.symm x))

def reprState (E : (A ⊕ Fin n) ≃ Fin m) (a : Input n q)
    (c : State n A S) : SwapCodes.State n m 0 (Fin q × S) :=
  ⟨(vec E c.mem c.flags,Fin.elim0),fun i => (a i,c.pc i)⟩

theorem data_write (u : A → Bool) (v : Fin n → Bool) (x : A) (b : Bool) :
    update (vec E u v) (E (.inl x)) (finTwoEquiv.symm b) =
    vec E (update u x b) v := by
  funext y
  obtain ⟨j,rfl⟩ := E.surjective y
  cases j with
  | inl z => by_cases e : z = x <;> simp [vec,e]
  | inr z => simp [vec]

omit [DecidableEq A] in
theorem flag_write (u : A → Bool) (v : Fin n → Bool) (x : Fin n) (b : Bool) :
    update (vec E u v) (E (.inr x)) (finTwoEquiv.symm b) =
    vec E u (update v x b) := by
  funext y
  obtain ⟨j,rfl⟩ := E.surjective y
  cases j with
  | inl z => simp [vec]
  | inr z => by_cases e : z = x <;> simp [vec,e]

theorem priv (p : Fin n → S) (i : Fin n) (s : S) :
    update (fun j => (a j,p j)) i (a i,s) = fun j => (a j,update p i s j) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem cross (c : State n A S) (e : Fin n × Unit) :
    (translate P E).step (reprState E a c) e =
    reprState E a (P.step a c e.1) := by
  cases eq : P.next e.1 (a e.1) (c.pc e.1) with
  | swap x b f =>
    have hv : finTwoEquiv (vec E c.mem c.flags (E (.inl x))) = c.mem x := by simp [vec]
    simp [translate,Protocol.step,SwapCodes.Protocol.step,SwapCodes.Protocol.result,
      eq,observations,reprState,data_write,hv,priv]
  | signal j b f =>
    have hv : finTwoEquiv (vec E c.mem c.flags (E (.inr j))) = c.flags j := by simp [vec]
    simp [translate,Protocol.step,SwapCodes.Protocol.step,SwapCodes.Protocol.result,
      eq,observations,reprState,flag_write,hv,priv]
  | done =>
    simp [translate,Protocol.step,SwapCodes.Protocol.step,SwapCodes.Protocol.result,
      eq,observations,reprState]

theorem runs (w : List (Fin n × Unit)) :
    w.foldl (translate P E).step ((translate P E).first a) =
      reprState E a (P.run a (w.map Prod.fst)) := by
  have zero : (translate P E).first a = reprState E a
      ⟨fun _ => false,fun _ => false,fun _ => P.start⟩ := by
    have h : vec E (fun _ => false) (fun _ => false) = fun _ => finTwoEquiv.symm false := by
      funext y
      unfold vec
      cases E.symm y <;> rfl
    simp [translate,SwapCodes.Protocol.first,reprState,h]
  rw [zero,Protocol.run,List.foldl_map]
  exact List.foldl_hom _ (cross P E a)

theorem outputs (w : List (Fin n × Unit)) (i v) :
    (translate P E).result (w.foldl (translate P E).step ((translate P E).first a)) i = some v ↔
      P.Returns a (w.map Prod.fst) i v := by
  rw [runs]
  change observations (P.next i (a i) ((P.run a (w.map Prod.fst)).pc i)) = some v ↔ _
  unfold Protocol.Returns
  cases P.next i (a i) ((P.run a (w.map Prod.fst)).pc i) <;> simp [observations]

theorem unified (n q h : ℕ) (hq : q ≤ 2^h) :
    ∃ (m : ℕ) (S : Type) (M : SwapCodes.Protocol n m 0 q S Unit),
      m ≤ 25*n + 3*h + 1 ∧ M.Safe ∧ M.SoloTerminating := by
  obtain ⟨A,S,fa,da,P,sz,safe,solo⟩ := upper_proof n q h hq
  let E := Fintype.equivFin (A ⊕ Fin n)
  refine ⟨_,_,translate P E,by simpa using sz,?_,?_⟩
  · rintro a x ⟨w,rfl⟩ i v hi
    obtain ⟨⟨j,_,hj⟩,agree⟩ := safe a _ i v ((outputs P E a w i v).mp hi)
    refine ⟨⟨j,hj⟩,fun r z hr => agree [] r z ?_⟩
    rw [List.append_nil]
    exact (outputs P E a w r z).mp hr
  rintro a x ⟨w,rfl⟩ i
  obtain ⟨t,v,out⟩ := solo a (w.map Prod.fst) i
  refine ⟨List.replicate t (),v,?_⟩
  rw [SwapCodes.Protocol.solo,← List.foldl_append,outputs]
  simpa only [List.map_append,List.map_replicate] using out

end

end TruthMines.Results.SwapUpper
