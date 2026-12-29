module

public import TruthMines.Results.CoveringCodeBounds.OrthogonalArray

/-!
# Normalizing a hypothetical pair of orthogonal Latin squares of order six

The positions of each Latin symbol form a permutation from rows to columns.
Permutations in one square have disjoint graphs, while permutations from
different squares meet exactly once. Make the first permutation of the
second square the identity and label symbols by their position in row zero.
The first permutation of the first square now fixes only zero. Up to
simultaneous relabeling it has one of two cycle types on the other points.
-/

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.OrderSix

abbrev X := Fin 6
abbrev Family := X → X → X

structure Pair (U V : Family) : Prop where
  left : ∀ i, Function.Injective (U i)
  right : ∀ i, Function.Injective (V i)
  sepLeft : ∀ i j r, U i r = U j r → i = j
  sepRight : ∀ i j r, V i r = V j r → i = j
  cross : ∀ i j, ∃! r, U i r = V j r

private theorem from_array (H : HasOA 4 6) : ∃ U V, Pair U V := by
  obtain ⟨F,hF⟩ := H
  let index (i j : Fin 4) (ne : i ≠ j) :=
    Equiv.ofBijective (fun w => (F i w,F j w)) (hF i j ne)
  let c (k : Fin 4) (hk : 0 ≠ k) (s r : X) := (index 0 k hk).symm (r,s)
  let T (k : Fin 4) (hk : 0 ≠ k) (s r : X) := F 1 (c k hk s r)
  have spec (k) (hk) (s r) : F 0 (c k hk s r) = r ∧ F k (c k hk s r) = s :=
    Prod.mk.inj ((index 0 k hk).apply_symm_apply (r,s))
  have unique (k) (hk) (s r) (w) (h : F 0 w = r) (e : F k w = s) : c k hk s r = w :=
    (hF 0 k hk).injective (Prod.ext ((spec k hk s r).1.trans h.symm)
      ((spec k hk s r).2.trans e.symm))
  have inj (k) (hk) (ne : (1 : Fin 4) ≠ k) (s) : Function.Injective (T k hk s) := by
    intro r r' h
    have e : c k hk s r = c k hk s r' := (hF 1 k ne).injective
      (Prod.ext h ((spec k hk s r).2.trans (spec k hk s r').2.symm))
    exact (spec k hk s r).1.symm.trans ((congrArg (F 0) e).trans (spec k hk s r').1)
  have sep (k) (hk) (s t r) (h : T k hk s r = T k hk t r) : s = t := by
    have e : c k hk s r = c k hk t r := (hF 0 1 (by decide)).injective
      (Prod.ext ((spec k hk s r).1.trans (spec k hk t r).1.symm) h)
    exact (spec k hk s r).2.symm.trans ((congrArg (F k) e).trans (spec k hk t r).2)
  refine ⟨T 2 (by decide),T 3 (by decide), inj _ (by decide) (by decide),inj _ (by decide) (by decide),
    sep _ (by decide),sep _ (by decide),?_⟩
  intro i j
  obtain ⟨w,hw⟩ := (hF 2 3 (by decide)).surjective (i,j)
  obtain ⟨hi,hj⟩ := Prod.mk.inj hw
  refine ⟨F 0 w, ?_, ?_⟩
  · exact congrArg (F 1) ((unique 2 (by decide) i _ w rfl hi).trans
      (unique 3 (by decide) j _ w rfl hj).symm)
  · intro r hr
    have u := spec 2 (by decide) i r
    have v := spec 3 (by decide) j r
    have e : c 2 (by decide) i r = c 3 (by decide) j r :=
      (hF 0 1 (by decide)).injective (Prod.ext (u.1.trans v.1.symm) hr)
    have ew : c 2 (by decide) i r = w := (hF 2 3 (by decide)).injective
      (Prod.ext (u.2.trans hi.symm) ((congrArg (F 3) e).trans (v.2.trans hj.symm)))
    exact u.1.symm.trans (congrArg (F 0) ew)

private def relabel (U : Family) (s r c : Equiv.Perm X) : Family :=
  fun i x => c.symm (U (s i) (r x))

private theorem Pair.relabelled {U V} (H : Pair U V) (s t r c : Equiv.Perm X) :
    Pair (relabel U s r c) (relabel V t r c) where
  left i := c.symm.injective.comp ((H.left _).comp r.injective)
  right i := c.symm.injective.comp ((H.right _).comp r.injective)
  sepLeft _ _ _ h := s.injective (H.sepLeft _ _ _ (c.symm.injective h))
  sepRight _ _ _ h := t.injective (H.sepRight _ _ _ (c.symm.injective h))
  cross i j := by
    obtain ⟨x,hx,hu⟩ := H.cross (s i) (t j)
    exact ⟨r.symm x, by simp [relabel,hx], fun y hy =>
      r.eq_symm_apply.mpr (hu _ (c.symm.injective hy))⟩

def vec (a b c d e : X) (x : X) : X :=
  match x.val with
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => e

def splitCycles := vec 2 3 1 5 4
def fiveCycle := vec 2 3 4 5 1

set_option maxHeartbeats 8000000 in
private theorem cycles : ∀ a b c d e : X,
    a ≠ 1 → b ≠ 2 → c ≠ 3 → d ≠ 4 → e ≠ 5 →
    [0,a,b,c,d,e].Nodup →
    let p := vec a b c d e
    ∃ i : X, i ≠ 0 ∧ ∃ j : X, p i = j ∧ ∃ k : X, p j = k ∧ k ≠ i ∧
      ∃ l m : X, [0,i,j,k,l,m].Nodup ∧
        ((∀ x, p (vec i j k l m x) = vec i j k l m (splitCycles x)) ∨
         (∀ x, p (vec i j k l m x) = vec i j k l m (fiveCycle x))) := by decide +kernel

private theorem conjugate (p : X → X) (hp : Function.Injective p)
    (hz : p 0 = 0) (hf : ∀ x, p x = x → x = 0) :
    ∃ e : Equiv.Perm X, e 0 = 0 ∧
      ((∀ x, p (e x) = e (splitCycles x)) ∨ (∀ x, p (e x) = e (fiveCycle x))) := by
  have hn := List.Nodup.map hp (show ([0,1,2,3,4,5] : List X).Nodup by decide)
  simp only [List.map_cons, List.map_nil, hz] at hn
  have ne (x) (h : x ≠ 0) : p x ≠ x := fun e => h (hf x e)
  have h := cycles _ _ _ _ _ (ne 1 (by decide)) (ne 2 (by decide)) (ne 3 (by decide))
    (ne 4 (by decide)) (ne 5 (by decide)) hn
  have eq : vec (p 1) (p 2) (p 3) (p 4) (p 5) = p := by
    funext x
    revert x
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨hz.symm,rfl,rfl,rfl,rfl,rfl,trivial⟩
  dsimp only at h
  rw [eq] at h
  obtain ⟨i,_,j,_,k,_,_,l,m,hn',he⟩ := h
  have get : ∀ x : X, vec i j k l m x = [0,i,j,k,l,m].get x := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have inj : Function.Injective (vec i j k l m) := by
    intro x y hxy
    rw [get, get] at hxy
    exact hn'.get_inj_iff.mp hxy
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), rfl, he⟩

theorem normalized (H : HasOA 4 6) :
    ∃ U V, Pair U V ∧ (∀ i, U i 0 = i) ∧ (∀ i, V i 0 = i) ∧ V 0 = id ∧
      (U 0 = splitCycles ∨ U 0 = fiveCycle) := by
  obtain ⟨U,V,P⟩ := from_array H
  let c := Equiv.ofBijective (V 0) (Finite.injective_iff_bijective.mp (P.right 0))
  let s := Equiv.ofBijective (fun i => U i 0)
    (Finite.injective_iff_bijective.mp (fun _ _ h => P.sepLeft _ _ 0 h))
  let t := Equiv.ofBijective (fun i => V i 0)
    (Finite.injective_iff_bijective.mp (fun _ _ h => P.sepRight _ _ 0 h))
  let A := relabel U (c.trans s.symm) (Equiv.refl _) c
  let B := relabel V (c.trans t.symm) (Equiv.refl _) c
  have Q : Pair A B := P.relabelled _ _ _ _
  have ea (i) : A i 0 = i := c.symm_apply_eq.mpr (s.apply_symm_apply (c i))
  have eb (i) : B i 0 = i := c.symm_apply_eq.mpr (t.apply_symm_apply (c i))
  have e0 (r) : B 0 r = r := by
    have ev : t.symm (c 0) = 0 := t.symm_apply_eq.mpr rfl
    change c.symm (V (t.symm (c 0)) r) = r
    rw [ev]
    exact c.symm_apply_apply _
  have hf (x) (h : A 0 x = x) : x = 0 :=
    (Q.cross 0 0).unique (h.trans (e0 x).symm) ((ea 0).trans (eb 0).symm)
  obtain ⟨e,he,h⟩ := conjugate _ (Q.left 0) (ea 0) hf
  refine ⟨_,_,Q.relabelled e e e e, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [relabel,he,ea]
  · intro i
    simp [relabel,he,eb]
  · funext r
    simp [relabel,he,e0]
  · rcases h with h | h
    · left
      funext x
      simp [relabel,he,h]
    · right
      funext x
      simp [relabel,he,h]

end TruthMines.Results.CoveringCodeBounds.OrderSix
