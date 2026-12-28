module

public import TruthMines.Results.RadoBoundedness.PositiveTransfer
public meta import Lean

/-!
# A four-colour pattern in five-colour avoiders of x + 14y = 2z

The augmented equation forces five of the six pairs on a copy of
`{1,2,7,14}` to have different colours. If the sixth pair always agrees,
replace factors of two by factors of seven in a finite set of inputs.
The resulting 37-vertex hypergraph has no proper five-colouring.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.Lower14.Rainbow

private def lift (x i : ℕ) := 7^i * 2^(4-i) * x

private def liftCoeff : ℕ → ℕ
  | 0 => 16
  | 1 => 56
  | 2 => 196
  | 3 => 686
  | _ => 2401

private lemma lift_eq_liftCoeff (x i : ℕ) (hi : i ≤ 4) : lift x i = liftCoeff i * x := by
  interval_cases i <;> rfl

private def Instance (x y z i j k : ℕ) : Prop :=
  0<z ∧ i≤4 ∧ j≤4 ∧ k≤4 ∧ lift x i + 14*lift y j = 2*lift z k

private instance (x y z i j k : ℕ) : Decidable (Instance x y z i j k) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def checkInstance (x y z i j k : ℕ) : Bool :=
  0 < z && i ≤ 4 && j ≤ 4 && k ≤ 4 && liftCoeff i * x + 14 * (liftCoeff j * y) == 2 * (liftCoeff k * z)

private theorem instance_of_check {x y z i j k : ℕ} (h : checkInstance x y z i j k = true) :
    Instance x y z i j k := by
  simp only [checkInstance, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hz, hi⟩, hj⟩, hk⟩, heq⟩ := h
  refine ⟨hz, hi, hj, hk, ?_⟩
  rw [lift_eq_liftCoeff x i hi, lift_eq_liftCoeff y j hj, lift_eq_liftCoeff z k hk]
  exact heq

private def Safe (f : ℕ → Fin 5) : Prop := ∀ x y z i j k : ℕ,
  Instance x y z i j k → (0<x → f x=f z) → (0<y → f y=f z) → False

private structure Model where
  col : ℕ → Fin 5
  safe : Safe col
  col6 : (col 6).val=0
  col12 : (col 12).val=1
  col18 : (col 18).val=2
  col45 : (col 45).val=3

private theorem Model.branch (m : Model) (x : ℕ) :
    ((m.col x).val=0 → False) → ((m.col x).val=1 → False) →
    ((m.col x).val=2 → False) → ((m.col x).val=3 → False) →
    ((m.col x).val=4 → False) → False := by
  intro h₀ h₁ h₂ h₃ h₄
  match eqn : (m.col x).val with
  | 0 => exact h₀ eqn
  | 1 => exact h₁ eqn
  | 2 => exact h₂ eqn
  | 3 => exact h₃ eqn
  | 4 => exact h₄ eqn
  | k+5 =>
    have lt := (m.col x).isLt
    rw [eqn] at lt
    omega

private theorem Model.reject (m : Model) (x y z i j k c : ℕ)
    (he : checkInstance x y z i j k = true)
    (X : (m.col (if x=0 then z else x)).val=c)
    (Y : (m.col (if y=0 then z else y)).val=c) (Z : (m.col z).val=c) : False :=
  m.safe _ _ _ _ _ _ (instance_of_check he)
    (fun h => Fin.ext (by simpa [h.ne'] using X.trans Z.symm))
    (fun h => Fin.ext (by simpa [h.ne'] using Y.trans Z.symm))

private theorem pair {f : ℕ → Fin 5} (safe : Safe f)
    (u v x y z i j k : ℕ)
    (h : decide (Instance x y z i j k ∧ (x=0 ∨ x=u ∨ x=v) ∧
      (y=0 ∨ y=u ∨ y=v) ∧ (z=u ∨ z=v))=true) : f u ≠ f v := by
  obtain ⟨eq,X,Y,Z⟩ := of_decide_eq_true h
  intro same
  apply safe _ _ _ _ _ _ eq <;> intro pos
  · rcases X with rfl | rfl | rfl <;> rcases Z with rfl | rfl <;> simp_all
  · rcases Y with rfl | rfl | rfl <;> rcases Z with rfl | rfl <;> simp_all

private def rename (a b c d x : Fin 5) : Fin 5 :=
  if x=a then 0 else if x=b then 1 else if x=c then 2 else if x=d then 3 else 4

private theorem rename_inj : ∀ a b c d x y : Fin 5,
    (a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d) → rename a b c d x = rename a b c d y → x=y := by
  intro a b c d x y ⟨hab, hac, had, hbc, hbd, hcd⟩ h
  by_cases hxa : x = a
  · subst hxa
    by_cases hya : y = x
    · exact hya.symm
    · simp only [rename, ↓reduceIte, hya] at h
      split_ifs at h <;> exact absurd h (by decide)
  by_cases hxb : x = b
  · subst hxb
    by_cases hyb : y = x
    · exact hyb.symm
    · simp only [rename, hxa, hyb, ↓reduceIte] at h
      split_ifs at h with hya <;> exact absurd h (by decide)
  by_cases hxc : x = c
  · subst hxc
    by_cases hyc : y = x
    · exact hyc.symm
    · simp only [rename, hxa, hxb, hyc, ↓reduceIte] at h
      split_ifs at h with hya hyb <;> exact absurd h (by decide)
  by_cases hxd : x = d
  · subst hxd
    by_cases hyd : y = x
    · exact hyd.symm
    · simp only [rename, hxa, hxb, hxc, hyd, ↓reduceIte] at h
      split_ifs at h with hya hyb hyc <;> exact absurd h (by decide)
  simp only [rename, hxa, hxb, hxc, hxd, ↓reduceIte] at h
  have hya : y ≠ a := fun e => by simp [e] at h
  have hyb : y ≠ b := fun e => by simp [e, Ne.symm hab] at h
  have hyc : y ≠ c := fun e => by simp [e, Ne.symm hac, Ne.symm hbc] at h
  have hyd : y ≠ d := fun e => by simp [e, Ne.symm had, Ne.symm hbd, Ne.symm hcd] at h
  have h1 : ({a, b, c, d, x} : Finset (Fin 5)).card = 5 := by
    simp [hab, hac, had, hbc, hbd, hcd, Ne.symm hxa, Ne.symm hxb, Ne.symm hxc, Ne.symm hxd]
  have hu : ({a, b, c, d, x} : Finset (Fin 5)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using h1)
  have hy : y ∈ ({a, b, c, d, x} : Finset (Fin 5)) := by rw [hu]; exact Finset.mem_univ y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hya
  · exact absurd rfl hyb
  · exact absurd rfl hyc
  · exact absurd rfl hyd
  · rfl

private def named (f : ℕ → Fin 5) (h : Safe f) : Model := by
  have ab := pair h 6 12 12 0 6 0 0 0 (by decide)
  have ac := pair h 6 18 18 6 6 1 0 2 (by decide)
  have ad := pair h 6 45 6 6 45 0 0 0 (by decide)
  have bc := pair h 12 18 12 18 12 1 0 2 (by decide)
  have bd := pair h 12 45 12 12 45 2 0 1 (by decide)
  have cd := pair h 18 45 18 18 45 1 0 1 (by decide)
  let g := rename (f 6) (f 12) (f 18) (f 45)
  have inj (x y : Fin 5) := rename_inj _ _ _ _ x y ⟨ab,ac,ad,bc,bd,cd⟩
  refine ⟨fun n => g (f n), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z i j k eq X Y
    exact h _ _ _ _ _ _ eq (fun p => inj _ _ (X p)) (fun p => inj _ _ (Y p))
  all_goals simp [g,rename,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm]

meta section

structure Edge where
  vs : Array Nat
  x : Nat
  y : Nat
  z : Nat
  i : Nat
  j : Nat
  k : Nat
deriving Inhabited

def vertices : Array Nat :=
  #[3,4,6,8,9,12,15,16,18,24,27,30,32,36,39,40,44,45,48,52,54,60,
    66,72,76,78,80,90,96,108,120,132,144,156,180,192,204]

def edges : Array Edge := Id.run do
  let mut table : Std.HashMap Nat (Nat × Nat) := {}
  for v in vertices do
    for i in [:5] do table := table.insert (7^i * 2^(4-i) * v) (v,i)
  table := table.insert 0 (0,0)
  let entries := table.toList
  let mut found : Std.HashMap (List Nat) Edge := {}
  for (X,(x,i)) in entries do
    for (Y,(y,j)) in entries do
      let n := X+14*Y
      if n%2=0 && n>0 then
        if let some (z,k) := table[n/2]? then
          let vs := ([x,y,z].filter (· != 0)).eraseDups.mergeSort
          found := found.insert vs ⟨vs.toArray,x,y,z,i,j,k⟩
  return found.toList.filterMap (fun (vs,e) => match vs with
    | [a,b,c] => if found.contains [a,b] || found.contains [b,c] || found.contains [a,c]
                  then none else some e
    | _ => some e) |>.toArray

open Lean in
/-- Instance-check theorems declared so far, keyed by edge parameters, with
the next unused name index. -/
abbrev RefuteM :=
  StateRefT (Nat × Std.HashMap (Nat × Nat × Nat × Nat × Nat × Nat) Name) CoreM

open Lean in
/-- The theorem `checkInstance x y z i j k = true` for an edge. It is declared
the first time the edge closes a branch and reused afterwards. -/
def edgeCheck (base : Name) (e : Edge) : RefuteM Expr := do
  let key := (e.x, e.y, e.z, e.i, e.j, e.k)
  let (next, names) ← get
  if let some name := names[key]? then
    return mkConst name
  let name := base.num next
  let lhs := mkAppN (mkConst ``checkInstance) (#[e.x, e.y, e.z, e.i, e.j, e.k].map mkNatLit)
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
  set (next + 1, names.insert key name)
  return mkConst name

open Lean in
/-- Branch on a vertex with the fewest available colours. An edge whose
other vertices already have the proposed colour closes that branch. -/
partial def refute (base : Name) (adj : Std.HashMap Nat (Array Edge))
    (assigned : Std.HashMap Nat (Nat × (Option Name ⊕ Nat))) (depth : Nat) : RefuteM Expr := do
  let mut best := 0
  let mut bestCount := 6
  let mut degree := 0
  let mut witnesses : Array (Option Edge) := Array.replicate 5 none
  for v in vertices do
    if assigned.contains v then continue
    let mut banned := Array.replicate 5 none
    let mut active := 0
    for e in adj[v]!.toList do
      let rest := e.vs.filter (· != v)
      let first := assigned[rest[0]!]?
      let last := assigned[rest.back!]?
      if first.isSome || last.isSome then active := active+1
      if let some (a,_) := first then
        if let some (b,_) := last then
          if a=b then banned := banned.set! a (some e)
    let count := (banned.filter Option.isNone).size
    if count<bestCount || (count==bestCount && degree<active) then
      best := v; bestCount := count; degree := active; witnesses := banned
      if count=0 then break
  if bestCount=6 then throwError "found a colouring of the finite hypergraph"
  let mExpr := mkBVar depth
  let colour := mkApp2 (mkConst ``Model.col) mExpr (mkNatLit best)
  let lhs := mkApp2 (mkConst ``Fin.val) (mkNatLit 5) colour
  let mut args := #[mExpr, mkNatLit best]
  for c in [:5] do
    let hyp := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs (mkNatLit c)
    let childDepth := depth + 1
    let state := assigned.insert best (c, .inr childDepth)
    let proof ← match witnesses[c]! with
      | none => refute base adj state childDepth
      | some e => do
        let mChild := mkBVar childDepth
        let atV (v : Nat) : Expr :=
          let w := if v = 0 then e.z else v
          match (state[w]!).2 with
          | .inl (some fn) => mkApp (mkConst fn) mChild
          | .inl none => mChild
          | .inr lvl => mkBVar (childDepth - lvl)
        let eqn ← edgeCheck base e
        pure <| mkAppN (mkConst ``Model.reject) (#[mChild] ++
          (#[e.x, e.y, e.z, e.i, e.j, e.k, c].map mkNatLit) ++ #[eqn, atV e.x, atV e.y, atV e.z])
    args := args.push (mkLambda `hc .default hyp proof)
  return mkAppN (mkConst ``Model.branch) args

open Lean Elab Term in
elab "refute_diamond_period" : term => do
  let es := edges
  let base := ((← getDeclName?).getD `Lower14.Rainbow).str "edge"
  let mut adj : Std.HashMap Nat (Array Edge) := {}
  for e in es do
    for v in e.vs do adj := adj.insert v ((adj[v]?.getD #[]).push e)
  let mut s : Std.HashMap Nat (Nat × (Option Name ⊕ Nat)) := {}
  for (v, c, f) in [(6, 0, ``Model.col6), (12, 1, ``Model.col12),
                    (18, 2, ``Model.col18), (45, 3, ``Model.col45)] do
    s := s.insert v (c, .inl (some f))
  let body ← liftM (StateRefT'.run' (refute base adj s 0) (0, {}))
  return mkLambda `m .default (mkConst ``Model) body

end

private theorem noModel : Model → False := refute_diamond_period

open PositiveTransfer

private theorem rainbow_augmented (f : ℕ → Fin 5)
    (safe : ∀ R, ¬ AugmentedSolution 1 14 2 R f) :
    ∃ n>0, [f n,f (2*n),f (7*n),f (14*n)].Nodup := by
  have avoid (x y z : ℕ) (hz : 0<z) (eqn : x+14*y=2*z) :
      (0<x → f x=f z) → (0<y → f y=f z) → False := by
    intro X Y
    apply safe (x+y+z)
    exact ⟨x,y,z,hz,by omega,by omega,by omega,by simpa using eqn,X,Y⟩
  have neMul2 (n : ℕ) (hn : n>0) : f n ≠ f (2*n) :=
    fun h => avoid (2*n) 0 n hn (by omega) (fun _ => h.symm) (by omega)
  have neMul7 (n : ℕ) (hn : n>0) : f n ≠ f (7*n) :=
    fun h => avoid 0 n (7*n) (by omega) (by omega) (by omega) (fun _ => h)
  have neMul14 (n : ℕ) (hn : n>0) : f n ≠ f (14*n) :=
    fun h => avoid (14*n) n (14*n) (by omega) (by omega) (fun _ => rfl) (fun _ => h)
  by_contra! bad
  have period (n : ℕ) : f (2*n)=f (7*n) := by
    by_cases z : n=0
    · simp [z]
    by_contra neq
    have pos : 0<n := by omega
    have h₂ : f (2*n)≠f (14*n) := by simpa [←Nat.mul_assoc] using neMul7 (2*n) (by omega)
    have h₇ : f (7*n)≠f (14*n) := by simpa [←Nat.mul_assoc] using neMul2 (7*n) (by omega)
    exact bad n pos (by simp [neMul2 n pos,neMul7 n pos,neMul14 n pos,h₂,h₇,neq])
  have transport (x i : ℕ) (hi : i≤4) : f (lift x i)=f (16*x) := by
    induction i with
    | zero => simp [lift]
    | succ i ih =>
      have h : 4-i=(4-(i+1))+1 := by omega
      have step := period (7^i * 2^(4-(i+1)) * x)
      apply Eq.trans _ (ih (by omega))
      simpa [lift,h,pow_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using step.symm
  apply noModel
  apply named (fun x => f (16*x))
  intro x y z i j k eqn X Y
  obtain ⟨hz,hi,hj,hk,eqn⟩ := eqn
  apply avoid (lift x i) (lift y j) (lift z k) (by dsimp [lift]; positivity) eqn
  · intro hx
    have pos : 0<x := by by_contra! h; simp [show x=0 by omega,lift] at hx
    exact (transport x i hi).trans ((X pos).trans (transport z k hk).symm)
  · intro hy
    have pos : 0<y := by by_contra! h; simp [show y=0 by omega,lift] at hy
    exact (transport y j hj).trans ((Y pos).trans (transport z k hk).symm)

/-- Every five-colouring avoiding positive monochromatic solutions to
`x + 14*y = 2*z` has a dilate of `{1,2,7,14}` with four distinct colours. -/
theorem exists_rainbow_diamond (f : ℕ → Fin 5)
    (hf : ∀ x y z : ℕ, 0<x → 0<y → 0<z → x+14*y=2*z → f x=f z → f y=f z → False) :
    ∃ n>0, [f n,f (2*n),f (7*n),f (14*n)].Nodup := by
  obtain ⟨g,safe,limit⟩ := exists_augmented_avoiding_limit (a:=1) (b:=14) (c:=2)
    (by decide) (by decide) (by decide) f (by simpa using hf)
  obtain ⟨n,pos,distinct⟩ := rainbow_augmented g safe
  obtain ⟨D,hD,agree⟩ := limit (14*n)
  refine ⟨D*n,Nat.mul_pos hD pos,?_⟩
  rw [←agree n (by omega),←agree (2*n) (by omega),
    ←agree (7*n) (by omega),←agree (14*n) (by omega)] at distinct
  simpa only [Nat.mul_left_comm D] using distinct

end TruthMines.RadoBoundedness.Lower14.Rainbow
