-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Combine with Shared/Einstein/Normal, Shared/Einstein/Matcher and adapt imports for Lean 4.35.0.
module

public import TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein.Certificates

/-!
## Normalizing a contraction

This file builds, on each side,
* a representation, with world type a tree like `(Σ i, ...) × ...`;
* a normal form parameterizing worlds, a telescope of variables and residual
  hypotheses, and a multiplication-tree expression for the weight;
* a dependent eliminator for the parameterization, with definitional
  computation rule.

The last item makes it easy to map world to corresponding world, given
a matching of the normal forms. Even with dependent sums and delta reductions
we don't need explicit index coercions or transport lemmas to show this is a
bijection.
-/

public meta section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta Qq

structure Scalars where
  u : Level
  ty : Expr
  inst : Expr
  mul : Expr
  zero : Expr
  one : Expr
  addComm : Expr

private def mkScalarsQ {u : Level} (R : Q(Type u)) (inst : Q(CommSemiring $R)) : Scalars where
  u := u
  ty := R
  inst := inst
  mul := q(HMul.hMul : $R → $R → $R)
  zero := q((0 : $R))
  one := q((1 : $R))
  addComm := q(inferInstance : AddCommMonoid $R)

def mkScalars (ty : Expr) : MetaM Scalars := do
  let u ← getDecLevel ty
  let inst ← instantiateMVars (← synthInstance (mkApp (mkConst ``CommSemiring [u]) ty))
  if inst.hasExprMVar then throwError "Unresolved metavariable in CommSemiring instance"
  return mkScalarsQ (u := u) ty inst

def Scalars.base (s : Scalars) (n : Name) (ls : List Level := []) : Expr :=
  mkApp2 (mkConst n (s.u :: ls)) s.ty s.inst

/-- Test definitional equality; no unification intended. -/
def same (x y : Expr) : MetaM Bool :=
  if x == y then return true
  else withNewMCtxDepth (checkpointDefEq (isDefEq x y) (mayPostpone := false))

/-- Field of an assignment telescope. -/
structure Slot where
  var : Expr
  name : Name
  type : Expr
  /-- `type` lives in `Sort level`. -/
  level : Level
  deriving Inhabited

def freshSlot (name : Name) (type : Expr) (level : Level) : MetaM Slot := do
  return { var := mkFVar (← mkFreshFVarId), name, type, level }

universe u

def withSlots {m : Type → Type u} [Monad m] [MonadControlT MetaM m]
    [MonadLiftT MetaM m] {α : Type} (xs : Array Slot) (k : m α) : m α := do
  let lctx := xs.foldl (fun l x => l.mkLocalDecl x.var.fvarId! x.name x.type) (← (getLCtx : MetaM _))
  withLCtx lctx (← getLocalInstances) k

/-- Abstract a closed (no loose bvars) expression over a telescope.
No metavariable in it can have the telescope variables in its context. -/
private def bindSlots (forallMode : Bool) (xs : Array Slot) (body : Expr) : Expr := Id.run do
  if xs.isEmpty then return body
  let vars := xs.map Slot.var
  let mut out := body.abstract vars
  for i in (Array.range xs.size).reverse do
    let x := xs[i]!
    out := (if forallMode then mkForall else mkLambda)
      x.name .default (x.type.abstractRange i vars) out
  return out

def lambdaSlots := bindSlots false
def forallSlots := bindSlots true

inductive Weight
  | atom (x : Expr)
  | unit
  | mul (l r : Weight)
  deriving Inhabited

def Weight.expr (s : Scalars) : Weight → Expr
  | .atom x => x
  | .unit => s.one
  | .mul l r => mkApp2 s.mul (l.expr s) (r.expr s)

def Weight.map (f : Expr → Expr) : Weight → Weight
  | .atom x => .atom (f x)
  | .unit => .unit
  | .mul l r => .mul (l.map f) (r.map f)

def Weight.atoms (t : Weight) : Array Expr :=
  go #[] t
where
  go (acc : Array Expr) : Weight → Array Expr
    | .atom x => acc.push x
    | .unit => acc
    | .mul l r => go (go acc l) r

structure Realization where
  level : Level -- world : Type level
  world : Expr
  wt : Expr -- world → R
  value : Expr
  proof : Expr -- Rep world wt value
  deriving Inhabited

def Realization.args (r : Realization) : Array Expr := #[r.world, r.wt, r.value, r.proof]

structure Pattern where
  vs : Array Slot -- Type telescope
  hs : Array Slot -- propositions in vs
  point : Expr -- a world, for each vs, hs
  weight : Weight -- in vs; evaluates defeq wt(point)
  deriving Inhabited

def Pattern.slots (p : Pattern) : Array Slot := p.vs ++ p.hs

def Pattern.vars (p : Pattern) : Array Expr := p.slots.map Slot.var

structure Normal where
  repr : Realization
  pat : Pattern
  /-- Given `motive : world → Sort u` and code for the pattern case,
  return an eliminator computing definitionally on the pattern. -/
  elim : (u : Level) → (motive : Expr) → (patternCase : Expr) → Expr

/-! ## Parse to representation plus naïve pattern (no transports needed) -/

private structure Parsed where
  repr : Realization
  pat : Pattern
  /-- Projections of the parameters from a world term.
  Just paths, independent of the context. -/
  paths : Expr → (Array Expr × Array Expr)
  deriving Inhabited

/-- Reuse certificate world and weight expressions verbatim in the parent. -/
private def realize (level : Level) (s : Scalars) (name : Name) (levels : List Level)
    (args : Array Expr) : MetaM Realization := do
  let proof := mkAppN (s.base name levels) args
  let type := (← getConstInfo name).instantiateTypeLevelParams (s.u :: levels)
  let result := type.getForallBody.instantiateRev proof.getAppArgs
  let #[_, _, world, wt, value] := result.getAppArgs
    | throwError "Unexpected Einstein certificate signature"
  return { level := level.normalize, world, wt, value, proof }

/-- Assemble a term of the given two-field structure type. -/
private def pair (type : Expr) (ctor : Name) (a b : Expr) : Expr :=
  mkApp2 (mkAppN (mkConst ctor type.getAppFn.constLevels!) type.getAppArgs) a b

private def parseAtom (s : Scalars) (e : Expr) (one : Bool) : MetaM Parsed := do
  return {
    repr := ← realize .zero s ``repAtom [] #[e]
    pat := ⟨#[], #[], q(()), if one then .unit else .atom e⟩
    paths := fun _ => (#[], #[])
  }

private def parseMul (s : Scalars) (a b : Parsed) : MetaM Parsed := do
  let v := a.repr.level
  let w := b.repr.level
  let repr ← realize (.max v w) s ``repMul [v, w] (a.repr.args ++ b.repr.args)
  return {
    repr
    pat := {
      vs := a.pat.vs ++ b.pat.vs
      hs := a.pat.hs ++ b.pat.hs
      point := pair repr.world ``Prod.mk a.pat.point b.pat.point
      weight := .mul a.pat.weight b.pat.weight
    }
    paths := fun p =>
      let (vs, hs) := a.paths (.proj ``Prod 0 p)
      let (ws, ks) := b.paths (.proj ``Prod 1 p)
      (vs ++ ws, hs ++ ks)
  }

private def parseGuard (s : Scalars) (p d : Expr) (a : Parsed) : MetaM Parsed := do
  let v := a.repr.level
  let repr ← realize v s ``repGuard [v] (#[p, d] ++ a.repr.args)
  let h ← freshSlot `h p .zero
  return {
    repr
    pat := { a.pat with
      hs := #[h] ++ a.pat.hs
      point := pair repr.world ``Subtype.mk a.pat.point h.var
    }
    paths := fun t =>
      let (vs, hs) := a.paths (.proj ``Subtype 0 t)
      (vs, #[.proj ``Subtype 1 t] ++ hs)
  }

/-- Head beta through annotations on the spine of applications. -/
private partial def headBeta (e : Expr) : MetaM Expr := withIncRecDepth do
  checkSystem "Einstein"
  let e := e.consumeMData
  if let .mdata _ b := e.getAppFn then return ← headBeta (mkAppN b e.getAppArgs)
  if e.isHeadBetaTarget then return ← headBeta e.headBeta
  return e

private def parseSum (s : Scalars) (v : Level) (i : Slot) (set : Expr) (a : Parsed) :
    MetaM Parsed := do
  let set ← headBeta set
  let univ := set.isAppOfArity ``Finset.univ 2
  let w := a.repr.level
  let repr ← realize (.max v w) s (if univ then ``repSumUniv else ``repSum) [v, w] <|
    #[i.type, if univ then set.appArg! else set] ++ a.repr.args.map (lambdaSlots #[i])
  let (j, hs) ← if univ then pure (i.var, a.pat.hs) else do
    -- The outer field is `{i // i ∈ set}`
    let type := repr.world.appFn!.appArg!
    let pred := (mkApp type.appArg! i.var).headBeta
    let h ← freshSlot `h pred .zero
    pure (pair type ``Subtype.mk i.var h.var, #[h] ++ a.pat.hs)
  return {
    repr
    pat := { a.pat with
      vs := #[i] ++ a.pat.vs
      hs
      point := pair repr.world ``Sigma.mk j a.pat.point
    }
    paths := fun p =>
      let fst := Expr.proj ``Sigma 0 p
      let (vs, hs) := a.paths (.proj ``Sigma 1 p)
      if univ then (#[fst] ++ vs, hs)
      else (#[.proj ``Subtype 0 fst] ++ vs, #[.proj ``Subtype 1 fst] ++ hs)
  }

private def isLit (e : Expr) (n : Nat) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.consumeMData.rawNatLit? == some n

/-- Parse visible contraction grammar, checking agreement on addition and multiplication. -/
private partial def parse (s : Scalars) (e0 : Expr) : MetaM Parsed := withIncRecDepth do
  checkSystem "Einstein"
  let e ← headBeta e0
  let a ← go e
  -- Keep the contracted value as in user input (localize defeq checks).
  return { a with repr.value := e }
where
  go (e : Expr) : MetaM Parsed := do
    if e.isAppOfArity ``Finset.sum 5 then
      let_expr Finset.sum I _ add set val := e | unreachable!
      unless ← withDefault (same add s.addComm) do
        throwError "Incompatible additive instance in {e}"
      let v := e.getAppFn.constLevels!.head!
      let name := if val.isLambda then val.bindingName! else `i
      let i ← freshSlot name I v.succ
      let a ← withSlots #[i] <| parse s (mkApp val i.var)
      return ← parseSum s v i set a
    if e.isAppOfArity ``HMul.hMul 6 then
      let head := e.appFn!.appFn!
      unless ← withDefault (same head s.mul) do
        throwError "Expected homogeneous multiplication of the CommSemiring in {e}"
      return ← parseMul s (← parse s e.appFn!.appArg!) (← parse s e.appArg!)
    if e.isAppOfArity ``ite 5 then
      let_expr ite _ p d x y := e | unreachable!
      if isLit (← headBeta y) 0 && (← withDefault (same y s.zero)) then
        return ← parseGuard s p d (← parse s x)
    parseAtom s e (← pure (isLit e 1) <&&> withDefault (same e s.one))

/-! ## Syntactic reductions on the terms in normal forms -/

private abbrev NormM := StateRefT (Std.HashMap ExprStructEq Expr) MetaM

private def prodProj? (e : Expr) : Option Expr :=
  match e with
  | .app f a =>
    if f.isAppOfArity ``Prod.fst 2 then select 0 a
    else if f.isAppOfArity ``Prod.snd 2 then select 1 a
    else none
  | .proj n i a => if n == ``Prod then select i a else none
  | _ => none
where
  select (i : Nat) (a : Expr) :=
    if a.isAppOfArity ``Prod.mk 4 then
      some (if i == 0 then a.appFn!.appArg! else a.appArg!)
    else
      none

/-- Clean annotations (mdata) and perform syntactic beta and Prod projection reduction. -/
private partial def clean (e : Expr) : NormM Expr := withIncRecDepth do
  if let some r := (← get).get? ⟨e⟩ then return r
  let e' ← e.consumeMData.traverseChildren clean
  let r ← match e' with
    | .app (.lam _ _ b _) a => clean (b.instantiate1 a)
    | _ => pure ((prodProj? e').getD e')
  modify (·.insert e r)
  return r

private def cleanWeight : Weight → NormM Weight
  | .atom x => return .atom (← clean x)
  | .unit => return .unit
  | .mul l r => return .mul (← cleanWeight l) (← cleanWeight r)

/-! ## Decomposition of parameters -/

/-- A decomposition into several slots. The projection expressions for
the slots are in the context of the original input. -/
private structure Decomp where
  slots : Array Slot
  pack : Expr
  projections : Array Expr
  deriving Inhabited

private partial def decomposeVar (name : Name) (type : Expr) (u : Level) (input : Expr) :
    NormM Decomp := withIncRecDepth do
  let type ← clean type
  let head := (← whnf type).consumeMData
  if head.isAppOfArity ``Prod 2 then
    let α := head.appFn!.appArg!
    let β := head.appArg!
    let levels := head.getAppFn.constLevels!
    let a ← decomposeVar (name.appendAfter "1") α levels[0]!.succ (.proj ``Prod 0 input)
    let b ← decomposeVar (name.appendAfter "2") β levels[1]!.succ (.proj ``Prod 1 input)
    return {
      slots := a.slots ++ b.slots
      pack := pair head ``Prod.mk a.pack b.pack
      projections := a.projections ++ b.projections
    }
  if head.isConstOf ``PUnit then
    return ⟨#[], mkConst ``PUnit.unit head.constLevels!, #[]⟩
  let s ← freshSlot name type u
  return ⟨#[s], s.var, #[input]⟩

private partial def decomposeProof (prop input : Expr) : NormM Decomp := withIncRecDepth do
  let prop ← clean prop
  if prop.isConstOf ``True then
    return ⟨#[], mkConst ``True.intro, #[]⟩
  if prop.isAppOfArity ``And 2 then
    let p := prop.appFn!.appArg!
    let q := prop.appArg!
    let a ← decomposeProof p (mkApp3 (mkConst ``And.left) p q input)
    let b ← decomposeProof q (mkApp3 (mkConst ``And.right) p q input)
    return {
      slots := a.slots ++ b.slots
      pack := mkApp4 (mkConst ``And.intro) p q a.pack b.pack
      projections := a.projections ++ b.projections
    }
  if let some (type, x, y) := prop.eq? then
    if x == y then
      return ⟨#[], mkApp2 (mkConst ``Eq.refl prop.getAppFn.constLevels!) type x, #[]⟩
    let head := (← whnf type).consumeMData
    if head.isAppOfArity ``Prod 2 then
      let α := head.appFn!.appArg!
      let β := head.appArg!
      let levels := head.getAppFn.constLevels!
      let fn := fun n => mkApp2 (mkConst n levels) α β
      let sub := fun u ty proj =>
        mkApp3 (mkConst ``Eq [Level.succ u]) ty (mkApp proj x) (mkApp proj y)
      let a ← decomposeProof (sub levels[0]! α (fn ``Prod.fst))
        (mkApp3 (fn ``fstEq) x y input)
      let b ← decomposeProof (sub levels[1]! β (fn ``Prod.snd))
        (mkApp3 (fn ``sndEq) x y input)
      return {
        slots := a.slots ++ b.slots
        pack := mkApp4 (fn ``Prod.ext) x y a.pack b.pack
        projections := a.projections ++ b.projections
      }
  let s ← freshSlot `h prop .zero
  return ⟨#[s], s.var, #[input]⟩

private def decompose (a : Parsed) : NormM Normal := do
  let w ← freshSlot `w a.repr.world a.repr.level.succ
  let (pathV, pathH) := a.paths w.var
  let mut vs := #[]
  let mut old := #[]
  let mut packs := #[]
  let mut projections := #[]
  for v in a.pat.vs, path in pathV do
    let d ← withSlots vs <|
      decomposeVar v.name (v.type.replaceFVars old packs) v.level path
    vs := vs ++ d.slots
    old := old.push v.var
    packs := packs.push d.pack
    projections := projections ++ d.projections
  let subst := (·.replaceFVars old packs)
  let (inputs, ds) := (← withSlots vs <| a.pat.hs.mapM fun h => do
    let input ← freshSlot `h (subst h.type) .zero
    return (input, ← decomposeProof input.type input.var)).unzip
  let hs := ds.flatMap Decomp.slots
  let point := a.pat.point.replaceFVars a.pat.vars (packs ++ ds.map Decomp.pack)
  let weight ← cleanWeight (a.pat.weight.map subst)
  return {
    repr := a.repr
    pat := { vs, hs, point, weight }
    -- Given a world, project variables, then project hypothesis proofs.
    -- This reconstructs the world definitionally by eta and proof irrelevance.
    elim := fun _ _ patternCase =>
      let body := mkAppN (lambdaSlots hs patternCase) (ds.flatMap Decomp.projections)
      let k := lambdaSlots (vs ++ inputs) body
      lambdaSlots #[w] (mkAppN k (projections ++ pathH))
  }

/-! ## Solving for a variable via a hypothesis -/

private structure Solution where
  h : Slot
  v : Slot
  e : Expr
  left : Bool -- h : v = e (else h : e = v)
  touched : Std.HashSet FVarId -- v and its transitive dependents among the variables

private def solve? (p : Pattern) : Option Solution := Id.run do
  for h in p.hs do
    if let some (_, x, y) := h.type.eq? then
      if let some s := attempt h x y true then return some s
      if let some s := attempt h y x false then return some s
  return none
where
  attempt (h : Slot) (x e : Expr) (left : Bool) : Option Solution := do
    let .fvar id := x | none
    let i ← p.vs.findIdx? (·.var == x)
    guard !(e.containsFVar id)
    let touched := p.vs.foldl (start := i+1) (init := ({id} : Std.HashSet FVarId)) fun set v =>
      if v.type.hasAnyFVar set.contains then set.insert v.var.fvarId! else set
    guard (touched.size == 1 || !(e.hasAnyFVar touched.contains))
    return { h, v := p.vs[i]!, e, left, touched }

/--
If h : e = v, to produce the eliminator after solving, we reduce
```
  ∀ v (h : e = v) (deps...), motive (point v h deps)
```
by equality induction. `e` depends only on the variables independent of v.
`deps` are just the variables and hypotheses depending on v. On the remaining
branch v := e, h := rfl, `deps` becomes `deps'`. So we can use the motive case
on the new pattern.
-/
private def transport (s : Solution) (deps deps' : Array Slot) (point : Expr)
    (sort : Level) (motive body : Expr) : Expr :=
  let result := forallSlots deps (mkApp motive point)
  let eq := mkApp (mkConst ``Eq [s.v.level]) s.v.type
  -- Binder type written without dependence on `deps` (even if
  -- the original equality type argument mentioned them).
  let hType := if s.left then mkApp2 eq s.v.var s.e else mkApp2 eq s.e s.v.var
  let family := lambdaSlots #[s.v, { s.h with type := hType }] result
  let branch := lambdaSlots deps' body
  let u := (deps.foldr (fun d l => mkLevelIMax' d.level l) sort).normalize
  let elim := mkConst (if s.left then ``recLeft else ``Eq.rec) [u, s.v.level]
  let pf := mkApp6 elim s.v.type s.e family branch s.v.var s.h.var
  mkAppN pf (deps.map Slot.var)

private def solutionStep (n : Normal) (s : Solution) : NormM Normal := do
  let rest := n.pat.vs.filter (·.var != s.v.var)
  let (depVars, indepVars) := rest.partition fun v => s.touched.contains v.var.fvarId!
  -- Re-declare dependent variables with v replaced by e.
  let mut old := #[s.v.var]
  let mut sub := #[s.e]
  let mut depVars' := #[]
  for d in depVars do
    let d' ← freshSlot d.name (← clean (d.type.replaceFVars old sub)) d.level
    old := old.push d.var
    sub := sub.push d'.var
    depVars' := depVars'.push d'
  let weight := n.pat.weight.map (·.replaceFVars old sub)
  let mut deps := depVars
  let mut deps' := depVars'
  let mut hs := #[]
  for h in n.pat.hs do
    if h.var == s.h.var then continue
    if h.type.hasAnyFVar s.touched.contains then
      let h' ← freshSlot h.name (← clean (h.type.replaceFVars old sub)) .zero
      old := old.push h.var
      sub := sub.push h'.var
      deps := deps.push h
      deps' := deps'.push h'
      hs := hs.push h'
    else
      hs := hs.push h
  let refl := mkApp2 (mkConst ``Eq.refl [s.v.level]) s.v.type s.e
  let point := n.pat.point.replaceFVars (old.push s.h.var) (sub.push refl)
  return {
    repr := n.repr
    pat := { vs := indepVars ++ depVars', hs, point, weight }
    elim := fun u mot patternCase =>
      n.elim u mot (transport s deps deps' n.pat.point u mot patternCase)
  }

private def finish (n : Normal) : NormM Normal := withSlots n.pat.vs do
  -- Remove any remaining reflexive equalities (doesn't change the
  -- pattern point definitionally; no change needed to the eliminator).
  let mut hs := #[]
  let mut old := #[]
  let mut sub := #[]
  for h in n.pat.hs do
    if let some (type, x, y) := h.type.eq? then
      if ← same x y then
        old := old.push h.var
        sub := sub.push (mkApp2 (mkConst ``Eq.refl h.type.getAppFn.constLevels!) type x)
        continue
    hs := hs.push h
  let point := n.pat.point.replaceFVars old sub
  return { n with pat := { n.pat with hs, point, weight := ← cleanWeight n.pat.weight } }

private def normalizeAux (a : Parsed) : NormM Normal := do
  let mut n ← decompose a
  for _ in [:n.pat.hs.size] do
    checkSystem "Einstein"
    let some s := solve? n.pat | break
    n ← solutionStep n s
  finish n

/-- Parse and normalize. Transparency setting for Prod recognition etc. -/
def normalize (s : Scalars) (e : Expr) : MetaM Normal := do
  (normalizeAux (← parse s e)).run' {}

end TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein

end

/-!
## Match normalized contractions

* Find a permutation of remaining variables via hypergraph isomorphism.
  This is only a heuristic: uses syntax as well as definitional equality.
* Given a renaming, try to match weight factors by a permutation;
  emit a proof of the resulting AC identity.
-/

public meta section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta

/-- Symmetric version of an equality hypothesis, if applicable. -/
def mirror? (h : Slot) : Option (Expr × Expr) := do
  let (type, a, b) ← h.type.eq?
  let eq := h.type.getAppFn
  return (
    mkApp3 eq type b a,
    mkApp4 (mkConst ``Eq.symm eq.constLevels!) type a b h.var)

namespace Permutation

/-!
Each atomic weight factor gives a hyperedge on the variable vertices. The
edge records slots for the distinct variables mentioned (closed under type
dependencies), in order of appearance after some normalization; the label
is the expression lambda-abstracted over them.

We do this also for each residual predicate (both orientations for
equalities; ignore edge multiplicity here), and the variables themselves
(capturing their types).
-/

private inductive Kind
  | factor
  | predicate
  | variableEdge
  deriving BEq, Hashable

private structure Label where
  kind : Kind
  arity : Nat
  expr : Expr
  deriving BEq, Hashable

private structure Edge (α : Type) where
  label : α
  ports : Array Nat
  deriving BEq, Hashable

private partial def closureAux (deps : Array (Array Nat)) (j : Nat)
    (acc : Array Nat) : Array Nat :=
  if acc.contains j then acc
  else ((deps[j]!).foldl (fun a d => closureAux deps d a) acc).push j

private def edges (p : Pattern) : Array (Edge Label) := Id.run do
  let indices := Std.HashMap.ofArray <| (p.vs.map fun v => v.var.fvarId!).zipIdx
  let support := fun e => (collectFVars {} e).fvarIds.filterMap indices.get?
  let deps := p.vs.map (support <| ·.type)
  let edge := fun kind e =>
    let ports := (support e).foldl (fun a j => closureAux deps j a) #[]
    let expr := lambdaSlots (ports.map (p.vs[·]!)) e
    ({ label := { kind, expr, arity := ports.size }, ports } : Edge Label)
  let mut result := p.vs.map (edge .variableEdge <| ·.var)
  result := result ++ p.weight.atoms.map (edge .factor)
  for h in p.hs do
    result := result.push (edge .predicate h.type)
    if let some (type, _) := mirror? h then
      result := result.push (edge .predicate type)
  return result

private structure Intern where
  ids : Std.HashMap Label Nat := {}
  classes : Array Label := #[]

private def intern (defeq : Bool) (l : Label) : StateRefT Intern MetaM Nat := do
  if let some id := (← get).ids[l]? then return id
  if defeq then
    if let some id ← (← get).classes.findIdxM? fun k =>
        if l.kind == k.kind && l.arity == k.arity then same k.expr l.expr else pure false then
      modify fun s => { s with ids := s.ids.insert l id }
      return id
  let id := (← get).classes.size
  modify fun s => ⟨s.ids.insert l id, s.classes.push l⟩
  return id

private abbrev Graph := Array (Edge Nat)

private def makeGraph (defeq : Bool) (es : Array (Edge Label)) :
    StateRefT Intern MetaM Graph := do
  let mut seen : Std.HashSet (Edge Nat) := {}
  let mut result := #[]
  for e in es do
    checkSystem "Einstein"
    let reduced : Edge Nat := ⟨← intern defeq e.label, e.ports⟩
    if e.label.kind == .predicate then
      if seen.contains reduced then continue
      seen := seen.insert reduced
    result := result.push reduced
  return result

/-!
Isomorphism search by individualization and color refinement. Require the
histogram of edges (colored ports) and the histogram of vertices (incident
edge colors with port number) to match at each round. When stuck, try zipping
classes; if that fails, individualize a vertex in a small ambiguous class
and try all matches in the corresponding class.
-/

private structure Colors where
  k : Nat
  left : Array Nat
  right : Array Nat

private def balanced? {α : Type} [BEq α] [Hashable α] (as bs : Array α) : Option Colors := do
  guard (as.size == bs.size)
  let mut ids : Std.HashMap α Nat := {}
  let mut left := #[]
  let mut right := #[]
  let mut counts := #[]
  for a in as do
    if let some i := ids[a]? then
      left := left.push i
      counts := counts.modify i (· + 1)
    else
      left := left.push counts.size
      ids := ids.insert a counts.size
      counts := counts.push 1
  for b in bs do
    let i ← ids[b]?
    guard (counts[i]! != 0)
    right := right.push i
    counts := counts.modify i (· - 1)
  return { k := counts.size, left, right }

private def project (g : Graph) (color : Array Nat) : Graph :=
  g.map fun e => { e with ports := e.ports.map (color[·]!) }

private def signatures (g : Graph) (vertex edge : Array Nat) : Array (Nat × Array Nat) :=
  Id.run do
    let mut incident := Array.replicate vertex.size #[]
    for e in g, c in edge do
      for v in e.ports, i in [:e.ports.size] do
        incident := incident.modify v (·.push (c * vertex.size + i))
    return vertex.zip (incident.map (·.mergeSort))

private def refine? (a b : Graph) (c : Colors) : Option Colors := do
  let d ← balanced? (project a c.left) (project b c.right)
  balanced? (signatures a c.left d.left) (signatures b c.right d.right)

private def groups (k : Nat) (color : Array Nat) : Array (Array Nat) := Id.run do
  let mut result := Array.replicate k #[]
  for c in color, i in [:color.size] do
    result := result.modify c (·.push i)
  return result

private def zipTry (a b : Graph) (n : Nat) (left right : Array (Array Nat)) :
    Option (Array Nat) := do
  let mut perm := Array.replicate n 0
  for xs in left, ys in right do
    for x in xs, y in ys do
      perm := perm.set! x y
  guard (balanced? (project a perm) b).isSome
  return perm

private def smallestAmbiguity (gs : Array (Array Nat)) : Option Nat := Id.run do
  let mut best := none
  for g in gs, i in [:gs.size] do
    if g.size > 1 && best.all (fun j => g.size < gs[j]!.size) then
      best := some i
  return best

private partial def search (a b : Graph) (c : Colors) :
    StateRefT Nat MetaM (Option (Array Nat)) := do
  checkSystem "Einstein"
  if (← get) == 0 then return none
  modify (· - 1)
  let some d := refine? a b c | return none
  if d.k > c.k then return ← search a b d
  let left := groups d.k d.left
  let right := groups d.k d.right
  if let some perm := zipTry a b d.left.size left right then return some perm
  if let some i := smallestAmbiguity left then
    let fixed := d.left.set! left[i]![0]! d.k
    for j in right[i]! do
      if let some perm ← search a b ⟨d.k+1, fixed, d.right.set! j d.k⟩ then
        return some perm
      if (← get) == 0 then return none
  return none

private def attempt (n : Nat) (a b : Array (Edge Label)) (defeq : Bool) :
    MetaM (Option (Array Nat)) := do
  let (g, s) ← (makeGraph defeq a).run {}
  let h ← (makeGraph defeq b).run' s
  let zeros := Array.replicate n 0
  (search g h ⟨1, zeros, zeros⟩).run' 400

/-- Guess an assignment of right variable indices to left variables.
Returns a candidate; we still check types and solve predicate and weight obligations.
First try the graph with purely syntactic labels. -/
def guess (a b : Pattern) : MetaM (Option (Array Nat)) := do
  let n := a.vs.size
  if n != b.vs.size then return none
  if n ≤ 1 then return some (Array.range n)
  let es := edges a
  let fs := edges b
  if let some p ← attempt n es fs false then return some p
  attempt n es fs true

end Permutation

/-! ## Matching weights (AC with unit) -/

namespace AC

/-- Match each atom on the right to its rank on the left. -/
private def ranks? (left right : Array Expr) : MetaM (Option (Array Nat)) := do
  let n := left.size
  if n != right.size then return none
  let mut table : Std.HashMap Expr (List Nat) := {}
  for i in (Array.range n).reverse do
    let x := left[i]!
    table := table.insert x (i :: table.getD x [])
  let mut ranks := Array.replicate n 0
  let mut matched := Array.replicate n false
  let mut unmatched := #[]
  for y in right, j in [:n] do
    if let i :: is := table.getD y [] then
      table := table.insert y is
      ranks := ranks.set! j i
      matched := matched.set! i true
    else
      unmatched := unmatched.push j
  let mut available := (Array.range n).filter (!matched[·]!)
  for j in unmatched do
    checkSystem "Einstein"
    let some k ← available.findIdxM? (fun i => same left[i]! right[j]!) | return none
    ranks := ranks.set! j available[k]!
    available := available.eraseIdx! k
  return some ranks

private inductive Tree
  | leaf (x : Expr) (rank : Option Nat)
  | node (z : Expr) (l r : Tree)

private def Tree.e : Tree → Expr
  | .leaf x _ => x
  | .node z _ _ => z

variable (s : Scalars)

private def pair (l r : Tree) : Tree :=
  .node (mkApp2 s.mul l.e r.e) l r

private def tree (rank : Nat → Nat) : Weight → StateM Nat Tree
  | .atom x => return .leaf x (rank (← modifyGet fun i => (i, i+1)))
  | .unit => return .leaf s.one none
  | .mul l r => return pair s (← tree rank l) (← tree rank r)

private def reflPf (x : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [s.u.succ]) s.ty x

/-- Split the source tree into low rank and high rank factors.
If both are present, provide a proof of equality. -/
private inductive Split
  | low
  | high
  | both (lowPart highPart : Tree) (proof : Expr)

private def divide (mid : Nat) : Tree → Split
  | .leaf _ rank => if rank.all (· < mid) then .low else .high
  | .node z x y =>
    let lemmaFn := fun n => mkApp2 (s.base n) x.e y.e
    match divide mid x, divide mid y with
    | .low, .low => .low
    | .high, .high => .high
    | .low, .high => .both x y (reflPf s z)
    | .high, .low => .both y x (lemmaFn ``swap)
    | .low, .both c d q =>
      .both (pair s x c) d (mkApp3 (lemmaFn ``splitLeftLow) c.e d.e q)
    | .high, .both c d q =>
      .both c (pair s x d) (mkApp3 (lemmaFn ``splitLeftHigh) c.e d.e q)
    | .both a b p, .low =>
      .both (pair s a y) b (mkApp3 (lemmaFn ``splitRightLow) a.e b.e p)
    | .both a b p, .high =>
      .both a (pair s b y) (mkApp3 (lemmaFn ``splitRightHigh) a.e b.e p)
    | .both a b p, .both c d q =>
      .both (pair s a c) (pair s b d)
        (mkApp6 (lemmaFn ``splitBoth) a.e b.e c.e d.e p q)

/-- Tree with at most one nonunit atom: reduce just with units. -/
private def collapse : Tree → Option Expr × Expr
  | .leaf x rank => (rank.map (fun _ => x), reflPf s x)
  | .node _ x y =>
    let (a, p) := collapse x
    let (b, q) := collapse y
    if let some v := a then
      (a, mkApp5 (s.base ``collapseR) x.e y.e v p q)
    else
      (b, mkApp5 (s.base ``collapseL) x.e y.e (b.getD s.one) p q)

/-- Trees related by a permutation, with common rank range `[lo, hi)`:
prove equality by dividing in half. -/
private partial def prove (lo hi : Nat) (x y : Tree) : Expr :=
  if hi ≤ lo+1 then
    match x, y with
    | .leaf .., .leaf .. => reflPf s x.e
    | _, _ =>
      let (atom, p) := collapse s x
      let (_, q) := collapse s y
      mkApp6 (mkConst ``collapseCheck [s.u]) s.ty x.e y.e (atom.getD s.one) p q
  else
    let mid := (lo + hi) / 2
    match divide s mid x, divide s mid y with
    | .both a b p, .both c d q =>
      mkAppN (s.base ``splitCheck)
        #[x.e, y.e, a.e, b.e, c.e, d.e, p, q, prove lo mid a c, prove mid hi b d]
    | _, _ => unreachable!

def solve? (left right : Weight) : MetaM (Option Expr) := do
  let some ranks ← ranks? left.atoms right.atoms | return none
  let x := ((tree s id left).run 0).1
  let y := ((tree s (ranks[·]!) right).run 0).1
  if x.e == y.e then return some (reflPf s x.e)
  return some (prove s 0 ranks.size x y)

end AC

end TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein

end

/-!
# The `einstein` tactic

A tactic for equality of two sums of products (tensor contractions) over
a commutative semiring. See also the examples below.

Import privately (`import TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein`) for use in proofs.

## How to use

1. Get to a scalar goal. E.g. `ext i j` in a matrix identity over ℂ.
2. Expose contraction syntax on both sides, e.g.
   `simp only [Matrix.mul_apply, Matrix.one_apply, ...]`.
3. `einstein`.

Syntax expected (after elaboration in the usual way, in particular using the
type's `CommSemiring` operations):

* `∑ i, ...` or `∑ i ∈ s, ...` (`Finset.sum`, `s` is a finset; index type
  and finset may depend on outer variables),
* `x * y`, `1`,
* `if p then x else 0` (`ite`, not `dite`),
* and arbitrary scalar atoms.

(`x` and `y` above also have contraction syntax.) You'll generally want to
expose the same structure on the two sides. Don't expect automatic unfolding
of definitions; for instance a matrix entry is an atom, even if it reduces to
a sum. The tactic just looks at the syntactic head (`Finset.sum`, `HMul.hMul`
etc.) after a little beta reduction, recursing into operands at compound
expressions. Expects ordinary homogeneous multiplication wherever
`HMul.hMul` is encountered.

## What it does

Try to show the two contractions equal, allowing:

* permuting sums;
* distributing products over sums;
* moving the filters (ifs) around;
* splitting product indices;
* solving for variables with Kronecker deltas (equality filters);
* associativity, commutativity and unit for multiplication.

More precisely, on each side it builds the pattern of valid assignments:
one variable per sum index (including inner sums anywhere in the contraction),
subject to
* membership in specified finsets (unless syntactically `Finset.univ`),
* all the filter conditions.

Variables on product types (`Prod`, recognizing reducible definitions;
`einstein!` looks with default transparency) are recursively split. Also
`PUnit` variables are removed. Conjunctions (`And`, `True`) and equalities
on product types are also split.

Repeatedly use a condition `x = e` or `e = x` to eliminate a variable `x`
when possible: look for a syntactic occurrence as one side of an equality
where the other side doesn't depend on `x`. No backtracking here. There is a
little simplification: e.g. during elimination we reduce beta and `Prod`
projections on pairs. So a typical condition like `p.1 = q.2` on product
indices will work fine, but it helps if it's written as directly as possible.
Remove reflexive equalities.

On success the final Patterns match:

* Some permutation of remaining variables respects types.
* The residual conditions on each side imply those on the other (under
  the permutation).
* The weights (products of all the scalar atoms, after substitutions) agree,
  with the residual conditions on the left assumed.
* The last two checks are by matching conditions and matching weight factors
  by definitional equality (also using `Eq.symm` if needed, AC with unit for
  the weight). Manual mode lets the user supply additional proofs.

This matching suffices for equality, since each contraction equals the sum
of the weight over all solutions of its Pattern (which are finite in number).
The tactic generates a proof using generic lemmas like
`TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein.certify`.

## When automation fails

Read the two Patterns in the error. If they don't seem to match at all,
perhaps you're not exposing the right syntax (examples: one side reducing
`if`s prematurely, a factor not recognized because under a `let`, a delta
not solving because an index function is hidden; try `dsimp only`).

If the Patterns *should* match, give the permutation manually:

* `einstein [1, 2, 0]` matches left variable 0 with right variable 1,
  left 1 with right 2, left 2 with right 0.
* This also makes it so that if there are conditions not matched, or
  weights not matched, these become subgoals (the type match must still succeed).
  For instance `einstein [0, 2, 1] <;> grind` might finish the proof.

Another thing to try is `einstein!` (or `einstein! [..]`). This uses
stronger transparency when looking for product types and matching terms.
However it also has more risk of timeouts (especially when comparing
non-defeq terms). The regular tactic uses reducible transparency for the
defeq matching and product recognition (though always using default
transparency for some positive checks, e.g. that the multiplication used
is compatible with the `CommSemiring` instance).

Limitations:

* Finding a permutation is heuristic. It uses the syntactic support of a
  term on the variables (and order of first appearance), so if the two
  sides differ in this way it may not find a permutation, even if giving it
  manually would work. See Einstein/Matcher for details.
* The tactic isn't complete for any particular theory. E.g. after solving
  for variables with deltas on each side independently, the patterns might
  differ (even the number of remaining variables). And it doesn't try
  reasoning about the residual conditions (e.g. transitivity); that's what
  manual mode is for. Not designed for showing a contraction is zero
  (`0` is just another atom), not for addition.
* As with most automation, very big goals can lead to large proofs and timeouts;
  defeq checks can sometimes be fragile or slow (including at kernel checking
  time). It can help to write atoms etc. in an explicit consistent normal form.
* Resolve expression metavariables in your target before using.
-/

public meta section

namespace TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein
open Lean Meta

/-!
Finishing step.

Instantiate `certify`:
* Graph: parameterized by normalized left assignments, with the given
  permutation to right variables.
* Weight equality in that parameterization: the AC proof, or a new goal.
* Forward map satisfying graph predicate: eliminate left worlds, giving
  the same parameterization.
* Backward map: eliminate right worlds and compose with inverse permutation;
  for proof parameters we use proof irrelevance.
* Map computation rules: hold definitionally.
-/

private abbrev SolveM := StateRefT (Array Slot) MetaM

/-- Record a proof obligation quantified over the pattern parameters
and return a term in that parameter context. -/
private def obligation (p : Pattern) (type : Expr) : SolveM Expr := do
  let hyp ← freshSlot `hyp (forallSlots p.slots type) .zero
  modify (·.push hyp)
  return mkAppN hyp.var p.vars

private structure Match where
  args : Array Expr
  point : Expr
  weight : Weight

/-- Translate p slots to an assignment of q slots.
`indices`: where each q-variable goes in p. -/
private def matchSlots (p q : Pattern) (indices : Array Nat) : SolveM Match := do
  let replacements := indices.map (p.vs[·]!)
  let args := replacements.map Slot.var
  let subst := (·.replaceFVars (q.vs.map Slot.var) args)
  withSlots p.vs do
    for x in q.vs, y in replacements do
      let type := subst x.type
      unless ← withDefault (same y.type type) do
        throwError "Bad match: variable {y.var} has type {y.type}, expected {type}"
  let candidates := p.hs.map (fun h => (h.type, h.var)) ++ p.hs.filterMap mirror?
  let props := q.hs.map (subst <| ·.type)
  let matches? ← withSlots p.vs <| props.mapM fun prop => do
    if let some (_, pf) := candidates.find? (·.1 == prop) then return some pf
    let found ← candidates.findM? (fun c => same c.1 prop)
    return found.map Prod.snd
  let mut args := args
  for prop in props, pf? in matches? do
    let pf ← match pf? with
      | some pf => pure pf
      | none => obligation p prop
    args := args.push pf
  return {
    args
    point := q.point.replaceFVars q.vars args
    weight := q.weight.map subst
  }

private def inverse (n : Nat) (perm : Array Nat) : MetaM (Array Nat) := do
  unless perm.size == n do throwError "Expected permutation of size {n}"
  let mut inverse := Array.replicate n n
  for x in perm, i in [:n] do
    unless x < n && inverse[x]! == n do throwError "Not a permutation of [0, {n})"
    inverse := inverse.set! x i
  return inverse

private def certificate (s : Scalars) (l r : Normal) (perm : Array Nat) : SolveM Expr := do
  let p := l.pat
  let q := r.pat
  unless p.vs.size == q.vs.size do
    throwError "Different numbers of pattern variables"
  let backward ← inverse p.vs.size perm
  let fwd ← matchSlots p q backward
  let bwd ← matchSlots q p perm

  let X := l.repr.world
  let Y := r.repr.world
  let v := l.repr.level
  let w := r.repr.level
  let pred ← freshSlot `rel
    (mkForall `x .default X (mkForall `y .default Y (.sort .zero))) (Level.max v w).succ
  -- Let-bind the graph, referenced throughout both eliminators.
  let graphType := mkForall `p .default pred.type (.sort .zero)
  let graph := mkFVar (← mkFreshFVarId)
  let graphValue := lambdaSlots #[pred] <| forallSlots p.slots <|
    mkApp2 pred.var p.point fwd.point
  let all ← freshSlot `all (mkApp graph pred.var) .zero
  let instanceProof := fun args =>
    lambdaSlots #[pred, all] <| mkAppN all.var args
  let app := fun n => mkApp3 (mkConst n [v, w]) X Y graph

  let F := l.elim w.succ (app ``RightPartner) <|
    mkApp3 (app ``RightPartner.mk) p.point fwd.point (instanceProof p.vars)
  let B := r.elim v.succ (app ``LeftPartner) <|
    mkApp3 (app ``LeftPartner.mk) q.point bwd.point (instanceProof bwd.args)
  let lawF := lambdaSlots p.slots <| mkApp2 (mkConst ``Eq.refl [w.succ]) Y fwd.point
  let lawB := lambdaSlots p.slots <| mkApp2 (mkConst ``Eq.refl [v.succ]) X p.point

  let acProof? ← withSlots p.vs <| AC.solve? s p.weight fwd.weight
  let weightProof ← match acProof? with
    | some pf => pure pf
    | none =>
      obligation p <|
        mkApp3 (mkConst ``Eq [s.u.succ]) s.ty (p.weight.expr s) (fwd.weight.expr s)
  let wt := lambdaSlots p.slots weightProof

  let body := mkAppN (s.base ``certify [v, w]) <|
    l.repr.args ++ r.repr.args ++ #[graph, F, B, lawF, lawB, wt]
  return mkLet `graph graphType graphValue (body.abstract #[graph])

private def showPattern (p : Pattern) : MetaM MessageData := withSlots p.vs do
  let lines := (p.vs.zipIdx.map fun (x, i) => m!"{i}: {x.var} : {x.type}") ++
    (p.hs.map fun h => m!"require {h.type}") ++
    #[m!"weight factors: {p.weight.atoms.toList}"]
  addMessageContext <| MessageData.joinSep lines.toList "\n"

/-- Attempt to solve a scalar contraction goal. -/
def run (goal : MVarId) (strong : Bool) (perm? : Option (Array Nat)) : MetaM (List MVarId) :=
    goal.withContext <| withTransparency (if strong then .default else .reducible) do
  goal.checkNotAssigned `einstein
  let target ← instantiateMVars (← goal.getType)
  if target.hasExprMVar then throwError "einstein: resolve metavariables in the target first"
  let some (ty, lhs, rhs) := target.consumeMData.eq?
    | throwError "einstein: expected an equality"
  let s ← withDefault (mkScalars ty)
  let l ← normalize s lhs
  let r ← normalize s rhs
  let (pf, hyps) ← try
    let perm ← match perm? with
      | some perm => pure perm
      | none =>
        let some perm ← Permutation.guess l.pat r.pat
          | throwError "Could not find isomorphism"
        pure perm
    let (pf, hyps) ← (certificate s l r perm).run #[]
    if perm?.isNone && !hyps.isEmpty then
      throwError "Could not verify all obligations for permutation {perm.toList}"
    pure (pf, hyps)
  catch ex =>
    throwError "einstein: {ex.toMessageData}\n\
      Left pattern:{indentD (← showPattern l.pat)}\n\
      Right pattern:{indentD (← showPattern r.pat)}\n\
      Manual mode: give [right variable indices in left order] to get remaining proof obligations."
  -- Types of obligations are independent. Bundle them as arguments
  -- so that even large proofs can be supplied without duplication.
  let goals ← hyps.mapM fun h => mkFreshExprSyntheticOpaqueMVar h.type
  let pf := mkAppN (lambdaSlots hyps pf) goals
  unless ← goal.checkedAssign pf do throwError "Could not assign Einstein goal"
  return (goals.map (·.mvarId!)).toList

open Lean.Elab.Tactic

/-- Prove equality of two scalar contractions (commutative semiring).
Expose sums (`Finset.sum`, e.g. `∑ i, ...`), multiplication and Kronecker
deltas/filters (`if p then ... else 0`). Allows permuting sums, distributing,
splitting product indices (`Prod`), solving for indices with equality filters.
Give `[1, 0, ...]` for a manual permutation of remaining variables (also to
get unsolved obligations as goals). See Einstein.lean.
-/
syntax (name := einsteinTac) &"einstein" (" [" num,* "]")? : tactic

/-- Like `einstein`, trying harder to see definitional equalities and product types. -/
syntax (name := einsteinBangTac) &"einstein!" (" [" num,* "]")? : tactic

elab_rules : tactic
  | `(tactic| einstein $[[$perm,*]]?) =>
      liftMetaTactic fun g => run g false (perm.map fun p => p.getElems.map TSyntax.getNat)
  | `(tactic| einstein! $[[$perm,*]]?) =>
      liftMetaTactic fun g => run g true (perm.map fun p => p.getElems.map TSyntax.getNat)

end TruthMines.Core.NumberTheory.Transcendence.Shared.Einstein

end

/-! ## Examples -/

section
open Classical

variable {R A B : Type*} [CommSemiring R] [Fintype A] [Fintype B]

example (f : A → B → R) (g : B → A → R) :
    (∑ p : A × B, f p.1 p.2 * ∑ q : B × A, g q.1 q.2 *
      if p.1 = q.2 then f q.2 p.2 else 0) =
    ∑ i, (∑ j, g j i) * ∑ j, f i j * f i j := by
  einstein

example (f : A → A → R) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j * f j k * f k l * f l i) =
    ∑ i, ∑ j, (∑ k, f i k * f k j) * ∑ k, f k i * f j k := by
  einstein

example (C : A → Type*) (s : ∀ i, Finset (C i)) (f : ∀ i, C i → R) (a : B → A) :
    (∑ i, ∑ j ∈ s i, f i j * ∑ b, if i = a b then 1 else 0) =
    ∑ b, ∑ j ∈ s (a b), f (a b) j := by
  einstein

example (f : A → B → B → R) (x y z : A) :
    (∑ i, ∑ j, ∑ k, if i = x ∧ i = y ∧ y = z then f i j k else 0) =
    if z = x ∧ z = y then (∑ k, ∑ j, f z j k) else 0 := by
  einstein [1, 0] <;> grind

end
