import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Division-Free Arithmetic Circuits and Formal Tensor Circuit Complexity

This module formalizes division-free arithmetic circuits computing formal multivariate polynomials
over an arbitrary commutative ring or field `K`, following the higher-order tensor circuit model of
Brand, Curticapean, Kaski, Li, Orzel, Seppelt, and Wang (CCC 2026, `arXiv:2602.11975`) and
Huanyi Zhou (`arXiv:2611.38525v3`, Definition 2.16):

* Leaves are labeled by input variables `v : V` or constants `c : K`.
* Internal nodes are binary arithmetic gates (`+`, `-`, `×`); intermediate gate outputs may feed
  arbitrarily many downstream gates, and internal gates need not be homogeneous or set-multilinear.
* The output of a circuit `C : ArithmeticCircuit K V` is its formal polynomial
  `C.eval : MvPolynomial V K` (not merely its induced evaluation map on `K`-points).
* For a tensor `T : (∀ i : S, A i) → K`, `coeffPoly T` is its set-multilinear formal polynomial in
  `MvPolynomial (Σ i : S, A i) K`, `circuitSize T` is the minimum number of internal binary gates
  needed to compute `coeffPoly T`, and `asymptoticCircuitSize T` is
  `limsup_{N → ∞} (circuitSize (kroneckerPower T N)) ^ (1 / N)`.
-/

set_option autoImplicit false

namespace TruthMines.TetrahedronCircuitExponent

open scoped BigOperators Classical
open Filter Topology

/-! ## Division-free arithmetic circuit DAGs -/

/-- Binary arithmetic operations permitted in a division-free arithmetic circuit. -/
inductive GateOp : Type
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Formal polynomial operation performed by a binary arithmetic gate. -/
noncomputable def GateOp.applyPoly {K V : Type*} [CommRing K] :
    GateOp → MvPolynomial V K → MvPolynomial V K → MvPolynomial V K
  | .add, p, q => p + q
  | .sub, p, q => p - q
  | .mul, p, q => p * q

@[simp]
lemma GateOp.map_applyPoly {K V U : Type*} [CommRing K]
    (φ : MvPolynomial V K →+* MvPolynomial U K) (op : GateOp)
    (p q : MvPolynomial V K) :
    φ (op.applyPoly p q) = op.applyPoly (φ p) (φ q) := by
  cases op <;> simp [GateOp.applyPoly]

/-- Wire available before gate `m`: an input variable in `V`, a scalar constant in `K`,
or an earlier gate output in `Fin m`. -/
abbrev WireRef (K V : Type*) (m : ℕ) : Type _ := V ⊕ K ⊕ Fin m

/-- Embed a wire reference from `m` gates into `m + 1` gates. -/
def WireRef.weaken {K V : Type*} {m : ℕ} : WireRef K V m → WireRef K V (m + 1)
  | .inl v => .inl v
  | .inr (.inl c) => .inr (.inl c)
  | .inr (.inr i) => .inr (.inr i.castSucc)

/-- Topologically ordered DAG of `m` binary `{+, -, ×}` gates with leaves in `V ⊕ K`. -/
inductive CircuitDag (K V : Type*) : ℕ → Type _
  | nil : CircuitDag K V 0
  | snoc {m : ℕ} (prev : CircuitDag K V m) (op : GateOp)
      (lhs rhs : WireRef K V m) : CircuitDag K V (m + 1)

/-- Formal polynomial computed at internal gate `i : Fin m` of `d : CircuitDag K V m`. -/
noncomputable def evalDag {K V : Type*} [CommRing K] :
    {m : ℕ} → CircuitDag K V m → Fin m → MvPolynomial V K
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev op lhs rhs, i =>
      Fin.lastCases
        (op.applyPoly
          (Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag prev)) lhs)
          (Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag prev)) rhs))
        (evalDag prev) i

/-- Formal polynomial carried by a wire reference in `d : CircuitDag K V m`. -/
noncomputable def evalWire {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) : WireRef K V m → MvPolynomial V K :=
  Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag d))

@[simp]
lemma evalWire_inl {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (v : V) :
    evalWire d (.inl v) = MvPolynomial.X v := rfl

@[simp]
lemma evalWire_const {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (c : K) :
    evalWire d (.inr (.inl c)) = MvPolynomial.C c := rfl

@[simp]
lemma evalWire_weaken {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (op : GateOp) (lhs rhs w : WireRef K V m) :
    evalWire (.snoc d op lhs rhs) (WireRef.weaken w) = evalWire d w := by
  rcases w with v | (c | i) <;> simp [WireRef.weaken, evalWire, evalDag]

@[simp]
lemma evalWire_last {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (op : GateOp) (lhs rhs : WireRef K V m) :
    evalWire (.snoc d op lhs rhs) (.inr (.inr (Fin.last m))) =
      op.applyPoly (evalWire d lhs) (evalWire d rhs) := by
  simp [evalWire, evalDag]

/-- A division-free arithmetic circuit over `K` on variable set `V`, with `size` internal binary
`{+, -, ×}` gates and a designated output wire. -/
structure ArithmeticCircuit (K V : Type*) : Type _ where
  size : ℕ
  dag : CircuitDag K V size
  output : WireRef K V size

/-- Formal multivariate polynomial computed by an arithmetic circuit. -/
noncomputable def ArithmeticCircuit.eval {K V : Type*} [CommRing K]
    (C : ArithmeticCircuit K V) : MvPolynomial V K :=
  evalWire C.dag C.output

/-- Multi-output division-free arithmetic circuit sharing a single underlying gate DAG. -/
structure MultiCircuit (K V O : Type*) : Type _ where
  size : ℕ
  dag : CircuitDag K V size
  outs : O → WireRef K V size

/-- Formal polynomial computed at output `o : O` of a multi-output circuit. -/
noncomputable def MultiCircuit.eval {K V O : Type*} [CommRing K]
    (C : MultiCircuit K V O) (o : O) : MvPolynomial V K :=
  evalWire C.dag (C.outs o)

/-- Single-output projection of a multi-output circuit. -/
def MultiCircuit.toSingle {K V O : Type*} (C : MultiCircuit K V O) (o : O) :
    ArithmeticCircuit K V :=
  ⟨C.size, C.dag, C.outs o⟩

@[simp]
lemma MultiCircuit.size_toSingle {K V O : Type*}
    (C : MultiCircuit K V O) (o : O) :
    (C.toSingle o).size = C.size := rfl

@[simp]
lemma MultiCircuit.eval_toSingle {K V O : Type*} [CommRing K]
    (C : MultiCircuit K V O) (o : O) :
    (C.toSingle o).eval = C.eval o := rfl

/-! ## Monotone DAG extensions and circuit composition (`splice`, `pair`, `pi`) -/

/-- Extension of an existing `CircuitDag` that preserves the formal polynomial values of all
earlier wires via `lift`. -/
structure DagExt {K V : Type*} [CommRing K] {m₀ : ℕ} (d₀ : CircuitDag K V m₀) : Type _ where
  size : ℕ
  dag : CircuitDag K V size
  lift : WireRef K V m₀ → WireRef K V size
  lift_eval : ∀ w, evalWire dag (lift w) = evalWire d₀ w

/-- Trivial zero-gate extension of `d₀`. -/
def DagExt.refl {K V : Type*} [CommRing K] {m₀ : ℕ} (d₀ : CircuitDag K V m₀) : DagExt d₀ where
  size := m₀
  dag := d₀
  lift := id
  lift_eval _ := rfl

/-- Append one binary gate to an existing `DagExt`. -/
def DagExt.snocGate {K V : Type*} [CommRing K] {m₀ : ℕ} {d₀ : CircuitDag K V m₀}
    (E : DagExt d₀) (op : GateOp) (lhs rhs : WireRef K V E.size) :
    DagExt d₀ where
  size := E.size + 1
  dag := .snoc E.dag op lhs rhs
  lift := fun w => WireRef.weaken (E.lift w)
  lift_eval := fun w => (evalWire_weaken E.dag op lhs rhs (E.lift w)).trans (E.lift_eval w)

/-- Splicing a second `CircuitDag K U m₂` onto `(d₁, env)` where `env : U → WireRef K V m₁`. -/
structure SplicedDag {K V U : Type*} [CommRing K] {m₁ m₂ : ℕ}
    (d₁ : CircuitDag K V m₁) (env : U → WireRef K V m₁)
    (d₂ : CircuitDag K U m₂) : Type _ where
  ext : DagExt d₁
  size_eq : ext.size = m₁ + m₂
  mapWire : WireRef K U m₂ → WireRef K V ext.size
  mapWire_eval : ∀ w,
    evalWire ext.dag (mapWire w) =
      MvPolynomial.bind₁ (fun u => evalWire d₁ (env u)) (evalWire d₂ w)

/-- Constructive splicing of `d₂` onto `d₁` by structural recursion on `d₂`. -/
noncomputable def spliceDag {K V U : Type*} [CommRing K] {m₁ : ℕ}
    (d₁ : CircuitDag K V m₁) (env : U → WireRef K V m₁) :
    {m₂ : ℕ} → (d₂ : CircuitDag K U m₂) → SplicedDag d₁ env d₂
  | 0, .nil =>
    { ext := DagExt.refl d₁
      size_eq := (Nat.add_zero m₁).symm
      mapWire := fun w =>
        match w with
        | .inl u => env u
        | .inr (.inl c) => .inr (.inl c)
        | .inr (.inr i) => i.elim0
      mapWire_eval := fun w => by
        rcases w with u | (c | i)
        · simp [DagExt.refl]
        · simp [DagExt.refl]
        · exact i.elim0 }
  | k + 1, .snoc prev op lhs rhs =>
    let S := spliceDag d₁ env prev
    let E' := S.ext.snocGate op (S.mapWire lhs) (S.mapWire rhs)
    { ext := E'
      size_eq := by
        dsimp [E', DagExt.snocGate]
        rw [S.size_eq, Nat.add_assoc]
      mapWire := fun w =>
        match w with
        | .inl u => E'.lift (env u)
        | .inr (.inl c) => .inr (.inl c)
        | .inr (.inr i) =>
            Fin.lastCases (.inr (.inr (Fin.last S.ext.size)))
              (fun j => WireRef.weaken (S.mapWire (.inr (.inr j)))) i
      mapWire_eval := fun w => by
        rcases w with u | (c | i)
        · simp [E'.lift_eval]
        · simp [E', DagExt.snocGate]
        · refine Fin.lastCases ?_ ?_ i
          · dsimp [E', DagExt.snocGate]
            rw [Fin.lastCases_last, evalWire_last, S.mapWire_eval, S.mapWire_eval]
            have hlast :
                evalWire (.snoc prev op lhs rhs) (.inr (.inr (Fin.last k))) =
                  op.applyPoly (evalWire prev lhs) (evalWire prev rhs) :=
              evalWire_last prev op lhs rhs
            rw [hlast]
            exact (op.map_applyPoly
              (MvPolynomial.bind₁ (fun u => evalWire d₁ (env u))).toRingHom _ _).symm
          · intro j
            dsimp [E', DagExt.snocGate]
            rw [Fin.lastCases_castSucc, evalWire_weaken, S.mapWire_eval]
            have hcast :
                evalWire (.snoc prev op lhs rhs) (.inr (.inr j.castSucc)) =
                  evalWire prev (.inr (.inr j)) :=
              evalWire_weaken prev op lhs rhs (.inr (.inr j))
            rw [hcast] }

/-- Compose `C₁ : MultiCircuit K V U` with `C₂ : MultiCircuit K U O`, adding their gate counts. -/
noncomputable def MultiCircuit.splice {K V U O : Type*} [CommRing K]
    (C₁ : MultiCircuit K V U) (C₂ : MultiCircuit K U O) : MultiCircuit K V O :=
  let S := spliceDag C₁.dag C₁.outs C₂.dag
  { size := S.ext.size
    dag := S.ext.dag
    outs := fun o => S.mapWire (C₂.outs o) }

@[simp]
lemma MultiCircuit.size_splice {K V U O : Type*} [CommRing K]
    (C₁ : MultiCircuit K V U) (C₂ : MultiCircuit K U O) :
    (C₁.splice C₂).size = C₁.size + C₂.size :=
  (spliceDag C₁.dag C₁.outs C₂.dag).size_eq

@[simp]
lemma MultiCircuit.eval_splice {K V U O : Type*} [CommRing K]
    (C₁ : MultiCircuit K V U) (C₂ : MultiCircuit K U O) (o : O) :
    (C₁.splice C₂).eval o = MvPolynomial.bind₁ C₁.eval (C₂.eval o) :=
  (spliceDag C₁.dag C₁.outs C₂.dag).mapWire_eval (C₂.outs o)

/-- Zero-gate circuit forwarding a map `f : O → V ⊕ K` of input variables and constants. -/
def MultiCircuit.ofLeaves {K V O : Type*} (f : O → V ⊕ K) : MultiCircuit K V O where
  size := 0
  dag := .nil
  outs := fun o =>
    match f o with
    | .inl v => .inl v
    | .inr c => .inr (.inl c)

@[simp]
lemma MultiCircuit.size_ofLeaves {K V O : Type*} (f : O → V ⊕ K) :
    (MultiCircuit.ofLeaves (K := K) f).size = 0 := rfl

@[simp]
lemma MultiCircuit.eval_ofLeaves {K V O : Type*} [CommRing K] (f : O → V ⊕ K) (o : O) :
    (MultiCircuit.ofLeaves (K := K) f).eval o =
      Sum.elim MvPolynomial.X MvPolynomial.C (f o) := by
  cases h : f o <;> simp [MultiCircuit.ofLeaves, MultiCircuit.eval, h]

/-- View an `ArithmeticCircuit K V` as a `Unit`-indexed `MultiCircuit`. -/
def ArithmeticCircuit.toMulti {K V : Type*} (C : ArithmeticCircuit K V) :
    MultiCircuit K V Unit :=
  ⟨C.size, C.dag, fun _ => C.output⟩

@[simp]
lemma ArithmeticCircuit.size_toMulti {K V : Type*} (C : ArithmeticCircuit K V) :
    C.toMulti.size = C.size := rfl

@[simp]
lemma ArithmeticCircuit.eval_toMulti {K V : Type*} [CommRing K]
    (C : ArithmeticCircuit K V) (u : Unit) :
    C.toMulti.eval u = C.eval := rfl

/-- Combine two multi-output circuits on the same variable set `V` into one circuit of size
`C₁.size + C₂.size` computing `Sum.elim C₁.eval C₂.eval`. -/
noncomputable def MultiCircuit.pair {K V O₁ O₂ : Type*} [CommRing K]
    (C₁ : MultiCircuit K V O₁) (C₂ : MultiCircuit K V O₂) :
    MultiCircuit K V (O₁ ⊕ O₂) :=
  let C₁' : MultiCircuit K V (V ⊕ O₁) :=
    { size := C₁.size
      dag := C₁.dag
      outs := Sum.elim .inl C₁.outs }
  let lift₂ : MultiCircuit K (V ⊕ O₁) V :=
    MultiCircuit.ofLeaves (fun v => .inl (.inl v))
  let C₂_on_sum := lift₂.splice C₂
  let S := spliceDag C₁'.dag C₁'.outs C₂_on_sum.dag
  { size := S.ext.size
    dag := S.ext.dag
    outs := Sum.elim
      (fun o₁ => S.ext.lift (C₁.outs o₁))
      (fun o₂ => S.mapWire (C₂_on_sum.outs o₂)) }

@[simp]
lemma MultiCircuit.size_pair {K V O₁ O₂ : Type*} [CommRing K]
    (C₁ : MultiCircuit K V O₁) (C₂ : MultiCircuit K V O₂) :
    (C₁.pair C₂).size = C₁.size + C₂.size := by
  dsimp [MultiCircuit.pair]
  rw [(spliceDag _ _ _).size_eq, MultiCircuit.size_splice, MultiCircuit.size_ofLeaves, zero_add]

@[simp]
lemma MultiCircuit.eval_pair_inl {K V O₁ O₂ : Type*} [CommRing K]
    (C₁ : MultiCircuit K V O₁) (C₂ : MultiCircuit K V O₂) (o₁ : O₁) :
    (C₁.pair C₂).eval (.inl o₁) = C₁.eval o₁ := by
  dsimp [MultiCircuit.pair, MultiCircuit.eval]
  exact (spliceDag _ _ _).ext.lift_eval (C₁.outs o₁)

@[simp]
lemma MultiCircuit.eval_pair_inr {K V O₁ O₂ : Type*} [CommRing K]
    (C₁ : MultiCircuit K V O₁) (C₂ : MultiCircuit K V O₂) (o₂ : O₂) :
    (C₁.pair C₂).eval (.inr o₂) = C₂.eval o₂ := by
  dsimp [MultiCircuit.pair, MultiCircuit.eval]
  rw [(spliceDag _ _ _).mapWire_eval]
  change MvPolynomial.bind₁ _ ((MultiCircuit.ofLeaves _ |>.splice C₂).eval o₂) = _
  rw [MultiCircuit.eval_splice, MvPolynomial.bind₁_bind₁]
  have hcomp :
      (fun v : V =>
        MvPolynomial.bind₁
          (fun x : V ⊕ O₁ => evalWire C₁.dag (Sum.elim Sum.inl C₁.outs x))
          ((MultiCircuit.ofLeaves (K := K) (O := V) (V := V ⊕ O₁)
            (fun v => Sum.inl (Sum.inl v))).eval v)) =
      MvPolynomial.X := by
    funext v
    simp
  rw [hcomp, MvPolynomial.bind₁_X_left]
  rfl

/-- Combine `n` multi-output circuits indexed by `Fin n` on a common input set `V`. -/
noncomputable def MultiCircuit.finPi {K V : Type*} [CommRing K] :
    {n : ℕ} → {O : Fin n → Type*} → (∀ i : Fin n, MultiCircuit K V (O i)) →
      MultiCircuit K V (Σ i : Fin n, O i)
  | 0, _, _ =>
    { size := 0
      dag := .nil
      outs := fun x => x.1.elim0 }
  | n + 1, O, C =>
    let prev := MultiCircuit.finPi (fun j : Fin n => C j.castSucc)
    let paired := prev.pair (C (Fin.last n))
    { size := paired.size
      dag := paired.dag
      outs := fun ⟨i, o⟩ =>
        Fin.lastCases
          (motive := fun k => O k → WireRef K V paired.size)
          (fun oL => paired.outs (.inr oL))
          (fun j oJ => paired.outs (.inl ⟨j, oJ⟩))
          i o }

@[simp]
lemma MultiCircuit.size_finPi {K V : Type*} [CommRing K] :
    {n : ℕ} → {O : Fin n → Type*} → (C : ∀ i : Fin n, MultiCircuit K V (O i)) →
      (MultiCircuit.finPi C).size = ∑ i : Fin n, (C i).size
  | 0, _, _ => by simp [MultiCircuit.finPi]
  | n + 1, _, C => by
      simp [MultiCircuit.finPi, MultiCircuit.size_finPi, Fin.sum_univ_castSucc]

@[simp]
lemma MultiCircuit.eval_finPi {K V : Type*} [CommRing K] :
    {n : ℕ} → {O : Fin n → Type*} → (C : ∀ i : Fin n, MultiCircuit K V (O i)) →
      (x : Σ i : Fin n, O i) →
      (MultiCircuit.finPi C).eval x = (C x.1).eval x.2
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, O, C, ⟨i, o⟩ => by
      revert o
      refine Fin.lastCases ?_ ?_ i
      · intro oL
        dsimp [MultiCircuit.finPi, MultiCircuit.eval]
        rw [Fin.lastCases_last]
        exact MultiCircuit.eval_pair_inr
          (MultiCircuit.finPi (fun k : Fin n => C k.castSucc)) (C (Fin.last n)) oL
      · intro j oJ
        dsimp [MultiCircuit.finPi, MultiCircuit.eval]
        rw [Fin.lastCases_castSucc]
        exact (MultiCircuit.eval_pair_inl
          (MultiCircuit.finPi (fun k : Fin n => C k.castSucc)) (C (Fin.last n))
          (⟨j, oJ⟩ : Σ k : Fin n, O k.castSucc)).trans
          (MultiCircuit.eval_finPi (fun k : Fin n => C k.castSucc) ⟨j, oJ⟩)

/-- Combine a `Fintype`-indexed family of multi-output circuits with uniform output type `O`
on a common input set `V`. -/
noncomputable def MultiCircuit.piConst {K V I O : Type*} [CommRing K] [Fintype I]
    (C : I → MultiCircuit K V O) :
    MultiCircuit K V (I × O) :=
  let e := Fintype.equivFin I
  let F := MultiCircuit.finPi (O := fun _ => O) (fun k => C (e.symm k))
  { size := F.size
    dag := F.dag
    outs := fun ⟨i, o⟩ => F.outs ⟨e i, o⟩ }

lemma MultiCircuit.size_piConst {K V I O : Type*} [CommRing K] [Fintype I]
    (C : I → MultiCircuit K V O) :
    (MultiCircuit.piConst C).size = ∑ i : I, (C i).size := by
  dsimp [MultiCircuit.piConst]
  rw [MultiCircuit.size_finPi]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

@[simp]
lemma MultiCircuit.eval_piConst {K V I O : Type*} [CommRing K] [Fintype I]
    (C : I → MultiCircuit K V O) (x : I × O) :
    (MultiCircuit.piConst C).eval x = (C x.1).eval x.2 := by
  rcases x with ⟨i, o⟩
  dsimp [MultiCircuit.piConst, MultiCircuit.eval]
  let e := Fintype.equivFin I
  have h := MultiCircuit.eval_finPi
    (O := fun _ => O) (fun k => C (e.symm k)) ⟨e i, o⟩
  dsimp [MultiCircuit.eval] at h
  rw [h, e.symm_apply_apply]

/-- Reindex the output type of a `MultiCircuit` at zero gate cost. -/
def MultiCircuit.reindexOut {K V O₁ O₂ : Type*} (C : MultiCircuit K V O₁) (f : O₂ → O₁) :
    MultiCircuit K V O₂ :=
  ⟨C.size, C.dag, fun o₂ => C.outs (f o₂)⟩

@[simp]
lemma MultiCircuit.size_reindexOut {K V O₁ O₂ : Type*}
    (C : MultiCircuit K V O₁) (f : O₂ → O₁) :
    (C.reindexOut f).size = C.size := rfl

@[simp]
lemma MultiCircuit.eval_reindexOut {K V O₁ O₂ : Type*} [CommRing K]
    (C : MultiCircuit K V O₁) (f : O₂ → O₁) (o₂ : O₂) :
    (C.reindexOut f).eval o₂ = C.eval (f o₂) := rfl

/-! ## Elementary linear, bilinear, sum, and product circuit gadgets -/

/-- Direct structural sum of `n` specified input variables in `V`. -/
def sumVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _ => ⟨0, .nil, .inr (.inl 0)⟩
  | n + 1, f =>
      let prev := sumVarsCircuit n (fun j => f j.castSucc)
      ⟨prev.size + 1,
       .snoc prev.dag .add prev.output (.inl (f (Fin.last n))),
       .inr (.inr (Fin.last prev.size))⟩

@[simp]
lemma size_sumVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (f : Fin n → V) → (sumVarsCircuit (K := K) n f).size = n
  | 0, _ => rfl
  | n + 1, f => congrArg (· + 1) (size_sumVarsCircuit n (fun j => f j.castSucc))

@[simp]
lemma eval_sumVarsCircuit {K V : Type*} [CommRing K] :
    (n : ℕ) → (f : Fin n → V) →
      (sumVarsCircuit (K := K) n f).eval = ∑ i : Fin n, MvPolynomial.X (f i)
  | 0, _ => by simp [sumVarsCircuit, ArithmeticCircuit.eval]
  | n + 1, f => by
      have ih := eval_sumVarsCircuit (K := K) n (fun j => f j.castSucc)
      dsimp [ArithmeticCircuit.eval] at ih
      simp [sumVarsCircuit, ArithmeticCircuit.eval, GateOp.applyPoly, ih, Fin.sum_univ_castSucc]

/-- Sum of all input variables in a `Fintype` `I`, using `Fintype.card I` gates. -/
noncomputable def sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    ArithmeticCircuit K I :=
  sumVarsCircuit (Fintype.card I) (Fintype.equivFin I).symm

@[simp]
lemma size_sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (sumCircuit K I).size = Fintype.card I :=
  size_sumVarsCircuit _ _

@[simp]
lemma eval_sumCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (sumCircuit K I).eval = ∑ i : I, MvPolynomial.X i := by
  dsimp [sumCircuit]
  rw [eval_sumVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

/-- Linear combination `∑ i : Fin n, C (c i) * X (f i)` using `2 * n` gates. -/
def linearVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (Fin n → K) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _, _ => ⟨0, .nil, .inr (.inl 0)⟩
  | n + 1, c, f =>
      let prev := linearVarsCircuit n (fun j => c j.castSucc) (fun j => f j.castSucc)
      let d₁ := CircuitDag.snoc prev.dag .mul
        (.inr (.inl (c (Fin.last n)))) (.inl (f (Fin.last n)))
      let d₂ := CircuitDag.snoc d₁ .add
        (WireRef.weaken prev.output) (.inr (.inr (Fin.last prev.size)))
      ⟨prev.size + 2, d₂, .inr (.inr (Fin.last (prev.size + 1)))⟩

@[simp]
lemma size_linearVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (c : Fin n → K) → (f : Fin n → V) →
      (linearVarsCircuit n c f).size = 2 * n
  | 0, _, _ => rfl
  | n + 1, c, f => by
      change (linearVarsCircuit n (fun j => c j.castSucc) (fun j => f j.castSucc)).size + 2 =
        2 * (n + 1)
      rw [size_linearVarsCircuit n]
      omega

@[simp]
lemma eval_linearVarsCircuit {K V : Type*} [CommRing K] :
    (n : ℕ) → (c : Fin n → K) → (f : Fin n → V) →
      (linearVarsCircuit n c f).eval =
        ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X (f i)
  | 0, _, _ => by simp [linearVarsCircuit, ArithmeticCircuit.eval]
  | n + 1, c, f => by
      have ih := eval_linearVarsCircuit n (fun j => c j.castSucc) (fun j => f j.castSucc)
      dsimp [ArithmeticCircuit.eval] at ih
      simp [linearVarsCircuit, ArithmeticCircuit.eval, GateOp.applyPoly, ih, Fin.sum_univ_castSucc]

/-- Single linear form `∑ u : U, C (c u) * X u` using `2 * Fintype.card U` gates. -/
noncomputable def linearFormCircuit {K U : Type*} [CommRing K] [Fintype U]
    (c : U → K) : ArithmeticCircuit K U :=
  let e := Fintype.equivFin U
  linearVarsCircuit (Fintype.card U) (fun j => c (e.symm j)) e.symm

@[simp]
lemma size_linearFormCircuit {K U : Type*} [CommRing K] [Fintype U] (c : U → K) :
    (linearFormCircuit c).size = 2 * Fintype.card U :=
  size_linearVarsCircuit _ _ _

@[simp]
lemma eval_linearFormCircuit {K U : Type*} [CommRing K] [Fintype U] (c : U → K) :
    (linearFormCircuit c).eval = ∑ u : U, MvPolynomial.C (c u) * MvPolynomial.X u := by
  dsimp [linearFormCircuit]
  rw [eval_linearVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin U).symm _ _ (fun _ => rfl)

/-- Multi-output linear transformation `o ↦ ∑ u : U, C (M o u) * X u` using
`2 * Fintype.card O * Fintype.card U` gates. -/
noncomputable def linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) : MultiCircuit K U O :=
  (MultiCircuit.piConst (fun o : O => (linearFormCircuit (M o)).toMulti)).reindexOut
    (fun o => (o, ()))

@[simp]
lemma size_linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) :
    (linearMapCircuit M).size = 2 * Fintype.card O * Fintype.card U := by
  simp [linearMapCircuit, MultiCircuit.size_piConst, mul_comm (Fintype.card O), mul_assoc]

@[simp]
lemma eval_linearMapCircuit {K U O : Type*} [CommRing K] [Fintype U] [Fintype O]
    (M : O → U → K) (o : O) :
    (linearMapCircuit M).eval o = ∑ u : U, MvPolynomial.C (M o u) * MvPolynomial.X u := by
  simp [linearMapCircuit]

/-- Bilinear inner product `∑ i : Fin n, X (f i) * X (g i)` using `2 * n` gates. -/
def dotVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (Fin n → V) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _, _ => ⟨0, .nil, .inr (.inl 0)⟩
  | n + 1, f, g =>
      let prev := dotVarsCircuit n (fun j => f j.castSucc) (fun j => g j.castSucc)
      let d₁ := CircuitDag.snoc prev.dag .mul
        (.inl (f (Fin.last n))) (.inl (g (Fin.last n)))
      let d₂ := CircuitDag.snoc d₁ .add
        (WireRef.weaken prev.output) (.inr (.inr (Fin.last prev.size)))
      ⟨prev.size + 2, d₂, .inr (.inr (Fin.last (prev.size + 1)))⟩

@[simp]
lemma size_dotVarsCircuit {K V : Type*} [Zero K] :
    (n : ℕ) → (f g : Fin n → V) → (dotVarsCircuit (K := K) n f g).size = 2 * n
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change (dotVarsCircuit (K := K) n (fun j => f j.castSucc) (fun j => g j.castSucc)).size + 2 =
        2 * (n + 1)
      rw [size_dotVarsCircuit n]
      omega

@[simp]
lemma eval_dotVarsCircuit {K V : Type*} [CommRing K] :
    (n : ℕ) → (f g : Fin n → V) →
      (dotVarsCircuit (K := K) n f g).eval =
        ∑ i : Fin n, MvPolynomial.X (f i) * MvPolynomial.X (g i)
  | 0, _, _ => by simp [dotVarsCircuit, ArithmeticCircuit.eval]
  | n + 1, f, g => by
      have ih := eval_dotVarsCircuit (K := K) n (fun j => f j.castSucc) (fun j => g j.castSucc)
      dsimp [ArithmeticCircuit.eval] at ih
      simp [dotVarsCircuit, ArithmeticCircuit.eval, GateOp.applyPoly, ih, Fin.sum_univ_castSucc]

/-- Bilinear inner product `∑ i : I, X (.inl i) * X (.inr i)` using `2 * Fintype.card I` gates. -/
noncomputable def dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    ArithmeticCircuit K (I ⊕ I) :=
  let e := Fintype.equivFin I
  dotVarsCircuit (Fintype.card I) (fun j => .inl (e.symm j)) (fun j => .inr (e.symm j))

@[simp]
lemma size_dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (dotProductCircuit K I).size = 2 * Fintype.card I :=
  size_dotVarsCircuit _ _ _

@[simp]
lemma eval_dotProductCircuit (K I : Type*) [CommRing K] [Fintype I] :
    (dotProductCircuit K I).eval =
      ∑ i : I, MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) := by
  dsimp [dotProductCircuit]
  rw [eval_dotVarsCircuit]
  exact Fintype.sum_equiv (Fintype.equivFin I).symm _ _ (fun _ => rfl)

/-- Scaled monomial `C c * ∏ i : Fin n, X (f i)` using `n` multiplication gates. -/
def scaledProdVarsCircuit {K V : Type*} (c : K) :
    (n : ℕ) → (Fin n → V) → ArithmeticCircuit K V
  | 0, _ => ⟨0, .nil, .inr (.inl c)⟩
  | n + 1, f =>
      let prev := scaledProdVarsCircuit c n (fun j => f j.castSucc)
      ⟨prev.size + 1,
       .snoc prev.dag .mul prev.output (.inl (f (Fin.last n))),
       .inr (.inr (Fin.last prev.size))⟩

@[simp]
lemma size_scaledProdVarsCircuit {K V : Type*} (c : K) :
    (n : ℕ) → (f : Fin n → V) → (scaledProdVarsCircuit c n f).size = n
  | 0, _ => rfl
  | n + 1, f => congrArg (· + 1) (size_scaledProdVarsCircuit c n (fun j => f j.castSucc))

@[simp]
lemma eval_scaledProdVarsCircuit {K V : Type*} [CommRing K] (c : K) :
    (n : ℕ) → (f : Fin n → V) →
      (scaledProdVarsCircuit c n f).eval =
        MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X (f i)
  | 0, _ => by simp [scaledProdVarsCircuit, ArithmeticCircuit.eval]
  | n + 1, f => by
      have ih := eval_scaledProdVarsCircuit c n (fun j => f j.castSucc)
      dsimp [ArithmeticCircuit.eval] at ih
      simp [scaledProdVarsCircuit, ArithmeticCircuit.eval, GateOp.applyPoly, ih,
        Fin.prod_univ_castSucc, mul_assoc]

/-! ## Formal tensor coefficient polynomials and asymptotic circuit complexity -/

/-- Set-multilinear formal coefficient polynomial of a tensor `T : (∀ i : S, A i) → K`
(Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def coeffPoly {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    MvPolynomial (Σ i : S, A i) K :=
  ∑ a : (∀ i, A i), MvPolynomial.C (T a) * ∏ i : S, MvPolynomial.X ⟨i, a i⟩

/-- `N`-fold Kronecker power `T^{⊗_K N}` of a tensor `T : (∀ i : S, A i) → K`. -/
def kroneckerPower {K S : Type*} [CommSemiring K] {A : S → Type*}
    (T : (∀ i, A i) → K) (N : ℕ) : (∀ i, Fin N → A i) → K :=
  fun a => ∏ l : Fin N, T (fun i => a i l)

/-- Minimum number of binary `{+, -, ×}` gates in a division-free arithmetic circuit computing the
formal polynomial `p : MvPolynomial V K`. -/
noncomputable def polyCircuitSize {K V : Type*} [CommRing K]
    (p : MvPolynomial V K) : ℕ :=
  sInf {s : ℕ | ∃ C : ArithmeticCircuit K V, C.size = s ∧ C.eval = p}

/-- Minimum division-free arithmetic circuit size `C_K(T)` computing `coeffPoly T`. -/
noncomputable def circuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℕ :=
  polyCircuitSize (coeffPoly T)

/-- Normalized `N`-th root `(C_K(T^{⊗_K N}))^(1 / N)` of the division-free circuit size of the
`N`-th Kronecker power. -/
noncomputable def circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) (N : ℕ) : ℝ :=
  (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))

/-- Asymptotic division-free arithmetic circuit size
`C̃_K(T) = limsup_{N → ∞} C_K(T^{⊗_K N})^(1 / N)` (Zhou `arXiv:2611.38525v3`, Definition 2.16). -/
noncomputable def asymptoticCircuitSize {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) : ℝ :=
  Filter.limsup (circuitRoot T) Filter.atTop

/-! ## Soundness, existence, functoriality, and boundedness of `asymptoticCircuitSize` -/

/-- Every formal multivariate polynomial is computed by some division-free arithmetic circuit
(ruling out `sInf ∅ = 0` vacuity in `polyCircuitSize`). -/
theorem exists_circuit_eval {K V : Type*} [CommRing K] (p : MvPolynomial V K) :
    ∃ C : ArithmeticCircuit K V, C.eval = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      exact ⟨⟨0, .nil, .inr (.inl c)⟩, rfl⟩
  | add p q ihp ihq =>
      obtain ⟨Cp, hp⟩ := ihp
      obtain ⟨Cq, hq⟩ := ihq
      let P := Cp.toMulti.pair Cq.toMulti
      refine ⟨⟨P.size + 1, .snoc P.dag .add (P.outs (.inl ())) (P.outs (.inr ())),
        .inr (.inr (Fin.last P.size))⟩, ?_⟩
      dsimp [ArithmeticCircuit.eval]
      rw [evalWire_last]
      change (GateOp.add).applyPoly (P.eval (.inl ())) (P.eval (.inr ())) = p + q
      simp [P, GateOp.applyPoly, hp, hq]
  | mul_X p v ih =>
      obtain ⟨Cp, hp⟩ := ih
      dsimp [ArithmeticCircuit.eval] at hp
      refine ⟨⟨Cp.size + 1, .snoc Cp.dag .mul Cp.output (.inl v),
        .inr (.inr (Fin.last Cp.size))⟩, ?_⟩
      simp [ArithmeticCircuit.eval, GateOp.applyPoly, hp]

lemma polyCircuitSize_le_of_circuit {K V : Type*} [CommRing K]
    {p : MvPolynomial V K} (C : ArithmeticCircuit K V) (h : C.eval = p) :
    polyCircuitSize p ≤ C.size :=
  Nat.sInf_le ⟨C, rfl, h⟩

lemma exists_optimal_circuit {K V : Type*} [CommRing K] (p : MvPolynomial V K) :
    ∃ C : ArithmeticCircuit K V, C.size = polyCircuitSize p ∧ C.eval = p := by
  obtain ⟨C₀, h₀⟩ := exists_circuit_eval p
  exact Nat.sInf_mem (s := {s : ℕ | ∃ C : ArithmeticCircuit K V, C.size = s ∧ C.eval = p})
    ⟨C₀.size, C₀, rfl, h₀⟩

@[simp]
lemma polyCircuitSize_const {K V : Type*} [CommRing K] (c : K) :
    polyCircuitSize (MvPolynomial.C c : MvPolynomial V K) = 0 :=
  Nat.eq_zero_of_le_zero (polyCircuitSize_le_of_circuit ⟨0, .nil, .inr (.inl c)⟩ rfl)

@[simp]
lemma coeffPoly_zero {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] :
    coeffPoly (0 : (∀ i, A i) → K) = 0 := by
  simp [coeffPoly]

@[simp]
lemma circuitSize_zero {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] :
    circuitSize (0 : (∀ i, A i) → K) = 0 := by
  simpa [circuitSize, coeffPoly_zero] using polyCircuitSize_const (V := Σ i : S, A i) (0 : K)

/-- Substituting variables and constants at the leaves of a circuit adds zero gates. -/
lemma polyCircuitSize_bind₁_leaves {K U V : Type*} [CommRing K]
    (σ : U → V ⊕ K) (p : MvPolynomial U K) :
    polyCircuitSize
      (MvPolynomial.bind₁ (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u)) p) ≤
    polyCircuitSize p := by
  obtain ⟨C, hs, he⟩ := exists_optimal_circuit p
  let M := (MultiCircuit.ofLeaves σ).splice C.toMulti
  refine (polyCircuitSize_le_of_circuit (M.toSingle ()) ?_).trans ?_
  · simp only [MultiCircuit.eval_toSingle, M, MultiCircuit.eval_splice,
      ArithmeticCircuit.eval_toMulti, he]
    rw [show (MultiCircuit.ofLeaves σ).eval =
      (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (σ u)) from
      funext (MultiCircuit.eval_ofLeaves σ)]
  · simp [M, hs]

lemma polyCircuitSize_rename_le {K U V : Type*} [CommRing K]
    (f : U → V) (p : MvPolynomial U K) :
    polyCircuitSize (MvPolynomial.rename f p) ≤ polyCircuitSize p := by
  have hbind :
      MvPolynomial.rename f p =
        MvPolynomial.bind₁
          (fun u => Sum.elim MvPolynomial.X MvPolynomial.C (Sum.inl (f u) : V ⊕ K)) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add q r ihq ihr => simp [ihq, ihr]
    | mul_X q u ihq => simp [ihq]
  rw [hbind]
  exact polyCircuitSize_bind₁_leaves (fun u => .inl (f u)) p

/-- Renaming variables along a bijection preserves `polyCircuitSize`. -/
lemma polyCircuitSize_renameEquiv {K U V : Type*} [CommRing K]
    (e : U ≃ V) (p : MvPolynomial U K) :
    polyCircuitSize (MvPolynomial.rename e p) = polyCircuitSize p := by
  refine le_antisymm (polyCircuitSize_rename_le e p) ?_
  have hinv : MvPolynomial.rename e.symm (MvPolynomial.rename e p) = p := by
    rw [MvPolynomial.rename_rename, e.symm_comp_self, MvPolynomial.rename_id]
    rfl
  simpa [hinv] using polyCircuitSize_rename_le e.symm (MvPolynomial.rename e p)

/-- Multiplying a formal polynomial by a scalar constant adds at most one gate. -/
lemma polyCircuitSize_C_mul_le {K V : Type*} [CommRing K]
    (c : K) (p : MvPolynomial V K) :
    polyCircuitSize (MvPolynomial.C c * p) ≤ polyCircuitSize p + 1 := by
  obtain ⟨C, hs, he⟩ := exists_optimal_circuit p
  dsimp [ArithmeticCircuit.eval] at he
  let C' : ArithmeticCircuit K V :=
    ⟨C.size + 1, .snoc C.dag .mul (.inr (.inl c)) C.output, .inr (.inr (Fin.last C.size))⟩
  refine (polyCircuitSize_le_of_circuit C' ?_).trans ?_
  · simp [C', ArithmeticCircuit.eval, GateOp.applyPoly, he]
  · simp [C', hs]

/-- Naive term-by-term circuit computing `coeffPoly T` in `(card S + 1) * ∏ i, card (A i)` gates. -/
lemma circuitSize_le_naive {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    circuitSize T ≤ (Fintype.card S + 1) * Fintype.card (∀ i, A i) := by
  let eS := Fintype.equivFin S
  let term (a : ∀ i, A i) : MultiCircuit K (Σ i : S, A i) Unit :=
    (scaledProdVarsCircuit (T a) (Fintype.card S)
      (fun j => ⟨eS.symm j, a (eS.symm j)⟩)).toMulti
  let allTerms : MultiCircuit K (Σ i : S, A i) (∀ i, A i) :=
    (MultiCircuit.piConst term).reindexOut (fun a => (a, ()))
  let total := allTerms.splice (sumCircuit K (∀ i, A i)).toMulti
  refine (polyCircuitSize_le_of_circuit (total.toSingle ()) ?_).trans ?_
  · simp only [MultiCircuit.eval_toSingle, total, MultiCircuit.eval_splice,
      ArithmeticCircuit.eval_toMulti, eval_sumCircuit, map_sum, MvPolynomial.bind₁_X_right]
    dsimp [allTerms, term]
    simp only [MultiCircuit.eval_piConst,
      ArithmeticCircuit.eval_toMulti, eval_scaledProdVarsCircuit]
    unfold coeffPoly
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    exact Fintype.prod_equiv eS.symm _ _ (fun _ => rfl)
  · dsimp [MultiCircuit.toSingle, total, allTerms, term]
    rw [MultiCircuit.size_splice, MultiCircuit.size_reindexOut, MultiCircuit.size_piConst,
      ArithmeticCircuit.size_toMulti, size_sumCircuit]
    simp only [ArithmeticCircuit.size_toMulti, size_scaledProdVarsCircuit, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    exact le_of_eq (by ring)

lemma circuitRoot_nonneg {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) (N : ℕ) :
    0 ≤ circuitRoot T N := by
  unfold circuitRoot
  positivity

lemma isCoboundedUnder_circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (circuitRoot T) :=
  Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
    (Eventually.of_forall (circuitRoot_nonneg T))

/-- `circuitRoot T N` is eventually bounded above, so `asymptoticCircuitSize T` is always the
true `limsup` in `ℝ` (never `sInf ∅`). -/
theorem isBoundedUnder_circuitRoot {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (circuitRoot T) := by
  let M : ℝ := ((Fintype.card S + 1 : ℕ) : ℝ) * ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) + 1
  refine ⟨M, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnaive := circuitSize_le_naive (kroneckerPower T N)
  have hcard :
      Fintype.card (∀ i : S, Fin N → A i) = (∏ i : S, Fintype.card (A i)) ^ N := by
    simp [Fintype.card_pi, Finset.prod_pow]
  rw [hcard] at hnaive
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    linarith [show (0 : ℝ) ≤ ((Fintype.card S + 1 : ℕ) : ℝ) *
      ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) by positivity]
  have hpow : (circuitSize (kroneckerPower T N) : ℝ) ≤ M ^ N := by
    have h1 : (circuitSize (kroneckerPower T N) : ℝ) ≤
        ((Fintype.card S + 1 : ℕ) : ℝ) *
          (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ N) := by
      exact_mod_cast hnaive
    have hbase : ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ≤ M := by
      dsimp [M]
      have hS1 : (1 : ℝ) ≤ ((Fintype.card S + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Fintype.card S)
      nlinarith [show (0 : ℝ) ≤ ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) by positivity]
    by_cases h0 : (∏ i : S, Fintype.card (A i)) = 0
    · have hN0 : N ≠ 0 := by omega
      rw [h0, Nat.cast_zero, zero_pow hN0, mul_zero] at h1
      exact h1.trans (pow_nonneg (by linarith) N)
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      rw [pow_succ']
      calc
        (circuitSize (kroneckerPower T (k + 1)) : ℝ)
            ≤ ((Fintype.card S + 1 : ℕ) : ℝ) *
                (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ (k + 1)) := h1
        _ ≤ (((Fintype.card S + 1 : ℕ) : ℝ) *
              ((∏ i : S, Fintype.card (A i) : ℕ) : ℝ)) *
              (((∏ i : S, Fintype.card (A i) : ℕ) : ℝ) ^ k) := by ring_nf; rfl
        _ ≤ M * (M ^ k) := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hbase k)
              (by positivity) (by linarith)
            dsimp [M]
            linarith
  unfold circuitRoot
  calc
    (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))
        ≤ (M ^ N) ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = M := by
        rw [← Real.rpow_natCast_mul (by linarith), mul_one_div_cancel hNpos.ne', Real.rpow_one]

/-- Criterion for bounding `asymptoticCircuitSize T` from eventual power bounds on
`circuitSize (kroneckerPower T N)`. -/
theorem asymptoticCircuitSize_le_of_eventually_pow {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ B' : ℝ, B < B' → ∀ᶠ N : ℕ in Filter.atTop,
      (circuitSize (kroneckerPower T N) : ℝ) ≤ B' ^ N) :
    asymptoticCircuitSize T ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB' : B < B + ε := by linarith
  have hpos : 0 < B + ε := by linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, circuitRoot T N ≤ B + ε := by
    filter_upwards [Filter.eventually_gt_atTop 0, h (B + ε) hB'] with N hN hle
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    unfold circuitRoot
    calc
      (circuitSize (kroneckerPower T N) : ℝ) ^ (1 / (N : ℝ))
          ≤ ((B + ε) ^ N) ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = B + ε := by
          rw [← Real.rpow_natCast_mul hpos.le, mul_one_div_cancel hNr.ne', Real.rpow_one]
  exact Filter.limsup_le_of_le (isCoboundedUnder_circuitRoot T) hev

lemma asymptoticCircuitSize_nonneg {K S : Type*} [CommRing K] [Fintype S]
    {A : S → Type*} [∀ i, Fintype (A i)] (T : (∀ i, A i) → K) :
    0 ≤ asymptoticCircuitSize T :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (circuitRoot_nonneg T))
    (isBoundedUnder_circuitRoot T)

end TruthMines.TetrahedronCircuitExponent
