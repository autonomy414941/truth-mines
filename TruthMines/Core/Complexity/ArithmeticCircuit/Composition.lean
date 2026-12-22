module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin

/-!
# Composition of division-free arithmetic circuits

Splicing, pairing, finite products, output reindexing, and weighted input combinations for the existing shared gate DAGs. The evaluation identities use substitution of formal multivariate polynomials; scalar inputs alone are not a replacement for that semantics.

Consolidated from the existing tetrahedron tensor circuit implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree

open scoped BigOperators Classical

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

end TruthMines.Core.Complexity.DivisionFree
