module

public import TruthMines.Core.Complexity.ArithmeticCircuit.FieldExpression.Templates

/-!
# Packing independently constructed ports on one array

Each input to the finite packing theorem is a real suffix construction that
can start after any earlier suffix. Appending the suffixes adds their gate
counts but does not serialize the independent clocks, and a retained port is
lifted instead of copying the circuit computing it.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression

variable {K V O O' : Type*} [CommRing K] {m : ℕ} {d : CircuitDag K V m}

/-- A family of actual output registers on a common prefix-preserving suffix,
with their formal values, syntactic tags, and certified resource bounds. -/
structure Pack (d : CircuitDag K V m) (f : O → MvPolynomial V K) (k : O → Kind) (w t : ℕ) where
  ext : SimpleExt d
  get : O → Reg ext.dag
  value : ∀ i, (get i).value = f i
  kind : ∀ i, (get i).kind = k i
  ready : ∀ i, (get i).time ≤ t
  cost : ext.size ≤ m+w
  span : horizon ext.dag ≤ max (horizon d) t

variable {f : O → MvPolynomial V K} {k : O → Kind} {w u t s : ℕ}

def Pack.relax (P : Pack d f k w t) (hw : w ≤ s) (ht : t ≤ u) : Pack d f k s u :=
  {P with ready := fun i => (P.ready i).trans ht,
          cost := P.cost.trans (Nat.add_le_add_left hw _),
          span := P.span.trans (max_le_max_left _ ht)}

def Pack.index (P : Pack d f k w t) (ρ : O' → O) :
    Pack d (f ∘ ρ) (k ∘ ρ) w t :=
  {P with get := P.get ∘ ρ, value := fun i => P.value (ρ i), kind := fun i => P.kind (ρ i),
          ready := fun i => P.ready (ρ i)}

/-- A deliberately generic tag is permitted even for an accidentally constant
wire. No gate, value, or actual arrival time changes. -/
def Pack.unmark (P : Pack d f k w t) : Pack d f (fun _ => .general) w t :=
  {P with get := fun i => (P.get i).unmark, kind := fun _ => rfl}

/-- Add a preceding already-built suffix to a block based on its result.
Work adds, but the given deadlines are parallel bounds measured from tick zero. -/
def Pack.withPrefix {O₀ : Type*} {f₀ : O₀ → MvPolynomial V K} {k₀ : O₀ → Kind}
    (P : Pack d f₀ k₀ w t) (Q : Pack P.ext.dag f k s u) :
    Pack d f k (w+s) (max t u) where
  ext := P.ext.follow Q.ext
  get := Q.get
  value := Q.value
  kind := Q.kind
  ready i := (Q.ready i).trans (le_max_right _ _)
  cost := by have hp := P.cost; have hq := Q.cost; change Q.ext.size ≤ _; omega
  span := by have hp := P.span; have hq := Q.span; change horizon Q.ext.dag ≤ _; omega

/-- Group any fixed finite number of stencils on the same gate array without
copying a prior port. Costs are added exactly as the sum of the local costs;
the common per-output ceiling is not multiplied by the number of outputs. -/
theorem pack_fin (N : ℕ) (d : CircuitDag K V m) (F : Fin N → MvPolynomial V K)
    (ks : Fin N → Kind) (C : Fin N → ℕ) (T : ℕ)
    (make : ∀ (E : SimpleExt d) (i : Fin N), Nonempty (Witness E.dag (F i) (ks i) (C i) T)) :
    Nonempty (Pack d F ks (∑ i, C i) T) := by
  induction N generalizing m d with
  | zero =>
    refine ⟨⟨SimpleExt.ident d, (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), (fun i => i.elim0), ?_, le_max_left _ _⟩⟩
    exact Nat.le_add_right _ _
  | succ N ih =>
    obtain ⟨P⟩ := make (SimpleExt.ident d) 0
    obtain ⟨Q⟩ := ih P.step.ext.dag (F ∘ Fin.succ) (ks ∘ Fin.succ) (C ∘ Fin.succ)
      (fun E i => make (P.step.ext.follow E) i.succ)
    let E := P.step.ext.follow Q.ext
    let outs : Fin (N+1) → Reg E.dag := Fin.cases (P.step.out.keep Q.ext) Q.get
    refine ⟨⟨E, outs, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i; induction i using Fin.cases with
      | zero => exact (Reg.keep_value _ _).trans P.value
      | succ i => exact Q.value i
    · intro i; induction i using Fin.cases with
      | zero => exact P.kind
      | succ i => exact Q.kind i
    · intro i; induction i using Fin.cases with
      | zero => exact (Reg.keep_time _ _).le.trans P.ready
      | succ i => exact Q.ready i
    · change Q.ext.size ≤ _
      rw [Fin.sum_univ_succ]
      have hp := P.cost; have hq := Q.cost
      change P.step.ext.size = m + C 0 at hp
      change Q.ext.size ≤ P.step.ext.size + ∑ i : Fin N, C i.succ at hq
      omega
    · change horizon Q.ext.dag ≤ _
      have hp := P.span; have hq := Q.span
      change horizon P.step.ext.dag ≤ max (horizon d) T at hp
      omega

end TruthMines.Core.Complexity.DivisionFree.Brent.FieldExpression
