module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Specialization
public import TruthMines.Core.Complexity.ArithmeticCircuit.Universal.Degree
public import TruthMines.Core.Complexity.ArithmeticCircuit.Valiant

/-!
# A universal VNP family

The bounded-degree universal circuit yields a complete VP generator by
scalar specialization. Its Boolean sum is VNP-complete under polynomial
projections. The family index encodes the four actual budgets by the standard
polynomial pairing of natural numbers, so there are exactly the required
witness bits: no divisions by powers of two and no characteristic restrictions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree.Universal

open scoped BigOperators Classical
open MvPolynomial
open Valiant

universe u v
variable (K : Type u) [Field K]

/-- The finite resource budget for one instance of the universal family. -/
structure Budget where
  inputs : ℕ
  witnesses : ℕ
  gates : ℕ
  degree : ℕ

namespace Budget

def encode (b : Budget) : ℕ :=
  Nat.pair b.inputs (Nat.pair b.witnesses (Nat.pair b.gates b.degree))

def decode (n : ℕ) : Budget :=
  ⟨(Nat.unpair n).1, (Nat.unpair (Nat.unpair n).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2⟩

@[simp] theorem decode_encode (b : Budget) : decode (encode b) = b := by
  cases b
  simp [encode, decode]

theorem inputs_le (n : ℕ) : (decode n).inputs ≤ n := Nat.unpair_left_le n

theorem witnesses_le (n : ℕ) : (decode n).witnesses ≤ n :=
  (Nat.unpair_left_le _).trans (Nat.unpair_right_le _)

theorem gates_le (n : ℕ) : (decode n).gates ≤ n :=
  (Nat.unpair_left_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

theorem degree_le (n : ℕ) : (decode n).degree ≤ n :=
  (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

abbrev InputVars (b : Budget) := Fin b.inputs ⊕ Fin b.witnesses

abbrev CircuitSlots (b : Budget) := GateSlots b.InputVars b.gates

abbrev ParamVars (b : Budget) := Parameters b.InputVars b.CircuitSlots b.degree

abbrev PublicVars (b : Budget) := Fin b.inputs ⊕ b.ParamVars

/-- Move the witness block to the last summand; the universal coefficient
parameters remain ordinary variables of the exponential-sum family. -/
def rearrange (b : Budget) :
    Vars b.InputVars b.CircuitSlots b.degree → b.PublicVars ⊕ Fin b.witnesses
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr z) => .inr z
  | .inr a => .inl (.inr a)

noncomputable def verifier (b : Budget) :
    ArithmeticCircuit K (b.PublicVars ⊕ Fin b.witnesses) :=
  projectCircuit (fun x => .inl (b.rearrange x))
      (circuit K b.InputVars b.CircuitSlots b.degree (outputSlot b.InputVars b.gates))

noncomputable def polynomial (b : Budget) : MvPolynomial b.PublicVars K :=
  booleanSum (b.verifier K).eval

/-- The public variables and the verifier variables are both polynomial in
the single paired index. -/
theorem verifierVarsBound :
    PolyBound (fun n => Fintype.card ((decode n).PublicVars ⊕ Fin (decode n).witnesses)) := by
  let v (n : ℕ) := (decode n).inputs
  let w (n : ℕ) := (decode n).witnesses
  let s (n : ℕ) := (decode n).gates
  let d (n : ℕ) := (decode n).degree
  have hv : PolyBound v := PolyBound.index.of_le inputs_le
  have hw : PolyBound w := PolyBound.index.of_le witnesses_le
  have hs : PolyBound s := PolyBound.index.of_le gates_le
  have hd : PolyBound d := PolyBound.index.of_le degree_le
  let i (n : ℕ) := v n + w n
  let j (n : ℕ) := i n + (s n + 1)
  let e (n : ℕ) := d n + 1
  have hi : PolyBound i := hv.add hw
  have hj : PolyBound j := hi.add (hs.add (PolyBound.const 1))
  have he : PolyBound e := hd.add (PolyBound.const 1)
  have hp : PolyBound (fun n => j n + (j n * i n + e n * (j n * (e n * (j n * j n))))) :=
    hj.add ((hj.mul hi).add (he.mul (hj.mul (he.mul (hj.mul hj)))))
  simpa [v, w, s, d, i, j, e, PublicVars, ParamVars, CircuitSlots, GateSlots, InputVars,
    Parameters] using (hv.add hp).add hw

theorem verifierSizeBound : PolyBound (fun n => ((decode n).verifier K).size) := by
  let v (n : ℕ) := (decode n).inputs
  let w (n : ℕ) := (decode n).witnesses
  let s (n : ℕ) := (decode n).gates
  let d (n : ℕ) := (decode n).degree
  have hi : PolyBound (fun n => v n + w n) :=
    (PolyBound.index.of_le inputs_le).add (PolyBound.index.of_le witnesses_le)
  have hj : PolyBound (fun n => v n + w n + (s n + 1)) :=
    hi.add ((PolyBound.index.of_le gates_le).add (PolyBound.const 1))
  have hd : PolyBound d := PolyBound.index.of_le degree_le
  have he : PolyBound (fun n => d n + 1) := hd.add (PolyBound.const 1)
  have hslot : PolyBound (fun n => Fintype.card (Slots (decode n).CircuitSlots (d n))) := by
    simpa [v, w, s, Slots, CircuitSlots, GateSlots, InputVars] using hj.mul he
  have hterm : PolyBound (fun n => Fintype.card (Terms (decode n).CircuitSlots (d n))) := by
    simpa [v, w, s, Terms, CircuitSlots, GateSlots, InputVars] using he.mul (hj.mul hj)
  have hi' : PolyBound (fun n => Fintype.card (decode n).InputVars) := by
    simpa [v,w, InputVars] using hi
  have H := (hd.mul (hslot.mul (((PolyBound.const 2).mul hi').add
    ((PolyBound.const 4).mul hterm)))).add he
  refine H.of_le fun n => ?_
  rw [verifier, projectCircuit_size]
  exact circuit_size K _ _ _ _

theorem verifierDegreeBound :
    PolyBound (fun n => ((decode n).verifier K).eval.totalDegree) := by
  have hd : PolyBound (fun n => (decode n).degree) :=
    PolyBound.index.of_le degree_le
  refine (((PolyBound.const 3).mul hd).add (PolyBound.const 1)).of_le fun n => ?_
  rw [verifier, projectCircuit_eval]
  exact (project_degree _ _).trans (circuit_totalDegree K _ _ _ _)

end Budget

/-- The exact universal VNP polynomial family, with the coefficient parameters
among its ordinary variables. -/
noncomputable def universalFamily : Family.{u,0} K where
  vars n := (Budget.decode n).PublicVars
  poly n := (Budget.decode n).polynomial K

/-- Before the Boolean sum, the universal verifier itself is a VP family. -/
noncomputable def universalVPFamily : Family.{u,0} K :=
  verifierFamily (universalFamily K) (fun n => (Budget.decode n).witnesses)
    (fun n => ((Budget.decode n).verifier K).eval)

theorem universalVPFamily_mem : VP (universalVPFamily K) :=
  ⟨Budget.verifierVarsBound, Budget.verifierDegreeBound K,
    fun n => (Budget.decode n).verifier K, fun n => rfl, Budget.verifierSizeBound K⟩

/-- The universal family is genuinely in VNP over every field. -/
theorem universalFamily_mem : VNP (universalFamily K) :=
  ⟨fun n => (Budget.decode n).witnesses, fun n => ((Budget.decode n).verifier K).eval,
    universalVPFamily_mem K, fun n => rfl⟩

variable {K}

/-- Specialization is precisely the variable-or-constant projection that
leaves the original inputs unchanged. -/
private theorem specialize_project {V J : Type*} {d : ℕ}
    (a : Parameters V J d → K) (p : MvPolynomial (Vars V J d) K) :
    specialize a p = project (Sum.elim Sum.inl (fun t => Sum.inr (a t))) p := by
  rw [specialize, aeval_eq_bind₁, project]
  have h : (Sum.elim X (fun p => MvPolynomial.C (a p))) =
      (fun v : Vars V J d => Sum.elim X MvPolynomial.C
        (Sum.elim Sum.inl (fun t => Sum.inr (a t)) v)) := by
    funext v
    cases v <;> rfl
  rw [h]

/-- The universal verifier specializes to the supplied verifier while leaving
every witness indeterminate untouched. -/
theorem verifier_projects_at {V : Type v} [Fintype V] {r : ℕ}
    (C₀ : ArithmeticCircuit K (V ⊕ Fin r)) :
    let b : Budget := ⟨Fintype.card V, r, C₀.size, C₀.eval.totalDegree⟩
    ∃ σ : b.PublicVars → V ⊕ K,
      project (witnessProjection r σ) (b.verifier K).eval = C₀.eval := by
  let b : Budget := ⟨Fintype.card V, r, C₀.size, C₀.eval.totalDegree⟩
  let e : V ≃ Fin b.inputs := Fintype.equivFin V
  let forward : V ⊕ Fin r → b.InputVars ⊕ K :=
    Sum.elim (fun x => .inl (.inl (e x))) (fun z => .inl (.inr z))
  let D := projectCircuit forward C₀
  have hs : D.size ≤ b.gates := by simp [D, b]
  have hd : D.eval.totalDegree ≤ b.degree := by
    rw [D, projectCircuit_eval]
    exact project_degree _ _
  let a := parametersOf D hs b.degree
  let raw := circuit K b.InputVars b.CircuitSlots b.degree
    (outputSlot b.InputVars b.gates)
  have ha : specialize a raw.eval = D.eval := specializes D hs hd
  let σ : b.PublicVars → V ⊕ K :=
    Sum.elim (fun x => .inl (e.symm x)) (fun p => .inr (a p))
  let back : b.InputVars → (V ⊕ Fin r) ⊕ K :=
    Sum.elim (fun x => .inl (.inl (e.symm x))) (fun z => .inl (.inr z))
  refine ⟨σ, ?_⟩
  calc
    _ = project back (specialize a raw.eval) := by
      rw [Budget.verifier, projectCircuit_eval, project_comp, specialize_project, project_comp]
      apply congrArg (fun π => project π raw.eval)
      funext x
      rcases x with (x | w) | p <;> rfl
    _ = project back D.eval := by rw [ha]
    _ = C₀.eval := by
      rw [D, projectCircuit_eval, project_comp]
      trans project (fun x => Sum.inl x) C₀.eval
      · apply congrArg (fun π => project π C₀.eval)
        funext x
        rcases x with x | j
        · simp [forward, back]
        · rfl
      · rw [project_rename]
        exact rename_id_apply _

/-- One Boolean sum of a concrete verifier reduces to the universal family
at exactly its resource index. This is a formal polynomial equality. -/
theorem projects_at {V : Type v} [Fintype V] {r : ℕ}
    (C₀ : ArithmeticCircuit K (V ⊕ Fin r)) :
    let b : Budget := ⟨Fintype.card V, r, C₀.size, C₀.eval.totalDegree⟩
    ∃ σ : (universalFamily K).vars b.encode → V ⊕ K,
      project σ ((universalFamily K).poly b.encode) = booleanSum C₀.eval := by
  let b : Budget := ⟨Fintype.card V, r, C₀.size, C₀.eval.totalDegree⟩
  change ∃ σ : (Budget.decode b.encode).PublicVars → V ⊕ K,
      project σ ((Budget.decode b.encode).polynomial K) = booleanSum C₀.eval
  rw [Budget.decode_encode]
  obtain ⟨σ, h⟩ := verifier_projects_at C₀
  refine ⟨σ, ?_⟩
  rw [Budget.polynomial, ← booleanSum_project, h]

/-- Every VNP family is a polynomial projection of the universal VNP family,
with no uniformity or characteristic assumptions beyond the standard class
definition. -/
theorem universalFamily_complete (f : Family.{u,v} K) (h : VNP f) :
    PProjects f (universalFamily K) := by
  have hv := VNP.varBound h
  obtain ⟨r, g, hg, he⟩ := h
  obtain ⟨hvars, hd, C₀, hc, hs⟩ := hg
  have hr : PolyBound r := hvars.of_le fun n => by
    have hcard : Fintype.card (Fin (r n)) ≤ Fintype.card ((verifierFamily f r g).vars n) :=
      Fintype.card_le_of_injective
        (Sum.inr : Fin (r n) → (verifierFamily f r g).vars n) Sum.inr_injective
    simpa only [Fintype.card_fin] using hcard
  let b (n : ℕ) : Budget := ⟨Fintype.card (f.vars n), r n, (C₀ n).size,
    (C₀ n).eval.totalDegree⟩
  have hd' : PolyBound (fun n => (C₀ n).eval.totalDegree) := hd.of_le fun n => by
    simp only [hc, le_refl]
  have hb : PolyBound (fun n => (b n).encode) :=
    hv.pair (hr.pair (hs.pair hd'))
  have one (n : ℕ) : ∃ σ : (universalFamily K).vars (b n).encode → f.vars n ⊕ K,
      project σ ((universalFamily K).poly (b n).encode) = f.poly n := by
    have hc' : (C₀ n).eval = g n := hc n
    rw [← he, ← hc']
    exact projects_at (C₀ n)
  exact ⟨fun n => (b n).encode, hb, fun n => Classical.choose (one n),
    fun n => Classical.choose_spec (one n)⟩

/-- The unsummed universal verifier is also complete for VP. -/
theorem universalVPFamily_complete (f : Family.{u,v} K) (h : VP f) :
    PProjects f (universalVPFamily K) := by
  obtain ⟨hv, hd, C₀, hc, hs⟩ := h
  let D (n : ℕ) : ArithmeticCircuit K (f.vars n ⊕ Fin 0) :=
    projectCircuit (fun x : f.vars n => Sum.inl (Sum.inl x)) (C₀ n)
  have hsize : PolyBound (fun n => (D n).size) := hs.of_le fun n => by simp [D]
  have hdegree : PolyBound (fun n => (D n).eval.totalDegree) := hd.of_le fun n => by
    simp only [D, projectCircuit_eval, ← hc]
    exact project_degree _ _
  let b (n : ℕ) : Budget := ⟨Fintype.card (f.vars n), 0, (D n).size, (D n).eval.totalDegree⟩
  have hb : PolyBound (fun n => (b n).encode) :=
    hv.pair ((PolyBound.const 0).pair (hsize.pair hdegree))
  have one (n : ℕ) : ∃ σ : (universalVPFamily K).vars (b n).encode → f.vars n ⊕ K,
      project σ ((universalVPFamily K).poly (b n).encode) = f.poly n := by
    change ∃ σ : (Budget.decode (b n).encode).PublicVars ⊕ Fin (Budget.decode (b n).encode).witnesses
        → f.vars n ⊕ K,
      project σ ((Budget.decode (b n).encode).verifier K).eval = f.poly n
    rw [Budget.decode_encode]
    obtain ⟨σ, hσ⟩ := verifier_projects_at (D n)
    let drop : f.vars n ⊕ Fin 0 → f.vars n ⊕ K := Sum.elim Sum.inl Fin.elim0
    refine ⟨fun x => Sum.elim drop Sum.inr (witnessProjection 0 σ x), ?_⟩
    rw [← project_comp, hσ]
    simp only [D, projectCircuit_eval, project_comp]
    change project (fun x => Sum.inl x) (C₀ n).eval = f.poly n
    rw [project_rename, rename_id_apply, hc]
  exact ⟨fun n => (b n).encode, hb, fun n => Classical.choose (one n),
    fun n => Classical.choose_spec (one n)⟩

theorem universalVPFamily_isComplete : VPComplete (universalVPFamily K) :=
  ⟨universalVPFamily_mem K, universalVPFamily_complete⟩

/-- Membership and hardness in the standard VNP-completeness predicate. -/
theorem universalFamily_isComplete : VNPComplete (universalFamily K) :=
  ⟨universalFamily_mem K, universalFamily_complete⟩

/-- Valiant class equality is equivalent to polynomial-size exact circuits for
the single universal VNP family. -/
theorem equality_iff_universal_VP :
    (∀ f : Family.{u,0} K, VP f ↔ VNP f) ↔ VP (universalFamily K) := by
  constructor
  · intro h
    exact (h _).mpr (universalFamily_mem K)
  · intro h f
    exact ⟨VP.inVNP, fun hf => VP.of_projection h (VNP.varBound hf) (universalFamily_complete f hf)⟩

end TruthMines.Core.Complexity.DivisionFree.Universal
