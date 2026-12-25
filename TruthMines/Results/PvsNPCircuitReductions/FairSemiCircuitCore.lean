module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Results.PvsNPCircuitReductions.FullBinaryCircuitFoundations

/-!
# Matrix-Free Fair Semi-Circuits, Parameter-Space Invariants, and Atomic Reductions

Develops a completely matrix-free representation of Find–Golovnev–Hirsch–Kulikov /
Mishra–Santhanam fair semi-circuits over `𝔽₂` (`FairSemiCircuit n`), together with:

1. **Homogeneous Pigeonhole Fairness Criterion (`existsUnique_auxSolution_of_homogeneousUniq`)**:
   proves via finite pigeonhole bijection on `(auxVars → ZMod 2) → (eqIds → ZMod 2)` that unique
   solvability of the `𝔽₂`-affine equation layer (`|eqIds| = |auxVars|`) is equivalent to trivial
   homogeneous kernel, completely eliminating determinant/cofactor boilerplate.
2. **Unused-Input-Aware Initial Embedding (`FairSemiCircuit.ofFullBinaryCircuit`)**: embeds any
   unrestricted `C : FullBinaryCircuit n` into an initial valid fair semi-circuit with
   potential `W₀ ≤ C.numGates + 5 * (n - C.syntacticUnusedInputs.card)`.
3. **Subspace Trivialization Lemma (`constant_on_subspace_of_simple_output`)**: proves that if
   `a ≥ d + 1` and the output is either in the affine layer or a single gate reading the affine
   layer, then the circuit is constant on a `d`-dimensional affine subspace of `𝔽₂ⁿ`.
4. **Atomic Potential-Decreasing Reductions & Parameter Transformations**: proves validity,
   semantic preservation on `Z(P)`, and potential/measure bounds for gate/equation deletions,
   moving affine gates into the affine layer, affine parameter-auxiliary swap (`AR`), unpaired
   fixing (`UF`), paired fixing (`PF`), in-place parameter complementation, and pair creation (`PC`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.Results.PvsNPCircuitReductions

/-- A fan-in-two gate in the acyclic part of a `FairSemiCircuit`, where `none` denotes the constant
`0` wire and `some v` denotes internal variable `v : ℕ`. -/
structure SemiGate where
  op : ZMod 2 → ZMod 2 → ZMod 2
  left : Option ℕ
  right : Option ℕ

/-- Output pin of a `FairSemiCircuit`: constant `0 + neg` (`wire = none`) or `v + neg`
(`wire = some v`). -/
structure SemiOutput where
  wire : Option ℕ
  neg : ZMod 2

/-- Matrix-free fair semi-circuit state over `𝔽₂` parameterizing an injective affine map into
`𝔽₂ⁿ` with disjoint parameter pairs, a uniquely solvable `≤ 3`-term affine system, and a
topologically ordered acyclic `B₂`-gate DAG. -/
structure FairSemiCircuit (n : ℕ) where
  params : Finset ℕ
  pairedVars : Finset ℕ
  partner : ℕ → ℕ
  auxVars : Finset ℕ
  eqIds : Finset ℕ
  eqTerms : ℕ → Finset ℕ
  eqRhs : ℕ → ZMod 2
  gateVars : Finset ℕ
  gates : ℕ → SemiGate
  topo : ℕ → ℕ
  output : SemiOutput
  phiConst : Fin n → ZMod 2
  phiCoeff : ℕ → (Fin n → ZMod 2)
  disj_params_aux : Disjoint params auxVars
  disj_params_gates : Disjoint params gateVars
  disj_aux_gates : Disjoint auxVars gateVars
  paired_sub : pairedVars ⊆ params
  partner_mem : ∀ p ∈ pairedVars, partner p ∈ pairedVars
  partner_invol : ∀ p ∈ pairedVars, partner (partner p) = p
  partner_ne : ∀ p ∈ pairedVars, partner p ≠ p
  eq_card : eqIds.card = auxVars.card
  eqTerms_sub : ∀ e ∈ eqIds, eqTerms e ⊆ params ∪ auxVars
  eqTerms_card : ∀ e ∈ eqIds, (eqTerms e).card ≤ 3
  homog_uniq :
    ∀ v : ℕ → ZMod 2,
      (∀ z, z ∉ auxVars → v z = 0) →
      (∀ e ∈ eqIds, (∑ z ∈ eqTerms e ∩ auxVars, v z) = 0) →
      v = 0
  gate_left_valid :
    ∀ g ∈ gateVars, ∀ v ∈ (gates g).left,
      v ∈ params ∪ auxVars ∪ gateVars ∧ (v ∈ gateVars → topo v < topo g)
  gate_right_valid :
    ∀ g ∈ gateVars, ∀ v ∈ (gates g).right,
      v ∈ params ∪ auxVars ∪ gateVars ∧ (v ∈ gateVars → topo v < topo g)
  output_valid : ∀ v ∈ output.wire, v ∈ params ∪ auxVars ∪ gateVars
  phi_inj :
    ∀ ua ub : ℕ → ZMod 2,
      (∀ p, p ∉ params → ua p = 0) →
      (∀ p, p ∉ params → ub p = 0) →
      phiConst + (∑ p ∈ params, ua p • phiCoeff p) =
        phiConst + (∑ p ∈ params, ub p • phiCoeff p) →
      ua = ub

namespace FairSemiCircuit

/-! ## Section A: Pair Accounting, Free Coordinates, and Zero-Locus `Z(P)` -/

/-- Canonical half-set `{p ∈ pairedVars | p < partner p}` choosing one representative per pair. -/
def halfPairs {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.pairedVars.filter fun p => p < S.partner p

/-- Number of disjoint parameter pairs `q = |P|`. -/
def numPairs {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.halfPairs.card

/-- Effective affine dimension parameter `a = m - q = |params| - |halfPairs|`. -/
def effDim {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.params.card - S.numPairs

/-- Total semi-circuit size `s = |eqIds| + |gateVars|`. -/
def semiSize {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.eqIds.card + S.gateVars.card

/-- Well-founded termination measure `μ(S) = 3 * (|params| + s) + |gateVars|`. -/
def stepMeasure {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  3 * (S.params.card + S.semiSize) + S.gateVars.card

/-- Set of unpaired parameters `params \ pairedVars`. -/
def unpairedParams {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.params \ S.pairedVars

/-- Free parameter coordinates `params \ halfPairs` spanning an `effDim`-dimensional linear
subspace inside `Z(P)`. -/
def freeCoords {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.params \ S.halfPairs

/-- Injective affine parameter-to-input map `Φ : (ℕ → ZMod 2) → (Fin n → ZMod 2)`. -/
def phi {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) : Fin n → ZMod 2 :=
  S.phiConst + ∑ p ∈ S.params, u p • S.phiCoeff p

/-- Pairwise product zero-set predicate `Z(P) = {u | ∀ p ∈ pairedVars, u p * u (partner p) = 0}`. -/
def inPairZeroSet {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) : Prop :=
  ∀ p ∈ S.pairedVars, u p * u (S.partner p) = 0

lemma halfPairs_subset_params {n : ℕ} (S : FairSemiCircuit n) :
    S.halfPairs ⊆ S.params :=
  Finset.Subset.trans (Finset.filter_subset _ _) S.paired_sub

lemma two_mul_numPairs_eq_card_pairedVars {n : ℕ} (S : FairSemiCircuit n) :
    2 * S.numPairs = S.pairedVars.card := by
  let upperPairs := S.pairedVars.filter fun p => S.partner p < p
  have hdisj : Disjoint S.halfPairs upperPairs := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    omega
  have hunion : S.halfPairs ∪ upperPairs = S.pairedVars := by
    ext p
    simp only [halfPairs, upperPairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne := S.partner_ne p hp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hp, hlt⟩
      · exact Or.inl ⟨hp, hgt⟩
  have himg : S.halfPairs.image S.partner = upperPairs := by
    ext q
    simp only [halfPairs, upperPairs, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hlt⟩, rfl⟩
      refine ⟨S.partner_mem p hp, ?_⟩
      rw [S.partner_invol p hp]
      exact hlt
    · rintro ⟨hq, hgt⟩
      refine ⟨S.partner q, ⟨S.partner_mem q hq, ?_⟩, S.partner_invol q hq⟩
      rw [S.partner_invol q hq]
      exact hgt
  have hinj_on : Set.InjOn S.partner (S.halfPairs : Set ℕ) := by
    intro a ha b hb hab
    have ha_mem : a ∈ S.pairedVars := (Finset.mem_filter.mp ha).1
    have hb_mem : b ∈ S.pairedVars := (Finset.mem_filter.mp hb).1
    have hinv := congrArg S.partner hab
    rw [S.partner_invol a ha_mem, S.partner_invol b hb_mem] at hinv
    exact hinv
  have hcard_upper : upperPairs.card = S.halfPairs.card := by
    rw [← himg, Finset.card_image_of_injOn hinj_on]
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_upper]
  unfold numPairs
  omega

lemma card_freeCoords {n : ℕ} (S : FairSemiCircuit n) :
    S.freeCoords.card = S.effDim := by
  unfold freeCoords effDim numPairs
  exact Finset.card_sdiff_of_subset S.halfPairs_subset_params

lemma inPairZeroSet_of_zero_on_halfPairs {n : ℕ} (S : FairSemiCircuit n)
    {u : ℕ → ZMod 2} (hu : ∀ p ∈ S.halfPairs, u p = 0) :
    S.inPairZeroSet u := by
  intro p hp
  have hne := S.partner_ne p hp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpartner_half : S.partner p ∈ S.halfPairs := by
      rw [halfPairs, Finset.mem_filter]
      refine ⟨S.partner_mem p hp, ?_⟩
      rw [S.partner_invol p hp]
      exact hlt
    rw [hu (S.partner p) hpartner_half, mul_zero]
  · have hp_half : p ∈ S.halfPairs := Finset.mem_filter.mpr ⟨hp, hgt⟩
    rw [hu p hp_half, zero_mul]

/-! ## Section B: Matrix-Free Unique Solvability, Evaluation, Potential, and Initial Embedding -/

/-- Auxiliary linear operator `(S.auxVars → ZMod 2) → (S.eqIds → ZMod 2)` encoding `A` without
matrices. -/
def auxOp {n : ℕ} (S : FairSemiCircuit n) (v : S.auxVars → ZMod 2) (e : S.eqIds) : ZMod 2 :=
  ∑ z ∈ S.auxVars.attach,
    if z.val ∈ S.eqTerms e.val then v z else 0

lemma auxOp_injective {n : ℕ} (S : FairSemiCircuit n) : Function.Injective S.auxOp := by
  intro va vb hv
  ext z
  let d : ℕ → ZMod 2 := fun k =>
    if hk : k ∈ S.auxVars then va ⟨k, hk⟩ + vb ⟨k, hk⟩ else 0
  have hd_supp : ∀ k, k ∉ S.auxVars → d k = 0 := by
    intro k hk
    simp [d, hk]
  have hd_eq : ∀ e ∈ S.eqIds, (∑ k ∈ S.eqTerms e ∩ S.auxVars, d k) = 0 := by
    intro e he
    have he_op := congrFun hv ⟨e, he⟩
    dsimp [auxOp] at he_op
    have hsum_va :
        (∑ w ∈ S.auxVars.attach, if w.val ∈ S.eqTerms e then va w else 0) =
        ∑ k ∈ S.eqTerms e ∩ S.auxVars, (if hk : k ∈ S.auxVars then va ⟨k, hk⟩ else 0) := by
      let fA : ℕ → ZMod 2 := fun k =>
        if k ∈ S.eqTerms e then (if hk : k ∈ S.auxVars then va ⟨k, hk⟩ else 0) else 0
      calc
        (∑ w ∈ S.auxVars.attach, if w.val ∈ S.eqTerms e then va w else 0)
            = ∑ w ∈ S.auxVars.attach, fA w.val := by
              refine Finset.sum_congr rfl fun w _ => ?_
              simp [fA, w.property]
        _ = ∑ k ∈ S.auxVars, fA k := Finset.sum_attach S.auxVars fA
        _ = ∑ k ∈ S.eqTerms e ∩ S.auxVars, (if hk : k ∈ S.auxVars then va ⟨k, hk⟩ else 0) := by
              dsimp [fA]
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    have hsum_vb :
        (∑ w ∈ S.auxVars.attach, if w.val ∈ S.eqTerms e then vb w else 0) =
        ∑ k ∈ S.eqTerms e ∩ S.auxVars, (if hk : k ∈ S.auxVars then vb ⟨k, hk⟩ else 0) := by
      let fB : ℕ → ZMod 2 := fun k =>
        if k ∈ S.eqTerms e then (if hk : k ∈ S.auxVars then vb ⟨k, hk⟩ else 0) else 0
      calc
        (∑ w ∈ S.auxVars.attach, if w.val ∈ S.eqTerms e then vb w else 0)
            = ∑ w ∈ S.auxVars.attach, fB w.val := by
              refine Finset.sum_congr rfl fun w _ => ?_
              simp [fB, w.property]
        _ = ∑ k ∈ S.auxVars, fB k := Finset.sum_attach S.auxVars fB
        _ = ∑ k ∈ S.eqTerms e ∩ S.auxVars, (if hk : k ∈ S.auxVars then vb ⟨k, hk⟩ else 0) := by
              dsimp [fB]
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    rw [hsum_va, hsum_vb] at he_op
    have hdiff :
        (∑ k ∈ S.eqTerms e ∩ S.auxVars, d k) =
        (∑ k ∈ S.eqTerms e ∩ S.auxVars, if hk : k ∈ S.auxVars then va ⟨k, hk⟩ else 0) +
        (∑ k ∈ S.eqTerms e ∩ S.auxVars, if hk : k ∈ S.auxVars then vb ⟨k, hk⟩ else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_aux : k ∈ S.auxVars := (Finset.mem_inter.mp hk).2
      simp [d, hk_aux]
    rw [hdiff, he_op, zmod_two_add_self]
  have hd_zero := S.homog_uniq d hd_supp hd_eq
  have hz_zero : d z.val = 0 := congrFun hd_zero z.val
  dsimp [d] at hz_zero
  simp only [z.property] at hz_zero
  have hadd := congrArg (fun t => t + vb z) hz_zero
  dsimp at hadd
  rw [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
  exact hadd

lemma auxOp_bijective {n : ℕ} (S : FairSemiCircuit n) : Function.Bijective S.auxOp := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨S.auxOp_injective, ?_⟩
  simp [Fintype.card_pi, S.eq_card]

/-- **Matrix-Free Unique Solvability**: for every RHS vector `rhs : ℕ → ZMod 2` and parameter
assignment `u : ℕ → ZMod 2`, there is a unique `v : ℕ → ZMod 2` supported on `S.auxVars` solving
all equations in `S.eqIds`. -/
theorem existsUnique_auxSolution_for_rhs {n : ℕ} (S : FairSemiCircuit n)
    (rhs : ℕ → ZMod 2) (u : ℕ → ZMod 2) :
    ∃! v : ℕ → ZMod 2,
      (∀ z, z ∉ S.auxVars → v z = 0) ∧
      ∀ e ∈ S.eqIds,
        (∑ z ∈ S.eqTerms e ∩ S.auxVars, v z) =
          rhs e + ∑ p ∈ S.eqTerms e ∩ S.params, u p := by
  let target : S.eqIds → ZMod 2 := fun e =>
    rhs e.val + ∑ p ∈ S.eqTerms e.val ∩ S.params, u p
  rcases S.auxOp_bijective.2 target with ⟨vSub, hvSub⟩
  let v : ℕ → ZMod 2 := fun z => if hz : z ∈ S.auxVars then vSub ⟨z, hz⟩ else 0
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    simp [v, hz]
  · intro e he
    have he_val := congrFun hvSub ⟨e, he⟩
    dsimp [auxOp, target] at he_val
    rw [← he_val]
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    rw [← Finset.sum_attach (s := S.auxVars)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [v, z.property]
  · intro v' ⟨hv'_supp, hv'_eq⟩
    have hv'_sub : S.auxOp (fun z => v' z.val) = target := by
      ext ⟨e, he⟩
      dsimp [auxOp, target]
      rw [← hv'_eq e he, Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter,
        ← Finset.sum_attach (s := S.auxVars)]
    have heq_sub := S.auxOp_bijective.1 (hv'_sub.trans hvSub.symm)
    ext z
    by_cases hz : z ∈ S.auxVars
    · have hval := congrFun heq_sub ⟨z, hz⟩
      simpa [v, hz] using hval
    · simp [v, hz, hv'_supp z hz]

/-- Unique auxiliary solution `v(u)` of `S`'s affine system on parameter assignment `u`. -/
noncomputable def solveAux {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) : ℕ → ZMod 2 :=
  Classical.choose (S.existsUnique_auxSolution_for_rhs S.eqRhs u)

lemma solveAux_spec {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) :
    (∀ z, z ∉ S.auxVars → S.solveAux u z = 0) ∧
    ∀ e ∈ S.eqIds,
      (∑ z ∈ S.eqTerms e ∩ S.auxVars, S.solveAux u z) =
        S.eqRhs e + ∑ p ∈ S.eqTerms e ∩ S.params, u p :=
  (Classical.choose_spec (S.existsUnique_auxSolution_for_rhs S.eqRhs u)).1

lemma solveAux_unique {n : ℕ} (S : FairSemiCircuit n) (u v : ℕ → ZMod 2)
    (hsupp : ∀ z, z ∉ S.auxVars → v z = 0)
    (heq : ∀ e ∈ S.eqIds,
      (∑ z ∈ S.eqTerms e ∩ S.auxVars, v z) =
        S.eqRhs e + ∑ p ∈ S.eqTerms e ∩ S.params, u p) :
    v = S.solveAux u :=
  (Classical.choose_spec (S.existsUnique_auxSolution_for_rhs S.eqRhs u)).2 v ⟨hsupp, heq⟩

/-- Combined equation satisfaction for `solveAux u`: on every `e ∈ S.eqIds`, the sum over all
`z ∈ S.eqTerms e` equals `S.eqRhs e`. -/
lemma solveAux_full_eq {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2)
    {e : ℕ} (he : e ∈ S.eqIds) :
    (∑ z ∈ S.eqTerms e, (if z ∈ S.params then u z else S.solveAux u z)) = S.eqRhs e := by
  have hsub := S.eqTerms_sub e he
  have hunion : (S.eqTerms e ∩ S.params) ∪ (S.eqTerms e ∩ S.auxVars) = S.eqTerms e := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases Finset.mem_union.mp (hsub hz) with hp | ha
      · exact Or.inl ⟨hz, hp⟩
      · exact Or.inr ⟨hz, ha⟩
  have hdisj : Disjoint (S.eqTerms e ∩ S.params) (S.eqTerms e ∩ S.auxVars) := by
    rw [Finset.disjoint_left]
    intro z hzp hza
    exact Finset.disjoint_left.mp S.disj_params_aux
      (Finset.mem_inter.mp hzp).2 (Finset.mem_inter.mp hza).2
  rw [← hunion, Finset.sum_union hdisj]
  have hsum_p :
      (∑ z ∈ S.eqTerms e ∩ S.params, (if z ∈ S.params then u z else S.solveAux u z)) =
      ∑ z ∈ S.eqTerms e ∩ S.params, u z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [(Finset.mem_inter.mp hz).2]
  have hsum_a :
      (∑ z ∈ S.eqTerms e ∩ S.auxVars, (if z ∈ S.params then u z else S.solveAux u z)) =
      ∑ z ∈ S.eqTerms e ∩ S.auxVars, S.solveAux u z := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hnotp : z ∉ S.params := fun hzp =>
      Finset.disjoint_left.mp S.disj_params_aux hzp (Finset.mem_inter.mp hz).2
    simp [hnotp]
  rw [hsum_p, hsum_a, (S.solveAux_spec u).2 e he]
  rw [← add_assoc, add_comm (∑ z ∈ S.eqTerms e ∩ S.params, u z),
    add_assoc, zmod_two_add_self, add_zero]

/-- Homogeneous impulse solution `A v = N e_p` (`eqRhs = 0`, `u = single p 1`). -/
noncomputable def homImpulse {n : ℕ} (S : FairSemiCircuit n) (p : ℕ) : ℕ → ZMod 2 :=
  Classical.choose (S.existsUnique_auxSolution_for_rhs (fun _ => 0)
    (fun q => if q = p then 1 else 0))

lemma homImpulse_spec {n : ℕ} (S : FairSemiCircuit n) (p : ℕ) :
    (∀ z, z ∉ S.auxVars → S.homImpulse p z = 0) ∧
    ∀ e ∈ S.eqIds,
      (∑ z ∈ S.eqTerms e ∩ S.auxVars, S.homImpulse p z) =
        if p ∈ S.eqTerms e ∩ S.params then 1 else 0 := by
  unfold homImpulse
  rcases (Classical.choose_spec (S.existsUnique_auxSolution_for_rhs (fun _ => 0)
    (fun q => if q = p then 1 else 0))).1 with ⟨hsupp, heq⟩
  refine ⟨hsupp, fun e he => ?_⟩
  have h1 := heq e he
  rw [zero_add] at h1
  rw [h1]
  by_cases hp : p ∈ S.eqTerms e ∩ S.params
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hne
      simp [hne]
    · intro hnot
      exact (hnot hp).elim
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    simp [hne]

/-- Exact affine expansion of `S.solveAux u z` in terms of the parameters `p ∈ S.params`:
`solveAux u z = solveAux 0 z + ∑ p ∈ S.params, u p * homImpulse p z`. -/
theorem solveAux_affine_decomp {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) (z : ℕ) :
    S.solveAux u z =
      S.solveAux 0 z + ∑ p ∈ S.params, u p * S.homImpulse p z := by
  let cand : ℕ → ZMod 2 := fun w =>
    S.solveAux 0 w + ∑ p ∈ S.params, u p * S.homImpulse p w
  suffices hcand : cand = S.solveAux u by
    exact (congrFun hcand z).symm
  apply S.solveAux_unique u cand
  · intro w hw
    dsimp [cand]
    rw [(S.solveAux_spec 0).1 w hw, zero_add]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [(S.homImpulse_spec p).1 w hw, mul_zero]
  · intro e he
    dsimp [cand]
    rw [Finset.sum_add_distrib]
    have hzero_eq := (S.solveAux_spec 0).2 e he
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hzero_eq
    rw [hzero_eq]
    congr 1
    rw [Finset.sum_comm]
    calc
      (∑ p ∈ S.params, ∑ w ∈ S.eqTerms e ∩ S.auxVars, u p * S.homImpulse p w)
          = ∑ p ∈ S.params, u p * (∑ w ∈ S.eqTerms e ∩ S.auxVars, S.homImpulse p w) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ p ∈ S.params, u p * (if p ∈ S.eqTerms e ∩ S.params then 1 else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [(S.homImpulse_spec p).2 e he]
      _ = ∑ p ∈ S.eqTerms e ∩ S.params, u p := by
            simp only [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun p _ => rfl
            ext p
            simp [and_comm]

/-- Bounded-height acyclic gate evaluator parameterized by `(u, v)`. -/
def evalByHeight {n : ℕ} (S : FairSemiCircuit n) (u v : ℕ → ZMod 2) : ℕ → ℕ → ZMod 2
  | 0, z => if z ∈ S.params then u z else if z ∈ S.auxVars then v z else 0
  | fuel + 1, z =>
      if z ∈ S.gateVars then
        if S.topo z ≤ fuel then
          let lVal := match (S.gates z).left with
            | none => 0
            | some w => S.evalByHeight u v fuel w
          let rVal := match (S.gates z).right with
            | none => 0
            | some w => S.evalByHeight u v fuel w
          (S.gates z).op lVal rVal
        else 0
      else if z ∈ S.params then u z else if z ∈ S.auxVars then v z else 0

lemma evalByHeight_stabilizes {n : ℕ} (S : FairSemiCircuit n) (u v : ℕ → ZMod 2) :
    ∀ (f₁ f₂ : ℕ) (z : ℕ),
      (z ∈ S.gateVars → S.topo z < f₁ ∧ S.topo z < f₂) →
      S.evalByHeight u v f₁ z = S.evalByHeight u v f₂ z
  | 0, f₂, z, hz => by
      by_cases hzg : z ∈ S.gateVars
      · exact (Nat.not_lt_zero _ (hz hzg).1).elim
      · cases f₂ <;> simp [evalByHeight, hzg]
  | f₁ + 1, 0, z, hz => by
      by_cases hzg : z ∈ S.gateVars
      · exact (Nat.not_lt_zero _ (hz hzg).2).elim
      · simp [evalByHeight, hzg]
  | f₁ + 1, f₂ + 1, z, hz => by
      by_cases hzg : z ∈ S.gateVars
      · rcases hz hzg with ⟨hlt₁, hlt₂⟩
        have hle₁ : S.topo z ≤ f₁ := Nat.le_of_lt_succ hlt₁
        have hle₂ : S.topo z ≤ f₂ := Nat.le_of_lt_succ hlt₂
        simp only [evalByHeight, hzg, ↓reduceIte, hle₁, hle₂]
        congr 1
        · cases hl : (S.gates z).left with
          | none => rfl
          | some w =>
              dsimp only
              apply S.evalByHeight_stabilizes u v f₁ f₂ w
              intro hwg
              have hlt := (S.gate_left_valid z hzg w hl).2 hwg
              exact ⟨Nat.lt_of_lt_of_le hlt hle₁, Nat.lt_of_lt_of_le hlt hle₂⟩
        · cases hr : (S.gates z).right with
          | none => rfl
          | some w =>
              dsimp only
              apply S.evalByHeight_stabilizes u v f₁ f₂ w
              intro hwg
              have hlt := (S.gate_right_valid z hzg w hr).2 hwg
              exact ⟨Nat.lt_of_lt_of_le hlt hle₁, Nat.lt_of_lt_of_le hlt hle₂⟩
      · simp [evalByHeight, hzg]

/-- Canonical topological fuel `(sup_{g ∈ gateVars} topo g) + 1`. -/
def maxFuel {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  (S.gateVars.sup S.topo) + 1

/-- Value of internal variable `z` on parameter assignment `u`. -/
noncomputable def evalVar {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) (z : ℕ) : ZMod 2 :=
  S.evalByHeight u (S.solveAux u) S.maxFuel z

/-- Value of an `Option ℕ` pin (`0` for `none`, `evalVar S u z` for `some z`). -/
noncomputable def evalOpt {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) :
    Option ℕ → ZMod 2
  | none => 0
  | some z => S.evalVar u z

/-- Output bit computed by `S` on parameter assignment `u`. -/
noncomputable def eval {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2) : ZMod 2 :=
  S.evalOpt u S.output.wire + S.output.neg

lemma evalVar_param {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2)
    {p : ℕ} (hp : p ∈ S.params) :
    S.evalVar u p = u p := by
  have hnotg : p ∉ S.gateVars := Finset.disjoint_left.mp S.disj_params_gates hp
  unfold evalVar maxFuel
  simp [evalByHeight, hnotg, hp]

lemma evalVar_aux {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2)
    {q : ℕ} (hq : q ∈ S.auxVars) :
    S.evalVar u q = S.solveAux u q := by
  have hnotg : q ∉ S.gateVars := Finset.disjoint_left.mp S.disj_aux_gates hq
  have hnotp : q ∉ S.params := fun hqp => Finset.disjoint_left.mp S.disj_params_aux hqp hq
  unfold evalVar maxFuel
  simp [evalByHeight, hnotg, hnotp, hq]

lemma evalVar_gate {n : ℕ} (S : FairSemiCircuit n) (u : ℕ → ZMod 2)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    S.evalVar u g =
      (S.gates g).op (S.evalOpt u (S.gates g).left) (S.evalOpt u (S.gates g).right) := by
  have hle : S.topo g ≤ S.gateVars.sup S.topo := Finset.le_sup hg
  unfold evalVar maxFuel
  simp only [evalByHeight, hg, ↓reduceIte, hle]
  congr 1
  · cases hl : (S.gates g).left with
    | none => rfl
    | some w =>
        dsimp [evalOpt, evalVar, maxFuel]
        apply S.evalByHeight_stabilizes u (S.solveAux u)
        intro hwg
        have hlt := (S.gate_left_valid g hg w hl).2 hwg
        exact ⟨Nat.lt_of_lt_of_le hlt hle, Nat.lt_succ_of_le (Finset.le_sup hwg)⟩
  · cases hr : (S.gates g).right with
    | none => rfl
    | some w =>
        dsimp [evalOpt, evalVar, maxFuel]
        apply S.evalByHeight_stabilizes u (S.solveAux u)
        intro hwg
        have hlt := (S.gate_right_valid g hg w hr).2 hwg
        exact ⟨Nat.lt_of_lt_of_le hlt hle, Nat.lt_succ_of_le (Finset.le_sup hwg)⟩

/-- Equations in `S.eqIds` syntactically mentioning variable `z`. -/
def eqChildren {n : ℕ} (S : FairSemiCircuit n) (z : ℕ) : Finset ℕ :=
  S.eqIds.filter fun e => z ∈ S.eqTerms e

/-- Gates in `S.gateVars` syntactically reading variable `z` on `left` or `right`. -/
def gateChildren {n : ℕ} (S : FairSemiCircuit n) (z : ℕ) : Finset ℕ :=
  S.gateVars.filter fun g => (S.gates g).left = some z ∨ (S.gates g).right = some z

/-- Syntactic degree `deg(z) = |eqChildren z| + |gateChildren z|` (Find–Golovnev–Hirsch–Kulikov /
Mishra–Santhanam Section 2.4). -/
def varDeg {n : ℕ} (S : FairSemiCircuit n) (z : ℕ) : ℕ :=
  (S.eqChildren z).card + (S.gateChildren z).card

/-- Set of used unpaired parameters `{x ∈ unpairedParams | 1 ≤ varDeg x}`. -/
def usedUnpairedParams {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.unpairedParams.filter fun x => 1 ≤ S.varDeg x

/-- Tightened integer potential `W = s + 3 * q + 5 * |usedUnpairedParams|` unlocked by the
Third-Gate Elimination Dichotomy (`Δs ≤ -3`) in `Case 5 (k = 2)`. -/
def potential {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  S.semiSize + 3 * S.numPairs + 5 * S.usedUnpairedParams.card

/-- Semantic invariant stating that `S` computes `f : (Fin n → ZMod 2) → ZMod 2` on `Z(P)`. -/
def ComputesOnPairs {n : ℕ} (S : FairSemiCircuit n) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.eval u = f (S.phi u)

/-- Initial `FairSemiCircuit n` embedded from an unrestricted `C : FullBinaryCircuit n`. -/
def ofFullBinaryCircuit {n : ℕ} (C : FullBinaryCircuit n) : FairSemiCircuit n where
  params := Finset.range n
  pairedVars := ∅
  partner := id
  auxVars := ∅
  eqIds := ∅
  eqTerms := fun _ => ∅
  eqRhs := fun _ => 0
  gateVars := (Finset.range C.numGates).image (fun j => n + j)
  gates := fun z =>
    if hz : n ≤ z ∧ z - n < C.numGates then
      let g := C.gates ⟨z - n, hz.2⟩
      { op := g.op
        left := some g.left.val
        right := some g.right.val }
    else
      { op := fun _ _ => 0, left := none, right := none }
  topo := id
  output :=
    match C.output with
    | OutputPin.constBit b => { wire := none, neg := b }
    | OutputPin.wireLit w neg => { wire := some w.val, neg := neg }
  phiConst := 0
  phiCoeff := fun p => if hp : p < n then Pi.single (⟨p, hp⟩ : Fin n) (1 : ZMod 2) else 0
  disj_params_aux := Finset.disjoint_empty_right _
  disj_params_gates := by
    rw [Finset.disjoint_left]
    intro p hp hg
    rcases Finset.mem_image.mp hg with ⟨j, _, rfl⟩
    have hlt := Finset.mem_range.mp hp
    omega
  disj_aux_gates := Finset.disjoint_empty_left _
  paired_sub := Finset.empty_subset _
  partner_mem := fun _ h => (Finset.notMem_empty _ h).elim
  partner_invol := fun _ h => (Finset.notMem_empty _ h).elim
  partner_ne := fun _ h => (Finset.notMem_empty _ h).elim
  eq_card := rfl
  eqTerms_sub := fun _ h => (Finset.notMem_empty _ h).elim
  eqTerms_card := fun _ h => (Finset.notMem_empty _ h).elim
  homog_uniq := by
    intro v hv _
    ext z
    exact hv z (Finset.notMem_empty z)
  gate_left_valid := by
    intro g hg v hv
    rcases Finset.mem_image.mp hg with ⟨j, hj_mem, rfl⟩
    have hj : j < C.numGates := Finset.mem_range.mp hj_mem
    have hcond : n ≤ n + j ∧ (n + j) - n < C.numGates := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceDIte, Option.mem_def, Option.some.injEq] at hv
    subst hv
    have hl_lt : (C.gates ⟨(n + j) - n, hcond.2⟩).left.val < n + ((n + j) - n) :=
      (C.gates ⟨(n + j) - n, hcond.2⟩).left.isLt
    refine ⟨?_, fun _ => by dsimp; omega⟩
    by_cases h_in : (C.gates ⟨(n + j) - n, hcond.2⟩).left.val < n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h_in))
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(C.gates ⟨(n + j) - n, hcond.2⟩).left.val - n, ?_, by omega⟩
      exact Finset.mem_range.mpr (by omega)
  gate_right_valid := by
    intro g hg v hv
    rcases Finset.mem_image.mp hg with ⟨j, hj_mem, rfl⟩
    have hj : j < C.numGates := Finset.mem_range.mp hj_mem
    have hcond : n ≤ n + j ∧ (n + j) - n < C.numGates := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceDIte, Option.mem_def, Option.some.injEq] at hv
    subst hv
    have hr_lt : (C.gates ⟨(n + j) - n, hcond.2⟩).right.val < n + ((n + j) - n) :=
      (C.gates ⟨(n + j) - n, hcond.2⟩).right.isLt
    refine ⟨?_, fun _ => by dsimp; omega⟩
    by_cases h_in : (C.gates ⟨(n + j) - n, hcond.2⟩).right.val < n
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr h_in))
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(C.gates ⟨(n + j) - n, hcond.2⟩).right.val - n, ?_, by omega⟩
      exact Finset.mem_range.mpr (by omega)
  output_valid := by
    intro v hv
    cases hout : C.output with
    | constBit b =>
        simp [hout] at hv
    | wireLit w neg =>
        simp only [hout, Option.mem_def, Option.some.injEq] at hv
        subst hv
        by_cases hlt : w.val < n
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨w.val - n, Finset.mem_range.mpr (by omega), by omega⟩
  phi_inj := by
    intro ua ub hua hub heq
    ext p
    by_cases hp : p < n
    · have hi := congrFun heq ⟨p, hp⟩
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      have hsum_a :
          (∑ q ∈ Finset.range n,
            ua q * ((if hq : q < n then Pi.single (⟨q, hq⟩ : Fin n) (1 : ZMod 2)
              else (0 : Fin n → ZMod 2)) ⟨p, hp⟩)) =
            ua p := by
        rw [Finset.sum_eq_single p]
        · simp [hp]
        · intro q hq hne
          have hq_lt : q < n := Finset.mem_range.mp hq
          have hfin_ne : (⟨p, hp⟩ : Fin n) ≠ ⟨q, hq_lt⟩ := fun h => hne (congrArg Fin.val h).symm
          simp [hq_lt, Pi.single_eq_of_ne hfin_ne]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hp)).elim
      have hsum_b :
          (∑ q ∈ Finset.range n,
            ub q * ((if hq : q < n then Pi.single (⟨q, hq⟩ : Fin n) (1 : ZMod 2)
              else (0 : Fin n → ZMod 2)) ⟨p, hp⟩)) =
            ub p := by
        rw [Finset.sum_eq_single p]
        · simp [hp]
        · intro q hq hne
          have hq_lt : q < n := Finset.mem_range.mp hq
          have hfin_ne : (⟨p, hp⟩ : Fin n) ≠ ⟨q, hq_lt⟩ := fun h => hne (congrArg Fin.val h).symm
          simp [hq_lt, Pi.single_eq_of_ne hfin_ne]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hp)).elim
      rw [hsum_a, hsum_b] at hi
      exact hi
    · have hnot : p ∉ Finset.range n := by simp [hp]
      rw [hua p hnot, hub p hnot]

lemma ofFullBinaryCircuit_effDim {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).effDim = n := by
  simp [ofFullBinaryCircuit, effDim, numPairs, halfPairs]

lemma ofFullBinaryCircuit_computes {n : ℕ} (C : FullBinaryCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x) :
    (ofFullBinaryCircuit C).ComputesOnPairs f := by
  intro u _
  let S := ofFullBinaryCircuit C
  have hphi : ∀ i : Fin n, S.phi u i = u i.val := by
    intro i
    dsimp [S, ofFullBinaryCircuit, phi]
    simp only [zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i.val]
    · simp [i.isLt]
    · intro q hq hne
      have hq_lt : q < n := Finset.mem_range.mp hq
      have hfin_ne : i ≠ ⟨q, hq_lt⟩ := fun h => hne (congrArg Fin.val h).symm
      simp [hq_lt, Pi.single_eq_of_ne hfin_ne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr i.isLt)).elim
  have hwire : ∀ m : ℕ, (hm : m < n + C.numGates) →
      S.evalVar u m = C.wireEval (S.phi u) ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hlt : m < n
      · rw [S.evalVar_param u (by simp [S, ofFullBinaryCircuit, hlt]),
          C.wireEval_input (S.phi u) ⟨m, hlt⟩, hphi ⟨m, hlt⟩]
      · let idx : Fin C.numGates := ⟨m - n, by omega⟩
        have hidx_val : idx.val = m - n := rfl
        have hg_mem : m ∈ S.gateVars := by
          dsimp [S, ofFullBinaryCircuit]
          refine Finset.mem_image.mpr ⟨m - n, Finset.mem_range.mpr (by omega), by omega⟩
        rw [S.evalVar_gate u hg_mem]
        have hcond : n ≤ m ∧ m - n < C.numGates := ⟨by omega, by omega⟩
        have hgate_def : S.gates m =
            { op := (C.gates idx).op
              left := some (C.gates idx).left.val
              right := some (C.gates idx).right.val } := by
          dsimp [S, ofFullBinaryCircuit, idx]
          simp [hcond]
        rw [hgate_def]
        dsimp [evalOpt]
        have hl_lt : (C.gates idx).left.val < m := by
          have hbound := (C.gates idx).left.isLt
          omega
        have hr_lt : (C.gates idx).right.val < m := by
          have hbound := (C.gates idx).right.isLt
          omega
        rw [ih _ hl_lt (by omega), ih _ hr_lt (by omega)]
        have hm_eq : (⟨m, hm⟩ : Fin (n + C.numGates)) = ⟨n + idx.val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hm_eq, C.wireEval_gate (S.phi u) idx]
  rw [← hcomp (S.phi u)]
  change S.eval u = C.eval (S.phi u)
  unfold eval FullBinaryCircuit.eval
  cases hout : C.output with
  | constBit b =>
      simp [S, ofFullBinaryCircuit, hout, evalOpt]
  | wireLit w neg =>
      have hout_S : S.output = { wire := some w.val, neg := neg } := by
        simp [S, ofFullBinaryCircuit, hout]
      rw [hout_S]
      dsimp [evalOpt]
      rw [hwire w.val w.isLt]

/-- **Unused-Input-Aware Initial Potential Bound**:
`W(ofFullBinaryCircuit C) ≤ C.numGates + 5 * (n - C.syntacticUnusedInputs.card)`. -/
theorem ofFullBinaryCircuit_potential_le {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).potential ≤
      C.numGates + 5 * (n - C.syntacticUnusedInputs.card) := by
  let S := ofFullBinaryCircuit C
  have hsize : S.semiSize = C.numGates := by
    dsimp [S, ofFullBinaryCircuit, semiSize]
    rw [zero_add, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    dsimp at hab
    omega
  have hpairs : S.numPairs = 0 := by
    simp [S, ofFullBinaryCircuit, numPairs, halfPairs]
  have hused_sub :
      S.usedUnpairedParams ⊆ C.syntacticUsedInputs.map ⟨Fin.val, Fin.val_injective⟩ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_unp, hp_deg⟩
    have hp_lt : p < n := by
      have hp_mem : p ∈ S.params := (Finset.mem_sdiff.mp hp_unp).1
      simpa [S, ofFullBinaryCircuit] using hp_mem
    refine Finset.mem_map.mpr ⟨⟨p, hp_lt⟩, ?_, rfl⟩
    rw [FullBinaryCircuit.syntacticUsedInputs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdeg_eq : (S.eqChildren p).card = 0 := by
      simp [S, ofFullBinaryCircuit, eqChildren]
    have hgate_nonempty : (S.gateChildren p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      unfold varDeg at hp_deg
      rw [hdeg_eq, hemp, Finset.card_empty] at hp_deg
      omega
    rcases hgate_nonempty with ⟨g, hg⟩
    rcases Finset.mem_filter.mp hg with ⟨hg_mem, hlr⟩
    rcases Finset.mem_image.mp hg_mem with ⟨j, hj_range, rfl⟩
    have hj_lt : j < C.numGates := Finset.mem_range.mp hj_range
    have hcond : n ≤ n + j ∧ (n + j) - n < C.numGates := ⟨by omega, by omega⟩
    dsimp [S, ofFullBinaryCircuit] at hlr
    simp only [hcond, and_self, ↓reduceDIte, Option.some.injEq] at hlr
    exact Or.inl ⟨⟨(n + j) - n, hcond.2⟩, hlr⟩
  have hused_card : S.usedUnpairedParams.card ≤ n - C.syntacticUnusedInputs.card := by
    calc
      S.usedUnpairedParams.card
          ≤ (C.syntacticUsedInputs.map ⟨Fin.val, Fin.val_injective⟩).card :=
        Finset.card_le_card hused_sub
      _ = C.syntacticUsedInputs.card := Finset.card_map _
      _ = n - C.syntacticUnusedInputs.card := by
        have hpart := C.card_syntacticUsed_add_unused
        omega
  change S.potential ≤ _
  unfold potential
  rw [hsize, hpairs]
  omega

/-! ## Section C: Affine Subspace Lifting and Lemma 2.2 Output Trivialization -/

/-- Lifting a `d`-dimensional affine subspace `u₀ + M w` supported on `S.params` and contained in
`Z(P)` through the injective affine map `S.phi` contradicts `IsAffineDisperser d f` whenever
`S.eval` is constant on `{u₀ + M w}`. -/
lemma false_of_constant_on_param_subspace {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (uBase : ℕ → ZMod 2)
    (M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2))
    (_hbase_supp : ∀ p, p ∉ S.params → uBase p = 0)
    (hM_supp : ∀ (w : Fin d → ZMod 2) (p : ℕ), p ∉ S.params → M w p = 0)
    (hMinj : Function.Injective M)
    (hzeroSet : ∀ w : Fin d → ZMod 2, S.inPairZeroSet (uBase + M w))
    (c : ZMod 2)
    (hconst : ∀ w : Fin d → ZMod 2, S.eval (uBase + M w) = c) :
    False := by
  let b : Fin n → ZMod 2 := S.phi uBase
  let L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun w => ∑ p ∈ S.params, (M w p) • S.phiCoeff p
      map_add' := fun wa wb => by
        simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, mul_smul] }
  have hphi_add : ∀ w : Fin d → ZMod 2, S.phi (uBase + M w) = b + L w := by
    intro w
    dsimp [b, L, phi]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [add_smul]
  have hLinj : Function.Injective L := by
    intro wa wb hL
    apply hMinj
    apply S.phi_inj (M wa) (M wb) (hM_supp wa) (hM_supp wb)
    change S.phiConst + L wa = S.phiConst + L wb
    rw [hL]
  rcases hdisp b L hLinj with ⟨wa, wb, hne⟩
  apply hne
  rw [← hphi_add wa, ← hphi_add wb,
    ← hcomp (uBase + M wa) (hzeroSet wa),
    ← hcomp (uBase + M wb) (hzeroSet wb),
    hconst wa, hconst wb]

/-- Given `F ⊆ S.freeCoords` with `d + 1 ≤ F.card` and any affine expression
`κ + ∑ p ∈ F, coeff p * u p`, constructs an affine `d`-subspace inside `F`-supported assignments
on which the affine expression vanishes (when nonconstant) or equals `κ` (when constant). -/
lemma exists_subspace_fixing_affine_on_coords {n d : ℕ} (S : FairSemiCircuit n)
    (F : Finset ℕ) (_hF_sub : F ⊆ S.freeCoords) (hF_card : d + 1 ≤ F.card)
    (κ : ZMod 2) (coeff : ℕ → ZMod 2) :
    (∀ p ∈ F, coeff p = 0) ∨
    ∃ (uBase : ℕ → ZMod 2) (M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2)),
      (∀ p, p ∉ F → uBase p = 0) ∧
      (∀ (w : Fin d → ZMod 2) (p : ℕ), p ∉ F → M w p = 0) ∧
      Function.Injective M ∧
      ∀ w : Fin d → ZMod 2,
        κ + (∑ p ∈ F, coeff p * (uBase + M w) p) = 0 := by
  by_cases hall : ∀ p ∈ F, coeff p = 0
  · exact Or.inl hall
  · right
    rw [Classical.not_forall] at hall
    rcases hall with ⟨pPivot, hp_not⟩
    rw [not_imp] at hp_not
    rcases hp_not with ⟨hp_mem, hp_ne⟩
    have hp_one : coeff pPivot = 1 := by
      rcases zmod_two_eq_zero_or_one (coeff pPivot) with hzero | hone
      · exact (hp_ne hzero).elim
      · exact hone
    have hcard_erase : d ≤ (F.erase pPivot).card := by
      rw [Finset.card_erase_of_mem hp_mem]
      omega
    rcases Finset.exists_subset_card_eq hcard_erase with ⟨D, hD_sub, hD_card⟩
    let equivD : Fin d ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
    let uBase : ℕ → ZMod 2 := fun p => if p = pPivot then κ else 0
    let hp_not_D : pPivot ∉ D := fun hmem =>
      (Finset.mem_erase.mp (hD_sub hmem)).1 rfl
    let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
      { toFun := fun w p =>
          if hpD : p ∈ D then
            w (equivD.symm ⟨p, hpD⟩)
          else if p = pPivot then
            ∑ i : Fin d, coeff (equivD i).val * w i
          else 0
        map_add' := fun wa wb => by
          ext p
          by_cases hpD : p ∈ D
          · simp [hpD]
          · by_cases hpP : p = pPivot
            · subst hpP
              simp [hp_not_D, mul_add, Finset.sum_add_distrib]
            · simp [hpD, hpP]
        map_smul' := fun r w => by
          ext p
          by_cases hpD : p ∈ D
          · simp [hpD]
          · by_cases hpP : p = pPivot
            · subst hpP
              simp [hp_not_D, Finset.mul_sum, mul_left_comm]
            · simp [hpD, hpP] }
    refine ⟨uBase, M, ?_, ?_, ?_, ?_⟩
    · intro p hpF
      have hne : p ≠ pPivot := fun h => hpF (h ▸ hp_mem)
      simp [uBase, hne]
    · intro w p hpF
      have hnotD : p ∉ D := fun hD => hpF ((Finset.mem_erase.mp (hD_sub hD)).2)
      have hne : p ≠ pPivot := fun h => hpF (h ▸ hp_mem)
      simp [M, hnotD, hne]
    · intro wa wb hM
      ext i
      have hiD : (equivD i).val ∈ D := (equivD i).property
      have hval := congrFun hM (equivD i).val
      simpa [M, hiD] using hval
    · intro w
      rw [← Finset.insert_erase hp_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
      have hPiv_val :
          coeff pPivot * (uBase + M w) pPivot =
            κ + ∑ i : Fin d, coeff (equivD i).val * w i := by
        rw [hp_one, one_mul]
        simp [uBase, M, hp_not_D]
      have hRest_val :
          (∑ p ∈ F.erase pPivot, coeff p * (uBase + M w) p) =
            ∑ i : Fin d, coeff (equivD i).val * w i := by
        have hsub_zero :
            (∑ p ∈ F.erase pPivot, coeff p * (uBase + M w) p) =
            ∑ p ∈ D, coeff p * (uBase + M w) p := by
          symm
          refine Finset.sum_subset hD_sub fun p hp_er hp_notD => ?_
          have hne : p ≠ pPivot := (Finset.mem_erase.mp hp_er).1
          simp [uBase, M, hp_notD, hne]
        rw [hsub_zero, ← Finset.sum_attach (s := D), ← Finset.univ_eq_attach]
        rw [← Equiv.sum_comp equivD (fun x : D => coeff x.val * (uBase + M w) x.val)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiD : (equivD i).val ∈ D := (equivD i).property
        have hne : (equivD i).val ≠ pPivot :=
          (Finset.mem_erase.mp (hD_sub hiD)).1
        simp [uBase, M, hiD, hne]
      rw [hPiv_val, hRest_val, add_assoc κ, zmod_two_add_self, add_zero, zmod_two_add_self]

/-- Expresses any `Option ℕ` wire lying in `none` or `some (params ∪ auxVars)` as an explicit
affine form `κ + ∑ p ∈ S.params, coeff p * u p` valid on all `S.params`-supported `u`. -/
lemma affine_decomp_of_baseOpt {n : ℕ} (S : FairSemiCircuit n)
    (opt : Option ℕ) (hopt : ∀ v ∈ opt, v ∈ S.params ∪ S.auxVars) :
    ∃ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
      ∀ u : ℕ → ZMod 2,
        S.evalOpt u opt = κ + ∑ p ∈ S.params, coeff p * u p := by
  cases opt with
  | none =>
      refine ⟨0, fun _ => 0, fun u => ?_⟩
      simp [evalOpt]
  | some v =>
      rcases Finset.mem_union.mp (hopt v rfl) with hvp | hva
      · refine ⟨0, fun p => if p = v then 1 else 0, fun u => ?_⟩
        dsimp [evalOpt]
        rw [S.evalVar_param u hvp, zero_add, Finset.sum_eq_single v]
        · simp
        · intro p _ hne
          simp [hne]
        · intro hnot
          exact (hnot hvp).elim
      · refine ⟨S.solveAux 0 v, fun p => S.homImpulse p v, fun u => ?_⟩
        dsimp [evalOpt]
        rw [S.evalVar_aux u hva, S.solveAux_affine_decomp u v]
        congr 1
        refine Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- Embedding a `d`-element subset `D ⊆ S.freeCoords` directly as a constant-value `d`-subspace. -/
lemma false_of_constant_on_freeCoords {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hd_le : d ≤ S.freeCoords.card)
    (c : ZMod 2)
    (hconst : ∀ u : ℕ → ZMod 2, (∀ p, p ∉ S.freeCoords → u p = 0) → S.eval u = c) :
    False := by
  rcases Finset.exists_subset_card_eq hd_le with ⟨D, hD_sub, hD_card⟩
  let equivD : Fin d ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w p => if hpD : p ∈ D then w (equivD.symm ⟨p, hpD⟩) else 0
      map_add' := fun wa wb => by
        ext p
        by_cases hpD : p ∈ D <;> simp [hpD]
      map_smul' := fun r w => by
        ext p
        by_cases hpD : p ∈ D <;> simp [hpD] }
  have hD_params : D ⊆ S.params :=
    Finset.Subset.trans hD_sub (Finset.sdiff_subset)
  apply S.false_of_constant_on_param_subspace hdisp hcomp 0 M
    (by intro _ _; rfl)
    (by
      intro w p hp
      have hnotD : p ∉ D := fun hD => hp (hD_params hD)
      simp [M, hnotD])
    (by
      intro wa wb hM
      ext i
      have hiD : (equivD i).val ∈ D := (equivD i).property
      have hval := congrFun hM (equivD i).val
      simpa [M, hiD] using hval)
    (by
      intro w
      apply S.inPairZeroSet_of_zero_on_halfPairs
      intro p hp_half
      have hnotF : p ∉ S.freeCoords := by simp [freeCoords, hp_half]
      have hnotD : p ∉ D := fun hD => hnotF (hD_sub hD)
      simp [M, hnotD])
    c
  intro w
  rw [zero_add]
  apply hconst
  intro p hpF
  have hnotD : p ∉ D := fun hD => hpF (hD_sub hD)
  simp [M, hnotD]

/-- **Mishra–Santhanam Lemma 2.2 (Subspace Trivialization Rejection)**:
If `S` computes a dimension-`d` affine disperser `f` on `Z(P)` and `d + 1 ≤ S.effDim`, then:
(i) `S.output.wire` cannot lie in `none` or `some (params ∪ auxVars)` (so `S.output.wire = some wOut`
with `wOut ∈ S.gateVars`), and
(ii) if `S.output.wire = some g` with `g ∈ S.gateVars`, `g` cannot have both inputs in
`none` or `some (params ∪ auxVars)`. -/
theorem output_is_nonminimal_gate_of_computes_affineDisperser {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) :
    ∃ wOut ∈ S.gateVars,
      S.output.wire = some wOut ∧
      ¬ ((∀ v ∈ (S.gates wOut).left, v ∈ S.params ∪ S.auxVars) ∧
         (∀ v ∈ (S.gates wOut).right, v ∈ S.params ∪ S.auxVars)) := by
  have hfree_card : d + 1 ≤ S.freeCoords.card := by
    rw [S.card_freeCoords]
    exact heff
  have hreject_aff :
      ∀ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
        (∀ u : ℕ → ZMod 2, (∀ p, p ∉ S.freeCoords → u p = 0) →
          S.eval u = κ + ∑ p ∈ S.freeCoords, coeff p * u p) →
        False := by
    intro κ coeff heval
    rcases S.exists_subspace_fixing_affine_on_coords S.freeCoords
      (Finset.Subset.refl _) hfree_card κ coeff with hall | ⟨uBase, M, hu_supp, hM_supp, hMinj, hzero⟩
    · apply S.false_of_constant_on_freeCoords hdisp hcomp (by omega) κ
      intro u hu
      rw [heval u hu]
      have hsum : (∑ p ∈ S.freeCoords, coeff p * u p) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [hall p hp, zero_mul]
      rw [hsum, add_zero]
    · apply S.false_of_constant_on_param_subspace hdisp hcomp uBase M
        (fun p hp => hu_supp p (fun hF => hp (Finset.sdiff_subset hF)))
        (fun w p hp => hM_supp w p (fun hF => hp (Finset.sdiff_subset hF)))
        hMinj
        (by
          intro w
          apply S.inPairZeroSet_of_zero_on_halfPairs
          intro p hp_half
          have hnotF : p ∉ S.freeCoords := by simp [freeCoords, hp_half]
          simp [hu_supp p hnotF, hM_supp w p hnotF])
        0
      intro w
      rw [heval (uBase + M w)]
      · exact hzero w
      · intro p hpF
        simp [hu_supp p hpF, hM_supp w p hpF]
  cases hout : S.output.wire with
  | none =>
      exfalso
      apply hreject_aff S.output.neg (fun _ => 0)
      intro u _
      simp [eval, hout, evalOpt]
  | some wOut =>
      have hw_valid := S.output_valid wOut hout
      rcases Finset.mem_union.mp hw_valid with hbase | hgate
      · exfalso
        rcases S.affine_decomp_of_baseOpt (some wOut) (by
          intro v hv
          simp only [Option.mem_def, Option.some.injEq] at hv
          subst hv
          exact hbase) with ⟨κ, coeff, hdec⟩
        apply hreject_aff (κ + S.output.neg) coeff
        intro u hu
        unfold eval
        rw [hout, hdec u]
        have hrestr :
            (∑ p ∈ S.params, coeff p * u p) = ∑ p ∈ S.freeCoords, coeff p * u p := by
          symm
          refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => ?_
          rw [hu p hpnot, mul_zero]
        rw [hrestr]
        ring
      · refine ⟨wOut, hgate, rfl, ?_⟩
        rintro ⟨hl_base, hr_base⟩
        rcases S.affine_decomp_of_baseOpt (S.gates wOut).left hl_base with ⟨κL, cL, hdecL⟩
        rcases S.affine_decomp_of_baseOpt (S.gates wOut).right hr_base with ⟨κR, cR, hdecR⟩
        rcases binaryOp_affine_or_andForm (S.gates wOut).op with
          ⟨_, hop_aff⟩ | ⟨_, hop_and⟩
        · let α := anfLeft (S.gates wOut).op
          let β := anfRight (S.gates wOut).op
          let c₀ := anfConst (S.gates wOut).op + α * κL + β * κR + S.output.neg
          apply hreject_aff c₀ (fun p => α * cL p + β * cR p)
          intro u hu
          unfold eval
          rw [hout]
          dsimp [evalOpt]
          rw [S.evalVar_gate u hgate, hop_aff, hdecL u, hdecR u]
          have hrestrL : (∑ p ∈ S.params, cL p * u p) = ∑ p ∈ S.freeCoords, cL p * u p := by
            symm
            refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => by rw [hu p hpnot, mul_zero]
          have hrestrR : (∑ p ∈ S.params, cR p * u p) = ∑ p ∈ S.freeCoords, cR p * u p := by
            symm
            refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => by rw [hu p hpnot, mul_zero]
          rw [hrestrL, hrestrR]
          dsimp [c₀, α, β]
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
          simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
          ring
        · let α := anfRight (S.gates wOut).op
          let β := anfLeft (S.gates wOut).op
          let γ := anfConst (S.gates wOut).op + anfLeft (S.gates wOut).op * anfRight (S.gates wOut).op
          rcases S.exists_subspace_fixing_affine_on_coords S.freeCoords
            (Finset.Subset.refl _) hfree_card (κL + α) cL with
            hallL | ⟨uBase, M, hu_supp, hM_supp, hMinj, hzeroL⟩
          · apply hreject_aff ((κL + α) * (κR + β) + γ + S.output.neg)
              (fun p => (κL + α) * cR p)
            intro u hu
            unfold eval
            rw [hout]
            dsimp [evalOpt]
            rw [S.evalVar_gate u hgate, hop_and, hdecL u, hdecR u]
            have hrestrL : (∑ p ∈ S.params, cL p * u p) = 0 := by
              have hsub : (∑ p ∈ S.params, cL p * u p) = ∑ p ∈ S.freeCoords, cL p * u p := by
                symm
                refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => by rw [hu p hpnot, mul_zero]
              rw [hsub]
              exact Finset.sum_eq_zero fun p hp => by rw [hallL p hp, zero_mul]
            have hrestrR : (∑ p ∈ S.params, cR p * u p) = ∑ p ∈ S.freeCoords, cR p * u p := by
              symm
              refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => by rw [hu p hpnot, mul_zero]
            rw [hrestrL, hrestrR, add_zero]
            change (κL + α) * (κR + (∑ p ∈ S.freeCoords, cR p * u p) + β) + γ + S.output.neg =
              (κL + α) * (κR + β) + γ + S.output.neg +
                ∑ p ∈ S.freeCoords, (κL + α) * cR p * u p
            have hmul_sum :
                (∑ p ∈ S.freeCoords, (κL + α) * cR p * u p) =
                (κL + α) * ∑ p ∈ S.freeCoords, cR p * u p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by ring
            rw [hmul_sum]
            ring
          · apply S.false_of_constant_on_param_subspace hdisp hcomp uBase M
              (fun p hp => hu_supp p (fun hF => hp (Finset.sdiff_subset hF)))
              (fun w p hp => hM_supp w p (fun hF => hp (Finset.sdiff_subset hF)))
              hMinj
              (by
                intro w
                apply S.inPairZeroSet_of_zero_on_halfPairs
                intro p hp_half
                have hnotF : p ∉ S.freeCoords := by simp [freeCoords, hp_half]
                simp [hu_supp p hnotF, hM_supp w p hnotF])
              (γ + S.output.neg)
            intro w
            unfold eval
            rw [hout]
            dsimp [evalOpt]
            rw [S.evalVar_gate (uBase + M w) hgate, hop_and, hdecL (uBase + M w)]
            have hrestrL :
                (∑ p ∈ S.params, cL p * (uBase + M w) p) =
                ∑ p ∈ S.freeCoords, cL p * (uBase + M w) p := by
              symm
              refine Finset.sum_subset Finset.sdiff_subset fun p _ hpnot => by
                simp [hu_supp p hpnot, hM_supp w p hpnot]
            rw [hrestrL]
            have hl_zero :
                κL + (∑ p ∈ S.freeCoords, cL p * (uBase + M w) p) + α = 0 := by
              have hz := hzeroL w
              calc
                κL + (∑ p ∈ S.freeCoords, cL p * (uBase + M w) p) + α
                    = (κL + α) + ∑ p ∈ S.freeCoords, cL p * (uBase + M w) p := by ring
                _ = 0 := hz
            change (κL + (∑ p ∈ S.freeCoords, cL p * (uBase + M w) p) + α) * _ + γ + S.output.neg =
              γ + S.output.neg
            rw [hl_zero, zero_mul, zero_add]

end FairSemiCircuit

end TruthMines.Results.PvsNPCircuitReductions
