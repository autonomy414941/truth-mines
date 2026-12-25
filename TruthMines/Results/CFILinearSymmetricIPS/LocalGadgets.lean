module

public import TruthMines.Results.CFILinearSymmetricIPS.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Local `Γ(G)`-Equivariance, Incidence Frames, and `y`-Linear Vertex Parity Gadgets

Supporting lemmas for `cfi_linear_sym_ips_refutation`:
1. `Γ(G)`-equivariance of `cfiAxiom G u a` (`cfiAxiom_equivariant`).
2. `3`-regular incidence frames `Fin 3 ≃ IncidentEdge G v`, endpoint pairs of edges,
   and `2 |E(G)| = 3 |V(G)|`.
3. Exact polynomial identities over `𝔽₂[X]` showing that the constant-size `y`-linear
   local gadgets evaluate at `F_CFI(G, u, 1)` to `τ(v)(x)` and `τ̃(v)(x)`.
-/

@[expose] public section

namespace TruthMines.Results.CFILinearSymmetricIPS

/-! ## 1. Characteristic-`2` helpers and `Γ(G)`-equivariance -/

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  change (∑ b : Fin 2, g b) = g 0 + g 1
  exact Fin.sum_univ_two g

lemma zmod2_two_eq_zero {R : Type*} [CommRing R] [Algebra (ZMod 2) R] : (2 : R) = 0 := by
  have h20 : (2 : ZMod 2) = 0 := by decide
  have h := congrArg (algebraMap (ZMod 2) R) h20
  simpa [map_ofNat] using h

lemma zmod2_add_self {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x : R) : x + x = 0 := by
  calc x + x = (2 : R) * x := by ring
    _ = 0 := by rw [zmod2_two_eq_zero, zero_mul]

/-- Definition 4 equivariance for the CFI equation system under `Γ(G)`. -/
theorem cfiAxiom_equivariant
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (a : ZMod 2)
    (π : CFISymGroup G) (y : CFIAxiomIdx G) :
    MvPolynomial.rename (cfiActVar π) (cfiAxiom G u a y) =
      cfiAxiom G u a (cfiActAxiom π y) := by
  cases y with
  | vertex v α =>
    simp only [cfiAxiom, cfiActAxiom, map_sub, map_sum, MvPolynomial.rename_X,
      MvPolynomial.rename_C, cfiActVar]
    congr 2
    have hsum : (∑ e : IncidentEdge G v, (α e + π.1 e.1)) =
        (∑ e : IncidentEdge G v, α e) + (∑ e : IncidentEdge G v, π.1 e.1) :=
      Finset.sum_add_distrib
    rw [hsum, π.2 v, add_zero]
  | edge e =>
    simp only [cfiAxiom, cfiActAxiom, map_sub, map_add, map_one,
      MvPolynomial.rename_X, cfiActVar]
    rcases zmod2_cases (π.1 e) with h0 | h1
    · rw [h0]
      simp
    · rw [h1]
      have h01 : (0 : ZMod 2) + 1 = 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h01, h11, add_comm (MvPolynomial.X (e, (1 : ZMod 2)))]
  | bool e i =>
    simp [cfiAxiom, cfiActAxiom, cfiActVar]

/-! ## 2. Degree-`3` incidence frames and `2 |E| = 3 |V|` -/

/-- Each edge `e ∈ E(G)` of a simple graph is incident to exactly `2` vertices. -/
lemma card_endpoints_eq_two
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) :
    Fintype.card {v : V // v ∈ (e : Sym2 V)} = 2 := by
  rcases e with ⟨e_sym, he⟩
  induction e_sym using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := G.mem_edgeSet.mp he
    have hab : a ≠ b := G.ne_of_adj hadj
    have hset : (Finset.univ.filter fun v : V => v ∈ s(a, b)) = ({a, b} : Finset V) := by
      ext v
      simp [Sym2.mem_iff]
    rw [Fintype.card_subtype, hset, Finset.card_pair hab]

/-- In a simple graph, `|IncidentEdge G v| = G.degree v`. -/
lemma card_incidentEdge_eq_degree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Fintype.card (IncidentEdge G v) = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x =>
        ⟨x.1.1, G.mem_incidenceFinset.mpr ⟨x.1.2, x.2⟩⟩
      invFun := fun y =>
        let hy : (y : Sym2 V) ∈ G.edgeSet ∧ v ∈ (y : Sym2 V) := G.mem_incidenceFinset.mp y.2
        ⟨⟨y.1, hy.1⟩, hy.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Handshaking identity `2 |E(G)| = 3 |V|` for any finite `3`-regular simple graph `G`. -/
theorem two_mul_card_edges_eq_three_mul_card_verts
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) :
    2 * Fintype.card G.edgeSet = 3 * Fintype.card V := by
  have h1 : Fintype.card (Σ v : V, IncidentEdge G v) = 3 * Fintype.card V := by
    rw [Fintype.card_sigma]
    simp_rw [card_incidentEdge_eq_degree G, hreg]
    simp [mul_comm]
  have h2 : Fintype.card (Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)}) =
      2 * Fintype.card G.edgeSet := by
    rw [Fintype.card_sigma]
    simp_rw [card_endpoints_eq_two G]
    simp [mul_comm]
  have heq : Fintype.card (Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)}) =
      Fintype.card (Σ v : V, IncidentEdge G v) :=
    Fintype.card_congr
      { toFun := fun ⟨e, ⟨v, hv⟩⟩ => ⟨v, ⟨e, hv⟩⟩
        invFun := fun ⟨v, ⟨e, hv⟩⟩ => ⟨e, ⟨v, hv⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  omega

/-- Canonical equivalence `Fin 3 ≃ IncidentEdge G v` for a `3`-regular graph `G`. -/
noncomputable def incEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (v : V) :
    Fin 3 ≃ IncidentEdge G v :=
  (Fintype.equivFinOfCardEq ((card_incidentEdge_eq_degree G v).trans (hreg v))).symm

/-- Local bit assignment `E(v) → 𝔽₂` determined by `(i, j, k)` along `eF : Fin 3 ≃ E(v)`. -/
def mkLocal {V : Type*} {G : SimpleGraph V} {v : V}
    (eF : Fin 3 ≃ IncidentEdge G v) (i j k : ZMod 2) :
    IncidentEdge G v → ZMod 2 :=
  fun e => ![i, j, k] (eF.symm e)

lemma mkLocal_add_flip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (eF : Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G) (i j k : ZMod 2) :
    (fun e : IncidentEdge G v => mkLocal eF i j k e + π.1 e.1) =
      mkLocal eF (i + π.1 (eF 0).1) (j + π.1 (eF 1).1) (k + π.1 (eF 2).1) := by
  funext e
  obtain ⟨r, rfl⟩ := eF.surjective e
  fin_cases r <;> simp [mkLocal]

lemma flip_sum_three_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (eF : Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G) :
    π.1 (eF 0).1 + π.1 (eF 1).1 + π.1 (eF 2).1 = 0 := by
  have h := π.2 v
  rw [← Equiv.sum_comp eF (fun e : IncidentEdge G v => π.1 e.1)] at h
  simpa [Fin.sum_univ_three, add_assoc] using h

lemma cfiAxiom_vertex_mkLocal
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (a : ZMod 2)
    (eF : Fin 3 ≃ IncidentEdge G v) (i j k : ZMod 2) :
    cfiAxiom G u a (.vertex v (mkLocal eF i j k)) =
      (MvPolynomial.X ((eF 0).1, i) + MvPolynomial.X ((eF 1).1, j) +
        MvPolynomial.X ((eF 2).1, k)) -
      MvPolynomial.C (i + j + k + if v = u then a else 0) := by
  simp only [cfiAxiom]
  have hX : (∑ e : IncidentEdge G v, MvPolynomial.X (e.1, mkLocal eF i j k e) :
      MvPolynomial (CFIVar G) (ZMod 2)) =
      MvPolynomial.X ((eF 0).1, i) + MvPolynomial.X ((eF 1).1, j) +
        MvPolynomial.X ((eF 2).1, k) := by
    rw [← Equiv.sum_comp eF]
    simp [mkLocal, Fin.sum_univ_three, add_assoc]
  have hC : (∑ e : IncidentEdge G v, mkLocal eF i j k e) = i + j + k := by
    rw [← Equiv.sum_comp eF]
    simp [mkLocal, Fin.sum_univ_three, add_assoc]
  rw [hX, hC]

/-! ## 3. Exact `𝔽₂`-algebra identities for the local `y`-linear parity gadgets -/

lemma sum_zmod2_triple {R : Type*} [CommRing R] (f : ZMod 2 × ZMod 2 × ZMod 2 → R) :
    (∑ p : ZMod 2 × ZMod 2 × ZMod 2, f p) =
      f (0,0,0) + f (0,0,1) + f (0,1,0) + f (0,1,1) +
      f (1,0,0) + f (1,0,1) + f (1,1,0) + f (1,1,1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sum_zmod2]
  ring

/-- Abstract ring identity underlying `L_ttau(v)(x, F_CFI) = ttau(v)(x)` in any
commutative ring `R` with `(2 : R) = 0`. -/
theorem local_ttau_ring_identity
    {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x00 x01 x10 x11 x20 x21 : R) (a : ZMod 2) :
    let X0 : ZMod 2 → R := fun b => if b = 0 then x00 else x01
    let X1 : ZMod 2 → R := fun b => if b = 0 then x10 else x11
    let X2 : ZMod 2 → R := fun b => if b = 0 then x20 else x21
    let axV : ZMod 2 → ZMod 2 → ZMod 2 → R := fun i j k =>
      X0 i + X1 j + X2 k - if i + j + k + a = 0 then 0 else 1
    (∑ p : ZMod 2 × ZMod 2 × ZMod 2,
      if p.1 + p.2.1 + p.2.2 = a then
        X1 (1 - p.2.1) * X2 (1 - p.2.2) * axV p.1 p.2.1 p.2.2
      else 0) =
    (∑ p : ZMod 2 × ZMod 2 × ZMod 2,
      if p.1 + p.2.1 + p.2.2 = a then
        X0 p.1 * X1 p.2.1 * X2 p.2.2
      else 0) := by
  intro X0 X1 X2 axV
  rw [sum_zmod2_triple, sum_zmod2_triple]
  rcases zmod2_cases a with rfl | rfl
  · dsimp [X0, X1, X2, axV]
    simp only [(by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
      sub_zero, add_zero, zero_add, ite_true, ite_false]
    apply sub_eq_zero.mp
    calc _ = (2 : R) * (x10*x11*x20 + x10*x11*x21 + x10*x20*x21 + x11*x20*x21) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · dsimp [X0, X1, X2, axV]
    simp only [(by decide : (1 : ZMod 2) + 1 = 0), sub_zero, add_zero, zero_add, ite_true]
    apply sub_eq_zero.mp
    calc _ = (2 : R) * (x10*x11*x20 + x10*x11*x21 + x10*x20*x21 + x11*x20*x21) := by ring
      _ = 0 := by rw [h2, zero_mul]

/-- Abstract ring identity underlying `L_tau(v)(x, F_CFI) = tau(v)(x)` in any
commutative ring `R` with `(2 : R) = 0`. -/
theorem local_tau_ring_identity
    {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x00 x01 x10 x11 x20 x21 : R) (a : ZMod 2) :
    let X0 : ZMod 2 → R := fun b => if b = 0 then x00 else x01
    let X1 : ZMod 2 → R := fun b => if b = 0 then x10 else x11
    let X2 : ZMod 2 → R := fun b => if b = 0 then x20 else x21
    let axV : ZMod 2 → ZMod 2 → ZMod 2 → R := fun i j k =>
      X0 i + X1 j + X2 k - if i + j + k + a = 0 then 0 else 1
    (∑ p : ZMod 2 × ZMod 2 × ZMod 2,
      if p.1 + p.2.1 + p.2.2 = a then
        X1 (1 - p.2.1) * (1 + x20 + x21) * axV p.1 p.2.1 p.2.2
      else
        X1 (1 - p.2.1) * X2 p.2.2 * axV p.1 p.2.1 p.2.2) +
    (x10 + x11) * (x00 + x01 - 1) + (x10 + x11 - 1) =
    1 + (∑ p : ZMod 2 × ZMod 2 × ZMod 2,
      if p.1 + p.2.1 + p.2.2 = a then 0
      else X0 p.1 * X1 p.2.1 * X2 p.2.2) := by
  intro X0 X1 X2 axV
  rw [sum_zmod2_triple, sum_zmod2_triple]
  rcases zmod2_cases a with rfl | rfl
  · dsimp [X0, X1, X2, axV]
    simp only [(by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
      sub_zero, add_zero, zero_add, ite_true, ite_false]
    apply sub_eq_zero.mp
    calc _ = (2 : R) * (x00*x10*x20 + x00*x10 + x00*x11*x21 + x00*x11 +
        x01*x10*x21 + x01*x10 + x01*x11*x20 + x01*x11 +
        3*x10*x11*x20 + 3*x10*x11*x21 + 2*x10*x11 +
        x10*x20^2 + x10*x20*x21 + x10*x21^2 +
        x11*x20^2 + x11*x20*x21 + x11*x21^2 - 1) := by ring
      _ = 0 := by rw [h2, zero_mul]
  · dsimp [X0, X1, X2, axV]
    simp only [(by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
      sub_zero, add_zero, zero_add, ite_true, ite_false]
    apply sub_eq_zero.mp
    calc _ = (2 : R) * (x00*x10*x21 + x00*x10 + x00*x11*x20 + x00*x11 +
        x01*x10*x20 + x01*x10 + x01*x11*x21 + x01*x11 +
        3*x10*x11*x20 + 3*x10*x11*x21 + 2*x10*x11 +
        x10*x20^2 + x10*x20*x21 + x10*x21^2 +
        x11*x20^2 + x11*x20*x21 + x11*x21^2 - 1) := by ring
      _ = 0 := by rw [h2, zero_mul]

end TruthMines.Results.CFILinearSymmetricIPS
