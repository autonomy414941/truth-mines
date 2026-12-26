module

public import TruthMines.Results.CFILinearSymmetricIPS.ParityInvolution

/-!
# Explicit Linear-Size `Γ(G)`-Symmetric `y`-Linear IPS Refutation Circuit

Constructs the explicit `Γ(G)`-symmetric `y`-linear algebraic circuit `cfiCircuit` of gate
size at most `55 |V|` refuting `F_CFI(G, u, 1)` over `𝔽₂` for any finite `3`-regular simple
graph `G = (V, E)` and distinguished vertex `u ∈ V`.

## Architecture
1. `RawGate G m` enumerates all candidate input, local-gadget, pure-`x` parity-accumulator,
   and `y`-linear refutation gates along an ordering `eV : Fin (m + 1) ≃ V` (`|V| = m + 1`)
   and local incidence frames `eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v`. Distinct constructors
   prevent unintended operand collisions in `Finset`-represented fan-in wires.
2. Pruning `RawGate G m` to `ReachableGate` (gates reaching `rawOut`) removes unused final
   accumulator gates while preserving `100%` of incoming children of every retained gate,
   yielding a connected single-sink DAG (`AlgebraicCircuit`) invariant under `Γ(G)`.
3. Evaluating `cfiCircuit` symbolically proves `IsYLinear`, `evalZeroY = 0`,
   `evalAxioms (cfiAxiom G u 1) = 1` (via `local_ttau_ring_identity`,
   `local_tau_ring_identity`, and `muPairFin_last_eq_one`), `Γ(G)`-automorphism extension,
   and `cfiCircuit.size ≤ 55 * Fintype.card V`.
-/

@[expose] public section

namespace TruthMines.Results.CFILinearSymmetricIPS

namespace AlgebraicCircuit

/-- Unfolding equation for `evalGate` at any gate `g`. -/
theorem evalGate_eq {Z F : Type*} [CommRing F]
    (C : AlgebraicCircuit Z F) (g : C.Gate) :
    C.evalGate g =
      match C.label g with
      | .var z => MvPolynomial.X z
      | .const c => MvPolynomial.C c
      | .add => ∑ u ∈ (C.inChildren g).attach, C.evalGate u.1
      | .mul => ∏ u ∈ (C.inChildren g).attach, C.evalGate u.1 :=
  C.wires_wf.fix_eq _ g

end AlgebraicCircuit

/-! ## 1. Finite-set sum/product helpers and `IsPureX` / `IsYLinear` closure -/

private lemma sum_triple {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    {a b c : α} {f : α → M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ x ∈ ({a, b, c} : Finset α), f x) = f a + f b + f c := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [Finset.sum_insert ha, Finset.sum_pair hbc, add_assoc]

private lemma prod_triple {α M : Type*} [DecidableEq α] [CommMonoid M]
    {a b c : α} {f : α → M} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∏ x ∈ ({a, b, c} : Finset α), f x) = f a * f b * f c := by
  have ha : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [Finset.prod_insert ha, Finset.prod_pair hbc, mul_assoc]

private lemma sum_image_union_pair {α β M : Type*} [Fintype α] [DecidableEq β] [AddCommMonoid M]
    (g : α → β) (hg : Function.Injective g) {d e : β}
    (hgd : ∀ x, g x ≠ d) (hge : ∀ x, g x ≠ e) (hde : d ≠ e) (f : β → M) :
    (∑ y ∈ Finset.univ.image g ∪ ({d, e} : Finset β), f y) =
      (∑ x : α, f (g x)) + f d + f e := by
  have hdisj : Disjoint (Finset.univ.image g) ({d, e} : Finset β) := by
    rw [Finset.disjoint_left]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    simp [hgd x, hge x]
  rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hg h), Finset.sum_pair hde,
    add_assoc]

/-- `P(x, y) ∈ F[X ⊎ Y]` depends only on the `X`-variables (`y`-degree `0`). -/
private def IsPureX {X Y F : Type*} [CommRing F] (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  ∃ q : MvPolynomial X F, P = MvPolynomial.rename Sum.inl q

private lemma isPureX_const {X Y F : Type*} [CommRing F] (c : F) :
    IsPureX (X := X) (Y := Y) (MvPolynomial.C c) :=
  ⟨MvPolynomial.C c, (MvPolynomial.rename_C Sum.inl c).symm⟩

private lemma isPureX_var {X Y F : Type*} [CommRing F] (x : X) :
    IsPureX (Y := Y) (F := F) (MvPolynomial.X (Sum.inl x)) :=
  ⟨MvPolynomial.X x, (MvPolynomial.rename_X Sum.inl x).symm⟩

private lemma isPureX_add {X Y F : Type*} [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsPureX Q) :
    IsPureX (P + Q) := by
  rcases hP with ⟨p, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  exact ⟨p + q, (map_add _ p q).symm⟩

private lemma isPureX_mul {X Y F : Type*} [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsPureX Q) :
    IsPureX (P * Q) := by
  rcases hP with ⟨p, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  exact ⟨p * q, (map_mul _ p q).symm⟩

private lemma isPureX_sum {ι X Y F : Type*} [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial (X ⊕ Y) F)
    (hf : ∀ i ∈ s, IsPureX (f i)) :
    IsPureX (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isPureX_const (X := X) (Y := Y) (0 : F)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureX_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isYLinear_zero {X Y F : Type*} [Fintype Y] [CommRing F] :
    IsYLinear (0 : MvPolynomial (X ⊕ Y) F) :=
  ⟨fun _ => 0, by simp⟩

private lemma isYLinear_var {X Y F : Type*} [Fintype Y] [DecidableEq Y] [CommRing F] (y₀ : Y) :
    IsYLinear (X := X) (F := F) (MvPolynomial.X (Sum.inr y₀)) := by
  refine ⟨fun y => if y = y₀ then 1 else 0, ?_⟩
  have hterm : ∀ y : Y,
      MvPolynomial.X (R := F) (Sum.inr y) *
        MvPolynomial.rename Sum.inl (if y = y₀ then (1 : MvPolynomial X F) else 0) =
      if y = y₀ then MvPolynomial.X (Sum.inr y₀) else 0 := by
    intro y
    by_cases h : y = y₀ <;> simp [h]
  simp_rw [hterm]
  simp

private lemma isYLinear_add {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) (hQ : IsYLinear Q) :
    IsYLinear (P + Q) := by
  rcases hP with ⟨gP, rfl⟩
  rcases hQ with ⟨gQ, rfl⟩
  refine ⟨fun y => gP y + gQ y, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_add, mul_add]

private lemma isYLinear_sum {ι X Y F : Type*} [Fintype Y] [CommRing F]
    (s : Finset ι) (f : ι → MvPolynomial (X ⊕ Y) F)
    (hf : ∀ i ∈ s, IsYLinear (f i)) :
    IsYLinear (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isYLinear_zero (X := X) (Y := Y) (F := F)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isYLinear_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isYLinear_mul_pureX {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) (hQ : IsPureX Q) :
    IsYLinear (P * Q) := by
  rcases hP with ⟨g, rfl⟩
  rcases hQ with ⟨q, rfl⟩
  refine ⟨fun y => g y * q, ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, mul_assoc]

private lemma isPureX_mul_yLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    {P Q : MvPolynomial (X ⊕ Y) F} (hP : IsPureX P) (hQ : IsYLinear Q) :
    IsYLinear (P * Q) := by
  rw [mul_comm]
  exact isYLinear_mul_pureX hQ hP

private lemma evalZeroY_eq_zero_of_isYLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    {P : MvPolynomial (X ⊕ Y) F} (hP : IsYLinear P) :
    evalZeroY P = 0 := by
  rcases hP with ⟨g, rfl⟩
  simp [evalZeroY]

/-! ## 2. Candidate gate universe `RawGate` and topological rank -/

/-- Candidate gates of the symmetric linear IPS refutation before reachability pruning. -/
private inductive RawGate {V : Type*} (G : SimpleGraph V) (m : ℕ)
  | const1 : RawGate G m
  | xIn (e : G.edgeSet) (b : ZMod 2) : RawGate G m
  | yvTriple (v : V) (i j k : ZMod 2) : RawGate G m
  | yeIn (e : G.edgeSet) : RawGate G m
  | cubic (v : V) (i j k : ZMod 2) : RawGate G m
  | tBad (v : V) : RawGate G m
  | tau (v : V) : RawGate G m
  | ttau (v : V) : RawGate G m
  | lTtauTerm (v : V) (i j k : ZMod 2) : RawGate G m
  | lTtau (v : V) : RawGate G m
  | onePlusXg (v : V) : RawGate G m
  | xfSum (v : V) : RawGate G m
  | lTauTerm (v : V) (i j k : ZMod 2) : RawGate G m
  | lTauEdgeE (v : V) : RawGate G m
  | lTau (v : V) : RawGate G m
  | uMuMul1 (s : Fin m) : RawGate G m
  | uMuMul2 (s : Fin m) : RawGate G m
  | uMuAdd (s : Fin m) : RawGate G m
  | uTmuMul1 (s : Fin m) : RawGate G m
  | uTmuMul2 (s : Fin m) : RawGate G m
  | uTmuAdd (s : Fin m) : RawGate G m
  | cLinMul1 (s : Fin m) : RawGate G m
  | cLinMul2 (s : Fin m) : RawGate G m
  | cLinAdd (s : Fin m) : RawGate G m

private abbrev RawSum (V : Type*) (G : SimpleGraph V) (m : ℕ) : Type _ :=
  Unit ⊕
  (G.edgeSet × ZMod 2) ⊕
  G.edgeSet ⊕
  (Fin 4 × V × ZMod 2 × ZMod 2 × ZMod 2) ⊕
  (Fin 8 × V) ⊕
  (Fin 9 × Fin m)

private def rawGateEquiv {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    RawGate G m ≃ RawSum V G m where
  toFun
    | .const1 => Sum.inl ()
    | .xIn e b => Sum.inr (Sum.inl (e, b))
    | .yeIn e => Sum.inr (Sum.inr (Sum.inl e))
    | .yvTriple v i j k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, v, i, j, k))))
    | .cubic v i j k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, v, i, j, k))))
    | .lTtauTerm v i j k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, v, i, j, k))))
    | .lTauTerm v i j k => Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, v, i, j, k))))
    | .tBad v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, v)))))
    | .tau v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, v)))))
    | .ttau v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, v)))))
    | .lTtau v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, v)))))
    | .onePlusXg v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, v)))))
    | .xfSum v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (5, v)))))
    | .lTauEdgeE v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (6, v)))))
    | .lTau v => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (7, v)))))
    | .uMuMul1 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, s)))))
    | .uMuMul2 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (1, s)))))
    | .uMuAdd s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (2, s)))))
    | .uTmuMul1 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (3, s)))))
    | .uTmuMul2 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (4, s)))))
    | .uTmuAdd s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (5, s)))))
    | .cLinMul1 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (6, s)))))
    | .cLinMul2 s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (7, s)))))
    | .cLinAdd s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (8, s)))))
  invFun
    | Sum.inl () => .const1
    | Sum.inr (Sum.inl (e, b)) => .xIn e b
    | Sum.inr (Sum.inr (Sum.inl e)) => .yeIn e
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, v, i, j, k)))) => .yvTriple v i j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, v, i, j, k)))) => .cubic v i j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, v, i, j, k)))) => .lTtauTerm v i j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, v, i, j, k)))) => .lTauTerm v i j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (0, v))))) => .tBad v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (1, v))))) => .tau v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (2, v))))) => .ttau v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (3, v))))) => .lTtau v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (4, v))))) => .onePlusXg v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (5, v))))) => .xfSum v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (6, v))))) => .lTauEdgeE v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (7, v))))) => .lTau v
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (0, s))))) => .uMuMul1 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (1, s))))) => .uMuMul2 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (2, s))))) => .uMuAdd s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (3, s))))) => .uTmuMul1 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (4, s))))) => .uTmuMul2 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (5, s))))) => .uTmuAdd s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (6, s))))) => .cLinMul1 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (7, s))))) => .cLinMul2 s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (8, s))))) => .cLinAdd s
  left_inv g := by cases g <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨e, b⟩ | e | ⟨r, v, i, j, k⟩ | ⟨r, v⟩ | ⟨r, s⟩
    · rfl
    · rfl
    · rfl
    · fin_cases r <;> rfl
    · fin_cases r <;> rfl
    · fin_cases r <;> rfl

private noncomputable instance {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    DecidableEq (RawGate G m) :=
  Classical.typeDecidableEq (RawGate G m)

private noncomputable instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    Fintype (RawGate G m) := by
  classical
  exact Fintype.ofEquiv (RawSum V G m) (rawGateEquiv G m).symm

private lemma card_rawGate_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (m : ℕ)
    (hcardV : Fintype.card V = m + 1) :
    Fintype.card (RawGate G m) ≤ 55 * Fintype.card V := by
  have h23 := two_mul_card_edges_eq_three_mul_card_verts G hreg
  rw [Fintype.card_congr (rawGateEquiv G m)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  omega

private def rawLabel {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    RawGate G m → GateLabel (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2)
  | .const1 => .const 1
  | .xIn e b => .var (Sum.inl (e, b))
  | .yvTriple v i j k => .var (Sum.inr (.vertex v (mkLocal (eF v) i j k)))
  | .yeIn e => .var (Sum.inr (.edge e))
  | .cubic _ _ _ _ => .mul
  | .tBad _ => .add
  | .tau _ => .add
  | .ttau _ => .add
  | .lTtauTerm _ _ _ _ => .mul
  | .lTtau _ => .add
  | .onePlusXg _ => .add
  | .xfSum _ => .add
  | .lTauTerm _ _ _ _ => .mul
  | .lTauEdgeE _ => .mul
  | .lTau _ => .add
  | .uMuMul1 _ => .mul
  | .uMuMul2 _ => .mul
  | .uMuAdd _ => .add
  | .uTmuMul1 _ => .mul
  | .uTmuMul2 _ => .mul
  | .uTmuAdd _ => .add
  | .cLinMul1 _ => .mul
  | .cLinMul2 _ => .mul
  | .cLinAdd _ => .add

private def uMuPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) : RawGate G m :=
  if s.1 = 0 then .tau (eV 0)
  else .uMuAdd ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩

private def uTmuPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) : RawGate G m :=
  if s.1 = 0 then .ttau (eV 0)
  else .uTmuAdd ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩

private def cLinPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) : RawGate G m :=
  if s.1 = 0 then .lTau (eV 0)
  else .cLinAdd ⟨s.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩

private def vStep {V : Type*} {m : ℕ} (eV : Fin (m + 1) ≃ V) (s : Fin m) : V :=
  eV ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩

private noncomputable def rawChildren {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    RawGate G m → Finset (RawGate G m)
  | .const1 => ∅
  | .xIn _ _ => ∅
  | .yvTriple _ _ _ _ => ∅
  | .yeIn _ => ∅
  | .cubic v i j k =>
      {.xIn (eF v 0).1 i, .xIn (eF v 1).1 j, .xIn (eF v 2).1 k}
  | .tBad v =>
      (Finset.univ.filter fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
        p.1 + p.2.1 + p.2.2 ≠ aTarget u v).image
        (fun p => .cubic v p.1 p.2.1 p.2.2)
  | .tau v =>
      {.const1, .tBad v}
  | .ttau v =>
      (Finset.univ.filter fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
        p.1 + p.2.1 + p.2.2 = aTarget u v).image
        (fun p => .cubic v p.1 p.2.1 p.2.2)
  | .lTtauTerm v i j k =>
      {.xIn (eF v 1).1 (1 + j), .xIn (eF v 2).1 (1 + k), .yvTriple v i j k}
  | .lTtau v =>
      (Finset.univ.filter fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
        p.1 + p.2.1 + p.2.2 = aTarget u v).image
        (fun p => .lTtauTerm v p.1 p.2.1 p.2.2)
  | .onePlusXg v =>
      {.const1, .xIn (eF v 2).1 0, .xIn (eF v 2).1 1}
  | .xfSum v =>
      {.xIn (eF v 1).1 0, .xIn (eF v 1).1 1}
  | .lTauTerm v i j k =>
      if i + j + k = aTarget u v then
        {.xIn (eF v 1).1 (1 + j), .onePlusXg v, .yvTriple v i j k}
      else
        {.xIn (eF v 1).1 (1 + j), .xIn (eF v 2).1 k, .yvTriple v i j k}
  | .lTauEdgeE v =>
      {.xfSum v, .yeIn (eF v 0).1}
  | .lTau v =>
      (Finset.univ.image fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
        .lTauTerm v p.1 p.2.1 p.2.2) ∪
      {.lTauEdgeE v, .yeIn (eF v 1).1}
  | .uMuMul1 s =>
      {uMuPrev eV s, .tBad (vStep eV s)}
  | .uMuMul2 s =>
      {uTmuPrev eV s, .ttau (vStep eV s)}
  | .uMuAdd s =>
      {.uMuMul1 s, .tau (vStep eV s), .uMuMul2 s}
  | .uTmuMul1 s =>
      {uMuPrev eV s, .ttau (vStep eV s)}
  | .uTmuMul2 s =>
      {uTmuPrev eV s, .tBad (vStep eV s)}
  | .uTmuAdd s =>
      {.uTmuMul1 s, .ttau (vStep eV s), .uTmuMul2 s}
  | .cLinMul1 s =>
      {cLinPrev eV s, .tBad (vStep eV s)}
  | .cLinMul2 s =>
      {uTmuPrev eV s, .lTtau (vStep eV s)}
  | .cLinAdd s =>
      {.cLinMul1 s, .lTau (vStep eV s), .cLinMul2 s}

private def rawOut {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) : RawGate G m :=
  if h : m = 0 then .lTau (eV 0)
  else .cLinAdd ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos⟩

private def topRank {V : Type*} {G : SimpleGraph V} {m : ℕ} : RawGate G m → ℕ
  | .const1 => 0
  | .xIn _ _ => 0
  | .yvTriple _ _ _ _ => 0
  | .yeIn _ => 0
  | .cubic _ _ _ _ => 1
  | .tBad _ => 2
  | .tau _ => 3
  | .ttau _ => 2
  | .lTtauTerm _ _ _ _ => 1
  | .lTtau _ => 2
  | .onePlusXg _ => 1
  | .xfSum _ => 1
  | .lTauTerm _ _ _ _ => 2
  | .lTauEdgeE _ => 2
  | .lTau _ => 3
  | .uMuMul1 s => 4 + 2 * s.1
  | .uMuMul2 s => 4 + 2 * s.1
  | .uMuAdd s => 5 + 2 * s.1
  | .uTmuMul1 s => 4 + 2 * s.1
  | .uTmuMul2 s => 4 + 2 * s.1
  | .uTmuAdd s => 5 + 2 * s.1
  | .cLinMul1 s => 4 + 2 * s.1
  | .cLinMul2 s => 4 + 2 * s.1
  | .cLinAdd s => 5 + 2 * s.1

private lemma topRank_uMuPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) :
    topRank (G := G) (uMuPrev eV s) < 4 + 2 * s.1 := by
  unfold uMuPrev
  split_ifs with h <;> simp [topRank] <;> omega

private lemma topRank_uTmuPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) :
    topRank (G := G) (uTmuPrev eV s) < 4 + 2 * s.1 := by
  unfold uTmuPrev
  split_ifs with h <;> simp [topRank] <;> omega

private lemma topRank_cLinPrev {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) :
    topRank (G := G) (cLinPrev eV s) < 4 + 2 * s.1 := by
  unfold cLinPrev
  split_ifs with h <;> simp [topRank] <;> omega

private lemma topRank_lt_of_mem_rawChildren
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {w g : RawGate G m} (hw : w ∈ rawChildren u eV eF g) :
    topRank w < topRank g := by
  cases g with
  | const1 | xIn _ _ | yvTriple _ _ _ _ | yeIn _ =>
    simp [rawChildren] at hw
  | cubic v i j k =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [topRank]
  | tBad v =>
    simp only [rawChildren, Finset.mem_image] at hw
    rcases hw with ⟨p, _, rfl⟩
    simp [topRank]
  | tau v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [topRank]
  | ttau v =>
    simp only [rawChildren, Finset.mem_image] at hw
    rcases hw with ⟨p, _, rfl⟩
    simp [topRank]
  | lTtauTerm v i j k =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [topRank]
  | lTtau v =>
    simp only [rawChildren, Finset.mem_image] at hw
    rcases hw with ⟨p, _, rfl⟩
    simp [topRank]
  | onePlusXg v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [topRank]
  | xfSum v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [topRank]
  | lTauTerm v i j k =>
    dsimp only [rawChildren] at hw
    split_ifs at hw
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [topRank]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [topRank]
  | lTauEdgeE v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [topRank]
  | lTau v =>
    simp only [rawChildren, Finset.mem_union, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨p, _, rfl⟩ | rfl | rfl <;> simp [topRank]
  | uMuMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_uMuPrev eV s
    · simp [topRank]; omega
  | uMuMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_uTmuPrev eV s
    · simp [topRank]; omega
  | uMuAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> (simp [topRank]; try omega)
  | uTmuMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_uMuPrev eV s
    · simp [topRank]; omega
  | uTmuMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_uTmuPrev eV s
    · simp [topRank]; omega
  | uTmuAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> (simp [topRank]; try omega)
  | cLinMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_cLinPrev eV s
    · simp [topRank]; omega
  | cLinMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact topRank_uTmuPrev eV s
    · simp [topRank]; omega
  | cLinAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> (simp [topRank]; try omega)

private lemma rawChildren_nonempty_of_not_isInput
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (g : RawGate G m) (h : (rawLabel eF g).isInput = false) :
    (rawChildren u eV eF g).Nonempty := by
  cases g with
  | const1 | xIn _ _ | yvTriple _ _ _ _ | yeIn _ =>
    simp [rawLabel, GateLabel.isInput] at h
  | cubic v i j k =>
    exact ⟨.xIn (eF v 0).1 i, by simp [rawChildren]⟩
  | tBad v =>
    refine ⟨.cubic v (aTarget u v + 1) 0 0, Finset.mem_image.mpr ?_⟩
    refine ⟨(aTarget u v + 1, 0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rcases zmod2_cases (aTarget u v) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  | tau v =>
    exact ⟨.const1, by simp [rawChildren]⟩
  | ttau v =>
    refine ⟨.cubic v (aTarget u v) 0 0, Finset.mem_image.mpr ?_⟩
    refine ⟨(aTarget u v, 0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp
  | lTtauTerm v i j k =>
    exact ⟨.yvTriple v i j k, by simp [rawChildren]⟩
  | lTtau v =>
    refine ⟨.lTtauTerm v (aTarget u v) 0 0, Finset.mem_image.mpr ?_⟩
    refine ⟨(aTarget u v, 0, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    simp
  | onePlusXg v =>
    exact ⟨.const1, by simp [rawChildren]⟩
  | xfSum v =>
    exact ⟨.xIn (eF v 1).1 0, by simp [rawChildren]⟩
  | lTauTerm v i j k =>
    dsimp only [rawChildren]
    split_ifs <;> exact ⟨.yvTriple v i j k, by simp⟩
  | lTauEdgeE v =>
    exact ⟨.xfSum v, by simp [rawChildren]⟩
  | lTau v =>
    exact ⟨.lTauEdgeE v, by simp [rawChildren]⟩
  | uMuMul1 s =>
    exact ⟨.tBad (vStep eV s), by simp [rawChildren]⟩
  | uMuMul2 s =>
    exact ⟨.ttau (vStep eV s), by simp [rawChildren]⟩
  | uMuAdd s =>
    exact ⟨.uMuMul1 s, by simp [rawChildren]⟩
  | uTmuMul1 s =>
    exact ⟨.ttau (vStep eV s), by simp [rawChildren]⟩
  | uTmuMul2 s =>
    exact ⟨.tBad (vStep eV s), by simp [rawChildren]⟩
  | uTmuAdd s =>
    exact ⟨.uTmuMul1 s, by simp [rawChildren]⟩
  | cLinMul1 s =>
    exact ⟨.tBad (vStep eV s), by simp [rawChildren]⟩
  | cLinMul2 s =>
    exact ⟨.lTtau (vStep eV s), by simp [rawChildren]⟩
  | cLinAdd s =>
    exact ⟨.cLinMul1 s, by simp [rawChildren]⟩

private lemma rawChildren_eq_empty_iff_isInput
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (g : RawGate G m) :
    rawChildren u eV eF g = ∅ ↔ (rawLabel eF g).isInput = true := by
  constructor
  · intro hemp
    by_contra hnot
    have hfalse : (rawLabel eF g).isInput = false := by
      cases h : (rawLabel eF g).isInput
      · rfl
      · exact absurd h hnot
    obtain ⟨w, hw⟩ := rawChildren_nonempty_of_not_isInput u eV eF g hfalse
    rw [hemp] at hw
    exact Finset.notMem_empty w hw
  · intro hin
    cases g <;> simp [rawLabel, GateLabel.isInput, rawChildren] at hin ⊢

/-! ## 3. `Γ(G)`-involution `rawSigma` and DAG pruning to `cfiCircuit` -/

private def rawSigma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G) :
    RawGate G m → RawGate G m
  | .xIn e b => .xIn e (b + π.1 e)
  | .yvTriple v i j k =>
      .yvTriple v (i + π.1 (eF v 0).1) (j + π.1 (eF v 1).1) (k + π.1 (eF v 2).1)
  | .cubic v i j k =>
      .cubic v (i + π.1 (eF v 0).1) (j + π.1 (eF v 1).1) (k + π.1 (eF v 2).1)
  | .lTtauTerm v i j k =>
      .lTtauTerm v (i + π.1 (eF v 0).1) (j + π.1 (eF v 1).1) (k + π.1 (eF v 2).1)
  | .lTauTerm v i j k =>
      .lTauTerm v (i + π.1 (eF v 0).1) (j + π.1 (eF v 1).1) (k + π.1 (eF v 2).1)
  | g => g

private lemma zmod2_add_cancel_right (a b : ZMod 2) : (a + b) + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma triple_sum_add_flip {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (eF : Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G) (i j k : ZMod 2) :
    (i + π.1 (eF 0).1) + (j + π.1 (eF 1).1) + (k + π.1 (eF 2).1) = i + j + k := by
  calc (i + π.1 (eF 0).1) + (j + π.1 (eF 1).1) + (k + π.1 (eF 2).1)
      = (i + j + k) + (π.1 (eF 0).1 + π.1 (eF 1).1 + π.1 (eF 2).1) := by ring
    _ = i + j + k := by rw [flip_sum_three_eq_zero eF π, add_zero]

private lemma rawSigma_involutive {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G)
    (g : RawGate G m) :
    rawSigma eF π (rawSigma eF π g) = g := by
  cases g <;> simp [rawSigma, zmod2_add_cancel_right]

private lemma rawSigma_uMuPrev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) (s : Fin m) :
    rawSigma eF π (uMuPrev eV s) = uMuPrev eV s := by
  unfold uMuPrev
  split_ifs <;> rfl

private lemma rawSigma_uTmuPrev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) (s : Fin m) :
    rawSigma eF π (uTmuPrev eV s) = uTmuPrev eV s := by
  unfold uTmuPrev
  split_ifs <;> rfl

private lemma rawSigma_cLinPrev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) (s : Fin m) :
    rawSigma eF π (cLinPrev eV s) = cLinPrev eV s := by
  unfold cLinPrev
  split_ifs <;> rfl

private lemma rawSigma_rawOut {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) :
    rawSigma eF π (rawOut (G := G) eV) = rawOut eV := by
  unfold rawOut
  split_ifs <;> rfl

private lemma rawLabel_rawSigma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (π : CFISymGroup G)
    (g : RawGate G m) :
    rawLabel eF (rawSigma eF π g) =
      (rawLabel eF g).mapVar (Sum.map (cfiActVar π) (cfiActAxiom π)) := by
  cases g with
  | xIn e b =>
    rfl
  | yvTriple v i j k =>
    simp only [rawSigma, rawLabel, GateLabel.mapVar, Sum.map_inr, cfiActAxiom,
      mkLocal_add_flip (eF v) π i j k]
  | _ =>
    rfl

private lemma rawChildren_rawSigma_imp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) {w g : RawGate G m}
    (hw : w ∈ rawChildren u eV eF g) :
    rawSigma eF π w ∈ rawChildren u eV eF (rawSigma eF π g) := by
  cases g with
  | const1 | xIn _ _ | yvTriple _ _ _ _ | yeIn _ =>
    simp [rawChildren] at hw
  | cubic v i j k =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren]
  | tBad v =>
    simp only [rawChildren, rawSigma, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨⟨i, j, k⟩, hsum, rfl⟩
    refine ⟨(i + π.1 (eF v 0).1, j + π.1 (eF v 1).1, k + π.1 (eF v 2).1), ?_, rfl⟩
    simpa [triple_sum_add_flip (eF v) π i j k] using hsum
  | tau v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [rawSigma, rawChildren]
  | ttau v =>
    simp only [rawChildren, rawSigma, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨⟨i, j, k⟩, hsum, rfl⟩
    refine ⟨(i + π.1 (eF v 0).1, j + π.1 (eF v 1).1, k + π.1 (eF v 2).1), ?_, rfl⟩
    simpa [triple_sum_add_flip (eF v) π i j k] using hsum
  | lTtauTerm v i j k =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren, add_assoc]
  | lTtau v =>
    simp only [rawChildren, rawSigma, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨⟨i, j, k⟩, hsum, rfl⟩
    refine ⟨(i + π.1 (eF v 0).1, j + π.1 (eF v 1).1, k + π.1 (eF v 2).1), ?_, rfl⟩
    simpa [triple_sum_add_flip (eF v) π i j k] using hsum
  | onePlusXg v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases zmod2_cases (π.1 (eF v 2).1) with h0 | h1
    · rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren, h0]
    · rcases hw with rfl | rfl | rfl <;>
        simp [rawSigma, rawChildren, h1, (by decide : (1 : ZMod 2) + 1 = 0)]
  | xfSum v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases zmod2_cases (π.1 (eF v 1).1) with h0 | h1
    · rcases hw with rfl | rfl <;> simp [rawSigma, rawChildren, h0]
    · rcases hw with rfl | rfl <;>
        simp [rawSigma, rawChildren, h1, (by decide : (1 : ZMod 2) + 1 = 0)]
  | lTauTerm v i j k =>
    have hinv := triple_sum_add_flip (eF v) π i j k
    by_cases hpar : i + j + k = aTarget u v
    · have hpar' : (i + π.1 (eF v 0).1) + (j + π.1 (eF v 1).1) + (k + π.1 (eF v 2).1) =
          aTarget u v := hinv.trans hpar
      simp only [rawChildren, hpar, ite_true, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [rawSigma, rawChildren, hpar', ite_true]
      rcases hw with rfl | rfl | rfl
      · simp [add_assoc]
      · simp
      · simp
    · have hpar' : (i + π.1 (eF v 0).1) + (j + π.1 (eF v 1).1) + (k + π.1 (eF v 2).1) ≠
          aTarget u v := fun h => hpar (hinv.symm.trans h)
      simp only [rawChildren, hpar, ite_false, Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [rawSigma, rawChildren, hpar', ite_false]
      rcases hw with rfl | rfl | rfl
      · simp [add_assoc]
      · simp
      · simp
  | lTauEdgeE v =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [rawSigma, rawChildren]
  | lTau v =>
    simp only [rawChildren, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨⟨i, j, k⟩, rfl⟩ | rfl | rfl
    · simp only [rawSigma, rawChildren, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Or.inl ⟨(i + π.1 (eF v 0).1, j + π.1 (eF v 1).1, k + π.1 (eF v 2).1), rfl⟩
    · simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | uMuMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_uMuPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | uMuMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_uTmuPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | uMuAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren]
  | uTmuMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_uMuPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | uTmuMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_uTmuPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | uTmuAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren]
  | cLinMul1 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_cLinPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | cLinMul2 s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [rawSigma_uTmuPrev]; simp [rawSigma, rawChildren]
    · simp [rawSigma, rawChildren]
  | cLinAdd s =>
    simp only [rawChildren, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [rawSigma, rawChildren]

private lemma mem_rawChildren_rawSigma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) (w g : RawGate G m) :
    rawSigma eF π w ∈ rawChildren u eV eF (rawSigma eF π g) ↔
      w ∈ rawChildren u eV eF g := by
  constructor
  · intro h
    have h' := rawChildren_rawSigma_imp u eV eF π h
    simpa [rawSigma_involutive eF π] using h'
  · exact rawChildren_rawSigma_imp u eV eF π

private def rawEdge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (w g : RawGate G m) : Prop :=
  w ∈ rawChildren u eV eF g

private abbrev ReachableGate {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) : Type _ :=
  {g : RawGate G m // Relation.ReflTransGen (rawEdge u eV eF) g (rawOut eV)}

private noncomputable instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    Fintype (ReachableGate G u eV eF) := by
  classical
  exact Subtype.fintype _

private noncomputable def gateFinEquiv
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    ReachableGate G u eV eF ≃ Fin (Fintype.card (ReachableGate G u eV eF)) :=
  Fintype.equivFin (ReachableGate G u eV eF)

private lemma topRank_lt_of_transGen
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {a b : RawGate G m}
    (h : Relation.TransGen (rawEdge u eV eF) a b) :
    topRank a < topRank b := by
  induction h with
  | single h1 => exact topRank_lt_of_mem_rawChildren u eV eF h1
  | tail _ h2 ih => exact Nat.lt_trans ih (topRank_lt_of_mem_rawChildren u eV eF h2)

private lemma topRank_le_of_reflTransGen
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {a b : RawGate G m}
    (h : Relation.ReflTransGen (rawEdge u eV eF) a b) :
    topRank a ≤ topRank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ h2 ih =>
    exact le_of_lt (Nat.lt_of_le_of_lt ih (topRank_lt_of_mem_rawChildren u eV eF h2))

/-- The pruned `Γ(G)`-symmetric `y`-linear algebraic circuit refuting `F_CFI(G, u, 1)`. -/
private noncomputable def cfiCircuit
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    AlgebraicCircuit (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2) :=
  let eG := gateFinEquiv G u eV eF
  let wires : Finset (Fin (Fintype.card (ReachableGate G u eV eF)) ×
      Fin (Fintype.card (ReachableGate G u eV eF))) :=
    @Finset.filter _ (fun p => rawEdge u eV eF (eG.symm p.1).1 (eG.symm p.2).1)
      (Classical.decPred _) Finset.univ
  let outGate := eG ⟨rawOut eV, Relation.ReflTransGen.refl⟩
  { Gate := Fin (Fintype.card (ReachableGate G u eV eF))
    wires := wires
    label := fun g => rawLabel eF (eG.symm g).1
    output := outGate
    acyclic := by
      intro g hcyc
      have hraw : ∀ {a b},
          Relation.TransGen (fun x y => (x, y) ∈ wires) a b →
          Relation.TransGen (rawEdge u eV eF) (eG.symm a).1 (eG.symm b).1 := by
        intro a b h
        induction h with
        | single h1 =>
          exact Relation.TransGen.single ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h1).2
        | tail _ h2 ih =>
          exact Relation.TransGen.tail ih ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h2).2
      exact Nat.lt_irrefl _ (topRank_lt_of_transGen u eV eF (hraw hcyc))
    label_iff_inDeg := by
      intro g
      rw [← rawChildren_eq_empty_iff_isInput u eV eF (eG.symm g).1,
          Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro hno w hw
        have hwR : Relation.ReflTransGen (rawEdge u eV eF) w (rawOut eV) :=
          Relation.ReflTransGen.head hw (eG.symm g).2
        have hmem : (eG ⟨w, hwR⟩, g) ∈ wires := by
          refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
          simp [rawEdge, hw]
        exact hno (eG ⟨w, hwR⟩) hmem
      · intro hno x hx
        exact hno (eG.symm x).1 ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).2
    unique_output := by
      intro g
      constructor
      · intro hno
        rcases (eG.symm g).2.cases_head with hEq | ⟨c, hgc, hcR⟩
        · have hsub : eG.symm g = ⟨rawOut eV, Relation.ReflTransGen.refl⟩ := Subtype.ext hEq
          simp [outGate, ← hsub]
        · exfalso
          have hmem : (g, eG ⟨c, hcR⟩) ∈ wires := by
            refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [rawEdge] using hgc
          exact hno (eG ⟨c, hcR⟩) hmem
      · rintro rfl v hv
        have hedge : rawEdge u eV eF (eG.symm outGate).1 (eG.symm v).1 :=
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hv).2
        have hout : (eG.symm outGate).1 = rawOut eV := by
          simp [outGate]
        rw [hout] at hedge
        have h1 : topRank (G := G) (rawOut eV) < topRank (eG.symm v).1 :=
          topRank_lt_of_mem_rawChildren u eV eF hedge
        have h2 : topRank (eG.symm v).1 ≤ topRank (G := G) (rawOut eV) :=
          topRank_le_of_reflTransGen u eV eF (eG.symm v).2
        omega
    connected := by
      intro g
      suffices ∀ rg : ReachableGate G u eV eF,
          Relation.ReflTransGen (fun x y => (x, y) ∈ wires ∨ (y, x) ∈ wires)
            (eG rg) outGate by
        simpa using this (eG.symm g)
      intro ⟨r, hr⟩
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact Relation.ReflTransGen.refl
      | @head a c hac hcR ih =>
        refine Relation.ReflTransGen.head (b := eG ⟨c, hcR⟩) ?_ ih
        apply Or.inl
        refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
        simpa using hac }

private lemma cfiCircuit_size_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    (cfiCircuit G u eV eF).size ≤ 55 * Fintype.card V := by
  classical
  have hcardV : Fintype.card V = m + 1 := by
    simpa using (Fintype.card_congr eV).symm
  unfold AlgebraicCircuit.size cfiCircuit
  dsimp
  rw [Fintype.card_fin]
  have hsub : Fintype.card (ReachableGate G u eV eF) ≤ Fintype.card (RawGate G m) := by
    convert Fintype.card_subtype_le (fun g : RawGate G m =>
      Relation.ReflTransGen (rawEdge u eV eF) g (rawOut eV))
  exact le_trans hsub (card_rawGate_le G hreg m hcardV)

private lemma reachable_rawSigma
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (u : V)
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) {g : RawGate G m}
    (hg : Relation.ReflTransGen (rawEdge u eV eF) g (rawOut eV)) :
    Relation.ReflTransGen (rawEdge u eV eF) (rawSigma eF π g) (rawOut eV) := by
  induction hg using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rw [rawSigma_rawOut eV eF π]
  | @head a c hac _ ih =>
    have hac' : rawEdge u eV eF (rawSigma eF π a) (rawSigma eF π c) :=
      rawChildren_rawSigma_imp u eV eF π hac
    exact Relation.ReflTransGen.head hac' ih

private lemma cfiCircuit_symmetric
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (π : CFISymGroup G) :
    (cfiCircuit G u eV eF).ExtendsToAutomorphism
      (Sum.map (cfiActVar π) (cfiActAxiom π)) := by
  let eG := gateFinEquiv G u eV eF
  let σR : ReachableGate G u eV eF → ReachableGate G u eV eF :=
    fun g => ⟨rawSigma eF π g.1, reachable_rawSigma u eV eF π g.2⟩
  have hσR_inv : ∀ g, σR (σR g) = g :=
    fun g => Subtype.ext (rawSigma_involutive eF π g.1)
  let σ : Equiv.Perm (cfiCircuit G u eV eF).Gate :=
    { toFun := fun g => eG (σR (eG.symm g))
      invFun := fun g => eG (σR (eG.symm g))
      left_inv := fun g => by
        dsimp only
        rw [eG.symm_apply_apply, hσR_inv]
        exact eG.apply_symm_apply g
      right_inv := fun g => by
        dsimp only
        rw [eG.symm_apply_apply, hσR_inv]
        exact eG.apply_symm_apply g }
  have hsymm_σ : ∀ g : (cfiCircuit G u eV eF).Gate,
      (eG.symm (σ g)).1 = rawSigma eF π (eG.symm g).1 := by
    intro g
    change (eG.symm (eG (σR (eG.symm g)))).1 = _
    rw [eG.symm_apply_apply]
  refine ⟨σ, ?_, ?_⟩
  · intro x y
    unfold cfiCircuit
    dsimp only
    rw [@Finset.mem_filter _ _ (Classical.decPred _),
        @Finset.mem_filter _ _ (Classical.decPred _)]
    simp only [Finset.mem_univ, true_and, rawEdge]
    change (eG.symm (σ x)).1 ∈ rawChildren u eV eF (eG.symm (σ y)).1 ↔
      (eG.symm x).1 ∈ rawChildren u eV eF (eG.symm y).1
    rw [hsymm_σ x, hsymm_σ y]
    exact mem_rawChildren_rawSigma u eV eF π (eG.symm x).1 (eG.symm y).1
  · intro g
    change rawLabel eF (eG.symm (σ g)).1 =
      (rawLabel eF (eG.symm g).1).mapVar (Sum.map (cfiActVar π) (cfiActAxiom π))
    rw [hsymm_σ g]
    exact rawLabel_rawSigma eF π (eG.symm g).1

/-! ## 4. Symbolic evaluation of `cfiCircuit`, `y`-linearity, and `C(x, F_CFI) = 1` -/

private noncomputable def rawEval
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    RawGate G m → MvPolynomial (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2) :=
  (measure (topRank (G := G) (m := m))).wf.fix fun g rec =>
    match rawLabel eF g with
    | .var z => MvPolynomial.X z
    | .const c => MvPolynomial.C c
    | .add => ∑ w ∈ (rawChildren u eV eF g).attach,
        rec w.1 (topRank_lt_of_mem_rawChildren u eV eF w.2)
    | .mul => ∏ w ∈ (rawChildren u eV eF g).attach,
        rec w.1 (topRank_lt_of_mem_rawChildren u eV eF w.2)

private lemma rawEval_eq
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (g : RawGate G m) :
    rawEval G u eV eF g =
      match rawLabel eF g with
      | .var z => MvPolynomial.X z
      | .const c => MvPolynomial.C c
      | .add => ∑ w ∈ rawChildren u eV eF g, rawEval G u eV eF w
      | .mul => ∏ w ∈ rawChildren u eV eF g, rawEval G u eV eF w := by
  have hfix := (measure (topRank (G := G) (m := m))).wf.fix_eq
    (fun g rec =>
      match rawLabel eF g with
      | .var z => MvPolynomial.X z
      | .const c => MvPolynomial.C c
      | .add => ∑ w ∈ (rawChildren u eV eF g).attach,
          rec w.1 (topRank_lt_of_mem_rawChildren u eV eF w.2)
      | .mul => ∏ w ∈ (rawChildren u eV eF g).attach,
          rec w.1 (topRank_lt_of_mem_rawChildren u eV eF w.2)) g
  change rawEval G u eV eF g = _ at hfix
  rw [hfix]
  cases rawLabel eF g with
  | var z => rfl
  | const c => rfl
  | add => exact Finset.sum_attach (rawChildren u eV eF g) (rawEval G u eV eF)
  | mul => exact Finset.prod_attach (rawChildren u eV eF g) (rawEval G u eV eF)

private noncomputable def gateToRawEmb
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    (cfiCircuit G u eV eF).Gate ↪ RawGate G m where
  toFun g := ((gateFinEquiv G u eV eF).symm g).1
  inj' _ _ h := (gateFinEquiv G u eV eF).symm.injective (Subtype.ext h)

private lemma inChildren_map_val
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (g : (cfiCircuit G u eV eF).Gate) :
    ((cfiCircuit G u eV eF).inChildren g).map (gateToRawEmb G u eV eF) =
      rawChildren u eV eF ((gateFinEquiv G u eV eF).symm g).1 := by
  let eG := gateFinEquiv G u eV eF
  ext w
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxW := ((cfiCircuit G u eV eF).mem_inChildren x g).mp hx
    unfold cfiCircuit at hxW
    exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2
  · intro hw
    have hwR : Relation.ReflTransGen (rawEdge u eV eF) w (rawOut eV) :=
      Relation.ReflTransGen.head hw (eG.symm g).2
    let x : (cfiCircuit G u eV eF).Gate := eG ⟨w, hwR⟩
    refine ⟨x, ?_, ?_⟩
    · rw [(cfiCircuit G u eV eF).mem_inChildren]
      unfold cfiCircuit
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [x, eG]
      rw [Equiv.symm_apply_apply]
      exact hw
    · change (eG.symm (eG ⟨w, hwR⟩)).1 = w
      rw [eG.symm_apply_apply]

private lemma evalGate_eq_rawEval
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (g : (cfiCircuit G u eV eF).Gate) :
    (cfiCircuit G u eV eF).evalGate g =
      rawEval G u eV eF ((gateFinEquiv G u eV eF).symm g).1 := by
  let eG := gateFinEquiv G u eV eF
  suffices ∀ n : ℕ, ∀ g : (cfiCircuit G u eV eF).Gate, topRank (eG.symm g).1 = n →
      (cfiCircuit G u eV eF).evalGate g = rawEval G u eV eF (eG.symm g).1 from
    this (topRank (eG.symm g).1) g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hgn
    rw [(cfiCircuit G u eV eF).evalGate_eq g, rawEval_eq G u eV eF (eG.symm g).1]
    have hlbl : (cfiCircuit G u eV eF).label g = rawLabel eF (eG.symm g).1 := rfl
    rw [hlbl]
    have hchild : ∀ x ∈ (cfiCircuit G u eV eF).inChildren g,
        (cfiCircuit G u eV eF).evalGate x = rawEval G u eV eF (eG.symm x).1 := by
      intro x hx
      have hmem : (eG.symm x).1 ∈ rawChildren u eV eF (eG.symm g).1 := by
        have hxW := ((cfiCircuit G u eV eF).mem_inChildren x g).mp hx
        unfold cfiCircuit at hxW
        exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hxW).2
      have hlt : topRank (eG.symm x).1 < n := by
        rw [← hgn]
        exact topRank_lt_of_mem_rawChildren u eV eF hmem
      exact ih (topRank (eG.symm x).1) hlt x rfl
    cases rawLabel eF (eG.symm g).1 with
    | var z => rfl
    | const c => rfl
    | add =>
      rw [Finset.sum_attach ((cfiCircuit G u eV eF).inChildren g),
          ← inChildren_map_val G u eV eF g, Finset.sum_map]
      exact Finset.sum_congr rfl fun x hx => hchild x hx
    | mul =>
      rw [Finset.prod_attach ((cfiCircuit G u eV eF).inChildren g),
          ← inChildren_map_val G u eV eF g, Finset.prod_map]
      exact Finset.prod_congr rfl fun x hx => hchild x hx

private lemma cfiCircuit_eval_eq_rawOut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    (cfiCircuit G u eV eF).eval = rawEval G u eV eF (rawOut eV) := by
  unfold AlgebraicCircuit.eval
  rw [evalGate_eq_rawEval]
  have hout : ((gateFinEquiv G u eV eF).symm (cfiCircuit G u eV eF).output).1 = rawOut eV := by
    unfold cfiCircuit
    simp
  rw [hout]

private lemma inc_edge_ne {V : Type*} {G : SimpleGraph V} {v : V}
    (eF : Fin 3 ≃ IncidentEdge G v) {r s : Fin 3} (hrs : r ≠ s) :
    (eF r).1 ≠ (eF s).1 := by
  intro heq
  exact hrs (eF.injective (Subtype.ext heq))

private lemma xIn_ne_of_edge_ne {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {e1 e2 : G.edgeSet} (he : e1 ≠ e2) (b1 b2 : ZMod 2) :
    (RawGate.xIn e1 b1 : RawGate G m) ≠ .xIn e2 b2 := by
  intro h; exact he (RawGate.xIn.inj h).1

private lemma xIn_zero_ne_one {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (e : G.edgeSet) :
    (RawGate.xIn e 0 : RawGate G m) ≠ .xIn e 1 := by
  intro h; exact absurd (RawGate.xIn.inj h).2 (by decide)

private lemma isPureX_local
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (v : V) :
    IsPureX (rawEval G u eV eF (.tBad v)) ∧
    IsPureX (rawEval G u eV eF (.tau v)) ∧
    IsPureX (rawEval G u eV eF (.ttau v)) ∧
    IsPureX (rawEval G u eV eF (.onePlusXg v)) ∧
    IsPureX (rawEval G u eV eF (.xfSum v)) := by
  have hconst : IsPureX (rawEval G u eV eF .const1) := by
    rw [rawEval_eq]; exact isPureX_const 1
  have hxIn : ∀ (e : G.edgeSet) (b : ZMod 2), IsPureX (rawEval G u eV eF (.xIn e b)) := by
    intro e b; rw [rawEval_eq]; exact isPureX_var (e, b)
  have hcubic : ∀ i j k : ZMod 2, IsPureX (rawEval G u eV eF (.cubic v i j k)) := by
    intro i j k
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    rw [prod_triple (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) i j)
          (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) i k)
          (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) j k)]
    exact isPureX_mul (isPureX_mul (hxIn _ _) (hxIn _ _)) (hxIn _ _)
  have htBad : IsPureX (rawEval G u eV eF (.tBad v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isPureX_sum _ _ fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
    exact hcubic p.1 p.2.1 p.2.2
  have htau : IsPureX (rawEval G u eV eF (.tau v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    rw [Finset.sum_pair] <;> try (intro h; nomatch h)
    exact isPureX_add hconst htBad
  have httau : IsPureX (rawEval G u eV eF (.ttau v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isPureX_sum _ _ fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
    exact hcubic p.1 p.2.1 p.2.2
  have honePlusXg : IsPureX (rawEval G u eV eF (.onePlusXg v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isPureX_sum _ _ fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hconst
    · exact hxIn _ _
    · exact hxIn _ _
  have hxfSum : IsPureX (rawEval G u eV eF (.xfSum v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isPureX_sum _ _ fun w hw => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact hxIn _ _
  exact ⟨htBad, htau, httau, honePlusXg, hxfSum⟩

private lemma isYLinear_local
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (v : V) :
    IsYLinear (rawEval G u eV eF (.lTtau v)) ∧
    IsYLinear (rawEval G u eV eF (.lTau v)) := by
  classical
  have hxIn : ∀ (e : G.edgeSet) (b : ZMod 2), IsPureX (rawEval G u eV eF (.xIn e b)) := by
    intro e b; rw [rawEval_eq]; exact isPureX_var (e, b)
  have hyv : ∀ i j k : ZMod 2, IsYLinear (rawEval G u eV eF (.yvTriple v i j k)) := by
    intro i j k; rw [rawEval_eq]; exact isYLinear_var _
  have hye : ∀ e : G.edgeSet, IsYLinear (rawEval G u eV eF (.yeIn e)) := by
    intro e; rw [rawEval_eq]; exact isYLinear_var _
  have hloc := isPureX_local G u eV eF v
  have hlTtauTerm : ∀ i j k : ZMod 2, IsYLinear (rawEval G u eV eF (.lTtauTerm v i j k)) := by
    intro i j k
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    rw [prod_triple (hab := xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) (1 + j) (1 + k))]
      <;> try (intro h; nomatch h)
    exact isPureX_mul_yLinear (isPureX_mul (hxIn _ _) (hxIn _ _)) (hyv i j k)
  have hlTtau : IsYLinear (rawEval G u eV eF (.lTtau v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isYLinear_sum _ _ fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
    exact hlTtauTerm p.1 p.2.1 p.2.2
  have hlTauTerm : ∀ i j k : ZMod 2, IsYLinear (rawEval G u eV eF (.lTauTerm v i j k)) := by
    intro i j k
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    split_ifs
    · rw [prod_triple] <;> try (intro h; nomatch h)
      exact isPureX_mul_yLinear (isPureX_mul (hxIn _ _) hloc.2.2.2.1) (hyv i j k)
    · rw [prod_triple (hab := xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) (1 + j) k)]
        <;> try (intro h; nomatch h)
      exact isPureX_mul_yLinear (isPureX_mul (hxIn _ _) (hxIn _ _)) (hyv i j k)
  have hlTauEdgeE : IsYLinear (rawEval G u eV eF (.lTauEdgeE v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    rw [Finset.prod_pair] <;> try (intro h; nomatch h)
    exact isPureX_mul_yLinear hloc.2.2.2.2 (hye _)
  have hlTau : IsYLinear (rawEval G u eV eF (.lTau v)) := by
    rw [rawEval_eq]
    dsimp [rawLabel, rawChildren]
    refine isYLinear_sum _ _ fun w hw => ?_
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨p, rfl⟩ | rfl | rfl
    · exact hlTauTerm p.1 p.2.1 p.2.2
    · exact hlTauEdgeE
    · exact hye _
  exact ⟨hlTtau, hlTau⟩

private lemma uTmuPrev_ne_ttau_vStep
    {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) :
    uTmuPrev (G := G) eV s ≠ .ttau (vStep eV s) := by
  unfold uTmuPrev vStep
  split_ifs with hs0
  · intro h
    have hfin := eV.injective (RawGate.ttau.inj h)
    have hval : (0 : Fin (m + 1)).1 = (⟨s.1 + 1, Nat.succ_lt_succ s.2⟩ : Fin (m + 1)).1 :=
      congrArg Fin.val hfin
    change 0 = s.1 + 1 at hval
    omega
  · intro h; nomatch h

private lemma uMuPrev_ne_tBad {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) (v : V) :
    uMuPrev (G := G) eV s ≠ .tBad v := by
  unfold uMuPrev; split_ifs <;> (intro h; nomatch h)

private lemma uMuPrev_ne_ttau {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) (v : V) :
    uMuPrev (G := G) eV s ≠ .ttau v := by
  unfold uMuPrev; split_ifs <;> (intro h; nomatch h)

private lemma uTmuPrev_ne_tBad {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) (v : V) :
    uTmuPrev (G := G) eV s ≠ .tBad v := by
  unfold uTmuPrev; split_ifs <;> (intro h; nomatch h)

private lemma uTmuPrev_ne_lTtau {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) (v : V) :
    uTmuPrev (G := G) eV s ≠ .lTtau v := by
  unfold uTmuPrev; split_ifs <;> (intro h; nomatch h)

private lemma cLinPrev_ne_tBad {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (s : Fin m) (v : V) :
    cLinPrev (G := G) eV s ≠ .tBad v := by
  unfold cLinPrev; split_ifs <;> (intro h; nomatch h)

private lemma step_purity_and_yLinear
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (k : ℕ) (hk : k < m) :
    IsPureX (rawEval G u eV eF (.uMuAdd ⟨k, hk⟩)) ∧
    IsPureX (rawEval G u eV eF (.uTmuAdd ⟨k, hk⟩)) ∧
    IsYLinear (rawEval G u eV eF (.cLinAdd ⟨k, hk⟩)) := by
  induction k with
  | zero =>
    let s : Fin m := ⟨0, hk⟩
    have hprevMu : IsPureX (rawEval G u eV eF (uMuPrev eV s)) :=
      (isPureX_local G u eV eF (eV 0)).2.1
    have hprevTmu : IsPureX (rawEval G u eV eF (uTmuPrev eV s)) :=
      (isPureX_local G u eV eF (eV 0)).2.2.1
    have hprevLin : IsYLinear (rawEval G u eV eF (cLinPrev eV s)) :=
      (isYLinear_local G u eV eF (eV 0)).2
    have hloc := isPureX_local G u eV eF (vStep eV s)
    have hyloc := isYLinear_local G u eV eF (vStep eV s)
    refine ⟨?_, ?_, ?_⟩
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isPureX_add (isPureX_add ?_ hloc.2.1) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uMuPrev_ne_tBad eV s _)]
        exact isPureX_mul hprevMu hloc.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_ttau_vStep eV s)]
        exact isPureX_mul hprevTmu hloc.2.2.1
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isPureX_add (isPureX_add ?_ hloc.2.2.1) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uMuPrev_ne_ttau eV s _)]
        exact isPureX_mul hprevMu hloc.2.2.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_tBad eV s _)]
        exact isPureX_mul hprevTmu hloc.1
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isYLinear_add (isYLinear_add ?_ hyloc.2) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (cLinPrev_ne_tBad eV s _)]
        exact isYLinear_mul_pureX hprevLin hloc.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_lTtau eV s _)]
        exact isPureX_mul_yLinear hprevTmu hyloc.1
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    obtain ⟨ihMu, ihTmu, ihLin⟩ := ih hk'
    let s : Fin m := ⟨k + 1, hk⟩
    have hprevMu : IsPureX (rawEval G u eV eF (uMuPrev eV s)) := by
      simpa [uMuPrev, s] using ihMu
    have hprevTmu : IsPureX (rawEval G u eV eF (uTmuPrev eV s)) := by
      simpa [uTmuPrev, s] using ihTmu
    have hprevLin : IsYLinear (rawEval G u eV eF (cLinPrev eV s)) := by
      simpa [cLinPrev, s] using ihLin
    have hloc := isPureX_local G u eV eF (vStep eV s)
    have hyloc := isYLinear_local G u eV eF (vStep eV s)
    refine ⟨?_, ?_, ?_⟩
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isPureX_add (isPureX_add ?_ hloc.2.1) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uMuPrev_ne_tBad eV s _)]
        exact isPureX_mul hprevMu hloc.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_ttau_vStep eV s)]
        exact isPureX_mul hprevTmu hloc.2.2.1
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isPureX_add (isPureX_add ?_ hloc.2.2.1) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uMuPrev_ne_ttau eV s _)]
        exact isPureX_mul hprevMu hloc.2.2.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_tBad eV s _)]
        exact isPureX_mul hprevTmu hloc.1
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      refine isYLinear_add (isYLinear_add ?_ hyloc.2) ?_
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (cLinPrev_ne_tBad eV s _)]
        exact isYLinear_mul_pureX hprevLin hloc.1
      · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
        rw [Finset.prod_pair (uTmuPrev_ne_lTtau eV s _)]
        exact isPureX_mul_yLinear hprevTmu hyloc.1

private lemma cfiCircuit_isYLinear
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    IsYLinear (cfiCircuit G u eV eF).eval := by
  rw [cfiCircuit_eval_eq_rawOut]
  unfold rawOut
  split_ifs with hm
  · exact (isYLinear_local G u eV eF (eV 0)).2
  · exact (step_purity_and_yLinear G u eV eF (m - 1)
      (Nat.sub_lt (Nat.pos_of_ne_zero hm) Nat.one_pos)).2.2

private lemma zmod2_one_add_eq_one_sub (b : ZMod 2) : 1 + b = 1 - b := by
  revert b; decide

private lemma ite_zmod2_X_eq
    {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) (b : ZMod 2) :
    (if b = 0 then MvPolynomial.X (e, 0) else MvPolynomial.X (e, 1) :
      MvPolynomial (CFIVar G) (ZMod 2)) =
    MvPolynomial.X (e, b) := by
  rcases zmod2_cases b with rfl | rfl <;> simp

private lemma mvPoly_C_zmod2_eq_ite
    {V : Type*} (G : SimpleGraph V) (c : ZMod 2) :
    (MvPolynomial.C c : MvPolynomial (CFIVar G) (ZMod 2)) =
      if c = 0 then 0 else 1 := by
  rcases zmod2_cases c with rfl | rfl <;> simp

private lemma evalAxioms_local
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) (v : V) :
    let Φ := evalAxioms (cfiAxiom G u 1)
    Φ (rawEval G u eV eF (.tBad v)) = tBadPoly G u v (eF v) ∧
    Φ (rawEval G u eV eF (.tau v)) = tauPoly G u v (eF v) ∧
    Φ (rawEval G u eV eF (.ttau v)) = ttauPoly G u v (eF v) ∧
    Φ (rawEval G u eV eF (.lTtau v)) = ttauPoly G u v (eF v) ∧
    Φ (rawEval G u eV eF (.lTau v)) = tauPoly G u v (eF v) := by
  intro Φ
  have hconst : Φ (rawEval G u eV eF .const1) = 1 := by
    rw [rawEval_eq]; simp [Φ, rawLabel, evalAxioms]
  have hxIn : ∀ (e : G.edgeSet) (b : ZMod 2),
      Φ (rawEval G u eV eF (.xIn e b)) = MvPolynomial.X (e, b) := by
    intro e b; rw [rawEval_eq]; simp [Φ, rawLabel, evalAxioms]
  have hyv : ∀ i j k : ZMod 2,
      Φ (rawEval G u eV eF (.yvTriple v i j k)) =
        (MvPolynomial.X ((eF v 0).1, i) + MvPolynomial.X ((eF v 1).1, j) +
          MvPolynomial.X ((eF v 2).1, k)) -
        (if i + j + k + aTarget u v = 0 then 0 else 1) := by
    intro i j k
    rw [rawEval_eq]
    dsimp [Φ, rawLabel, evalAxioms]
    rw [MvPolynomial.aeval_X, Sum.elim_inr, cfiAxiom_vertex_mkLocal G u v 1 (eF v) i j k,
      mvPoly_C_zmod2_eq_ite]
    rfl
  have hye : ∀ e : G.edgeSet,
      Φ (rawEval G u eV eF (.yeIn e)) =
        MvPolynomial.X (e, 0) + MvPolynomial.X (e, 1) - 1 := by
    intro e; rw [rawEval_eq]; simp [Φ, rawLabel, evalAxioms, cfiAxiom]
  have hcubic : ∀ i j k : ZMod 2,
      Φ (rawEval G u eV eF (.cubic v i j k)) =
        MvPolynomial.X ((eF v 0).1, i) *
        MvPolynomial.X ((eF v 1).1, j) *
        MvPolynomial.X ((eF v 2).1, k) := by
    intro i j k
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [prod_triple (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) i j)
          (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) i k)
          (xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) j k),
        map_mul, map_mul, hxIn, hxIn, hxIn]
  have htBad : Φ (rawEval G u eV eF (.tBad v)) = tBadPoly G u v (eF v) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.sum_image
          (fun ⟨x1, x2, x3⟩ _ ⟨y1, y2, y3⟩ _ h => by
            rcases RawGate.cubic.inj h with ⟨_, rfl, rfl, rfl⟩; rfl),
        map_sum, Finset.sum_filter]
    unfold tBadPoly
    refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    by_cases h : i + j + k = aTarget u v
    · simp [h]
    · simp [h, hcubic i j k]
  have htau : Φ (rawEval G u eV eF (.tau v)) = tauPoly G u v (eF v) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.sum_pair] <;> try (intro h; nomatch h)
    rw [map_add, hconst, htBad]
    rfl
  have httau : Φ (rawEval G u eV eF (.ttau v)) = ttauPoly G u v (eF v) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.sum_image
          (fun ⟨x1, x2, x3⟩ _ ⟨y1, y2, y3⟩ _ h => by
            rcases RawGate.cubic.inj h with ⟨_, rfl, rfl, rfl⟩; rfl),
        map_sum, Finset.sum_filter]
    unfold ttauPoly
    refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    by_cases h : i + j + k = aTarget u v
    · simp [h, hcubic i j k]
    · simp [h]
  have hlTtauTerm : ∀ i j k : ZMod 2,
      Φ (rawEval G u eV eF (.lTtauTerm v i j k)) =
        MvPolynomial.X ((eF v 1).1, 1 - j) *
        MvPolynomial.X ((eF v 2).1, 1 - k) *
        ((MvPolynomial.X ((eF v 0).1, i) + MvPolynomial.X ((eF v 1).1, j) +
          MvPolynomial.X ((eF v 2).1, k)) -
          if i + j + k + aTarget u v = 0 then 0 else 1) := by
    intro i j k
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [prod_triple (hab := xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) (1 + j) (1 + k))]
      <;> try (intro h; nomatch h)
    rw [map_mul, map_mul, hxIn, hxIn, hyv i j k,
      zmod2_one_add_eq_one_sub j, zmod2_one_add_eq_one_sub k]
  have hlTtau : Φ (rawEval G u eV eF (.lTtau v)) = ttauPoly G u v (eF v) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.sum_image
          (fun ⟨x1, x2, x3⟩ _ ⟨y1, y2, y3⟩ _ h => by
            rcases RawGate.lTtauTerm.inj h with ⟨_, rfl, rfl, rfl⟩; rfl),
        map_sum, Finset.sum_filter]
    have hid := local_ttau_ring_identity
      (R := MvPolynomial (CFIVar G) (ZMod 2)) zmod2_two_eq_zero
      (MvPolynomial.X ((eF v 0).1, 0)) (MvPolynomial.X ((eF v 0).1, 1))
      (MvPolynomial.X ((eF v 1).1, 0)) (MvPolynomial.X ((eF v 1).1, 1))
      (MvPolynomial.X ((eF v 2).1, 0)) (MvPolynomial.X ((eF v 2).1, 1))
      (aTarget u v)
    dsimp only at hid
    simp only [ite_zmod2_X_eq] at hid
    refine (Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_).trans hid
    by_cases h : i + j + k = aTarget u v
    · simp [h, hlTtauTerm i j k]
    · simp [h]
  have honePlusXg : Φ (rawEval G u eV eF (.onePlusXg v)) =
      1 + MvPolynomial.X ((eF v 2).1, 0) + MvPolynomial.X ((eF v 2).1, 1) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [sum_triple (hbc := xIn_zero_ne_one (eF v 2).1)] <;> try (intro h; nomatch h)
    rw [map_add, map_add, hconst, hxIn, hxIn]
  have hxfSum : Φ (rawEval G u eV eF (.xfSum v)) =
      MvPolynomial.X ((eF v 1).1, 0) + MvPolynomial.X ((eF v 1).1, 1) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.sum_pair (xIn_zero_ne_one (eF v 1).1), map_add, hxIn, hxIn]
  have hlTauTerm : ∀ i j k : ZMod 2,
      Φ (rawEval G u eV eF (.lTauTerm v i j k)) =
        if i + j + k = aTarget u v then
          MvPolynomial.X ((eF v 1).1, 1 - j) *
          (1 + MvPolynomial.X ((eF v 2).1, 0) + MvPolynomial.X ((eF v 2).1, 1)) *
          ((MvPolynomial.X ((eF v 0).1, i) + MvPolynomial.X ((eF v 1).1, j) +
            MvPolynomial.X ((eF v 2).1, k)) -
            if i + j + k + aTarget u v = 0 then 0 else 1)
        else
          MvPolynomial.X ((eF v 1).1, 1 - j) *
          MvPolynomial.X ((eF v 2).1, k) *
          ((MvPolynomial.X ((eF v 0).1, i) + MvPolynomial.X ((eF v 1).1, j) +
            MvPolynomial.X ((eF v 2).1, k)) -
            if i + j + k + aTarget u v = 0 then 0 else 1) := by
    intro i j k
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    by_cases h : i + j + k = aTarget u v
    · simp only [h, ite_true]
      rw [prod_triple] <;> try (intro hne; nomatch hne)
      rw [map_mul, map_mul, hxIn, honePlusXg, hyv i j k, zmod2_one_add_eq_one_sub j, h]
    · simp only [h, ite_false]
      rw [prod_triple (hab := xIn_ne_of_edge_ne (inc_edge_ne (eF v) (by decide)) (1 + j) k)]
        <;> try (intro hne; nomatch hne)
      rw [map_mul, map_mul, hxIn, hxIn, hyv i j k, zmod2_one_add_eq_one_sub j]
  have hlTauEdgeE : Φ (rawEval G u eV eF (.lTauEdgeE v)) =
      (MvPolynomial.X ((eF v 1).1, 0) + MvPolynomial.X ((eF v 1).1, 1)) *
      (MvPolynomial.X ((eF v 0).1, 0) + MvPolynomial.X ((eF v 0).1, 1) - 1) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    rw [Finset.prod_pair] <;> try (intro h; nomatch h)
    rw [map_mul, hxfSum, hye]
  have hlTau : Φ (rawEval G u eV eF (.lTau v)) = tauPoly G u v (eF v) := by
    rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
    have hinj : Function.Injective
        (fun p : ZMod 2 × ZMod 2 × ZMod 2 =>
          (RawGate.lTauTerm v p.1 p.2.1 p.2.2 : RawGate G m)) := by
      intro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ h
      rcases RawGate.lTauTerm.inj h with ⟨_, rfl, rfl, rfl⟩
      rfl
    have hgd : ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
        (RawGate.lTauTerm v p.1 p.2.1 p.2.2 : RawGate G m) ≠ .lTauEdgeE v :=
      fun _ h => nomatch h
    have hge : ∀ p : ZMod 2 × ZMod 2 × ZMod 2,
        (RawGate.lTauTerm v p.1 p.2.1 p.2.2 : RawGate G m) ≠ .yeIn (eF v 1).1 :=
      fun _ h => nomatch h
    have hde : (RawGate.lTauEdgeE v : RawGate G m) ≠ .yeIn (eF v 1).1 :=
      fun h => nomatch h
    rw [sum_image_union_pair _ hinj hgd hge hde,
        map_add, map_add, map_sum, hlTauEdgeE, hye]
    have hid := local_tau_ring_identity
      (R := MvPolynomial (CFIVar G) (ZMod 2)) zmod2_two_eq_zero
      (MvPolynomial.X ((eF v 0).1, 0)) (MvPolynomial.X ((eF v 0).1, 1))
      (MvPolynomial.X ((eF v 1).1, 0)) (MvPolynomial.X ((eF v 1).1, 1))
      (MvPolynomial.X ((eF v 2).1, 0)) (MvPolynomial.X ((eF v 2).1, 1))
      (aTarget u v)
    dsimp only at hid
    simp only [ite_zmod2_X_eq] at hid
    have hsum_eq : (∑ p : ZMod 2 × ZMod 2 × ZMod 2,
        Φ (rawEval G u eV eF (.lTauTerm v p.1 p.2.1 p.2.2))) = _ :=
      Finset.sum_congr rfl fun p _ => hlTauTerm p.1 p.2.1 p.2.2
    rw [hsum_eq]
    exact hid
  exact ⟨htBad, htau, httau, hlTtau, hlTau⟩

private lemma evalAxioms_step_eq_muPairFin
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    (k : ℕ) (hk : k < m) :
    let Φ := evalAxioms (cfiAxiom G u 1)
    let mp := muPairFin G u eF eV (k + 1) (Nat.succ_lt_succ hk)
    Φ (rawEval G u eV eF (.uMuAdd ⟨k, hk⟩)) = mp.1 ∧
    Φ (rawEval G u eV eF (.uTmuAdd ⟨k, hk⟩)) = mp.2 ∧
    Φ (rawEval G u eV eF (.cLinAdd ⟨k, hk⟩)) = mp.1 := by
  intro Φ
  induction k with
  | zero =>
    let s : Fin m := ⟨0, hk⟩
    have h0 := evalAxioms_local G u eV eF (eV 0)
    have h1 := evalAxioms_local G u eV eF (vStep eV s)
    have hprevMu : Φ (rawEval G u eV eF (uMuPrev eV s)) =
        (muPairFin G u eF eV 0 (Nat.zero_lt_succ m)).1 := h0.2.1
    have hprevTmu : Φ (rawEval G u eV eF (uTmuPrev eV s)) =
        (muPairFin G u eF eV 0 (Nat.zero_lt_succ m)).2 := h0.2.2.1
    have hprevLin : Φ (rawEval G u eV eF (cLinPrev eV s)) =
        (muPairFin G u eF eV 0 (Nat.zero_lt_succ m)).1 := h0.2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.uMuMul1 s), rawEval_eq G u eV eF (.uMuMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (uMuPrev_ne_tBad eV s _),
          Finset.prod_pair (uTmuPrev_ne_ttau_vStep eV s),
          map_mul, map_mul, hprevMu, hprevTmu, h1.1, h1.2.1, h1.2.2.1]
      rfl
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.uTmuMul1 s), rawEval_eq G u eV eF (.uTmuMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (uMuPrev_ne_ttau eV s _),
          Finset.prod_pair (uTmuPrev_ne_tBad eV s _),
          map_mul, map_mul, hprevMu, hprevTmu, h1.1, h1.2.2.1]
      rfl
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.cLinMul1 s), rawEval_eq G u eV eF (.cLinMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (cLinPrev_ne_tBad eV s _),
          Finset.prod_pair (uTmuPrev_ne_lTtau eV s _),
          map_mul, map_mul, hprevLin, hprevTmu, h1.1, h1.2.2.2.1, h1.2.2.2.2]
      rfl
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    obtain ⟨ihMu, ihTmu, ihLin⟩ := ih hk'
    let s : Fin m := ⟨k + 1, hk⟩
    have h1 := evalAxioms_local G u eV eF (vStep eV s)
    have hprevMu : Φ (rawEval G u eV eF (uMuPrev eV s)) =
        (muPairFin G u eF eV (k + 1) (Nat.succ_lt_succ hk')).1 := by
      simpa [uMuPrev, s] using ihMu
    have hprevTmu : Φ (rawEval G u eV eF (uTmuPrev eV s)) =
        (muPairFin G u eF eV (k + 1) (Nat.succ_lt_succ hk')).2 := by
      simpa [uTmuPrev, s] using ihTmu
    have hprevLin : Φ (rawEval G u eV eF (cLinPrev eV s)) =
        (muPairFin G u eF eV (k + 1) (Nat.succ_lt_succ hk')).1 := by
      simpa [cLinPrev, s] using ihLin
    refine ⟨?_, ?_, ?_⟩
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.uMuMul1 s), rawEval_eq G u eV eF (.uMuMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (uMuPrev_ne_tBad eV s _),
          Finset.prod_pair (uTmuPrev_ne_ttau_vStep eV s),
          map_mul, map_mul, hprevMu, hprevTmu, h1.1, h1.2.1, h1.2.2.1]
      rfl
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.uTmuMul1 s), rawEval_eq G u eV eF (.uTmuMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (uMuPrev_ne_ttau eV s _),
          Finset.prod_pair (uTmuPrev_ne_tBad eV s _),
          map_mul, map_mul, hprevMu, hprevTmu, h1.1, h1.2.2.1]
      rfl
    · rw [rawEval_eq]; dsimp [rawLabel, rawChildren]
      rw [sum_triple] <;> try (intro h; nomatch h)
      rw [map_add, map_add,
          rawEval_eq G u eV eF (.cLinMul1 s), rawEval_eq G u eV eF (.cLinMul2 s)]
      dsimp [rawLabel, rawChildren]
      rw [Finset.prod_pair (cLinPrev_ne_tBad eV s _),
          Finset.prod_pair (uTmuPrev_ne_lTtau eV s _),
          map_mul, map_mul, hprevLin, hprevTmu, h1.1, h1.2.2.2.1, h1.2.2.2.2]
      rfl

private lemma cfiCircuit_evalAxioms_eq_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V) {m : ℕ}
    (eV : Fin (m + 1) ≃ V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v) :
    evalAxioms (cfiAxiom G u 1) (cfiCircuit G u eV eF).eval = 1 := by
  rw [cfiCircuit_eval_eq_rawOut]
  unfold rawOut
  cases m with
  | zero =>
    simp only [↓reduceDIte]
    rw [(evalAxioms_local G u eV eF (eV 0)).2.2.2.2]
    exact muPairFin_last_eq_one G hreg u eF eV
  | succ m' =>
    have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
    have hstep := (evalAxioms_step_eq_muPairFin G u eV eF m' (Nat.lt_succ_self m')).2.2
    rw [hstep]
    exact muPairFin_last_eq_one G hreg u eF eV

/-- Packaging `cfiCircuit` as a `Γ(G)`-symmetric `y`-linear IPS refutation of size `≤ 55 |V|`. -/
theorem exists_cfi_linear_sym_ips_refutation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (u : V) :
    ∃ C : AlgebraicCircuit (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2),
      IsSymLinearIPSRefutation (cfiAxiom G u 1)
        (cfiActVar (G := G)) (cfiActAxiom (G := G)) C ∧
      C.size ≤ 55 * Fintype.card V := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  let m : ℕ := Fintype.card V - 1
  have hcard : Fintype.card V = m + 1 := (Nat.sub_add_cancel hpos).symm
  let eV : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v := incEquiv G hreg
  refine ⟨cfiCircuit G u eV eF, ?_, cfiCircuit_size_le G hreg u eV eF⟩
  have hylin := cfiCircuit_isYLinear G u eV eF
  exact
    { equivariant := cfiAxiom_equivariant G u 1
      certificate :=
        ⟨evalZeroY_eq_zero_of_isYLinear hylin,
         cfiCircuit_evalAxioms_eq_one G hreg u eV eF⟩
      yLinear := hylin
      symmetric := cfiCircuit_symmetric G u eV eF }

end TruthMines.Results.CFILinearSymmetricIPS
