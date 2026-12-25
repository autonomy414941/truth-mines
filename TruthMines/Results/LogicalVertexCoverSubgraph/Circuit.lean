module

public import TruthMines.Results.LogicalVertexCoverSubgraph.LagrangeAndWidth

/-!
# Rigid `(Sym_n × Sym_m)`-Symmetric Algebraic Circuits of Cubic Size and Quadratic Orbit Size

Constructs explicit rigid `(Sym_n × Sym_m)`-symmetric algebraic circuits over `ℚ` computing
`(counterexamplePattern n m).subPoly n m` for all `n, m ∈ ℕ`, with total gate-plus-wire size
`‖C‖ ≤ 12 * (n + m + 1) ^ 3` and maximum gate orbit size `maxOrb(C) ≤ (n + m + 1) ^ 2`.
-/

@[expose] public section

namespace TruthMines.Results.LogicalVertexCoverSubgraph

/-- Unfolding equation for `evalGate`. -/
theorem MatrixCircuit.evalGate_eq {n m : ℕ} {F : Type*} [CommRing F]
    (C : MatrixCircuit n m F) (g : C.Gate) :
    C.evalGate g =
      match C.label g with
      | .var ij => MvPolynomial.X ij
      | .const c => MvPolynomial.C c
      | .add => ∑ u ∈ (C.inChildren g).attach,
          (C.wireMult u.1 g : MvPolynomial (Fin n × Fin m) F) * C.evalGate u.1
      | .mul => ∏ u ∈ (C.inChildren g).attach,
          (C.evalGate u.1) ^ (C.wireMult u.1 g) :=
  C.wires_wf.fix_eq _ g

/-! ## 1. Base-regime constant-`1` circuit (`n < 4 ∨ m < 3`) -/

/-- Single-gate constant-`1` circuit over `ℚ[X_{n,m}]`. -/
def oneMatrixCircuit (n m : ℕ) : MatrixCircuit n m ℚ where
  Gate := Unit
  wireMult _ _ := 0
  label _ := .const 1
  output := ()
  input_label_injective g₁ g₂ _ _ := Subsingleton.elim g₁ g₂
  acyclic g h := by
    cases h with
    | single h0 => exact Nat.lt_irrefl 0 h0
    | tail _ h0 => exact Nat.lt_irrefl 0 h0
  label_iff_inDeg _ := by simp [MatrixGateLabel.isInput]
  unique_output g := by cases g; simp
  connected g := by cases g; exact Relation.ReflTransGen.refl

lemma oneMatrixCircuit_props (n m : ℕ) :
    (oneMatrixCircuit n m).IsMatrixSymmetric ∧
    (oneMatrixCircuit n m).IsRigid ∧
    (oneMatrixCircuit n m).eval = 1 ∧
    (oneMatrixCircuit n m).totalSize ≤ 12 * (n + m + 1) ^ 3 ∧
    (oneMatrixCircuit n m).maxOrb ≤ (n + m + 1) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro π
    exact ⟨1, fun _ _ => rfl, fun _ => rfl⟩
  · intro τ _ _ _
    ext x
    cases x
    rfl
  · rw [MatrixCircuit.eval, MatrixCircuit.evalGate_eq]
    dsimp [oneMatrixCircuit]
  · unfold MatrixCircuit.totalSize oneMatrixCircuit
    simp only [Fintype.card_unit, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, add_zero]
    have hpow : 1 ≤ (n + m + 1) ^ 3 := Nat.one_le_pow 3 (n + m + 1) (by omega)
    omega
  · unfold MatrixCircuit.maxOrb
    rw [Finset.sup_le_iff]
    intro g _
    have hle : ((oneMatrixCircuit n m).gateOrbit g).card ≤ Fintype.card Unit :=
      Finset.card_le_univ _
    have hpow : 1 ≤ (n + m + 1) ^ 2 := Nat.one_le_pow 2 (n + m + 1) (by omega)
    simpa using le_trans hle hpow

/-! ## 2. Six-layer rigid `(Sym_n × Sym_m)`-symmetric Lagrange circuit (`4 ≤ n`, `3 ≤ m`) -/

/-- Deduplicated finite set of rational field constants `{a_t} ∪ {lagrangeCoeff n r t}`
appearing as constant input gate labels. -/
noncomputable def constFinset (n r : ℕ) : Finset ℚ :=
  (Finset.univ.image (@aPt n)) ∪ (Finset.univ.image (lagrangeCoeff n r))

lemma aPt_mem_constFinset (n r : ℕ) (t : Fin (n + 1)) :
    @aPt n t ∈ constFinset n r :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

lemma lagrangeCoeff_mem_constFinset (n r : ℕ) (t : Fin (n + 1)) :
    lagrangeCoeff n r t ∈ constFinset n r :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

lemma card_constFinset_le (n r : ℕ) :
    (constFinset n r).card ≤ 2 * (n + 1) := by
  calc
    (constFinset n r).card
        ≤ (Finset.univ.image (@aPt n)).card +
            (Finset.univ.image (lagrangeCoeff n r)).card :=
      Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin (n + 1))).card +
          (Finset.univ : Finset (Fin (n + 1))).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * (n + 1) := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega

/-- Gate set of the 6-layer rigid `(Sym_n × Sym_m)`-symmetric algebraic circuit computing
`targetSubPoly n m`. -/
inductive LVGate (n m : ℕ)
  | varIn : Fin n → Fin m → LVGate n m
  | constIn : { c : ℚ // c ∈ constFinset n (n / 2) } → LVGate n m
  | otherProd : Fin m → Fin n → LVGate n m
  | scaledOther : Fin m → Fin n → Fin (n + 1) → LVGate n m
  | choiceFactor : Fin m → Fin n → Fin (n + 1) → LVGate n m
  | termProd : Fin m → Fin (n + 1) → LVGate n m
  | outGate : LVGate n m

/-- Sum-of-products decomposition type used to equip `LVGate n m` with `Fintype` and compute
gate/wire sums cleanly. -/
abbrev LVGateSum (n m : ℕ) :=
  (Fin n × Fin m) ⊕
  { c : ℚ // c ∈ constFinset n (n / 2) } ⊕
  (Fin m × Fin n) ⊕
  (Fin m × Fin n × Fin (n + 1)) ⊕
  (Fin m × Fin n × Fin (n + 1)) ⊕
  (Fin m × Fin (n + 1)) ⊕
  Unit

/-- Explicit equivalence between `LVGate n m` and `LVGateSum n m`. -/
def lvGateEquiv (n m : ℕ) : LVGate n m ≃ LVGateSum n m where
  toFun
    | .varIn i j => .inl (i, j)
    | .constIn c => .inr (.inl c)
    | .otherProd jStar i => .inr (.inr (.inl (jStar, i)))
    | .scaledOther jStar i t => .inr (.inr (.inr (.inl (jStar, i, t))))
    | .choiceFactor jStar i t => .inr (.inr (.inr (.inr (.inl (jStar, i, t)))))
    | .termProd jStar t => .inr (.inr (.inr (.inr (.inr (.inl (jStar, t))))))
    | .outGate => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl (i, j) => .varIn i j
    | .inr (.inl c) => .constIn c
    | .inr (.inr (.inl (jStar, i))) => .otherProd jStar i
    | .inr (.inr (.inr (.inl (jStar, i, t)))) => .scaledOther jStar i t
    | .inr (.inr (.inr (.inr (.inl (jStar, i, t))))) => .choiceFactor jStar i t
    | .inr (.inr (.inr (.inr (.inr (.inl (jStar, t)))))) => .termProd jStar t
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .outGate
  left_inv g := by cases g <;> rfl
  right_inv s := by
    rcases s with ⟨i, j⟩ | c | ⟨jStar, i⟩ | ⟨jStar, i, t⟩ | ⟨jStar, i, t⟩ | ⟨jStar, t⟩ | ⟨⟩ <;> rfl

noncomputable instance instDecidableEqLVGate (n m : ℕ) : DecidableEq (LVGate n m) :=
  Classical.decEq _

noncomputable instance instFintypeLVGate (n m : ℕ) : Fintype (LVGate n m) :=
  Fintype.ofEquiv (LVGateSum n m) (lvGateEquiv n m).symm

/-- Topological layer index (`0` through `5`) of gates in `LVGate n m`. -/
def lvLayer {n m : ℕ} : LVGate n m → ℕ
  | .varIn _ _ => 0
  | .constIn _ => 0
  | .otherProd _ _ => 1
  | .scaledOther _ _ _ => 2
  | .choiceFactor _ _ _ => 3
  | .termProd _ _ => 4
  | .outGate => 5

/-- Gate labels on `LVGate n m`. -/
def lvLabel {n m : ℕ} : LVGate n m → MatrixGateLabel n m ℚ
  | .varIn i j => .var (i, j)
  | .constIn c => .const c.1
  | .otherProd _ _ => .mul
  | .scaledOther _ _ _ => .mul
  | .choiceFactor _ _ _ => .add
  | .termProd _ _ => .mul
  | .outGate => .add

/-- Wire multiplicities (all in `{0, 1}`) between gates of `LVGate n m`. -/
noncomputable def lvWireMult {n m : ℕ} : LVGate n m → LVGate n m → ℕ
  | .varIn i j, .otherProd jStar i' => if i = i' ∧ j ≠ jStar then 1 else 0
  | .constIn c, .scaledOther _ _ t => if c.1 = @aPt n t then 1 else 0
  | .otherProd jStar i, .scaledOther jStar' i' _ => if jStar = jStar' ∧ i = i' then 1 else 0
  | .varIn i j, .choiceFactor jStar i' _ => if i = i' ∧ j = jStar then 1 else 0
  | .scaledOther jStar i t, .choiceFactor jStar' i' t' =>
      if jStar = jStar' ∧ i = i' ∧ t = t' then 1 else 0
  | .constIn c, .termProd _ t => if c.1 = lagrangeCoeff n (n / 2) t then 1 else 0
  | .choiceFactor jStar _ t, .termProd jStar' t' => if jStar = jStar' ∧ t = t' then 1 else 0
  | .termProd _ _, .outGate => 1
  | _, _ => 0

lemma lvWireMult_eq_zero_or_one {n m : ℕ} (u v : LVGate n m) :
    lvWireMult u v = 0 ∨ lvWireMult u v = 1 := by
  cases u <;> cases v <;> simp only [lvWireMult] <;> (try split_ifs) <;> simp

lemma lvLayer_lt_of_wire {n m : ℕ} {u v : LVGate n m}
    (h : 0 < lvWireMult u v) : lvLayer u < lvLayer v := by
  cases u <;> cases v <;> simp only [lvWireMult, lvLayer] at h ⊢ <;> omega

lemma lvLayer_lt_of_transGen {n m : ℕ} {u v : LVGate n m}
    (h : Relation.TransGen (fun a b : LVGate n m => 0 < lvWireMult a b) u v) :
    lvLayer u < lvLayer v := by
  induction h with
  | single h1 => exact lvLayer_lt_of_wire h1
  | tail _ h2 ih => exact Nat.lt_trans ih (lvLayer_lt_of_wire h2)

lemma lvInput_label_injective {n m : ℕ}
    (g₁ g₂ : LVGate n m) (hin : (lvLabel g₁).isInput = true)
    (hEq : lvLabel g₁ = lvLabel g₂) : g₁ = g₂ := by
  cases g₁ <;> simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true] at hin
  · rename_i i₁ j₁
    cases g₂ <;> simp only [lvLabel, reduceCtorEq] at hEq
    rename_i i₂ j₂
    rcases MatrixGateLabel.var.inj hEq with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    rfl
  · rename_i c₁
    cases g₂ <;> simp only [lvLabel, reduceCtorEq] at hEq
    rename_i c₂
    exact congrArg LVGate.constIn (Subtype.ext (MatrixGateLabel.const.inj hEq))

lemma lvLabel_iff_inDeg {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) (g : LVGate n m) :
    (∀ u : LVGate n m, lvWireMult u g = 0) ↔ (lvLabel g).isInput = true := by
  cases g with
  | varIn i j =>
    simp only [lvLabel, MatrixGateLabel.isInput, iff_true]
    intro u
    cases u <;> rfl
  | constIn c =>
    simp only [lvLabel, MatrixGateLabel.isInput, iff_true]
    intro u
    cases u <;> rfl
  | otherProd jStar i =>
    simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true, iff_false, not_forall]
    let j : Fin m := if jStar.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : j ≠ jStar := by
      dsimp [j]
      split_ifs with h0
      · intro hEq; simp [Fin.ext_iff] at hEq; omega
      · intro hEq; simp [Fin.ext_iff] at hEq; omega
    exact ⟨.varIn i j, by simp [lvWireMult, hj]⟩
  | scaledOther jStar i t =>
    simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true, iff_false, not_forall]
    exact ⟨.otherProd jStar i, by simp [lvWireMult]⟩
  | choiceFactor jStar i t =>
    simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true, iff_false, not_forall]
    exact ⟨.scaledOther jStar i t, by simp [lvWireMult]⟩
  | termProd jStar t =>
    simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true, iff_false, not_forall]
    exact ⟨.choiceFactor jStar ⟨0, by omega⟩ t, by simp [lvWireMult]⟩
  | outGate =>
    simp only [lvLabel, MatrixGateLabel.isInput, Bool.false_eq_true, iff_false, not_forall]
    exact ⟨.termProd ⟨0, by omega⟩ 0, by simp [lvWireMult]⟩

lemma lvUnique_output {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) (g : LVGate n m) :
    (∀ v : LVGate n m, lvWireMult g v = 0) ↔ g = .outGate := by
  cases g with
  | varIn i j =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨.choiceFactor j i 0, by simp [lvWireMult]⟩
  | constIn c =>
    simp only [reduceCtorEq, iff_false, not_forall]
    rcases Finset.mem_union.mp c.2 with ha | hc
    · rcases Finset.mem_image.mp ha with ⟨t, -, ht⟩
      exact ⟨.scaledOther ⟨0, by omega⟩ ⟨0, by omega⟩ t, by simp [lvWireMult, ht]⟩
    · rcases Finset.mem_image.mp hc with ⟨t, -, ht⟩
      exact ⟨.termProd ⟨0, by omega⟩ t, by simp [lvWireMult, ht]⟩
  | otherProd jStar i =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨.scaledOther jStar i 0, by simp [lvWireMult]⟩
  | scaledOther jStar i t =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨.choiceFactor jStar i t, by simp [lvWireMult]⟩
  | choiceFactor jStar i t =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨.termProd jStar t, by simp [lvWireMult]⟩
  | termProd jStar t =>
    simp only [reduceCtorEq, iff_false, not_forall]
    exact ⟨.outGate, by simp [lvWireMult]⟩
  | outGate =>
    simp only [iff_true]
    intro v
    cases v <;> rfl

lemma lvConnected {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) (g : LVGate n m) :
    Relation.ReflTransGen
      (fun u v : LVGate n m => 0 < lvWireMult u v ∨ 0 < lvWireMult v u) g .outGate := by
  let step : ∀ {u v : LVGate n m}, 0 < lvWireMult u v →
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a) v .outGate →
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a) u .outGate :=
    fun huv hrest => Relation.ReflTransGen.head (Or.inl huv) hrest
  have h4 : ∀ (jStar : Fin m) (t : Fin (n + 1)),
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a)
        (.termProd jStar t) .outGate :=
    fun jStar t => step (v := .outGate) (by simp [lvWireMult]) Relation.ReflTransGen.refl
  have h3 : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a)
        (.choiceFactor jStar i t) .outGate :=
    fun jStar i t => step (v := .termProd jStar t) (by simp [lvWireMult]) (h4 jStar t)
  have h2 : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a)
        (.scaledOther jStar i t) .outGate :=
    fun jStar i t => step (v := .choiceFactor jStar i t) (by simp [lvWireMult]) (h3 jStar i t)
  have h1 : ∀ (jStar : Fin m) (i : Fin n),
      Relation.ReflTransGen
        (fun a b : LVGate n m => 0 < lvWireMult a b ∨ 0 < lvWireMult b a)
        (.otherProd jStar i) .outGate :=
    fun jStar i => step (v := .scaledOther jStar i 0) (by simp [lvWireMult]) (h2 jStar i 0)
  cases g with
  | outGate => exact Relation.ReflTransGen.refl
  | termProd jStar t => exact h4 jStar t
  | choiceFactor jStar i t => exact h3 jStar i t
  | scaledOther jStar i t => exact h2 jStar i t
  | otherProd jStar i => exact h1 jStar i
  | varIn i j => exact step (v := .choiceFactor j i 0) (by simp [lvWireMult]) (h3 j i 0)
  | constIn c =>
    rcases Finset.mem_union.mp c.2 with ha | hc
    · rcases Finset.mem_image.mp ha with ⟨t, -, ht⟩
      exact step (v := .scaledOther ⟨0, by omega⟩ ⟨0, by omega⟩ t)
        (by simp [lvWireMult, ht]) (h2 ⟨0, by omega⟩ ⟨0, by omega⟩ t)
    · rcases Finset.mem_image.mp hc with ⟨t, -, ht⟩
      exact step (v := .termProd ⟨0, by omega⟩ t)
        (by simp [lvWireMult, ht]) (h4 ⟨0, by omega⟩ t)

/-- The explicit 6-layer `(Sym_n × Sym_m)`-symmetric algebraic circuit computing
`(activePattern n m).subPoly n m` for `4 ≤ n` and `3 ≤ m`. -/
noncomputable abbrev activeMatrixCircuit (n m : ℕ) (hn : 4 ≤ n) (hm : 3 ≤ m) :
    MatrixCircuit n m ℚ where
  Gate := LVGate n m
  wireMult := lvWireMult
  label := lvLabel
  output := .outGate
  input_label_injective := lvInput_label_injective
  acyclic g h := Nat.lt_irrefl (lvLayer g) (lvLayer_lt_of_transGen h)
  label_iff_inDeg := lvLabel_iff_inDeg hn hm
  unique_output := lvUnique_output hn hm
  connected := lvConnected hn hm

/-! ## 3. Exact `inChildren` sets and polynomial evaluation of `activeMatrixCircuit` -/

private lemma mem_active_inChildren {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (u g : LVGate n m) :
    u ∈ (activeMatrixCircuit n m hn hm).inChildren g ↔ lvWireMult u g = 1 := by
  rw [MatrixCircuit.mem_inChildren]
  change 0 < lvWireMult u g ↔ lvWireMult u g = 1
  rcases lvWireMult_eq_zero_or_one u g with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma evalGate_add_of_unit {n m : ℕ} (C : MatrixCircuit n m ℚ) (g : C.Gate)
    (hlabel : C.label g = .add)
    (hunit : ∀ u ∈ C.inChildren g, C.wireMult u g = 1) :
    C.evalGate g = ∑ u ∈ C.inChildren g, C.evalGate u := by
  rw [C.evalGate_eq, hlabel]
  rw [Finset.sum_attach (C.inChildren g)
    (fun x => (C.wireMult x g : MvPolynomial (Fin n × Fin m) ℚ) * C.evalGate x)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [hunit u hu]
  simp

private lemma evalGate_mul_of_unit {n m : ℕ} (C : MatrixCircuit n m ℚ) (g : C.Gate)
    (hlabel : C.label g = .mul)
    (hunit : ∀ u ∈ C.inChildren g, C.wireMult u g = 1) :
    C.evalGate g = ∏ u ∈ C.inChildren g, C.evalGate u := by
  rw [C.evalGate_eq, hlabel]
  rw [Finset.prod_attach (C.inChildren g)
    (fun x => (C.evalGate x) ^ (C.wireMult x g))]
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [hunit u hu, pow_one]

private lemma inChildren_varIn {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (i : Fin n) (j : Fin m) :
    (activeMatrixCircuit n m hn hm).inChildren (.varIn i j) = ∅ := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]

private lemma inChildren_constIn {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (c : { q : ℚ // q ∈ constFinset n (n / 2) }) :
    (activeMatrixCircuit n m hn hm).inChildren (.constIn c) = ∅ := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]

private lemma inChildren_otherProd {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (jStar : Fin m) (i : Fin n) :
    (activeMatrixCircuit n m hn hm).inChildren (.otherProd jStar i) =
      (Finset.univ.erase jStar).image (LVGate.varIn i) := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]
  tauto

private lemma inChildren_scaledOther {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)) :
    (activeMatrixCircuit n m hn hm).inChildren (.scaledOther jStar i t) =
      { .constIn ⟨@aPt n t, aPt_mem_constFinset n (n / 2) t⟩, .otherProd jStar i } := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private lemma inChildren_choiceFactor {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)) :
    (activeMatrixCircuit n m hn hm).inChildren (.choiceFactor jStar i t) =
      { .varIn i jStar, .scaledOther jStar i t } := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]

private lemma inChildren_termProd {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (jStar : Fin m) (t : Fin (n + 1)) :
    (activeMatrixCircuit n m hn hm).inChildren (.termProd jStar t) =
      insert (.constIn ⟨lagrangeCoeff n (n / 2) t, lagrangeCoeff_mem_constFinset n (n / 2) t⟩)
        (Finset.univ.image fun i : Fin n => LVGate.choiceFactor jStar i t) := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]
  · exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · tauto

private lemma inChildren_outGate {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).inChildren .outGate =
      (Finset.univ : Finset (Fin m × Fin (n + 1))).image
        (fun jt => LVGate.termProd jt.1 jt.2) := by
  ext u
  rw [mem_active_inChildren]
  cases u <;> simp [lvWireMult]

private lemma activeMatrixCircuit_eval {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).eval = (activePattern n m).subPoly n m := by
  let C := activeMatrixCircuit n m hn hm
  have hunit : ∀ g : LVGate n m, ∀ u ∈ C.inChildren g, C.wireMult u g = 1 :=
    fun g u hu => (mem_active_inChildren hn hm u g).mp hu
  have heval_var : ∀ (i : Fin n) (j : Fin m),
      C.evalGate (.varIn i j) = MvPolynomial.X (i, j) := by
    intro i j
    rw [C.evalGate_eq]
    rfl
  have heval_const : ∀ c : { q : ℚ // q ∈ constFinset n (n / 2) },
      C.evalGate (.constIn c) = MvPolynomial.C c.1 := by
    intro c
    rw [C.evalGate_eq]
    rfl
  have heval_other : ∀ (jStar : Fin m) (i : Fin n),
      C.evalGate (.otherProd jStar i) =
        ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j) := by
    intro jStar i
    rw [evalGate_mul_of_unit C _ rfl (hunit _), inChildren_otherProd hn hm]
    rw [Finset.prod_image (fun j₁ _ j₂ _ h => (LVGate.varIn.inj h).2)]
    refine Finset.prod_congr rfl fun j _ => heval_var i j
  have heval_scaled : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      C.evalGate (.scaledOther jStar i t) =
        MvPolynomial.C (@aPt n t) *
          ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j) := by
    intro jStar i t
    rw [evalGate_mul_of_unit C _ rfl (hunit _), inChildren_scaledOther hn hm]
    rw [Finset.prod_pair (by simp)]
    rw [heval_const, heval_other]
  have heval_choice : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      C.evalGate (.choiceFactor jStar i t) =
        MvPolynomial.X (i, jStar) +
          MvPolynomial.C (@aPt n t) *
            ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j) := by
    intro jStar i t
    rw [evalGate_add_of_unit C _ rfl (hunit _), inChildren_choiceFactor hn hm]
    rw [Finset.sum_pair (by simp)]
    rw [heval_var, heval_scaled]
  have heval_term : ∀ (jStar : Fin m) (t : Fin (n + 1)),
      C.evalGate (.termProd jStar t) =
        MvPolynomial.C (lagrangeCoeff n (n / 2) t) *
          ∏ i : Fin n,
            (MvPolynomial.X (i, jStar) +
              MvPolynomial.C (@aPt n t) *
                ∏ j ∈ Finset.univ.erase jStar, MvPolynomial.X (i, j)) := by
    intro jStar t
    rw [evalGate_mul_of_unit C _ rfl (hunit _), inChildren_termProd hn hm]
    have hnotMem :
        LVGate.constIn ⟨lagrangeCoeff n (n / 2) t, lagrangeCoeff_mem_constFinset n (n / 2) t⟩ ∉
          Finset.univ.image (fun i : Fin n => LVGate.choiceFactor jStar i t) := by
      simp
    rw [Finset.prod_insert hnotMem]
    rw [heval_const]
    congr 1
    rw [Finset.prod_image (fun i₁ _ i₂ _ h => (LVGate.choiceFactor.inj h).2.1)]
    refine Finset.prod_congr rfl fun i _ => heval_choice jStar i t
  change C.evalGate .outGate = (activePattern n m).subPoly n m
  rw [evalGate_add_of_unit C _ rfl (hunit _), inChildren_outGate hn hm]
  rw [Finset.sum_image (fun p₁ _ p₂ _ h => by
    rcases LVGate.termProd.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 h2)]
  rw [Fintype.sum_prod_type]
  simp_rw [heval_term]
  rw [← targetSubPoly_eq_lagrange n m, activePattern_subPoly hn hm]

/-! ## 4. `(Sym_n × Sym_m)`-symmetry, rigidity, orbit bound, and cubic total size -/

private def lvActFun {n m : ℕ} (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    LVGate n m → LVGate n m
  | .varIn i j => .varIn (π.1 i) (π.2 j)
  | .constIn c => .constIn c
  | .otherProd jStar i => .otherProd (π.2 jStar) (π.1 i)
  | .scaledOther jStar i t => .scaledOther (π.2 jStar) (π.1 i) t
  | .choiceFactor jStar i t => .choiceFactor (π.2 jStar) (π.1 i) t
  | .termProd jStar t => .termProd (π.2 jStar) t
  | .outGate => .outGate

private def lvActPerm {n m : ℕ} (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    Equiv.Perm (LVGate n m) where
  toFun := lvActFun π
  invFun := lvActFun (π.1⁻¹, π.2⁻¹)
  left_inv g := by cases g <;> simp [lvActFun]
  right_inv g := by cases g <;> simp [lvActFun]

@[simp] private lemma lvActPerm_apply {n m : ℕ}
    (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (g : LVGate n m) :
    lvActPerm π g = lvActFun π g := rfl

private lemma lvActPerm_isAutomorphism {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    (activeMatrixCircuit n m hn hm).IsAutomorphismExtending π (lvActPerm π) := by
  refine ⟨?_, ?_⟩
  · intro u v
    cases u <;> cases v <;> simp [lvActFun, lvWireMult]
  · intro g
    cases g <;> rfl

private lemma activeMatrixCircuit_symmetric {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).IsMatrixSymmetric :=
  fun π => ⟨lvActPerm π, lvActPerm_isAutomorphism hn hm π⟩

private lemma exists_prev_layer_child {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    ∀ (g : LVGate n m) (k : ℕ), lvLayer g = k + 1 →
      ∃ u : LVGate n m, lvLayer u = k ∧ 0 < lvWireMult u g := by
  intro g k hk
  cases g with
  | varIn i j => simp [lvLayer] at hk
  | constIn c => simp [lvLayer] at hk
  | otherProd jStar i =>
    have hk0 : k = 0 := by simp [lvLayer] at hk; omega
    subst hk0
    let j : Fin m := if jStar.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj : j ≠ jStar := by
      dsimp [j]
      split_ifs <;> (intro hEq; simp [Fin.ext_iff] at hEq; omega)
    exact ⟨.varIn i j, rfl, by simp [lvWireMult, hj]⟩
  | scaledOther jStar i t =>
    have hk1 : k = 1 := by simp [lvLayer] at hk; omega
    subst hk1
    exact ⟨.otherProd jStar i, rfl, by simp [lvWireMult]⟩
  | choiceFactor jStar i t =>
    have hk2 : k = 2 := by simp [lvLayer] at hk; omega
    subst hk2
    exact ⟨.scaledOther jStar i t, rfl, by simp [lvWireMult]⟩
  | termProd jStar t =>
    have hk3 : k = 3 := by simp [lvLayer] at hk; omega
    subst hk3
    exact ⟨.choiceFactor jStar ⟨0, by omega⟩ t, rfl, by simp [lvWireMult]⟩
  | outGate =>
    have hk4 : k = 4 := by simp [lvLayer] at hk; omega
    subst hk4
    exact ⟨.termProd ⟨0, by omega⟩ 0, rfl, by simp [lvWireMult]⟩

private lemma lvLayer_le_of_preserve_wires {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (τ : Equiv.Perm (LVGate n m))
    (hw : ∀ u v : LVGate n m, lvWireMult (τ u) (τ v) = lvWireMult u v) :
    ∀ k : ℕ, ∀ g : LVGate n m, lvLayer g = k → k ≤ lvLayer (τ g) := by
  intro k
  induction k with
  | zero =>
    intro g _
    exact Nat.zero_le _
  | succ k ih =>
    intro g hgk
    obtain ⟨u, huk, hwire⟩ := exists_prev_layer_child hn hm g k hgk
    rw [← hw u g] at hwire
    have hlt : lvLayer (τ u) < lvLayer (τ g) := lvLayer_lt_of_wire hwire
    have hle : k ≤ lvLayer (τ u) := ih u huk
    omega

private lemma lvLayer_eq_of_preserve_wires {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (τ : Equiv.Perm (LVGate n m))
    (hw : ∀ u v : LVGate n m, lvWireMult (τ u) (τ v) = lvWireMult u v)
    (g : LVGate n m) :
    lvLayer (τ g) = lvLayer g := by
  have h1 : lvLayer g ≤ lvLayer (τ g) :=
    lvLayer_le_of_preserve_wires hn hm τ hw (lvLayer g) g rfl
  have hw_inv : ∀ u v : LVGate n m, lvWireMult (τ.symm u) (τ.symm v) = lvWireMult u v := by
    intro u v
    have h := hw (τ.symm u) (τ.symm v)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have h2 : lvLayer (τ g) ≤ lvLayer (τ.symm (τ g)) :=
    lvLayer_le_of_preserve_wires hn hm τ.symm hw_inv (lvLayer (τ g)) (τ g) rfl
  simp only [Equiv.symm_apply_apply] at h2
  omega

private lemma exists_fin_ne_two {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    ∃ c : Fin m, c ≠ a ∧ c ≠ b := by
  by_cases h0 : (⟨0, by omega⟩ : Fin m) ≠ a ∧ (⟨0, by omega⟩ : Fin m) ≠ b
  · exact ⟨⟨0, by omega⟩, h0⟩
  · by_cases h1 : (⟨1, by omega⟩ : Fin m) ≠ a ∧ (⟨1, by omega⟩ : Fin m) ≠ b
    · exact ⟨⟨1, by omega⟩, h1⟩
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h2a
        have ha2 : a.1 = 2 := by rw [← h2a]
        have h0' : a.1 = 0 ∨ b.1 = 0 := by
          by_contra hc
          rw [not_or] at hc
          exact h0 ⟨fun h => hc.1 (congrArg Fin.val h.symm), fun h => hc.2 (congrArg Fin.val h.symm)⟩
        have h1' : a.1 = 1 ∨ b.1 = 1 := by
          by_contra hc
          rw [not_or] at hc
          exact h1 ⟨fun h => hc.1 (congrArg Fin.val h.symm), fun h => hc.2 (congrArg Fin.val h.symm)⟩
        omega
      · intro h2b
        have hb2 : b.1 = 2 := by rw [← h2b]
        have h0' : a.1 = 0 ∨ b.1 = 0 := by
          by_contra hc
          rw [not_or] at hc
          exact h0 ⟨fun h => hc.1 (congrArg Fin.val h.symm), fun h => hc.2 (congrArg Fin.val h.symm)⟩
        have h1' : a.1 = 1 ∨ b.1 = 1 := by
          by_contra hc
          rw [not_or] at hc
          exact h1 ⟨fun h => hc.1 (congrArg Fin.val h.symm), fun h => hc.2 (congrArg Fin.val h.symm)⟩
        omega

private lemma activeMatrixCircuit_rigid {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).IsRigid := by
  intro τ hw _ hfix
  have hlayer : ∀ g : LVGate n m, lvLayer (τ g) = lvLayer g :=
    lvLayer_eq_of_preserve_wires hn hm τ hw
  have hfix_var : ∀ (i : Fin n) (j : Fin m), τ (.varIn i j) = .varIn i j :=
    fun i j => hfix (.varIn i j) rfl
  have hfix_const : ∀ c : { q : ℚ // q ∈ constFinset n (n / 2) }, τ (.constIn c) = .constIn c :=
    fun c => hfix (.constIn c) rfl
  have hfix_other : ∀ (jStar : Fin m) (i : Fin n),
      τ (.otherProd jStar i) = .otherProd jStar i := by
    intro jStar i
    have hl := hlayer (.otherProd jStar i)
    rcases hτ : τ (.otherProd jStar i) with _ | _ | ⟨jStar', i'⟩ | _ | _ | _ | _ <;>
      rw [hτ] at hl <;> simp only [lvLayer] at hl <;> try omega
    obtain ⟨j₀, hj₀1, hj₀2⟩ := exists_fin_ne_two hm jStar jStar'
    have hw1 := hw (.varIn i j₀) (.otherProd jStar i)
    rw [hfix_var, hτ] at hw1
    simp only [lvWireMult, hj₀1, hj₀2, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at hw1
    have hi : i = i' := by
      by_contra hne
      simp [hne] at hw1
    subst hi
    have hw2 := hw (.varIn i jStar') (.otherProd jStar i)
    rw [hfix_var, hτ] at hw2
    simp only [lvWireMult, ne_eq, not_true_eq_false, and_false, ↓reduceIte, true_and] at hw2
    have hj : jStar' = jStar := by
      by_contra hne
      simp [hne] at hw2
    subst hj
    rfl
  have hfix_scaled : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      τ (.scaledOther jStar i t) = .scaledOther jStar i t := by
    intro jStar i t
    have hl := hlayer (.scaledOther jStar i t)
    rcases hτ : τ (.scaledOther jStar i t) with _ | _ | _ | ⟨jStar', i', t'⟩ | _ | _ | _ <;>
      rw [hτ] at hl <;> simp only [lvLayer] at hl <;> try omega
    have hw1 := hw (.otherProd jStar i) (.scaledOther jStar i t)
    rw [hfix_other, hτ] at hw1
    simp only [lvWireMult, and_self, ↓reduceIte] at hw1
    have hji : jStar = jStar' ∧ i = i' := by
      by_contra hne
      simp [hne] at hw1
    rcases hji with ⟨rfl, rfl⟩
    let ct : { q : ℚ // q ∈ constFinset n (n / 2) } := ⟨@aPt n t, aPt_mem_constFinset n (n / 2) t⟩
    have hw2 := hw (.constIn ct) (.scaledOther jStar i t)
    rw [hfix_const, hτ] at hw2
    simp only [lvWireMult, ct, ↓reduceIte] at hw2
    have ha : @aPt n t = @aPt n t' := by
      by_contra hne
      simp [hne] at hw2
    rw [aPt_injective n ha]
  have hfix_choice : ∀ (jStar : Fin m) (i : Fin n) (t : Fin (n + 1)),
      τ (.choiceFactor jStar i t) = .choiceFactor jStar i t := by
    intro jStar i t
    have hl := hlayer (.choiceFactor jStar i t)
    rcases hτ : τ (.choiceFactor jStar i t) with _ | _ | _ | _ | ⟨jStar', i', t'⟩ | _ | _ <;>
      rw [hτ] at hl <;> simp only [lvLayer] at hl <;> try omega
    have hw1 := hw (.scaledOther jStar i t) (.choiceFactor jStar i t)
    rw [hfix_scaled, hτ] at hw1
    simp only [lvWireMult, and_self, ↓reduceIte] at hw1
    have hjit : jStar = jStar' ∧ i = i' ∧ t = t' := by
      by_contra hne
      simp [hne] at hw1
    rcases hjit with ⟨rfl, rfl, rfl⟩
    rfl
  have hfix_term : ∀ (jStar : Fin m) (t : Fin (n + 1)),
      τ (.termProd jStar t) = .termProd jStar t := by
    intro jStar t
    have hl := hlayer (.termProd jStar t)
    rcases hτ : τ (.termProd jStar t) with _ | _ | _ | _ | _ | ⟨jStar', t'⟩ | _ <;>
      rw [hτ] at hl <;> simp only [lvLayer] at hl <;> try omega
    let i0 : Fin n := ⟨0, by omega⟩
    have hw1 := hw (.choiceFactor jStar i0 t) (.termProd jStar t)
    rw [hfix_choice, hτ] at hw1
    simp only [lvWireMult, and_self, ↓reduceIte] at hw1
    have hjt : jStar = jStar' ∧ t = t' := by
      by_contra hne
      simp [hne] at hw1
    rcases hjt with ⟨rfl, rfl⟩
    rfl
  have hfix_out : τ .outGate = .outGate := by
    have hl := hlayer .outGate
    rcases hτ : τ .outGate with _ | _ | _ | _ | _ | _ | _ <;>
      rw [hτ] at hl <;> simp only [lvLayer] at hl <;> try omega
  ext g
  cases g with
  | varIn i j => exact hfix_var i j
  | constIn c => exact hfix_const c
  | otherProd jStar i => exact hfix_other jStar i
  | scaledOther jStar i t => exact hfix_scaled jStar i t
  | choiceFactor jStar i t => exact hfix_choice jStar i t
  | termProd jStar t => exact hfix_term jStar t
  | outGate => exact hfix_out

private lemma automorphism_eq_lvActPerm {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m)
    (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m))
    (τ : Equiv.Perm (LVGate n m))
    (hτ : (activeMatrixCircuit n m hn hm).IsAutomorphismExtending π τ) :
    τ = lvActPerm π := by
  let πinv : Equiv.Perm (Fin n) × Equiv.Perm (Fin m) := (π.1⁻¹, π.2⁻¹)
  let σ : Equiv.Perm (LVGate n m) := (lvActPerm πinv) * τ
  have hact_inv : ∀ l : MatrixGateLabel n m ℚ, (l.act π).act πinv = l := by
    intro l
    cases l <;> simp [MatrixGateLabel.act, πinv]
  have hσ_wires : ∀ u v : LVGate n m, lvWireMult (σ u) (σ v) = lvWireMult u v := by
    intro u v
    have h1 := (lvActPerm_isAutomorphism hn hm πinv).1 (τ u) (τ v)
    have h2 := hτ.1 u v
    exact h1.trans h2
  have hσ_label : ∀ g : LVGate n m, lvLabel (σ g) = lvLabel g := by
    intro g
    have h1 := (lvActPerm_isAutomorphism hn hm πinv).2 (τ g)
    have h2 := hτ.2 g
    change lvLabel (lvActPerm πinv (τ g)) = MatrixGateLabel.act πinv (lvLabel (τ g)) at h1
    change lvLabel (τ g) = MatrixGateLabel.act π (lvLabel g) at h2
    change lvLabel (lvActPerm πinv (τ g)) = lvLabel g
    rw [h1, h2, hact_inv]
  have hσ_eq : σ = 1 := by
    apply activeMatrixCircuit_rigid hn hm σ hσ_wires
    · intro g _
      exact hσ_label g
    · intro g hin
      have hl : lvLabel (σ g) = lvLabel g := hσ_label g
      have hin' : (lvLabel (σ g)).isInput = true := by rw [hl]; exact hin
      exact lvInput_label_injective (σ g) g hin' hl
  ext g
  have happ : σ g = g := by rw [hσ_eq]; rfl
  change lvActPerm πinv (τ g) = g at happ
  have hcancel : lvActPerm π (lvActPerm πinv (τ g)) = τ g :=
    (lvActPerm π).right_inv (τ g)
  rw [happ] at hcancel
  exact hcancel.symm

private lemma activeMatrixCircuit_maxOrb {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).maxOrb ≤ (n + m + 1) ^ 2 := by
  classical
  let C := activeMatrixCircuit n m hn hm
  unfold MatrixCircuit.maxOrb
  rw [Finset.sup_le_iff]
  intro g _
  have horb : ∀ g' ∈ C.gateOrbit g,
      ∃ π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m), lvActPerm π g = g' := by
    intro g' hg'
    rcases (Finset.mem_filter.mp hg').2 with ⟨π, τ, hτ, rfl⟩
    exact ⟨π, (automorphism_eq_lvActPerm hn hm π τ hτ) ▸ rfl⟩
  cases g with
  | varIn i j =>
    have hsub : C.gateOrbit (.varIn i j) ⊆
        (Finset.univ : Finset (Fin n × Fin m)).image (fun p => LVGate.varIn p.1 p.2) := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      exact Finset.mem_image.mpr ⟨(π.1 i, π.2 j), Finset.mem_univ _, rfl⟩
    calc
      (C.gateOrbit (.varIn i j)).card
          ≤ ((Finset.univ : Finset (Fin n × Fin m)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin n × Fin m)).card := Finset.card_image_le
      _ = n * m := by simp
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | constIn c =>
    have hsub : C.gateOrbit (.constIn c) ⊆ {LVGate.constIn c} := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      simp [lvActPerm, lvActFun]
    calc
      (C.gateOrbit (.constIn c)).card ≤ ({LVGate.constIn c} : Finset _).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | otherProd jStar i =>
    have hsub : C.gateOrbit (.otherProd jStar i) ⊆
        (Finset.univ : Finset (Fin m × Fin n)).image (fun p => LVGate.otherProd p.1 p.2) := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      exact Finset.mem_image.mpr ⟨(π.2 jStar, π.1 i), Finset.mem_univ _, rfl⟩
    calc
      (C.gateOrbit (.otherProd jStar i)).card
          ≤ ((Finset.univ : Finset (Fin m × Fin n)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_image_le
      _ = m * n := by simp
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | scaledOther jStar i t =>
    have hsub : C.gateOrbit (.scaledOther jStar i t) ⊆
        (Finset.univ : Finset (Fin m × Fin n)).image (fun p => LVGate.scaledOther p.1 p.2 t) := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      exact Finset.mem_image.mpr ⟨(π.2 jStar, π.1 i), Finset.mem_univ _, rfl⟩
    calc
      (C.gateOrbit (.scaledOther jStar i t)).card
          ≤ ((Finset.univ : Finset (Fin m × Fin n)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_image_le
      _ = m * n := by simp
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | choiceFactor jStar i t =>
    have hsub : C.gateOrbit (.choiceFactor jStar i t) ⊆
        (Finset.univ : Finset (Fin m × Fin n)).image (fun p => LVGate.choiceFactor p.1 p.2 t) := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      exact Finset.mem_image.mpr ⟨(π.2 jStar, π.1 i), Finset.mem_univ _, rfl⟩
    calc
      (C.gateOrbit (.choiceFactor jStar i t)).card
          ≤ ((Finset.univ : Finset (Fin m × Fin n)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_image_le
      _ = m * n := by simp
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | termProd jStar t =>
    have hsub : C.gateOrbit (.termProd jStar t) ⊆
        (Finset.univ : Finset (Fin m)).image (fun j => LVGate.termProd j t) := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      exact Finset.mem_image.mpr ⟨π.2 jStar, Finset.mem_univ _, rfl⟩
    calc
      (C.gateOrbit (.termProd jStar t)).card
          ≤ ((Finset.univ : Finset (Fin m)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ ≤ (n + m + 1) ^ 2 := by nlinarith
  | outGate =>
    have hsub : C.gateOrbit .outGate ⊆ {LVGate.outGate} := by
      intro g' hg'
      rcases horb g' hg' with ⟨π, rfl⟩
      simp [lvActPerm, lvActFun]
    calc
      (C.gateOrbit .outGate).card ≤ ({LVGate.outGate} : Finset _).card :=
        Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ ≤ (n + m + 1) ^ 2 := by nlinarith

private lemma activeMatrixCircuit_totalSize {n m : ℕ} (hn : 4 ≤ n) (hm : 3 ≤ m) :
    (activeMatrixCircuit n m hn hm).totalSize ≤ 12 * (n + m + 1) ^ 3 := by
  classical
  let C := activeMatrixCircuit n m hn hm
  have hgates :
      Fintype.card (LVGate n m) ≤
        n * m + 2 * (n + 1) + m * n + m * (n * (n + 1)) + m * (n * (n + 1)) + m * (n + 1) + 1 := by
    rw [Fintype.card_congr (lvGateEquiv n m)]
    simp only [LVGateSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_unit]
    have hc := card_constFinset_le n (n / 2)
    omega
  have hinDeg_eq : ∀ v : LVGate n m,
      (∑ u : LVGate n m, lvWireMult u v) = (C.inChildren v).card := by
    intro v
    have hrew : ∀ u : LVGate n m,
        lvWireMult u v = if u ∈ C.inChildren v then 1 else 0 := by
      intro u
      by_cases hu : u ∈ C.inChildren v
      · simp [hu, (mem_active_inChildren hn hm u v).mp hu]
      · have hne : lvWireMult u v ≠ 1 :=
          fun h1 => hu ((mem_active_inChildren hn hm u v).mpr h1)
        rcases lvWireMult_eq_zero_or_one u v with h0 | h1
        · simp [hu, h0]
        · exact absurd h1 hne
    simp_rw [hrew]
    simp only [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp
  let upperInDeg : LVGate n m → ℕ
    | .varIn _ _ => 0
    | .constIn _ => 0
    | .otherProd _ _ => m
    | .scaledOther _ _ _ => 2
    | .choiceFactor _ _ _ => 2
    | .termProd _ _ => n + 1
    | .outGate => m * (n + 1)
  have hinDeg_le : ∀ v : LVGate n m, (C.inChildren v).card ≤ upperInDeg v := by
    intro v
    cases v with
    | varIn i j =>
      rw [inChildren_varIn hn hm]
      simp [upperInDeg]
    | constIn c =>
      rw [inChildren_constIn hn hm]
      simp [upperInDeg]
    | otherProd jStar i =>
      rw [inChildren_otherProd hn hm]
      calc
        ((Finset.univ.erase jStar).image (LVGate.varIn i)).card
            ≤ (Finset.univ.erase jStar).card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := by simp
    | scaledOther jStar i t =>
      rw [inChildren_scaledOther hn hm]
      exact Finset.card_le_two
    | choiceFactor jStar i t =>
      rw [inChildren_choiceFactor hn hm]
      exact Finset.card_le_two
    | termProd jStar t =>
      rw [inChildren_termProd hn hm]
      calc
        (insert _ (Finset.univ.image fun i : Fin n => LVGate.choiceFactor jStar i t)).card
            ≤ (Finset.univ.image fun i : Fin n => LVGate.choiceFactor jStar i t).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin n)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = n + 1 := by simp
    | outGate =>
      rw [inChildren_outGate hn hm]
      calc
        ((Finset.univ : Finset (Fin m × Fin (n + 1))).image _).card
            ≤ (Finset.univ : Finset (Fin m × Fin (n + 1))).card := Finset.card_image_le
        _ = m * (n + 1) := by simp
  have hwires :
      (∑ u : LVGate n m, ∑ v : LVGate n m, lvWireMult u v) ≤
        (m * n) * m + (m * (n * (n + 1))) * 2 + (m * (n * (n + 1))) * 2 +
          (m * (n + 1)) * (n + 1) + m * (n + 1) := by
    rw [Finset.sum_comm]
    calc
      (∑ v : LVGate n m, ∑ u : LVGate n m, lvWireMult u v)
          = ∑ v : LVGate n m, (C.inChildren v).card := by
            refine Finset.sum_congr rfl fun v _ => hinDeg_eq v
      _ ≤ ∑ v : LVGate n m, upperInDeg v :=
          Finset.sum_le_sum fun v _ => hinDeg_le v
      _ = ∑ s : LVGateSum n m, upperInDeg ((lvGateEquiv n m).symm s) := by
          rw [← Equiv.sum_comp (lvGateEquiv n m).symm]
      _ = (m * n) * m + (m * (n * (n + 1))) * 2 + (m * (n * (n + 1))) * 2 +
            (m * (n + 1)) * (n + 1) + m * (n + 1) := by
          simp only [LVGateSum, Fintype.sum_sum_type, lvGateEquiv, Equiv.coe_fn_symm_mk,
            upperInDeg, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, smul_eq_mul, one_mul]
          ring
  change Fintype.card (LVGate n m) + (∑ u : LVGate n m, ∑ v : LVGate n m, lvWireMult u v) ≤
    12 * (n + m + 1) ^ 3
  calc
    Fintype.card (LVGate n m) + (∑ u : LVGate n m, ∑ v : LVGate n m, lvWireMult u v)
        ≤ (n * m + 2 * (n + 1) + m * n + m * (n * (n + 1)) + m * (n * (n + 1)) + m * (n + 1) + 1) +
          ((m * n) * m + (m * (n * (n + 1))) * 2 + (m * (n * (n + 1))) * 2 +
            (m * (n + 1)) * (n + 1) + m * (n + 1)) := Nat.add_le_add hgates hwires
    _ ≤ (n * m + 2 * (n + 1) + m * n + m * (n * (n + 1)) + m * (n * (n + 1)) + m * (n + 1) + 1) +
          ((m * n) * m + (m * (n * (n + 1))) * 2 + (m * (n * (n + 1))) * 2 +
            (m * (n + 1)) * (n + 1) + m * (n + 1)) +
          (12 * n ^ 3 + 29 * n ^ 2 * m + 35 * n * m ^ 2 + 12 * m ^ 3 +
            36 * n ^ 2 + 60 * n * m + 36 * m ^ 2 + 34 * n + 33 * m + 9) := Nat.le_add_right _ _
    _ = 12 * (n + m + 1) ^ 3 := by ring

/-- Full circuit existence theorem for `counterexamplePattern n m` across all `n, m ∈ ℕ`. -/
theorem counterexamplePattern_circuit (n m : ℕ) :
    ∃ C : MatrixCircuit n m ℚ,
      C.IsMatrixSymmetric ∧
      C.IsRigid ∧
      C.eval = (counterexamplePattern n m).subPoly n m ∧
      C.totalSize ≤ 12 * (n + m + 1) ^ 3 ∧
      C.maxOrb ≤ (n + m + 1) ^ 2 := by
  unfold counterexamplePattern
  split_ifs with h
  · refine ⟨activeMatrixCircuit n m h.1 h.2,
      activeMatrixCircuit_symmetric h.1 h.2,
      activeMatrixCircuit_rigid h.1 h.2,
      activeMatrixCircuit_eval h.1 h.2,
      activeMatrixCircuit_totalSize h.1 h.2,
      activeMatrixCircuit_maxOrb h.1 h.2⟩
  · rcases oneMatrixCircuit_props n m with ⟨hsym, hrig, heval, hsize, horb⟩
    refine ⟨oneMatrixCircuit n m, hsym, hrig, ?_, hsize, horb⟩
    rw [heval, emptyPattern_subPoly]

end TruthMines.Results.LogicalVertexCoverSubgraph
