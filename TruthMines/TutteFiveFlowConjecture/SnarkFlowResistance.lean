import TruthMines.TutteFiveFlowConjecture.SnarkFlows

/-!
# Gadget Boundary Cuts and Exact Flow Resistance `r_f(flowSnark b) = 3` (`b ≥ 5`)

Proves `flowSnark_three_le_flowResistance` and `flowSnark_flowResistance_eq_three` for all `b ≥ 5`
via Klein-four parity propagation across `X`-blocks and corner `5`-poles.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.TutteFiveFlowUnitVectors

/-! ### Gadget Boundary Cuts and Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5` -/

/-- The `8` vertices belonging to chain `c`, block `i`. -/
def blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.block c i)

/-- The `9` vertices belonging to corner `c`. -/
def cornerVerts (b : ℕ) (c : Fin 3) : Finset (SnarkV b) :=
  Finset.univ.image (SnarkV.corner c)

lemma mem_blockVerts_iff (b : ℕ) (c : Fin 3) (i : Fin b) (w : SnarkV b) :
    w ∈ blockVerts b c i ↔ ∃ v : Fin 8, w = .block c i v := by
  simp [blockVerts, eq_comm]

private lemma mem_cornerVerts_iff (b : ℕ) (c : Fin 3) (w : SnarkV b) :
    w ∈ cornerVerts b c ↔ ∃ v : Fin 9, w = .corner c v := by
  simp [cornerVerts, eq_comm]

lemma inCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    inCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.castSucc 0, .wire c i.castSucc 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp only [hlt, ↓reduceDIte, SnarkV.block.injEq] at hdst
        rcases hdst with ⟨rfl, hij, _⟩
        have hj : j₀ = i.castSucc := by apply Fin.ext; simpa using congrArg Fin.val hij
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hlt] at hdst
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireSrc b c i.castSucc t = .block c i v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv hz; omega
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_not 0, xLeftTerm 0, by simp [i.isLt]⟩
      · exact ⟨hsrc_not 1, xLeftTerm 1, by simp [i.isLt]⟩

lemma outCutEdges_blockVerts (b : ℕ) (c : Fin 3) (i : Fin b) :
    outCutEdges (flowSnark b) (blockVerts b c i) = {.wire c i.succ 0, .wire c i.succ 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_blockVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ => simp [flowSnark]
  | bInt c₀ i₀ e₀ =>
    simp only [flowSnark, SnarkV.block.injEq, exists_and_left, exists_eq']
    tauto
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp [hz] at hsrc
      · simp only [hz, ↓reduceDIte, SnarkV.block.injEq] at hsrc
        rcases hsrc with ⟨rfl, hij, _⟩
        have hj : j₀ = i.succ := by
          apply Fin.ext
          have hv := congrArg Fin.val hij
          dsimp at hv ⊢; omega
        subst hj
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 8, wireSrc b c i.succ t = .block c i v := by
        intro t
        have hnz : ¬((i.succ : ℕ) = 0) := by simp
        refine ⟨xRightTerm t, ?_⟩
        simp only [wireSrc, hnz, ↓reduceDIte, SnarkV.block.injEq, true_and, and_true]
        apply Fin.ext; simp
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 8, wireDst b c i.succ t = .block c i v := by
        intro t
        dsimp [wireDst]
        split_ifs with hlt
        · simp only [SnarkV.block.injEq, true_and, not_exists]
          intro v h
          have hv := congrArg Fin.val h.1
          dsimp at hv; omega
        · simp
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

lemma inCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    inCutEdges (flowSnark b) (cornerVerts b c) =
      {.spoke c, .wire (c - 1) (Fin.last b) 0, .wire (c - 1) (Fin.last b) 1} := by
  ext e
  simp only [inCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ =>
    simp [flowSnark, eq_comm]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨hsrc, v, hdst⟩
      by_cases hlt : (j₀ : ℕ) < b
      · simp [hlt] at hdst
      · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, fin3_add_one_eq_iff] at hdst
        have hj : j₀ = Fin.last b := by apply Fin.ext; dsimp [Fin.last]; omega
        rcases hdst with ⟨rfl, _⟩
        subst hj
        fin_cases t₀
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · have hsrc_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireSrc b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        dsimp [wireSrc]
        split_ifs with hz
        · simp only [SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' - 1 ≠ c' := by decide
          exact hc_ne c h.1
        · simp
      have hdst_in : ∀ t : Fin 2, ∃ v : Fin 9, wireDst b (c - 1) (Fin.last b) t = .corner c v := by
        intro t
        have hc_add : ∀ c' : Fin 3, (c' - 1) + 1 = c' := by decide
        exact ⟨cLeftTerm t, by simp [wireDst, hc_add c]⟩
      rintro (h | h | h)
      · cases h
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 0, hdst_in 0⟩
      · rcases SnarkE.wire.inj h with ⟨rfl, rfl, rfl⟩
        exact ⟨hsrc_not 1, hdst_in 1⟩

lemma outCutEdges_cornerVerts (b : ℕ) (c : Fin 3) :
    outCutEdges (flowSnark b) (cornerVerts b c) = {.wire c 0 0, .wire c 0 1} := by
  ext e
  simp only [outCutEdges, Finset.mem_filter, Finset.mem_univ, true_and, mem_cornerVerts_iff,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | spoke c₀ => simp [flowSnark]
  | cInt c₀ e₀ =>
    simp only [flowSnark, SnarkV.corner.injEq, exists_and_left, exists_eq']
    tauto
  | bInt c₀ i₀ e₀ => simp [flowSnark]
  | wire c₀ j₀ t₀ =>
    dsimp [flowSnark, wireSrc, wireDst]
    constructor
    · rintro ⟨⟨v, hsrc⟩, hdst⟩
      by_cases hz : (j₀ : ℕ) = 0
      · simp only [hz, ↓reduceDIte, SnarkV.corner.injEq] at hsrc
        have hj0 : j₀ = 0 := Fin.ext hz
        rcases hsrc with ⟨rfl, _⟩
        subst hj0
        fin_cases t₀
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [hz] at hsrc
    · have hsrc_in : ∀ t : Fin 2, ∃ v : Fin 9, wireSrc b c 0 t = .corner c v :=
        fun t => ⟨cRightTerm t, by simp [wireSrc]⟩
      have hdst_not : ∀ t : Fin 2, ¬∃ v : Fin 9, wireDst b c 0 t = .corner c v := by
        intro t
        dsimp [wireDst]
        by_cases hlt : 0 < b
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte, SnarkV.corner.injEq, not_exists]
          intro v h
          have hc_ne : ∀ c' : Fin 3, c' + 1 ≠ c' := by decide
          exact hc_ne c h.1
      simp only [SnarkE.wire.injEq]
      rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨hsrc_in 0, hdst_not 0⟩
      · exact ⟨hsrc_in 1, hdst_not 1⟩

private def xKleinValid (wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2) : Bool :=
  (wl0 != 0) && (e0 != 0) && (wl0 + e0 != 0) &&
  (e1 != 0) && (e0 + e1 != 0) &&
  (e2 != 0) && (e1 + e2 != 0) &&
  (wl1 != 0) && (wl1 + e2 != 0) &&
  (wr0 != 0) && ((e0 + e1) + wr0 != 0) &&
  ((wl1 + e2) + ((e0 + e1) + wr0) != 0) &&
  ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0)) != 0) &&
  ((e1 + e2) + ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0))) != 0)

private lemma xKleinValid_imp_eq :
    ∀ wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2,
      xKleinValid wl0 e0 e1 e2 wl1 wr0 = true → wl0 = wl1 := by decide

/-- `8`-vertex gadget `X` Klein-four propagation lemma: if all `10` internal edges and `4` boundary
wires of `X` carry nonzero `(ZMod 2 × ZMod 2)` flow values satisfying Kirchhoff's law at all `8`
vertices, then the two left boundary wires carry equal values (`wl0 = wl1`). -/
private lemma x_klein_left_wires_eq :
    ∀ wl0 e0 e1 e2 wl1 wr0 : ZMod 2 × ZMod 2,
      wl0 ≠ 0 → e0 ≠ 0 → wl0 + e0 ≠ 0 →
      e1 ≠ 0 → e0 + e1 ≠ 0 →
      e2 ≠ 0 → e1 + e2 ≠ 0 →
      wl1 ≠ 0 → wl1 + e2 ≠ 0 →
      wr0 ≠ 0 → (e0 + e1) + wr0 ≠ 0 →
      (wl1 + e2) + ((e0 + e1) + wr0) ≠ 0 →
      (wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0)) ≠ 0 →
      (e1 + e2) + ((wl0 + e0) + ((wl1 + e2) + ((e0 + e1) + wr0))) ≠ 0 →
      wl0 = wl1 := by
  intro wl0 e0 e1 e2 wl1 wr0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  apply xKleinValid_imp_eq wl0 e0 e1 e2 wl1 wr0
  simp [xKleinValid, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private lemma klein_eq_add_of_eq_add {a x y : ZMod 2 × ZMod 2} (h : a = x + y) : y = a + x := by
  have h0 : ∀ a' x' y' : ZMod 2 × ZMod 2, a' = x' + y' → y' = a' + x' := by decide
  exact h0 a x y h

/-- The `14` edges incident to chain `c`, block `i` (`10` internal + `4` boundary wires). -/
def blockAllEdges (b : ℕ) (c : Fin 3) (i : Fin b) : Finset (SnarkE b) :=
  (Finset.univ.image (SnarkE.bInt c i)) ∪
  {.wire c i.castSucc 0, .wire c i.castSucc 1, .wire c i.succ 0, .wire c i.succ 1}

private lemma disjoint_blockAllEdges {b : ℕ} (c : Fin 3) {i₁ i₂ : Fin b}
    (hgap : (i₁ : ℕ) + 2 ≤ (i₂ : ℕ)) :
    Disjoint (blockAllEdges b c i₁) (blockAllEdges b c i₂) := by
  have hi_ne : i₁ ≠ i₂ := fun h => by subst h; omega
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [blockAllEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he1 he2
  rcases he1 with ⟨e₀, rfl⟩ | (rfl | rfl | rfl | rfl)
  · rcases he2 with ⟨e₀', h⟩ | (h | h | h | h)
    · exact hi_ne (SnarkE.bInt.inj h).2.1.symm
    all_goals cases h
  all_goals
    rcases he2 with ⟨_, h⟩ | (h | h | h | h)
    · cases h
    all_goals
      have hj := congrArg Fin.val (SnarkE.wire.inj h).2.1
      dsimp at hj; omega

private lemma wireSum_eq_of_isCirculation {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (hφ : IsCirculation (flowSnark b) φ)
    (c : Fin 3) (j : Fin (b + 1)) :
    φ (.wire c j 0) + φ (.wire c j 1) = φ (.wire c 0 0) + φ (.wire c 0 1) := by
  have hstep : ∀ (n : ℕ) (hn : n < b + 1),
      φ (.wire c ⟨n, hn⟩ 0) + φ (.wire c ⟨n, hn⟩ 1) = φ (.wire c 0 0) + φ (.wire c 0 1) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hmb : m < b := by omega
      let i : Fin b := ⟨m, hmb⟩
      have hcut := circulation_cut_eq hφ (blockVerts b c i)
      rw [inCutEdges_blockVerts, outCutEdges_blockVerts] at hcut
      have hne_in : (SnarkE.wire c i.castSucc 0 : SnarkE b) ≠ .wire c i.castSucc 1 := by simp
      have hne_out : (SnarkE.wire c i.succ 0 : SnarkE b) ≠ .wire c i.succ 1 := by simp
      rw [Finset.sum_pair hne_in, Finset.sum_pair hne_out] at hcut
      have hsucc : i.succ = ⟨m + 1, hm⟩ := rfl
      have hcast : i.castSucc = ⟨m, by omega⟩ := rfl
      rw [← hsucc, ← hcut, hcast]
      exact ih (by omega)
  exact hstep j.val j.isLt

private lemma wireSum_zero_of_disjoint_block {b : ℕ}
    {φ : SnarkE b → ZMod 2 × ZMod 2} (hφ : IsCirculation (flowSnark b) φ)
    (c : Fin 3) (i : Fin b)
    (hdisj : Disjoint (blockAllEdges b c i) (zeroEdges φ)) :
    φ (.wire c 0 0) + φ (.wire c 0 1) = 0 := by
  have hnz : ∀ e ∈ blockAllEdges b c i, φ e ≠ 0 := by
    intro e he h0
    exact Finset.disjoint_left.mp hdisj he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h0⟩)
  have hbi : ∀ e₀ : Fin 10, φ (.bInt c i e₀) ≠ 0 :=
    fun e₀ => hnz _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e₀)))
  have hwl0 : φ (.wire c i.castSucc 0) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwl1 : φ (.wire c i.castSucc 1) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwr0 : φ (.wire c i.succ 0) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hwr1 : φ (.wire c i.succ 1) ≠ 0 := hnz _ (by simp [blockAllEdges])
  have hkv : ∀ v : Fin 8,
      ∑ e ∈ snarkInEdges b (.block c i v), φ e = ∑ e ∈ snarkOutEdges b (.block c i v), φ e := by
    intro v
    have h := hφ (.block c i v)
    rwa [filter_dst_flowSnark_eq, filter_src_flowSnark_eq] at h
  have hv0 : φ (.wire c i.castSucc 0) = φ (.bInt c i 0) + φ (.bInt c i 3) := by
    have h := hkv ⟨0, by omega⟩
    have hne : (SnarkE.bInt c i 0 : SnarkE b) ≠ .bInt c i 3 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv1 : φ (.bInt c i 0) = φ (.bInt c i 1) + φ (.bInt c i 4) := by
    have h := hkv ⟨1, by omega⟩
    have hne : (SnarkE.bInt c i 1 : SnarkE b) ≠ .bInt c i 4 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv2 : φ (.bInt c i 1) = φ (.bInt c i 2) + φ (.bInt c i 5) := by
    have h := hkv ⟨2, by omega⟩
    have hne : (SnarkE.bInt c i 2 : SnarkE b) ≠ .bInt c i 5 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv3 : φ (.bInt c i 2) + φ (.wire c i.castSucc 1) = φ (.bInt c i 6) := by
    have h := hkv ⟨3, by omega⟩
    have hne : (SnarkE.bInt c i 2 : SnarkE b) ≠ .wire c i.castSucc 1 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv4 : φ (.bInt c i 3) + φ (.bInt c i 8) = φ (.bInt c i 9) := by
    have h := hkv ⟨4, by omega⟩
    have hne : (SnarkE.bInt c i 3 : SnarkE b) ≠ .bInt c i 8 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv5 : φ (.bInt c i 4) = φ (.bInt c i 7) + φ (.wire c i.succ 0) := by
    have h := hkv ⟨5, by omega⟩
    have hne : (SnarkE.bInt c i 7 : SnarkE b) ≠ .wire c i.succ 0 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv6 : φ (.bInt c i 5) + φ (.bInt c i 9) = φ (.wire c i.succ 1) := by
    have h := hkv ⟨6, by omega⟩
    have hne : (SnarkE.bInt c i 5 : SnarkE b) ≠ .bInt c i 9 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have hv7 : φ (.bInt c i 6) + φ (.bInt c i 7) = φ (.bInt c i 8) := by
    have h := hkv ⟨7, by omega⟩
    have hne : (SnarkE.bInt c i 6 : SnarkE b) ≠ .bInt c i 7 := by simp
    simpa [snarkInEdges, snarkOutEdges, Finset.sum_pair hne] using h
  have he3 : φ (.bInt c i 3) = φ (.wire c i.castSucc 0) + φ (.bInt c i 0) :=
    klein_eq_add_of_eq_add hv0
  have he4 : φ (.bInt c i 4) = φ (.bInt c i 0) + φ (.bInt c i 1) :=
    klein_eq_add_of_eq_add hv1
  have he5 : φ (.bInt c i 5) = φ (.bInt c i 1) + φ (.bInt c i 2) :=
    klein_eq_add_of_eq_add hv2
  have he6 : φ (.bInt c i 6) = φ (.wire c i.castSucc 1) + φ (.bInt c i 2) := by
    rw [← hv3, add_comm]
  have he7 : φ (.bInt c i 7) = (φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0) := by
    have h7'' : φ (.bInt c i 7) = φ (.bInt c i 4) + φ (.wire c i.succ 0) := by
      have : φ (.bInt c i 4) = φ (.wire c i.succ 0) + φ (.bInt c i 7) := by
        rw [hv5, add_comm]
      exact klein_eq_add_of_eq_add this
    rwa [he4] at h7''
  have he8 : φ (.bInt c i 8) =
      (φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
      ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0)) := by
    rw [← hv7, he6, he7]
  have he9 : φ (.bInt c i 9) =
      (φ (.wire c i.castSucc 0) + φ (.bInt c i 0)) +
      ((φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
       ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0))) := by
    rw [← hv4, he3, he8]
  have hwr1_eq : φ (.wire c i.succ 1) =
      (φ (.bInt c i 1) + φ (.bInt c i 2)) +
      ((φ (.wire c i.castSucc 0) + φ (.bInt c i 0)) +
       ((φ (.wire c i.castSucc 1) + φ (.bInt c i 2)) +
        ((φ (.bInt c i 0) + φ (.bInt c i 1)) + φ (.wire c i.succ 0)))) := by
    rw [← hv6, he5, he9]
  have heq_wl : φ (.wire c i.castSucc 0) = φ (.wire c i.castSucc 1) :=
    x_klein_left_wires_eq
      (φ (.wire c i.castSucc 0)) (φ (.bInt c i 0)) (φ (.bInt c i 1)) (φ (.bInt c i 2))
      (φ (.wire c i.castSucc 1)) (φ (.wire c i.succ 0))
      hwl0 (hbi 0) (by have h := hbi 3; rwa [he3] at h)
      (hbi 1) (by have h := hbi 4; rwa [he4] at h)
      (hbi 2) (by have h := hbi 5; rwa [he5] at h)
      hwl1 (by have h := hbi 6; rwa [he6] at h)
      hwr0 (by have h := hbi 7; rwa [he7] at h)
      (by have h := hbi 8; rwa [he8] at h)
      (by have h := hbi 9; rwa [he9] at h)
      (by rwa [hwr1_eq] at hwr1)
  have hsum_i : φ (.wire c i.castSucc 0) + φ (.wire c i.castSucc 1) = 0 := by
    rw [heq_wl]
    have : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    exact this _
  rw [← wireSum_eq_of_isCirculation hφ c i.castSucc]
  exact hsum_i

/-- **Exact Flow Resistance `r_f(flowSnark b) = 3` for `b ≥ 5`**:
for every `b ≥ 5`, `flowSnark b` has exact flow resistance `3`. -/
theorem flowSnark_flowResistance_eq_three {b : ℕ} (hb : 5 ≤ b) :
    flowResistance (flowSnark b) = 3 := by
  apply le_antisymm (flowSnark_flowResistance_le_three b)
  by_contra hlt3
  have hle2 : flowResistance (flowSnark b) ≤ 2 := by omega
  rw [flowResistance_le_iff, hasFlowResistanceLe_iff_kleinFourZerosLe] at hle2
  rcases hle2 with ⟨φ, hφ, hcard⟩
  have hchain_zero : ∀ c : Fin 3, φ (.wire c 0 0) + φ (.wire c 0 1) = 0 := by
    intro c
    let i0 : Fin b := ⟨0, by omega⟩
    let i2 : Fin b := ⟨2, by omega⟩
    let i4 : Fin b := ⟨4, by omega⟩
    by_cases hd0 : Disjoint (blockAllEdges b c i0) (zeroEdges φ)
    · exact wireSum_zero_of_disjoint_block hφ c i0 hd0
    · by_cases hd2 : Disjoint (blockAllEdges b c i2) (zeroEdges φ)
      · exact wireSum_zero_of_disjoint_block hφ c i2 hd2
      · by_cases hd4 : Disjoint (blockAllEdges b c i4) (zeroEdges φ)
        · exact wireSum_zero_of_disjoint_block hφ c i4 hd4
        · exfalso
          rw [Finset.not_disjoint_iff] at hd0 hd2 hd4
          rcases hd0 with ⟨e0, he0_B, he0_Z⟩
          rcases hd2 with ⟨e2, he2_B, he2_Z⟩
          rcases hd4 with ⟨e4, he4_B, he4_Z⟩
          have h02 : e0 ≠ e2 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i0) (i₂ := i2) (by dsimp [i0, i2]; omega))
              he0_B (h ▸ he2_B)
          have h04 : e0 ≠ e4 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i0) (i₂ := i4) (by dsimp [i0, i4]; omega))
              he0_B (h ▸ he4_B)
          have h24 : e2 ≠ e4 := fun h =>
            Finset.disjoint_left.mp (disjoint_blockAllEdges c (i₁ := i2) (i₂ := i4) (by dsimp [i2, i4]; omega))
              he2_B (h ▸ he4_B)
          have hsub : ({e0, e2, e4} : Finset (SnarkE b)) ⊆ zeroEdges φ := by
            intro e he
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl <;> assumption
          have h3 : 3 ≤ (zeroEdges φ).card := by
            have hle := Finset.card_le_card hsub
            have hne1 : e0 ∉ ({e2, e4} : Finset (SnarkE b)) := by simp [h02, h04]
            rw [Finset.card_insert_of_notMem hne1, Finset.card_pair h24] at hle
            omega
          omega
  have hspoke_zero : ∀ c : Fin 3, φ (.spoke c) = 0 := by
    intro c
    have hcut := circulation_cut_eq hφ (cornerVerts b c)
    rw [inCutEdges_cornerVerts, outCutEdges_cornerVerts] at hcut
    have h1 : (SnarkE.spoke c : SnarkE b) ∉
        ({.wire (c - 1) (Fin.last b) 0, .wire (c - 1) (Fin.last b) 1} : Finset (SnarkE b)) := by
      simp
    have h2 : (SnarkE.wire (c - 1) (Fin.last b) 0 : SnarkE b) ≠ .wire (c - 1) (Fin.last b) 1 := by
      simp
    have h3 : (SnarkE.wire c 0 0 : SnarkE b) ≠ .wire c 0 1 := by simp
    rw [Finset.sum_insert h1, Finset.sum_pair h2, Finset.sum_pair h3,
        wireSum_eq_of_isCirculation hφ (c - 1) (Fin.last b),
        hchain_zero (c - 1), hchain_zero c, add_zero] at hcut
    exact hcut
  have hspokes_sub : ({.spoke 0, .spoke 1, .spoke 2} : Finset (SnarkE b)) ⊆ zeroEdges φ := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
    rw [zeroEdges, Finset.mem_filter]
    rcases he with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, hspoke_zero 0⟩
    · exact ⟨Finset.mem_univ _, hspoke_zero 1⟩
    · exact ⟨Finset.mem_univ _, hspoke_zero 2⟩
  have h3 : 3 ≤ (zeroEdges φ).card := by
    have hle := Finset.card_le_card hspokes_sub
    have hne1 : (SnarkE.spoke 0 : SnarkE b) ∉ ({.spoke 1, .spoke 2} : Finset (SnarkE b)) := by
      simp
    have hne2 : (SnarkE.spoke 1 : SnarkE b) ≠ .spoke 2 := by simp
    rw [Finset.card_insert_of_notMem hne1, Finset.card_pair hne2] at hle
    omega
  omega

end TruthMines.TutteFiveFlowConjecture
