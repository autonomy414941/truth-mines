import TruthMines.MetricTSPOneTwoGap.TwoRegularHalfIntegrality

/-!
# Single-Edge `1`-Path Canonicalization and `1`-Edge Graph Decomposition

Eliminates all single-edge `1`-paths joining fractional vertices of a half-integral fractional
`2`-matching `y` (both cross-edges between distinct odd `1/2`-cycles and chords on a single odd
`1/2`-cycle) while keeping `suppEdges y' ⊆ suppEdges y` and strictly shrinking `(fracEdges y).card`.
Then decomposes `oneEdges y` into maximal `1`-paths of length `≥ 3` between odd-cycle vertices
together with pairwise vertex-disjoint integer simple cycles of length `≥ 3`.
-/

set_option autoImplicit false

namespace TruthMines.MetricTSPOneTwoGap

open Finset

/-- Off-diagonal edges carrying strictly positive weight in `y`. -/
noncomputable def suppEdges {N : ℕ} (y : Sym2 (Fin N) → ℝ) : Finset (Sym2 (Fin N)) :=
  open Classical in
  (edgeFinset N).filter fun e => 0 < y e

/-- Off-diagonal edges carrying weight `1` in `y`. -/
noncomputable def oneEdges {N : ℕ} (y : Sym2 (Fin N) → ℝ) : Finset (Sym2 (Fin N)) :=
  open Classical in
  (edgeFinset N).filter fun e => y e = 1

/-- Re-extracts an `IsHalfIntegralF2M` from any `IsF2M y₁` with `suppEdges y₁ ⊆ suppEdges y₀`
while keeping `suppEdges y' ⊆ suppEdges y₀` and `(fracEdges y').card ≤ (fracEdges y₁).card`. -/
lemma exists_halfIntegral_f2m_sub_supp {N : ℕ} {y₀ y₁ : Sym2 (Fin N) → ℝ}
    (hy₁ : IsF2M y₁) (hsub : suppEdges y₁ ⊆ suppEdges y₀) :
    ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
      IsHalfIntegralF2M y' oddCycles ∧
      suppEdges y' ⊆ suppEdges y₀ ∧
      (fracEdges y').card ≤ (fracEdges y₁).card := by
  classical
  let c_pen : Sym2 (Fin N) → ℝ := fun e => if e ∈ suppEdges y₀ then 0 else 1
  have hpen₁ : lpCost c_pen y₁ = 0 := by
    dsimp [lpCost, c_pen]
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases he₀ : e ∈ suppEdges y₀
    · simp [he₀]
    · have he₁ : e ∉ suppEdges y₁ := fun h => he₀ (hsub h)
      have hy_le : y₁ e ≤ 0 := by
        by_contra hgt
        exact he₁ (mem_filter.mpr ⟨he, not_le.mp hgt⟩)
      have hy_eq : y₁ e = 0 := le_antisymm hy_le (hy₁.2.1 e).1
      simp [he₀, hy_eq]
  obtain ⟨y', cyc, hHI, hle, hcard⟩ :=
    exists_halfIntegral_f2m_of_isF2M c_pen (fracEdges y₁).card le_rfl hy₁
  rw [hpen₁] at hle
  have hnn : ∀ e ∈ edgeFinset N, 0 ≤ c_pen e * y' e := by
    intro e _
    refine mul_nonneg ?_ (hHI.1.2.1 e).1
    dsimp [c_pen]; split_ifs <;> norm_num
  have hsum_nn : 0 ≤ lpCost c_pen y' := Finset.sum_nonneg hnn
  have hsum_zero : lpCost c_pen y' = 0 := le_antisymm hle hsum_nn
  have hall_zero : ∀ e ∈ edgeFinset N, c_pen e * y' e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero
  refine ⟨y', cyc, hHI, ?_, hcard⟩
  intro e he'
  rcases mem_filter.mp he' with ⟨heEdge, hy'pos⟩
  by_contra hnot₀
  have hz := hall_zero e heEdge
  simp only [c_pen, hnot₀, ↓reduceIte, one_mul] at hz
  linarith

namespace SimpleCycle

/-- Cyclic rotation of `C` placing `C.verts a` at index `0`. -/
def rot {N : ℕ} (C : SimpleCycle N) (a : Fin C.len) : SimpleCycle N where
  len := C.len
  len_ge_three := C.len_ge_three
  verts := fun k => C.verts ⟨(a.1 + k.1) % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩
  inj := by
    intro i j hij
    have hidx := congrArg Fin.val (C.inj hij)
    dsimp at hidx
    have hlen := C.len_ge_three
    have ha := a.2; have hi := i.2; have hj := j.2
    ext
    by_cases h1 : a.1 + i.1 < C.len <;> by_cases h2 : a.1 + j.1 < C.len
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
    · have h2' : (a.1 + j.1) % C.len = a.1 + j.1 - C.len := by
        conv_lhs => rw [show a.1 + j.1 = (a.1 + j.1 - C.len) + C.len by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_of_lt h1, h2'] at hidx; omega
    · have h1' : (a.1 + i.1) % C.len = a.1 + i.1 - C.len := by
        conv_lhs => rw [show a.1 + i.1 = (a.1 + i.1 - C.len) + C.len by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1', Nat.mod_eq_of_lt h2] at hidx; omega
    · have h1' : (a.1 + i.1) % C.len = a.1 + i.1 - C.len := by
        conv_lhs => rw [show a.1 + i.1 = (a.1 + i.1 - C.len) + C.len by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      have h2' : (a.1 + j.1) % C.len = a.1 + j.1 - C.len := by
        conv_lhs => rw [show a.1 + j.1 = (a.1 + j.1 - C.len) + C.len by omega]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1', h2'] at hidx; omega

lemma rot_edge_eq {N : ℕ} (C : SimpleCycle N) (a : Fin C.len) (k : Fin (C.rot a).len) :
    (C.rot a).edge k =
      C.edge ⟨(a.1 + k.1) % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ := by
  dsimp [edge, next, rot]
  congr 2
  ext
  dsimp
  have lhs : (a.1 + (k.1 + 1) % C.len) % C.len = (a.1 + (k.1 + 1)) % C.len := by
    rw [Nat.add_mod a.1 ((k.1 + 1) % C.len), Nat.mod_mod, ← Nat.add_mod]
  have rhs : ((a.1 + k.1) % C.len + 1) % C.len = (a.1 + k.1 + 1) % C.len := by
    rw [Nat.add_mod ((a.1 + k.1) % C.len) 1, Nat.mod_mod, ← Nat.add_mod]
  rw [lhs, rhs, Nat.add_assoc]

lemma rot_vertFinset {N : ℕ} (C : SimpleCycle N) (a : Fin C.len) :
    (C.rot a).vertFinset = C.vertFinset := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_vertFinset, card_vertFinset]; rfl)
  intro v hv
  rcases mem_image.mp hv with ⟨k, _, rfl⟩
  exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

lemma rot_cEdgeFinset {N : ℕ} (C : SimpleCycle N) (a : Fin C.len) :
    (C.rot a).cEdgeFinset = C.cEdgeFinset := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_cEdgeFinset, card_cEdgeFinset]; rfl)
  intro e he
  rcases mem_image.mp he with ⟨k, _, rfl⟩
  rw [C.rot_edge_eq a k]
  exact mem_image.mpr ⟨_, mem_univ _, rfl⟩

end SimpleCycle

lemma mem_fracVerts_iff_exists_oddCycle {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    {oddCycles : List (SimpleCycle N)} (hHI : IsHalfIntegralF2M y oddCycles) (v : Fin N) :
    v ∈ fracVerts y ↔ ∃ C ∈ oddCycles, v ∈ C.vertFinset := by
  classical
  rcases hHI with ⟨_, _, _, hSub, hCov, _⟩
  constructor
  · intro hv
    rcases (mem_filter.mp hv).2 with ⟨e, heInc⟩
    rcases mem_filter.mp heInc with ⟨heFrac, heCut⟩
    obtain ⟨C, hC, heC⟩ := hCov e heFrac
    rcases mem_image.mp heC with ⟨i, _, rfl⟩
    rw [C.edge_mem_cutEdges_singleton_iff] at heCut
    rcases heCut with rfl | rfl
    · exact ⟨C, hC, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
    · exact ⟨C, hC, mem_image.mpr ⟨C.next i, mem_univ _, rfl⟩⟩
  · rintro ⟨C, hC, hvC⟩
    rcases mem_image.mp hvC with ⟨i, _, rfl⟩
    refine mem_filter.mpr ⟨mem_univ _, ⟨C.edge i, mem_filter.mpr ⟨?_, ?_⟩⟩⟩
    · exact hSub C hC (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
    · exact (C.edge_mem_cutEdges_singleton_iff i _).mpr (Or.inl rfl)

private noncomputable def indEdge {N : ℕ} (e₀ : Sym2 (Fin N)) : Sym2 (Fin N) → ℝ :=
  open Classical in
  fun e => if e = e₀ then 1 else 0

private lemma cutSum_indEdge {N : ℕ} {a b : Fin N} (hab : a ≠ b) (w : Fin N) :
    cutSum (indEdge s(a, b)) {w} = (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
  classical
  dsimp [cutSum, indEdge]
  rw [Finset.sum_ite_eq' (cutEdges ({w} : Finset (Fin N))) s(a, b)]
  have hiff := mem_cutEdges_singleton_iff w hab
  split_ifs with h1 h2 h3
  all_goals
    try exact absurd (h2.symm.trans h3) hab
    try norm_num
    try exfalso; rw [hiff] at h1; tauto

private noncomputable def arcDelta {N : ℕ} (C : SimpleCycle N) (m : ℕ) : Sym2 (Fin N) → ℝ :=
  fun e =>
    ∑ k ∈ Finset.range m,
      ((-1 : ℝ) ^ k * ((1 : ℝ) / 2)) *
        indEdge (C.edge ⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩) e

private lemma arcDelta_apply_edge {N : ℕ} (C : SimpleCycle N) {m : ℕ} (hm_le : m ≤ C.len)
    (i : Fin C.len) :
    arcDelta C m (C.edge i) =
      if i.1 < m then (-1 : ℝ) ^ i.1 * ((1 : ℝ) / 2) else 0 := by
  classical
  dsimp [arcDelta, indEdge]
  by_cases hi : i.1 < m
  · rw [Finset.sum_eq_single i.1]
    · have hmod : (⟨i.1 % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ : Fin C.len) = i := by
        ext; exact Nat.mod_eq_of_lt i.2
      simp [hi, hmod]
    · intro k hk hki
      have hk_lt : k < C.len := lt_of_lt_of_le (Finset.mem_range.mp hk) hm_le
      have hne_fin : (⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ : Fin C.len) ≠ i := by
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv
        rw [Nat.mod_eq_of_lt hk_lt] at hv
        exact hki hv
      have hne_edge : C.edge i ≠ C.edge ⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ :=
        fun h => hne_fin (C.edge_injective h.symm)
      simp [hne_edge]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_m : k < m := Finset.mem_range.mp hk
    have hk_lt : k < C.len := lt_of_lt_of_le hk_m hm_le
    have hne_fin : (⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ : Fin C.len) ≠ i := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      rw [Nat.mod_eq_of_lt hk_lt] at hv
      omega
    have hne_edge : C.edge i ≠ C.edge ⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ :=
      fun h => hne_fin (C.edge_injective h.symm)
    simp [hne_edge]

private lemma arcDelta_apply_notMem {N : ℕ} (C : SimpleCycle N) (m : ℕ) {e : Sym2 (Fin N)}
    (he : e ∉ C.cEdgeFinset) :
    arcDelta C m e = 0 := by
  classical
  dsimp [arcDelta, indEdge]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : e ≠ C.edge ⟨k % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ :=
    fun hEq => he (hEq ▸ mem_image.mpr ⟨_, mem_univ _, rfl⟩)
  simp [hne]

private lemma cutSum_arcDelta {N : ℕ} (C : SimpleCycle N) {m : ℕ}
    (hm_odd : m % 2 = 1) (w : Fin N) :
    cutSum (arcDelta C m) {w} =
      ((1 : ℝ) / 2) * (if w = C.verts ⟨0, by have := C.len_ge_three; omega⟩ then 1 else 0) +
      ((1 : ℝ) / 2) * (if w = C.verts ⟨m % C.len, Nat.mod_lt _ (by have := C.len_ge_three; omega)⟩ then 1 else 0) := by
  classical
  have hlen_pos : 0 < C.len := by have := C.len_ge_three; omega
  have hswap :
      cutSum (arcDelta C m) {w} =
        ∑ k ∈ Finset.range m,
          ((-1 : ℝ) ^ k * ((1 : ℝ) / 2)) *
            cutSum (indEdge (C.edge ⟨k % C.len, Nat.mod_lt _ hlen_pos⟩)) {w} := by
    dsimp [cutSum, arcDelta]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  let idx : ℕ → Fin C.len := fun k => ⟨k % C.len, Nat.mod_lt _ hlen_pos⟩
  let g : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * ((1 : ℝ) / 2) * (if w = C.verts (idx k) then 1 else 0)
  have hnext_idx : ∀ k : ℕ, C.next (idx k) = idx (k + 1) := by
    intro k; ext; dsimp [SimpleCycle.next, idx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have htele_step : ∀ k : ℕ,
      ((-1 : ℝ) ^ k * ((1 : ℝ) / 2)) * cutSum (indEdge (C.edge (idx k))) {w} =
        g k - g (k + 1) := by
    intro k
    have hne : C.verts (idx k) ≠ C.verts (C.next (idx k)) :=
      fun h => C.next_ne_self _ (C.inj h).symm
    dsimp [SimpleCycle.edge]
    rw [cutSum_indEdge hne w, hnext_idx k]
    dsimp [g]
    rw [pow_succ]
    ring
  have hsum_eq :
      (∑ k ∈ Finset.range m,
        ((-1 : ℝ) ^ k * ((1 : ℝ) / 2)) * cutSum (indEdge (C.edge (idx k))) {w}) =
      ∑ k ∈ Finset.range m, (g k - g (k + 1)) :=
    Finset.sum_congr rfl fun k _ => htele_step k
  rw [hsum_eq, Finset.sum_range_sub' g m]
  obtain ⟨r, hr⟩ : ∃ r, m = 2 * r + 1 := ⟨m / 2, by omega⟩
  have hpow_m : (-1 : ℝ) ^ m = -1 := by
    rw [hr, pow_add, pow_mul]; norm_num
  have hidx0 : idx 0 = ⟨0, hlen_pos⟩ := by ext; simp [idx]
  dsimp [g]
  rw [hidx0, hpow_m]
  ring

/-- Eliminates a single-edge `1`-path `s(u, v) ∈ oneEdges y` between `u, v ∈ fracVerts y`,
producing a new `IsHalfIntegralF2M y' oddCycles'` with `suppEdges y' ⊆ suppEdges y` and strictly
fewer fractional edges. -/
theorem step_eliminate_singleEdge_onePath {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    {oddCycles : List (SimpleCycle N)} (hHI : IsHalfIntegralF2M y oddCycles)
    {u v : Fin N} (hu : u ∈ fracVerts y) (hv : v ∈ fracVerts y)
    (he₀ : s(u, v) ∈ oneEdges y) :
    ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles' : List (SimpleCycle N)),
      IsHalfIntegralF2M y' oddCycles' ∧
      suppEdges y' ⊆ suppEdges y ∧
      (fracEdges y').card < (fracEdges y).card := by
  classical
  obtain ⟨Cu, hCu, huC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI u).mp hu
  obtain ⟨Cv, hCv, hvC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI v).mp hv
  rcases hHI with ⟨hy, hOddAll, hPwDisj, hSubFrac, _, hHalfFrac⟩
  rcases mem_filter.mp he₀ with ⟨he₀_edge, hy_e₀⟩
  have huv_ne : u ≠ v := mem_edgeFinset_iff.mp he₀_edge
  have he₀_not_frac : s(u, v) ∉ fracEdges y := by
    intro hf; have := (mem_fracEdges_iff.mp hf).2.2; linarith
  have hPairDisjOrEq : Cu = Cv ∨ Disjoint Cu.vertFinset Cv.vertFinset := by
    have hpw_forall :
        ∀ (L : List (SimpleCycle N)),
          L.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset) →
          ∀ A ∈ L, ∀ B ∈ L, A ≠ B → Disjoint A.vertFinset B.vertFinset := by
      intro L
      induction L with
      | nil => intro _ A hA; simp at hA
      | cons X tl ih =>
        intro hpw A hA B hB hne
        rcases List.pairwise_cons.mp hpw with ⟨hX, htl⟩
        rcases List.mem_cons.mp hA with rfl | hA_tl
        · rcases List.mem_cons.mp hB with rfl | hB_tl
          · exact absurd rfl hne
          · exact hX B hB_tl
        · rcases List.mem_cons.mp hB with rfl | hB_tl
          · exact (hX A hA_tl).symm
          · exact ih htl A hA_tl B hB_tl hne
    by_cases hEq : Cu = Cv
    · exact Or.inl hEq
    · exact Or.inr (hpw_forall oddCycles hPwDisj Cu hCu Cv hCv hEq)
  rcases hPairDisjOrEq with rfl | hDisjUV
  · -- Chord step: u and v lie on the same odd cycle Cu
    rcases mem_image.mp huC with ⟨iu, _, rfl⟩
    let C₁ := Cu.rot iu
    have hC₁_len_eq : C₁.len = Cu.len := rfl
    have hvC₁ : v ∈ C₁.vertFinset := by rwa [Cu.rot_vertFinset iu]
    rcases mem_image.mp hvC₁ with ⟨j, _, hv_eq⟩
    have hu_C₁0 : C₁.verts ⟨0, by have := C₁.len_ge_three; omega⟩ = Cu.verts iu := by
      dsimp [C₁, SimpleCycle.rot]
      congr 1; ext; simp [Nat.mod_eq_of_lt iu.2]
    have hj_ne0 : j.1 ≠ 0 := by
      intro hj0
      have hj_eq : j = ⟨0, by have := C₁.len_ge_three; omega⟩ := by ext; exact hj0
      exact huv_ne (hu_C₁0.symm.trans (hj_eq ▸ hv_eq))
    have hC₁_sub : C₁.cEdgeFinset ⊆ fracEdges y := by
      rw [Cu.rot_cEdgeFinset iu]; exact hSubFrac Cu hCu
    have hC₁_odd : C₁.len % 2 = 1 := hOddAll Cu hCu
    have hj_ne1 : j.1 ≠ 1 := by
      intro hj1
      have hEdge0 : C₁.edge ⟨0, by have := C₁.len_ge_three; omega⟩ = s(Cu.verts iu, v) := by
        dsimp [SimpleCycle.edge, SimpleCycle.next]
        have hn : (⟨(0 + 1) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge_three; omega)⟩ : Fin C₁.len) = j := by
          ext; dsimp
          have h1lt : 1 < C₁.len := by have := C₁.len_ge_three; omega
          rw [Nat.mod_eq_of_lt h1lt, hj1]
        rw [hu_C₁0, hn, hv_eq]
      exact he₀_not_frac (hEdge0 ▸ hC₁_sub (mem_image.mpr ⟨_, mem_univ _, rfl⟩))
    have hj_ne_last : j.1 ≠ C₁.len - 1 := by
      intro hjl
      let last_idx : Fin C₁.len := ⟨C₁.len - 1, by have := C₁.len_ge_three; omega⟩
      have hjl_fin : j = last_idx := by ext; exact hjl
      have hEdgeL : C₁.edge last_idx = s(Cu.verts iu, v) := by
        have hn : C₁.next last_idx = ⟨0, by have := C₁.len_ge_three; omega⟩ := by
          ext; dsimp [SimpleCycle.next, last_idx]
          rw [Nat.sub_add_cancel (by have := C₁.len_ge_three; omega), Nat.mod_self]
        dsimp [SimpleCycle.edge]
        rw [hn, hu_C₁0, ← hjl_fin, hv_eq, Sym2.eq_swap]
      exact he₀_not_frac (hEdgeL ▸ hC₁_sub (mem_image.mpr ⟨_, mem_univ _, rfl⟩))
    have hex_rot :
        ∃ (C₂ : SimpleCycle N) (m : ℕ) (hm_lt : m < C₂.len),
          C₂.len = C₁.len ∧
          C₂.cEdgeFinset = C₁.cEdgeFinset ∧
          3 ≤ m ∧ m ≤ C₂.len - 2 ∧ m % 2 = 1 ∧
          s(C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩,
            C₂.verts ⟨m, hm_lt⟩) = s(Cu.verts iu, v) := by
      by_cases hj_odd : j.1 % 2 = 1
      · have hm3 : 3 ≤ j.1 := by omega
        have hm_hi : j.1 ≤ C₁.len - 2 := by have := j.2; omega
        refine ⟨C₁, j.1, j.2, rfl, rfl, hm3, hm_hi, hj_odd, ?_⟩
        have hj_fin : (⟨j.1, j.2⟩ : Fin C₁.len) = j := rfl
        rw [hu_C₁0, hj_fin, hv_eq]
      · let C₂ := C₁.rot j
        let m := C₁.len - j.1
        have hm_lt₂ : m < C₂.len := by change C₁.len - j.1 < C₁.len; have := j.2; omega
        have hm_odd : m % 2 = 1 := by
          have := hC₁_odd; have := j.2; omega
        have hm3 : 3 ≤ m := by
          dsimp [m]; have := hC₁_odd; have := j.2; omega
        have hm_hi : m ≤ C₂.len - 2 := by
          change C₁.len - j.1 ≤ C₁.len - 2; omega
        refine ⟨C₂, m, hm_lt₂, rfl, C₁.rot_cEdgeFinset j, hm3, hm_hi, hm_odd, ?_⟩
        have h2_0 : C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩ = v := by
          change C₁.verts ⟨(j.1 + 0) % C₁.len, _⟩ = v
          have hj_eq0 : (⟨(j.1 + 0) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge_three; omega)⟩ : Fin C₁.len) = j := by
            ext; simp [Nat.mod_eq_of_lt j.2]
          rw [hj_eq0, hv_eq]
        have h2_m : C₂.verts ⟨m, hm_lt₂⟩ = Cu.verts iu := by
          change C₁.verts ⟨(j.1 + m) % C₁.len, _⟩ = Cu.verts iu
          have hm_eq0 : (⟨(j.1 + m) % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge_three; omega)⟩ : Fin C₁.len) =
              ⟨0, by have := C₁.len_ge_three; omega⟩ := by
            ext; dsimp [m]
            rw [Nat.add_sub_of_le (le_of_lt j.2), Nat.mod_self]
          rw [hm_eq0, hu_C₁0]
        rw [h2_0, h2_m, Sym2.eq_swap]
    obtain ⟨C₂, m, hm_lt, hlen₂, hEdges₂, hm3, hm_hi, hm_odd, he₀_eq⟩ := hex_rot
    have hC₂_sub : C₂.cEdgeFinset ⊆ fracEdges y := hEdges₂ ▸ hC₁_sub
    let a := C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩
    let b := C₂.verts ⟨m, hm_lt⟩
    have hab_eq : s(a, b) = s(Cu.verts iu, v) := he₀_eq
    have hab_ne : a ≠ b := fun h => by
      have := congrArg Fin.val (C₂.inj h); dsimp at this; omega
    let Δ : Sym2 (Fin N) → ℝ :=
      fun e => arcDelta C₂ m e - ((1 : ℝ) / 2) * indEdge s(a, b) e
    let y₁ : Sym2 (Fin N) → ℝ := fun e => y e + Δ e
    have hy₁_f2m : IsF2M y₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro w
        have hnotC₂ : s(w, w) ∉ C₂.cEdgeFinset := fun h =>
          (mem_edgeFinset_iff.mp (mem_fracEdges_iff.mp (hC₂_sub h)).1) rfl
        have hne_ab : s(w, w) ≠ s(a, b) := by
          intro h
          have : s(w, w) ∈ edgeFinset N := h ▸ hab_eq ▸ he₀_edge
          exact (mem_edgeFinset_iff.mp this) rfl
        dsimp [y₁, Δ, indEdge]
        rw [hy.1 w, arcDelta_apply_notMem C₂ m hnotC₂]
        simp [hne_ab]
      · intro e
        by_cases he_ab : e = s(a, b)
        · subst he_ab
          have hnotC₂ : s(a, b) ∉ C₂.cEdgeFinset := fun h =>
            he₀_not_frac (hab_eq ▸ hC₂_sub h)
          dsimp [y₁, Δ, indEdge]
          rw [hab_eq, hy_e₀, ← hab_eq, arcDelta_apply_notMem C₂ m hnotC₂]
          norm_num
        · by_cases heC₂ : e ∈ C₂.cEdgeFinset
          · rcases mem_image.mp heC₂ with ⟨k, _, rfl⟩
            have hy_k : y (C₂.edge k) = (1 : ℝ) / 2 := hHalfFrac _ (hC₂_sub heC₂)
            dsimp [y₁, Δ, indEdge]
            rw [hy_k, arcDelta_apply_edge C₂ (le_of_lt hm_lt) k]
            simp only [he_ab, ↓reduceIte, mul_zero, sub_zero]
            by_cases hkm : k.1 < m
            · simp only [hkm, ↓reduceIte]
              rcases Nat.even_or_odd' k.1 with ⟨q, hq | hq⟩
              · rw [hq]
                have hp : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
                rw [hp]; norm_num
              · rw [hq]
                have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
                rw [hp]; norm_num
            · simp only [hkm, ↓reduceIte]
              norm_num
          · dsimp [y₁, Δ, indEdge]
            rw [arcDelta_apply_notMem C₂ m heC₂]
            simp only [he_ab, ↓reduceIte, mul_zero, sub_zero, add_zero]
            exact hy.2.1 e
      · intro w
        have hlin :
            cutSum y₁ {w} = cutSum y {w} + cutSum (arcDelta C₂ m) {w} -
              ((1 : ℝ) / 2) * cutSum (indEdge s(a, b)) {w} := by
          dsimp [cutSum, y₁, Δ]
          have h1 :
              (∑ e ∈ cutEdges ({w} : Finset (Fin N)),
                (y e + (arcDelta C₂ m e - ((1 : ℝ) / 2) * indEdge s(a, b) e))) =
              (∑ e ∈ cutEdges ({w} : Finset (Fin N)), y e) +
                ((∑ e ∈ cutEdges ({w} : Finset (Fin N)), arcDelta C₂ m e) -
                 (∑ e ∈ cutEdges ({w} : Finset (Fin N)), ((1 : ℝ) / 2) * indEdge s(a, b) e)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [h1, Finset.mul_sum]
          ring
        rw [hlin, hy.2.2 w, cutSum_arcDelta C₂ hm_odd w, cutSum_indEdge hab_ne w]
        have hm_mod : (⟨m % C₂.len, Nat.mod_lt _ (by have := C₂.len_ge_three; omega)⟩ : Fin C₂.len) =
            ⟨m, hm_lt⟩ := by
          ext; exact Nat.mod_eq_of_lt hm_lt
        rw [hm_mod]
        dsimp [a, b]
        ring
    have hSupp₁ : suppEdges y₁ ⊆ suppEdges y := by
      intro e he₁
      rcases mem_filter.mp he₁ with ⟨heEdge, hy₁_pos⟩
      refine mem_filter.mpr ⟨heEdge, ?_⟩
      by_contra hy_le0
      have hy0 : y e = 0 := le_antisymm (not_lt.mp hy_le0) (hy.2.1 e).1
      have hnot_ab : e ≠ s(a, b) := fun h => by
        rw [h, hab_eq, hy_e₀] at hy0; norm_num at hy0
      have hnot_C₂ : e ∉ C₂.cEdgeFinset := fun h => by
        have := hHalfFrac e (hC₂_sub h); linarith
      dsimp [y₁, Δ, indEdge] at hy₁_pos
      rw [hy0, arcDelta_apply_notMem C₂ m hnot_C₂] at hy₁_pos
      simp [hnot_ab] at hy₁_pos
    let i0 : Fin C₂.len := ⟨0, by omega⟩
    let i1 : Fin C₂.len := ⟨1, by omega⟩
    let i2 : Fin C₂.len := ⟨2, by omega⟩
    have hnotF : ∀ k : Fin C₂.len, k.1 < m → C₂.edge k ∉ fracEdges y₁ := by
      intro k hkm hf
      obtain ⟨_, hgt0, hlt1⟩ := mem_fracEdges_iff.mp hf
      have heC₂ : C₂.edge k ∈ C₂.cEdgeFinset := mem_image.mpr ⟨k, mem_univ k, rfl⟩
      have hne_ab : C₂.edge k ≠ s(a, b) := fun h =>
        he₀_not_frac (hab_eq ▸ h ▸ hC₂_sub heC₂)
      dsimp [y₁, Δ, indEdge] at hgt0 hlt1
      rw [hHalfFrac _ (hC₂_sub heC₂), arcDelta_apply_edge C₂ (le_of_lt hm_lt) k] at hgt0 hlt1
      simp only [hkm, hne_ab, ↓reduceIte, mul_zero, sub_zero] at hgt0 hlt1
      rcases Nat.even_or_odd' k.1 with ⟨q, hq | hq⟩
      · rw [hq] at hlt1
        have hp : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
        rw [hp] at hlt1; linarith
      · rw [hq] at hgt0
        have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        rw [hp] at hgt0; linarith
    have hSubFrac₁ :
        fracEdges y₁ ⊆
          insert s(a, b) (((fracEdges y).erase (C₂.edge i0)).erase (C₂.edge i1) |>.erase (C₂.edge i2)) := by
      intro e heF₁
      by_cases he_ab : e = s(a, b)
      · subst he_ab; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        have heFy : e ∈ fracEdges y := by
          by_contra hnotFy
          obtain ⟨heEdge, hgt0, hlt1⟩ := mem_fracEdges_iff.mp heF₁
          have hnotC₂ : e ∉ C₂.cEdgeFinset := fun h => hnotFy (hC₂_sub h)
          dsimp [y₁, Δ, indEdge] at hgt0 hlt1
          rw [arcDelta_apply_notMem C₂ m hnotC₂] at hgt0 hlt1
          simp only [he_ab, ↓reduceIte, mul_zero, sub_zero, add_zero] at hgt0 hlt1
          exact hnotFy (mem_fracEdges_iff.mpr ⟨heEdge, hgt0, hlt1⟩)
        have hne0 : e ≠ C₂.edge i0 := fun h => hnotF i0 (by dsimp [i0]; omega) (h ▸ heF₁)
        have hne1 : e ≠ C₂.edge i1 := fun h => hnotF i1 (by dsimp [i1]; omega) (h ▸ heF₁)
        have hne2 : e ≠ C₂.edge i2 := fun h => hnotF i2 (by dsimp [i2]; omega) (h ▸ heF₁)
        exact mem_erase.mpr ⟨hne2, mem_erase.mpr ⟨hne1, mem_erase.mpr ⟨hne0, heFy⟩⟩⟩
    have h0_in : C₂.edge i0 ∈ fracEdges y := hC₂_sub (mem_image.mpr ⟨i0, mem_univ i0, rfl⟩)
    have h1_in : C₂.edge i1 ∈ (fracEdges y).erase (C₂.edge i0) :=
      mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (C₂.edge_injective h); dsimp [i0, i1] at this; omega,
        hC₂_sub (mem_image.mpr ⟨i1, mem_univ i1, rfl⟩)⟩
    have h2_in : C₂.edge i2 ∈ ((fracEdges y).erase (C₂.edge i0)).erase (C₂.edge i1) :=
      mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (C₂.edge_injective h); dsimp [i1, i2] at this; omega,
        mem_erase.mpr ⟨fun h => by have := congrArg Fin.val (C₂.edge_injective h); dsimp [i0, i2] at this; omega,
          hC₂_sub (mem_image.mpr ⟨i2, mem_univ i2, rfl⟩)⟩⟩
    have hcard_lt : (fracEdges y₁).card < (fracEdges y).card := by
      have hc1 := Finset.card_le_card hSubFrac₁
      have hc2 := Finset.card_insert_le s(a, b)
        ((((fracEdges y).erase (C₂.edge i0)).erase (C₂.edge i1)).erase (C₂.edge i2))
      have he2 := Finset.card_erase_add_one h2_in
      have he1 := Finset.card_erase_add_one h1_in
      have he0 := Finset.card_erase_add_one h0_in
      omega
    obtain ⟨y', cyc', hHI', hSupp', hcard'⟩ := exists_halfIntegral_f2m_sub_supp hy₁_f2m hSupp₁
    exact ⟨y', cyc', hHI', hSupp', lt_of_le_of_lt hcard' hcard_lt⟩
  · -- Cross step: u ∈ Cu and v ∈ Cv with Disjoint Cu.vertFinset Cv.vertFinset
    rcases mem_image.mp huC with ⟨iu, _, rfl⟩
    rcases mem_image.mp hvC with ⟨iv, _, rfl⟩
    let C₁ := Cu.rot iu
    let C₂ := Cv.rot iv
    have hC₁_sub : C₁.cEdgeFinset ⊆ fracEdges y := by
      rw [Cu.rot_cEdgeFinset iu]; exact hSubFrac Cu hCu
    have hC₂_sub : C₂.cEdgeFinset ⊆ fracEdges y := by
      rw [Cv.rot_cEdgeFinset iv]; exact hSubFrac Cv hCv
    have hC₁_odd : C₁.len % 2 = 1 := hOddAll Cu hCu
    have hC₂_odd : C₂.len % 2 = 1 := hOddAll Cv hCv
    have hDisjEdges : Disjoint C₁.cEdgeFinset C₂.cEdgeFinset := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases mem_image.mp he₁ with ⟨k₁, _, rfl⟩
      rcases mem_image.mp he₂ with ⟨k₂, _, hEq⟩
      have hv_in₁ : C₁.verts k₁ ∈ Cu.vertFinset := by
        rw [← Cu.rot_vertFinset iu]; exact mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩
      have hv_in₂ : C₁.verts k₁ ∈ Cv.vertFinset := by
        rw [← Cv.rot_vertFinset iv]
        dsimp [SimpleCycle.edge] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [← h1]; exact mem_image.mpr ⟨k₂, mem_univ k₂, rfl⟩
        · rw [← h2]; exact mem_image.mpr ⟨C₂.next k₂, mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp hDisjUV hv_in₁ hv_in₂
    have hu_C₁0 : C₁.verts ⟨0, by have := C₁.len_ge_three; omega⟩ = Cu.verts iu := by
      dsimp [C₁, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt iu.2]
    have hv_C₂0 : C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩ = Cv.verts iv := by
      dsimp [C₂, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt iv.2]
    let e₀ := s(Cu.verts iu, Cv.verts iv)
    let Δ : Sym2 (Fin N) → ℝ :=
      fun e => arcDelta C₁ C₁.len e + arcDelta C₂ C₂.len e - indEdge e₀ e
    let y₁ : Sym2 (Fin N) → ℝ := fun e => y e + Δ e
    have hy₁_f2m : IsF2M y₁ := by
      refine ⟨?_, ?_, ?_⟩
      · intro w
        have hnot₁ : s(w, w) ∉ C₁.cEdgeFinset := fun h =>
          (mem_edgeFinset_iff.mp (mem_fracEdges_iff.mp (hC₁_sub h)).1) rfl
        have hnot₂ : s(w, w) ∉ C₂.cEdgeFinset := fun h =>
          (mem_edgeFinset_iff.mp (mem_fracEdges_iff.mp (hC₂_sub h)).1) rfl
        have hne₀ : s(w, w) ≠ e₀ := by
          intro h
          have : s(w, w) ∈ edgeFinset N := h ▸ he₀_edge
          exact (mem_edgeFinset_iff.mp this) rfl
        dsimp [y₁, Δ, indEdge]
        rw [hy.1 w, arcDelta_apply_notMem C₁ _ hnot₁, arcDelta_apply_notMem C₂ _ hnot₂]
        simp [hne₀]
      · intro e
        by_cases he_eq : e = e₀
        · subst he_eq
          have hnot₁ : e₀ ∉ C₁.cEdgeFinset := fun h => he₀_not_frac (hC₁_sub h)
          have hnot₂ : e₀ ∉ C₂.cEdgeFinset := fun h => he₀_not_frac (hC₂_sub h)
          dsimp [y₁, Δ, indEdge, e₀]
          rw [hy_e₀, arcDelta_apply_notMem C₁ _ hnot₁, arcDelta_apply_notMem C₂ _ hnot₂]
          simp
        · by_cases he₁ : e ∈ C₁.cEdgeFinset
          · have hnot₂ : e ∉ C₂.cEdgeFinset := Finset.disjoint_left.mp hDisjEdges he₁
            rcases mem_image.mp he₁ with ⟨k, _, rfl⟩
            dsimp [y₁, Δ, indEdge]
            rw [hHalfFrac _ (hC₁_sub he₁), arcDelta_apply_edge C₁ le_rfl k,
              arcDelta_apply_notMem C₂ _ hnot₂]
            simp only [k.2, he_eq, ↓reduceIte, add_zero, sub_zero]
            rcases Nat.even_or_odd' k.1 with ⟨q, hq | hq⟩
            · rw [hq]
              have hp : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
              rw [hp]; norm_num
            · rw [hq]
              have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
              rw [hp]; norm_num
          · by_cases he₂ : e ∈ C₂.cEdgeFinset
            · rcases mem_image.mp he₂ with ⟨k, _, rfl⟩
              dsimp [y₁, Δ, indEdge]
              rw [hHalfFrac _ (hC₂_sub he₂), arcDelta_apply_notMem C₁ _ he₁,
                arcDelta_apply_edge C₂ le_rfl k]
              simp only [k.2, he_eq, ↓reduceIte, zero_add, sub_zero]
              rcases Nat.even_or_odd' k.1 with ⟨q, hq | hq⟩
              · rw [hq]
                have hp : (-1 : ℝ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
                rw [hp]; norm_num
              · rw [hq]
                have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
                rw [hp]; norm_num
            · dsimp [y₁, Δ, indEdge]
              rw [arcDelta_apply_notMem C₁ _ he₁, arcDelta_apply_notMem C₂ _ he₂]
              simp only [he_eq, ↓reduceIte, add_zero, sub_zero]
              exact hy.2.1 e
      · intro w
        have hlin :
            cutSum y₁ {w} = cutSum y {w} + cutSum (arcDelta C₁ C₁.len) {w} +
              cutSum (arcDelta C₂ C₂.len) {w} - cutSum (indEdge e₀) {w} := by
          dsimp [cutSum, y₁, Δ]
          have h1 :
              (∑ e ∈ cutEdges ({w} : Finset (Fin N)),
                (y e + (arcDelta C₁ C₁.len e + arcDelta C₂ C₂.len e - indEdge e₀ e))) =
              (∑ e ∈ cutEdges ({w} : Finset (Fin N)), y e) +
                (((∑ e ∈ cutEdges ({w} : Finset (Fin N)), arcDelta C₁ C₁.len e) +
                  (∑ e ∈ cutEdges ({w} : Finset (Fin N)), arcDelta C₂ C₂.len e)) -
                 (∑ e ∈ cutEdges ({w} : Finset (Fin N)), indEdge e₀ e)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rw [h1]
          ring
        rw [hlin, hy.2.2 w, cutSum_arcDelta C₁ hC₁_odd w, cutSum_arcDelta C₂ hC₂_odd w,
          cutSum_indEdge huv_ne w]
        have hm₁ : (⟨C₁.len % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge_three; omega)⟩ : Fin C₁.len) =
            ⟨0, by have := C₁.len_ge_three; omega⟩ := by ext; simp [Nat.mod_self]
        have hm₂ : (⟨C₂.len % C₂.len, Nat.mod_lt _ (by have := C₂.len_ge_three; omega)⟩ : Fin C₂.len) =
            ⟨0, by have := C₂.len_ge_three; omega⟩ := by ext; simp [Nat.mod_self]
        rw [hm₁, hm₂, hu_C₁0, hv_C₂0]
        ring
    have hSupp₁ : suppEdges y₁ ⊆ suppEdges y := by
      intro e he₁
      rcases mem_filter.mp he₁ with ⟨heEdge, hy₁_pos⟩
      refine mem_filter.mpr ⟨heEdge, ?_⟩
      by_contra hy_le0
      have hy0 : y e = 0 := le_antisymm (not_lt.mp hy_le0) (hy.2.1 e).1
      have hnot₀ : e ≠ e₀ := fun h => by rw [h, hy_e₀] at hy0; norm_num at hy0
      have hnot₁ : e ∉ C₁.cEdgeFinset := fun h => by have := hHalfFrac e (hC₁_sub h); linarith
      have hnot₂ : e ∉ C₂.cEdgeFinset := fun h => by have := hHalfFrac e (hC₂_sub h); linarith
      dsimp [y₁, Δ, indEdge] at hy₁_pos
      rw [hy0, arcDelta_apply_notMem C₁ _ hnot₁, arcDelta_apply_notMem C₂ _ hnot₂] at hy₁_pos
      simp [hnot₀] at hy₁_pos
    let i0 : Fin C₁.len := ⟨0, by have := C₁.len_ge_three; omega⟩
    have he0_notF₁ : C₁.edge i0 ∉ fracEdges y₁ := by
      intro hf
      obtain ⟨_, _, hlt1⟩ := mem_fracEdges_iff.mp hf
      have heC₁ : C₁.edge i0 ∈ C₁.cEdgeFinset := mem_image.mpr ⟨i0, mem_univ i0, rfl⟩
      have hnot₂ : C₁.edge i0 ∉ C₂.cEdgeFinset := Finset.disjoint_left.mp hDisjEdges heC₁
      have hne₀ : C₁.edge i0 ≠ e₀ := by
        intro h
        have : e₀ ∈ fracEdges y := h ▸ hC₁_sub heC₁
        exact he₀_not_frac this
      dsimp [y₁, Δ, indEdge] at hlt1
      rw [hHalfFrac _ (hC₁_sub heC₁), arcDelta_apply_edge C₁ le_rfl i0,
        arcDelta_apply_notMem C₂ _ hnot₂] at hlt1
      simp [i0, i0.2, hne₀] at hlt1
      norm_num at hlt1
    have hSubErase : fracEdges y₁ ⊆ (fracEdges y).erase (C₁.edge i0) := by
      intro e heF₁
      have heFy : e ∈ fracEdges y := by
        by_contra hnotFy
        obtain ⟨heEdge, hgt0, hlt1⟩ := mem_fracEdges_iff.mp heF₁
        have hnot₁ : e ∉ C₁.cEdgeFinset := fun h => hnotFy (hC₁_sub h)
        have hnot₂ : e ∉ C₂.cEdgeFinset := fun h => hnotFy (hC₂_sub h)
        dsimp [y₁, Δ, indEdge] at hgt0 hlt1
        rw [arcDelta_apply_notMem C₁ _ hnot₁, arcDelta_apply_notMem C₂ _ hnot₂] at hgt0 hlt1
        by_cases he_eq : e = e₀
        · subst he_eq; dsimp [e₀] at hgt0; rw [hy_e₀] at hgt0; simp at hgt0
        · simp [he_eq] at hgt0 hlt1
          exact hnotFy (mem_fracEdges_iff.mpr ⟨heEdge, hgt0, hlt1⟩)
      exact mem_erase.mpr ⟨fun h => he0_notF₁ (h ▸ heF₁), heFy⟩
    have hcard_lt : (fracEdges y₁).card < (fracEdges y).card :=
      lt_of_le_of_lt (Finset.card_le_card hSubErase)
        (Finset.card_erase_lt_of_mem (hC₁_sub (mem_image.mpr ⟨i0, mem_univ i0, rfl⟩)))
    obtain ⟨y', cyc', hHI', hSupp', hcard'⟩ := exists_halfIntegral_f2m_sub_supp hy₁_f2m hSupp₁
    exact ⟨y', cyc', hHI', hSupp', lt_of_le_of_lt hcard' hcard_lt⟩

private theorem exists_canonical_halfIntegral_f2m_aux {N : ℕ} :
    ∀ (k : ℕ) {y : Sym2 (Fin N) → ℝ} {oddCycles : List (SimpleCycle N)},
      (fracEdges y).card ≤ k →
      IsHalfIntegralF2M y oddCycles →
      ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles' : List (SimpleCycle N)),
        IsHalfIntegralF2M y' oddCycles' ∧
        suppEdges y' ⊆ suppEdges y ∧
        (∀ u ∈ fracVerts y', ∀ v ∈ fracVerts y', s(u, v) ∉ oneEdges y')
  | k, y, oddCycles, hk, hHI => by
    classical
    by_cases hbad : ∃ u ∈ fracVerts y, ∃ v ∈ fracVerts y, s(u, v) ∈ oneEdges y
    · rcases hbad with ⟨u, hu, v, hv, he₀⟩
      obtain ⟨y₁, cyc₁, hHI₁, hSupp₁, hlt⟩ :=
        step_eliminate_singleEdge_onePath hHI hu hv he₀
      cases k with
      | zero => omega
      | succ k' =>
        obtain ⟨y', cyc', hHI', hSupp', hClean⟩ :=
          exists_canonical_halfIntegral_f2m_aux k' (by omega) hHI₁
        exact ⟨y', cyc', hHI', Subset.trans hSupp' hSupp₁, hClean⟩
    · push Not at hbad
      exact ⟨y, oddCycles, hHI, Subset.refl _, hbad⟩

/-- **Canonical Half-Integral `2`-Matching Theorem (QSWvZ Section 3 / Section 4)**:
For any reduced `(1,2)`-TSP Subtour-LP point `x ∈ subtourLP N` (`3 ≤ N`,
`(N : ℝ) ≤ lpCost c x < (N : ℝ) + 1`), there exists a canonical half-integral `2`-matching
`(y, oddCycles)` with zero single-edge `1`-paths joining fractional vertices, such that either:
- `((suppEdges y).filter (fun e => c e = 2)).card = 0` and `(N : ℝ) ≤ lpCost c x`, or
- `((suppEdges y).filter (fun e => c e = 2)).card ≤ 1` and `(N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x`. -/
theorem exists_canonical_halfIntegral_f2m {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (y : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
      IsHalfIntegralF2M y oddCycles ∧
      (∀ u ∈ fracVerts y, ∀ v ∈ fracVerts y, s(u, v) ∉ oneEdges y) ∧
      ((((suppEdges y).filter fun e => c e = 2).card = 0 ∧ (N : ℝ) ≤ lpCost c x) ∨
       (((suppEdges y).filter fun e => c e = 2).card ≤ 1 ∧
        (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x)) := by
  classical
  obtain ⟨y₀, cyc₀, hHI₀, hcost₀⟩ := exists_halfIntegral_f2m hN c hx
  obtain ⟨y, cyc, hHI, hSuppSub, hClean⟩ :=
    exists_canonical_halfIntegral_f2m_aux (fracEdges y₀).card le_rfl hHI₀
  let S₂₀ := (suppEdges y₀).filter fun e => c e = 2
  let S₂ := (suppEdges y).filter fun e => c e = 2
  have hS₂_sub : S₂ ⊆ S₂₀ := Finset.filter_subset_filter _ hSuppSub
  have hHalfLe : ∀ e ∈ S₂₀, (1 : ℝ) / 2 ≤ y₀ e := by
    intro e he
    rcases mem_filter.mp he with ⟨heSupp, _⟩
    rcases mem_filter.mp heSupp with ⟨heEdge, hy₀_pos⟩
    by_cases heF : e ∈ fracEdges y₀
    · linarith [hHI₀.2.2.2.2.2 e heF]
    · rcases eq_zero_or_one_of_not_mem_fracEdges hHI₀.1 heEdge heF with h0 | h1
      · linarith
      · linarith
  have hCostTwoSum_ge : ((S₂₀.card : ℝ) * ((1 : ℝ) / 2)) ≤ costTwoSum c y₀ := by
    have hSubTwo : S₂₀ ⊆ costTwoEdges c := by
      intro e he
      rcases mem_filter.mp he with ⟨heSupp, hc2⟩
      exact mem_filter.mpr ⟨(mem_filter.mp heSupp).1, hc2⟩
    calc
      (S₂₀.card : ℝ) * ((1 : ℝ) / 2) = ∑ _e ∈ S₂₀, ((1 : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S₂₀, y₀ e := Finset.sum_le_sum hHalfLe
      _ ≤ ∑ e ∈ costTwoEdges c, y₀ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubTwo fun e _ _ =>
          (hHI₀.1.2.1 e).1
  have hCostEq₀ := lpCost_eq_add_costTwoSum_of_isF2M hc hHI₀.1
  have hlt1 : (S₂₀.card : ℝ) * ((1 : ℝ) / 2) < 1 := by linarith
  have hcard_lt2 : S₂₀.card < 2 := by
    by_contra hge2
    have hge2_real : (2 : ℝ) ≤ (S₂₀.card : ℝ) := by exact_mod_cast (not_lt.mp hge2)
    linarith
  refine ⟨y, cyc, hHI, hClean, ?_⟩
  by_cases h0 : S₂₀.card = 0
  · left
    have hle0 : S₂.card ≤ 0 := by
      have := Finset.card_le_card hS₂_sub; omega
    exact ⟨Nat.eq_zero_of_le_zero hle0, hlo⟩
  · right
    have h1 : S₂₀.card = 1 := by omega
    have hge_half : (1 : ℝ) / 2 ≤ costTwoSum c y₀ := by
      rw [h1] at hCostTwoSum_ge; linarith
    have hle1 : S₂.card ≤ 1 := by
      have := Finset.card_le_card hS₂_sub; omega
    exact ⟨hle1, by linarith⟩

end TruthMines.MetricTSPOneTwoGap
