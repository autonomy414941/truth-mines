module

public import TruthMines.Results.MetricTSPOneTwoGap.TwoRegularHalfIntegrality

/-!
# Cost-Preserving Single-Edge `1`-Path Canonicalization of Half-Integral `2`-Matchings

Eliminates single-edge `1`-paths joining fractional vertices of a half-integral fractional
`2`-matching `y` while preserving **both** `suppEdges y' ⊆ suppEdges y` and
`lpCost c y' ≤ lpCost c y`, strictly shrinking `(fracEdges y).card` at each step.

For any reduced `(1,2)`-TSP Subtour-LP point `x ∈ subtourLP N` (`3 ≤ N`,
`(N : ℝ) ≤ lpCost c x < (N : ℝ) + 1`), this yields a half-integral `2`-matching `(y, oddCycles)`
satisfying one of two clean structural alternatives:
1. **Case A (`0` cost-`2` edges)**: every edge in `suppEdges y` has cost `1`, and **zero**
   single-edge `1`-paths remain between fractional vertices (`(N : ℝ) ≤ lpCost c x`).
2. **Case B (`1` fractional cost-`2` edge)**: `(N : ℝ) + 1 / 2 ≤ lpCost c x`, there is a distinguished
   odd `1/2`-cycle `O_star` (`O_star :: restCycles` permutes `oddCycles`, or `O_star ∈ oddCycles`)
   whose wrap-around edge `es = O_star.edge ⟨O_star.len - 1, _⟩` is the **unique** cost-`2` edge in
   `suppEdges y` (so every `1`-edge and every other `1/2`-edge has cost `1`), and any remaining
   single-edge `1`-path `s(u, v) ∈ oneEdges y` between `u, v ∈ fracVerts y` has neither endpoint at
   an odd index of `O_star` and at least one endpoint at an even index of `O_star`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.MetricTSPOneTwoGap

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
under `(1,2)`-metric `c`, preserving **both** `suppEdges y' ⊆ suppEdges y₀` and
`lpCost c y' ≤ lpCost c y₁`, with `(fracEdges y').card ≤ (fracEdges y₁).card`. -/
lemma exists_halfIntegral_f2m_sub_supp_cost {N : ℕ} {c y₀ y₁ : Sym2 (Fin N) → ℝ}
    (hc : IsOneTwoMetric c) (hy₁ : IsF2M y₁) (hsub : suppEdges y₁ ⊆ suppEdges y₀) :
    ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
      IsHalfIntegralF2M y' oddCycles ∧
      suppEdges y' ⊆ suppEdges y₀ ∧
      lpCost c y' ≤ lpCost c y₁ ∧
      (fracEdges y').card ≤ (fracEdges y₁).card := by
  classical
  let M : ℝ := 2 * (N : ℝ) + 2
  let c_pen : Sym2 (Fin N) → ℝ := fun e => if e ∈ suppEdges y₀ then 0 else M
  let c_aug : Sym2 (Fin N) → ℝ := fun e => c e + c_pen e
  have hSplitAug : ∀ z : Sym2 (Fin N) → ℝ, lpCost c_aug z = lpCost c z + lpCost c_pen z := by
    intro z
    dsimp [lpCost, c_aug]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => add_mul (c e) (c_pen e) (z e)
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
  have hy₁_ub : lpCost c y₁ ≤ 2 * (N : ℝ) := by
    have hsum_y₁ : (∑ e ∈ edgeFinset N, y₁ e) = (N : ℝ) := by
      have hdeg := sum_cutSum_singleton_eq_two_mul_sum_edgeFinset y₁
      have hall2 : (∑ v : Fin N, cutSum y₁ {v}) = 2 * (N : ℝ) := by
        have : (∑ v : Fin N, cutSum y₁ {v}) = ∑ _v : Fin N, (2 : ℝ) :=
          Finset.sum_congr rfl fun v _ => hy₁.2.2 v
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      linarith
    have hle2 : lpCost c y₁ ≤ ∑ e ∈ edgeFinset N, 2 * y₁ e := by
      dsimp [lpCost]
      refine Finset.sum_le_sum fun e he => ?_
      have hc2 : c e ≤ 2 := by rcases hc.2 e he with h1 | h2 <;> linarith
      exact mul_le_mul_of_nonneg_right hc2 (hy₁.2.1 e).1
    rw [← Finset.mul_sum, hsum_y₁] at hle2
    exact hle2
  obtain ⟨y', cyc, hHI, hle, hcard⟩ :=
    exists_halfIntegral_f2m_of_isF2M c_aug (fracEdges y₁).card le_rfl hy₁
  rw [hSplitAug y', hSplitAug y₁, hpen₁, add_zero] at hle
  have hy'_lb : (N : ℝ) ≤ lpCost c y' := by
    rw [lpCost_eq_add_costTwoSum_of_isF2M hc hHI.1]
    have hnn_two : 0 ≤ costTwoSum c y' :=
      Finset.sum_nonneg fun e _ => (hHI.1.2.1 e).1
    linarith
  have hnn_pen : ∀ e ∈ edgeFinset N, 0 ≤ c_pen e * y' e := by
    intro e _
    refine mul_nonneg ?_ (hHI.1.2.1 e).1
    dsimp [c_pen, M]; split_ifs <;> positivity
  have hSuppSub : suppEdges y' ⊆ suppEdges y₀ := by
    intro e₀ he₀'
    rcases mem_filter.mp he₀' with ⟨he₀Edge, hy'pos⟩
    by_contra hnot₀
    have hy'_half : (1 : ℝ) / 2 ≤ y' e₀ := by
      by_cases hf : e₀ ∈ fracEdges y'
      · linarith [hHI.2.2.2.2.2 e₀ hf]
      · rcases eq_zero_or_one_of_not_mem_fracEdges hHI.1 he₀Edge hf with h0 | h1 <;> linarith
    have hsingle : c_pen e₀ * y' e₀ ≤ lpCost c_pen y' :=
      Finset.single_le_sum hnn_pen he₀Edge
    have hpen_val : (N : ℝ) + 1 ≤ c_pen e₀ * y' e₀ := by
      dsimp [c_pen, M] at hsingle ⊢
      simp only [hnot₀, ↓reduceIte]
      nlinarith
    linarith
  have hpen' : lpCost c_pen y' = 0 := by
    dsimp [lpCost, c_pen]
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases he₀ : e ∈ suppEdges y₀
    · simp [he₀]
    · have he' : e ∉ suppEdges y' := fun h => he₀ (hSuppSub h)
      have hy_le : y' e ≤ 0 := by
        by_contra hgt
        exact he' (mem_filter.mpr ⟨he, not_le.mp hgt⟩)
      have hy_eq : y' e = 0 := le_antisymm hy_le (hHI.1.2.1 e).1
      simp [he₀, hy_eq]
  exact ⟨y', cyc, hHI, hSuppSub, by linarith, hcard⟩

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

/-- Even-indexed vertices `{C.verts k | k.1 % 2 = 0}` of `C`. -/
noncomputable def evenVerts {N : ℕ} (C : SimpleCycle N) : Finset (Fin N) :=
  (Finset.univ.filter fun k : Fin C.len => k.1 % 2 = 0).image C.verts

/-- Odd-indexed vertices `{C.verts k | k.1 % 2 = 1}` of `C`. -/
noncomputable def oddVerts {N : ℕ} (C : SimpleCycle N) : Finset (Fin N) :=
  (Finset.univ.filter fun k : Fin C.len => k.1 % 2 = 1).image C.verts

lemma mem_evenVerts_iff {N : ℕ} (C : SimpleCycle N) (v : Fin N) :
    v ∈ C.evenVerts ↔ ∃ k : Fin C.len, k.1 % 2 = 0 ∧ C.verts k = v := by
  simp [evenVerts]

lemma mem_oddVerts_iff {N : ℕ} (C : SimpleCycle N) (v : Fin N) :
    v ∈ C.oddVerts ↔ ∃ k : Fin C.len, k.1 % 2 = 1 ∧ C.verts k = v := by
  simp [oddVerts]

lemma evenVerts_union_oddVerts {N : ℕ} (C : SimpleCycle N) :
    C.evenVerts ∪ C.oddVerts = C.vertFinset := by
  ext v
  simp only [mem_union, mem_evenVerts_iff, mem_oddVerts_iff, vertFinset, mem_image, mem_univ,
    true_and]
  constructor
  · rintro (⟨k, _, rfl⟩ | ⟨k, _, rfl⟩) <;> exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k.1 % 2 = 0
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr ⟨k, by omega, rfl⟩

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

/-- Core chord perturbation on an odd `1/2`-cycle `B` at indices `ku.1 < kv.1` with
`s(B.verts ku, B.verts kv) ∈ oneEdges y`: constructs an `IsF2M y₁` with `suppEdges y₁ ⊆ suppEdges y`
and `(fracEdges y₁).card < (fracEdges y).card`, such that `y₁ e = y e` outside `B.cEdgeFinset` and
`s(B.verts ku, B.verts kv)`, and whenever `ku.1 % 2 = 1 ∨ kv.1 % 2 = 1`, the wrap-around edge
`es = B.edge ⟨B.len - 1, _⟩` satisfies `y₁ es ≤ (1 : ℝ) / 2`. -/
private lemma chord_perturb_f2m {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    (hy : IsF2M y) (hHalfFrac : ∀ e ∈ fracEdges y, y e = (1 : ℝ) / 2)
    (B : SimpleCycle N) (hB_sub : B.cEdgeFinset ⊆ fracEdges y) (hB_odd : B.len % 2 = 1)
    (ku kv : Fin B.len) (huv_lt : ku.1 < kv.1)
    (he₀ : s(B.verts ku, B.verts kv) ∈ oneEdges y) :
    ∃ y₁ : Sym2 (Fin N) → ℝ,
      IsF2M y₁ ∧
      suppEdges y₁ ⊆ suppEdges y ∧
      (fracEdges y₁).card < (fracEdges y).card ∧
      (∀ e, e ∉ B.cEdgeFinset → e ≠ s(B.verts ku, B.verts kv) → y₁ e = y e) ∧
      ((ku.1 % 2 = 1 ∨ kv.1 % 2 = 1) →
        y₁ (B.edge ⟨B.len - 1, by have := B.len_ge_three; omega⟩) ≤ (1 : ℝ) / 2) := by
  classical
  rcases mem_filter.mp he₀ with ⟨he₀_edge, hy_e₀⟩
  have huv_ne : B.verts ku ≠ B.verts kv := mem_edgeFinset_iff.mp he₀_edge
  have he₀_not_frac : s(B.verts ku, B.verts kv) ∉ fracEdges y := by
    intro hf; have := (mem_fracEdges_iff.mp hf).2.2; linarith
  let C₁ := B.rot ku
  let d : ℕ := kv.1 - ku.1
  have hd_pos : 0 < d := by omega
  have hd_lt : d < B.len := by have := kv.2; omega
  let j : Fin C₁.len := ⟨d, hd_lt⟩
  have hC₁_sub : C₁.cEdgeFinset ⊆ fracEdges y := by
    rw [B.rot_cEdgeFinset ku]; exact hB_sub
  have hu_C₁0 : C₁.verts ⟨0, by have := C₁.len_ge_three; omega⟩ = B.verts ku := by
    dsimp [C₁, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt ku.2]
  have hv_C₁j : C₁.verts j = B.verts kv := by
    dsimp [C₁, SimpleCycle.rot, j, d]
    congr 1; ext; dsimp
    rw [show ku.1 + (kv.1 - ku.1) = kv.1 by omega, Nat.mod_eq_of_lt kv.2]
  have hC₁_len : C₁.len = B.len := rfl
  have hj_ne1 : d ≠ 1 := by
    intro hd1
    have hEdge0 : C₁.edge ⟨0, by omega⟩ = s(B.verts ku, B.verts kv) := by
      dsimp [SimpleCycle.edge, SimpleCycle.next]
      have hn : (⟨(0 + 1) % C₁.len, Nat.mod_lt _ (by omega)⟩ : Fin C₁.len) = j := by
        ext; dsimp [j]
        rw [Nat.mod_eq_of_lt (by have := B.len_ge_three; omega), hd1]
      rw [hu_C₁0, hn, hv_C₁j]
    exact he₀_not_frac (hEdge0 ▸ hC₁_sub (mem_image.mpr ⟨_, mem_univ _, rfl⟩))
  have hj_ne_last : d ≠ B.len - 1 := by
    intro hdl
    let last_idx : Fin C₁.len := ⟨C₁.len - 1, by omega⟩
    have hjl_fin : j = last_idx := by ext; dsimp [j, last_idx]; omega
    have hEdgeL : C₁.edge last_idx = s(B.verts ku, B.verts kv) := by
      have hn : C₁.next last_idx = ⟨0, by omega⟩ := by
        ext; dsimp [SimpleCycle.next, last_idx]
        rw [Nat.sub_add_cancel (by have := B.len_ge_three; omega), Nat.mod_self]
      dsimp [SimpleCycle.edge]
      rw [hn, hu_C₁0, ← hjl_fin, hv_C₁j, Sym2.eq_swap]
    exact he₀_not_frac (hEdgeL ▸ hC₁_sub (mem_image.mpr ⟨_, mem_univ _, rfl⟩))
  let es_B : Sym2 (Fin N) := B.edge ⟨B.len - 1, by have := B.len_ge_three; omega⟩
  have hex_rot :
      ∃ (C₂ : SimpleCycle N) (m : ℕ) (hm_lt : m < C₂.len),
        C₂.len = B.len ∧
        C₂.cEdgeFinset = B.cEdgeFinset ∧
        3 ≤ m ∧ m ≤ C₂.len - 2 ∧ m % 2 = 1 ∧
        s(C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩,
          C₂.verts ⟨m, hm_lt⟩) = s(B.verts ku, B.verts kv) ∧
        ((ku.1 % 2 = 1 ∨ kv.1 % 2 = 1) → arcDelta C₂ m es_B ≤ 0) := by
    by_cases hd_odd : d % 2 = 1
    · have hm3 : 3 ≤ d := by omega
      have hm_hi : d ≤ C₁.len - 2 := by change d ≤ B.len - 2; omega
      refine ⟨C₁, d, hd_lt, rfl, B.rot_cEdgeFinset ku, hm3, hm_hi, hd_odd, ?_, ?_⟩
      · change s(C₁.verts ⟨0, _⟩, C₁.verts j) = _
        rw [hu_C₁0, hv_C₁j]
      · intro _
        let k_es : Fin C₁.len := ⟨B.len - 1 - ku.1, by have := ku.2; omega⟩
        have hEdgeEq : C₁.edge k_es = es_B := by
          rw [B.rot_edge_eq ku k_es]
          dsimp [es_B, k_es]
          congr 1; ext; dsimp
          rw [show ku.1 + (B.len - 1 - ku.1) = B.len - 1 by have := ku.2; omega,
            Nat.mod_eq_of_lt (by have := B.len_ge_three; omega)]
        rw [← hEdgeEq, arcDelta_apply_edge C₁ (le_of_lt hd_lt) k_es]
        have hnot_lt : ¬(k_es.1 < d) := by
          dsimp [k_es, d]; have := kv.2; omega
        simp [hnot_lt]
    · let C₂ := B.rot kv
      let m := B.len - d
      have hm_lt₂ : m < C₂.len := by change B.len - d < B.len; omega
      have hm_odd : m % 2 = 1 := by omega
      have hm3 : 3 ≤ m := by dsimp [m]; omega
      have hm_hi : m ≤ C₂.len - 2 := by change B.len - d ≤ B.len - 2; omega
      refine ⟨C₂, m, hm_lt₂, rfl, B.rot_cEdgeFinset kv, hm3, hm_hi, hm_odd, ?_, ?_⟩
      · have h2_0 : C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩ = B.verts kv := by
          dsimp [C₂, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt kv.2]
        have h2_m : C₂.verts ⟨m, hm_lt₂⟩ = B.verts ku := by
          dsimp [C₂, SimpleCycle.rot, m, d]
          congr 1; ext; dsimp
          have hadd : kv.1 + (B.len - (kv.1 - ku.1)) = ku.1 + B.len := by
            have := kv.2; omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt ku.2]
        rw [h2_0, h2_m, Sym2.eq_swap]
      · intro hodd_uv
        have hkv_odd : kv.1 % 2 = 1 := by
          dsimp [d] at hd_odd; omega
        have hku_odd : ku.1 % 2 = 1 := by
          dsimp [d] at hd_odd; omega
        let k_es : Fin C₂.len := ⟨B.len - 1 - kv.1, by have := kv.2; omega⟩
        have hEdgeEq : C₂.edge k_es = es_B := by
          rw [B.rot_edge_eq kv k_es]
          dsimp [es_B, k_es]
          congr 1; ext; dsimp
          rw [show kv.1 + (B.len - 1 - kv.1) = B.len - 1 by have := kv.2; omega,
            Nat.mod_eq_of_lt (by have := B.len_ge_three; omega)]
        rw [← hEdgeEq, arcDelta_apply_edge C₂ (le_of_lt hm_lt₂) k_es]
        have hk_lt_m : k_es.1 < m := by
          dsimp [k_es, m, d]; have := kv.2; omega
        have hk_odd : k_es.1 % 2 = 1 := by
          dsimp [k_es]; have := kv.2; omega
        obtain ⟨q, hq⟩ : ∃ q, k_es.1 = 2 * q + 1 := ⟨k_es.1 / 2, by omega⟩
        rw [hq]
        have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        rw [hp]
        split_ifs <;> norm_num
  obtain ⟨C₂, m, hm_lt, _, hEdges₂, hm3, _, hm_odd, he₀_eq, hes_le⟩ := hex_rot
  have hC₂_sub : C₂.cEdgeFinset ⊆ fracEdges y := hEdges₂ ▸ hB_sub
  let a := C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩
  let b := C₂.verts ⟨m, hm_lt⟩
  have hab_eq : s(a, b) = s(B.verts ku, B.verts kv) := he₀_eq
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
          · simp only [hkm, ↓reduceIte]; norm_num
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
        rw [h1, Finset.mul_sum]; ring
      rw [hlin, hy.2.2 w, cutSum_arcDelta C₂ hm_odd w, cutSum_indEdge hab_ne w]
      have hm_mod : (⟨m % C₂.len, Nat.mod_lt _ (by have := C₂.len_ge_three; omega)⟩ : Fin C₂.len) =
          ⟨m, hm_lt⟩ := by
        ext; exact Nat.mod_eq_of_lt hm_lt
      rw [hm_mod]; dsimp [a, b]; ring
  have hOutEq : ∀ e, e ∉ B.cEdgeFinset → e ≠ s(B.verts ku, B.verts kv) → y₁ e = y e := by
    intro e heNotB heNe
    have heNotC₂ : e ∉ C₂.cEdgeFinset := hEdges₂ ▸ heNotB
    have heNeAb : e ≠ s(a, b) := hab_eq.symm ▸ heNe
    dsimp [y₁, Δ, indEdge]
    rw [arcDelta_apply_notMem C₂ m heNotC₂]
    simp [heNeAb]
  have hSupp₁ : suppEdges y₁ ⊆ suppEdges y := by
    intro e he₁
    rcases mem_filter.mp he₁ with ⟨heEdge, hy₁_pos⟩
    refine mem_filter.mpr ⟨heEdge, ?_⟩
    by_contra hy_le0
    have hy0 : y e = 0 := le_antisymm (not_lt.mp hy_le0) (hy.2.1 e).1
    have hnot_uv : e ≠ s(B.verts ku, B.verts kv) := fun h => by rw [h, hy_e₀] at hy0; norm_num at hy0
    have hnot_B : e ∉ B.cEdgeFinset := fun h => by have := hHalfFrac e (hB_sub h); linarith
    rw [hOutEq e hnot_B hnot_uv, hy0] at hy₁_pos
    linarith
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
        have hnotB : e ∉ B.cEdgeFinset := fun h => hnotFy (hB_sub h)
        rw [hOutEq e hnotB (hab_eq ▸ he_ab)] at hgt0 hlt1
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
  refine ⟨y₁, hy₁_f2m, hSupp₁, hcard_lt, hOutEq, ?_⟩
  intro hodd_uv
  change y₁ es_B ≤ (1 : ℝ) / 2
  have hes_inB : es_B ∈ B.cEdgeFinset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hy_es : y es_B = (1 : ℝ) / 2 := hHalfFrac es_B (hB_sub hes_inB)
  have hes_ne_ab : es_B ≠ s(a, b) := fun h =>
    he₀_not_frac (hab_eq ▸ h ▸ hB_sub hes_inB)
  dsimp [y₁, Δ, indEdge]
  rw [hy_es]
  simp only [hes_ne_ab, ↓reduceIte, mul_zero, sub_zero]
  linarith [hes_le hodd_uv]

/-- Core cross-edge perturbation between two disjoint odd `1/2`-cycles `B₁` and `B₂` at
`s(B₁.verts ku, B₂.verts kv) ∈ oneEdges y`: constructs an `IsF2M y₁` with `suppEdges y₁ ⊆ suppEdges y`
and `(fracEdges y₁).card < (fracEdges y).card`, untouched outside `B₁.cEdgeFinset ∪ B₂.cEdgeFinset`
and `s(B₁.verts ku, B₂.verts kv)`, and decreasing `B₁.edge ⟨B₁.len - 1, _⟩` to `0` whenever
`ku.1 % 2 = 1`. -/
private lemma cross_perturb_f2m {N : ℕ} {y : Sym2 (Fin N) → ℝ}
    (hy : IsF2M y) (hHalfFrac : ∀ e ∈ fracEdges y, y e = (1 : ℝ) / 2)
    (B₁ B₂ : SimpleCycle N)
    (hB₁_sub : B₁.cEdgeFinset ⊆ fracEdges y) (hB₂_sub : B₂.cEdgeFinset ⊆ fracEdges y)
    (hB₁_odd : B₁.len % 2 = 1) (hB₂_odd : B₂.len % 2 = 1)
    (hDisjUV : Disjoint B₁.vertFinset B₂.vertFinset)
    (ku : Fin B₁.len) (kv : Fin B₂.len)
    (he₀ : s(B₁.verts ku, B₂.verts kv) ∈ oneEdges y) :
    ∃ y₁ : Sym2 (Fin N) → ℝ,
      IsF2M y₁ ∧
      suppEdges y₁ ⊆ suppEdges y ∧
      (fracEdges y₁).card < (fracEdges y).card ∧
      (∀ e, e ∉ B₁.cEdgeFinset → e ∉ B₂.cEdgeFinset →
        e ≠ s(B₁.verts ku, B₂.verts kv) → y₁ e = y e) ∧
      (ku.1 % 2 = 1 →
        y₁ (B₁.edge ⟨B₁.len - 1, by have := B₁.len_ge_three; omega⟩) ≤ (1 : ℝ) / 2) := by
  classical
  rcases mem_filter.mp he₀ with ⟨he₀_edge, hy_e₀⟩
  have huv_ne : B₁.verts ku ≠ B₂.verts kv := mem_edgeFinset_iff.mp he₀_edge
  have he₀_not_frac : s(B₁.verts ku, B₂.verts kv) ∉ fracEdges y := by
    intro hf; have := (mem_fracEdges_iff.mp hf).2.2; linarith
  let C₁ := B₁.rot ku
  let C₂ := B₂.rot kv
  have hC₁_sub : C₁.cEdgeFinset ⊆ fracEdges y := by
    rw [B₁.rot_cEdgeFinset ku]; exact hB₁_sub
  have hC₂_sub : C₂.cEdgeFinset ⊆ fracEdges y := by
    rw [B₂.rot_cEdgeFinset kv]; exact hB₂_sub
  have hDisjEdges : Disjoint C₁.cEdgeFinset C₂.cEdgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_image.mp he₁ with ⟨k₁, _, rfl⟩
    rcases mem_image.mp he₂ with ⟨k₂, _, hEq⟩
    have hv_in₁ : C₁.verts k₁ ∈ B₁.vertFinset := by
      rw [← B₁.rot_vertFinset ku]; exact mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩
    have hv_in₂ : C₁.verts k₁ ∈ B₂.vertFinset := by
      rw [← B₂.rot_vertFinset kv]
      dsimp [SimpleCycle.edge] at hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [← h1]; exact mem_image.mpr ⟨k₂, mem_univ k₂, rfl⟩
      · rw [← h2]; exact mem_image.mpr ⟨C₂.next k₂, mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp hDisjUV hv_in₁ hv_in₂
  have hu_C₁0 : C₁.verts ⟨0, by have := C₁.len_ge_three; omega⟩ = B₁.verts ku := by
    dsimp [C₁, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt ku.2]
  have hv_C₂0 : C₂.verts ⟨0, by have := C₂.len_ge_three; omega⟩ = B₂.verts kv := by
    dsimp [C₂, SimpleCycle.rot]; congr 1; ext; simp [Nat.mod_eq_of_lt kv.2]
  let e₀ := s(B₁.verts ku, B₂.verts kv)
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
        rw [h1]; ring
      have hC₁_odd : C₁.len % 2 = 1 := hB₁_odd
      have hC₂_odd : C₂.len % 2 = 1 := hB₂_odd
      rw [hlin, hy.2.2 w, cutSum_arcDelta C₁ hC₁_odd w, cutSum_arcDelta C₂ hC₂_odd w,
        cutSum_indEdge huv_ne w]
      have hm₁ : (⟨C₁.len % C₁.len, Nat.mod_lt _ (by have := C₁.len_ge_three; omega)⟩ : Fin C₁.len) =
          ⟨0, by have := C₁.len_ge_three; omega⟩ := by ext; simp [Nat.mod_self]
      have hm₂ : (⟨C₂.len % C₂.len, Nat.mod_lt _ (by have := C₂.len_ge_three; omega)⟩ : Fin C₂.len) =
          ⟨0, by have := C₂.len_ge_three; omega⟩ := by ext; simp [Nat.mod_self]
      rw [hm₁, hm₂, hu_C₁0, hv_C₂0]; ring
  have hOutEq : ∀ e, e ∉ B₁.cEdgeFinset → e ∉ B₂.cEdgeFinset → e ≠ e₀ → y₁ e = y e := by
    intro e h1 h2 h0
    have hc1 : e ∉ C₁.cEdgeFinset := B₁.rot_cEdgeFinset ku ▸ h1
    have hc2 : e ∉ C₂.cEdgeFinset := B₂.rot_cEdgeFinset kv ▸ h2
    dsimp [y₁, Δ, indEdge]
    rw [arcDelta_apply_notMem C₁ _ hc1, arcDelta_apply_notMem C₂ _ hc2]
    simp [h0]
  have hSupp₁ : suppEdges y₁ ⊆ suppEdges y := by
    intro e he₁
    rcases mem_filter.mp he₁ with ⟨heEdge, hy₁_pos⟩
    refine mem_filter.mpr ⟨heEdge, ?_⟩
    by_contra hy_le0
    have hy0 : y e = 0 := le_antisymm (not_lt.mp hy_le0) (hy.2.1 e).1
    have hnot₀ : e ≠ e₀ := fun h => by rw [h, hy_e₀] at hy0; norm_num at hy0
    have hnot₁ : e ∉ B₁.cEdgeFinset := fun h => by have := hHalfFrac e (hB₁_sub h); linarith
    have hnot₂ : e ∉ B₂.cEdgeFinset := fun h => by have := hHalfFrac e (hB₂_sub h); linarith
    rw [hOutEq e hnot₁ hnot₂ hnot₀, hy0] at hy₁_pos
    linarith
  let i0 : Fin C₁.len := ⟨0, by have := C₁.len_ge_three; omega⟩
  have he0_notF₁ : C₁.edge i0 ∉ fracEdges y₁ := by
    intro hf
    obtain ⟨_, _, hlt1⟩ := mem_fracEdges_iff.mp hf
    have heC₁ : C₁.edge i0 ∈ C₁.cEdgeFinset := mem_image.mpr ⟨i0, mem_univ i0, rfl⟩
    have hnot₂ : C₁.edge i0 ∉ C₂.cEdgeFinset := Finset.disjoint_left.mp hDisjEdges heC₁
    have hne₀ : C₁.edge i0 ≠ e₀ := by
      intro h; have : e₀ ∈ fracEdges y := h ▸ hC₁_sub heC₁; exact he₀_not_frac this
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
      have hnot₁ : e ∉ B₁.cEdgeFinset := fun h => hnotFy (hB₁_sub h)
      have hnot₂ : e ∉ B₂.cEdgeFinset := fun h => hnotFy (hB₂_sub h)
      by_cases he_eq : e = e₀
      · subst he_eq
        have hc1 : e₀ ∉ C₁.cEdgeFinset := B₁.rot_cEdgeFinset ku ▸ hnot₁
        have hc2 : e₀ ∉ C₂.cEdgeFinset := B₂.rot_cEdgeFinset kv ▸ hnot₂
        dsimp [y₁, Δ, indEdge] at hgt0
        rw [hy_e₀, arcDelta_apply_notMem C₁ _ hc1, arcDelta_apply_notMem C₂ _ hc2] at hgt0
        simp at hgt0
      · rw [hOutEq e hnot₁ hnot₂ he_eq] at hgt0 hlt1
        exact hnotFy (mem_fracEdges_iff.mpr ⟨heEdge, hgt0, hlt1⟩)
    exact mem_erase.mpr ⟨fun h => he0_notF₁ (h ▸ heF₁), heFy⟩
  have hcard_lt : (fracEdges y₁).card < (fracEdges y).card :=
    lt_of_le_of_lt (Finset.card_le_card hSubErase)
      (Finset.card_erase_lt_of_mem (hC₁_sub (mem_image.mpr ⟨i0, mem_univ i0, rfl⟩)))
  refine ⟨y₁, hy₁_f2m, hSupp₁, hcard_lt, hOutEq, ?_⟩
  intro hku_odd
  have hC₁_len : C₁.len = B₁.len := rfl
  let es₁ := B₁.edge ⟨B₁.len - 1, by have := B₁.len_ge_three; omega⟩
  change y₁ es₁ ≤ (1 : ℝ) / 2
  have hes₁_B₁ : es₁ ∈ B₁.cEdgeFinset := mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hes₁_C₁ : es₁ ∈ C₁.cEdgeFinset := (B₁.rot_cEdgeFinset ku).symm ▸ hes₁_B₁
  have hnot₂ : es₁ ∉ C₂.cEdgeFinset := Finset.disjoint_left.mp hDisjEdges hes₁_C₁
  have hne₀ : es₁ ≠ e₀ := by
    intro h; have : e₀ ∈ fracEdges y := h ▸ hB₁_sub hes₁_B₁; exact he₀_not_frac this
  let k_es : Fin C₁.len := ⟨B₁.len - 1 - ku.1, by have := ku.2; omega⟩
  have hEdgeEq : C₁.edge k_es = es₁ := by
    rw [B₁.rot_edge_eq ku k_es]
    dsimp [es₁, k_es]
    congr 1; ext; dsimp
    rw [show ku.1 + (B₁.len - 1 - ku.1) = B₁.len - 1 by have := ku.2; omega,
      Nat.mod_eq_of_lt (by have := B₁.len_ge_three; omega)]
  dsimp [y₁, Δ, indEdge]
  rw [hHalfFrac es₁ (hB₁_sub hes₁_B₁), arcDelta_apply_notMem C₂ _ hnot₂]
  simp only [hne₀, ↓reduceIte, add_zero, sub_zero]
  rw [← hEdgeEq, arcDelta_apply_edge C₁ le_rfl k_es]
  simp only [k_es.2, ↓reduceIte]
  have hk_odd : k_es.1 % 2 = 1 := by dsimp [k_es]; have := ku.2; omega
  obtain ⟨q, hq⟩ : ∃ q, k_es.1 = 2 * q + 1 := ⟨k_es.1 / 2, by omega⟩
  rw [hq]
  have hp : (-1 : ℝ) ^ (2 * q + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hp]; norm_num

private lemma pairwise_disjoint_of_mem_oddCycles {N : ℕ} {oddCycles : List (SimpleCycle N)}
    (hPw : oddCycles.Pairwise (fun A B => Disjoint A.vertFinset B.vertFinset)) :
    ∀ A ∈ oddCycles, ∀ B ∈ oddCycles, A ≠ B → Disjoint A.vertFinset B.vertFinset := by
  induction oddCycles with
  | nil => intro A hA; simp at hA
  | cons X tl ih =>
    rcases List.pairwise_cons.mp hPw with ⟨hX, htl⟩
    intro A hA B hB hne
    rcases List.mem_cons.mp hA with rfl | hAtl
    · rcases List.mem_cons.mp hB with rfl | hBtl
      · exact absurd rfl hne
      · exact hX B hBtl
    · rcases List.mem_cons.mp hB with rfl | hBtl
      · exact (hX A hAtl).symm
      · exact ih htl A hAtl B hBtl hne

/-- Unconditional single-edge `1`-path elimination when all support edges have cost `1` (Case A). -/
private theorem eliminate_all_singleEdge_onePaths {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    (hc : IsOneTwoMetric c) :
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
      obtain ⟨Cu, hCu, huC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI u).mp hu
      obtain ⟨Cv, hCv, hvC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI v).mp hv
      rcases hHI with ⟨hy, hOddAll, hPw, hSubFrac, _, hHalfFrac⟩
      have hne_uv : u ≠ v := mem_edgeFinset_iff.mp (mem_filter.mp he₀).1
      have hex_y₁ :
          ∃ y₁ : Sym2 (Fin N) → ℝ,
            IsF2M y₁ ∧ suppEdges y₁ ⊆ suppEdges y ∧ (fracEdges y₁).card < (fracEdges y).card := by
        by_cases hEqC : Cu = Cv
        · subst hEqC
          rcases mem_image.mp huC with ⟨iu, _, rfl⟩
          rcases mem_image.mp hvC with ⟨iv, _, rfl⟩
          have hne_idx : iu.1 ≠ iv.1 := fun h => hne_uv (congrArg Cu.verts (Fin.ext h))
          rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
          · obtain ⟨y₁, hy₁, hS₁, hlt₁, _, _⟩ :=
              chord_perturb_f2m hy hHalfFrac Cu (hSubFrac Cu hCu) (hOddAll Cu hCu) iu iv hlt he₀
            exact ⟨y₁, hy₁, hS₁, hlt₁⟩
          · rw [Sym2.eq_swap] at he₀
            obtain ⟨y₁, hy₁, hS₁, hlt₁, _, _⟩ :=
              chord_perturb_f2m hy hHalfFrac Cu (hSubFrac Cu hCu) (hOddAll Cu hCu) iv iu hgt he₀
            exact ⟨y₁, hy₁, hS₁, hlt₁⟩
        · rcases mem_image.mp huC with ⟨iu, _, rfl⟩
          rcases mem_image.mp hvC with ⟨iv, _, rfl⟩
          have hDisj := pairwise_disjoint_of_mem_oddCycles hPw Cu hCu Cv hCv hEqC
          obtain ⟨y₁, hy₁, hS₁, hlt₁, _, _⟩ :=
            cross_perturb_f2m hy hHalfFrac Cu Cv (hSubFrac Cu hCu) (hSubFrac Cv hCv)
              (hOddAll Cu hCu) (hOddAll Cv hCv) hDisj iu iv he₀
          exact ⟨y₁, hy₁, hS₁, hlt₁⟩
      obtain ⟨y₁, hy₁, hSupp₁, hcard_lt⟩ := hex_y₁
      obtain ⟨y₂, cyc₂, hHI₂, hSupp₂, _, hcard₂⟩ :=
        exists_halfIntegral_f2m_sub_supp_cost hc hy₁ hSupp₁
      cases k with
      | zero => omega
      | succ k' =>
        obtain ⟨y', cyc', hHI', hSupp', hClean⟩ :=
          eliminate_all_singleEdge_onePaths hc k' (by omega) hHI₂
        exact ⟨y', cyc', hHI', Subset.trans hSupp' hSupp₂, hClean⟩
    · push Not at hbad
      exact ⟨y, oddCycles, hHI, Subset.refl _, hbad⟩

/-- Cost-preserving single-edge `1`-path canonicalization when `suppEdges y` contains at most one
cost-`2` edge `es` (`lpCost c y ≤ N + 1 / 2`). -/
private theorem canonicalize_costPreserving_aux {N : ℕ} {c : Sym2 (Fin N) → ℝ}
    (hc : IsOneTwoMetric c) (es : Sym2 (Fin N)) (hces : c es = 2) :
    ∀ (k : ℕ) {y : Sym2 (Fin N) → ℝ} {oddCycles : List (SimpleCycle N)},
      (fracEdges y).card ≤ k →
      IsHalfIntegralF2M y oddCycles →
      (∀ e ∈ suppEdges y, e ≠ es → c e = 1) →
      lpCost c y ≤ (N : ℝ) + (1 : ℝ) / 2 →
      ∃ (y' : Sym2 (Fin N) → ℝ) (oddCycles' : List (SimpleCycle N)),
        IsHalfIntegralF2M y' oddCycles' ∧
        suppEdges y' ⊆ suppEdges y ∧
        ((∀ e ∈ suppEdges y', c e = 1) ∧
          (∀ u ∈ fracVerts y', ∀ v ∈ fracVerts y', s(u, v) ∉ oneEdges y') ∨
         ∃ (A : SimpleCycle N) (i_es : Fin A.len),
          A ∈ oddCycles' ∧
          A.edge i_es = es ∧
          (∀ e ∈ suppEdges y', e ≠ es → c e = 1) ∧
          (∀ u ∈ fracVerts y', ∀ v ∈ fracVerts y', s(u, v) ∈ oneEdges y' →
            let B := A.rot (A.next i_es)
            u ∉ B.oddVerts ∧ v ∉ B.oddVerts ∧ (u ∈ B.evenVerts ∨ v ∈ B.evenVerts)))
  | k, y, oddCycles, hk, hHI, hOther1, hCostLe => by
    classical
    have hCostEq := lpCost_eq_add_costTwoSum_of_isF2M hc hHI.1
    by_cases hes_supp : es ∈ suppEdges y
    · -- Since es ∈ suppEdges y, y es > 0 and y es ≤ costTwoSum c y ≤ 1 / 2, so es ∈ fracEdges y!
      have hes_edge : es ∈ edgeFinset N := (mem_filter.mp hes_supp).1
      have hy_es_pos : 0 < y es := (mem_filter.mp hes_supp).2
      have hes_two : es ∈ costTwoEdges c := mem_filter.mpr ⟨hes_edge, hces⟩
      have hy_es_le_twoSum : y es ≤ costTwoSum c y :=
        Finset.single_le_sum (fun e _ => (hHI.1.2.1 e).1) hes_two
      have hy_es_le_half : y es ≤ (1 : ℝ) / 2 := by linarith
      have hes_frac : es ∈ fracEdges y := by
        by_contra hnotF
        rcases eq_zero_or_one_of_not_mem_fracEdges hHI.1 hes_edge hnotF with h0 | h1 <;> linarith
      obtain ⟨A, hA_in, hes_A⟩ := hHI.2.2.2.2.1 es hes_frac
      rcases mem_image.mp hes_A with ⟨i_es, _, hi_es_eq⟩
      let B := A.rot (A.next i_es)
      have hB_sub : B.cEdgeFinset ⊆ fracEdges y := by
        rw [A.rot_cEdgeFinset]; exact hHI.2.2.2.1 A hA_in
      have hB_odd : B.len % 2 = 1 := hHI.2.1 A hA_in
      have hB_vert : B.vertFinset = A.vertFinset := A.rot_vertFinset _
      have hB_len : B.len = A.len := rfl
      have hB_last : B.edge ⟨B.len - 1, by have := A.len_ge_three; omega⟩ = es := by
        have hlt_rot : B.len - 1 < (A.rot (A.next i_es)).len := by
          change B.len - 1 < A.len; have := A.len_ge_three; omega
        rw [A.rot_edge_eq (A.next i_es) ⟨B.len - 1, hlt_rot⟩]
        rw [← hi_es_eq]
        congr 1; ext; dsimp [SimpleCycle.next]
        have hlen := A.len_ge_three
        have hi := i_es.2
        rw [hB_len]
        have h1 : ((i_es.1 + 1) % A.len + (A.len - 1)) % A.len =
            (i_es.1 + 1 + (A.len - 1)) % A.len := by
          rw [Nat.add_mod ((i_es.1 + 1) % A.len), Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i_es.1 + 1 + (A.len - 1) = i_es.1 + A.len by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      -- Check if there is a cost-nonincreasing single-edge 1-path to eliminate!
      by_cases hviol :
          ∃ u ∈ fracVerts y, ∃ v ∈ fracVerts y,
            s(u, v) ∈ oneEdges y ∧
            ¬(u ∉ B.oddVerts ∧ v ∉ B.oddVerts ∧ (u ∈ B.evenVerts ∨ v ∈ B.evenVerts))
      · rcases hviol with ⟨u, hu, v, hv, he₀, hnotCond⟩
        have hne_uv : u ≠ v := mem_edgeFinset_iff.mp (mem_filter.mp he₀).1
        -- Construct y₁ with y₁ es ≤ 1 / 2!
        have hex_y₁ :
            ∃ y₁ : Sym2 (Fin N) → ℝ,
              IsF2M y₁ ∧ suppEdges y₁ ⊆ suppEdges y ∧
              (fracEdges y₁).card < (fracEdges y).card ∧ y₁ es ≤ (1 : ℝ) / 2 := by
          -- Helper: disjointness of B from any C ∈ oddCycles with C ≠ A
          have hDisjB : ∀ C ∈ oddCycles, C ≠ A → Disjoint B.vertFinset C.vertFinset := by
            intro C hC hCA
            rw [hB_vert]
            exact (pairwise_disjoint_of_mem_oddCycles hHI.2.2.1 C hC A hA_in hCA).symm
          by_cases huB : u ∈ B.vertFinset
          · by_cases hvB : v ∈ B.vertFinset
            · -- Both u, v ∈ B.vertFinset! Since B.vertFinset = evenVerts ∪ oddVerts, ¬(...) forces
              -- u ∈ B.oddVerts ∨ v ∈ B.oddVerts!
              have hOddUV : u ∈ B.oddVerts ∨ v ∈ B.oddVerts := by
                by_contra hno
                push Not at hno
                have huE : u ∈ B.evenVerts := by
                  rcases mem_union.mp (B.evenVerts_union_oddVerts ▸ huB) with h1 | h2
                  · exact h1
                  · exact absurd h2 hno.1
                exact hnotCond ⟨hno.1, hno.2, Or.inl huE⟩
              obtain ⟨ku, hku_eq⟩ : ∃ ku : Fin B.len, B.verts ku = u := by
                rcases mem_image.mp huB with ⟨k, _, hk⟩; exact ⟨k, hk⟩
              obtain ⟨kv, hkv_eq⟩ : ∃ kv : Fin B.len, B.verts kv = v := by
                rcases mem_image.mp hvB with ⟨k, _, hk⟩; exact ⟨k, hk⟩
              have hku_odd_iff : u ∈ B.oddVerts ↔ ku.1 % 2 = 1 := by
                rw [B.mem_oddVerts_iff]
                exact ⟨fun ⟨k, hk, hEq⟩ => by rw [← B.inj (hEq.trans hku_eq.symm)]; exact hk,
                  fun hk => ⟨ku, hk, hku_eq⟩⟩
              have hkv_odd_iff : v ∈ B.oddVerts ↔ kv.1 % 2 = 1 := by
                rw [B.mem_oddVerts_iff]
                exact ⟨fun ⟨k, hk, hEq⟩ => by rw [← B.inj (hEq.trans hkv_eq.symm)]; exact hk,
                  fun hk => ⟨kv, hk, hkv_eq⟩⟩
              have hIdxOdd : ku.1 % 2 = 1 ∨ kv.1 % 2 = 1 := by
                rcases hOddUV with h1 | h2
                · exact Or.inl (hku_odd_iff.mp h1)
                · exact Or.inr (hkv_odd_iff.mp h2)
              have hne_idx : ku.1 ≠ kv.1 := fun h =>
                hne_uv (hku_eq.symm.trans (congrArg B.verts (Fin.ext h) |>.trans hkv_eq))
              rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
              · rw [← hku_eq, ← hkv_eq] at he₀
                obtain ⟨y₁, hy₁, hS₁, hlt₁, _, hes₁⟩ :=
                  chord_perturb_f2m hHI.1 hHI.2.2.2.2.2 B hB_sub hB_odd ku kv hlt he₀
                rw [hB_last] at hes₁
                exact ⟨y₁, hy₁, hS₁, hlt₁, hes₁ hIdxOdd⟩
              · have he₀' : s(B.verts kv, B.verts ku) ∈ oneEdges y := by
                  rw [Sym2.eq_swap, hku_eq, hkv_eq]; exact he₀
                obtain ⟨y₁, hy₁, hS₁, hlt₁, _, hes₁⟩ :=
                  chord_perturb_f2m hHI.1 hHI.2.2.2.2.2 B hB_sub hB_odd kv ku hgt he₀'
                rw [hB_last] at hes₁
                exact ⟨y₁, hy₁, hS₁, hlt₁, hes₁ hIdxOdd.symm⟩
            · -- u ∈ B.vertFinset, v ∉ B.vertFinset => u MUST be in B.oddVerts!
              have huOdd : u ∈ B.oddVerts := by
                by_contra huNotOdd
                have hvNotOdd : v ∉ B.oddVerts := fun h =>
                  hvB (B.evenVerts_union_oddVerts ▸ mem_union_right _ h)
                have huEven : u ∈ B.evenVerts := by
                  rcases mem_union.mp (B.evenVerts_union_oddVerts ▸ huB) with h1 | h2
                  · exact h1
                  · exact absurd h2 huNotOdd
                exact hnotCond ⟨huNotOdd, hvNotOdd, Or.inl huEven⟩
              obtain ⟨ku, hku_odd, hku_eq⟩ := (B.mem_oddVerts_iff u).mp huOdd
              obtain ⟨Cv, hCv, hvC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI v).mp hv
              have hCv_ne_A : Cv ≠ A := fun hEq => hvB (hB_vert ▸ hEq ▸ hvC)
              rcases mem_image.mp hvC with ⟨kv, _, hkv_eq⟩
              rw [← hku_eq, ← hkv_eq] at he₀
              obtain ⟨y₁, hy₁, hS₁, hlt₁, _, hes₁⟩ :=
                cross_perturb_f2m hHI.1 hHI.2.2.2.2.2 B Cv hB_sub (hHI.2.2.2.1 Cv hCv)
                  hB_odd (hHI.2.1 Cv hCv) (hDisjB Cv hCv hCv_ne_A) ku kv he₀
              rw [hB_last] at hes₁
              exact ⟨y₁, hy₁, hS₁, hlt₁, hes₁ hku_odd⟩
          · by_cases hvB : v ∈ B.vertFinset
            · -- u ∉ B.vertFinset, v ∈ B.vertFinset => symmetric: v MUST be in B.oddVerts!
              have hvOdd : v ∈ B.oddVerts := by
                by_contra hvNotOdd
                have huNotOdd : u ∉ B.oddVerts := fun h =>
                  huB (B.evenVerts_union_oddVerts ▸ mem_union_right _ h)
                have hvEven : v ∈ B.evenVerts := by
                  rcases mem_union.mp (B.evenVerts_union_oddVerts ▸ hvB) with h1 | h2
                  · exact h1
                  · exact absurd h2 hvNotOdd
                exact hnotCond ⟨huNotOdd, hvNotOdd, Or.inr hvEven⟩
              obtain ⟨kv, hkv_odd, hkv_eq⟩ := (B.mem_oddVerts_iff v).mp hvOdd
              obtain ⟨Cu, hCu, huC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI u).mp hu
              have hCu_ne_A : Cu ≠ A := fun hEq => huB (hB_vert ▸ hEq ▸ huC)
              rcases mem_image.mp huC with ⟨ku, _, hku_eq⟩
              have he₀' : s(B.verts kv, Cu.verts ku) ∈ oneEdges y := by
                rw [Sym2.eq_swap, hku_eq, hkv_eq]; exact he₀
              obtain ⟨y₁, hy₁, hS₁, hlt₁, _, hes₁⟩ :=
                cross_perturb_f2m hHI.1 hHI.2.2.2.2.2 B Cu hB_sub (hHI.2.2.2.1 Cu hCu)
                  hB_odd (hHI.2.1 Cu hCu) (hDisjB Cu hCu hCu_ne_A) kv ku he₀'
              rw [hB_last] at hes₁
              exact ⟨y₁, hy₁, hS₁, hlt₁, hes₁ hkv_odd⟩
            · -- Neither u nor v lies in B.vertFinset (= A.vertFinset)!
              obtain ⟨Cu, hCu, huC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI u).mp hu
              obtain ⟨Cv, hCv, hvC⟩ := (mem_fracVerts_iff_exists_oddCycle hHI v).mp hv
              have hCu_ne_A : Cu ≠ A := fun hEq => huB (hB_vert ▸ hEq ▸ huC)
              have hCv_ne_A : Cv ≠ A := fun hEq => hvB (hB_vert ▸ hEq ▸ hvC)
              have hes_not_Cu : es ∉ Cu.cEdgeFinset := by
                intro hIn
                rcases mem_image.mp hIn with ⟨k₁, _, hEq₁⟩
                have hEqS : s(Cu.verts k₁, Cu.verts (Cu.next k₁)) =
                    s(A.verts i_es, A.verts (A.next i_es)) := hEq₁.trans hi_es_eq.symm
                have hDisjCA := pairwise_disjoint_of_mem_oddCycles hHI.2.2.1 Cu hCu A hA_in hCu_ne_A
                rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Finset.disjoint_left.mp hDisjCA
                    (mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩)
                    (h1 ▸ mem_image.mpr ⟨i_es, mem_univ i_es, rfl⟩)
                · exact Finset.disjoint_left.mp hDisjCA
                    (mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩)
                    (h1 ▸ mem_image.mpr ⟨A.next i_es, mem_univ _, rfl⟩)
              have hes_not_Cv : es ∉ Cv.cEdgeFinset := by
                intro hIn
                rcases mem_image.mp hIn with ⟨k₁, _, hEq₁⟩
                have hEqS : s(Cv.verts k₁, Cv.verts (Cv.next k₁)) =
                    s(A.verts i_es, A.verts (A.next i_es)) := hEq₁.trans hi_es_eq.symm
                have hDisjCA := pairwise_disjoint_of_mem_oddCycles hHI.2.2.1 Cv hCv A hA_in hCv_ne_A
                rcases Sym2.eq_iff.mp hEqS with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Finset.disjoint_left.mp hDisjCA
                    (mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩)
                    (h1 ▸ mem_image.mpr ⟨i_es, mem_univ i_es, rfl⟩)
                · exact Finset.disjoint_left.mp hDisjCA
                    (mem_image.mpr ⟨k₁, mem_univ k₁, rfl⟩)
                    (h1 ▸ mem_image.mpr ⟨A.next i_es, mem_univ _, rfl⟩)
              have hes_ne_uv : es ≠ s(u, v) := by
                intro hEq
                have h1 : y s(u, v) = 1 := (mem_filter.mp he₀).2
                have h2 : y es = (1 : ℝ) / 2 := hHI.2.2.2.2.2 es hes_frac
                rw [hEq] at h2; linarith
              by_cases hEqC : Cu = Cv
              · subst hEqC
                rcases mem_image.mp huC with ⟨iu, _, rfl⟩
                rcases mem_image.mp hvC with ⟨iv, _, rfl⟩
                have hne_idx : iu.1 ≠ iv.1 := fun h => hne_uv (congrArg Cu.verts (Fin.ext h))
                rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
                · obtain ⟨y₁, hy₁, hS₁, hlt₁, hOut, _⟩ :=
                    chord_perturb_f2m hHI.1 hHI.2.2.2.2.2 Cu (hHI.2.2.2.1 Cu hCu)
                      (hHI.2.1 Cu hCu) iu iv hlt he₀
                  have hy₁_es : y₁ es = (1 : ℝ) / 2 :=
                    (hOut es hes_not_Cu hes_ne_uv).trans (hHI.2.2.2.2.2 es hes_frac)
                  exact ⟨y₁, hy₁, hS₁, hlt₁, by linarith⟩
                · have he₀' : s(Cu.verts iv, Cu.verts iu) ∈ oneEdges y := by
                    rw [Sym2.eq_swap]; exact he₀
                  have hes_ne_vu : es ≠ s(Cu.verts iv, Cu.verts iu) := by
                    rw [Sym2.eq_swap]; exact hes_ne_uv
                  obtain ⟨y₁, hy₁, hS₁, hlt₁, hOut, _⟩ :=
                    chord_perturb_f2m hHI.1 hHI.2.2.2.2.2 Cu (hHI.2.2.2.1 Cu hCu)
                      (hHI.2.1 Cu hCu) iv iu hgt he₀'
                  have hy₁_es : y₁ es = (1 : ℝ) / 2 :=
                    (hOut es hes_not_Cu hes_ne_vu).trans (hHI.2.2.2.2.2 es hes_frac)
                  exact ⟨y₁, hy₁, hS₁, hlt₁, by linarith⟩
              · rcases mem_image.mp huC with ⟨iu, _, rfl⟩
                rcases mem_image.mp hvC with ⟨iv, _, rfl⟩
                have hDisjUV := pairwise_disjoint_of_mem_oddCycles hHI.2.2.1 Cu hCu Cv hCv hEqC
                obtain ⟨y₁, hy₁, hS₁, hlt₁, hOut, _⟩ :=
                  cross_perturb_f2m hHI.1 hHI.2.2.2.2.2 Cu Cv
                    (hHI.2.2.2.1 Cu hCu) (hHI.2.2.2.1 Cv hCv)
                    (hHI.2.1 Cu hCu) (hHI.2.1 Cv hCv) hDisjUV iu iv he₀
                have hy₁_es : y₁ es = (1 : ℝ) / 2 :=
                  (hOut es hes_not_Cu hes_not_Cv hes_ne_uv).trans (hHI.2.2.2.2.2 es hes_frac)
                exact ⟨y₁, hy₁, hS₁, hlt₁, by linarith⟩
        obtain ⟨y₁, hy₁, hSupp₁, hcard_lt, hy₁_es_le⟩ := hex_y₁
        -- Bound lpCost c y₁ ≤ N + 1 / 2!
        have hTwoSum₁ : costTwoSum c y₁ ≤ (1 : ℝ) / 2 := by
          dsimp [costTwoSum]
          have hZeroOther : ∀ e ∈ costTwoEdges c, e ≠ es → y₁ e = 0 := by
            intro e heTwo hne
            by_contra hnz
            have hpos : 0 < y₁ e := lt_of_le_of_ne (hy₁.2.1 e).1 (Ne.symm hnz)
            have heSupp₁ : e ∈ suppEdges y₁ :=
              mem_filter.mpr ⟨(mem_filter.mp heTwo).1, hpos⟩
            have hc1 : c e = 1 := hOther1 e (hSupp₁ heSupp₁) hne
            have hc2 : c e = 2 := (mem_filter.mp heTwo).2
            linarith
          have hEqSingle : (∑ e ∈ costTwoEdges c, y₁ e) = y₁ es :=
            Finset.sum_eq_single es (fun e he hne => hZeroOther e he hne)
              (fun hnot => absurd hes_two hnot)
          linarith
        have hCost₁ : lpCost c y₁ ≤ (N : ℝ) + (1 : ℝ) / 2 := by
          rw [lpCost_eq_add_costTwoSum_of_isF2M hc hy₁]; linarith
        obtain ⟨y₂, cyc₂, hHI₂, hSupp₂, hCost₂, hcard₂⟩ :=
          exists_halfIntegral_f2m_sub_supp_cost hc hy₁ hSupp₁
        cases k with
        | zero => omega
        | succ k' =>
          obtain ⟨y', cyc', hHI', hSupp', hRes⟩ :=
            canonicalize_costPreserving_aux hc es hces k' (by omega) hHI₂
              (fun e he hne => hOther1 e (hSupp₂ he) hne)
              (le_trans hCost₂ hCost₁)
          exact ⟨y', cyc', hHI', Subset.trans hSupp' hSupp₂, hRes⟩
      · -- Terminal Case B state reached!
        push Not at hviol
        exact ⟨y, oddCycles, hHI, Subset.refl _,
          Or.inr ⟨A, i_es, hA_in, hi_es_eq, hOther1, hviol⟩⟩
    · -- es ∉ suppEdges y: every edge in suppEdges y has cost 1! Run Case A elimination!
      have hAll1 : ∀ e ∈ suppEdges y, c e = 1 := fun e he =>
        hOther1 e he (fun hEq => hes_supp (hEq ▸ he))
      obtain ⟨y', cyc', hHI', hSupp', hClean⟩ :=
        eliminate_all_singleEdge_onePaths hc (fracEdges y).card le_rfl hHI
      exact ⟨y', cyc', hHI', hSupp',
        Or.inl ⟨fun e he => hAll1 e (hSupp' he), hClean⟩⟩

/-- **Cost-Preserving Canonical Half-Integral `2`-Matching Theorem**:
For any reduced `(1,2)`-TSP Subtour-LP point `x ∈ subtourLP N` (`3 ≤ N`,
`(N : ℝ) ≤ lpCost c x < (N : ℝ) + 1`), there exists a half-integral `2`-matching `(y, oddCycles)`
such that either:
- **Case A**: every edge in `suppEdges y` has cost `1`, zero single-edge `1`-paths join
  `fracVerts y`, and `(N : ℝ) ≤ lpCost c x`; or
- **Case B**: `(N : ℝ) + 1 / 2 ≤ lpCost c x`, and there is an odd cycle `A ∈ oddCycles` with an
  edge `A.edge i_es = es` (`c es = 2`) such that every other edge in `suppEdges y` has cost `1`,
  and every remaining single-edge `1`-path `s(u, v) ∈ oneEdges y` between `u, v ∈ fracVerts y` has
  `u ∉ B.oddVerts ∧ v ∉ B.oddVerts ∧ (u ∈ B.evenVerts ∨ v ∈ B.evenVerts)` where
  `B = A.rot (A.next i_es)`. -/
theorem exists_costPreserving_canonical_f2m {N : ℕ} (hN : 3 ≤ N)
    {c x : Sym2 (Fin N) → ℝ} (hc : IsOneTwoMetric c) (hx : x ∈ subtourLP N)
    (hlo : (N : ℝ) ≤ lpCost c x) (hhi : lpCost c x < (N : ℝ) + 1) :
    ∃ (y : Sym2 (Fin N) → ℝ) (oddCycles : List (SimpleCycle N)),
      IsHalfIntegralF2M y oddCycles ∧
      (((∀ e ∈ suppEdges y, c e = 1) ∧
        (∀ u ∈ fracVerts y, ∀ v ∈ fracVerts y, s(u, v) ∉ oneEdges y) ∧
        (N : ℝ) ≤ lpCost c x) ∨
       ((N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x ∧
        ∃ (A : SimpleCycle N) (i_es : Fin A.len) (es : Sym2 (Fin N)),
          A ∈ oddCycles ∧
          A.edge i_es = es ∧
          (∀ e ∈ suppEdges y, e ≠ es → c e = 1) ∧
          (∀ u ∈ fracVerts y, ∀ v ∈ fracVerts y, s(u, v) ∈ oneEdges y →
            let B := A.rot (A.next i_es)
            u ∉ B.oddVerts ∧ v ∉ B.oddVerts ∧ (u ∈ B.evenVerts ∨ v ∈ B.evenVerts)))) := by
  classical
  obtain ⟨y₀, cyc₀, hHI₀, hcost₀⟩ := exists_halfIntegral_f2m hN c hx
  let S₂₀ := (suppEdges y₀).filter fun e => c e = 2
  have hS₂_mem : ∀ e ∈ suppEdges y₀, e ∉ S₂₀ → c e = 1 := by
    intro e he hnot
    rcases hc.2 e (mem_filter.mp he).1 with h1 | h2
    · exact h1
    · exfalso; exact hnot (mem_filter.mpr ⟨he, h2⟩)
  have hHalfLe : ∀ e ∈ S₂₀, (1 : ℝ) / 2 ≤ y₀ e := by
    intro e he
    rcases mem_filter.mp he with ⟨heSupp, _⟩
    rcases mem_filter.mp heSupp with ⟨heEdge, hy₀_pos⟩
    by_cases heF : e ∈ fracEdges y₀
    · linarith [hHI₀.2.2.2.2.2 e heF]
    · rcases eq_zero_or_one_of_not_mem_fracEdges hHI₀.1 heEdge heF with h0 | h1 <;> linarith
  have hSubTwo : S₂₀ ⊆ costTwoEdges c := by
    intro e he
    rcases mem_filter.mp he with ⟨heSupp, hc2⟩
    exact mem_filter.mpr ⟨(mem_filter.mp heSupp).1, hc2⟩
  have hCostTwoSum_ge : (S₂₀.card : ℝ) * ((1 : ℝ) / 2) ≤ costTwoSum c y₀ := by
    calc
      (S₂₀.card : ℝ) * ((1 : ℝ) / 2) = ∑ _e ∈ S₂₀, ((1 : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S₂₀, y₀ e := Finset.sum_le_sum hHalfLe
      _ ≤ ∑ e ∈ costTwoEdges c, y₀ e :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubTwo fun e _ _ => (hHI₀.1.2.1 e).1
  have hCostEq₀ := lpCost_eq_add_costTwoSum_of_isF2M hc hHI₀.1
  have hcard_lt2 : S₂₀.card < 2 := by
    by_contra hge2
    have hge2_real : (2 : ℝ) ≤ (S₂₀.card : ℝ) := by exact_mod_cast (not_lt.mp hge2)
    linarith
  by_cases h0 : S₂₀.card = 0
  · have hEmpty : S₂₀ = ∅ := Finset.card_eq_zero.mp h0
    have hAll1 : ∀ e ∈ suppEdges y₀, c e = 1 := fun e he =>
      hS₂_mem e he (by simp [hEmpty])
    obtain ⟨y, cyc, hHI, hSupp, hClean⟩ :=
      eliminate_all_singleEdge_onePaths hc (fracEdges y₀).card le_rfl hHI₀
    exact ⟨y, cyc, hHI, Or.inl ⟨fun e he => hAll1 e (hSupp he), hClean, hlo⟩⟩
  · have h1 : S₂₀.card = 1 := by omega
    have hge_half : (1 : ℝ) / 2 ≤ costTwoSum c y₀ := by
      rw [h1] at hCostTwoSum_ge; linarith
    have hHalfLP : (N : ℝ) + (1 : ℝ) / 2 ≤ lpCost c x := by linarith
    obtain ⟨es, hS₂_eq⟩ := Finset.card_eq_one.mp h1
    have hes_mem : es ∈ S₂₀ := hS₂_eq ▸ mem_singleton_self es
    have hces : c es = 2 := (mem_filter.mp hes_mem).2
    have hOther1 : ∀ e ∈ suppEdges y₀, e ≠ es → c e = 1 := fun e he hne =>
      hS₂_mem e he (by rw [hS₂_eq, mem_singleton]; exact hne)
    -- Also costTwoSum c y₀ = y₀ es = 1 / 2 since lpCost c y₀ < N + 1 and y₀ is half-integral!
    have hes_edge : es ∈ edgeFinset N := (mem_filter.mp (mem_filter.mp hes_mem).1).1
    have hy₀_es_lt1 : y₀ es < 1 := by
      have hsingle : y₀ es ≤ costTwoSum c y₀ :=
        Finset.single_le_sum (fun e _ => (hHI₀.1.2.1 e).1) (hSubTwo hes_mem)
      linarith
    have hes_frac₀ : es ∈ fracEdges y₀ := by
      by_contra hnotF
      rcases eq_zero_or_one_of_not_mem_fracEdges hHI₀.1 hes_edge hnotF with hz | ho
      · have := (mem_filter.mp (mem_filter.mp hes_mem).1).2; linarith
      · linarith
    have hy₀_es_half : y₀ es = (1 : ℝ) / 2 := hHI₀.2.2.2.2.2 es hes_frac₀
    have hTwoSum₀ : costTwoSum c y₀ = (1 : ℝ) / 2 := by
      dsimp [costTwoSum]
      have hEq : (∑ e ∈ costTwoEdges c, y₀ e) = y₀ es := by
        refine Finset.sum_eq_single es ?_ (fun hnot => absurd (hSubTwo hes_mem) hnot)
        intro e heTwo hne
        by_contra hnz
        have hpos : 0 < y₀ e := lt_of_le_of_ne (hHI₀.1.2.1 e).1 (Ne.symm hnz)
        have hc1 : c e = 1 := hOther1 e (mem_filter.mpr ⟨(mem_filter.mp heTwo).1, hpos⟩) hne
        have hc2 : c e = 2 := (mem_filter.mp heTwo).2
        linarith
      rw [hEq, hy₀_es_half]
    have hCost₀_le : lpCost c y₀ ≤ (N : ℝ) + (1 : ℝ) / 2 := by linarith
    obtain ⟨y, cyc, hHI, _, hRes⟩ :=
      canonicalize_costPreserving_aux hc es hces (fracEdges y₀).card le_rfl hHI₀ hOther1 hCost₀_le
    rcases hRes with ⟨hAll1, hClean⟩ | ⟨A, i_es, hA, hi_es, hO1, hCond⟩
    · exact ⟨y, cyc, hHI, Or.inl ⟨hAll1, hClean, hlo⟩⟩
    · exact ⟨y, cyc, hHI, Or.inr ⟨hHalfLP, A, i_es, es, hA, hi_es, hO1, hCond⟩⟩

end TruthMines.Results.MetricTSPOneTwoGap
