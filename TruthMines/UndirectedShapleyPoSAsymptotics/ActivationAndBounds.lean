import TruthMines.UndirectedShapleyPoSAsymptotics.Homogenization

/-!
# Single-Player Activation Barrier and Homogenized Social-Cost Bounds

Two structural consequences combining `OptPruning.lean` and `Homogenization.lean`:

1. **Single-Player Load-`0 → 1` Activation Barrier (`singleMove_activation_barrier`)**:
   In any single-player potential-decreasing move `σ → Function.update σ i p'` (the *only* step
   capable of introducing edges outside `supp(σ) ∪ connectors`, since `prefixRerouteProfile` stays
   confined to `supp(σ) ∪ connectors`), every newly activated edge (`edgeLoad σ e = 0`) is paid in
   full at load `1` by the deviating player `i`:
   `∑_{e ∈ p', edgeLoad(σ, e) = 0} cost(e) ≤ playerCost (update σ i p') i < playerCost σ i`.
2. **Global Social-Cost Bound from Suffix Homogenization
   (`socialCost_le_of_homogenized_enumeration`, `exists_homogenized_profile_socialCost_le`)**:
   Summing the constant-`1` homogenization bound along every suffix of an enumeration `a 0, …, a (n-1)`
   of `Player` bounds total social cost by
   `n · C_{a_{n-1}}(σ) + H_n² · ∑_{h < n - 1} (walkEdgeCost(Qsrc_h) + walkEdgeCost(Qdst_h))`.
-/

set_option autoImplicit false

namespace TruthMines.ShapleyNetworkDesignPoS

open Finset SimpleGraph

namespace ShapleyNetworkGame

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]
variable (G : ShapleyNetworkGame V Player)

/-! ## 1. Single-Player Load-`0 → 1` Activation Barrier -/

/-- When player `i` deviates to `p'`, the unshared total cost of all newly activated edges
(`e ∈ p'` with `G.edgeLoad σ e = 0`) is at most player `i`'s post-deviation Shapley payment. -/
theorem new_edges_cost_le_playerCost_update
    (σ : G.Profile) (i : Player) (p' : G.graph.Path (G.src i) (G.dst i)) :
    (∑ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ e = 0), G.cost e) ≤
      G.playerCost (Function.update σ i p') i := by
  classical
  set σ' := Function.update σ i p'
  have hσ'i : σ' i = p' := Function.update_self i p' σ
  unfold ShapleyNetworkGame.playerCost
  rw [hσ'i]
  have hload_one :
      ∀ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ e = 0),
        G.edgeLoad σ' e = 1 := by
    intro e he
    rcases mem_filter.mp he with ⟨hep', hzero⟩
    have hoth_le : G.edgeLoadOther σ i e ≤ G.edgeLoad σ e := by
      have hsplit := G.edgeLoad_eq_edgeLoadOther_add σ i e
      omega
    have hoth_zero : G.edgeLoadOther σ i e = 0 := by omega
    have h1 := G.edgeLoad_eq_edgeLoadOther_add σ' i e
    rw [G.edgeLoadOther_update σ i p' e, hoth_zero, hσ'i] at h1
    simp [hep'] at h1
    exact h1
  have heq :
      (∑ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ e = 0), G.cost e) =
        ∑ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ e = 0),
          G.cost e / (G.edgeLoad σ' e : ℝ) := by
    apply sum_congr rfl
    intro e he
    rw [hload_one e he]
    simp
  rw [heq]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro e _ _
  exact div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)

/-- **Single-Player Activation Barrier**:
In any unilateral move `σ → Function.update σ i p'` that strictly decreases Rosenthal's potential,
the total unshared cost of all newly activated edges (`G.edgeLoad σ e = 0`) is strictly less than
player `i`'s pre-deviation payment `G.playerCost σ i`. -/
theorem singleMove_activation_barrier
    (σ : G.Profile) (i : Player) (p' : G.graph.Path (G.src i) (G.dst i))
    (himp : G.rosenthalPotential (Function.update σ i p') < G.rosenthalPotential σ) :
    (∑ e ∈ (G.pathEdgeFinset p').filter (fun e ↦ G.edgeLoad σ e = 0), G.cost e) <
      G.playerCost σ i := by
  have hpot := G.rosenthalPotential_update_sub σ i p'
  have hle := G.new_edges_cost_le_playerCost_update σ i p'
  linarith

/-! ## 2. Global Social-Cost Bound from Suffix Homogenization -/

/-- `∑_{s < n} H_{s+1} / (s + 1) ≤ H_n²`. -/
lemma sum_harmonicSum_div_le_sq (n : ℕ) :
    (∑ s ∈ range n, harmonicSum (s + 1) / ((s : ℝ) + 1)) ≤ (harmonicSum n) ^ 2 := by
  have hsum_inv : (∑ s ∈ range n, (1 : ℝ) / ((s : ℝ) + 1)) = harmonicSum n := by
    induction n with
    | zero => simp [harmonicSum]
    | succ m ih =>
      rw [sum_range_succ, ih]
      have hs : harmonicSum (m + 1) = harmonicSum m + 1 / ((m + 1 : ℕ) : ℝ) := rfl
      rw [hs]
      push_cast
      ring
  have hterm :
      ∀ s ∈ range n,
        harmonicSum (s + 1) / ((s : ℝ) + 1) ≤ harmonicSum n * (1 / ((s : ℝ) + 1)) := by
    intro s hs
    have hsn : s + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp hs)
    have hmono : harmonicSum (s + 1) ≤ harmonicSum n := harmonicSum_mono hsn
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hmono (by positivity)
  calc (∑ s ∈ range n, harmonicSum (s + 1) / ((s : ℝ) + 1))
      ≤ ∑ s ∈ range n, harmonicSum n * (1 / ((s : ℝ) + 1)) := sum_le_sum hterm
    _ = harmonicSum n * ∑ s ∈ range n, (1 : ℝ) / ((s : ℝ) + 1) := (mul_sum _ _ _).symm
    _ = (harmonicSum n) ^ 2 := by rw [hsum_inv, sq]

/-- Summing suffix payment bounds over an injective enumeration `a 0, …, a (n - 1)` of `Player`
bounds `G.socialCost σ` by `n · C_{a_{n-1}}(σ) + H_n² · ∑_{h < n - 1} (c(Qsrc_h) + c(Qdst_h))`. -/
theorem socialCost_le_of_homogenized_enumeration
    (σ : G.Profile) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (hcard : 0 < Fintype.card Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hsuffix : ∀ j < Fintype.card Player,
      G.playerCost σ (a j) - G.playerCost σ (a (Fintype.card Player - 1)) ≤
        ∑ s ∈ range (Fintype.card Player - 1 - j),
          (harmonicSum (s + 1) / ((s : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc (j + s)) + G.walkEdgeCost (Qdst (j + s)))) :
    G.socialCost σ ≤
      (Fintype.card Player : ℝ) * G.playerCost σ (a (Fintype.card Player - 1)) +
        (harmonicSum (Fintype.card Player)) ^ 2 *
          ∑ h ∈ range (Fintype.card Player - 1),
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  classical
  set n := Fintype.card Player
  let W : ℕ → ℝ := fun h ↦ G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)
  have hW_nn : ∀ h : ℕ, 0 ≤ W h :=
    fun h ↦ add_nonneg (G.walkEdgeCost_nonneg (Qsrc h)) (G.walkEdgeCost_nonneg (Qdst h))
  let f : ℕ → ℝ := fun s ↦ harmonicSum (s + 1) / ((s : ℝ) + 1)
  have hf_nn : ∀ s : ℕ, 0 ≤ f s :=
    fun s ↦ div_nonneg (harmonicSum_nonneg (s + 1)) (by positivity)
  have hinj_on : Set.InjOn a ↑(range n) :=
    fun _ hi _ hj ↦ hinj (mem_range.mp hi) (mem_range.mp hj)
  have himg_univ : (range n).image a = (univ : Finset Player) := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj_on, card_range]
  have hsoc_eq : G.socialCost σ = ∑ j ∈ range n, G.playerCost σ (a j) := by
    rw [← G.sum_playerCost_eq_socialCost σ, ← himg_univ, sum_image hinj_on]
  have hsum_step :
      (∑ j ∈ range n, G.playerCost σ (a j)) ≤
        (n : ℝ) * G.playerCost σ (a (n - 1)) +
          ∑ j ∈ range n, ∑ s ∈ range (n - 1 - j), f s * W (j + s) := by
    have h1 :
        ∀ j ∈ range n,
          G.playerCost σ (a j) ≤
            G.playerCost σ (a (n - 1)) +
              ∑ s ∈ range (n - 1 - j), f s * W (j + s) := by
      intro j hj
      have hsub := hsuffix j (mem_range.mp hj)
      linarith
    calc (∑ j ∈ range n, G.playerCost σ (a j))
        ≤ ∑ j ∈ range n,
            (G.playerCost σ (a (n - 1)) + ∑ s ∈ range (n - 1 - j), f s * W (j + s)) :=
          sum_le_sum h1
      _ = (n : ℝ) * G.playerCost σ (a (n - 1)) +
            ∑ j ∈ range n, ∑ s ∈ range (n - 1 - j), f s * W (j + s) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hdouble :
      (∑ j ∈ range n, ∑ s ∈ range (n - 1 - j), f s * W (j + s)) ≤
        (∑ s ∈ range n, f s) * ∑ h ∈ range (n - 1), W h := by
    have hinner_rewrite :
        ∀ j ∈ range n,
          (∑ s ∈ range (n - 1 - j), f s * W (j + s)) =
            ∑ s ∈ range n, if j + s < n - 1 then f s * W (j + s) else 0 := by
      intro j _
      have hfilt_eq :
          (range n).filter (fun s ↦ j + s < n - 1) = range (n - 1 - j) := by
        ext s
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, hfilt_eq]
    rw [sum_congr rfl hinner_rewrite, sum_comm, sum_mul]
    apply sum_le_sum
    intro s _
    have hpull :
        (∑ j ∈ range n, if j + s < n - 1 then f s * W (j + s) else 0) =
          f s * ∑ j ∈ (range n).filter (fun j ↦ j + s < n - 1), W (j + s) := by
      rw [← sum_filter, mul_sum]
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (hf_nn s)
    let J := (range n).filter (fun j ↦ j + s < n - 1)
    have hinj_shift : Set.InjOn (fun j : ℕ ↦ j + s) ↑J :=
      fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have himg_sub : J.image (fun j : ℕ ↦ j + s) ⊆ range (n - 1) := by
      intro h hh
      rcases mem_image.mp hh with ⟨j, hjJ, rfl⟩
      exact mem_range.mpr (mem_filter.mp hjJ).2
    calc (∑ j ∈ J, W (j + s))
        = ∑ h ∈ J.image (fun j : ℕ ↦ j + s), W h := (sum_image hinj_shift).symm
      _ ≤ ∑ h ∈ range (n - 1), W h :=
          sum_le_sum_of_subset_of_nonneg himg_sub (fun h _ _ ↦ hW_nn h)
  have hsq :
      (∑ s ∈ range n, f s) * ∑ h ∈ range (n - 1), W h ≤
        (harmonicSum n) ^ 2 * ∑ h ∈ range (n - 1), W h :=
    mul_le_mul_of_nonneg_right (sum_harmonicSum_div_le_sq n)
      (sum_nonneg fun h _ ↦ hW_nn h)
  rw [hsoc_eq]
  linarith

/-- Combining `exists_homogenized_profile_in_edgeSet` and `socialCost_le_of_homogenized_enumeration`:
for any initial profile `σ₀` and player enumeration `a 0, …, a (n - 1)` connected by `Qsrc`, `Qdst`
inside `E₀ ⊇ supp(σ₀)`, there exists a homogenized profile `σ★` supported in `E₀` with
`Φ(σ★) ≤ Φ(σ₀)` and social cost bounded by
`n · C_{a_{n-1}}(σ★) + H_n² · ∑_{h < n - 1} (walkEdgeCost(Qsrc_h) + walkEdgeCost(Qdst_h))`. -/
theorem exists_homogenized_profile_socialCost_le
    (σ₀ : G.Profile) (E₀ : Set (Sym2 V))
    (hσ₀ : ∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ₀ p), e ∈ E₀)
    (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (hcard : 0 < Fintype.card Player)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Fintype.card Player → j < Fintype.card Player → a i = a j → i = j)
    (hconn : ∀ h < Fintype.card Player - 1,
      (∀ e ∈ (Qsrc h).edges, e ∈ E₀) ∧ (∀ e ∈ (Qdst h).edges, e ∈ E₀)) :
    ∃ σ_star : G.Profile,
      (∀ p : Player, ∀ e ∈ G.pathEdgeFinset (σ_star p), e ∈ E₀) ∧
      G.rosenthalPotential σ_star ≤ G.rosenthalPotential σ₀ ∧
      G.socialCost σ_star ≤
        (Fintype.card Player : ℝ) * G.playerCost σ_star (a (Fintype.card Player - 1)) +
          (harmonicSum (Fintype.card Player)) ^ 2 *
            ∑ h ∈ range (Fintype.card Player - 1),
              (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  obtain ⟨σ_star, hsupp, hpot, hhom⟩ :=
    G.exists_homogenized_profile_in_edgeSet σ₀ E₀ hσ₀
  refine ⟨σ_star, hsupp, hpot, ?_⟩
  apply G.socialCost_le_of_homogenized_enumeration σ_star a Qsrc Qdst hcard hinj
  intro j hj
  let k := Fintype.card Player - 1 - j
  have hjk : j + k = Fintype.card Player - 1 := by omega
  let a' : ℕ → Player := fun s ↦ a (j + s)
  have hhom_j := hhom a' (fun s ↦ Qsrc (j + s)) (fun s ↦ Qdst (j + s)) k
    (fun s₁ s₂ hs₁ hs₂ heq ↦ by
      have h1 : j + s₁ < Fintype.card Player := by omega
      have h2 : j + s₂ < Fintype.card Player := by omega
      have hadd := hinj h1 h2 heq
      omega)
    (fun s hs ↦ hconn (j + s) (by omega))
  have ha'_last : a' k = a (Fintype.card Player - 1) := congrArg a hjk
  dsimp only [a'] at ha'_last hhom_j
  rw [add_zero] at hhom_j
  rwa [ha'_last] at hhom_j

/-- **Component-Wise Homogenized Payment Sum Bound (Multi-Component Optimal Forests)**:
In general multi-source games whose optimal Steiner forest `F★` splits into multiple connected
components without cross-component walks, enumerating any single player component
`Comp : Finset Player` (`Comp = (range m).image a` with `m = Comp.card > 0`) bounds the component's
total Shapley payment without requiring connectors outside `Comp`. -/
theorem component_playerCost_sum_le_of_homogenized
    (σ : G.Profile) (Comp : Finset Player) (a : ℕ → Player)
    (Qsrc : ∀ h : ℕ, G.graph.Walk (G.src (a h)) (G.src (a (h + 1))))
    (Qdst : ∀ h : ℕ, G.graph.Walk (G.dst (a h)) (G.dst (a (h + 1))))
    (hcard : 0 < Comp.card)
    (hinj : ∀ ⦃i j : ℕ⦄, i < Comp.card → j < Comp.card → a i = a j → i = j)
    (hComp : (range Comp.card).image a = Comp)
    (hsuffix : ∀ j < Comp.card,
      G.playerCost σ (a j) - G.playerCost σ (a (Comp.card - 1)) ≤
        ∑ s ∈ range (Comp.card - 1 - j),
          (harmonicSum (s + 1) / ((s : ℝ) + 1)) *
            (G.walkEdgeCost (Qsrc (j + s)) + G.walkEdgeCost (Qdst (j + s)))) :
    (∑ p ∈ Comp, G.playerCost σ p) ≤
      (Comp.card : ℝ) * G.playerCost σ (a (Comp.card - 1)) +
        (harmonicSum Comp.card) ^ 2 *
          ∑ h ∈ range (Comp.card - 1),
            (G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)) := by
  classical
  set m := Comp.card
  let W : ℕ → ℝ := fun h ↦ G.walkEdgeCost (Qsrc h) + G.walkEdgeCost (Qdst h)
  have hW_nn : ∀ h : ℕ, 0 ≤ W h :=
    fun h ↦ add_nonneg (G.walkEdgeCost_nonneg (Qsrc h)) (G.walkEdgeCost_nonneg (Qdst h))
  let f : ℕ → ℝ := fun s ↦ harmonicSum (s + 1) / ((s : ℝ) + 1)
  have hf_nn : ∀ s : ℕ, 0 ≤ f s :=
    fun s ↦ div_nonneg (harmonicSum_nonneg (s + 1)) (by positivity)
  have hinj_on : Set.InjOn a ↑(range m) :=
    fun _ hi _ hj ↦ hinj (mem_range.mp hi) (mem_range.mp hj)
  have hsum_eq : (∑ p ∈ Comp, G.playerCost σ p) = ∑ j ∈ range m, G.playerCost σ (a j) := by
    rw [← hComp, sum_image hinj_on]
  have hsum_step :
      (∑ j ∈ range m, G.playerCost σ (a j)) ≤
        (m : ℝ) * G.playerCost σ (a (m - 1)) +
          ∑ j ∈ range m, ∑ s ∈ range (m - 1 - j), f s * W (j + s) := by
    have h1 :
        ∀ j ∈ range m,
          G.playerCost σ (a j) ≤
            G.playerCost σ (a (m - 1)) +
              ∑ s ∈ range (m - 1 - j), f s * W (j + s) := by
      intro j hj
      have hsub := hsuffix j (mem_range.mp hj)
      linarith
    calc (∑ j ∈ range m, G.playerCost σ (a j))
        ≤ ∑ j ∈ range m,
            (G.playerCost σ (a (m - 1)) + ∑ s ∈ range (m - 1 - j), f s * W (j + s)) :=
          sum_le_sum h1
      _ = (m : ℝ) * G.playerCost σ (a (m - 1)) +
            ∑ j ∈ range m, ∑ s ∈ range (m - 1 - j), f s * W (j + s) := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have hdouble :
      (∑ j ∈ range m, ∑ s ∈ range (m - 1 - j), f s * W (j + s)) ≤
        (∑ s ∈ range m, f s) * ∑ h ∈ range (m - 1), W h := by
    have hinner_rewrite :
        ∀ j ∈ range m,
          (∑ s ∈ range (m - 1 - j), f s * W (j + s)) =
            ∑ s ∈ range m, if j + s < m - 1 then f s * W (j + s) else 0 := by
      intro j _
      have hfilt_eq :
          (range m).filter (fun s ↦ j + s < m - 1) = range (m - 1 - j) := by
        ext s
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, hfilt_eq]
    rw [sum_congr rfl hinner_rewrite, sum_comm, sum_mul]
    apply sum_le_sum
    intro s _
    have hpull :
        (∑ j ∈ range m, if j + s < m - 1 then f s * W (j + s) else 0) =
          f s * ∑ j ∈ (range m).filter (fun j ↦ j + s < m - 1), W (j + s) := by
      rw [← sum_filter, mul_sum]
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (hf_nn s)
    let J := (range m).filter (fun j ↦ j + s < m - 1)
    have hinj_shift : Set.InjOn (fun j : ℕ ↦ j + s) ↑J :=
      fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have himg_sub : J.image (fun j : ℕ ↦ j + s) ⊆ range (m - 1) := by
      intro h hh
      rcases mem_image.mp hh with ⟨j, hjJ, rfl⟩
      exact mem_range.mpr (mem_filter.mp hjJ).2
    calc (∑ j ∈ J, W (j + s))
        = ∑ h ∈ J.image (fun j : ℕ ↦ j + s), W h := (sum_image hinj_shift).symm
      _ ≤ ∑ h ∈ range (m - 1), W h :=
          sum_le_sum_of_subset_of_nonneg himg_sub (fun h _ _ ↦ hW_nn h)
  have hsq :
      (∑ s ∈ range m, f s) * ∑ h ∈ range (m - 1), W h ≤
        (harmonicSum m) ^ 2 * ∑ h ∈ range (m - 1), W h :=
    mul_le_mul_of_nonneg_right (sum_harmonicSum_div_le_sq m)
      (sum_nonneg fun h _ ↦ hW_nn h)
  rw [hsum_eq]
  linarith

end ShapleyNetworkGame

end TruthMines.ShapleyNetworkDesignPoS
