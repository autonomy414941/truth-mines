module

public import TruthMines.Core.GameTheory.ShapleyNetworkDesign
public import TruthMines.Results.ShapleyPoSLogLog.Harmonic
public import TruthMines.Results.ShapleyPoSLogLog.Recurrence
public import TruthMines.Results.ShapleyPoSLogLog.BourgainRouting
public import TruthMines.Results.ShapleyPoSLogLog.CutSampling
public import TruthMines.Results.ShapleyPoSLogLog.SparseCut
public import TruthMines.Results.ShapleyPoSLogLog.Compression

/-!
# Potential Charging and Band Inequality for Undirected Shapley PoS

Combines the compressed port network (`Compression.lean`), hierarchical sparse-cut decomposition
(`SparseCut.lean`), cut-preserving coloring (`CutSampling.lean`), and Bourgain integral routing
(`BourgainRouting.lean`) to prove the threshold band potential inequality fed into
`Recurrence.close_squared_threshold_recurrence`.
-/

@[expose] public section

namespace TruthMines.Results.ShapleyPoSLogLog

open scoped BigOperators
open SimpleGraph
open TruthMines.Core.GameTheory
open ShapleyNetworkGame (harmonicSum)

section Helpers

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Any global minimizer of Rosenthal's potential is a pure Nash equilibrium. -/
theorem isPureNash_of_rosenthalMinimizer (G : ShapleyNetworkGame V Player) (σ : G.Profile)
    (hMin : ∀ σ' : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential σ') :
    G.IsPureNash σ :=
  ShapleyNetworkGame.IsRosenthalMinimizer.isPureNash hMin

/-- Weighted pigeonhole assignment: if `|D| ≤ K * ∑_{w ∈ W} cap w`, then each `d ∈ D` can be
assigned a witness `w ∈ W` so that each `w ∈ W` receives at most `K * cap w` elements of `D`. -/
lemma pigeonhole_weighted_assign {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : Finset α) (W : Finset β) (cap : β → ℕ) (K : ℕ)
    (hcard : D.card ≤ K * ∑ w ∈ W, cap w) :
    ∃ f : D → W, ∀ w : W, (Finset.univ.filter fun d : D ↦ f d = w).card ≤ K * cap w.1 := by
  classical
  let Slots := Σ w : W, Fin (K * cap w.1)
  have hSlots : Fintype.card Slots = K * ∑ w ∈ W, cap w := by
    simp only [Slots, Fintype.card_sigma, Fintype.card_fin, Finset.mul_sum]
    exact Finset.sum_attach W (fun w ↦ K * cap w)
  have hle : Fintype.card D ≤ Fintype.card Slots := by
    rw [Fintype.card_coe, hSlots]; exact hcard
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun d ↦ (g d).1, fun w ↦ ?_⟩
  let S := Finset.univ.filter fun d : D ↦ (g d).1 = w
  -- Project S into Fin (K * cap w.1) using the fiber equality
  let proj : S → Fin (K * cap w.1) := fun d ↦
    cast (congrArg (fun x : W ↦ Fin (K * cap x.1)) (Finset.mem_filter.mp d.2).2) (g d.1).2
  have hproj_inj : Function.Injective proj := by
    intro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ heq
    have hw1 : (g d₁).1 = w := (Finset.mem_filter.mp hd₁).2
    have hw2 : (g d₂).1 = w := (Finset.mem_filter.mp hd₂).2
    apply Subtype.ext
    apply g.injective
    refine Sigma.ext (hw1.trans hw2.symm) ?_
    have hcast : HEq (g d₁).2 (proj ⟨d₁, hd₁⟩) := (cast_heq _ _).symm
    have hcast2 : HEq (g d₂).2 (proj ⟨d₂, hd₂⟩) := (cast_heq _ _).symm
    exact hcast.trans ((heq_of_eq heq).trans hcast2.symm)
  calc S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Fin (K * cap w.1)) := Fintype.card_le_of_injective proj hproj_inj
    _ = K * cap w.1 := Fintype.card_fin _

/-- Harmonic bound for a product `A * c` with `c ≤ L`, valid for both `c = 0` and `c ≥ 1`. -/
lemma harmonicSum_mul_le_mul_add (A c L : ℕ) (hc : c ≤ L) :
    harmonicSum (A * c) ≤ (c : ℝ) * (1 + harmonicSum A + harmonicSum L) := by
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · simp [harmonicSum]
  · rcases Nat.eq_zero_or_pos A with rfl | hApos
    · simp only [zero_mul, harmonicSum]
      have := harmonicSum_nonneg L
      have : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    · have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hcpos
      have hpos : 0 < A * c := Nat.mul_pos hApos hcpos
      have h1 : harmonicSum (A * c) ≤ 1 + Real.log ((A * c : ℕ) : ℝ) :=
        harmonicSum_le_one_add_log hpos
      have h2 : Real.log ((A * c : ℕ) : ℝ) = Real.log (A : ℝ) + Real.log (c : ℝ) := by
        push_cast
        exact Real.log_mul (by exact_mod_cast hApos.ne') (by exact_mod_cast hcpos.ne')
      have hlogA : Real.log (A : ℝ) ≤ harmonicSum A := by
        calc Real.log (A : ℝ) ≤ Real.log ((A : ℝ) + 1) :=
              Real.log_le_log (by exact_mod_cast hApos) (by linarith)
          _ ≤ harmonicSum A := log_add_one_le_harmonicSum A
      have hlogc : Real.log (c : ℝ) ≤ harmonicSum c := by
        calc Real.log (c : ℝ) ≤ Real.log ((c : ℝ) + 1) :=
              Real.log_le_log (by exact_mod_cast hcpos) (by linarith)
          _ ≤ harmonicSum c := log_add_one_le_harmonicSum c
      have hmono : harmonicSum c ≤ harmonicSum L := harmonicSum_mono hc
      have hnn : 0 ≤ 1 + harmonicSum A + harmonicSum L := by
        have := harmonicSum_nonneg A; have := harmonicSum_nonneg L; linarith
      calc harmonicSum (A * c)
          ≤ 1 + harmonicSum A + harmonicSum L := by linarith
        _ = 1 * (1 + harmonicSum A + harmonicSum L) := by ring
        _ ≤ (c : ℝ) * (1 + harmonicSum A + harmonicSum L) := by nlinarith

/-- A list of pairwise disjoint nonempty finsets in a finite type `U` has length at most `|U|`. -/
lemma length_le_card_of_pairwise_disjoint_nonempty {U : Type*} [Fintype U] [DecidableEq U]
    (L : List (Finset U))
    (hne : ∀ S ∈ L, S.Nonempty)
    (hdisj : L.Pairwise Disjoint) :
    L.length ≤ Fintype.card U := by
  have hsum : (L.map Finset.card).sum ≤ Fintype.card U := by
    have hbi : (L.foldr (· ∪ ·) ∅).card = (L.map Finset.card).sum := by
      induction L with
      | nil => simp
      | cons S rest ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [List.pairwise_cons] at hdisj
        have hdj : Disjoint S (rest.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro x hxS hxR
          have : ∃ T ∈ rest, x ∈ T := by
            clear ih hdisj hne hxS
            induction rest with
            | nil => simp at hxR
            | cons T ts ih2 =>
              simp only [List.foldr_cons, Finset.mem_union] at hxR
              rcases hxR with h | h
              · exact ⟨T, List.mem_cons_self .., h⟩
              · obtain ⟨T', hT', hx'⟩ := ih2 h
                exact ⟨T', List.mem_cons_of_mem _ hT', hx'⟩
          obtain ⟨T, hT, hxT⟩ := this
          exact Finset.disjoint_left.mp (hdisj.1 T hT) hxS hxT
        rw [Finset.card_union_of_disjoint hdj,
          ih (fun T hT ↦ hne T (List.mem_cons_of_mem _ hT)) hdisj.2]
    rw [← hbi]
    exact Finset.card_le_univ _
  have hle : L.length ≤ (L.map Finset.card).sum := by
    clear hdisj hsum
    induction L with
    | nil => simp
    | cons S rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 : 1 ≤ S.card := (hne S (List.mem_cons_self ..)).card_pos
      have h2 := ih (fun T hT ↦ hne T (List.mem_cons_of_mem _ hT))
      omega
  exact hle.trans hsum

/-- Elementary bound: `Nat.clog 2 m ≤ 2 * Real.log m + 2` for `m ≥ 1`. -/
lemma nat_clog2_le_two_log_add_two {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) + 2 := by
  by_cases hm1 : m = 1
  · subst hm1; simp
  · have hm2 : 2 ≤ m := by omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := by
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
      have hsub : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hsub
    have hltR : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ) := by exact_mod_cast hlt
    have hlog : Real.log ((2 : ℝ) ^ (Nat.clog 2 m - 1)) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (le_of_lt hltR)
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hcpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by omega) (by omega)
    have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hcpos]; simp
    rw [hcast] at hlog
    have hmul : ((Nat.clog 2 m : ℝ) - 1) * (1 / 2) ≤ ((Nat.clog 2 m : ℝ) - 1) * Real.log 2 := by
      have hnn : (0 : ℝ) ≤ (Nat.clog 2 m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast hcpos
        linarith
      nlinarith
    linarith

/-- Elementary bound: `Nat.log 2 m ≤ 2 * Real.log m + 1` for `m ≥ 1`. -/
lemma nat_log2_le_two_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ 2 * Real.log (m : ℝ) + 1 := by
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hleR : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast hle
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hleR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hnn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
  nlinarith

end Helpers

section WalkRealization

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Realize a single `OrigStep` in `G.graph` between `portRep (src)` and `portRep (dst)`. -/
lemma origStep_walk {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh) (st : OrigStep N.Heavy N.Light) :
    ∃ w : G.graph.Walk (N.portRep (st.src N.hu N.hv N.lu N.lv))
        (N.portRep (st.dst N.hu N.hv N.lu N.lv)),
      ∀ e ∈ w.edges, 0 < G.cost e →
        match st with
        | .heavy h _ => e ∈ N.heavyEdges h
        | .light l _ => e ∈ N.lightEdges l := by
  cases st with
  | heavy h rev =>
    obtain ⟨w, hw⟩ := N.heavy_walk h
    cases rev
    · exact ⟨w, hw⟩
    · exact ⟨w.reverse, fun e he hpos ↦
        hw e (List.mem_reverse.mp ((Walk.edges_reverse w).symm ▸ he)) hpos⟩
  | light l rev =>
    obtain ⟨w, hw⟩ := N.light_walk l
    cases rev
    · exact ⟨w, hw⟩
    · exact ⟨w.reverse, fun e he hpos ↦
        hw e (List.mem_reverse.mp ((Walk.edges_reverse w).symm ▸ he)) hpos⟩

/-- Realize an `IsOrigChain` in `G.graph`. -/
lemma origChain_walk {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh)
    {u v : N.U} {orig : List (OrigStep N.Heavy N.Light)}
    (hch : IsOrigChain N.hu N.hv N.lu N.lv u v orig) :
    ∃ w : G.graph.Walk (N.portRep u) (N.portRep v),
      ∀ e ∈ w.edges, 0 < G.cost e →
        (∃ h rev, OrigStep.heavy h rev ∈ orig ∧ e ∈ N.heavyEdges h) ∨
        (∃ l rev, OrigStep.light l rev ∈ orig ∧ e ∈ N.lightEdges l) := by
  induction orig generalizing u with
  | nil =>
    cases hch
    exact ⟨Walk.nil, fun _ he ↦ by simp at he⟩
  | cons st rest ih =>
    rcases hch with ⟨hsrc, hrest⟩
    subst hsrc
    obtain ⟨w₁, hw₁⟩ := origStep_walk N st
    obtain ⟨w₂, hw₂⟩ := ih hrest
    refine ⟨w₁.append w₂, fun e he hpos ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append] at he
    rcases he with he₁ | he₂
    · have := hw₁ e he₁ hpos
      cases st with
      | heavy h rev => exact Or.inl ⟨h, rev, List.mem_cons_self .., this⟩
      | light l rev => exact Or.inr ⟨l, rev, List.mem_cons_self .., this⟩
    · rcases hw₂ e he₂ hpos with ⟨h, rev, hmem, heh⟩ | ⟨l, rev, hmem, hel⟩
      · exact Or.inl ⟨h, rev, List.mem_cons_of_mem _ hmem, heh⟩
      · exact Or.inr ⟨l, rev, List.mem_cons_of_mem _ hmem, hel⟩

/-- Realize an `IsOptChain` in `G.graph`. -/
lemma optChain_walk {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh)
    {u v : N.U} {L : List (N.Opt × Bool)}
    (hch : IsOptChain N.ou N.ov Finset.univ u v L) :
    ∃ w : G.graph.Walk (N.portRep u) (N.portRep v),
      ∀ e ∈ w.edges, 0 < G.cost e →
        ∃ o rev, (o, rev) ∈ L ∧ e ∈ N.optEdges o := by
  induction L generalizing u with
  | nil =>
    cases hch.1
    exact ⟨Walk.nil, fun _ he ↦ by simp at he⟩
  | cons p rest ih =>
    rcases p with ⟨o, rev⟩
    rcases hch with ⟨_, hsrc, hrest⟩
    subst hsrc
    obtain ⟨w₀, hw₀⟩ := N.opt_walk o
    obtain ⟨w₂, hw₂⟩ := ih hrest
    cases rev
    · refine ⟨w₀.append w₂, fun e he hpos ↦ ?_⟩
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he₁ | he₂
      · exact ⟨o, false, List.mem_cons_self .., hw₀ e he₁ hpos⟩
      · obtain ⟨o', rev', hmem, heo⟩ := hw₂ e he₂ hpos
        exact ⟨o', rev', List.mem_cons_of_mem _ hmem, heo⟩
    · refine ⟨w₀.reverse.append w₂, fun e he hpos ↦ ?_⟩
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he₁ | he₂
      · exact ⟨o, true, List.mem_cons_self ..,
          hw₀ e (by simpa [Walk.edges_reverse, List.mem_reverse] using he₁) hpos⟩
      · obtain ⟨o', rev', hmem, heo⟩ := hw₂ e he₂ hpos
        exact ⟨o', rev', List.mem_cons_of_mem _ hmem, heo⟩

/-- Close a port-level walk from `portRep (src i)` to `portRep (dst i)` into a simple path
from `G.src i` to `G.dst i` without adding any positive-cost edges. -/
lemma close_port_walk {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh) (i : Player)
    (w : G.graph.Walk (N.portRep (N.src i)) (N.portRep (N.dst i))) :
    ∃ p : G.graph.Path (G.src i) (G.dst i),
      ∀ e ∈ G.pathEdgeFinset p, 0 < G.cost e → e ∈ w.edges := by
  let w₁ : G.graph.Walk (G.src i) (N.portRep (N.src i)) := zeroWalk G (N.src_zero i)
  let w₂ : G.graph.Walk (N.portRep (N.dst i)) (G.dst i) := (zeroWalk G (N.dst_zero i)).reverse
  let wFull : G.graph.Walk (G.src i) (G.dst i) := (w₁.append w).append w₂
  refine ⟨wFull.toPath, fun e he hpos ↦ ?_⟩
  have he_edges : e ∈ wFull.toPath.1.edges := (G.mem_pathEdgeFinset _ _).mp he
  have he_full : e ∈ wFull.edges := Walk.edges_toPath_subset_edges wFull he_edges
  simp only [wFull, Walk.edges_append, List.mem_append] at he_full
  rcases he_full with (h1 | hw) | h2
  · exact absurd (zeroWalk_cost_zero G (N.src_zero i) e h1) (ne_of_gt hpos)
  · exact hw
  · have h2' : e ∈ (zeroWalk G (N.dst_zero i)).edges := by
      simpa [w₂, Walk.edges_reverse, List.mem_reverse] using h2
    exact absurd (zeroWalk_cost_zero G (N.dst_zero i) e h2') (ne_of_gt hpos)

end WalkRealization

section ParamBounds

/-- All four parameter inequalities needed for the charging step at threshold `G_thr` with
`1 ≤ G_thr ≤ n` and `uCard ≤ 2 n^2 + 4 n`. -/
lemma charging_param_bounds (n G_thr uCard : ℕ)
    (hG1 : 1 ≤ G_thr) (hGn : G_thr ≤ n) (huCard : uCard ≤ 2 * n ^ 2 + 4 * n) :
    let L := logScale n
    let ℓ := logLogScale n
    let M := Nat.ceil L + 1
    let k := Nat.clog 2 (2 * uCard) + 1
    let q := 128 * G_thr * M
    let B := 128 * q * (Nat.clog 2 (2 * max 1 uCard) + Nat.clog 2 (2 * max 1 uCard) +
      Nat.clog 2 (2 * q) + 4)
    let avgA : ℝ := (192 * k * B : ℝ) + (384 * k * B * Nat.log 2 uCard : ℝ)
    let optCap : ℕ := (192 * k + Nat.log 2 uCard) * B
    2 * (G_thr : ℝ) * (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) ≤ (q : ℝ) ∧
    harmonicSum optCap ≤ 60 * (Real.log (G_thr : ℝ) + ℓ) ∧
    Real.log (1 + avgA / (G_thr : ℝ)) ≤ 60 * ℓ ∧
    avgA / ((G_thr : ℝ) * (M : ℝ) ^ 5) ≤ ((2 : ℝ) ^ 36) / L := by
  intro L ℓ M k q B avgA optCap
  have hn1 : 1 ≤ n := le_trans hG1 hGn
  have hL1 : 1 ≤ L := one_le_logScale n
  have hℓ1 : 1 ≤ ℓ := one_le_logLogScale n
  have hLpos : 0 < L := by linarith
  have hGpos : (0 : ℝ) < (G_thr : ℝ) := by exact_mod_cast (by omega : 0 < G_thr)
  have hG1R : (1 : ℝ) ≤ (G_thr : ℝ) := by exact_mod_cast hG1
  have hGnR : (G_thr : ℝ) ≤ (n : ℝ) := by exact_mod_cast hGn
  have hlogG_nn : 0 ≤ Real.log (G_thr : ℝ) := Real.log_nonneg hG1R
  have hlog2_le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hM_ge_L : L + 1 ≤ (M : ℝ) := by
    have : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    push_cast [M]; linarith
  have hM_le : (M : ℝ) ≤ L + 2 := by
    have : (Nat.ceil L : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
    push_cast [M]; linarith
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_le3L : (M : ℝ) ≤ 3 * L := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlogM_le : Real.log (M : ℝ) ≤ ℓ := Real.log_le_log hMpos hM_le
  -- Bound 2 * max 1 uCard ≤ (n + 3)^4
  have h2u_le : (2 * max 1 uCard : ℝ) ≤ ((n : ℝ) + 3) ^ 4 := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have huR : (uCard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) := by exact_mod_cast huCard
    have hmax : (max 1 uCard : ℝ) ≤ 2 * (n : ℝ) ^ 2 + 4 * (n : ℝ) :=
      max_le (by nlinarith) huR
    have hpoly : 2 * (2 * (n : ℝ) ^ 2 + 4 * (n : ℝ)) ≤ ((n : ℝ) + 3) ^ 4 := by
      have hexp : ((n : ℝ) + 3) ^ 4 =
          (n : ℝ) ^ 4 + 12 * (n : ℝ) ^ 3 + 54 * (n : ℝ) ^ 2 + 108 * (n : ℝ) + 81 := by ring
      have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
      have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      linarith
    have hmax' : (2 * max 1 uCard : ℝ) = 2 * max (1 : ℝ) (uCard : ℝ) := by
      simp [Nat.cast_max]
    linarith
  have hclogU : (Nat.clog 2 (2 * max 1 uCard) : ℝ) ≤ 10 * (M : ℝ) := by
    have h1 := nat_clog2_le_two_log_add_two (m := 2 * max 1 uCard) (by omega)
    have h2 : Real.log ((2 * max 1 uCard : ℕ) : ℝ) ≤ Real.log (((n : ℝ) + 3) ^ 4) := by
      apply Real.log_le_log (by positivity)
      simpa [Nat.cast_max] using h2u_le
    rw [Real.log_pow] at h2
    have h2' : Real.log ((2 * max 1 uCard : ℕ) : ℝ) ≤ 4 * L := by
      simpa [L, logScale] using h2
    linarith
  have hk_le : (k : ℝ) ≤ 11 * (M : ℝ) := by
    have hmono : Nat.clog 2 (2 * uCard) ≤ Nat.clog 2 (2 * max 1 uCard) :=
      Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (le_max_right 1 uCard))
    have hmonoR : (Nat.clog 2 (2 * uCard) : ℝ) ≤ (Nat.clog 2 (2 * max 1 uCard) : ℝ) := by
      exact_mod_cast hmono
    push_cast [k]; linarith
  have hlogU_le : (Nat.log 2 uCard : ℝ) ≤ 9 * (M : ℝ) := by
    by_cases hu0 : uCard = 0
    · subst hu0; simp
    · have h1 := nat_log2_le_two_log_add_one (m := uCard) (by omega)
      have h2 : Real.log (uCard : ℝ) ≤ Real.log (((n : ℝ) + 3) ^ 4) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < uCard))
        have huR : (uCard : ℝ) ≤ ((2 * max 1 uCard : ℕ) : ℝ) := by
          exact_mod_cast (show uCard ≤ 2 * max 1 uCard by omega)
        have h2u' : ((2 * max 1 uCard : ℕ) : ℝ) ≤ ((n : ℝ) + 3) ^ 4 := by
          simpa [Nat.cast_max] using h2u_le
        linarith
      rw [Real.log_pow] at h2
      have h2' : Real.log (uCard : ℝ) ≤ 4 * L := by simpa [L, logScale] using h2
      linarith
  have hlogL_le : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hqR : (q : ℝ) = 128 * (G_thr : ℝ) * (M : ℝ) := by push_cast [q]; ring
  -- 1. Light shrinkage
  have hPart1 : 2 * (G_thr : ℝ) * (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) ≤ (q : ℝ) := by
    have hprod_le : ((384 * k * q : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 23) * ((n : ℝ) + 3) * L ^ 2 := by
      push_cast; rw [hqR]
      have h1 : (384 : ℝ) * (k : ℝ) ≤ 384 * (11 * (M : ℝ)) := by linarith
      have h2 : (128 : ℝ) * (G_thr : ℝ) * (M : ℝ) ≤ 128 * ((n : ℝ) + 3) * (M : ℝ) := by
        have hGn3 : (G_thr : ℝ) ≤ (n : ℝ) + 3 := by linarith
        nlinarith
      have h3 : (384 : ℝ) * (k : ℝ) * (128 * (G_thr : ℝ) * (M : ℝ)) ≤
          (384 * (11 * (M : ℝ))) * (128 * ((n : ℝ) + 3) * (M : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have hM2 : (M : ℝ) * (M : ℝ) ≤ 9 * L ^ 2 := by
        have := mul_le_mul hM_le3L hM_le3L (by positivity) (by positivity); linarith
      have h4 : (384 * (11 * (M : ℝ))) * (128 * ((n : ℝ) + 3) * (M : ℝ)) =
          (384 * 11 * 128) * ((n : ℝ) + 3) * ((M : ℝ) * (M : ℝ)) := by ring
      have h5 : (384 * 11 * 128 : ℝ) * ((n : ℝ) + 3) * ((M : ℝ) * (M : ℝ)) ≤
          (384 * 11 * 128) * ((n : ℝ) + 3) * (9 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hM2 (by positivity)
      have h6 : (384 * 11 * 128 * 9 : ℝ) ≤ (2 : ℝ) ^ 23 := by norm_num
      have h7 : (384 * 11 * 128 * 9 : ℝ) * (((n : ℝ) + 3) * L ^ 2) ≤
          ((2 : ℝ) ^ 23) * (((n : ℝ) + 3) * L ^ 2) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      linarith
    have hH1 : harmonicSum (384 * k * q) ≤ 27 * (M : ℝ) := by
      have hpos : 0 < 384 * k * q := by
        have hkpos : 1 ≤ k := by omega
        have hMposN : 1 ≤ M := by omega
        have hqpos : 1 ≤ q := Nat.mul_pos (Nat.mul_pos (by omega) hG1) hMposN
        exact Nat.mul_pos (Nat.mul_pos (by omega) hkpos) hqpos
      have hle := harmonicSum_le_one_add_log hpos
      have hlog_le : Real.log ((384 * k * q : ℕ) : ℝ) ≤
          Real.log (((2 : ℝ) ^ 23) * ((n : ℝ) + 3) * L ^ 2) :=
        Real.log_le_log (by exact_mod_cast hpos) hprod_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog_le
      have hlog_le' : Real.log ((384 * k * q : ℕ) : ℝ) ≤ 23 * Real.log 2 + L + 2 * Real.log L := by
        simpa [L, logScale] using hlog_le
      linarith
    have hH2 : harmonicSum G_thr ≤ 2 * (M : ℝ) := by
      have hle := harmonicSum_le_one_add_log (by omega : 0 < G_thr)
      have hlog_le : Real.log (G_thr : ℝ) ≤ L := Real.log_le_log hGpos (by linarith)
      linarith
    rw [hqR]
    have hsum : 1 + harmonicSum (384 * k * q) + harmonicSum G_thr ≤ 30 * (M : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * (G_thr : ℝ) by positivity)
    linarith
  -- Bound B
  have hclogQ : (Nat.clog 2 (2 * q) : ℝ) ≤ 26 * (M : ℝ) := by
    have hqpos : 1 ≤ q := Nat.mul_pos (Nat.mul_pos (by omega) hG1) (by omega)
    have h1 := nat_clog2_le_two_log_add_two (m := 2 * q) (by omega)
    have h2q_le : ((2 * q : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 10) * ((n : ℝ) + 3) * L := by
      push_cast; rw [hqR]
      have hGn3 : (G_thr : ℝ) ≤ (n : ℝ) + 3 := by linarith
      have hstep1 : (G_thr : ℝ) * (M : ℝ) ≤ ((n : ℝ) + 3) * (3 * L) :=
        mul_le_mul hGn3 hM_le3L (by positivity) (by positivity)
      have hstep2 : (2 : ℝ) * (128 * ((G_thr : ℝ) * (M : ℝ))) ≤
          2 * (128 * (((n : ℝ) + 3) * (3 * L))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep1 (by positivity)) (by positivity)
      have hcoef : (2 * 128 * 3 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      have hstep3 : (2 * 128 * 3 : ℝ) * (((n : ℝ) + 3) * L) ≤
          ((2 : ℝ) ^ 10) * (((n : ℝ) + 3) * L) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith
    have hlog_le : Real.log ((2 * q : ℕ) : ℝ) ≤ Real.log (((2 : ℝ) ^ 10) * ((n : ℝ) + 3) * L) :=
      Real.log_le_log (by positivity) h2q_le
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hlog_le' : Real.log ((2 * q : ℕ) : ℝ) ≤ 10 * Real.log 2 + L + Real.log L := by
      simpa [L, logScale] using hlog_le
    linarith
  have hB_le : (B : ℝ) ≤ ((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2 := by
    have hpar : ((Nat.clog 2 (2 * max 1 uCard) + Nat.clog 2 (2 * max 1 uCard) +
        Nat.clog 2 (2 * q) + 4 : ℕ) : ℝ) ≤ 48 * (M : ℝ) := by
      push_cast; linarith
    have hBR : (B : ℝ) = 128 * (q : ℝ) *
        ((Nat.clog 2 (2 * max 1 uCard) + Nat.clog 2 (2 * max 1 uCard) +
          Nat.clog 2 (2 * q) + 4 : ℕ) : ℝ) := by
      dsimp only [B]; push_cast; ring
    rw [hBR, hqR]
    have hstep1 := mul_le_mul_of_nonneg_left hpar
      (show (0 : ℝ) ≤ 128 * (128 * (G_thr : ℝ) * (M : ℝ)) by positivity)
    have hcoef : (128 * 128 * 48 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
    have hstep2 : (128 * 128 * 48 : ℝ) * ((G_thr : ℝ) * (M : ℝ) ^ 2) ≤
        ((2 : ℝ) ^ 20) * ((G_thr : ℝ) * (M : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hring : 128 * (128 * (G_thr : ℝ) * (M : ℝ)) * (48 * (M : ℝ)) =
        (128 * 128 * 48 : ℝ) * ((G_thr : ℝ) * (M : ℝ) ^ 2) := by ring
    linarith
  -- 2. OPT harmonic bound
  have hPart2 : harmonicSum optCap ≤ 60 * (Real.log (G_thr : ℝ) + ℓ) := by
    by_cases hopt0 : optCap = 0
    · rw [hopt0]; simp [harmonicSum]; linarith
    · have hle := harmonicSum_le_one_add_log (by omega : 0 < optCap)
      have hopt_le : (optCap : ℝ) ≤ ((2 : ℝ) ^ 32) * (G_thr : ℝ) * (M : ℝ) ^ 3 := by
        have hfac : ((192 * k + Nat.log 2 uCard : ℕ) : ℝ) ≤ ((2 : ℝ) ^ 12) * (M : ℝ) := by
          push_cast; linarith
        have hoptR : (optCap : ℝ) = ((192 * k + Nat.log 2 uCard : ℕ) : ℝ) * (B : ℝ) := by
          dsimp only [optCap]; push_cast; ring
        rw [hoptR]
        have hstep : ((192 * k + Nat.log 2 uCard : ℕ) : ℝ) * (B : ℝ) ≤
            (((2 : ℝ) ^ 12) * (M : ℝ)) * (((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2) :=
          mul_le_mul hfac hB_le (Nat.cast_nonneg _) (by positivity)
        have hring : (((2 : ℝ) ^ 12) * (M : ℝ)) * (((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2) =
            ((2 : ℝ) ^ 32) * (G_thr : ℝ) * (M : ℝ) ^ 3 := by ring
        linarith
      have hlog_le : Real.log (optCap : ℝ) ≤ Real.log (((2 : ℝ) ^ 32) * (G_thr : ℝ) * (M : ℝ) ^ 3) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < optCap)) hopt_le
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog_le
      have hlog_le' : Real.log (optCap : ℝ) ≤
          32 * Real.log 2 + Real.log (G_thr : ℝ) + 3 * Real.log (M : ℝ) := by
        simpa using hlog_le
      linarith
  -- Bound avgA ≤ 2^36 * G_thr * M^4
  have havgA_le : avgA ≤ ((2 : ℝ) ^ 36) * (G_thr : ℝ) * (M : ℝ) ^ 4 := by
    have h1 : avgA ≤ 384 * (k : ℝ) * (B : ℝ) * (1 + (Nat.log 2 uCard : ℝ)) := by
      dsimp only [avgA]
      have hkB0 : (0 : ℝ) ≤ (k : ℝ) * (B : ℝ) := by positivity
      linarith
    have hkB : 384 * (k : ℝ) * (B : ℝ) ≤
        384 * (11 * (M : ℝ)) * (((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2) :=
      mul_le_mul (by linarith) hB_le (Nat.cast_nonneg _) (by positivity)
    have hlu1 : 1 + (Nat.log 2 uCard : ℝ) ≤ 10 * (M : ℝ) := by linarith
    have h2 : 384 * (k : ℝ) * (B : ℝ) * (1 + (Nat.log 2 uCard : ℝ)) ≤
        (384 * (11 * (M : ℝ)) * (((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2)) * (10 * (M : ℝ)) :=
      mul_le_mul hkB hlu1 (by positivity) (by positivity)
    have hcoef : (384 * 11 * 10 * (2 : ℝ) ^ 20) ≤ (2 : ℝ) ^ 36 := by norm_num
    have hstep : (384 * 11 * 10 * (2 : ℝ) ^ 20) * ((G_thr : ℝ) * (M : ℝ) ^ 4) ≤
        ((2 : ℝ) ^ 36) * ((G_thr : ℝ) * (M : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hring : (384 * (11 * (M : ℝ)) * (((2 : ℝ) ^ 20) * (G_thr : ℝ) * (M : ℝ) ^ 2)) * (10 * (M : ℝ)) =
        (384 * 11 * 10 * (2 : ℝ) ^ 20) * ((G_thr : ℝ) * (M : ℝ) ^ 4) := by ring
    linarith
  -- 3. Band log bound
  have hPart3 : Real.log (1 + avgA / (G_thr : ℝ)) ≤ 60 * ℓ := by
    have havgA_nn : 0 ≤ avgA := by dsimp only [avgA]; positivity
    have hdiv : avgA / (G_thr : ℝ) ≤ ((2 : ℝ) ^ 36) * (M : ℝ) ^ 4 := by
      rw [div_le_iff₀ hGpos]; linarith
    have h1plus : 1 + avgA / (G_thr : ℝ) ≤ ((2 : ℝ) ^ 37) * (M : ℝ) ^ 4 := by
      have hM4 : (1 : ℝ) ≤ (M : ℝ) ^ 4 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
        exact one_le_pow₀ hM1
      have h236 : (1 : ℝ) ≤ ((2 : ℝ) ^ 36) * (M : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 36 := by norm_num
        have := mul_le_mul h1 hM4 (by positivity) (by positivity)
        linarith
      have hring : ((2 : ℝ) ^ 37) * (M : ℝ) ^ 4 = 2 * (((2 : ℝ) ^ 36) * (M : ℝ) ^ 4) := by ring
      linarith
    have hlog_le : Real.log (1 + avgA / (G_thr : ℝ)) ≤ Real.log (((2 : ℝ) ^ 37) * (M : ℝ) ^ 4) :=
      Real.log_le_log (by positivity) h1plus
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_le
    have hlog_le' : Real.log (1 + avgA / (G_thr : ℝ)) ≤ 37 * Real.log 2 + 4 * Real.log (M : ℝ) := by
      simpa using hlog_le
    linarith
  -- 4. Tail linear bound
  have hPart4 : avgA / ((G_thr : ℝ) * (M : ℝ) ^ 5) ≤ ((2 : ℝ) ^ 36) / L := by
    have h1 : avgA / ((G_thr : ℝ) * (M : ℝ) ^ 5) ≤ ((2 : ℝ) ^ 36) / (M : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hMpos]
      have hmul := mul_le_mul_of_nonneg_right havgA_le (le_of_lt hMpos)
      have hring : (((2 : ℝ) ^ 36) * (G_thr : ℝ) * (M : ℝ) ^ 4) * (M : ℝ) =
          ((2 : ℝ) ^ 36) * ((G_thr : ℝ) * (M : ℝ) ^ 5) := by ring
      linarith
    have h2 : ((2 : ℝ) ^ 36) / (M : ℝ) ≤ ((2 : ℝ) ^ 36) / L :=
      div_le_div_of_nonneg_left (by positivity) hLpos (by linarith)
    linarith
  exact ⟨hPart1, hPart2, hPart3, hPart4⟩

end ParamBounds

section ActiveLift

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Lift an original itinerary to an initial `ActiveStep` list by keeping `.heavy` steps and
wrapping each `.light` step as a singleton `.mov` step. -/
def origToActive {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh) :
    List (OrigStep N.Heavy N.Light) → List (ActiveStep N.U N.Heavy N.Light)
  | [] => []
  | .heavy h rev :: rest => .heavy h rev :: origToActive N rest
  | .light l rev :: rest =>
      .mov (if rev then N.lv l else N.lu l) (if rev then N.lu l else N.lv l) [.light l rev] ::
        origToActive N rest

lemma origToActive_isActiveChain {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh)
    {a b : N.U} {L : List (OrigStep N.Heavy N.Light)}
    (hch : IsOrigChain N.hu N.hv N.lu N.lv a b L) :
    IsActiveChain N.hu N.hv N.lu N.lv Finset.univ a b (origToActive N L) := by
  induction L generalizing a with
  | nil => exact ⟨hch, Finset.mem_univ _⟩
  | cons st rest ih =>
    rcases hch with ⟨hsrc, hrest⟩
    cases st with
    | heavy h rev =>
      cases rev
      · exact ⟨Finset.mem_univ _, hsrc, trivial, ih hrest⟩
      · exact ⟨Finset.mem_univ _, hsrc, trivial, ih hrest⟩
    | light l rev =>
      cases rev
      · exact ⟨Finset.mem_univ _, hsrc, ⟨rfl, rfl⟩, ih hrest⟩
      · exact ⟨Finset.mem_univ _, hsrc, ⟨rfl, rfl⟩, ih hrest⟩

lemma origToActive_movHeavyCount {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh) (h : N.Heavy) (L : List (OrigStep N.Heavy N.Light)) :
    movHeavyCount h (origToActive N L) = 0 := by
  induction L with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | heavy h' rev => simpa [origToActive, movHeavyCount] using ih
    | light l rev => simpa [origToActive, movHeavyCount, OrigStep.usesHeavy] using ih

lemma origToActive_movLightMultiplicity {G : ShapleyNetworkGame V Player} {σ τ : G.Profile}
    {thresh : ℕ} (N : CompressedNetwork G σ τ thresh) (l : N.Light)
    (L : List (OrigStep N.Heavy N.Light)) :
    movLightMultiplicity l (origToActive N L) =
      L.countP (fun s ↦ decide (s = .light l false ∨ s = .light l true)) := by
  induction L with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | heavy h' rev =>
      simp [origToActive, movLightMultiplicity, ih]
    | light l' rev =>
      simp only [origToActive, movLightMultiplicity, List.countP_cons, OrigStep.usesLight,
        List.countP_nil, ih]
      by_cases hEq : l' = l
      · subst hEq; cases rev <;> simp [Nat.add_comm]
      · simp [hEq]

lemma origToActive_directHeavyCount {G : ShapleyNetworkGame V Player} {σ τ : G.Profile}
    {thresh : ℕ} (N : CompressedNetwork G σ τ thresh) (h : N.Heavy)
    (L : List (OrigStep N.Heavy N.Light)) :
    directHeavyCount h (origToActive N L) =
      L.countP (fun s ↦ decide (s = .heavy h false ∨ s = .heavy h true)) := by
  induction L with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | heavy h' rev =>
      simp only [origToActive, directHeavyCount, List.countP_cons, ih]
      by_cases hEq : h' = h
      · subst hEq; cases rev <;> simp [Nat.add_comm]
      · simp [hEq]
    | light l rev =>
      simp [origToActive, directHeavyCount, ih]

/-- Realize a walk in an abstract graph `H` on `U` into `G.graph` using per-edge witnesses. -/
lemma walk_realize_in_graph {U : Type*} {H : SimpleGraph U}
    {G : ShapleyNetworkGame V Player} (portRep : U → V)
    (Pred : Sym2 U → Sym2 V → Prop)
    {u v : U} (p : H.Walk u v)
    (hstep : ∀ {x y : U}, s(x, y) ∈ p.edges →
      ∃ w : G.graph.Walk (portRep x) (portRep y),
        ∀ e' ∈ w.edges, 0 < G.cost e' → Pred s(x, y) e') :
    ∃ w : G.graph.Walk (portRep u) (portRep v),
      ∀ e' ∈ w.edges, 0 < G.cost e' → ∃ c ∈ p.edges, Pred c e' := by
  induction p with
  | nil => exact ⟨Walk.nil, fun _ he ↦ by simp at he⟩
  | cons hadj rest ih =>
    obtain ⟨w₁, hw₁⟩ := hstep (by rw [Walk.edges_cons]; exact List.mem_cons_self ..)
    obtain ⟨w₂, hw₂⟩ := ih (fun h ↦ hstep (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ h))
    refine ⟨w₁.append w₂, fun e' he' hpos ↦ ?_⟩
    rw [Walk.edges_append, List.mem_append] at he'
    rcases he' with h1 | h2
    · exact ⟨_, List.mem_cons_self .., hw₁ e' h1 hpos⟩
    · obtain ⟨c, hc, hP⟩ := hw₂ e' h2 hpos
      exact ⟨c, List.mem_cons_of_mem _ hc, hP⟩

/-- Realize an `IsActiveChain` list in `G.graph` by keeping direct `.heavy` steps and replacing
every `.mov` step with a given routed walk. -/
lemma activeChain_realize_walk {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh)
    {W : Finset N.U} {a b : N.U} (L : List (ActiveStep N.U N.Heavy N.Light))
    (hch : IsActiveChain N.hu N.hv N.lu N.lv W a b L)
    (Pred : Fin L.length → Sym2 V → Prop)
    (hmov : ∀ (j : Fin L.length), (L.get j).isMov = true →
      ∃ w : G.graph.Walk (N.portRep ((L.get j).src N.hu N.hv))
          (N.portRep ((L.get j).dst N.hu N.hv)),
        ∀ e' ∈ w.edges, 0 < G.cost e' → Pred j e') :
    ∃ w : G.graph.Walk (N.portRep a) (N.portRep b),
      ∀ e' ∈ w.edges, 0 < G.cost e' →
        (∃ h rev, ActiveStep.heavy h rev ∈ L ∧ e' ∈ N.heavyEdges h) ∨
        (∃ j : Fin L.length, (L.get j).isMov = true ∧ Pred j e') := by
  induction L generalizing a with
  | nil =>
    cases hch.1
    exact ⟨Walk.nil, fun _ he ↦ by simp at he⟩
  | cons st rest ih =>
    rcases hch with ⟨_, hsrc, _, hrest⟩
    obtain ⟨wRest, hwRest⟩ := ih hrest (fun j e' ↦ Pred j.succ e')
      (fun j hj ↦ hmov j.succ hj)
    cases st with
    | heavy h rev =>
      obtain ⟨w₁, hw₁⟩ := origStep_walk N (.heavy h rev)
      have hsrc' : (OrigStep.heavy h rev : OrigStep N.Heavy N.Light).src N.hu N.hv N.lu N.lv = a := by
        cases rev <;> exact hsrc
      have hdst' : (OrigStep.heavy h rev : OrigStep N.Heavy N.Light).dst N.hu N.hv N.lu N.lv =
          (ActiveStep.heavy h rev : ActiveStep N.U N.Heavy N.Light).dst N.hu N.hv := by
        cases rev <;> rfl
      let w₁' : G.graph.Walk (N.portRep a)
          (N.portRep ((ActiveStep.heavy h rev : ActiveStep N.U N.Heavy N.Light).dst N.hu N.hv)) :=
        (w₁.copy (congrArg N.portRep hsrc') (congrArg N.portRep hdst'))
      refine ⟨w₁'.append wRest, fun e' he' hpos ↦ ?_⟩
      rw [Walk.edges_append, List.mem_append] at he'
      rcases he' with h1 | h2
      · have h1' : e' ∈ w₁.edges := by simpa [w₁', Walk.edges_copy] using h1
        exact Or.inl ⟨h, rev, List.mem_cons_self .., hw₁ e' h1' hpos⟩
      · rcases hwRest e' h2 hpos with ⟨h', rev', hmem, heh⟩ | ⟨j, hj, hP⟩
        · exact Or.inl ⟨h', rev', List.mem_cons_of_mem _ hmem, heh⟩
        · exact Or.inr ⟨j.succ, hj, hP⟩
    | mov u v orig =>
      have hu : u = a := hsrc
      subst hu
      obtain ⟨w₁, hw₁⟩ := hmov ⟨0, Nat.zero_lt_succ _⟩ rfl
      refine ⟨w₁.append wRest, fun e' he' hpos ↦ ?_⟩
      rcases List.mem_append.mp ((Walk.edges_append w₁ wRest) ▸ he') with h1 | h2
      · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, hw₁ e' h1 hpos⟩
      · rcases hwRest e' h2 hpos with ⟨h', rev', hmem, heh⟩ | ⟨j, hj, hP⟩
        · exact Or.inl ⟨h', rev', List.mem_cons_of_mem _ hmem, heh⟩
        · exact Or.inr ⟨j.succ, hj, hP⟩

end ActiveLift

section DeviationConstruction

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

/-- Helper: count of elements in a list satisfying `p` is equal to the cardinality of the filtered
`Fin L.length`. -/
lemma list_countP_eq_card_fin_filter {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = (Finset.univ.filter fun j : Fin L.length ↦ p (L.get j) = true).card := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.countP_cons, ih]
    let S := Finset.univ.filter fun j : Fin (x :: rest).length ↦ p ((x :: rest).get j) = true
    let S0 := S.filter fun j ↦ j.val = 0
    let Spos := S.filter fun j ↦ j.val ≠ 0
    have hpart : S.card = S0.card + Spos.card := by
      dsimp only [S0, Spos]
      exact (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun j : Fin (x :: rest).length ↦ j.val = 0)).symm
    have hSpos : Spos.card = (Finset.univ.filter fun j : Fin rest.length ↦ p (rest.get j) = true).card := by
      apply Finset.card_bij (fun j hj ↦ j.pred (fun h0 ↦
        (Finset.mem_filter.mp hj).2 (congrArg Fin.val h0)))
      · intro j hj
        have hj1 := (Finset.mem_filter.mp hj).1
        have hj2 := (Finset.mem_filter.mp hj).2
        have hget : rest.get (j.pred (fun h0 ↦ hj2 (congrArg Fin.val h0))) = (x :: rest).get j := by
          cases j using Fin.cases with
          | zero => exact absurd rfl hj2
          | succ k => simp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hget]; exact (Finset.mem_filter.mp hj1).2⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        cases j₁ using Fin.cases with
        | zero => exact absurd rfl h1
        | succ k₁ =>
          cases j₂ using Fin.cases with
          | zero => exact absurd rfl h2
          | succ k₂ =>
            simp only [Fin.pred_succ] at heq
            exact congrArg Fin.succ heq
      · intro k hk
        refine ⟨k.succ, ?_, by simp⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, Nat.succ_ne_zero k.val⟩
    have hS0 : S0.card = if p x = true then 1 else 0 := by
      by_cases hpx : p x = true
      · rw [ite_eq_left hpx]
        have hEq : S0 = {⟨0, Nat.zero_lt_succ _⟩} := by
          ext j
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hj0⟩; exact Fin.ext hj0
          · rintro rfl; exact ⟨by simpa using hpx, rfl⟩
        rw [hEq, Finset.card_singleton]
      · rw [ite_eq_right hpx]
        have hEq : S0 = ∅ := by
          ext j
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hpj hj0
          have : j = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hj0
          subst this
          exact hpx (by simpa using hpj)
        rw [hEq, Finset.card_empty]
    rw [hpart, hS0, hSpos]
    cases hpx : p x <;> simp [Nat.add_comm]

/-- Helper: `∑_{i ∈ s} L_i.countP p` equals the cardinality of the sigma type of matching indices. -/
lemma sum_countP_eq_card_sigma {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (L : ι → List α) (p : α → Bool) :
    (∑ i ∈ s, (L i).countP p) =
      Fintype.card (Σ i : s, {j : Fin (L i.1).length // p ((L i.1).get j) = true}) := by
  rw [Fintype.card_sigma]
  have h1 : ∀ i : s,
      Fintype.card {j : Fin (L i.1).length // p ((L i.1).get j) = true} = (L i.1).countP p := by
    intro i
    rw [Fintype.card_subtype, list_countP_eq_card_fin_filter]
  simp_rw [h1]
  exact (Finset.sum_attach s (fun i ↦ (L i).countP p)).symm

/-- Helper: `(L.map f).sum = ∑ j : Fin L.length, f (L.get j)`. -/
lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ j : Fin L.length, f (L.get j) := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simpa [List.length_cons] using
      (Fin.sum_univ_succ (fun j : Fin (rest.length + 1) ↦ f ((x :: rest).get j))).symm

/-- Helper: summing fiber cardinalities over crossing non-diagonal `Sym2` edges equals the
cardinality of all elements whose image crosses `A`. -/
lemma sum_nonDiagSym2_card_filter {U α : Type*} [Fintype U] [DecidableEq U] [Fintype α]
    (A : Finset U) (f : α → Sym2 U) (P : α → Prop) [DecidablePred P] :
    (∑ e ∈ nonDiagSym2 U, if sym2Crosses A e then
      (Finset.univ.filter fun a : α ↦ P a ∧ f a = e).card else 0) =
    (Finset.univ.filter fun a : α ↦ P a ∧ sym2Crosses A (f a)).card := by
  classical
  rw [← Finset.sum_filter, ← Finset.card_biUnion]
  · congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨_, hcr⟩, hPa, rfl⟩; exact ⟨hPa, hcr⟩
    · rintro ⟨hPa, hcr⟩
      refine ⟨f a, ⟨?_, hcr⟩, hPa, rfl⟩
      rw [nonDiagSym2, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      revert hcr
      refine Sym2.ind (fun x y hcr ↦ ?_) (f a)
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      simp [sym2Crosses_mk] at hcr
  · intro e₁ _ e₂ _ hne
    exact Finset.disjoint_left.mpr fun a h1 h2 ↦
      hne (((Finset.mem_filter.mp h1).2.2).symm.trans (Finset.mem_filter.mp h2).2.2)

set_option maxHeartbeats 1600000 in
/-- Construct the `q`-colored family of deviation profiles `σ_dev : Fin q → G.Profile` on a
compressed port network `N`, together with the per-edge load bounds. -/
theorem exists_colored_deviations
    {G : ShapleyNetworkGame V Player} {σ τ : G.Profile} {thresh : ℕ}
    (N : CompressedNetwork G σ τ thresh)
    (hU_ne : (Finset.univ : Finset N.U).Nonempty)
    (q B : ℕ) (hq : 1 ≤ q)
    (hB : 128 * q * (Nat.clog 2 (2 * max 1 (Fintype.card N.U)) +
      Nat.clog 2 (2 * max 1 (Fintype.card N.U)) +
      Nat.clog 2 (2 * q) + 4) ≤ B) :
    let k := Nat.clog 2 (2 * Fintype.card N.U) + 1
    let optCap := (192 * k + Nat.log 2 (Fintype.card N.U)) * B
    let optInd : Sym2 V → ℕ := fun e ↦ if ∃ o : N.Opt, e ∈ N.optEdges o then optCap else 0
    ∃ (σ_dev : Fin q → G.Profile)
      (cLight : Fin q → N.Light → ℕ)
      (dHeavy : Fin q → N.Heavy → ℕ),
      (∀ l : N.Light, ∑ r : Fin q, cLight r l ≤ N.lightLoad l) ∧
      (∀ h : N.Heavy, ∑ r : Fin q, dHeavy r h ≤ B * Nat.log 2 (Fintype.card N.U)) ∧
      (∀ (r : Fin q) (l : N.Light), ∀ e ∈ N.lightEdges l,
        G.edgeLoad (σ_dev r) e ≤ 384 * k * q * cLight r l + optInd e) ∧
      (∀ (r : Fin q) (h : N.Heavy), ∀ e ∈ N.heavyEdges h,
        G.edgeLoad (σ_dev r) e ≤ N.heavyLoad h + (192 * k * B + 384 * k * q * dHeavy r h) + optInd e) ∧
      (∀ (r : Fin q), ∀ e ∈ posEdges G, G.edgeLoad σ e = 0 →
        G.edgeLoad (σ_dev r) e ≤ optInd e) := by
  classical
  intro k optCap optInd
  -- Step 1: Build initial active itineraries and run SparseCut decomposition
  let initItin : Player → List (ActiveStep N.U N.Heavy N.Light) :=
    fun i ↦ origToActive N (N.eqItin i)
  have hinit_chain : ∀ i ∈ (Finset.univ : Finset Player),
      IsActiveChain N.hu N.hv N.lu N.lv Finset.univ (N.src i) (N.dst i) (initItin i) :=
    fun i _ ↦ origToActive_isActiveChain N (N.eq_chain i)
  have hopt_chain : ∀ i ∈ (Finset.univ : Finset Player),
      IsOptChain N.ou N.ov Finset.univ (N.src i) (N.dst i) (N.optItin i) :=
    fun i _ ↦ N.opt_chain i
  obtain ⟨sc⟩ := exists_sparseCutOutput N.hu N.hv N.lu N.lv N.ou N.ov N.src N.dst N.optItin
    B Finset.univ hU_ne Finset.univ initItin hinit_chain hopt_chain
  -- Step 2: Index leaves and movable steps
  let LeafIdx := Fin sc.leaves.length
  let leaf : LeafIdx → LeafRegion N.U Player N.Heavy N.Light := fun ℓ ↦ sc.leaves.get ℓ
  let V_leaf : LeafIdx → Finset N.U := fun ℓ ↦ (leaf ℓ).verts
  have hleaf_mem : ∀ ℓ : LeafIdx, leaf ℓ ∈ sc.leaves := fun ℓ ↦ List.get_mem _ _
  have hleaf_disj : ∀ ℓ₁ ℓ₂ : LeafIdx, ℓ₁ ≠ ℓ₂ → Disjoint (V_leaf ℓ₁) (V_leaf ℓ₂) := by
    intro ℓ₁ ℓ₂ hne
    have hpw := List.pairwise_iff_get.mp sc.leaves_disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw ℓ₁ ℓ₂ hlt
    · exact (hpw ℓ₂ ℓ₁ hgt).symm
  have hleaf_players_disj : ∀ ℓ₁ ℓ₂ : LeafIdx, ℓ₁ ≠ ℓ₂ →
      Disjoint (leaf ℓ₁).players (leaf ℓ₂).players := by
    intro ℓ₁ ℓ₂ hne
    have hpw := List.pairwise_iff_get.mp sc.leaves_players_disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpw ℓ₁ ℓ₂ hlt
    · exact (hpw ℓ₂ ℓ₁ hgt).symm
  have hLeaf_card : Fintype.card LeafIdx ≤ Fintype.card N.U := by
    rw [Fintype.card_fin]
    have hne : ∀ S ∈ sc.leaves.map LeafRegion.verts, S.Nonempty := by
      intro S hS
      obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hS
      exact sc.leaves_nonempty ℓ hℓ
    have hdj : (sc.leaves.map LeafRegion.verts).Pairwise Disjoint :=
      List.pairwise_map.mpr sc.leaves_disj
    have := length_le_card_of_pairwise_disjoint_nonempty _ hne hdj
    simpa using this
  -- Movable step index type across all leaves
  let MovIdx := Σ (ℓ : LeafIdx) (i : {i : Player // i ∈ (leaf ℓ).players}),
    {j : Fin ((leaf ℓ).itin i.1).length // (((leaf ℓ).itin i.1).get j).isMov = true}
  let stepOf : MovIdx → ActiveStep N.U N.Heavy N.Light :=
    fun m ↦ ((leaf m.1).itin m.2.1.1).get m.2.2.1
  let u_mov : MovIdx → N.U := fun m ↦ (stepOf m).src N.hu N.hv
  let v_mov : MovIdx → N.U := fun m ↦ (stepOf m).dst N.hu N.hv
  let orig_mov : MovIdx → List (OrigStep N.Heavy N.Light) := fun m ↦
    match stepOf m with | .heavy _ _ => [] | .mov _ _ orig => orig
  have hmov_spec : ∀ m : MovIdx,
      u_mov m ∈ V_leaf m.1 ∧ v_mov m ∈ V_leaf m.1 ∧
      IsOrigChain N.hu N.hv N.lu N.lv (u_mov m) (v_mov m) (orig_mov m) := by
    intro m
    have hch := sc.leaf_chain (leaf m.1) (hleaf_mem m.1) m.2.1.1 m.2.1.2
    have hmem : stepOf m ∈ (leaf m.1).itin m.2.1.1 := List.get_mem _ _
    have ⟨h1, h2, hval⟩ := isActiveChain_step_mem hch hmem
    refine ⟨h1, h2, ?_⟩
    cases hst : stepOf m with
    | heavy _ _ =>
      have hmov : (stepOf m).isMov = true := m.2.2.2
      rw [hst] at hmov; simp [ActiveStep.isMov] at hmov
    | mov u v orig =>
      rw [hst] at hval
      simpa [u_mov, v_mov, orig_mov, hst, ActiveStep.src, ActiveStep.dst, ValidActiveStep] using hval
  have hmov_in_leaf_iff : ∀ (m : MovIdx) (ℓ : LeafIdx),
      (u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ) ↔ m.1 = ℓ := by
    intro m ℓ
    constructor
    · rintro ⟨hu, _⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hleaf_disj m.1 ℓ hne) (hmov_spec m).1 hu
    · rintro rfl
      exact ⟨(hmov_spec m).1, (hmov_spec m).2.1⟩
  -- Fixed capacity per leaf
  let fixCap : LeafIdx → Sym2 N.U → ℕ := fun ℓ e ↦
    (Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).card +
    (Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).card
  have hfix_supp : ∀ (ℓ : LeafIdx) (x y : N.U), 0 < fixCap ℓ s(x, y) →
      x ∈ V_leaf ℓ ∧ y ∈ V_leaf ℓ := by
    intro ℓ x y hpos
    dsimp only [fixCap] at hpos
    by_cases h1 : 0 < (Finset.univ.filter fun h : N.Heavy ↦
        N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = s(x, y)).card
    · obtain ⟨h, hh⟩ := Finset.card_pos.mp h1
      obtain ⟨hu, hv, heq⟩ := (Finset.mem_filter.mp hh).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hv⟩
      · exact ⟨hv, hu⟩
    · have h2 : 0 < (Finset.univ.filter fun o : N.Opt ↦
          N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = s(x, y)).card := by omega
      obtain ⟨o, ho⟩ := Finset.card_pos.mp h2
      obtain ⟨ou, ov, heq⟩ := (Finset.mem_filter.mp ho).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ou, ov⟩
      · exact ⟨ov, ou⟩
  have hfix_sum : ∀ (ℓ : LeafIdx) (A : Finset N.U),
      (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then fixCap ℓ e else 0) =
      regionFixedCut N.hu N.hv N.ou N.ov (V_leaf ℓ) A := by
    intro ℓ A
    have hsplit : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then fixCap ℓ e else 0) =
        (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
          (Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).card else 0) +
        (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
          (Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).card else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp [fixCap]
    rw [hsplit]
    have hH := sum_nonDiagSym2_card_filter A (fun h : N.Heavy ↦ s(N.hu h, N.hv h))
      (fun h ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ)
    have hO := sum_nonDiagSym2_card_filter A (fun o : N.Opt ↦ s(N.ou o, N.ov o))
      (fun o ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ)
    have hH' : (Finset.univ.filter fun h : N.Heavy ↦ (N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ) ∧ sym2Crosses A s(N.hu h, N.hv h)).card =
        (Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ sym2Crosses A s(N.hu h, N.hv h)).card := by
      congr 1; ext h; simp [and_assoc]
    have hO' : (Finset.univ.filter fun o : N.Opt ↦ (N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ) ∧ sym2Crosses A s(N.ou o, N.ov o)).card =
        (Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ sym2Crosses A s(N.ou o, N.ov o)).card := by
      congr 1; ext o; simp [and_assoc]
    have hH2 : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
        (Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).card else 0) =
        (Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ sym2Crosses A s(N.hu h, N.hv h)).card := by
      rw [← hH', ← hH]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> [congr 1; rfl]
      ext h; simp [and_assoc]
    have hO2 : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
        (Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).card else 0) =
        (Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ sym2Crosses A s(N.ou o, N.ov o)).card := by
      rw [← hO', ← hO]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> [congr 1; rfl]
      ext o; simp [and_assoc]
    rw [hH2, hO2]
    rfl
  -- Match MovIdx filter with activeMovCut
  have hmov_cut_eq : ∀ (ℓ : LeafIdx) (A : Finset N.U),
      (Finset.univ.filter fun m : MovIdx ↦
        u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card =
      activeMovCut N.hu N.hv (leaf ℓ).players (leaf ℓ).itin A := by
    intro ℓ A
    have hpred : ∀ (i : Player) (st : ActiveStep N.U N.Heavy N.Light),
        (st.isMov = true ∧ sym2Crosses A s(st.src N.hu N.hv, st.dst N.hu N.hv)) ↔
        (match st with
          | .heavy _ _ => false
          | .mov u v _ => decide ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A))) = true := by
      intro i st
      cases st with
      | heavy _ _ => simp [ActiveStep.isMov]
      | mov u v orig => simp [ActiveStep.isMov, ActiveStep.src, ActiveStep.dst, sym2Crosses_mk]
    have hcut_eq : activeMovCut N.hu N.hv (leaf ℓ).players (leaf ℓ).itin A =
        ∑ i ∈ (leaf ℓ).players,
          ((leaf ℓ).itin i).countP (fun st ↦
            decide (st.isMov = true ∧ sym2Crosses A s(st.src N.hu N.hv, st.dst N.hu N.hv))) := by
      unfold activeMovCut
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      clear hmov_spec hmov_in_leaf_iff hfix_supp hfix_sum
      induction (leaf ℓ).itin i with
      | nil => rfl
      | cons st rest ih =>
        cases st with
        | heavy _ _ =>
          simp [crossingMovCount, ActiveStep.isMov, ih]
        | mov u v orig =>
          simp only [crossingMovCount, List.countP_cons, ActiveStep.isMov, ActiveStep.src,
            ActiveStep.dst, sym2Crosses_mk, true_and, ih]
          by_cases hc : (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)
          · simp [hc, Nat.add_comm]
          · simp [hc]
    rw [hcut_eq, sum_countP_eq_card_sigma]
    symm
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun ⟨i, ⟨j, hj⟩⟩ ↦
          ⟨⟨ℓ, i, ⟨j, (of_decide_eq_true hj).1⟩⟩, by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (hmov_in_leaf_iff ⟨ℓ, i, ⟨j, (of_decide_eq_true hj).1⟩⟩ ℓ).mpr rfl |>.1,
              (hmov_in_leaf_iff ⟨ℓ, i, ⟨j, (of_decide_eq_true hj).1⟩⟩ ℓ).mpr rfl |>.2,
              (of_decide_eq_true hj).2⟩⟩
        invFun := fun ⟨m, hm⟩ ↦
          have hm' := (Finset.mem_filter.mp hm).2
          have hℓeq : m.1 = ℓ := (hmov_in_leaf_iff m ℓ).mp ⟨hm'.1, hm'.2.1⟩
          ⟨⟨m.2.1.1, hℓeq ▸ m.2.1.2⟩,
           ⟨⟨m.2.2.1.1, by cases hℓeq; exact m.2.2.1.2⟩,
            by
              cases hℓeq
              exact decide_eq_true ⟨m.2.2.2, hm'.2.2⟩⟩⟩
        left_inv := by
          rintro ⟨⟨i, hi⟩, ⟨⟨j, hj_lt⟩, hj⟩⟩
          rfl
        right_inv := by
          rintro ⟨⟨ℓ', ⟨i, hi⟩, ⟨⟨j, hj_lt⟩, hj⟩⟩, hm⟩
          have hm' := (Finset.mem_filter.mp hm).2
          have hℓeq : ℓ' = ℓ := (hmov_in_leaf_iff ⟨ℓ', ⟨i, hi⟩, ⟨⟨j, hj_lt⟩, hj⟩⟩ ℓ).mp ⟨hm'.1, hm'.2.1⟩
          subst hℓeq
          rfl }
  -- Step 3: Cut-preserving coloring
  have hB' : 128 * q * (Nat.clog 2 (2 * max 1 (Fintype.card N.U)) +
      Nat.clog 2 (2 * max 1 (Fintype.card LeafIdx)) +
      Nat.clog 2 (2 * q) + 4) ≤ B := by
    have hmono : Nat.clog 2 (2 * max 1 (Fintype.card LeafIdx)) ≤
        Nat.clog 2 (2 * max 1 (Fintype.card N.U)) :=
      Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (max_le_max_left 1 hLeaf_card))
    exact le_trans (Nat.mul_le_mul_left _ (by omega)) hB
  obtain ⟨col, hcol⟩ := exists_cut_preserving_coloring q B hq hB' V_leaf fixCap hfix_supp
    u_mov v_mov (fun ℓ A hA hAne hAneV ↦ by
      rw [hfix_sum, hmov_cut_eq]
      exact sc.leaf_min_cut (leaf ℓ) (hleaf_mem ℓ) A hA hAne hAneV)
  -- Step 4: Bourgain integral routing for each leaf ℓ and color r
  let cap : LeafIdx → Fin q → Sym2 N.U → ℕ := fun ℓ r e ↦
    B * fixCap ℓ e +
    2 * q * (Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).card
  let MovInLeaf (ℓ : LeafIdx) := {m : MovIdx // m.1 = ℓ}
  have hcut_cond : ∀ (ℓ : LeafIdx) (r : Fin q),
      SatisfiesCutCondition (cap ℓ r) (fun m : MovInLeaf ℓ ↦ u_mov m.1) (fun m : MovInLeaf ℓ ↦ v_mov m.1) := by
    intro ℓ r A
    have hdem : (Finset.univ.filter fun m : MovInLeaf ℓ ↦ sym2Crosses A s(u_mov m.1, v_mov m.1)).card =
        (Finset.univ.filter fun m : MovIdx ↦
          u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card := by
      apply Finset.card_bij (fun m _ ↦ m.1)
      · intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((hmov_in_leaf_iff m.1 ℓ).mpr m.2).1,
          ((hmov_in_leaf_iff m.1 ℓ).mpr m.2).2,
          (Finset.mem_filter.mp hm).2⟩
      · intro m₁ _ m₂ _ heq; exact Subtype.ext heq
      · intro m hm
        have hm' := (Finset.mem_filter.mp hm).2
        have hℓeq : m.1 = ℓ := (hmov_in_leaf_iff m ℓ).mp ⟨hm'.1, hm'.2.1⟩
        exact ⟨⟨m, hℓeq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2.2⟩, rfl⟩
    have hcap_eq : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then cap ℓ r e else 0) =
        B * (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then fixCap ℓ e else 0) +
        2 * q * (Finset.univ.filter fun m : MovIdx ↦
          col m = r ∧ u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card := by
      have hsplit : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then cap ℓ r e else 0) =
          (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then B * fixCap ℓ e else 0) +
          (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
            2 * q * (Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).card
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> simp [cap]
      rw [hsplit]
      have h1 : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then B * fixCap ℓ e else 0) =
          B * (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then fixCap ℓ e else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      have h2 : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
            2 * q * (Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).card
            else 0) =
          2 * q * (Finset.univ.filter fun m : MovIdx ↦
            col m = r ∧ u_mov m ∈ V_leaf ℓ ∧ v_mov m ∈ V_leaf ℓ ∧ sym2Crosses A s(u_mov m, v_mov m)).card := by
        have hpull : (∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then
            2 * q * (Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).card
            else 0) =
            2 * q * (∑ e ∈ (nonDiagSym2 N.U).filter (sym2Crosses A),
              (Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).card) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hc : sym2Crosses A e <;> simp [hc]
        rw [hpull]
        congr 1
        rw [← Finset.card_biUnion]
        · congr 1
          ext m
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨e, ⟨_, hcr⟩, hcol_m, hℓm, rfl⟩
            exact ⟨hcol_m, ((hmov_in_leaf_iff m ℓ).mpr hℓm).1, ((hmov_in_leaf_iff m ℓ).mpr hℓm).2, hcr⟩
          · rintro ⟨hcol_m, hu, hv, hcr⟩
            refine ⟨s(u_mov m, v_mov m), ⟨?_, hcr⟩, hcol_m, (hmov_in_leaf_iff m ℓ).mp ⟨hu, hv⟩, rfl⟩
            rw [nonDiagSym2, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [Sym2.mk_isDiag_iff]
            intro heq; rw [heq] at hcr; simp [sym2Crosses_mk] at hcr
        · intro e₁ _ e₂ _ hne
          exact Finset.disjoint_left.mpr fun m h1 h2 ↦
            hne (((Finset.mem_filter.mp h1).2.2.2).symm.trans (Finset.mem_filter.mp h2).2.2.2)
      rw [h1, h2]
    have hnat : (Finset.univ.filter fun m : MovInLeaf ℓ ↦ sym2Crosses A s(u_mov m.1, v_mov m.1)).card ≤
        ∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then cap ℓ r e else 0 := by
      rw [hdem, hcap_eq]; exact hcol ℓ r A
    have hlhs_r : (∑ m : MovInLeaf ℓ, cutInd A (u_mov m.1) (v_mov m.1)) =
        ((Finset.univ.filter fun m : MovInLeaf ℓ ↦ sym2Crosses A s(u_mov m.1, v_mov m.1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hu : u_mov m.1 ∈ A <;> by_cases hv : v_mov m.1 ∈ A <;>
        simp [cutInd, sym2Crosses_mk, hu, hv]
    have hrhs_r : (∑ e ∈ nonDiagSym2 N.U, (cap ℓ r e : ℝ) * sym2CutInd A e) =
        ((∑ e ∈ nonDiagSym2 N.U, if sym2Crosses A e then cap ℓ r e else 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      refine Sym2.ind (fun x y ↦ ?_) e
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
        simp [sym2CutInd, cutInd, sym2Crosses_mk, hx, hy]
    rw [hlhs_r, hrhs_r]
    exact_mod_cast hnat
  -- Extract Bourgain routing paths for every (ℓ, r)
  have hroute : ∀ (ℓ : LeafIdx) (r : Fin q),
      ∃ P : ∀ m : MovInLeaf ℓ, (capGraph (cap ℓ r)).Path (u_mov m.1) (v_mov m.1),
        ∀ e : Sym2 N.U,
          (Finset.univ.filter fun m : MovInLeaf ℓ ↦ e ∈ simplePathEdges (P m)).card ≤
            192 * k * cap ℓ r e :=
    fun ℓ r ↦ exists_integral_routing (hcut_cond ℓ r)
  let P : ∀ (ℓ : LeafIdx) (r : Fin q) (m : MovInLeaf ℓ),
      (capGraph (cap ℓ r)).Path (u_mov m.1) (v_mov m.1) :=
    fun ℓ r ↦ (hroute ℓ r).choose
  have hP_load : ∀ (ℓ : LeafIdx) (r : Fin q) (e : Sym2 N.U),
      (Finset.univ.filter fun m : MovInLeaf ℓ ↦ e ∈ simplePathEdges (P ℓ r m)).card ≤
        192 * k * cap ℓ r e :=
    fun ℓ r ↦ (hroute ℓ r).choose_spec
  -- Step 5: Pigeonhole witness assignment for every (ℓ, r, e)
  let Wit := N.Heavy ⊕ N.Opt ⊕ MovIdx
  let witSet : LeafIdx → Fin q → Sym2 N.U → Finset Wit := fun ℓ r e ↦
    ((Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).map
      ⟨Sum.inl, Sum.inl_injective⟩) ∪
    ((Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).map
      ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩) ∪
    ((Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).map
      ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩)
  let witCap : Wit → ℕ
    | .inl _ => B
    | .inr (.inl _) => B
    | .inr (.inr _) => 2 * q
  have hwit_sum : ∀ (ℓ : LeafIdx) (r : Fin q) (e : Sym2 N.U),
      (∑ w ∈ witSet ℓ r e, witCap w) = cap ℓ r e := by
    intro ℓ r e
    have hd1 : Disjoint
        (((Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).map
          ⟨Sum.inl, Sum.inl_injective⟩) : Finset Wit)
        (((Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).map
          ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩) : Finset Wit) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
    have hd2 : Disjoint
        (((Finset.univ.filter fun h : N.Heavy ↦ N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ ∧ s(N.hu h, N.hv h) = e).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter fun o : N.Opt ↦ N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ ∧ s(N.ou o, N.ov o) = e).map
          ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩))
        ((Finset.univ.filter fun m : MovIdx ↦ col m = r ∧ m.1 = ℓ ∧ s(u_mov m, v_mov m) = e).map
          ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h2 with ⟨_, _, rfl⟩
      rcases h1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    dsimp only [witSet, cap, fixCap]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Function.comp_apply, witCap,
      Finset.sum_const, smul_eq_mul]
    ring
  have hassign_ex : ∀ (ℓ : LeafIdx) (r : Fin q) (e : Sym2 N.U),
      ∃ f : {m : MovInLeaf ℓ // e ∈ simplePathEdges (P ℓ r m)} → {w : Wit // w ∈ witSet ℓ r e},
        ∀ w : {w : Wit // w ∈ witSet ℓ r e},
          (Finset.univ.filter fun d : {m : MovInLeaf ℓ // e ∈ simplePathEdges (P ℓ r m)} ↦
            f d = w).card ≤ 192 * k * witCap w.1 := by
    intro ℓ r e
    let D := Finset.univ.filter fun m : MovInLeaf ℓ ↦ e ∈ simplePathEdges (P ℓ r m)
    have hcard : D.card ≤ 192 * k * ∑ w ∈ witSet ℓ r e, witCap w := by
      rw [hwit_sum]; exact hP_load ℓ r e
    obtain ⟨f, hf⟩ := pigeonhole_weighted_assign D (witSet ℓ r e) witCap (192 * k) hcard
    refine ⟨fun d ↦ f ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩, fun w ↦ ?_⟩
    have heq : (Finset.univ.filter fun d : {m : MovInLeaf ℓ // e ∈ simplePathEdges (P ℓ r m)} ↦
        f ⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩ = w).card =
        (Finset.univ.filter fun d : D ↦ f d = w).card := by
      apply Finset.card_bij (fun d _ ↦ (⟨d.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩ : D))
      · intro d hd; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
      · intro d₁ _ d₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro d hd
        exact ⟨⟨d.1, (Finset.mem_filter.mp d.2).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, Subtype.ext rfl⟩
    rw [heq]; convert hf w
  let assign : ∀ (ℓ : LeafIdx) (r : Fin q) (e : Sym2 N.U),
      {m : MovInLeaf ℓ // e ∈ simplePathEdges (P ℓ r m)} → {w : Wit // w ∈ witSet ℓ r e} :=
    fun ℓ r e ↦ (hassign_ex ℓ r e).choose
  have hassign_load : ∀ (ℓ : LeafIdx) (r : Fin q) (e : Sym2 N.U) (w : {w : Wit // w ∈ witSet ℓ r e}),
      (Finset.univ.filter fun d : {m : MovInLeaf ℓ // e ∈ simplePathEdges (P ℓ r m)} ↦
        assign ℓ r e d = w).card ≤ 192 * k * witCap w.1 :=
    fun ℓ r e ↦ (hassign_ex ℓ r e).choose_spec
  -- Step 6: Realize any witness `w ∈ witSet ℓ r e` between `x` and `y` with `s(x, y) = e`
  let witCovers : Wit → Sym2 V → Prop
    | .inl h, e' => e' ∈ N.heavyEdges h
    | .inr (.inl o), e' => e' ∈ N.optEdges o
    | .inr (.inr m'), e' =>
        (∃ h rev, OrigStep.heavy h rev ∈ orig_mov m' ∧ e' ∈ N.heavyEdges h) ∨
        (∃ l rev, OrigStep.light l rev ∈ orig_mov m' ∧ e' ∈ N.lightEdges l)
  have hwit_walk : ∀ (ℓ : LeafIdx) (r : Fin q) {x y : N.U} (w : Wit),
      w ∈ witSet ℓ r s(x, y) →
      ∃ walk : G.graph.Walk (N.portRep x) (N.portRep y),
        ∀ e' ∈ walk.edges, 0 < G.cost e' → witCovers w e' := by
    intro ℓ r x y w hw
    simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw
    rcases hw with (⟨h, ⟨_, _, heq⟩, rfl⟩ | ⟨o, ⟨_, _, heq⟩, rfl⟩) | ⟨m', ⟨_, _, heq⟩, rfl⟩
    · obtain ⟨w₀, hw₀⟩ := N.heavy_walk h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w₀, hw₀⟩
      · exact ⟨w₀.reverse, fun e' he' hpos ↦
          hw₀ e' (List.mem_reverse.mp ((Walk.edges_reverse w₀).symm ▸ he')) hpos⟩
    · obtain ⟨w₀, hw₀⟩ := N.opt_walk o
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w₀, hw₀⟩
      · exact ⟨w₀.reverse, fun e' he' hpos ↦
          hw₀ e' (List.mem_reverse.mp ((Walk.edges_reverse w₀).symm ▸ he')) hpos⟩
    · obtain ⟨w₀, hw₀⟩ := origChain_walk N (hmov_spec m').2.2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w₀, hw₀⟩
      · exact ⟨w₀.reverse, fun e' he' hpos ↦
          hw₀ e' (List.mem_reverse.mp ((Walk.edges_reverse w₀).symm ▸ he')) hpos⟩
  -- Realize each routed path P ℓ r m
  have hmov_routed_walk : ∀ (r : Fin q) (m : MovIdx),
      ∃ walk : G.graph.Walk (N.portRep (u_mov m)) (N.portRep (v_mov m)),
        ∀ e' ∈ walk.edges, 0 < G.cost e' →
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P m.1 r ⟨m, rfl⟩)),
            witCovers (assign m.1 r c ⟨⟨m, rfl⟩, hc⟩).1 e' := by
    intro r m
    let p := (P m.1 r ⟨m, rfl⟩).1
    obtain ⟨w, hw⟩ := walk_realize_in_graph (H := capGraph (cap m.1 r)) (G := G) N.portRep
      (fun c e' ↦ ∃ hc : c ∈ simplePathEdges (P m.1 r ⟨m, rfl⟩),
        witCovers (assign m.1 r c ⟨⟨m, rfl⟩, hc⟩).1 e')
      p (fun {x y} hxy ↦ by
        have hmem : s(x, y) ∈ simplePathEdges (P m.1 r ⟨m, rfl⟩) := List.mem_toFinset.mpr hxy
        let w_ass := assign m.1 r s(x, y) ⟨⟨m, rfl⟩, hmem⟩
        obtain ⟨walk, hwalk⟩ := hwit_walk m.1 r w_ass.1 w_ass.2
        exact ⟨walk, fun e' he' hpos ↦ ⟨hmem, hwalk e' he' hpos⟩⟩)
    refine ⟨w, fun e' he' hpos ↦ ?_⟩
    obtain ⟨c, _, hc, hcov⟩ := hw e' he' hpos
    exact ⟨c, hc, hcov⟩
  -- Step 7: Build the deviation profile σ_dev r : G.Profile
  have hplayer_path : ∀ (r : Fin q) (i : Player),
      ∃ p : G.graph.Path (G.src i) (G.dst i),
        (i ∈ sc.dropped → ∀ e' ∈ G.pathEdgeFinset p, 0 < G.cost e' →
          ∃ o rev, (o, rev) ∈ N.optItin i ∧ e' ∈ N.optEdges o) ∧
        (∀ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players), ∀ e' ∈ G.pathEdgeFinset p, 0 < G.cost e' →
          (∃ h rev, ActiveStep.heavy h rev ∈ (leaf ℓ).itin i ∧ e' ∈ N.heavyEdges h) ∨
          (∃ (j : Fin ((leaf ℓ).itin i).length) (hj : (((leaf ℓ).itin i).get j).isMov = true),
            let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
            ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
              witCovers (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 e')) := by
    intro r i
    by_cases hdrop : i ∈ sc.dropped
    · obtain ⟨w, hw⟩ := optChain_walk N (N.opt_chain i)
      obtain ⟨p, hp⟩ := close_port_walk N i w
      refine ⟨p, fun _ e' he' hpos ↦ hw e' (hp e' he' hpos) hpos, fun ℓ hiℓ ↦ ?_⟩
      exact absurd hdrop (Finset.disjoint_left.mp (sc.leaves_players_disj_dropped (leaf ℓ) (hleaf_mem ℓ)) hiℓ)
    · have hex : ∃ ℓ : LeafIdx, i ∈ (leaf ℓ).players := by
        rcases sc.players_cover i (Finset.mem_univ i) with hd | ⟨ℓ₀, hℓ₀, hiℓ₀⟩
        · exact absurd hd hdrop
        · obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hℓ₀
          exact ⟨idx, hiℓ₀⟩
      obtain ⟨ℓ₀, hiℓ₀⟩ := hex
      have hch := sc.leaf_chain (leaf ℓ₀) (hleaf_mem ℓ₀) i hiℓ₀
      obtain ⟨w, hw⟩ := activeChain_realize_walk N ((leaf ℓ₀).itin i) hch
        (fun j e' ↦ ∃ hj : (((leaf ℓ₀).itin i).get j).isMov = true,
          let m : MovIdx := ⟨ℓ₀, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ₀ r ⟨m, rfl⟩)),
            witCovers (assign ℓ₀ r c ⟨⟨m, rfl⟩, hc⟩).1 e')
        (fun j hj ↦ by
          let m : MovIdx := ⟨ℓ₀, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩
          obtain ⟨wm, hwm⟩ := hmov_routed_walk r m
          exact ⟨wm, fun e' he' hpos ↦ ⟨hj, hwm e' he' hpos⟩⟩)
      obtain ⟨p, hp⟩ := close_port_walk N i w
      refine ⟨p, fun hd ↦ absurd hd hdrop, fun ℓ hiℓ e' he' hpos ↦ ?_⟩
      have hℓeq : ℓ = ℓ₀ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hleaf_players_disj ℓ ℓ₀ hne) hiℓ hiℓ₀
      subst hℓeq
      rcases hw e' (hp e' he' hpos) hpos with hdir | ⟨j, _, hj, c, hc, hcov⟩
      · exact Or.inl hdir
      · exact Or.inr ⟨j, hj, c, hc, hcov⟩
  let σ_dev : Fin q → G.Profile := fun r i ↦ (hplayer_path r i).choose
  have hσ_drop : ∀ (r : Fin q) (i : Player), i ∈ sc.dropped →
      ∀ e' ∈ G.pathEdgeFinset (σ_dev r i), 0 < G.cost e' →
        ∃ o rev, (o, rev) ∈ N.optItin i ∧ e' ∈ N.optEdges o :=
    fun r i ↦ (hplayer_path r i).choose_spec.1
  have hσ_leaf : ∀ (r : Fin q) (i : Player) (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players),
      ∀ e' ∈ G.pathEdgeFinset (σ_dev r i), 0 < G.cost e' →
        (∃ h rev, ActiveStep.heavy h rev ∈ (leaf ℓ).itin i ∧ e' ∈ N.heavyEdges h) ∨
        (∃ (j : Fin ((leaf ℓ).itin i).length) (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            witCovers (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 e') :=
    fun r i ↦ (hplayer_path r i).choose_spec.2
  -- Step 8: Define cLight and dHeavy and prove their sums
  let cLight : Fin q → N.Light → ℕ := fun r l ↦
    ∑ m ∈ Finset.univ.filter (fun m : MovIdx ↦ col m = r),
      (orig_mov m).countP (OrigStep.usesLight l)
  let dHeavy : Fin q → N.Heavy → ℕ := fun r h ↦
    ∑ m ∈ Finset.univ.filter (fun m : MovIdx ↦ col m = r),
      if (orig_mov m).any (OrigStep.usesHeavy h) then 1 else 0
  -- Helper: sum over all MovIdx of a function of stepOf m equals sum over leaves & players
  have hsum_movIdx : ∀ (f : ActiveStep N.U N.Heavy N.Light → ℕ),
      (∀ h rev, f (.heavy h rev) = 0) →
      (∑ m : MovIdx, f (stepOf m)) =
        (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, ((ℓ.itin i).map f).sum).sum := by
    intro f hf_heavy
    have h1 : ∀ (L : List (ActiveStep N.U N.Heavy N.Light)),
        (L.map f).sum = ∑ j : {j : Fin L.length // (L.get j).isMov = true}, f (L.get j.1) := by
      intro L
      rw [list_map_sum_eq_fin_sum]
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun j : Fin L.length ↦ (L.get j).isMov = true)
        (fun j ↦ by simp) (fun j ↦ f (L.get j))]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      cases hst : L.get j with
      | heavy h rev => exact hf_heavy h rev
      | mov _ _ _ =>
        have htrue : (L.get j).isMov = true := by rw [hst]; rfl
        exact absurd htrue hj
    calc (∑ m : MovIdx, f (stepOf m))
        = ∑ ℓ : LeafIdx, ∑ i : {i // i ∈ (leaf ℓ).players},
            ∑ j : {j : Fin ((leaf ℓ).itin i.1).length // (((leaf ℓ).itin i.1).get j).isMov = true},
              f (((leaf ℓ).itin i.1).get j.1) := by
          simp only [MovIdx, Fintype.sum_sigma, stepOf]
      _ = ∑ ℓ : LeafIdx, ∑ i ∈ (leaf ℓ).players, (((leaf ℓ).itin i).map f).sum := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [← Finset.sum_coe_sort (leaf ℓ).players (fun i ↦ (((leaf ℓ).itin i).map f).sum)]
          refine Finset.sum_congr rfl fun i _ ↦ (h1 _).symm
      _ = (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, ((ℓ.itin i).map f).sum).sum := by
          rw [list_map_sum_eq_fin_sum]
  have hcLight_sum : ∀ l : N.Light, ∑ r : Fin q, cLight r l ≤ N.lightLoad l := by
    intro l
    have hfib : (∑ r : Fin q, cLight r l) = ∑ m : MovIdx, (orig_mov m).countP (OrigStep.usesLight l) := by
      simpa [cLight] using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := col) (fun _ _ ↦ Finset.mem_univ _) (fun m ↦ (orig_mov m).countP (OrigStep.usesLight l))
    rw [hfib]
    have hmov_eq : (∑ m : MovIdx, (orig_mov m).countP (OrigStep.usesLight l)) =
        (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movLightMultiplicity l (ℓ.itin i)).sum := by
      have h := hsum_movIdx
        (fun st ↦ match st with | .heavy _ _ => 0 | .mov _ _ orig => orig.countP (OrigStep.usesLight l))
        (fun _ _ ↦ rfl)
      have hlhs : (∑ m : MovIdx, (orig_mov m).countP (OrigStep.usesLight l)) =
          ∑ m : MovIdx, match stepOf m with | .heavy _ _ => 0 | .mov _ _ orig => orig.countP (OrigStep.usesLight l) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        cases hst : stepOf m with
        | heavy _ _ =>
          have hmov : (stepOf m).isMov = true := m.2.2.2
          rw [hst] at hmov; simp [ActiveStep.isMov] at hmov
        | mov _ _ _ => simp [orig_mov, hst]
      rw [hlhs, h]
      congr 1
      refine List.map_congr_left fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      induction ℓ.itin i with
      | nil => rfl
      | cons st rest ih =>
        cases st <;> simp [movLightMultiplicity, ih]
    rw [hmov_eq]
    -- Use sc.light_preserve and disjointness of leaf players
    have hpres : (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movLightMultiplicity l (ℓ.itin i)).sum =
        (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movLightMultiplicity l (initItin i)).sum := by
      congr 1
      refine List.map_congr_left fun ℓ hℓ ↦ Finset.sum_congr rfl fun i hi ↦
        sc.light_preserve ℓ hℓ i hi l
    rw [hpres]
    have hle_all : (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movLightMultiplicity l (initItin i)).sum ≤
        ∑ i : Player, movLightMultiplicity l (initItin i) := by
      have hbi : (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movLightMultiplicity l (initItin i)).sum =
          ∑ i ∈ (Finset.univ : Finset LeafIdx).biUnion (fun ℓ ↦ (leaf ℓ).players),
            movLightMultiplicity l (initItin i) := by
        rw [Finset.sum_biUnion (fun ℓ₁ _ ℓ₂ _ hne ↦ hleaf_players_disj ℓ₁ ℓ₂ hne)]
        rw [list_map_sum_eq_fin_sum]
      rw [hbi]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have heq_load : (∑ i : Player, movLightMultiplicity l (initItin i)) = N.lightLoad l := by
      simp_rw [initItin, origToActive_movLightMultiplicity]
      exact N.sum_light_count l
    omega
  have hdHeavy_sum : ∀ h : N.Heavy, ∑ r : Fin q, dHeavy r h ≤ B * Nat.log 2 (Fintype.card N.U) := by
    intro h
    have hfib : (∑ r : Fin q, dHeavy r h) =
        ∑ m : MovIdx, if (orig_mov m).any (OrigStep.usesHeavy h) then 1 else 0 :=
      Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := col) (fun _ _ ↦ Finset.mem_univ _)
        (fun m ↦ if (orig_mov m).any (OrigStep.usesHeavy h) then 1 else 0)
    rw [hfib]
    have hmov_eq : (∑ m : MovIdx, if (orig_mov m).any (OrigStep.usesHeavy h) then 1 else 0) =
        (sc.leaves.map fun ℓ ↦ ∑ i ∈ ℓ.players, movHeavyCount h (ℓ.itin i)).sum := by
      have h1 := hsum_movIdx
        (fun st ↦ match st with | .heavy _ _ => 0 | .mov _ _ orig => if orig.any (OrigStep.usesHeavy h) then 1 else 0)
        (fun _ _ ↦ rfl)
      have hlhs : (∑ m : MovIdx, if (orig_mov m).any (OrigStep.usesHeavy h) then 1 else 0) =
          ∑ m : MovIdx, match stepOf m with | .heavy _ _ => 0 | .mov _ _ orig => if orig.any (OrigStep.usesHeavy h) then 1 else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        cases hst : stepOf m with
        | heavy _ _ =>
          have hmov : (stepOf m).isMov = true := m.2.2.2
          rw [hst] at hmov; simp [ActiveStep.isMov] at hmov
        | mov _ _ _ => simp [orig_mov, hst]
      rw [hlhs, h1]
      congr 1
      refine List.map_congr_left fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      induction ℓ.itin i with
      | nil => rfl
      | cons st rest ih =>
        cases st with
        | heavy _ _ =>
          rw [List.map_cons, List.sum_cons, movHeavyCount, zero_add, ih]
        | mov _ _ _ =>
          rw [List.map_cons, List.sum_cons, movHeavyCount, ih]
    rw [hmov_eq]
    have hsw := sc.heavy_swallow_bound h
    have hinit0 : (∑ i ∈ (Finset.univ : Finset Player), movHeavyCount h (initItin i)) = 0 := by
      simp [initItin, origToActive_movHeavyCount]
    rw [hinit0, zero_add] at hsw
    simpa [Nat.mul_comm] using hsw
  -- Step 9: Reusable per-source player-count bounds for a fixed color r
  -- (a) Players using `o : N.Opt` (dropped or routed witness) ≤ optCap
  have hopt_players_le : ∀ (r : Fin q) (o : N.Opt),
      (Finset.univ.filter fun i : Player ↦
        (i ∈ sc.dropped ∧ ∃ rev, (o, rev) ∈ N.optItin i) ∨
        (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o))).card ≤ optCap := by
    intro r o
    let S_drop := sc.dropped.filter fun i ↦ ∃ rev, (o, rev) ∈ N.optItin i
    let S_rout := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o)
    have hsub : (Finset.univ.filter fun i : Player ↦
        (i ∈ sc.dropped ∧ ∃ rev, (o, rev) ∈ N.optItin i) ∨
        (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o))) ⊆ S_drop ∪ S_rout := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hd, hr⟩ | hr
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    have hdrop_le : S_drop.card ≤ B * Nat.log 2 (Fintype.card N.U) := by
      have := sc.dropped_opt_bound o
      simpa [S_drop] using this
    have hrout_le : S_rout.card ≤ 192 * k * B := by
      by_cases hex : ∃ ℓ : LeafIdx, N.ou o ∈ V_leaf ℓ ∧ N.ov o ∈ V_leaf ℓ
      · obtain ⟨ℓ₀, hou₀, hov₀⟩ := hex
        let c₀ := s(N.ou o, N.ov o)
        have hw_mem : (Sum.inr (Sum.inl o) : Wit) ∈ witSet ℓ₀ r c₀ := by
          simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
          exact Or.inl (Or.inr ⟨o, ⟨hou₀, hov₀, rfl⟩, rfl⟩)
        let D₀ := Finset.univ.filter fun d : {m : MovInLeaf ℓ₀ // c₀ ∈ simplePathEdges (P ℓ₀ r m)} ↦
          assign ℓ₀ r c₀ d = ⟨.inr (.inl o), hw_mem⟩
        have hS_sub : S_rout ⊆ D₀.image (fun d ↦ d.1.1.2.1.1) := by
          intro i hi
          obtain ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩ := (Finset.mem_filter.mp hi).2
          have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
          rw [heq] at hw2
          simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
          rcases hw2 with (⟨_, _, h⟩ | ⟨o', ⟨hou', hov', hceq⟩, hEqo⟩) | ⟨_, _, h⟩
          · cases h
          · have ho' : o' = o := Sum.inl.inj (Sum.inr.inj hEqo)
            subst ho'
            have hℓeq : ℓ = ℓ₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hleaf_disj ℓ ℓ₀ hne) hou' hou₀
            subst hℓeq
            have hceq' : c = c₀ := hceq.symm
            subst hceq'
            refine Finset.mem_image.mpr ⟨⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext heq⟩
          · cases h
        calc S_rout.card ≤ (D₀.image (fun d ↦ d.1.1.2.1.1)).card := Finset.card_le_card hS_sub
          _ ≤ D₀.card := Finset.card_image_le
          _ ≤ 192 * k * B := hassign_load ℓ₀ r c₀ ⟨.inr (.inl o), hw_mem⟩
      · have hS0 : S_rout = ∅ := by
          ext i
          simp only [S_rout, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩
          have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
          rw [heq] at hw2
          simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
          rcases hw2 with (⟨_, _, h⟩ | ⟨o', ⟨hou', hov', _⟩, hEqo⟩) | ⟨_, _, h⟩
          · cases h
          · have ho' : o' = o := Sum.inl.inj (Sum.inr.inj hEqo)
            subst ho'
            exact hex ⟨ℓ, hou', hov'⟩
          · cases h
        rw [hS0, Finset.card_empty]; exact Nat.zero_le _
    calc _ ≤ (S_drop ∪ S_rout).card := Finset.card_le_card hsub
      _ ≤ S_drop.card + S_rout.card := Finset.card_union_le _ _
      _ ≤ B * Nat.log 2 (Fintype.card N.U) + 192 * k * B := Nat.add_le_add hdrop_le hrout_le
      _ = optCap := by dsimp only [optCap]; ring
  -- (b) Players using `h : N.Heavy` as routed witness `.inl h` ≤ 192 * k * B
  have hheavy_rout_le : ∀ (r : Fin q) (h : N.Heavy),
      (Finset.univ.filter fun i : Player ↦
        ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inl h).card ≤ 192 * k * B := by
    intro r h
    let S_rout := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inl h
    by_cases hex : ∃ ℓ : LeafIdx, N.hu h ∈ V_leaf ℓ ∧ N.hv h ∈ V_leaf ℓ
    · obtain ⟨ℓ₀, hhu₀, hhv₀⟩ := hex
      let c₀ := s(N.hu h, N.hv h)
      have hw_mem : (Sum.inl h : Wit) ∈ witSet ℓ₀ r c₀ := by
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
        exact Or.inl (Or.inl ⟨h, ⟨hhu₀, hhv₀, rfl⟩, rfl⟩)
      let D₀ := Finset.univ.filter fun d : {m : MovInLeaf ℓ₀ // c₀ ∈ simplePathEdges (P ℓ₀ r m)} ↦
        assign ℓ₀ r c₀ d = ⟨.inl h, hw_mem⟩
      have hS_sub : S_rout ⊆ D₀.image (fun d ↦ d.1.1.2.1.1) := by
        intro i hi
        obtain ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩ := (Finset.mem_filter.mp hi).2
        have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
        rw [heq] at hw2
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
        rcases hw2 with (⟨h', ⟨hhu', _, hceq⟩, hEqh⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
        · have hh' : h' = h := Sum.inl.inj hEqh
          subst hh'
          have hℓeq : ℓ = ℓ₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hleaf_disj ℓ ℓ₀ hne) hhu' hhu₀
          subst hℓeq
          have hceq' : c = c₀ := hceq.symm
          subst hceq'
          refine Finset.mem_image.mpr ⟨⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext heq⟩
        · cases h
        · cases h
      calc S_rout.card ≤ (D₀.image (fun d ↦ d.1.1.2.1.1)).card := Finset.card_le_card hS_sub
        _ ≤ D₀.card := Finset.card_image_le
        _ ≤ 192 * k * B := hassign_load ℓ₀ r c₀ ⟨.inl h, hw_mem⟩
    · have hS0 : S_rout = ∅ := by
        ext i
        simp only [S_rout, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩
        have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
        rw [heq] at hw2
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
        rcases hw2 with (⟨h', ⟨hhu', hhv', _⟩, hEqh⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩
        · have hh' : h' = h := Sum.inl.inj hEqh
          subst hh'; exact hex ⟨ℓ, hhu', hhv'⟩
        · cases h
        · cases h
      change S_rout.card ≤ 192 * k * B
      rw [hS0, Finset.card_empty]; exact Nat.zero_le _
  -- (c) Players using a fixed `m' : MovIdx` as routed witness `.inr (.inr m')` ≤ 384 * k * q (and 0 if col m' ≠ r)
  have hmov_wit_le : ∀ (r : Fin q) (m' : MovIdx),
      (Finset.univ.filter fun i : Player ↦
        ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inr m')).card ≤
        if col m' = r then 384 * k * q else 0 := by
    intro r m'
    let S_m := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inr m')
    by_cases hcr : col m' = r
    · rw [ite_eq_left hcr]
      let c₀ := s(u_mov m', v_mov m')
      have hw_mem : (Sum.inr (Sum.inr m') : Wit) ∈ witSet m'.1 r c₀ := by
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply]
        exact Or.inr ⟨m', ⟨hcr, rfl, rfl⟩, rfl⟩
      let D₀ := Finset.univ.filter fun d : {m : MovInLeaf m'.1 // c₀ ∈ simplePathEdges (P m'.1 r m)} ↦
        assign m'.1 r c₀ d = ⟨.inr (.inr m'), hw_mem⟩
      have hS_sub : S_m ⊆ D₀.image (fun d ↦ d.1.1.2.1.1) := by
        intro i hi
        obtain ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩ := (Finset.mem_filter.mp hi).2
        have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
        rw [heq] at hw2
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
        rcases hw2 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨m'', ⟨_, hℓm, hceq⟩, hEqm⟩
        · cases h
        · cases h
        · have hm'' : m'' = m' := Sum.inr.inj (Sum.inr.inj hEqm)
          rcases hm'' with rfl
          have hℓeq : ℓ = m''.1 := hℓm.symm
          subst hℓeq
          have hceq' : c = c₀ := hceq.symm
          subst hceq'
          refine Finset.mem_image.mpr ⟨⟨⟨⟨m''.1, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext heq⟩
      calc S_m.card ≤ (D₀.image (fun d ↦ d.1.1.2.1.1)).card := Finset.card_le_card hS_sub
        _ ≤ D₀.card := Finset.card_image_le
        _ ≤ 192 * k * (2 * q) := hassign_load m'.1 r c₀ ⟨.inr (.inr m'), hw_mem⟩
        _ = 384 * k * q := by ring
    · rw [ite_eq_right hcr]
      have hS0 : S_m = ∅ := by
        ext i
        simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩
        have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
        rw [heq] at hw2
        simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
        rcases hw2 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨m'', ⟨hcm'', _, _⟩, hEqm⟩
        · cases h
        · cases h
        · have hm'' : m'' = m' := Sum.inr.inj (Sum.inr.inj hEqm)
          rcases hm'' with rfl; exact hcr hcm''
      change S_m.card ≤ 0
      rw [hS0, Finset.card_empty]
  -- (d) Players using `h : N.Heavy` directly ≤ N.heavyLoad h
  have hheavy_dir_le : ∀ h : N.Heavy,
      (Finset.univ.filter fun i : Player ↦
        ∃ (ℓ : LeafIdx), i ∈ (leaf ℓ).players ∧ ∃ rev, ActiveStep.heavy h rev ∈ (leaf ℓ).itin i).card ≤
        N.heavyLoad h := by
    intro h
    let S_dir := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx), i ∈ (leaf ℓ).players ∧ ∃ rev, ActiveStep.heavy h rev ∈ (leaf ℓ).itin i
    have hle1 : S_dir.card ≤ ∑ i ∈ S_dir, directHeavyCount h (initItin i) := by
      have h1 : ∀ i ∈ S_dir, 1 ≤ directHeavyCount h (initItin i) := by
        intro i hi
        obtain ⟨ℓ, hiℓ, rev, hmem⟩ := (Finset.mem_filter.mp hi).2
        have hpos : 1 ≤ directHeavyCount h ((leaf ℓ).itin i) := by
          generalize (leaf ℓ).itin i = L at hmem ⊢
          induction L with
          | nil => simp at hmem
          | cons st rest ih =>
            rcases List.mem_cons.mp hmem with rfl | hrest
            · simp [directHeavyCount]
            · have := ih hrest; cases st <;> simp [directHeavyCount] <;> omega
        exact le_trans hpos (sc.direct_heavy_le (leaf ℓ) (hleaf_mem ℓ) i hiℓ h)
      calc S_dir.card = ∑ _i ∈ S_dir, 1 := by simp
        _ ≤ ∑ i ∈ S_dir, directHeavyCount h (initItin i) := Finset.sum_le_sum h1
    have hle2 : (∑ i ∈ S_dir, directHeavyCount h (initItin i)) ≤
        ∑ i : Player, directHeavyCount h (initItin i) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    have heq : (∑ i : Player, directHeavyCount h (initItin i)) = N.heavyLoad h := by
      simp_rw [initItin, origToActive_directHeavyCount]
      exact N.sum_heavy_count h
    exact le_trans hle1 (le_trans hle2 (le_of_eq heq))
  -- Helper: any player using `e` via Opt source is bounded by `optInd e`
  have hopt_edge_le : ∀ (r : Fin q) (e : Sym2 V),
      (Finset.univ.filter fun i : Player ↦
        (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
        (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)).card ≤
        optInd e := by
    intro r e
    by_cases hex : ∃ o : N.Opt, e ∈ N.optEdges o
    · obtain ⟨o₀, ho₀⟩ := hex
      rw [show optInd e = optCap from ite_eq_left ⟨o₀, ho₀⟩]
      have hsub : (Finset.univ.filter fun i : Player ↦
          (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
          (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
            (hj : (((leaf ℓ).itin i).get j).isMov = true),
            let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
            ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
              ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)) ⊆
          (Finset.univ.filter fun i : Player ↦
            (i ∈ sc.dropped ∧ ∃ rev, (o₀, rev) ∈ N.optItin i) ∨
            (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
              (hj : (((leaf ℓ).itin i).get j).isMov = true),
              let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
              ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
                (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o₀))) := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (Finset.mem_filter.mp hi).2 with ⟨hd, o, rev, hmem, heo⟩ | ⟨ℓ, hiℓ, j, hj, c, hc, o, heq, heo⟩
        · have hoo : o = o₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (N.opt_disj hne) heo ho₀
          subst hoo; exact Or.inl ⟨hd, rev, hmem⟩
        · have hoo : o = o₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (N.opt_disj hne) heo ho₀
          subst hoo; exact Or.inr ⟨ℓ, hiℓ, j, hj, c, hc, heq⟩
      exact le_trans (Finset.card_le_card hsub) (hopt_players_le r o₀)
    · rw [show optInd e = 0 from ite_eq_right hex]
      have h0 : (Finset.univ.filter fun i : Player ↦
          (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
          (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
            (hj : (((leaf ℓ).itin i).get j).isMov = true),
            let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
            ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
              ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro (⟨_, o, _, _, heo⟩ | ⟨_, _, _, _, _, _, o, _, heo⟩)
        · exact hex ⟨o, heo⟩
        · exact hex ⟨o, heo⟩
      rw [h0, Finset.card_empty]
  -- Step 10: Assemble the three edge-load bounds
  refine ⟨σ_dev, cLight, dHeavy, hcLight_sum, hdHeavy_sum, ?_, ?_, ?_⟩
  -- 10a. Light edge load bound
  · intro r l e hel
    have hpos : 0 < G.cost e := (Finset.mem_filter.mp (N.light_edges_sub l hel)).2
    let S_opt := Finset.univ.filter fun i : Player ↦
      (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
      (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)
    let M_l := Finset.univ.filter fun m' : MovIdx ↦ col m' = r ∧ 1 ≤ (orig_mov m').countP (OrigStep.usesLight l)
    let S_mov : MovIdx → Finset Player := fun m' ↦
      Finset.univ.filter fun i : Player ↦
        ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inr m')
    have hsub : (Finset.univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ_dev r i)) ⊆
        (M_l.biUnion S_mov) ∪ S_opt := by
      intro i hi
      have he_i := (Finset.mem_filter.mp hi).2
      rcases sc.players_cover i (Finset.mem_univ i) with hdrop | ⟨ℓ₀, hℓ₀, hiℓ₀⟩
      · obtain ⟨o, rev, hmem, heo⟩ := hσ_drop r i hdrop e he_i hpos
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hdrop, o, rev, hmem, heo⟩⟩)
      · obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hℓ₀
        rcases hσ_leaf r i ℓ hiℓ₀ e he_i hpos with ⟨h, _, _, heh⟩ | ⟨j, hj, c, hc, hcov⟩
        · exact absurd hel (Finset.disjoint_left.mp (N.heavy_light_disj h l) heh)
        · cases hwa : (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).1 with
          | inl h =>
            rw [hwa] at hcov
            exact absurd hel (Finset.disjoint_left.mp (N.heavy_light_disj h l) hcov)
          | inr w' =>
            cases w' with
            | inl o =>
              rw [hwa] at hcov
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ℓ, hiℓ₀, j, hj, c, hc, o, hwa, hcov⟩⟩)
            | inr m' =>
              rw [hwa] at hcov
              have hcol_m' : col m' = r := by
                have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
                rw [hwa] at hw2
                simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
                rcases hw2 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨m'', ⟨hcm'', _, _⟩, hEqm⟩
                · cases h
                · cases h
                · exact (Sum.inr.inj (Sum.inr.inj hEqm)) ▸ hcm''
              rcases hcov with ⟨h, _, _, heh⟩ | ⟨l', rev', hmem', hel'⟩
              · exact absurd hel (Finset.disjoint_left.mp (N.heavy_light_disj h l) heh)
              · have hl' : l' = l := by
                  by_contra hne; exact Finset.disjoint_left.mp (N.light_disj hne) hel' hel
                rcases hl' with rfl
                have hcnt_pos : 1 ≤ (orig_mov m').countP (OrigStep.usesLight l') :=
                  List.countP_pos_iff.mpr ⟨.light l' rev', hmem', by simp [OrigStep.usesLight]⟩
                refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m',
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_m', hcnt_pos⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hiℓ₀, j, hj, c, hc, hwa⟩⟩)
    have hmov_le : (M_l.biUnion S_mov).card ≤ 384 * k * q * cLight r l := by
      calc (M_l.biUnion S_mov).card
          ≤ ∑ m' ∈ M_l, (S_mov m').card := Finset.card_biUnion_le
        _ ≤ ∑ m' ∈ M_l, 384 * k * q := Finset.sum_le_sum fun m' hm' ↦ by
            have := hmov_wit_le r m'
            rwa [ite_eq_left (Finset.mem_filter.mp hm').2.1] at this
        _ ≤ ∑ m' ∈ M_l, 384 * k * q * (orig_mov m').countP (OrigStep.usesLight l) :=
            Finset.sum_le_sum fun m' hm' ↦ Nat.le_mul_of_pos_right _ (Finset.mem_filter.mp hm').2.2
        _ ≤ ∑ m' ∈ Finset.univ.filter (fun m' : MovIdx ↦ col m' = r),
              384 * k * q * (orig_mov m').countP (OrigStep.usesLight l) :=
            Finset.sum_le_sum_of_subset (fun m' hm' ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm').2.1⟩)
        _ = 384 * k * q * cLight r l := by rw [← Finset.mul_sum]
    calc G.edgeLoad (σ_dev r) e
        ≤ ((M_l.biUnion S_mov) ∪ S_opt).card := Finset.card_le_card hsub
      _ ≤ (M_l.biUnion S_mov).card + S_opt.card := Finset.card_union_le _ _
      _ ≤ 384 * k * q * cLight r l + optInd e := Nat.add_le_add hmov_le (hopt_edge_le r e)
  -- 10b. Heavy edge load bound
  · intro r h e heh
    have hpos : 0 < G.cost e := (Finset.mem_filter.mp (N.heavy_edges_sub h heh)).2
    let S_dir := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx), i ∈ (leaf ℓ).players ∧ ∃ rev, ActiveStep.heavy h rev ∈ (leaf ℓ).itin i
    let S_hrout := Finset.univ.filter fun i : Player ↦
      ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inl h
    let S_opt := Finset.univ.filter fun i : Player ↦
      (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
      (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)
    let M_h := Finset.univ.filter fun m' : MovIdx ↦ col m' = r ∧ (orig_mov m').any (OrigStep.usesHeavy h) = true
    let S_mov : MovIdx → Finset Player := fun m' ↦
      Finset.univ.filter fun i : Player ↦
        ∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
          (hj : (((leaf ℓ).itin i).get j).isMov = true),
          let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
          ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
            (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inr m')
    have hsub : (Finset.univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ_dev r i)) ⊆
        S_dir ∪ (S_hrout ∪ M_h.biUnion S_mov) ∪ S_opt := by
      intro i hi
      have he_i := (Finset.mem_filter.mp hi).2
      rcases sc.players_cover i (Finset.mem_univ i) with hdrop | ⟨ℓ₀, hℓ₀, hiℓ₀⟩
      · obtain ⟨o, rev, hmem, heo⟩ := hσ_drop r i hdrop e he_i hpos
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hdrop, o, rev, hmem, heo⟩⟩)
      · obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hℓ₀
        rcases hσ_leaf r i ℓ hiℓ₀ e he_i hpos with ⟨h', rev', hmem', heh'⟩ | ⟨j, hj, c, hc, hcov⟩
        · have hh' : h' = h := by
            by_contra hne; exact Finset.disjoint_left.mp (N.heavy_disj hne) heh' heh
          subst hh'
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hiℓ₀, rev', hmem'⟩))
        · cases hwa : (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).1 with
          | inl h' =>
            rw [hwa] at hcov
            have hh' : h' = h := by
              by_contra hne; exact Finset.disjoint_left.mp (N.heavy_disj hne) hcov heh
            subst hh'
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hiℓ₀, j, hj, c, hc, hwa⟩)))
          | inr w' =>
            cases w' with
            | inl o =>
              rw [hwa] at hcov
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ℓ, hiℓ₀, j, hj, c, hc, o, hwa, hcov⟩⟩)
            | inr m' =>
              rw [hwa] at hcov
              have hcol_m' : col m' = r := by
                have hw2 := (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).2
                rw [hwa] at hw2
                simp only [witSet, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Function.comp_apply] at hw2
                rcases hw2 with (⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨m'', ⟨hcm'', _, _⟩, hEqm⟩
                · cases h
                · cases h
                · exact (Sum.inr.inj (Sum.inr.inj hEqm)) ▸ hcm''
              rcases hcov with ⟨h', rev', hmem', heh'⟩ | ⟨l, _, _, hel⟩
              · have hh' : h' = h := by
                  by_contra hne; exact Finset.disjoint_left.mp (N.heavy_disj hne) heh' heh
                rcases hh' with rfl
                have hany : (orig_mov m').any (OrigStep.usesHeavy h') = true :=
                  List.any_eq_true.mpr ⟨.heavy h' rev', hmem', by simp [OrigStep.usesHeavy]⟩
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨m',
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_m', hany⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ, hiℓ₀, j, hj, c, hc, hwa⟩⟩)))
              · exact absurd hel (Finset.disjoint_left.mp (N.heavy_light_disj h l) heh)
    have hmov_le : (M_h.biUnion S_mov).card ≤ 384 * k * q * dHeavy r h := by
      have hM_card : M_h.card = dHeavy r h := by
        dsimp only [M_h, dHeavy]
        rw [Finset.card_filter]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        by_cases hc : col m' = r <;> by_cases ha : (orig_mov m').any (OrigStep.usesHeavy h) = true <;>
          simp [hc, ha]
      calc (M_h.biUnion S_mov).card
          ≤ ∑ m' ∈ M_h, (S_mov m').card := Finset.card_biUnion_le
        _ ≤ ∑ m' ∈ M_h, 384 * k * q := Finset.sum_le_sum fun m' hm' ↦ by
            have := hmov_wit_le r m'
            rwa [ite_eq_left (Finset.mem_filter.mp hm').2.1] at this
        _ = M_h.card * (384 * k * q) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 384 * k * q * dHeavy r h := by rw [hM_card, Nat.mul_comm]
    calc G.edgeLoad (σ_dev r) e
        ≤ (S_dir ∪ (S_hrout ∪ M_h.biUnion S_mov) ∪ S_opt).card := Finset.card_le_card hsub
      _ ≤ (S_dir ∪ (S_hrout ∪ M_h.biUnion S_mov)).card + S_opt.card := Finset.card_union_le _ _
      _ ≤ S_dir.card + (S_hrout ∪ M_h.biUnion S_mov).card + S_opt.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S_dir.card + (S_hrout.card + (M_h.biUnion S_mov).card) + S_opt.card :=
          Nat.add_le_add_right (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
      _ ≤ N.heavyLoad h + (192 * k * B + 384 * k * q * dHeavy r h) + optInd e :=
          Nat.add_le_add (Nat.add_le_add (hheavy_dir_le h)
            (Nat.add_le_add (hheavy_rout_le r h) hmov_le)) (hopt_edge_le r e)
  -- 10c. Zero-load positive-cost edge bound
  · intro r e he_pos hload0
    have hpos : 0 < G.cost e := (Finset.mem_filter.mp he_pos).2
    have hnot_heavy : ∀ h : N.Heavy, e ∉ N.heavyEdges h := by
      intro h heh
      have := N.heavy_edge_load h e heh
      have := N.heavy_load_gt h
      omega
    have hnot_light : ∀ l : N.Light, e ∉ N.lightEdges l := by
      intro l hel
      have := N.light_edge_load l e hel
      have := N.light_load_pos l
      omega
    let S_opt := Finset.univ.filter fun i : Player ↦
      (i ∈ sc.dropped ∧ ∃ o rev, (o, rev) ∈ N.optItin i ∧ e ∈ N.optEdges o) ∨
      (∃ (ℓ : LeafIdx) (hi : i ∈ (leaf ℓ).players) (j : Fin ((leaf ℓ).itin i).length)
        (hj : (((leaf ℓ).itin i).get j).isMov = true),
        let m : MovIdx := ⟨ℓ, ⟨i, hi⟩, ⟨j, hj⟩⟩
        ∃ (c : Sym2 N.U) (hc : c ∈ simplePathEdges (P ℓ r ⟨m, rfl⟩)),
          ∃ o : N.Opt, (assign ℓ r c ⟨⟨m, rfl⟩, hc⟩).1 = .inr (.inl o) ∧ e ∈ N.optEdges o)
    have hsub : (Finset.univ.filter fun i : Player ↦ e ∈ G.pathEdgeFinset (σ_dev r i)) ⊆ S_opt := by
      intro i hi
      have he_i := (Finset.mem_filter.mp hi).2
      rcases sc.players_cover i (Finset.mem_univ i) with hdrop | ⟨ℓ₀, hℓ₀, hiℓ₀⟩
      · obtain ⟨o, rev, hmem, heo⟩ := hσ_drop r i hdrop e he_i hpos
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hdrop, o, rev, hmem, heo⟩⟩
      · obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hℓ₀
        rcases hσ_leaf r i ℓ hiℓ₀ e he_i hpos with ⟨h, _, _, heh⟩ | ⟨j, hj, c, hc, hcov⟩
        · exact absurd heh (hnot_heavy h)
        · cases hwa : (assign ℓ r c ⟨⟨⟨ℓ, ⟨i, hiℓ₀⟩, ⟨j, hj⟩⟩, rfl⟩, hc⟩).1 with
          | inl h => rw [hwa] at hcov; exact absurd hcov (hnot_heavy h)
          | inr w' =>
            cases w' with
            | inl o =>
              rw [hwa] at hcov
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ℓ, hiℓ₀, j, hj, c, hc, o, hwa, hcov⟩⟩
            | inr m' =>
              rw [hwa] at hcov
              rcases hcov with ⟨h, _, _, heh⟩ | ⟨l, _, _, hel⟩
              · exact absurd heh (hnot_heavy h)
              · exact absurd hel (hnot_light l)
    exact le_trans (Finset.card_le_card hsub) (hopt_edge_le r e)

end DeviationConstruction

section BandPotentialInequality

variable {V Player : Type*} [Fintype V] [DecidableEq V] [Fintype Player] [DecidableEq Player]

set_option maxHeartbeats 800000 in
open Classical in
/-- **Band potential inequality** for any global minimizer `σ` of Rosenthal's potential
compared against any profile `τ`, at any load threshold `1 ≤ G_thr ≤ n`. -/
theorem band_potential_inequality
    (G : ShapleyNetworkGame V Player) (σ τ : G.Profile)
    (hmin : ∀ ρ : G.Profile, G.rosenthalPotential σ ≤ G.rosenthalPotential ρ)
    (G_thr : ℕ) (hG1 : 1 ≤ G_thr) (hGn : G_thr ≤ Fintype.card Player) :
    ∑ e ∈ G.graph.edgeFinset.filter
        (fun e ↦ 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr),
        G.cost e * harmonicSum (G.edgeLoad σ e) ≤
      ((2 : ℝ) ^ 38 + 200) * (Real.log (G_thr : ℝ) + logLogScale (Fintype.card Player)) *
        G.socialCost τ +
      ((2 : ℝ) ^ 38 + 200) * logLogScale (Fintype.card Player) *
        ∑ e ∈ G.graph.edgeFinset.filter
            (fun e ↦ G_thr < G.edgeLoad σ e ∧
              G.edgeLoad σ e ≤ G_thr * (Nat.ceil (logScale (Fintype.card Player)) + 1) ^ 5),
          G.cost e := by
  classical
  set n : ℕ := Fintype.card Player
  have hn1 : 1 ≤ n := le_trans hG1 hGn
  obtain ⟨i₀⟩ : Nonempty Player := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Player)
  have hNash : G.IsPureNash σ := isPureNash_of_rosenthalMinimizer G σ hmin
  obtain ⟨N⟩ := exists_compressedNetwork G σ τ hNash G_thr
  have hU_ne : (Finset.univ : Finset N.U).Nonempty := ⟨N.src i₀, Finset.mem_univ _⟩
  set L : ℝ := logScale n
  set ℓ : ℝ := logLogScale n
  set M : ℕ := Nat.ceil L + 1
  set uCard : ℕ := Fintype.card N.U
  set k : ℕ := Nat.clog 2 (2 * uCard) + 1
  set q : ℕ := 128 * G_thr * M
  set B : ℕ := 128 * q * (Nat.clog 2 (2 * max 1 uCard) +
    Nat.clog 2 (2 * max 1 uCard) + Nat.clog 2 (2 * q) + 4)
  set avgA : ℝ := (192 * k * B : ℝ) + (384 * k * B * Nat.log 2 uCard : ℝ)
  set optCap : ℕ := (192 * k + Nat.log 2 uCard) * B
  have hL1 : 1 ≤ L := one_le_logScale n
  have hℓ1 : 1 ≤ ℓ := one_le_logLogScale n
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hq1 : 1 ≤ q := by
    dsimp only [q]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_pos : (0 : ℝ) < (G_thr : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogG_nn : 0 ≤ Real.log (G_thr : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hG1)
  have havgA_nn : 0 ≤ avgA := by dsimp only [avgA]; positivity
  -- Parameter inequalities
  obtain ⟨hb1, hb2, hb3, hb4⟩ := charging_param_bounds n G_thr uCard hG1 hGn N.card_U_le
  -- Colored deviation family
  obtain ⟨σ_dev, cLight, dHeavy, hcLight_sum, hdHeavy_sum, hlight_load, hheavy_load, hzero_load⟩ :=
    exists_colored_deviations N hU_ne q B hq1 (le_refl B)
  -- Per-edge average harmonic load in σ_dev and OPT indicator
  let avgH : Sym2 V → ℝ := fun e ↦
    (∑ r : Fin q, harmonicSum (G.edgeLoad (σ_dev r) e)) / (q : ℝ)
  let optTerm : Sym2 V → ℝ := fun e ↦
    if ∃ o : N.Opt, e ∈ N.optEdges o then harmonicSum optCap else 0
  have hoptInd_eq : ∀ e : Sym2 V,
      harmonicSum (if ∃ o : N.Opt, e ∈ N.optEdges o then optCap else 0) = optTerm e := by
    intro e; dsimp only [optTerm]; split_ifs <;> simp [harmonicSum]
  have hoptTerm_nn : ∀ e : Sym2 V, 0 ≤ optTerm e := by
    intro e; dsimp only [optTerm]; split_ifs
    · exact harmonicSum_nonneg optCap
    · exact le_refl 0
  -- Step 1: Averaged Rosenthal potential minimality over posEdges G
  have hpot_avg : 0 ≤ ∑ e ∈ posEdges G, G.cost e * (avgH e - harmonicSum (G.edgeLoad σ e)) := by
    have hsum_r : (q : ℝ) * G.rosenthalPotential σ ≤
        ∑ r : Fin q, G.rosenthalPotential (σ_dev r) := by
      calc (q : ℝ) * G.rosenthalPotential σ
          = ∑ _r : Fin q, G.rosenthalPotential σ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ r : Fin q, G.rosenthalPotential (σ_dev r) :=
              Finset.sum_le_sum fun r _ ↦ hmin (σ_dev r)
    have hdiv : G.rosenthalPotential σ ≤
        (∑ r : Fin q, G.rosenthalPotential (σ_dev r)) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]; linarith
    have hpot_pos : ∀ ρ : G.Profile,
        G.rosenthalPotential ρ = ∑ e ∈ posEdges G, G.cost e * harmonicSum (G.edgeLoad ρ e) := by
      intro ρ
      unfold ShapleyNetworkGame.rosenthalPotential
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e heE he ↦ ?_
      simp only [posEdges, Finset.mem_filter, heE, true_and, not_lt] at he
      have hc0 : G.cost e = 0 := le_antisymm he (G.cost_nonneg e)
      simp [hc0]
    have hswap : (∑ r : Fin q, G.rosenthalPotential (σ_dev r)) / (q : ℝ) =
        ∑ e ∈ posEdges G, G.cost e * avgH e := by
      simp_rw [hpot_pos]
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [avgH]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    rw [hpot_pos σ, hswap] at hdiv
    have hsub : 0 ≤ (∑ e ∈ posEdges G, G.cost e * avgH e) -
        ∑ e ∈ posEdges G, G.cost e * harmonicSum (G.edgeLoad σ e) := by linarith
    simpa [Finset.sum_sub_distrib, mul_sub] using hsub
  -- Step 2: Per-edge upper bound on `avgH e - harmonicSum (G.edgeLoad σ e)`
  let E_light := (posEdges G).filter (fun e ↦ 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr)
  let E_band := (posEdges G).filter (fun e ↦ G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5)
  let E_tail := (posEdges G).filter (fun e ↦ G_thr * M ^ 5 < G.edgeLoad σ e)
  have hedge_bound : ∀ e ∈ posEdges G,
      avgH e - harmonicSum (G.edgeLoad σ e) ≤
        optTerm e
        - (if 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr
            then (1 / 2 : ℝ) * harmonicSum (G.edgeLoad σ e) else 0)
        + (if G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5
            then 60 * ℓ else 0)
        + (if G_thr * M ^ 5 < G.edgeLoad σ e
            then ((2 : ℝ) ^ 36) / L else 0) := by
    intro e he_pos
    by_cases h0 : G.edgeLoad σ e = 0
    · have hlight_f : ¬(1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr) := by omega
      have hband_f : ¬(G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5) := by omega
      have htail_f : ¬(G_thr * M ^ 5 < G.edgeLoad σ e) := by omega
      have hH0 : harmonicSum (G.edgeLoad σ e) = 0 := by rw [h0]; simp [harmonicSum]
      have havg0 : avgH e ≤ optTerm e := by
        dsimp only [avgH]
        rw [div_le_iff₀ hq_pos]
        calc ∑ r : Fin q, harmonicSum (G.edgeLoad (σ_dev r) e)
            ≤ ∑ _r : Fin q, optTerm e := Finset.sum_le_sum fun r _ ↦ by
                rw [← hoptInd_eq e]
                exact harmonicSum_mono (hzero_load r e he_pos h0)
          _ = optTerm e * (q : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      simp only [hlight_f, hband_f, htail_f, ↓reduceIte, sub_zero, add_zero, hH0]
      exact havg0
    · by_cases hle : G.edgeLoad σ e ≤ G_thr
      · have h1 : 1 ≤ G.edgeLoad σ e := by omega
        have hband_f : ¬(G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5) := by omega
        have htail_f : ¬(G_thr * M ^ 5 < G.edgeLoad σ e) := by
          have hGM : G_thr ≤ G_thr * M ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
          omega
        simp only [h1, hle, and_self, hband_f, htail_f, ↓reduceIte, add_zero]
        obtain ⟨l, hel⟩ := N.light_cover e he_pos h1 hle
        have hload_l : G.edgeLoad σ e = N.lightLoad l := N.light_edge_load l e hel
        have hsum_light : ∑ r : Fin q, harmonicSum (G.edgeLoad (σ_dev r) e) ≤
            (q : ℝ) / 2 + (q : ℝ) * optTerm e := by
          have hpt : ∀ r : Fin q, harmonicSum (G.edgeLoad (σ_dev r) e) ≤
              (cLight r l : ℝ) * (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) + optTerm e := by
            intro r
            have hle_r := hlight_load r l e hel
            have hc_le : cLight r l ≤ G_thr := by
              have h1r : cLight r l ≤ ∑ r' : Fin q, cLight r' l :=
                Finset.single_le_sum (f := fun r' : Fin q ↦ cLight r' l)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
              have h2r := hcLight_sum l
              have h3r := N.light_load_le l
              omega
            have hstep1 : harmonicSum (G.edgeLoad (σ_dev r) e) ≤
                harmonicSum (384 * k * q * cLight r l) + optTerm e := by
              rw [← hoptInd_eq e]
              exact (harmonicSum_mono hle_r).trans (harmonicSum_add_le _ _)
            have hstep2 := harmonicSum_mul_le_mul_add (384 * k * q) (cLight r l) G_thr hc_le
            linarith
          calc ∑ r : Fin q, harmonicSum (G.edgeLoad (σ_dev r) e)
              ≤ ∑ r : Fin q, ((cLight r l : ℝ) *
                  (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) + optTerm e) :=
                Finset.sum_le_sum fun r _ ↦ hpt r
            _ = (∑ r : Fin q, (cLight r l : ℝ)) *
                  (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) + (q : ℝ) * optTerm e := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (G_thr : ℝ) * (1 + harmonicSum (384 * k * q) + harmonicSum G_thr) +
                  (q : ℝ) * optTerm e := by
                have hsum_c : (∑ r : Fin q, (cLight r l : ℝ)) ≤ (G_thr : ℝ) := by
                  rw [← Nat.cast_sum]
                  exact_mod_cast le_trans (hcLight_sum l) (N.light_load_le l)
                have hfac_nn : 0 ≤ 1 + harmonicSum (384 * k * q) + harmonicSum G_thr := by
                  linarith [harmonicSum_nonneg (384 * k * q), harmonicSum_nonneg G_thr]
                linarith [mul_le_mul_of_nonneg_right hsum_c hfac_nn]
            _ ≤ (q : ℝ) / 2 + (q : ℝ) * optTerm e := by linarith [hb1]
        have havg_le : avgH e ≤ (1 / 2 : ℝ) + optTerm e := by
          dsimp only [avgH]
          rw [div_le_iff₀ hq_pos]
          linarith
        have hH1 : (1 : ℝ) ≤ harmonicSum (G.edgeLoad σ e) := one_le_harmonicSum h1
        linarith
      · -- Heavy edge: G_thr < G.edgeLoad σ e
        have hgt : G_thr < G.edgeLoad σ e := by omega
        have hlight_f : ¬(1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr) := by omega
        obtain ⟨h, heh⟩ := N.heavy_cover e he_pos hgt
        have hload_h : G.edgeLoad σ e = N.heavyLoad h := N.heavy_edge_load h e heh
        have hload_pos : 1 ≤ N.heavyLoad h := by omega
        have hload_posR : (0 : ℝ) < (N.heavyLoad h : ℝ) := Nat.cast_pos.mpr (by omega)
        -- Jensen bound: avgH e - H(load) ≤ log(1 + avgA / load) + optTerm e
        let x : Fin q → ℝ := fun r ↦
          ((192 * k * B + 384 * k * q * dHeavy r h : ℕ) : ℝ) / (N.heavyLoad h : ℝ)
        have hx_nn : ∀ r ∈ (Finset.univ : Finset (Fin q)), 0 ≤ x r := fun r _ ↦ by
          dsimp only [x]; positivity
        have hpt : ∀ r : Fin q,
            harmonicSum (G.edgeLoad (σ_dev r) e) - harmonicSum (G.edgeLoad σ e) ≤
              Real.log (1 + x r) + optTerm e := by
          intro r
          have hle_r := hheavy_load r h e heh
          rw [hload_h]
          have h1 : harmonicSum (G.edgeLoad (σ_dev r) e) ≤
              harmonicSum (N.heavyLoad h + (192 * k * B + 384 * k * q * dHeavy r h)) + optTerm e := by
            rw [← hoptInd_eq e]
            exact (harmonicSum_mono hle_r).trans (harmonicSum_add_le _ _)
          have h2 := harmonicSum_add_sub_le_log hload_pos (192 * k * B + 384 * k * q * dHeavy r h)
          dsimp only [x]
          linarith
        have havg_jensen : avgH e - harmonicSum (G.edgeLoad σ e) ≤
            Real.log (1 + avgA / (G.edgeLoad σ e : ℝ)) + optTerm e := by
          have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hsum_diff : (∑ r : Fin q,
              (harmonicSum (G.edgeLoad (σ_dev r) e) - harmonicSum (G.edgeLoad σ e))) / (q : ℝ) =
              avgH e - harmonicSum (G.edgeLoad σ e) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hq_pos.ne']
          have hstep1 : avgH e - harmonicSum (G.edgeLoad σ e) ≤
              (∑ r : Fin q, Real.log (1 + x r)) / (q : ℝ) + optTerm e := by
            rw [← hsum_diff]
            have hle_sum : ∑ r : Fin q,
                (harmonicSum (G.edgeLoad (σ_dev r) e) - harmonicSum (G.edgeLoad σ e)) ≤
                (∑ r : Fin q, Real.log (1 + x r)) + (q : ℝ) * optTerm e := by
              calc _ ≤ ∑ r : Fin q, (Real.log (1 + x r) + optTerm e) :=
                    Finset.sum_le_sum fun r _ ↦ hpt r
                _ = (∑ r : Fin q, Real.log (1 + x r)) + (q : ℝ) * optTerm e := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, nsmul_eq_mul]
            rw [← mul_div_cancel_left₀ (optTerm e) hq_pos.ne', ← add_div]
            exact div_le_div_of_nonneg_right hle_sum hq_pos.le
          have hstep2 : (∑ r : Fin q, Real.log (1 + x r)) / (q : ℝ) ≤
              Real.log (1 + (∑ r : Fin q, x r) / (q : ℝ)) := by
            have := avg_log_one_add_le hq_ne hx_nn
            simpa [Finset.card_univ, Fintype.card_fin] using this
          have hmean_le : (∑ r : Fin q, x r) / (q : ℝ) ≤ avgA / (G.edgeLoad σ e : ℝ) := by
            rw [hload_h]
            have hsum_x : (∑ r : Fin q, x r) / (q : ℝ) =
                ((∑ r : Fin q, ((192 * k * B + 384 * k * q * dHeavy r h : ℕ) : ℝ)) / (q : ℝ)) /
                  (N.heavyLoad h : ℝ) := by
              dsimp only [x]
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul]
              ring
            rw [hsum_x]
            refine div_le_div_of_nonneg_right ?_ hload_posR.le
            have hnum : (∑ r : Fin q, ((192 * k * B + 384 * k * q * dHeavy r h : ℕ) : ℝ)) =
                (q : ℝ) * (192 * k * B : ℝ) +
                  (q : ℝ) * ((384 * k : ℝ) * ∑ r : Fin q, (dHeavy r h : ℝ)) := by
              push_cast
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← Finset.mul_sum]
              ring
            rw [hnum, add_div, mul_div_cancel_left₀ _ hq_pos.ne', mul_div_cancel_left₀ _ hq_pos.ne']
            have hd_sum : (∑ r : Fin q, (dHeavy r h : ℝ)) ≤ (B * Nat.log 2 uCard : ℝ) := by
              rw [← Nat.cast_sum]
              exact_mod_cast hdHeavy_sum h
            have h384_nn : (0 : ℝ) ≤ 384 * k := by positivity
            have hmul := mul_le_mul_of_nonneg_left hd_sum h384_nn
            dsimp only [avgA]
            linarith
          have hlog_mono : Real.log (1 + (∑ r : Fin q, x r) / (q : ℝ)) ≤
              Real.log (1 + avgA / (G.edgeLoad σ e : ℝ)) := by
            refine Real.log_le_log ?_ (by linarith)
            have : 0 ≤ (∑ r : Fin q, x r) / (q : ℝ) :=
              div_nonneg (Finset.sum_nonneg hx_nn) hq_pos.le
            linarith
          linarith
        by_cases hband : G.edgeLoad σ e ≤ G_thr * M ^ 5
        · have htail_f : ¬(G_thr * M ^ 5 < G.edgeLoad σ e) := by omega
          simp only [hlight_f, hgt, hband, and_self, htail_f, ↓reduceIte, sub_zero, add_zero]
          have hdiv_le : avgA / (G.edgeLoad σ e : ℝ) ≤ avgA / (G_thr : ℝ) :=
            div_le_div_of_nonneg_left havgA_nn hG_pos (by exact_mod_cast le_of_lt hgt)
          have hlog_le : Real.log (1 + avgA / (G.edgeLoad σ e : ℝ)) ≤
              Real.log (1 + avgA / (G_thr : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith [hb3]
        · have htail : G_thr * M ^ 5 < G.edgeLoad σ e := by omega
          have hband_f : ¬(G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5) := by omega
          simp only [hlight_f, hband_f, htail, ↓reduceIte, sub_zero, add_zero]
          have hGM_pos : (0 : ℝ) < (G_thr : ℝ) * (M : ℝ) ^ 5 := by positivity
          have hGM_le : (G_thr : ℝ) * (M : ℝ) ^ 5 ≤ (G.edgeLoad σ e : ℝ) := by
            exact_mod_cast le_of_lt htail
          have hlog_le : Real.log (1 + avgA / (G.edgeLoad σ e : ℝ)) ≤
              avgA / ((G_thr : ℝ) * (M : ℝ) ^ 5) :=
            (log_one_add_le (by positivity)).trans
              (div_le_div_of_nonneg_left havgA_nn hGM_pos hGM_le)
          linarith [hb4]
  -- Step 3: Multiply by `G.cost e ≥ 0` and sum over `posEdges G`
  have hsum_bound :
      0 ≤ (∑ e ∈ posEdges G, G.cost e * optTerm e)
        - (1 / 2 : ℝ) * (∑ e ∈ E_light, G.cost e * harmonicSum (G.edgeLoad σ e))
        + 60 * ℓ * (∑ e ∈ E_band, G.cost e)
        + (((2 : ℝ) ^ 36) / L) * (∑ e ∈ E_tail, G.cost e) := by
    have h1 : ∑ e ∈ posEdges G, G.cost e * (avgH e - harmonicSum (G.edgeLoad σ e)) ≤
        ∑ e ∈ posEdges G, G.cost e * (optTerm e
          - (if 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr
              then (1 / 2 : ℝ) * harmonicSum (G.edgeLoad σ e) else 0)
          + (if G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5
              then 60 * ℓ else 0)
          + (if G_thr * M ^ 5 < G.edgeLoad σ e
              then ((2 : ℝ) ^ 36) / L else 0)) :=
      Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (hedge_bound e he) (G.cost_nonneg e)
    have h2 : (∑ e ∈ posEdges G, G.cost e * (optTerm e
          - (if 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr
              then (1 / 2 : ℝ) * harmonicSum (G.edgeLoad σ e) else 0)
          + (if G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5
              then 60 * ℓ else 0)
          + (if G_thr * M ^ 5 < G.edgeLoad σ e
              then ((2 : ℝ) ^ 36) / L else 0))) =
        (∑ e ∈ posEdges G, G.cost e * optTerm e)
        - (1 / 2 : ℝ) * (∑ e ∈ E_light, G.cost e * harmonicSum (G.edgeLoad σ e))
        + 60 * ℓ * (∑ e ∈ E_band, G.cost e)
        + (((2 : ℝ) ^ 36) / L) * (∑ e ∈ E_tail, G.cost e) := by
      have hL_eq : ∑ e ∈ posEdges G,
          G.cost e * (if 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr
            then (1 / 2 : ℝ) * harmonicSum (G.edgeLoad σ e) else 0) =
          (1 / 2 : ℝ) * ∑ e ∈ E_light, G.cost e * harmonicSum (G.edgeLoad σ e) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      have hB_eq : ∑ e ∈ posEdges G,
          G.cost e * (if G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5
            then 60 * ℓ else 0) =
          60 * ℓ * ∑ e ∈ E_band, G.cost e := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      have hT_eq : ∑ e ∈ posEdges G,
          G.cost e * (if G_thr * M ^ 5 < G.edgeLoad σ e
            then ((2 : ℝ) ^ 36) / L else 0) =
          (((2 : ℝ) ^ 36) / L) * ∑ e ∈ E_tail, G.cost e := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      simp_rw [mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hL_eq, hB_eq, hT_eq]
    linarith
  -- Step 4: Bound OPT term and heavy-tail term by `G.socialCost τ`
  have hopt_sum : ∑ e ∈ posEdges G, G.cost e * optTerm e ≤
      60 * (Real.log (G_thr : ℝ) + ℓ) * G.socialCost τ := by
    have h1 : ∑ e ∈ posEdges G, G.cost e * optTerm e ≤
        ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad τ e),
          G.cost e * harmonicSum optCap := by
      calc ∑ e ∈ posEdges G, G.cost e * optTerm e
          = ∑ e ∈ (posEdges G).filter (fun e ↦ ∃ o : N.Opt, e ∈ N.optEdges o),
              G.cost e * harmonicSum optCap := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ ↦ by dsimp only [optTerm]; split_ifs <;> simp
        _ ≤ ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad τ e),
              G.cost e * harmonicSum optCap := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e _ _ ↦ ?_)
            · have he_pos := (Finset.mem_filter.mp he).1
              obtain ⟨o, heo⟩ := (Finset.mem_filter.mp he).2
              exact Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp he_pos).1, N.opt_edges_in_tau o e heo⟩
            · exact mul_nonneg (G.cost_nonneg e) (harmonicSum_nonneg optCap)
    have h2 : ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad τ e),
        G.cost e * harmonicSum optCap = harmonicSum optCap * G.socialCost τ := by
      rw [← Finset.sum_mul, mul_comm]
      rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hb2 (G.socialCost_nonneg τ))
  have htail_sum : (((2 : ℝ) ^ 36) / L) * (∑ e ∈ E_tail, G.cost e) ≤
      ((2 : ℝ) ^ 37) * G.socialCost τ := by
    have hE_le_sc : ∑ e ∈ E_tail, G.cost e ≤ G.socialCost σ := by
      unfold ShapleyNetworkGame.socialCost
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) (fun e _ _ ↦ G.cost_nonneg e)
      have he_pos := (Finset.mem_filter.mp he).1
      have hgt := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he_pos).1, by omega⟩
    have hsc_le_pot : G.socialCost σ ≤ G.rosenthalPotential σ :=
      socialCost_le_rosenthalPotential G σ
    have hpot_le : G.rosenthalPotential σ ≤ harmonicSum n * G.socialCost τ :=
      (hmin τ).trans (rosenthalPotential_le_harmonicSum_mul_socialCost G τ)
    have hHn_le : harmonicSum n ≤ 2 * L := by
      have h1 := harmonicSum_le_one_add_log hn1
      have hlog : Real.log (n : ℝ) ≤ L :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by linarith)
      linarith
    have htail_le : ∑ e ∈ E_tail, G.cost e ≤ 2 * L * G.socialCost τ :=
      hE_le_sc.trans (hsc_le_pot.trans (hpot_le.trans
        (mul_le_mul_of_nonneg_right hHn_le (G.socialCost_nonneg τ))))
    have hL_pos : 0 < L := by linarith
    have hmul := mul_le_mul_of_nonneg_left htail_le (div_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 36) hL_pos.le)
    have hsimp : (((2 : ℝ) ^ 36) / L) * (2 * L * G.socialCost τ) = ((2 : ℝ) ^ 37) * G.socialCost τ := by
      field_simp [hL_pos.ne']
    linarith
  -- Step 5: Combine and switch filter domain from `posEdges G` to `G.graph.edgeFinset`
  have hlight_eq :
      ∑ e ∈ G.graph.edgeFinset.filter
          (fun e ↦ 1 ≤ G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr),
          G.cost e * harmonicSum (G.edgeLoad σ e) =
      ∑ e ∈ E_light, G.cost e * harmonicSum (G.edgeLoad σ e) := by
    symm
    refine Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
    · have heE := (Finset.mem_filter.mp he).1
      have hcond := (Finset.mem_filter.mp he).2
      have hnp : ¬(0 < G.cost e) := fun hpos ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hpos⟩, hcond⟩)
      have hc0 : G.cost e = 0 := le_antisymm (not_lt.mp hnp) (G.cost_nonneg e)
      simp [hc0]
  have hband_eq :
      ∑ e ∈ G.graph.edgeFinset.filter
          (fun e ↦ G_thr < G.edgeLoad σ e ∧ G.edgeLoad σ e ≤ G_thr * M ^ 5), G.cost e =
      ∑ e ∈ E_band, G.cost e := by
    symm
    refine Finset.sum_subset (fun e he ↦ ?_) (fun e he hnot ↦ ?_)
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1, (Finset.mem_filter.mp he).2⟩
    · have heE := (Finset.mem_filter.mp he).1
      have hcond := (Finset.mem_filter.mp he).2
      have hnp : ¬(0 < G.cost e) := fun hpos ↦
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heE, hpos⟩, hcond⟩)
      exact le_antisymm (not_lt.mp hnp) (G.cost_nonneg e)
  rw [hlight_eq, hband_eq]
  have hsc_nn : 0 ≤ G.socialCost τ := G.socialCost_nonneg τ
  have hband_nn : 0 ≤ ∑ e ∈ E_band, G.cost e := Finset.sum_nonneg fun e _ ↦ G.cost_nonneg e
  have h1_le_gl : (1 : ℝ) ≤ Real.log (G_thr : ℝ) + ℓ := by linarith
  have hterm1 : (120 * (Real.log (G_thr : ℝ) + ℓ) + (2 : ℝ) ^ 38) * G.socialCost τ ≤
      ((2 : ℝ) ^ 38 + 200) * (Real.log (G_thr : ℝ) + ℓ) * G.socialCost τ := by
    refine mul_le_mul_of_nonneg_right ?_ hsc_nn
    have : (2 : ℝ) ^ 38 ≤ (2 : ℝ) ^ 38 * (Real.log (G_thr : ℝ) + ℓ) :=
      le_mul_of_one_le_right (by positivity) h1_le_gl
    linarith
  have hterm2 : 120 * ℓ * ∑ e ∈ E_band, G.cost e ≤
      ((2 : ℝ) ^ 38 + 200) * ℓ * ∑ e ∈ E_band, G.cost e := by
    refine mul_le_mul_of_nonneg_right ?_ hband_nn
    have : (120 : ℝ) ≤ (2 : ℝ) ^ 38 + 200 := by norm_num
    exact mul_le_mul_of_nonneg_right this (by linarith)
  linarith

end BandPotentialInequality

end TruthMines.Results.ShapleyPoSLogLog
