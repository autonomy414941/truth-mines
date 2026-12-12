import TruthMines.ErdosGyarfasPowerTwoCycles.CFourFreeDegeneracy

/-!
# Dyadic Subdivision Reductions and Sharpened `|L₂|` and Degree-Three Bounds

Establishes the structural and dyadic-subdivision properties of minimal counterexamples to the
Erdős–Gyárfás Power-of-Two Cycle Conjecture:

1. `isCycle_of_three_le_length_and_tail_nodup`: universal cycle criterion showing that any closed
   walk of length `≥ 3` with duplicate-free tail support is a simple cycle (`Walk.IsCycle`).
2. `exists_minimalErdosGyarfasCounterexample`: kernel-verified non-vacuity of lexicographically
   minimal `(n, |E(G)|)` counterexamples whenever `¬ ErdosGyarfasConjecture`.
3. `dyadic_subdivision_card_bounds`: general `2 ^ j`-subdivision (`j ≥ 1`) `2`-degeneracy and
   `C₄`-free Turán ceiling for pairwise internally vertex-disjoint path packings between vertices
   of any proper subset `S` (`|S| < n`), formalizing and sharpening Theorem 3.9 of Ducoffe and
   Dumitru (`arXiv:2609.28594`).
4. `minimal_counterexample_lowDegTwo_le_sub_five` and
   `minimal_counterexample_highDeg_three_mul_add_five_le`: proves `|L₂| ≤ 2h - 5` and
   `3h + 5 ≤ n` (equivalently `2n + 5 ≤ 3 |L|`) whenever `h ≥ 6` (and across all `h` whenever
   `n ≥ 20`), strictly sharpening Lemma 3.6, Theorem 3.7, and SAT constraints `(C₂)` and `(C₃)`
   of Ducoffe and Dumitru (`arXiv:2609.28594`).
-/

namespace TruthMines.ErdosGyarfasPowerTwoCycles

/-! ## Universal `Walk.IsCycle` criterion and generic `2`-degenerate edge bound -/

theorem isCycle_of_three_le_length_and_tail_nodup {V : Type*} {G : SimpleGraph V}
    {u : V} (W : G.Walk u u) (hlen : 3 ≤ W.length) (hnodup : W.support.tail.Nodup) :
    W.IsCycle := by
  match W with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons h₀ (.cons h₁ (.cons h₂ r)) =>
    let p := SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ r)
    change p.support.Nodup at hnodup
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨SimpleGraph.Walk.IsPath.mk' hnodup, ?_⟩
    intro hmem
    change _ ∈ (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ r)).edges at hmem
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
    have hcons_nd : (_ :: _ :: r.support).Nodup := hnodup
    rcases List.nodup_cons.mp hcons_nd with ⟨hv_not, hw_nd⟩
    rcases List.nodup_cons.mp hw_nd with ⟨hw_not, _⟩
    rcases hmem with hhead | htail
    · rcases Sym2.eq_iff.mp hhead with ⟨huv, _⟩ | ⟨huw, _⟩
      · exact G.ne_of_adj h₀ huv
      · exact hw_not (huw ▸ r.end_mem_support)
    · exact hv_not (SimpleGraph.Walk.snd_mem_support_of_mem_edges
        (SimpleGraph.Walk.cons h₂ r) htail)

lemma twoDegenerate_twiceEdgesIn_le_sub_six {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : IsTwoDegenerate G) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k + 2 → twiceEdgesIn G S ≤ 4 * S.card - 6 := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hle : twiceEdgesIn G S ≤ ∑ _v ∈ S, (S.card - 1) :=
      Finset.sum_le_sum fun v hv => degIn_le_card_sub_one G hv
    simp only [Finset.sum_const, smul_eq_mul, hS] at hle
    omega
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hdeg S hne with ⟨v₀, hv₀, hv₀_le⟩
    have hcard_er : (S.erase v₀).card = k + 2 := by
      rw [Finset.card_erase_of_mem hv₀]; omega
    have hih := ih (S.erase v₀) hcard_er
    have her := twiceEdgesIn_erase G hv₀
    change degIn G S v₀ ≤ 2 at hv₀_le
    omega

/-- Generic `2`-degenerate edge bound `|E(G)| ≤ 2 |V(G)| - 3` for `|V(G)| ≥ 2`. -/
theorem twoDegenerate_edges_le_two_mul_sub_three {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsTwoDegenerate G) (hn : 2 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 3 := by
  have h1 := twoDegenerate_twiceEdgesIn_le_sub_six hdeg
    (Fintype.card V - 2) Finset.univ (by simp; omega)
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset, Finset.card_univ] at h1
  omega

lemma card_edgeFinset_le_zero_of_card_le_one {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : Fintype.card V ≤ 1) :
    G.edgeFinset.card = 0 := by
  have hle : twiceEdgesIn G Finset.univ ≤ ∑ _v ∈ (Finset.univ : Finset V), (Fintype.card V - 1) := by
    refine Finset.sum_le_sum fun v hv => ?_
    simpa using degIn_le_card_sub_one G hv
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  rw [twiceEdgesIn_univ_eq_two_mul_card_edgeFinset] at hle
  have h0 : Fintype.card V - 1 = 0 := by omega
  rw [h0, mul_zero] at hle
  omega

/-! ## Counterexamples, minimal counterexamples, and graph transport -/

/-- A graph `G` on `Fin n` is a counterexample to the Erdős–Gyárfás Conjecture if `n > 0`,
every vertex has degree at least `3`, and `G` contains no power-of-two cycle. -/
def IsErdosGyarfasCounterexample {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  0 < n ∧ (∀ v : Fin n, 3 ≤ G.degree v) ∧ ¬ HasPowerOfTwoCycle G

/-- A counterexample `G` on `Fin n` is minimal if it lexicographically minimizes
`(n, G.edgeFinset.card)` over all counterexamples. -/
def IsMinimalErdosGyarfasCounterexample {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Prop :=
  IsErdosGyarfasCounterexample G ∧
  (∀ (m : ℕ), m < n →
    ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj], ¬ IsErdosGyarfasCounterexample G') ∧
  (∀ (G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj],
    G'.edgeFinset.card < G.edgeFinset.card → ¬ IsErdosGyarfasCounterexample G')

/-- Non-vacuity of minimal counterexamples: if the Erdős–Gyárfás Conjecture fails, there exists
a lexicographically minimal counterexample. -/
theorem exists_minimalErdosGyarfasCounterexample
    (hnot : ¬ ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, 3 ≤ G.degree v) → HasPowerOfTwoCycle G) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      IsMinimalErdosGyarfasCounterexample G := by
  classical
  have hex_n : ∃ n : ℕ, ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      @IsErdosGyarfasCounterexample n G inst := by
    push Not at hnot
    rcases hnot with ⟨n, hn, G, inst, hdeg, hcyc⟩
    exact ⟨n, G, inst, hn, hdeg, hcyc⟩
  let n₀ := Nat.find hex_n
  have hspec_n := Nat.find_spec hex_n
  have hmin_n : ∀ m < n₀, ¬ ∃ (G' : SimpleGraph (Fin m)) (inst : DecidableRel G'.Adj),
      @IsErdosGyarfasCounterexample m G' inst := fun m hm => Nat.find_min hex_n hm
  have hex_e : ∃ e : ℕ, ∃ (G : SimpleGraph (Fin n₀)) (inst : DecidableRel G.Adj),
      @IsErdosGyarfasCounterexample n₀ G inst ∧
        (let _ : DecidableRel G.Adj := inst; G.edgeFinset.card) = e := by
    rcases hspec_n with ⟨G, inst, hG⟩
    exact ⟨(let _ : DecidableRel G.Adj := inst; G.edgeFinset.card), G, inst, hG, rfl⟩
  let e₀ := Nat.find hex_e
  rcases Nat.find_spec hex_e with ⟨G₀, inst₀, hG₀, he₀⟩
  have hmin_e := fun e (he : e < e₀) => Nat.find_min hex_e he
  refine ⟨n₀, G₀, inst₀, ?_⟩
  let _ : DecidableRel G₀.Adj := inst₀
  refine ⟨hG₀, ?_, ?_⟩
  · intro m hm G' inst' hG'
    exact hmin_n m hm ⟨G', inst', hG'⟩
  · intro G' inst' hlt hG'
    rw [he₀] at hlt
    exact hmin_e (let _ : DecidableRel G'.Adj := inst'; G'.edgeFinset.card) hlt
      ⟨G', inst', hG', rfl⟩

private def transportGraph {α β : Type*} (e : α ≃ β) (H : SimpleGraph α) : SimpleGraph β where
  Adj b₁ b₂ := H.Adj (e.symm b₁) (e.symm b₂)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => H.ne_of_adj h rfl⟩

private instance instDecidableRelTransportGraph {α β : Type*} (e : α ≃ β)
    (H : SimpleGraph α) [DecidableRel H.Adj] : DecidableRel (transportGraph e H).Adj :=
  fun b₁ b₂ => inferInstanceAs (Decidable (H.Adj (e.symm b₁) (e.symm b₂)))

private def untransportWalk {α β : Type*} (e : α ≃ β) {H : SimpleGraph α} :
    ∀ {b₁ b₂ : β}, (transportGraph e H).Walk b₁ b₂ → H.Walk (e.symm b₁) (e.symm b₂)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons h (untransportWalk e p)

private lemma untransportWalk_length {α β : Type*} (e : α ≃ β) {H : SimpleGraph α}
    {b₁ b₂ : β} (w : (transportGraph e H).Walk b₁ b₂) :
    (untransportWalk e w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

private lemma untransportWalk_support {α β : Type*} (e : α ≃ β) {H : SimpleGraph α}
    {b₁ b₂ : β} (w : (transportGraph e H).Walk b₁ b₂) :
    (untransportWalk e w).support = w.support.map e.symm := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

private lemma transportGraph_degree {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (H : SimpleGraph α) [DecidableRel H.Adj] (b : β) :
    (transportGraph e H).degree b = H.degree (e.symm b) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) (fun x hx => ?_) (fun _ _ _ _ h => e.symm.injective h)
    (fun y hy => ⟨e y, ?_, e.symm_apply_apply y⟩)
  · rw [SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    change H.Adj (e.symm b) (e.symm (e y))
    rwa [e.symm_apply_apply]

private lemma transportGraph_no_powerOfTwoCycle {α β : Type*} (e : α ≃ β) {H : SimpleGraph α}
    (hno : ¬ HasPowerOfTwoCycle H) : ¬ HasPowerOfTwoCycle (transportGraph e H) := by
  rintro ⟨b, w, k, hcyc, hk2, hlen⟩
  let w' := untransportWalk e w
  have hw'_len : w'.length = 2 ^ k := by rw [untransportWalk_length, hlen]
  have hge3 : 3 ≤ w'.length := by
    have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    omega
  have htail : w'.support.tail.Nodup := by
    have hmap : w'.support.tail = w.support.tail.map e.symm := by
      rw [untransportWalk_support]
      cases w.support <;> rfl
    rw [hmap]
    exact hcyc.support_nodup.map e.symm.injective
  exact hno ⟨e.symm b, w', k, isCycle_of_three_le_length_and_tail_nodup w' hge3 htail, hk2, hw'_len⟩

private def liftSubtypeWalk {α : Type*} {M : SimpleGraph α} {T : Finset α}
    (MT : SimpleGraph ↥T) (hAdj : ∀ x y : ↥T, MT.Adj x y → M.Adj x.1 y.1) :
    ∀ {a b : ↥T}, MT.Walk a b → M.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hAdj _ _ h) (liftSubtypeWalk MT hAdj p)

private lemma liftSubtypeWalk_length {α : Type*} {M : SimpleGraph α} {T : Finset α}
    (MT : SimpleGraph ↥T) (hAdj : ∀ x y : ↥T, MT.Adj x y → M.Adj x.1 y.1)
    {a b : ↥T} (p : MT.Walk a b) :
    (liftSubtypeWalk MT hAdj p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftSubtypeWalk, ih]

private lemma liftSubtypeWalk_support {α : Type*} {M : SimpleGraph α} {T : Finset α}
    (MT : SimpleGraph ↥T) (hAdj : ∀ x y : ↥T, MT.Adj x y → M.Adj x.1 y.1)
    {a b : ↥T} (p : MT.Walk a b) :
    (liftSubtypeWalk MT hAdj p).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftSubtypeWalk, ih]

/-- Any `2^k`-cycle-free simple graph on fewer than `n` vertices is `2`-degenerate when `(n, G)`
is a minimal counterexample. -/
theorem twoDegenerate_of_no_powerOfTwoCycle_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {α : Type*} [DecidableEq α] [Fintype α] (hcard_lt : Fintype.card α < n)
    (M : SimpleGraph α) [DecidableRel M.Adj] (hnoM : ¬ HasPowerOfTwoCycle M) :
    IsTwoDegenerate M := by
  by_contra hnot_deg
  dsimp [IsTwoDegenerate] at hnot_deg
  push Not at hnot_deg
  rcases hnot_deg with ⟨T, hT_ne, hT_min⟩
  let MT : SimpleGraph ↥T := {
    Adj := fun x y => M.Adj x.1 y.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => M.ne_of_adj h rfl⟩
  }
  let _ : DecidableRel MT.Adj := fun x y => inferInstanceAs (Decidable (M.Adj x.1 y.1))
  have hMT_card_pos : 0 < Fintype.card ↥T := by
    rw [Fintype.card_coe]; exact Finset.card_pos.mpr hT_ne
  have hMT_card_lt : Fintype.card ↥T < n := by
    have hle : T.card ≤ Fintype.card α := Finset.card_le_univ T
    rw [Fintype.card_coe]; omega
  have hMT_deg : ∀ x : ↥T, 3 ≤ MT.degree x := by
    intro x
    have hge : 3 ≤ (T.filter (M.Adj x.1)).card := by
      have h := hT_min x.1 x.2; omega
    have heq : MT.degree x = (T.filter (M.Adj x.1)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
      · rw [MT.mem_neighborFinset] at hy
        exact Finset.mem_filter.mpr ⟨y.2, hy⟩
      · rcases Finset.mem_filter.mp hz with ⟨hzT, hadj⟩
        exact ⟨⟨z, hzT⟩, (MT.mem_neighborFinset _ _).mpr hadj, rfl⟩
    omega
  have hMT_no : ¬ HasPowerOfTwoCycle MT := by
    rintro ⟨x₀, w, k, hcyc, hk2, hlen⟩
    let w' := liftSubtypeWalk MT (fun _ _ h => h) w
    have hw'_len : w'.length = 2 ^ k := by rw [liftSubtypeWalk_length, hlen]
    have hge3 : 3 ≤ w'.length := by
      have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      omega
    have htail : w'.support.tail.Nodup := by
      have hmap : w'.support.tail = w.support.tail.map Subtype.val := by
        rw [liftSubtypeWalk_support]; cases w.support <;> rfl
      rw [hmap]
      exact hcyc.support_nodup.map Subtype.val_injective
    exact hnoM ⟨x₀.1, w', k, isCycle_of_three_le_length_and_tail_nodup w' hge3 htail, hk2, hw'_len⟩
  let e := Fintype.equivFin ↥T
  let G' := transportGraph e MT
  have hG'_ce : IsErdosGyarfasCounterexample G' := by
    refine ⟨hMT_card_pos, ?_, transportGraph_no_powerOfTwoCycle e hMT_no⟩
    intro v
    rw [transportGraph_degree]
    exact hMT_deg (e.symm v)
  exact hminG.2.1 (Fintype.card ↥T) hMT_card_lt G' hG'_ce

/-! ## General `2 ^ j`-subdivision path-packing engine -/

/-- A simple path block of length `m` in `G` connecting two distinct endpoints in `S` through
internal vertices `intern` lying strictly outside `S`. -/
structure SubdivBlock {V : Type*} (G : SimpleGraph V) (S : Finset V) (m : ℕ) where
  left : V
  right : V
  intern : List V
  left_mem : left ∈ S
  right_mem : right ∈ S
  left_ne_right : left ≠ right
  walk : G.Walk left right
  walk_length : walk.length = m
  support_eq : walk.support = left :: (intern ++ [right])
  intern_nodup : intern.Nodup
  intern_notMem : ∀ u ∈ intern, u ∉ S

/-- Construct a length-`2` (`2 ^ 1`) subdivision block `x ~ u ~ y`. -/
def mkTwoSubdivBlock {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {x u y : V} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∉ S) (hxy : x ≠ y)
    (h1 : G.Adj x u) (h2 : G.Adj u y) : SubdivBlock G S 2 where
  left := x
  right := y
  intern := [u]
  left_mem := hx
  right_mem := hy
  left_ne_right := hxy
  walk := SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
  walk_length := rfl
  support_eq := rfl
  intern_nodup := List.nodup_singleton u
  intern_notMem := fun _ hw => (List.mem_singleton.mp hw) ▸ hu

/-- Construct a length-`4` (`2 ^ 2`) subdivision block `x ~ u₁ ~ u₂ ~ u₃ ~ y`. -/
def mkFourSubdivBlock {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {x u₁ u₂ u₃ y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S) (hu₃ : u₃ ∉ S)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (ha1 : G.Adj x u₁) (ha2 : G.Adj u₁ u₂) (ha3 : G.Adj u₂ u₃) (ha4 : G.Adj u₃ y) :
    SubdivBlock G S 4 where
  left := x
  right := y
  intern := [u₁, u₂, u₃]
  left_mem := hx
  right_mem := hy
  left_ne_right := hxy
  walk := SimpleGraph.Walk.cons ha1
    (SimpleGraph.Walk.cons ha2
      (SimpleGraph.Walk.cons ha3 (SimpleGraph.Walk.cons ha4 SimpleGraph.Walk.nil)))
  walk_length := rfl
  support_eq := rfl
  intern_nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
    exact ⟨⟨h12, h13⟩, h23, not_false, trivial⟩
  intern_notMem := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact hu₁
    · exact hu₂
    · exact hu₃

private def orientBlockWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (b : SubdivBlock G S m) {x y : V}
    (hor : (b.left = x ∧ b.right = y) ∨ (b.left = y ∧ b.right = x)) : G.Walk x y :=
  if h : b.left = x ∧ b.right = y then
    b.walk.copy h.1 h.2
  else
    have h' : b.left = y ∧ b.right = x := hor.resolve_left h
    b.walk.reverse.copy h'.2 h'.1

private def orientBlockIntern {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (b : SubdivBlock G S m) {x y : V}
    (_hor : (b.left = x ∧ b.right = y) ∨ (b.left = y ∧ b.right = x)) : List V :=
  if b.left = x ∧ b.right = y then b.intern else b.intern.reverse

private lemma orientBlock_spec {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    (b : SubdivBlock G S m) {x y : V}
    (hor : (b.left = x ∧ b.right = y) ∨ (b.left = y ∧ b.right = x)) :
    (orientBlockWalk b hor).length = m ∧
    (orientBlockWalk b hor).support.tail = orientBlockIntern b hor ++ [y] ∧
    (orientBlockIntern b hor).Nodup ∧
    (∀ u, u ∈ orientBlockIntern b hor ↔ u ∈ b.intern) := by
  dsimp [orientBlockWalk, orientBlockIntern]
  split_ifs with h
  · rcases h with ⟨hx, hy⟩
    refine ⟨?_, ?_, b.intern_nodup, fun _ => Iff.rfl⟩
    · rw [SimpleGraph.Walk.length_copy, b.walk_length]
    · rw [SimpleGraph.Walk.support_copy, b.support_eq, hy]; rfl
  · have h' : b.left = y ∧ b.right = x := hor.resolve_left h
    rcases h' with ⟨hy, hx⟩
    refine ⟨?_, ?_, List.nodup_reverse.mpr b.intern_nodup, fun _ => List.mem_reverse⟩
    · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_reverse, b.walk_length]
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, b.support_eq, hy]
      simp [List.reverse_cons, List.reverse_append]

private def subdivGraph {V : Type*} {G : SimpleGraph V} {S : Finset V} {m k : ℕ}
    (f : Fin k → SubdivBlock G S m) : SimpleGraph ↥S where
  Adj x y := ∃ i : Fin k,
    ((f i).left = x.1 ∧ (f i).right = y.1) ∨ ((f i).left = y.1 ∧ (f i).right = x.1)
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  loopless := ⟨fun _ ⟨i, h⟩ =>
    (f i).left_ne_right (h.elim (fun ⟨h1, h2⟩ => h1.trans h2.symm)
      (fun ⟨h1, h2⟩ => h1.trans h2.symm))⟩

private def subdivEdgeOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {m k : ℕ}
    (f : Fin k → SubdivBlock G S m) (i : Fin k) : Sym2 ↥S :=
  s(⟨(f i).left, (f i).left_mem⟩, ⟨(f i).right, (f i).right_mem⟩)

private noncomputable def liftSubdivWalk {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m k : ℕ} (f : Fin k → SubdivBlock G S m) :
    ∀ {x y : ↥S}, (subdivGraph f).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => .nil
  | _, _, .cons hadj q =>
    (orientBlockWalk (f (Classical.choose hadj)) (Classical.choose_spec hadj)).append
      (liftSubdivWalk f q)

private lemma liftSubdivWalk_props {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m k : ℕ} (f : Fin k → SubdivBlock G S m)
    (hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → List.Disjoint (f i₁).intern (f i₂).intern)
    {x z : ↥S} (p : (subdivGraph f).Walk x z)
    (hedges_nd : p.edges.Nodup) (htail_nd : p.support.tail.Nodup) :
    (liftSubdivWalk f p).length = m * p.length ∧
    (∀ u ∈ (liftSubdivWalk f p).support.tail,
      (u ∈ S ∧ u ∈ p.support.tail.map Subtype.val) ∨
      (u ∉ S ∧ ∃ i : Fin k, subdivEdgeOf f i ∈ p.edges ∧ u ∈ (f i).intern)) ∧
    (liftSubdivWalk f p).support.tail.Nodup := by
  induction p with
  | nil =>
    simp [liftSubdivWalk]
  | @cons x y z hadj q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hedges_nd
    rcases hedges_nd with ⟨hxy_not_q, hq_edges_nd⟩
    have hq_sup : q.support = y :: q.support.tail := by cases q <;> rfl
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, hq_sup, List.nodup_cons] at htail_nd
    rcases htail_nd with ⟨hy_not_q, hq_tail_nd⟩
    rcases ih hq_edges_nd hq_tail_nd with ⟨hq_len, hq_mem, hq_nd⟩
    let i := Classical.choose hadj
    have hor : ((f i).left = x.1 ∧ (f i).right = y.1) ∨
        ((f i).left = y.1 ∧ (f i).right = x.1) := Classical.choose_spec hadj
    rcases orientBlock_spec (f i) hor with ⟨hb_len, hb_tail, hb_nd, hb_mem⟩
    have hedge_eq : subdivEdgeOf f i = s(x, y) := by
      dsimp [subdivEdgeOf]
      rw [Sym2.eq_iff]
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    have hlen_tot : (liftSubdivWalk f (.cons hadj q)).length =
        m * (SimpleGraph.Walk.cons hadj q).length := by
      dsimp [liftSubdivWalk]
      rw [SimpleGraph.Walk.length_append, hb_len, hq_len]
      ring
    have htail_eq : (liftSubdivWalk f (.cons hadj q)).support.tail =
        (orientBlockIntern (f i) hor ++ [y.1]) ++ (liftSubdivWalk f q).support.tail := by
      dsimp [liftSubdivWalk]
      rw [SimpleGraph.Walk.tail_support_append, hb_tail]
    have hmem_tot : ∀ u ∈ (liftSubdivWalk f (.cons hadj q)).support.tail,
        (u ∈ S ∧ u ∈ (SimpleGraph.Walk.cons hadj q).support.tail.map Subtype.val) ∨
        (u ∉ S ∧ ∃ i' : Fin k, subdivEdgeOf f i' ∈ (SimpleGraph.Walk.cons hadj q).edges ∧
          u ∈ (f i').intern) := by
      intro u hu
      rw [htail_eq, List.mem_append, List.mem_append, List.mem_singleton] at hu
      rcases hu with (huL | rfl) | huQ
      · have hu_in : u ∈ (f i).intern := (hb_mem u).mp huL
        refine Or.inr ⟨(f i).intern_notMem u hu_in, i, ?_, hu_in⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons, hedge_eq]
        exact Or.inl rfl
      · refine Or.inl ⟨y.2, ?_⟩
        simp [SimpleGraph.Walk.support_cons]
      · rcases hq_mem u huQ with ⟨huS, hu_map⟩ | ⟨hu_notS, i', hi'_e, hu_in⟩
        · refine Or.inl ⟨huS, ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.tail_cons, hq_sup, List.map_cons, List.mem_cons]
          exact Or.inr hu_map
        · refine Or.inr ⟨hu_notS, i', ?_, hu_in⟩
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
          exact Or.inr hi'_e
    have hfirst_nd : (orientBlockIntern (f i) hor ++ [y.1]).Nodup := by
      rw [List.nodup_append']
      refine ⟨hb_nd, List.nodup_singleton y.1, ?_⟩
      intro u huL huy
      rw [List.mem_singleton] at huy
      subst huy
      exact (f i).intern_notMem y.1 ((hb_mem y.1).mp huL) y.2
    have hnd_tot : (liftSubdivWalk f (.cons hadj q)).support.tail.Nodup := by
      rw [htail_eq, List.nodup_append']
      refine ⟨hfirst_nd, hq_nd, ?_⟩
      intro u hu1 hu2
      rw [List.mem_append, List.mem_singleton] at hu1
      rcases hq_mem u hu2 with ⟨huS, hu_map⟩ | ⟨hu_notS, i', hi'_e, hu_in'⟩
      · rcases hu1 with huL | rfl
        · exact (f i).intern_notMem u ((hb_mem u).mp huL) huS
        · rcases List.mem_map.mp hu_map with ⟨y', hy'_mem, hy'_eq⟩
          have hy_eq : y' = y := Subtype.ext hy'_eq
          exact hy_not_q (hy_eq ▸ hy'_mem)
      · rcases hu1 with huL | rfl
        · have hu_in : u ∈ (f i).intern := (hb_mem u).mp huL
          by_cases hii' : i = i'
          · subst hii'
            rw [hedge_eq] at hi'_e
            exact hxy_not_q hi'_e
          · exact hdisj i i' hii' hu_in hu_in'
        · exact hu_notS y.2
    exact ⟨hlen_tot, hmem_tot, hnd_tot⟩

/-- **General `2 ^ j`-Subdivision Packing Theorem (Ducoffe–Dumitru Theorem 3.9 + `C₄`-Free
Sharpening)**: in any minimal counterexample `G` on `Fin n`, any family of `k` pairwise internally
vertex-disjoint `2 ^ j`-subdivision blocks (`j ≥ 1`) connecting vertices of a proper subset
`S` (`|S| < n`) satisfies `k = 0` if `|S| ≤ 1`, `k ≤ 2 |S| - 3` if `|S| ≥ 2`, `k ≤ 2 |S| - 4` if
`|S| ≥ 4`, and `k ≤ 2 |S| - 5` if `|S| ≥ 6`. -/
theorem dyadic_subdivision_card_bounds {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {S : Finset (Fin n)} (hS_lt : S.card < n)
    {j : ℕ} (hj : 1 ≤ j) {k : ℕ} (f : Fin k → SubdivBlock G S (2 ^ j))
    (hdisj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → List.Disjoint (f i₁).intern (f i₂).intern) :
    (S.card ≤ 1 → k = 0) ∧
    (2 ≤ S.card → k ≤ 2 * S.card - 3) ∧
    (4 ≤ S.card → k ≤ 2 * S.card - 4) ∧
    (6 ≤ S.card → k ≤ 2 * S.card - 5) := by
  classical
  let M := subdivGraph f
  have hno_G : ¬ HasPowerOfTwoCycle G := hminG.1.2.2
  have hinj : Function.Injective (subdivEdgeOf f) := by
    intro i₁ i₂ heq
    by_contra hne
    dsimp [subdivEdgeOf] at heq
    rw [Sym2.eq_iff] at heq
    have hor : ((f i₂).left = (f i₁).right ∧ (f i₂).right = (f i₁).left) ∨
        ((f i₂).left = (f i₁).left ∧ (f i₂).right = (f i₁).right) := by
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
      · exact Or.inl ⟨(congrArg Subtype.val h2).symm, (congrArg Subtype.val h1).symm⟩
    rcases orientBlock_spec (f i₂) hor with ⟨hw2_len, hw2_tail, hw2_nd, hw2_mem⟩
    let W : G.Walk (f i₁).left (f i₁).left :=
      (f i₁).walk.append (orientBlockWalk (f i₂) hor)
    have hW_len : W.length = 2 ^ (j + 1) := by
      dsimp [W]
      rw [SimpleGraph.Walk.length_append, (f i₁).walk_length, hw2_len, pow_succ]
      ring
    have hpow_ge : 4 ≤ 2 ^ (j + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j + 1)
    have hW_ge3 : 3 ≤ W.length := by omega
    have h1_tail : (f i₁).walk.support.tail = (f i₁).intern ++ [(f i₁).right] := by
      rw [(f i₁).support_eq]; rfl
    have hW_tail_eq : W.support.tail =
        ((f i₁).intern ++ [(f i₁).right]) ++
          (orientBlockIntern (f i₂) hor ++ [(f i₁).left]) := by
      dsimp [W]
      rw [SimpleGraph.Walk.tail_support_append, h1_tail, hw2_tail]
    have hnd1 : ((f i₁).intern ++ [(f i₁).right]).Nodup := by
      rw [List.nodup_append']
      refine ⟨(f i₁).intern_nodup, List.nodup_singleton _, fun u hu1 hu2 => ?_⟩
      rw [List.mem_singleton] at hu2; subst hu2
      exact (f i₁).intern_notMem _ hu1 (f i₁).right_mem
    have hnd2 : (orientBlockIntern (f i₂) hor ++ [(f i₁).left]).Nodup := by
      rw [List.nodup_append']
      refine ⟨hw2_nd, List.nodup_singleton _, fun u hu1 hu2 => ?_⟩
      rw [List.mem_singleton] at hu2; subst hu2
      exact (f i₂).intern_notMem _ ((hw2_mem _).mp hu1) (f i₁).left_mem
    have hW_nd : W.support.tail.Nodup := by
      rw [hW_tail_eq, List.nodup_append']
      refine ⟨hnd1, hnd2, fun u hu1 hu2 => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hu1 hu2
      rcases hu1 with hu1L | rfl <;> rcases hu2 with hu2L | h2eq
      · exact hdisj i₁ i₂ hne hu1L ((hw2_mem u).mp hu2L)
      · subst h2eq
        exact (f i₁).intern_notMem _ hu1L (f i₁).left_mem
      · exact (f i₂).intern_notMem _ ((hw2_mem _).mp hu2L) (f i₁).right_mem
      · exact (f i₁).left_ne_right h2eq.symm
    exact hno_G ⟨(f i₁).left, W, j + 1,
      isCycle_of_three_le_length_and_tail_nodup W hW_ge3 hW_nd, by omega, hW_len⟩
  have hk_le_M : k ≤ M.edgeFinset.card := by
    have hsub : (Finset.univ : Finset (Fin k)).image (subdivEdgeOf f) ⊆ M.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hcard_im : ((Finset.univ : Finset (Fin k)).image (subdivEdgeOf f)).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← hcard_im]
    exact Finset.card_le_card hsub
  have hM_no : ¬ HasPowerOfTwoCycle M := by
    rintro ⟨x₀, w, t, hcyc, ht2, hlen⟩
    rcases liftSubdivWalk_props f hdisj w hcyc.isTrail.edges_nodup hcyc.support_nodup with
      ⟨hW_len, _, hW_nd⟩
    rw [hlen, ← pow_add] at hW_len
    have hpow_ge : 4 ≤ 2 ^ (j + t) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j + t)
    have hW_ge3 : 3 ≤ (liftSubdivWalk f w).length := by omega
    exact hno_G ⟨x₀.1, liftSubdivWalk f w, j + t,
      isCycle_of_three_le_length_and_tail_nodup _ hW_ge3 hW_nd, by omega, hW_len⟩
  have hM_no4 : ¬ HasFourCycle M := fun h4 => hM_no (hasFourCycle_imp_hasPowerOfTwoCycle h4)
  have hM_card : Fintype.card ↥S = S.card := Fintype.card_coe S
  have hM_deg : IsTwoDegenerate M :=
    twoDegenerate_of_no_powerOfTwoCycle_lt hminG (by rw [hM_card]; exact hS_lt) M hM_no
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    have h0 := card_edgeFinset_le_zero_of_card_le_one (G := M) (by rw [hM_card]; exact h1)
    omega
  · intro h2
    have hle := twoDegenerate_edges_le_two_mul_sub_three hM_deg (by rw [hM_card]; exact h2)
    rw [hM_card] at hle; omega
  · intro h4
    have hle := cFourFree_twoDegenerate_edges_le_two_mul_sub_four hM_no4 hM_deg
      (by rw [hM_card]; exact h4)
    rw [hM_card] at hle; omega
  · intro h6
    have hle := cFourFree_twoDegenerate_edges_le_two_mul_sub_five hM_no4 hM_deg
      (by rw [hM_card]; exact h6)
    rw [hM_card] at hle; omega

/-! ## Vertex-degree partition `(L₀, L₁, L₂, H₄, H₅)` of a minimal counterexample -/

/-- Degree-`3` vertex set `L` of `G`. -/
def lowDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 3)

/-- High-degree (`≥ 4`) vertex set `H` of `G`. -/
def highDegVerts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => 4 ≤ G.degree v)

/-- Degree-`3` vertices with `0` neighbors in `H`. -/
def lowDegZero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  (lowDegVerts G).filter (fun v => degIn G (highDegVerts G) v = 0)

/-- Degree-`3` vertices with `1` neighbor in `H`. -/
def lowDegOne {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  (lowDegVerts G).filter (fun v => degIn G (highDegVerts G) v = 1)

/-- Degree-`3` vertices with `2` neighbors in `H`. -/
def lowDegTwo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  (lowDegVerts G).filter (fun v => degIn G (highDegVerts G) v = 2)

/-- Degree-`4` vertices `H₄ ⊆ H`. -/
def highDegFour {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => G.degree v = 4)

/-- Degree-`≥ 5` vertices `H₅ ⊆ H`. -/
def highDegGeFive {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter (fun v => 5 ≤ G.degree v)

/-- No proper nonempty subset `S` of a minimal counterexample can have minimum induced degree
at least `3`. -/
theorem minimal_counterexample_no_sub_minDeg_three {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {S : Finset (Fin n)} (hS_ne : S.Nonempty) (hS_lt : S.card < n) :
    ¬ (∀ v ∈ S, 3 ≤ degIn G S v) := by
  intro hall
  let MS : SimpleGraph ↥S := {
    Adj := fun x y => G.Adj x.1 y.1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩
  }
  let _ : DecidableRel MS.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.1 y.1))
  have hMS_no : ¬ HasPowerOfTwoCycle MS := by
    rintro ⟨x₀, w, k, hcyc, hk2, hlen⟩
    let w' := liftSubtypeWalk MS (fun _ _ h => h) w
    have hw'_len : w'.length = 2 ^ k := by rw [liftSubtypeWalk_length, hlen]
    have hge3 : 3 ≤ w'.length := by
      have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      omega
    have htail : w'.support.tail.Nodup := by
      have hmap : w'.support.tail = w.support.tail.map Subtype.val := by
        rw [liftSubtypeWalk_support]; cases w.support <;> rfl
      rw [hmap]; exact hcyc.support_nodup.map Subtype.val_injective
    exact hminG.1.2.2 ⟨x₀.1, w', k,
      isCycle_of_three_le_length_and_tail_nodup w' hge3 htail, hk2, hw'_len⟩
  have hMS_deg2 : IsTwoDegenerate MS :=
    twoDegenerate_of_no_powerOfTwoCycle_lt hminG (by rw [Fintype.card_coe]; exact hS_lt) MS hMS_no
  rcases hMS_deg2 Finset.univ ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩, Finset.mem_univ _⟩ with
    ⟨v₀, _, hv₀_le⟩
  have heq : (Finset.univ.filter (MS.Adj v₀)).card = degIn G S v₀.1 := by
    dsimp [degIn]
    refine Finset.card_bij (fun y _ => y.1) (fun y hy => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
    · exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
    · rcases Finset.mem_filter.mp hz with ⟨hzS, hadj⟩
      exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hge3 := hall v₀.1 v₀.2
  omega

private def liftSubgraphWalk {V : Type*} {G G' : SimpleGraph V}
    (hsub : ∀ {u v : V}, G'.Adj u v → G.Adj u v) :
    ∀ {a b : V}, G'.Walk a b → G.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hsub h) (liftSubgraphWalk hsub p)

private lemma liftSubgraphWalk_length {V : Type*} {G G' : SimpleGraph V}
    (hsub : ∀ {u v : V}, G'.Adj u v → G.Adj u v)
    {a b : V} (p : G'.Walk a b) :
    (liftSubgraphWalk hsub p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftSubgraphWalk, ih]

private lemma liftSubgraphWalk_support {V : Type*} {G G' : SimpleGraph V}
    (hsub : ∀ {u v : V}, G'.Adj u v → G.Adj u v)
    {a b : V} (p : G'.Walk a b) :
    (liftSubgraphWalk hsub p).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftSubgraphWalk, ih]

/-- No edge in a minimal counterexample joins two vertices of degree at least `4` (`H` is an
independent set). -/
theorem minimal_counterexample_no_adj_high {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    {x y : Fin n} (hx : x ∈ highDegVerts G) (hy : y ∈ highDegVerts G) :
    ¬ G.Adj x y := by
  intro hadj_xy
  have hxy_ne : x ≠ y := G.ne_of_adj hadj_xy
  have hx4 : 4 ≤ G.degree x := (Finset.mem_filter.mp hx).2
  have hy4 : 4 ≤ G.degree y := (Finset.mem_filter.mp hy).2
  let G' : SimpleGraph (Fin n) := {
    Adj := fun u v => G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim (Or.inr ∘ And.symm) (Or.inl ∘ And.symm))⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => G.ne_of_adj h1 rfl⟩
  }
  let _ : DecidableRel G'.Adj := fun u v =>
    inferInstanceAs (Decidable (G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))))
  have hG'_lt : G'.edgeFinset.card < G.edgeFinset.card := by
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro e he
      refine Sym2.ind (fun u v he => ?_) e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact he.1
    · intro hsub
      have hmem : s(x, y) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hadj_xy
      have hmem' := (G'.mem_edgeFinset).mp (hsub hmem)
      exact hmem'.2 (Or.inl ⟨rfl, rfl⟩)
  have hG'_deg : ∀ u : Fin n, 3 ≤ G'.degree u := by
    intro u
    by_cases hux : u = x
    · subst hux
      have hsub : G.neighborFinset u \ {y} ⊆ G'.neighborFinset u := by
        intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvne⟩
        rw [Finset.mem_singleton] at hvne
        rw [G.mem_neighborFinset] at hvN
        rw [G'.mem_neighborFinset]
        refine ⟨hvN, ?_⟩
        rintro (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hvne h2
        · exact hxy_ne h1
      have hy_mem : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hadj_xy
      have hc : (G.neighborFinset u \ {y}).card = G.degree u - 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hy_mem),
          Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [hc, SimpleGraph.card_neighborFinset_eq_degree] at hle
      omega
    · by_cases huy : u = y
      · subst huy
        have hsub : G.neighborFinset u \ {x} ⊆ G'.neighborFinset u := by
          intro v hv
          rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvne⟩
          rw [Finset.mem_singleton] at hvne
          rw [G.mem_neighborFinset] at hvN
          rw [G'.mem_neighborFinset]
          refine ⟨hvN, ?_⟩
          rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact hxy_ne.symm h1
          · exact hvne h2
        have hx_mem : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hadj_xy.symm
        have hc : (G.neighborFinset u \ {x}).card = G.degree u - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hx_mem),
            Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]
        have hle := Finset.card_le_card hsub
        rw [hc, SimpleGraph.card_neighborFinset_eq_degree] at hle
        omega
      · have heq : G'.neighborFinset u = G.neighborFinset u := by
          ext v
          simp only [SimpleGraph.mem_neighborFinset]
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hux h1
          · exact huy h1
        rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
          SimpleGraph.card_neighborFinset_eq_degree]
        exact hminG.1.2.1 u
  have hG'_no : ¬ HasPowerOfTwoCycle G' := by
    rintro ⟨u₀, w, k, hcyc, hk2, hlen⟩
    let w' := liftSubgraphWalk (G := G) (G' := G') (fun h => h.1) w
    have hw'_len : w'.length = 2 ^ k := by rw [liftSubgraphWalk_length, hlen]
    have hge3 : 3 ≤ w'.length := by
      have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
      omega
    have htail : w'.support.tail.Nodup := by
      have hsup : w'.support = w.support := liftSubgraphWalk_support _ w
      rw [hsup]
      exact hcyc.support_nodup
    exact hminG.1.2.2 ⟨u₀, w', k,
      isCycle_of_three_le_length_and_tail_nodup w' hge3 htail, hk2, hw'_len⟩
  exact hminG.2.2 G' hG'_lt ⟨hminG.1.1, hG'_deg, hG'_no⟩

/-- Master structural identities for the partition `(L₀, L₁, L₂, H₄, H₅)` of any minimal
counterexample `G`. -/
theorem minimal_counterexample_partition_props {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G) :
    10 ≤ n ∧
    ¬ HasFourCycle G ∧
    Disjoint (lowDegVerts G) (highDegVerts G) ∧
    lowDegVerts G ∪ highDegVerts G = Finset.univ ∧
    (lowDegVerts G).card + (highDegVerts G).card = n ∧
    1 ≤ (lowDegVerts G).card ∧
    (highDegVerts G).card < n ∧
    Disjoint (highDegFour G) (highDegGeFive G) ∧
    highDegFour G ∪ highDegGeFive G = highDegVerts G ∧
    (highDegFour G).card + (highDegGeFive G).card = (highDegVerts G).card ∧
    twiceEdgesIn G (highDegVerts G) = 0 ∧
    (∀ v ∈ lowDegVerts G, 1 ≤ degIn G (lowDegVerts G) v) ∧
    Disjoint (lowDegZero G) (lowDegOne G) ∧
    Disjoint (lowDegZero G ∪ lowDegOne G) (lowDegTwo G) ∧
    (lowDegZero G ∪ lowDegOne G) ∪ lowDegTwo G = lowDegVerts G ∧
    (lowDegZero G).card + (lowDegOne G).card + (lowDegTwo G).card = (lowDegVerts G).card ∧
    (∀ v ∈ lowDegZero G, degIn G (lowDegVerts G) v = 3 ∧ degIn G (highDegVerts G) v = 0) ∧
    (∀ v ∈ lowDegOne G, degIn G (lowDegVerts G) v = 2 ∧ degIn G (highDegVerts G) v = 1) ∧
    (∀ v ∈ lowDegTwo G, degIn G (lowDegVerts G) v = 1 ∧ degIn G (highDegVerts G) v = 2) ∧
    (∑ x ∈ highDegVerts G, G.degree x) = (lowDegOne G).card + 2 * (lowDegTwo G).card ∧
    4 * (highDegVerts G).card ≤ (lowDegOne G).card + 2 * (lowDegTwo G).card ∧
    2 * G.edgeFinset.card =
      3 * (lowDegZero G).card + 4 * (lowDegOne G).card + 5 * (lowDegTwo G).card := by
  have : Nonempty (Fin n) := ⟨⟨0, hminG.1.1⟩⟩
  have hno4 : ¬ HasFourCycle G := fun h4 => hminG.1.2.2 (hasFourCycle_imp_hasPowerOfTwoCycle h4)
  have hn10 : 10 ≤ n := by
    have h := cFourFree_minDegree_three_card_ge_ten hno4 hminG.1.2.1
    rwa [Fintype.card_fin] at h
  have hLH_disj : Disjoint (lowDegVerts G) (highDegVerts G) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hLH_union : lowDegVerts G ∪ highDegVerts G = Finset.univ := by
    ext v; simp only [lowDegVerts, highDegVerts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have h3 := hminG.1.2.1 v; omega
  have hLH_card : (lowDegVerts G).card + (highDegVerts G).card = n := by
    have h := Finset.card_union_of_disjoint hLH_disj
    rw [hLH_union, Finset.card_fin] at h; exact h.symm
  have hH_edges0 : twiceEdgesIn G (highDegVerts G) = 0 := by
    dsimp [twiceEdgesIn, degIn]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun y hy hadj => minimal_counterexample_no_adj_high hminG hx hy hadj
  have hL_pos : 1 ≤ (lowDegVerts G).card := by
    let v₀ : Fin n := ⟨0, hminG.1.1⟩
    by_cases hv₀ : v₀ ∈ lowDegVerts G
    · exact Finset.card_pos.mpr ⟨v₀, hv₀⟩
    · have hv₀H : v₀ ∈ highDegVerts G := by
        have hu : v₀ ∈ lowDegVerts G ∪ highDegVerts G := by rw [hLH_union]; exact Finset.mem_univ v₀
        exact (Finset.mem_union.mp hu).resolve_left hv₀
      have hdeg_pos : 0 < (G.neighborFinset v₀).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have h4 := (Finset.mem_filter.mp hv₀H).2; omega
      rcases Finset.card_pos.mp hdeg_pos with ⟨u, huN⟩
      have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp huN
      have hu_notH : u ∉ highDegVerts G := fun huH =>
        minimal_counterexample_no_adj_high hminG hv₀H huH hadj
      have huL : u ∈ lowDegVerts G := by
        have hu : u ∈ lowDegVerts G ∪ highDegVerts G := by rw [hLH_union]; exact Finset.mem_univ u
        exact (Finset.mem_union.mp hu).resolve_right hu_notH
      exact Finset.card_pos.mpr ⟨u, huL⟩
  have hH_lt : (highDegVerts G).card < n := by omega
  have hH45_disj : Disjoint (highDegFour G) (highDegGeFive G) :=
    Finset.disjoint_left.mpr fun v h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hH45_union : highDegFour G ∪ highDegGeFive G = highDegVerts G := by
    ext v; simp only [highDegFour, highDegGeFive, highDegVerts, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hH45_card : (highDegFour G).card + (highDegGeFive G).card = (highDegVerts G).card := by
    have h := Finset.card_union_of_disjoint hH45_disj
    rw [hH45_union] at h; exact h.symm
  have hdeg_split : ∀ v : Fin n,
      degIn G (lowDegVerts G) v + degIn G (highDegVerts G) v = G.degree v := by
    intro v
    rw [← degIn_disjoint_union G hLH_disj v, hLH_union, degIn_univ_eq_degree]
  have hL_has_L : ∀ v ∈ lowDegVerts G, 1 ≤ degIn G (lowDegVerts G) v := by
    intro v hvL
    by_contra h0
    have hdegL0 : degIn G (lowDegVerts G) v = 0 := by omega
    let S := (Finset.univ : Finset (Fin n)).erase v
    have hS_card : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hS_lt : S.card < n := by omega
    refine minimal_counterexample_no_sub_minDeg_three hminG hS_ne hS_lt ?_
    intro w hwS
    have hins : (Finset.univ : Finset (Fin n)) = insert v S :=
      (Finset.insert_erase (Finset.mem_univ v)).symm
    have heq := degIn_univ_eq_degree G w
    dsimp [degIn] at heq ⊢
    rw [hins, Finset.filter_insert] at heq
    by_cases hadj : G.Adj w v
    · simp only [hadj, ↓reduceIte] at heq
      have hv_not_f : v ∉ S.filter (G.Adj w) :=
        fun hv => (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 rfl
      rw [Finset.card_insert_of_notMem hv_not_f] at heq
      have hw_notL : w ∉ lowDegVerts G := by
        intro hwL
        have hpos : 1 ≤ degIn G (lowDegVerts G) v :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwL, hadj.symm⟩⟩
        omega
      have hwH : w ∈ highDegVerts G := by
        have hu : w ∈ lowDegVerts G ∪ highDegVerts G := by rw [hLH_union]; exact Finset.mem_univ w
        exact (Finset.mem_union.mp hu).resolve_left hw_notL
      have h4 := (Finset.mem_filter.mp hwH).2
      omega
    · simp only [hadj, ↓reduceIte] at heq
      have h3 := hminG.1.2.1 w
      omega
  have hd01 : Disjoint (lowDegZero G) (lowDegOne G) :=
    Finset.disjoint_left.mpr fun v h0 h1 => by
      have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2; omega
  have hd012 : Disjoint (lowDegZero G ∪ lowDegOne G) (lowDegTwo G) :=
    Finset.disjoint_left.mpr fun v h01 h2 => by
      have c := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have a := (Finset.mem_filter.mp h0).2; omega
      · have b := (Finset.mem_filter.mp h1).2; omega
  have hu012 : (lowDegZero G ∪ lowDegOne G) ∪ lowDegTwo G = lowDegVerts G := by
    ext v; constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact (Finset.mem_filter.mp h0).1
        · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    · intro hvL
      have h3 : G.degree v = 3 := (Finset.mem_filter.mp hvL).2
      have hsp := hdeg_split v
      have hge1 := hL_has_L v hvL
      have hH_le2 : degIn G (highDegVerts G) v ≤ 2 := by omega
      by_cases h0 : degIn G (highDegVerts G) v = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvL, h0⟩))
      · by_cases h1 : degIn G (highDegVerts G) v = 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvL, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvL, by omega⟩)
  have hc012 : (lowDegZero G).card + (lowDegOne G).card + (lowDegTwo G).card =
      (lowDegVerts G).card := by
    rw [← hu012, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
  have hp0 : ∀ v ∈ lowDegZero G,
      degIn G (lowDegVerts G) v = 3 ∧ degIn G (highDegVerts G) v = 0 := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, h0⟩
    have h3 := (Finset.mem_filter.mp hvL).2; have hsp := hdeg_split v
    exact ⟨by omega, h0⟩
  have hp1 : ∀ v ∈ lowDegOne G,
      degIn G (lowDegVerts G) v = 2 ∧ degIn G (highDegVerts G) v = 1 := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, h1⟩
    have h3 := (Finset.mem_filter.mp hvL).2; have hsp := hdeg_split v
    exact ⟨by omega, h1⟩
  have hp2 : ∀ v ∈ lowDegTwo G,
      degIn G (lowDegVerts G) v = 1 ∧ degIn G (highDegVerts G) v = 2 := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvL, h2⟩
    have h3 := (Finset.mem_filter.mp hvL).2; have hsp := hdeg_split v
    exact ⟨by omega, h2⟩
  have hH_sum : (∑ x ∈ highDegVerts G, G.degree x) =
      (lowDegOne G).card + 2 * (lowDegTwo G).card := by
    have h1 : (∑ x ∈ highDegVerts G, G.degree x) =
        ∑ x ∈ highDegVerts G, degIn G (lowDegVerts G) x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsp := hdeg_split x
      have h0 : degIn G (highDegVerts G) x = 0 := by
        dsimp [degIn]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun y hy hadj => minimal_counterexample_no_adj_high hminG hx hy hadj
      omega
    rw [h1, sum_degIn_comm G (highDegVerts G) (lowDegVerts G)]
    conv_lhs => rw [← hu012]
    rw [Finset.sum_union hd012, Finset.sum_union hd01]
    have s0 : ∑ v ∈ lowDegZero G, degIn G (highDegVerts G) v = 0 :=
      Finset.sum_eq_zero fun v hv => (hp0 v hv).2
    have s1 : ∑ v ∈ lowDegOne G, degIn G (highDegVerts G) v = (lowDegOne G).card := by
      rw [Finset.sum_congr rfl fun v hv => (hp1 v hv).2]; simp
    have s2 : ∑ v ∈ lowDegTwo G, degIn G (highDegVerts G) v = 2 * (lowDegTwo G).card := by
      rw [Finset.sum_congr rfl fun v hv => (hp2 v hv).2]; simp [mul_comm]
    rw [s0, s1, s2, zero_add]
  have hH_ge4 : 4 * (highDegVerts G).card ≤ (lowDegOne G).card + 2 * (lowDegTwo G).card := by
    rw [← hH_sum]
    have h4 : 4 * (highDegVerts G).card = ∑ _x ∈ highDegVerts G, 4 := by simp [mul_comm]
    rw [h4]
    exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
  have h2m : 2 * G.edgeFinset.card =
      3 * (lowDegZero G).card + 4 * (lowDegOne G).card + 5 * (lowDegTwo G).card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← hLH_union, Finset.sum_union hLH_disj, hH_sum]
    have hL_sum : ∑ v ∈ lowDegVerts G, G.degree v = 3 * (lowDegVerts G).card := by
      calc ∑ v ∈ lowDegVerts G, G.degree v
          = ∑ _v ∈ lowDegVerts G, 3 :=
            Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = 3 * (lowDegVerts G).card := by simp [mul_comm]
    rw [hL_sum, ← hc012]
    ring
  exact ⟨hn10, hno4, hLH_disj, hLH_union, hLH_card, hL_pos, hH_lt,
    hH45_disj, hH45_union, hH45_card, hH_edges0, hL_has_L,
    hd01, hd012, hu012, hc012, hp0, hp1, hp2, hH_sum, hH_ge4, h2m⟩

/-! ## Sharpened `|L₂|` and `h` bounds from the length-`2` doubling subdivision (`j = 1`) -/

/-- Full `|L₂|` ceiling ladder on a minimal counterexample:
`|L₂| = 0` for `h ≤ 1`, `|L₂| ≤ 2h - 3` for `h ≥ 2`, `|L₂| ≤ 2h - 4` for `h ≥ 4`, and
`|L₂| ≤ 2h - 5` for `h ≥ 6`. -/
theorem minimal_counterexample_lowDegTwo_bounds {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G) :
    ((highDegVerts G).card ≤ 1 → (lowDegTwo G).card = 0) ∧
    (2 ≤ (highDegVerts G).card → (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 3) ∧
    (4 ≤ (highDegVerts G).card → (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 4) ∧
    (6 ≤ (highDegVerts G).card → (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 5) := by
  have hp := minimal_counterexample_partition_props hminG
  have hLH_disj := hp.2.2.1
  have hH_lt := hp.2.2.2.2.2.2.1
  have hp2 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let e : Fin (lowDegTwo G).card ≃ ↥(lowDegTwo G) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (lowDegTwo G))).symm
  have pair_of : ∀ i : Fin (lowDegTwo G).card,
      ∃ x y : Fin n, x ∈ highDegVerts G ∧ y ∈ highDegVerts G ∧ x ≠ y ∧
        G.Adj x (e i).1 ∧ G.Adj (e i).1 y := by
    intro i
    have hv2 : (e i).1 ∈ lowDegTwo G := (e i).2
    have hc2 : ((highDegVerts G).filter (G.Adj (e i).1)).card = 2 := (hp2 (e i).1 hv2).2
    rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, hpair⟩
    have hx : x ∈ (highDegVerts G).filter (G.Adj (e i).1) := by
      rw [hpair]; exact Finset.mem_insert_self _ _
    have hy : y ∈ (highDegVerts G).filter (G.Adj (e i).1) := by
      rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact ⟨x, y, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hxy,
      (Finset.mem_filter.mp hx).2.symm, (Finset.mem_filter.mp hy).2⟩
  classical
  let f : Fin (lowDegTwo G).card → SubdivBlock G (highDegVerts G) (2 ^ 1) := fun i =>
    let x := Classical.choose (pair_of i)
    let hy_ex := Classical.choose_spec (pair_of i)
    let y := Classical.choose hy_ex
    let hspec := Classical.choose_spec hy_ex
    have hu_notH : (e i).1 ∉ highDegVerts G :=
      Finset.disjoint_left.mp hLH_disj (Finset.mem_filter.mp (e i).2).1
    mkTwoSubdivBlock hspec.1 hspec.2.1 hu_notH hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  have hdisj : ∀ i₁ i₂ : Fin (lowDegTwo G).card, i₁ ≠ i₂ →
      List.Disjoint (f i₁).intern (f i₂).intern := by
    intro i₁ i₂ hne u hu1 hu2
    dsimp [f, mkTwoSubdivBlock] at hu1 hu2
    rw [List.mem_singleton] at hu1 hu2
    have heq : e i₁ = e i₂ := Subtype.ext (hu1.symm.trans hu2)
    exact hne (e.injective heq)
  exact dyadic_subdivision_card_bounds hminG hH_lt le_rfl f hdisj

/-- For `h ≥ 4`, `|L₂| ≤ 2h - 4` in any minimal counterexample. -/
theorem minimal_counterexample_lowDegTwo_le_sub_four {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hh : 4 ≤ (highDegVerts G).card) :
    (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 4 :=
  (minimal_counterexample_lowDegTwo_bounds hminG).2.2.1 hh

/-- **Sharpened Doubling Ceiling (`|L₂| ≤ 2h - 5`)**: for `h ≥ 6`, `|L₂| ≤ 2h - 5` in any minimal
counterexample, strictly improving Ducoffe and Dumitru's Lemma 3.6 / constraint `(C₃)`
(`|L₂| ≤ 2h - 3`). -/
theorem minimal_counterexample_lowDegTwo_le_sub_five {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hh : 6 ≤ (highDegVerts G).card) :
    (lowDegTwo G).card ≤ 2 * (highDegVerts G).card - 5 :=
  (minimal_counterexample_lowDegTwo_bounds hminG).2.2.2 hh

/-- **Sharpened Degree-Three Density Bound (`3h + 5 ≤ n`, equivalently `|L| ≥ (2n + 5)/3`)**:
for any minimal counterexample `G` on `Fin n` with either `6 ≤ h` or `20 ≤ n`,
`3 * h + 5 ≤ n` and `2 * n + 5 ≤ 3 * |L|`, strictly improving Ducoffe and Dumitru's Theorem 3.7
and constraint `(C₂)` (`3 * h + 3 ≤ n`). -/
theorem minimal_counterexample_highDeg_three_mul_add_five_le {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hminG : IsMinimalErdosGyarfasCounterexample G)
    (hcond : 6 ≤ (highDegVerts G).card ∨ 20 ≤ n) :
    3 * (highDegVerts G).card + 5 ≤ n ∧
      2 * n + 5 ≤ 3 * (lowDegVerts G).card := by
  have hp := minimal_counterexample_partition_props hminG
  have hLH_card := hp.2.2.2.2.1
  have hc012 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hH_ge4 := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hh6 : 6 ≤ (highDegVerts G).card
  · have hl2 := minimal_counterexample_lowDegTwo_le_sub_five hminG hh6
    omega
  · rcases hcond with hh6' | hn20
    · exact False.elim (hh6 hh6')
    · omega

end TruthMines.ErdosGyarfasPowerTwoCycles
