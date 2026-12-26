module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Odd cycles and bipartizing sets

For any set S whose deletion leaves a bipartite graph, the edges incident
to S must contain an odd cycle if the graph is not 3-colorable. Following
that cycle gives a sequence in S with steps of length at most two and
no repetitions on short intervals.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The parity assumption on closed walks used for metric balls. -/
def LongOddWalks (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (x : V) (p : G.Walk x x), Odd p.length → 2*k+1 < p.length

private theorem shortest_inj {x : V} (p : G.Walk x x) (hp : Odd p.length)
    (hmin : ∀ (y : V) (q : G.Walk y y), Odd q.length → p.length ≤ q.length)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) : p.getVert i ≠ p.getVert j := by
  intro he
  let a := ((p.drop i).take (j-i)).copy rfl
    (show (p.drop i).getVert (j-i) = p.getVert i by
      rw [Walk.drop_getVert, Nat.add_sub_of_le hij.le, he])
  let b := ((p.take i).copy rfl he).append (p.drop j)
  have ha : a.length = j-i := by
    simp only [a, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  have hb : b.length = i + (p.length - j) := by
    simp only [b, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
    omega
  rw [Nat.odd_iff] at hp
  by_cases h : Odd a.length
  · have := hmin _ a h
    omega
  · rw [Nat.odd_iff] at h
    have := hmin _ b (by rw [Nat.odd_iff]; omega)
    omega

private theorem shortest_cycle {x : V} (p : G.Walk x x) (hp : Odd p.length)
    (hmin : ∀ (y : V) (q : G.Walk y y), Odd q.length → p.length ≤ q.length) :
    p.IsCycle := by
  have h1 : p.length ≠ 1 := fun h ↦ (Walk.adj_of_length_eq_one h).ne rfl
  have h3 : 3 ≤ p.length := by rw [Nat.odd_iff] at hp; omega
  refine p.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, h3⟩
  apply p.dropLast.isPath_iff_injective_get_support.mpr
  intro i j he
  have hi := i.isLt
  have hj := j.isLt
  have hlen : p.dropLast.support.length = p.length := by
    rw [Walk.length_support, Walk.length_dropLast]; omega
  have he' : p.getVert i.val = p.getVert j.val := by
    rw [← Walk.getVert_dropLast (p := p) (by omega : i.val < p.length),
      ← Walk.getVert_dropLast (p := p) (by omega : j.val < p.length),
      Walk.getVert_eq_support_getElem _ (by have := p.length_dropLast; omega),
      Walk.getVert_eq_support_getElem _ (by have := p.length_dropLast; omega)]
    exact he
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (shortest_inj p hp hmin h (by omega) he').elim
  · exact h
  · exact (shortest_inj p hp hmin h (by omega) he'.symm).elim

private theorem odd_cycle_of_walk {x : V} (p : G.Walk x x) (hp : Odd p.length) :
    ∃ (y : V) (q : G.Walk y y), q.IsCycle ∧ Odd q.length ∧ q.length ≤ p.length := by
  classical
  have ex : ∃ n, ∃ (y : V) (q : G.Walk y y), Odd q.length ∧ q.length = n :=
    ⟨_, x, p, hp, rfl⟩
  obtain ⟨y, q, ho, he⟩ := Nat.find_spec ex
  have hmin (z : V) (r : G.Walk z z) (hr : Odd r.length) : q.length ≤ r.length :=
    he.le.trans (Nat.find_min' ex ⟨z, r, hr, rfl⟩)
  exact ⟨y, q, shortest_cycle q ho hmin, ho, hmin x p hp⟩

theorem longOddWalks_of_cycles
    (hg : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2*k+1 < p.length) :
    LongOddWalks G k := by
  intro x p hp
  obtain ⟨y, q, hc, ho, hl⟩ := odd_cycle_of_walk p hp
  exact (hg y q hc ho).trans_le hl

/-- A set of vertices whose deletion leaves a bipartite graph. -/
def Bipartizing (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ b : V → Bool, ∀ ⦃x y⦄, G.Adj x y → x ∉ S → y ∉ S → b x ≠ b y

/-- The subgraph with all edges incident to the specified vertices. -/
def incident (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ S ∨ y ∈ S)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private theorem incident_le (G : SimpleGraph V) (S : Finset V) :
    incident G S ≤ G := fun _ _ h ↦ h.1

/-- Along an edge the two distances from a common base have different
parities unless there is a short odd closed walk. -/
theorem parity_ne {x y z : V} (hx : G.Reachable x y) (hy : G.Reachable x z)
    (e : G.Adj y z)
    (he : ∀ p : G.Walk x x, p.length ≤ G.dist x y + G.dist x z + 1 → ¬ Odd p.length) :
    decide (G.dist x y % 2 = 0) ≠ decide (G.dist x z % 2 = 0) := by
  obtain ⟨p, hp⟩ := hx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := hy.exists_walk_length_eq_dist
  let r := p.append (.cons e q.reverse)
  have hr : r.length = G.dist x y + G.dist x z + 1 := by
    simp [r, hp, hq, Nat.add_assoc]
  have ho := he r hr.le
  rw [hr, Nat.odd_iff] at ho
  simp only [ne_eq, decide_eq_decide]
  omega

private theorem two_color_of_no_odd_walk
    (hn : ∀ (x : V) (w : G.Walk x x), ¬Odd w.length) :
    ∃ c : V → Bool, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y := by
  classical
  have rep (C : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = C := by
    induction C using ConnectedComponent.ind with
    | _ v => exact ⟨v, rfl⟩
  choose r hr using rep
  let f (z : V) := r (G.connectedComponentMk z)
  have reach (x : V) : G.Reachable (f x) x := ConnectedComponent.exact (hr _)
  refine ⟨fun x ↦ decide (G.dist (f x) x % 2 = 0), ?_⟩
  intro x y e
  have h : f x = f y := congrArg r (ConnectedComponent.connectedComponentMk_eq_of_adj e)
  dsimp only
  rw [← h]
  exact parity_ne (reach _) (h.symm ▸ reach y) e fun p _ ↦ hn _ p

private theorem incident_cycle {S : Finset V} (hs : Bipartizing G S) (hc : ¬ G.Colorable 3) :
    ∃ (x : V) (w : (incident G S).Walk x x), w.IsCycle ∧ Odd w.length := by
  classical
  by_contra hn
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, h⟩ := two_color_of_no_odd_walk (G := incident G S) (by
    intro x w ho
    obtain ⟨y, q, hy, he, _⟩ := odd_cycle_of_walk w ho
    exact hn ⟨y, q, hy, he⟩)
  let f (x : V) : Fin 3 := if x ∉ S ∧ b x then 2 else if c x then 1 else 0
  apply hc
  refine ⟨Coloring.mk f ?_⟩
  intro x y e
  have h₁ (hxy : x ∉ S ∧ y ∉ S) : b x ≠ b y := hb e hxy.1 hxy.2
  have h₂ (hxy : x ∈ S ∨ y ∈ S) : c x ≠ c y := h ⟨e, hxy⟩
  unfold f
  split_ifs <;> first | decide | grind

/-- A sequence in S of speed at most two that is injective on any
interval of k+1 indices. -/
structure Run (G : SimpleGraph V) (S : Finset V) (k : ℕ) (f : ℕ → V) : Prop where
  mem : ∀ i, f i ∈ S
  step : ∀ i j, i ≤ j → G.dist (f i) (f j) ≤ 2 * (j-i)
  inj : ∀ i j, i < j → j ≤ i+k → f i ≠ f j

private theorem period_step {x : V} (p : G.Walk x x) (hp : 0 < p.length) (i : ℕ) :
    G.Adj (p.getVert (i % p.length)) (p.getVert ((i+1) % p.length)) := by
  have h := p.adj_getVert_succ (Nat.mod_lt i hp)
  rw [← Nat.mod_add_mod]
  by_cases he : i % p.length + 1 = p.length
  · rw [he, Nat.mod_self, Walk.getVert_zero]
    rwa [he, Walk.getVert_length] at h
  · rw [Nat.mod_eq_of_lt (show i % p.length + 1 < p.length by have := Nat.mod_lt i hp; omega)]
    exact h

private lemma seq_dist (hG : G.Connected) {a : ℕ → V}
    (h : ∀ i, G.Adj (a i) (a (i+1))) {i j : ℕ} (hij : i ≤ j) :
    G.dist (a i) (a j) ≤ j - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hle ih =>
    apply hG.dist_triangle (v := a j) |>.trans
    rw [dist_eq_one_iff_adj.mpr (h j)]
    omega

private theorem run_of_cycle {S : Finset V} (hG : G.Connected) (hg : LongOddWalks G k)
    {x : V} (p : (incident G S).Walk x x) (hp : p.IsCycle) (ho : Odd p.length) :
    ∃ f, Run G S k f := by
  classical
  have hl : 2*k+1 < p.length := by
    have := hg x (p.mapLe (incident_le G S)) (by simpa using ho)
    simpa using this
  let a (i : ℕ) := p.getVert (i % p.length)
  have he (i : ℕ) : G.Adj (a i) (a (i+1)) ∧ (a i ∈ S ∨ a (i+1) ∈ S) :=
    period_step p (by omega) i
  let next (i : ℕ) := if a i ∈ S then i else i+1
  have hm (i : ℕ) : a (next i) ∈ S := by
    dsimp only [next]
    split
    · assumption
    · exact (he i).2.resolve_left (by assumption)
  let t (i : ℕ) : ℕ := Nat.rec (motive := fun _ ↦ ℕ) (next 0) (fun _ n ↦ next (n+1)) i
  have ht (i : ℕ) : t i + 1 ≤ t (i+1) ∧ t (i+1) ≤ t i + 2 := by
    change t i + 1 ≤ next (t i + 1) ∧ next (t i + 1) ≤ t i + 2
    unfold next
    split <;> omega
  have steps (i j : ℕ) (hij : i ≤ j) : t i + (j-i) ≤ t j ∧ t j ≤ t i + 2*(j-i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hle ih =>
      have := ht j
      omega
  refine ⟨fun i ↦ a (t i), ?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact hm 0
    | succ i => exact hm (t i + 1)
  · intro i j hij
    have h := steps i j hij
    have hle : t i ≤ t j := by omega
    exact (seq_dist hG (a := a) (fun n ↦ (he n).1) hle).trans (by omega)
  · intro i j hlt hub hij
    have h := steps i j hlt.le
    have hn : 0 < p.length := by omega
    have heq : t i % p.length = t j % p.length :=
      hp.getVert_injOn' (by simp only [Set.mem_ofPred]; have := Nat.mod_lt (t i) hn; omega)
        (by simp only [Set.mem_ofPred]; have := Nat.mod_lt (t j) hn; omega) hij
    have hd := (Nat.modEq_iff_dvd' (show t i ≤ t j by omega)).mp heq
    have := Nat.le_of_dvd (show 0 < t j - t i by omega) hd
    omega

theorem exists_run {S : Finset V} (hG : G.Connected) (hg : LongOddWalks G k)
    (hc : ¬G.Colorable 3) (hs : Bipartizing G S) : ∃ f, Run G S k f := by
  obtain ⟨_, p, hp, ho⟩ := incident_cycle hs hc
  exact run_of_cycle hG hg p hp ho

theorem Run.shift {S : Finset V} {f : ℕ → V} (hf : Run G S k f) (n : ℕ) :
    Run G S k (fun i ↦ f (n+i)) where
  mem i := hf.mem _
  step i j hij := (hf.step (n+i) (n+j) (by omega)).trans (by omega)
  inj i j hij hle := hf.inj (n+i) (n+j) (by omega) (by omega)

end TruthMines.Results.OddGirthOrder
