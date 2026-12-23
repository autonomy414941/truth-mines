module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.Probability.StatMech.Percolation.Basic

/-!
# The Duminil-Copin–Tassion functional and exponential decay

For a finite set `S` of vertices containing `o`, let
`φ_p(S) = p ∑_{x ∈ S, y ∉ S, x ∼ y} P_p[o is connected to x inside S]`.

* `phi`: the functional `φ_p(S)`;
* `measureReal_escapes_le`: conditioning on the cluster of `o` in `S` bounds the probability of
  escaping a larger set by `φ_p(S)` times a uniform bound for escaping from the outer boundary;
* `far G x n`: the open cluster of `x` reaches graph distance `n`;
* `measureReal_far_le_pow`: on a vertex-transitive graph, `P_p[far o (k L)] ≤ φ_p(S) ^ k`.

Reference: H. Duminil-Copin and V. Tassion, *Comm. Math. Phys.* 343 (2016) 725–745.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

open Classical in
/-- The Duminil-Copin–Tassion functional
`φ_p(S) = p ∑_{x ∈ S, y ∉ S, x ∼ y} P_p[o ↔ x in S]`. -/
noncomputable def phi (o : V) (S : Finset V) (p : I) : ℝ :=
  p * ∑ x ∈ S, ∑ _y ∈ G.neighborFinset x with _y ∉ S,
    setBer(G.edgeSet, p).real {ω | ConnectedIn G ω S o x}

variable {G}

theorem phi_nonneg (o : V) (S : Finset V) (p : I) : 0 ≤ phi G o S p :=
  mul_nonneg p.2.1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)

omit [G.LocallyFinite] in
/-- The probability that a given edge is open. -/
theorem measureReal_mem_edge {e : Sym2 V} (he : e ∈ G.edgeSet) (p : I) :
    setBer(G.edgeSet, p).real {ω | e ∈ ω} = p := by
  have h := measureReal_trace (u := G.edgeSet) (F := {e}) (by simpa using he) {e} p
  simpa [traceWeight] using h

theorem dependsOn_mem (e : Sym2 V) :
    DependsOn (coordEvent {ω : Set (Sym2 V) | e ∈ ω}) (({e} : Finset (Sym2 V)) : Set (Sym2 V)) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ H e (by simp)

theorem dependsOn_notMem (e : Sym2 V) :
    DependsOn (coordEvent {ω : Set (Sym2 V) | e ∉ ω}) (({e} : Finset (Sym2 V)) : Set (Sym2 V)) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ not_congr (H e (by simp))

/-- **Decoupling at the boundary of `S`.** If every outer neighbour of `S` escapes `Λ` with
probability at most `g`, then `o ∈ S` escapes `Λ` with probability at most `φ_p(S) g`. -/
theorem measureReal_escapes_le {o : V} {S Λ : Finset V} (ho : o ∈ S) (hS : S ⊆ Λ) (p : I) {g : ℝ}
    (hg : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y →
      setBer(G.edgeSet, p).real {ω | Escapes G ω Set.univ Λ y} ≤ g) :
    setBer(G.edgeSet, p).real {ω | Escapes G ω Set.univ Λ o} ≤ phi G o S p * g := by
  classical
  set P := setBer(G.edgeSet, p)
  let K (C : Finset V) : Set (Set (Sym2 V)) := {ω | {y | ConnectedIn G ω S o y} = (C : Set V)}
  let D : Finset (V × V) := (S ×ˢ S.biUnion fun x ↦ G.neighborFinset x).filter
    fun e ↦ G.Adj e.1 e.2 ∧ e.2 ∉ S
  have hD {a b : V} : (a, b) ∈ D ↔ a ∈ S ∧ G.Adj a b ∧ b ∉ S := by
    simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, a, h.1, h.2.1⟩, h.2⟩⟩
  have hKm (C : Finset V) : MeasurableSet (K C) :=
    measurableSet_of_dependsOn (F := edgesMeeting G S)
      ((dependsOn_clusterIn_eq S o C ho).mono fun _ h ↦ h.1)
  -- The escape event is covered by the choices of the cluster and of the last exit from it.
  have hcover : {ω | Escapes G ω Set.univ Λ o} ⊆
      ⋃ C ∈ S.powerset, ⋃ e ∈ D.filter fun e ↦ e.1 ∈ C,
        (K C ∩ {ω | s(e.1, e.2) ∈ ω}) ∩ {ω | Escapes G ω (C : Set V)ᶜ Λ e.2} := by
    rintro ω ⟨y, hy, hoy⟩
    let C : Finset V := S.filter fun x ↦ ConnectedIn G ω S o x
    have hC : ω ∈ K C := by
      ext x
      simp only [Set.mem_ofPred_eq, C, Finset.coe_filter]
      exact ⟨fun h ↦ ⟨h.right_mem, h⟩, fun h ↦ h.2⟩
    have hoC : o ∈ (C : Set V) := by simpa [C, ho] using ConnectedIn.refl (G := G) (ω := ω) ho
    have hyC : y ∉ (C : Set V) := fun h ↦ hy (hS (Finset.mem_filter.1 h).1)
    obtain ⟨a, ha, b, hab, hby⟩ := hoy.exists_last_exit hoC hyC
    have hadj := openGraph_adj.1 hab
    have haS := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    have hbS : b ∉ S := fun hb ↦ hby.left_mem <| Finset.mem_coe.2 <| Finset.mem_filter.2
      ⟨hb, haS.2.trans (.of_adj hab haS.1 hb)⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨C, Finset.mem_powerset.2 (Finset.filter_subset _ _), (a, b),
      Finset.mem_filter.2 ⟨hD.2 ⟨haS.1, hadj.1, hbS⟩, ha⟩, ⟨hC, hadj.2⟩, y, hy, hby⟩
  -- The three events in each term are independent.
  have hterm (C : Finset V) (e : V × V) (he : e ∈ D) (heC : e.1 ∈ C) :
      P.real ((K C ∩ {ω | s(e.1, e.2) ∈ ω}) ∩ {ω | Escapes G ω (C : Set V)ᶜ Λ e.2}) ≤
        P.real (K C) * p * g := by
    obtain ⟨a, b⟩ := e
    obtain ⟨haS, hab, hbS⟩ := hD.1 he
    let E₁ := (edgesMeeting G S).filter fun e ↦ (∀ z ∈ e, z ∈ S) ∧ ∃ z ∈ e, z ∈ C
    let E₂ := (edgesMeeting G Λ).filter fun e ↦ ∀ z ∈ e, z ∉ C
    have h₁ : DependsOn (coordEvent (K C)) (E₁ : Set (Sym2 V)) :=
      (dependsOn_clusterIn_eq S o C ho).mono fun e he ↦ by simpa [E₁] using he
    have h₂ : DependsOn (coordEvent {ω | Escapes G ω (C : Set V)ᶜ Λ b}) (E₂ : Set (Sym2 V)) :=
      (dependsOn_escapes Λ (C : Set V)ᶜ b).mono fun e he ↦ by simpa [E₂] using he
    have h₃ : Disjoint E₁ {s(a, b)} := by
      rw [Finset.disjoint_singleton_right]
      exact fun h ↦ hbS ((Finset.mem_filter.1 h).2.1 b (by simp))
    have h₄ : Disjoint (E₁ ∪ {s(a, b)}) E₂ := by
      rw [Finset.disjoint_left]
      intro e he he₂
      have he₂ := (Finset.mem_filter.1 he₂).2
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨z, hz, hzC⟩ := (Finset.mem_filter.1 he).2.2
        exact he₂ z hz hzC
      · rw [Finset.mem_singleton.1 he] at he₂
        exact he₂ a (by simp) heC
    have h₁₂ := dependsOn_coordEvent_inter h₁ (dependsOn_mem s(a, b))
    rw [← Finset.coe_union] at h₁₂
    rw [measureReal_inter_of_dependsOn h₁₂ h₂ h₄,
      measureReal_inter_of_dependsOn h₁ (dependsOn_mem _) h₃,
      measureReal_mem_edge hab]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hg a haS b hbS hab))
      (mul_nonneg measureReal_nonneg p.2.1)
    exact measureReal_mono fun ω h ↦ h.mono subset_rfl (Set.subset_univ _)
  -- Summing over the cluster recovers the connection probabilities.
  have hsum (a : V) : ∑ C ∈ S.powerset with a ∈ C, P.real (K C) ≤
      P.real {ω | ConnectedIn G ω S o a} := by
    rw [← measureReal_biUnion_finset]
    · refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter] at hω
      obtain ⟨C, ⟨-, haC⟩, hC⟩ := hω
      exact (Set.ext_iff.1 hC a).2 haC
    · intro C _ C' _ hne
      refine Set.disjoint_left.2 fun ω h h' ↦ hne ?_
      exact Finset.coe_injective (Eq.trans (Eq.symm h) h')
    · exact fun C _ ↦ hKm C
  have hg0 : D.Nonempty → 0 ≤ g := fun ⟨⟨a, b⟩, h⟩ ↦
    let h := hD.1 h
    measureReal_nonneg.trans (hg a h.1 b h.2.2 h.2.1)
  calc P.real {ω | Escapes G ω Set.univ Λ o}
      ≤ ∑ C ∈ S.powerset, ∑ e ∈ D with e.1 ∈ C, P.real (K C) * p * g := by
        refine (measureReal_mono hcover (measure_ne_top _ _)).trans <| (measureReal_biUnion_finset_le _ _).trans <|
          Finset.sum_le_sum fun C _ ↦ (measureReal_biUnion_finset_le _ _).trans <|
            Finset.sum_le_sum fun e he ↦ ?_
        exact hterm C e (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he).2
    _ = ∑ e ∈ D, (∑ C ∈ S.powerset with e.1 ∈ C, P.real (K C)) * (p * g) := by
        simp only [Finset.sum_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ e ∈ D, P.real {ω | ConnectedIn G ω S o e.1} * (p * g) :=
        Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right (hsum e.1)
          (mul_nonneg p.2.1 (hg0 ⟨e, he⟩))
    _ = phi G o S p * g := by
        have : ∑ e ∈ D, P.real {ω | ConnectedIn G ω S o e.1} =
            ∑ x ∈ S, ∑ _y ∈ G.neighborFinset x with _y ∉ S,
              P.real {ω | ConnectedIn G ω S o x} := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij' (fun e _ ↦ ⟨e.1, e.2⟩) (fun e _ ↦ (e.1, e.2)) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨a, b⟩ h
            simpa using hD.1 h
          · rintro ⟨a, b⟩ h
            exact hD.2 (by simpa using h)
          all_goals simp
        rw [← Finset.sum_mul, this, phi]
        ring

/-! ## Graph balls -/

theorem finite_ball (x : V) (n : ℕ) : (G.ball x n).Finite := by
  have h (k : ℕ) : ∀ x, {y | ∃ w : G.Walk x y, w.length = k}.Finite := by
    induction k with
    | zero =>
      refine fun x ↦ (Set.finite_singleton x).subset ?_
      rintro y ⟨w, hw⟩
      exact (SimpleGraph.Walk.eq_of_length_eq_zero hw).symm
    | succ k ih =>
      refine fun x ↦ ((G.neighborFinset x).finite_toSet.biUnion fun z _ ↦ ih z).subset ?_
      rintro y ⟨w, hw⟩
      cases w with
      | nil => simp at hw
      | @cons _ z _ h w =>
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨z, by simpa using h, w, by simpa using hw⟩
  refine ((Set.finite_Iio n).biUnion fun k _ ↦ h k x).subset fun y hy ↦ ?_
  rw [SimpleGraph.mem_ball_comm, SimpleGraph.mem_ball] at hy
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hy)
  simp only [Set.mem_iUnion, exists_prop]
  refine ⟨w.length, ?_, w, rfl⟩
  rw [← hw] at hy
  exact_mod_cast hy

variable (G) in
/-- The open ball `G.ball x n` for the graph distance, as a finite set. -/
noncomputable def graphBall (x : V) (n : ℕ) : Finset V := (finite_ball (G := G) x n).toFinset

@[simp]
theorem mem_graphBall {x y : V} {n : ℕ} : y ∈ graphBall G x n ↔ G.edist x y < n := by
  rw [graphBall, Set.Finite.mem_toFinset, SimpleGraph.mem_ball_comm, SimpleGraph.mem_ball]

omit [G.LocallyFinite] in
variable (G) in
/-- The open cluster of `x` contains a vertex at graph distance at least `n` from `x`. -/
def far (x : V) (n : ℕ) : Set (Set (Sym2 V)) := {ω | ∃ y ∈ cluster G ω x, n ≤ G.dist x y}

theorem far_eq (x : V) (n : ℕ) :
    far G x n = {ω | Escapes G ω Set.univ (graphBall G x n) x} := by
  ext ω
  refine exists_congr fun y ↦ ?_
  rw [and_comm, mem_cluster_iff, SetLike.mem_coe, mem_graphBall, not_lt]
  refine and_congr_left fun h ↦ ?_
  have hr : G.Reachable x y := (connectedIn_univ.1 h).mono inf_le_left
  rw [← hr.coe_dist_eq_edist]
  exact Nat.cast_le.symm

theorem dependsOn_far (x : V) (n : ℕ) :
    DependsOn (coordEvent (far G x n)) (edgesMeeting G (graphBall G x n)) :=
  far_eq (G := G) x n ▸ (dependsOn_escapes _ _ x).mono fun _ h ↦ h.1

omit [G.LocallyFinite] in
theorem far_antitone (x : V) : Antitone (far G x) :=
  fun _ _ hmn _ ⟨y, hy, hn⟩ ↦ ⟨y, hy, hmn.trans hn⟩

/-! ## Automorphisms -/

omit [G.LocallyFinite] in
private theorem dist_map_le (φ : G ≃g G) {x y : V} (h : G.Reachable x y) :
    G.dist (φ x) (φ y) ≤ G.dist x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [← hw, ← SimpleGraph.Walk.length_map φ.toHom w]
  exact SimpleGraph.dist_le _

omit [G.LocallyFinite] in
private theorem dist_map (φ : G ≃g G) {x y : V} (h : G.Reachable x y) :
    G.dist (φ x) (φ y) = G.dist x y := by
  refine (dist_map_le φ h).antisymm ?_
  simpa using dist_map_le φ.symm (φ.reachable_iff.2 h)

/-- The probability of reaching distance `n` is the same from `x` and from `φ x`. -/
theorem measureReal_far_map (φ : G ≃g G) (x : V) (n : ℕ) (p : I) :
    setBer(G.edgeSet, p).real (far G (φ x) n) = setBer(G.edgeSet, p).real (far G x n) := by
  let e : Sym2 V ≃ Sym2 V :=
    { toFun := Sym2.map φ
      invFun := Sym2.map φ.symm
      left_inv := fun z ↦ by induction z; simp
      right_inv := fun z ↦ by induction z; simp }
  have he (z : Sym2 V) : e z ∈ G.edgeSet ↔ z ∈ G.edgeSet := by
    induction z; simp [e, φ.map_adj_iff]
  have h : far G (φ x) n = {ω | e ⁻¹' ω ∈ far G x n} := by
    ext ω
    let ψ : openGraph G (e ⁻¹' ω) ≃g openGraph G ω :=
      { toEquiv := φ.toEquiv
        map_rel_iff' := by intro a b; simp [e, φ.map_adj_iff] }
    have hψ (y : V) : ψ y = φ y := rfl
    have hc (y : V) : φ y ∈ cluster G ω (φ x) ↔ y ∈ cluster G (e ⁻¹' ω) x := by
      simp only [cluster, Set.mem_ofPred_eq, ← hψ]
      exact ψ.reachable_iff
    have hd {y : V} (hy : y ∈ cluster G (e ⁻¹' ω) x) : G.dist (φ x) (φ y) = G.dist x y :=
      dist_map φ (SimpleGraph.Reachable.mono inf_le_left hy)
    constructor
    · rintro ⟨y, hy, hn⟩
      obtain ⟨y, rfl⟩ := φ.surjective y
      exact ⟨y, (hc y).1 hy, hd ((hc y).1 hy) ▸ hn⟩
    · rintro ⟨y, hy, hn⟩
      exact ⟨φ y, (hc y).2 hy, (hd hy).symm ▸ hn⟩
  rw [measureReal_def, measureReal_def, h,
    setBernoulli_preimage_equiv e he (measurableSet_of_dependsOn (dependsOn_far x n))]

/-! ## Exponential decay -/

/-- One step of the renewal inequality on a vertex-transitive graph. -/
theorem measureReal_far_add_le (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) {o : V}
    {S : Finset V} (ho : o ∈ S) {L : ℕ} (hL : ∀ x ∈ S, G.edist o x < L) (p : I) (n : ℕ) :
    setBer(G.edgeSet, p).real (far G o (n + L)) ≤
      phi G o S p * setBer(G.edgeSet, p).real (far G o n) := by
  rw [far_eq o (n + L)]
  refine measureReal_escapes_le ho (fun x hx ↦ mem_graphBall.2 ((hL x hx).trans_le ?_)) p
    fun x hx y _ hxy ↦ ?_
  · exact_mod_cast Nat.le_add_left L n
  · obtain ⟨φ, rfl⟩ := htrans o y
    rw [← measureReal_far_map φ o n p]
    refine measureReal_mono ?_
    rw [far_eq]
    rintro ω ⟨z, hz, hyz⟩
    refine ⟨z, fun h ↦ hz ?_, hyz⟩
    rw [SetLike.mem_coe, mem_graphBall] at h ⊢
    have h₁ : G.edist o (φ o) ≤ L := by
      refine (SimpleGraph.edist_triangle (v := x)).trans ?_
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hxy]
      exact Order.add_one_le_of_lt (hL x hx)
    calc G.edist o z ≤ G.edist o (φ o) + G.edist (φ o) z := SimpleGraph.edist_triangle
      _ < L + n := ENat.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top (ENat.natCast_ne_top L) h₁) h₁ h
      _ = ((n + L : ℕ) : ℕ∞) := by push_cast; exact add_comm _ _

/-- Geometric decay at multiples of the scale `L`. -/
theorem measureReal_far_le_pow (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) {o : V}
    {S : Finset V} (ho : o ∈ S) {L : ℕ} (hL : ∀ x ∈ S, G.edist o x < L) (p : I) (k : ℕ) :
    setBer(G.edgeSet, p).real (far G o (k * L)) ≤ phi G o S p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ']
    exact (measureReal_far_add_le htrans ho hL p _).trans
      (mul_le_mul_of_nonneg_left ih (phi_nonneg o S p))

omit [G.LocallyFinite] in
theorem empty_notMem_far (x : V) : ∅ ∉ far G x 1 := by
  rintro ⟨y, hy, hn⟩
  have h : openGraph G (∅ : Set (Sym2 V)) = ⊥ := by ext; simp
  rw [cluster, Set.mem_ofPred_eq, h, SimpleGraph.reachable_bot] at hy
  subst hy
  simp at hn

omit [G.LocallyFinite] in
/-- A finite set in a connected graph is contained in a ball. -/
theorem exists_edist_lt (hconn : G.Connected) (o : V) (S : Finset V) :
    ∃ L : ℕ, ∀ x ∈ S, G.edist o x < L := by
  refine ⟨S.sup (G.dist o) + 1, fun x hx ↦ ?_⟩
  rw [← (hconn o x).coe_dist_eq_edist]
  exact_mod_cast Nat.lt_succ_of_le (Finset.le_sup (f := G.dist o) hx)

/-- **Exponential decay from `φ_p(S) < 1`.** -/
theorem exists_exp_decay (hconn : G.Connected) (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y)
    {o : V} {S : Finset V} (ho : o ∈ S) {p : I} (hp : (p : ℝ) < 1) (hφ : phi G o S p < 1) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → setBer(G.edgeSet, p).real (far G o n) ≤ Real.exp (-c * n) := by
  obtain ⟨L, hL⟩ := exists_edist_lt hconn o S
  have hL0 : 0 < L := by simpa using hL o ho
  set P := setBer(G.edgeSet, p)
  have ha : P.real (far G o 1) < 1 :=
    measureReal_lt_one_of_dependsOn (dependsOn_far o 1) (edgesMeeting_subset _) (empty_notMem_far o) hp
  set r := max (max (P.real (far G o 1)) (phi G o S p)) (1 / 2)
  have hr1 : r < 1 := max_lt (max_lt ha hφ) (by norm_num)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hlog : Real.log r < 0 := Real.log_neg hr0 hr1
  have hL' : (0 : ℝ) < 2 * L := by positivity
  refine ⟨-Real.log r / (2 * L), div_pos (neg_pos.2 hlog) hL', fun n hn ↦ ?_⟩
  obtain ⟨k, hk, hnk⟩ : ∃ k : ℕ, P.real (far G o n) ≤ r ^ k ∧ n ≤ 2 * L * k := by
    have hdiv := Nat.div_add_mod n L
    have hmod := Nat.mod_lt n hL0
    rcases Nat.eq_zero_or_pos (n / L) with h | h
    · refine ⟨1, ?_, by rw [h] at hdiv; omega⟩
      rw [pow_one]
      exact (measureReal_mono (far_antitone o hn)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · refine ⟨n / L, ?_, by nlinarith⟩
      refine (measureReal_mono (far_antitone o (Nat.div_mul_le_self n L))).trans <|
        (measureReal_far_le_pow htrans ho hL p _).trans <|
          pow_le_pow_left₀ (phi_nonneg o S p) ((le_max_right _ _).trans (le_max_left _ _)) _
  have hnk' : (n : ℝ) ≤ 2 * L * k := by exact_mod_cast hnk
  calc P.real (far G o n) ≤ r ^ k := hk
    _ = Real.exp (Real.log r * k) := by rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
    _ ≤ Real.exp (-(-Real.log r / (2 * L)) * n) := by
      refine Real.exp_le_exp.2 ?_
      have : -(-Real.log r / (2 * L)) * n = Real.log r * (n / (2 * L)) := by ring
      rw [this]
      exact mul_le_mul_of_nonpos_left ((div_le_iff₀ hL').2 (by linarith)) hlog.le

end TruthMines.Core.Probability.StatMech
