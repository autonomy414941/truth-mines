import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Parity

/-!
# Foundations for Even Cycle Decompositions and the ECD Index

This module defines even cycle subgraphs, even cycle decompositions (ecds), `k`-ecds,
the ecd index `ecdIndex`, and the sufficiency direction of the local `k`-ecd colouring
characterization (Proposition 2 of Diko and Mazák, `arXiv:2611.41240v1`), together with
general odd-order parity obstructions and the non-existence of an ecd of `K_5`.
-/

set_option autoImplicit false

namespace TruthMines.CirculantEvenCycles

open SimpleGraph

/-- The set of vertices incident to at least one edge of `G`. -/
def activeVerts {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | ∃ w, G.Adj v w}

lemma mem_activeVerts {V : Type*} {G : SimpleGraph V} {v : V} :
    v ∈ activeVerts G ↔ ∃ w, G.Adj v w :=
  Iff.rfl

open Classical in
/-- A subgraph `C` is an even cycle if its active vertex set is nonempty and of even size,
every active vertex has degree `2` in `C`, and any two active vertices are connected in `C`. -/
def IsEvenCycle {V : Type*} [Fintype V] (C : SimpleGraph V) : Prop :=
  (activeVerts C).Nonempty ∧
  Even (Finset.univ.filter (fun v => v ∈ activeVerts C)).card ∧
  (∀ v ∈ activeVerts C, (C.neighborFinset v).card = 2) ∧
  (∀ u ∈ activeVerts C, ∀ w ∈ activeVerts C, C.Reachable u w)

/-- `G` admits an even cycle decomposition: an edge-disjoint partition into even cycles. -/
def HasEcd {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v)

/-- `G` admits a `k`-ecd: an even cycle decomposition whose cycles are partitioned into `k`
classes of pairwise vertex-disjoint cycles. -/
def HasKEcd {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (C : Fin m → SimpleGraph V) (cls : Fin m → Fin k),
    (∀ j, C j ≤ G ∧ IsEvenCycle (C j)) ∧
    (∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → cls j₁ = cls j₂ →
      Disjoint (activeVerts (C j₁)) (activeVerts (C j₂)))

/-- The ecd index of `G`: the least `k : ℕ` such that `G` admits a `k`-ecd, or `⊤` if `G`
admits no even cycle decomposition. -/
noncomputable def ecdIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasKEcd G n}

/-! ### Basic properties of `HasEcd`, `HasKEcd`, and `ecdIndex` -/

theorem hasKEcd_imp_hasEcd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasKEcd G k) : HasEcd G := by
  rcases h with ⟨m, C, _, hC, hpart, _⟩
  exact ⟨m, C, hC, hpart⟩

theorem hasEcd_iff_exists_hasKEcd {V : Type*} [Fintype V] {G : SimpleGraph V} :
    HasEcd G ↔ ∃ k : ℕ, HasKEcd G k := by
  constructor
  · rintro ⟨m, C, hC, hpart⟩
    exact ⟨m, m, C, id, hC, hpart, fun _ _ hne heq => (hne heq).elim⟩
  · rintro ⟨_, h⟩
    exact hasKEcd_imp_hasEcd h

theorem hasKEcd_mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : HasKEcd G k₁) (hle : k₁ ≤ k₂) : HasKEcd G k₂ := by
  rcases h with ⟨m, C, cls, hC, hpart, hdisj⟩
  refine ⟨m, C, fun j => Fin.castLE hle (cls j), hC, hpart, fun j₁ j₂ hne hcls => ?_⟩
  exact hdisj j₁ j₂ hne (Fin.castLE_injective hle hcls)

theorem ecdIndex_le_of_hasKEcd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : HasKEcd G k) : ecdIndex G ≤ k :=
  sInf_le ⟨k, rfl, h⟩

theorem ecdIndex_eq_top_of_not_hasEcd {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ¬ HasEcd G) : ecdIndex G = ⊤ := by
  unfold ecdIndex
  have hempty : {k : ℕ∞ | ∃ n : ℕ, k = n ∧ HasKEcd G n} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro n _ hn
    exact h (hasKEcd_imp_hasEcd hn)
  rw [hempty, sInf_empty]

theorem ecdIndex_ge_of_forall_not_hasKEcd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ n < k, ¬ HasKEcd G n) : (k : ℕ∞) ≤ ecdIndex G := by
  refine le_sInf ?_
  rintro x ⟨n, rfl, hn⟩
  have hle : k ≤ n := by
    by_contra hlt
    exact h n (Nat.lt_of_not_ge hlt) hn
  exact Nat.cast_le.mpr hle

theorem ecdIndex_eq_of_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h_att : HasKEcd G k) (h_lb : ∀ n < k, ¬ HasKEcd G n) : ecdIndex G = k :=
  le_antisymm (ecdIndex_le_of_hasKEcd h_att) (ecdIndex_ge_of_forall_not_hasKEcd h_lb)

/-! ### Isomorphism invariance -/

private lemma activeVerts_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : W} : v ∈ activeVerts H ↔ e.symm v ∈ activeVerts G := by
  constructor
  · rintro ⟨w, hvw⟩
    exact ⟨e.symm w, e.symm.map_rel_iff.mpr hvw⟩
  · rintro ⟨u, hu⟩
    refine ⟨e u, ?_⟩
    have := e.map_rel_iff.mpr hu
    simpa using this

private lemma isEvenCycle_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {C₁ : SimpleGraph V} {C₂ : SimpleGraph W} (e : C₁ ≃g C₂)
    (h : IsEvenCycle C₁) : IsEvenCycle C₂ := by
  classical
  rcases h with ⟨⟨v₀, hv₀⟩, heven, hdeg, hreach⟩
  refine ⟨⟨e v₀, (activeVerts_of_iso e).mpr (by simpa using hv₀)⟩, ?_, ?_, ?_⟩
  · have hcard :
        (Finset.univ.filter (fun v : W => v ∈ activeVerts C₂)).card =
        (Finset.univ.filter (fun v : V => v ∈ activeVerts C₁)).card := by
      refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact (activeVerts_of_iso e).mp hv
      · intro v₁ _ v₂ _ hEq
        exact e.symm.injective hEq
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨e u, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (activeVerts_of_iso e).mpr (by simpa using hu)
    convert heven using 1
  · intro v hv
    have hcard : (C₂.neighborFinset v).card = (C₁.neighborFinset (e.symm v)).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact e.symm.map_rel_iff.mpr hw
      · intro w₁ _ w₂ _ hEq
        exact e.symm.injective hEq
      · intro u hu
        rw [mem_neighborFinset] at hu
        refine ⟨e u, ?_, by simp⟩
        rw [mem_neighborFinset]
        have := e.map_rel_iff.mpr hu
        simpa using this
    rw [hcard]
    exact hdeg (e.symm v) ((activeVerts_of_iso e).mp hv)
  · intro u hu w hw
    have hr := hreach (e.symm u) ((activeVerts_of_iso e).mp hu)
      (e.symm w) ((activeVerts_of_iso e).mp hw)
    rcases hr with ⟨p⟩
    refine ⟨?_⟩
    have q := p.map e.toHom
    simpa using q

private def isoComap {V W : Type*} (C : SimpleGraph V) (e : V ≃ W) :
    C ≃g C.comap e.symm where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.comap_adj]

theorem hasEcd_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : HasEcd G) : HasEcd H := by
  rcases h with ⟨m, C, hC, hpart⟩
  refine ⟨m, fun j => (C j).comap e.symm, ?_, ?_⟩
  · intro j
    refine ⟨?_, isEvenCycle_of_iso (isoComap (C j) e.toEquiv) (hC j).2⟩
    intro u v huv
    have hG : G.Adj (e.symm u) (e.symm v) := (hC j).1 huv
    exact e.symm.map_rel_iff.mp hG
  · intro u v huv
    have hG : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    exact hpart hG

theorem hasKEcd_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HasKEcd G k) : HasKEcd H k := by
  rcases h with ⟨m, C, cls, hC, hpart, hdisj⟩
  refine ⟨m, fun j => (C j).comap e.symm, cls, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, isEvenCycle_of_iso (isoComap (C j) e.toEquiv) (hC j).2⟩
    intro u v huv
    have hG : G.Adj (e.symm u) (e.symm v) := (hC j).1 huv
    exact e.symm.map_rel_iff.mp hG
  · intro u v huv
    have hG : G.Adj (e.symm u) (e.symm v) := e.symm.map_rel_iff.mpr huv
    exact hpart hG
  · intro j₁ j₂ hne hcls
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hu₁ : e.symm v ∈ activeVerts (C j₁) :=
      (activeVerts_of_iso (isoComap (C j₁) e.toEquiv)).mp hv₁
    have hu₂ : e.symm v ∈ activeVerts (C j₂) :=
      (activeVerts_of_iso (isoComap (C j₂) e.toEquiv)).mp hv₂
    exact Set.disjoint_left.mp (hdisj j₁ j₂ hne hcls) hu₁ hu₂

theorem ecdIndex_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    ecdIndex G = ecdIndex H := by
  unfold ecdIndex
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, rfl, hn⟩
    exact ⟨n, rfl, hasKEcd_of_iso e hn⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨n, rfl, hasKEcd_of_iso e.symm hn⟩

/-! ### Sufficiency of local `k`-ecd colourings (Proposition 2) -/

/-- A `2k`-edge-colouring `f : Sym2 V → Fin (2 * k)` is a local `k`-ecd colouring of `G`
if for every vertex `v` and colour class `i : Fin k`, either `v` is incident to no edge
of class `i` (colours `2 * i` and `2 * i + 1`), or `v` is incident to a unique edge of
colour `2 * i` and a unique edge of colour `2 * i + 1`. -/
def IsKEcdColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (f : Sym2 V → Fin (2 * k)) : Prop :=
  ∀ (v : V) (i : Fin k),
    (∀ w, G.Adj v w → (f s(v, w)).val / 2 ≠ i.val) ∨
    ((∃! w, G.Adj v w ∧ (f s(v, w)).val = 2 * i.val) ∧
     (∃! w, G.Adj v w ∧ (f s(v, w)).val = 2 * i.val + 1))

/-- The support of colour class `i` in `G` under `f`: the set of vertices incident to at
least one edge of class `i`. -/
noncomputable def classSupport {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin (2 * k)) (i : Fin k) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ w, G.Adj v w ∧ (f s(v, w)).val / 2 = i.val)

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (S : Finset α) (_ : S.card = n) (g : α → α),
      (∀ x ∈ S, g x ∈ S) →
      (∀ x ∈ S, g (g x) = x) →
      (∀ x ∈ S, g x ≠ x) →
      Even S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard g hmem hinv hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · let S' : Finset α := (S.erase x).erase (g x)
      have hgx : g x ∈ S := hmem x hx
      have hgx_ne : g x ≠ x := hne x hx
      have hgx_mem : g x ∈ S.erase x := Finset.mem_erase.mpr ⟨hgx_ne, hgx⟩
      have hcard' : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hgx_mem
        omega
      have hlt : S'.card < n := by omega
      have hmem' : ∀ y ∈ S', g y ∈ S' := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        rcases hy with ⟨hy_ne_gx, hy_ne_x, hyS⟩
        refine ⟨?_, ?_, hmem y hyS⟩
        · intro heq
          have : y = x := by
            calc y = g (g y) := (hinv y hyS).symm
            _ = g (g x) := by rw [heq]
            _ = x := hinv x hx
          exact hy_ne_x this
        · intro heq
          have : y = g x := by
            calc y = g (g y) := (hinv y hyS).symm
            _ = g x := by rw [heq]
          exact hy_ne_gx this
      have hinv' : ∀ y ∈ S', g (g y) = y := fun y hy =>
        hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hne' : ∀ y ∈ S', g y ≠ y := fun y hy =>
        hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hev' : Even S'.card := ih S'.card hlt S' rfl g hmem' hinv' hne'
      rw [hcard']
      rcases hev' with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩

private def colorClassGraph {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (f : Sym2 V → Fin (2 * k)) (i : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (f s(u, v)).val / 2 = i.val
  symm := ⟨fun _ _ ⟨huv, hc⟩ => ⟨huv.symm, by rw [Sym2.eq_swap]; exact hc⟩⟩
  loopless := ⟨fun v ⟨hvv, _⟩ => G.loopless.irrefl v hvv⟩

private def compSubgraph {V : Type*} (H : SimpleGraph V)
    (c : H.ConnectedComponent) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ H.connectedComponentMk u = c
  symm := ⟨fun _ _ ⟨huv, hu⟩ =>
    ⟨huv.symm, (ConnectedComponent.sound huv.reachable).symm.trans hu⟩⟩
  loopless := ⟨fun v ⟨hvv, _⟩ => H.loopless.irrefl v hvv⟩

private def walkLiftCompSubgraph {V : Type*} {H : SimpleGraph V}
    {c : H.ConnectedComponent} :
    ∀ {u w : V}, H.Walk u w → H.connectedComponentMk u = c → (compSubgraph H c).Walk u w
  | _, _, .nil, _ => .nil
  | _, _, .cons hab p', hu =>
    .cons ⟨hab, hu⟩
      (walkLiftCompSubgraph p' ((ConnectedComponent.sound hab.reachable).symm.trans hu))

/-- Sufficiency direction of Proposition 2 (`arXiv:2611.41240v1`): any local `k`-ecd colouring
of a finite simple graph `G` yields a `k`-ecd of `G`. -/
theorem isKEcdColoring_imp_hasKEcd {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : Sym2 V → Fin (2 * k)} (hf : IsKEcdColoring G k f) : HasKEcd G k := by
  classical
  let H : Fin k → SimpleGraph V := fun i => colorClassGraph G f i
  let ActiveComp :=
    { p : Σ i : Fin k, (H i).ConnectedComponent //
      (activeVerts (compSubgraph (H p.1) p.2)).Nonempty }
  have : ∀ i : Fin k, Finite (H i).ConnectedComponent := fun i =>
    Finite.of_surjective (H i).connectedComponentMk (fun c => c.exists_rep)
  have : Fintype ActiveComp := Fintype.ofFinite ActiveComp
  let eIdx : ActiveComp ≃ Fin (Fintype.card ActiveComp) := Fintype.equivFin ActiveComp
  let compOf : ActiveComp → SimpleGraph V := fun p => compSubgraph (H p.1.1) p.1.2
  refine ⟨Fintype.card ActiveComp,
    fun j => compOf (eIdx.symm j),
    fun j => (eIdx.symm j).1.1, ?_, ?_, ?_⟩
  · intro j
    let i : Fin k := (eIdx.symm j).1.1
    let c : (H i).ConnectedComponent := (eIdx.symm j).1.2
    have hnonempty : (activeVerts (compSubgraph (H i) c)).Nonempty := (eIdx.symm j).2
    have hle : compSubgraph (H i) c ≤ G := fun _ _ h => h.1.1
    refine ⟨hle, hnonempty, ?_, ?_, ?_⟩
    · -- Even number of active vertices via the colour-`2 * i` fixed-point-free involution.
      let S : Finset V := Finset.univ.filter (fun v => v ∈ activeVerts (compSubgraph (H i) c))
      have huniq : ∀ v ∈ S,
          ∃! w, G.Adj v w ∧ (f s(v, w)).val = 2 * i.val := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rcases hv.2 with ⟨w, ⟨hvw, hcol⟩, _⟩
        rcases hf v i with hnone | ⟨h0, _⟩
        · exact (hnone w hvw hcol).elim
        · exact h0
      let g : V → V := fun v =>
        if hv : v ∈ S then (huniq v hv).choose else v
      have hg_spec : ∀ v (hv : v ∈ S),
          G.Adj v (g v) ∧ (f s(v, g v)).val = 2 * i.val := by
        intro v hv
        simp only [g, dif_pos hv]
        exact (huniq v hv).choose_spec.1
      have hg_uniq : ∀ v (hv : v ∈ S) w,
          G.Adj v w ∧ (f s(v, w)).val = 2 * i.val → w = g v := by
        intro v hv w hw
        simp only [g, dif_pos hv]
        exact (huniq v hv).choose_spec.2 w hw
      have hg_mem : ∀ v ∈ S, g v ∈ S := by
        intro v hv
        have ⟨hadj, hval⟩ := hg_spec v hv
        have hmk : (H i).connectedComponentMk v = c := by
          rw [Finset.mem_filter] at hv
          rcases hv.2 with ⟨_, _, hmk⟩
          exact hmk
        have hH : (H i).Adj v (g v) := ⟨hadj, by omega⟩
        have hmk' : (H i).connectedComponentMk (g v) = c :=
          (ConnectedComponent.sound hH.reachable).symm.trans hmk
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, v, hH.symm, hmk'⟩
      have hg_inv : ∀ v ∈ S, g (g v) = v := by
        intro v hv
        have hgv : g v ∈ S := hg_mem v hv
        have ⟨hadj, hval⟩ := hg_spec v hv
        have hrev : G.Adj (g v) v ∧ (f s(g v, v)).val = 2 * i.val :=
          ⟨hadj.symm, by rw [Sym2.eq_swap]; exact hval⟩
        exact (hg_uniq (g v) hgv v hrev).symm
      have hg_ne : ∀ v ∈ S, g v ≠ v := by
        intro v hv heq
        have ⟨hadj, _⟩ := hg_spec v hv
        rw [heq] at hadj
        exact G.loopless.irrefl v hadj
      exact even_card_of_fpf_involution S.card S rfl g hg_mem hg_inv hg_ne
    · -- Every active vertex has degree 2 in `compSubgraph (H i) c`.
      intro v hv
      rcases hv with ⟨w₀, ⟨hvw₀, hcol₀⟩, hmk⟩
      rcases hf v i with hnone | ⟨⟨w₁, ⟨hadj₁, hc₁⟩, huniq₁⟩, ⟨w₂, ⟨hadj₂, hc₂⟩, huniq₂⟩⟩
      · exact (hnone w₀ hvw₀ hcol₀).elim
      · have hne : w₁ ≠ w₂ := by
          intro heq
          subst heq
          omega
        have hset : (compSubgraph (H i) c).neighborFinset v = {w₁, w₂} := by
          ext w
          rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hvw, hcol⟩, _⟩
            have hcases : (f s(v, w)).val = 2 * i.val ∨ (f s(v, w)).val = 2 * i.val + 1 := by
              omega
            rcases hcases with h1 | h2
            · exact Or.inl (huniq₁ w ⟨hvw, h1⟩)
            · exact Or.inr (huniq₂ w ⟨hvw, h2⟩)
          · rintro (rfl | rfl)
            · exact ⟨⟨hadj₁, by omega⟩, hmk⟩
            · exact ⟨⟨hadj₂, by omega⟩, hmk⟩
        rw [hset, Finset.card_pair hne]
    · -- Any two active vertices in the same component are reachable within `compSubgraph (H i) c`.
      intro u hu w hw
      rcases hu with ⟨_, _, hmku⟩
      rcases hw with ⟨_, _, hmkw⟩
      have hr : (H i).Reachable u w :=
        ConnectedComponent.exact (hmku.trans hmkw.symm)
      rcases hr with ⟨p⟩
      exact ⟨walkLiftCompSubgraph p hmku⟩
  · -- Edge partition: every edge of `G` belongs to a unique active component subgraph.
    intro u v huv
    let i : Fin k := ⟨(f s(u, v)).val / 2, by have := (f s(u, v)).isLt; omega⟩
    let c : (H i).ConnectedComponent := (H i).connectedComponentMk u
    have hadj_c : (compSubgraph (H i) c).Adj u v := ⟨⟨huv, rfl⟩, rfl⟩
    let p : ActiveComp := ⟨⟨i, c⟩, ⟨u, v, hadj_c⟩⟩
    refine ⟨eIdx p, ?_, ?_⟩
    · dsimp only
      rw [eIdx.symm_apply_apply]
      exact hadj_c
    · intro j' hj'
      dsimp only at hj'
      have hp' : eIdx.symm j' = p := by
        rcases hq : eIdx.symm j' with ⟨⟨i', c'⟩, hne'⟩
        rw [hq] at hj'
        have hi' : i' = i := Fin.ext hj'.1.2.symm
        subst hi'
        have hc' : c' = c := hj'.2.symm
        subst hc'
        rfl
      exact (eIdx.symm_apply_eq).mp hp'
  · -- Cycles in the same colour class come from distinct components and are vertex-disjoint.
    intro j₁ j₂ hne hcls
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    dsimp only at hv₁ hv₂ hcls
    have hEq : eIdx.symm j₁ = eIdx.symm j₂ := by
      rcases h1 : eIdx.symm j₁ with ⟨⟨i₁, c₁⟩, hne₁⟩
      rcases h2 : eIdx.symm j₂ with ⟨⟨i₂, c₂⟩, hne₂⟩
      rw [h1] at hv₁ hcls
      rw [h2] at hv₂ hcls
      change i₁ = i₂ at hcls
      subst hcls
      rcases hv₁ with ⟨_, _, hmk₁⟩
      rcases hv₂ with ⟨_, _, hmk₂⟩
      have hc : c₁ = c₂ := hmk₁.symm.trans hmk₂
      subst hc
      rfl
    exact hne (eIdx.symm.injective hEq)

theorem isKEcdColoring_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {f : Sym2 V → Fin (2 * k)}
    (hf : IsKEcdColoring G k f) :
    IsKEcdColoring H k (fun x => f (x.map e.symm)) := by
  intro v i
  rcases hf (e.symm v) i with hnone | ⟨⟨w₀, ⟨hadj₀, hc₀⟩, huniq₀⟩, ⟨w₁, ⟨hadj₁, hc₁⟩, huniq₁⟩⟩
  · left
    intro w hvw
    dsimp only
    rw [Sym2.map_mk]
    exact hnone (e.symm w) (e.symm.map_rel_iff.mpr hvw)
  · right
    constructor
    · refine ⟨e w₀, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · have := e.map_rel_iff.mpr hadj₀
          simpa using this
        · dsimp only
          rw [Sym2.map_mk]
          simpa using hc₀
      · intro w ⟨hvw, hcw⟩
        dsimp only at hcw
        rw [Sym2.map_mk] at hcw
        have := huniq₀ (e.symm w) ⟨e.symm.map_rel_iff.mpr hvw, hcw⟩
        exact (e.symm_apply_eq).mp this
    · refine ⟨e w₁, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · have := e.map_rel_iff.mpr hadj₁
          simpa using this
        · dsimp only
          rw [Sym2.map_mk]
          simpa using hc₁
      · intro w ⟨hvw, hcw⟩
        dsimp only at hcw
        rw [Sym2.map_mk] at hcw
        have := huniq₁ (e.symm w) ⟨e.symm.map_rel_iff.mpr hvw, hcw⟩
        exact (e.symm_apply_eq).mp this

theorem classSupport_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (f : Sym2 V → Fin (2 * k)) (i : Fin k) :
    classSupport H (fun x => f (x.map e.symm)) i =
      (classSupport G f i).map e.toEquiv.toEmbedding := by
  classical
  ext v
  simp only [classSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨w, hvw, hcol⟩
    rw [Sym2.map_mk] at hcol
    refine ⟨e.symm v, ⟨e.symm w, e.symm.map_rel_iff.mpr hvw, hcol⟩, by simp⟩
  · rintro ⟨u, ⟨w, huw, hcol⟩, rfl⟩
    refine ⟨e w, e.map_rel_iff.mpr huw, ?_⟩
    rw [Sym2.map_mk]
    simpa using hcol

/-! ### General lower bounds and odd-order obstructions -/

open Classical in
theorem isEvenCycle_four_le_card {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hC : IsEvenCycle C) :
    4 ≤ (Finset.univ.filter (fun v => v ∈ activeVerts C)).card := by
  rcases hC with ⟨⟨v, hv⟩, heven, hdeg, _⟩
  let S : Finset V := Finset.univ.filter (fun v => v ∈ activeVerts C)
  have hsub : insert v (C.neighborFinset v) ⊆ S := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · exact hv
    · rw [mem_neighborFinset] at hw
      exact ⟨v, hw.symm⟩
  have hv_not_mem : v ∉ C.neighborFinset v := by
    rw [mem_neighborFinset]
    exact C.loopless.irrefl v
  have h3 : 3 ≤ S.card := by
    calc 3 = (C.neighborFinset v).card + 1 := by rw [hdeg v hv]
    _ = (insert v (C.neighborFinset v)).card := (Finset.card_insert_of_notMem hv_not_mem).symm
    _ ≤ S.card := Finset.card_le_card hsub
  rcases heven with ⟨t, ht⟩
  change S.card = t + t at ht
  change 4 ≤ S.card
  omega

open Classical in
theorem isEvenCycle_edge_card_eq_active_card {V : Type*} [Fintype V] {C : SimpleGraph V}
    (hC : IsEvenCycle C) :
    C.edgeFinset.card = (Finset.univ.filter (fun v => v ∈ activeVerts C)).card := by
  rcases hC with ⟨_, _, hdeg, _⟩
  let S : Finset V := Finset.univ.filter (fun v => v ∈ activeVerts C)
  have hhand := C.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, C.degree v = 2 * S.card := by
    calc ∑ v : V, C.degree v
        = ∑ v ∈ S, C.degree v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) ?_
          intro v _ hv
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact hv ⟨w, hw⟩
      _ = ∑ _v ∈ S, 2 := by
          refine Finset.sum_congr rfl ?_
          intro v hv
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [← card_neighborFinset_eq_degree]
          exact hdeg v hv
      _ = 2 * S.card := by simp [mul_comm]
  change C.edgeFinset.card = S.card
  omega

open Classical in
private lemma edgeFinset_card_eq_sum_of_partition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {m : ℕ} {C : Fin m → SimpleGraph V}
    (hle : ∀ j, C j ≤ G)
    (hpart : ∀ {u v : V}, G.Adj u v → ∃! j : Fin m, (C j).Adj u v) :
    G.edgeFinset.card = ∑ j : Fin m, (C j).edgeFinset.card := by
  have hunion : G.edgeFinset = Finset.univ.biUnion (fun j : Fin m => (C j).edgeFinset) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    induction e using Sym2.inductionOn with
    | hf u v =>
      simp only [mem_edgeSet]
      constructor
      · intro huv
        rcases hpart huv with ⟨j, hj, _⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact hle j hj
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun j => (C j).edgeFinset) := by
    intro j₁ _ j₂ _ hne
    change Disjoint (C j₁).edgeFinset (C j₂).edgeFinset
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_edgeFinset] at he₁ he₂
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [mem_edgeSet] at he₁ he₂
      have huv : G.Adj u v := hle j₁ he₁
      rcases hpart huv with ⟨j, _, hj_uniq⟩
      exact hne ((hj_uniq j₁ he₁).trans (hj_uniq j₂ he₂).symm)
  rw [hunion, Finset.card_biUnion hdisj]

private lemma even_sum_of_forall_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem odd_order_four_r_plus_two_not_hasEcd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {r : ℕ}
    (hodd : Odd (Fintype.card V))
    (hreg : ∀ v : V, (G.neighborFinset v).card = 4 * r + 2) :
    ¬ HasEcd G := by
  rintro ⟨m, C, hC, hpart⟩
  classical
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  have hsum_deg : ∑ v : V, G.degree v = Fintype.card V * (4 * r + 2) := by
    calc ∑ v : V, G.degree v
        = ∑ _v : V, (4 * r + 2) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← card_neighborFinset_eq_degree]
          exact hreg v
      _ = Fintype.card V * (4 * r + 2) := by simp
  have hmul : Fintype.card V * (4 * r + 2) = 2 * (Fintype.card V * (2 * r + 1)) := by
    rw [show 4 * r + 2 = 2 * (2 * r + 1) by omega, ← mul_assoc, mul_comm (Fintype.card V) 2,
      mul_assoc]
  have hedge_eq : G.edgeFinset.card = Fintype.card V * (2 * r + 1) := by
    have h2 : 2 * G.edgeFinset.card = 2 * (Fintype.card V * (2 * r + 1)) :=
      hhand.symm.trans (hsum_deg.trans hmul)
    omega
  have hedge_odd : Odd G.edgeFinset.card := by
    rw [hedge_eq]
    exact hodd.mul ⟨r, by omega⟩
  have hedge_even : Even G.edgeFinset.card := by
    rw [edgeFinset_card_eq_sum_of_partition (fun j => (hC j).1) hpart]
    refine even_sum_of_forall_even Finset.univ _ fun j _ => ?_
    rw [isEvenCycle_edge_card_eq_active_card (hC j).2]
    exact (hC j).2.2.1
  exact (Nat.not_odd_iff_even.mpr hedge_even) hedge_odd

theorem odd_order_two_k_regular_not_hasKEcd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {k : ℕ}
    (hk : 1 ≤ k)
    (hodd : Odd (Fintype.card V))
    (hreg : ∀ v : V, (G.neighborFinset v).card = 2 * k) :
    ¬ HasKEcd G k := by
  rintro ⟨m, C, cls, hC, hpart, hdisj⟩
  classical
  have hreg' : ∀ v : V,
      (@SimpleGraph.neighborFinset V G v _).card = 2 * k := by
    intro v
    convert hreg v using 2
  let i₀ : Fin k := ⟨0, hk⟩
  let J : Fin k → Finset (Fin m) := fun i => Finset.univ.filter (fun j => cls j = i)
  have hall_active : ∀ v : V, ∃ j ∈ J i₀, v ∈ activeVerts (C j) := by
    intro v
    have hnb_union :
        (@SimpleGraph.neighborFinset V G v _) =
        Finset.univ.biUnion (fun j : Fin m => (C j).neighborFinset v) := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hvw
        rcases hpart hvw with ⟨j, hj, _⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        exact (hC j).1 hj
    have hnb_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
        (fun j => (C j).neighborFinset v) := by
      intro j₁ _ j₂ _ hne
      change Disjoint ((C j₁).neighborFinset v) ((C j₂).neighborFinset v)
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rw [mem_neighborFinset] at hw₁ hw₂
      rcases hpart ((hC j₁).1 hw₁) with ⟨j, _, hj_uniq⟩
      exact hne ((hj_uniq j₁ hw₁).trans (hj_uniq j₂ hw₂).symm)
    have hsum_m : ∑ j : Fin m, ((C j).neighborFinset v).card = 2 * k := by
      rw [← Finset.card_biUnion hnb_disj, ← hnb_union, hreg' v]
    have hsum_k :
        ∑ i : Fin k, ∑ j ∈ J i, ((C j).neighborFinset v).card = 2 * k := by
      rw [← hsum_m]
      exact Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) cls
        (fun j => ((C j).neighborFinset v).card)
    have hle2 : ∀ i : Fin k, ∑ j ∈ J i, ((C j).neighborFinset v).card ≤ 2 := by
      intro i
      by_cases hex : ∃ j₀ ∈ J i, v ∈ activeVerts (C j₀)
      · rcases hex with ⟨j₀, hj₀, hv₀⟩
        have hsingle : ∑ j ∈ J i, ((C j).neighborFinset v).card =
            ((C j₀).neighborFinset v).card := by
          refine Finset.sum_eq_single j₀ ?_ (fun h => (h hj₀).elim)
          intro j hj hne
          have hcls_eq : cls j = cls j₀ := by
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj hj₀
            exact hj.trans hj₀.symm
          have hv_not : v ∉ activeVerts (C j) := fun hvj =>
            Set.disjoint_left.mp (hdisj j j₀ hne hcls_eq) hvj hv₀
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact hv_not ⟨w, hw⟩
        rw [hsingle, (hC j₀).2.2.2.1 v hv₀]
      · push Not at hex
        have hzero : ∑ j ∈ J i, ((C j).neighborFinset v).card = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighborFinset] at hw
          exact hex j hj ⟨w, hw⟩
        omega
    have hsum_eq :
        ∑ i : Fin k, ∑ j ∈ J i, ((C j).neighborFinset v).card = ∑ _i : Fin k, 2 := by
      rw [hsum_k]
      simp [mul_comm]
    have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ∑ j ∈ J i, ((C j).neighborFinset v).card = 2 :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ => hle2 i)).mp hsum_eq
    have hi₀_eq : ∑ j ∈ J i₀, ((C j).neighborFinset v).card = 2 :=
      hall_eq i₀ (Finset.mem_univ i₀)
    by_contra hnone
    push Not at hnone
    have hzero : ∑ j ∈ J i₀, ((C j).neighborFinset v).card = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset] at hw
      exact hnone j hj ⟨w, hw⟩
    omega
  -- The active vertex sets of class `i₀` partition `V` into even-sized sets.
  let A : Fin m → Finset V := fun j => Finset.univ.filter (fun v => v ∈ activeVerts (C j))
  have huniv : (Finset.univ : Finset V) = (J i₀).biUnion A := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, A, Finset.mem_filter, true_and, true_iff]
    exact hall_active v
  have hA_disj : Set.PairwiseDisjoint (↑(J i₀)) A := by
    intro j₁ hj₁ j₂ hj₂ hne
    change Disjoint (A j₁) (A j₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    simp only [Finset.mem_coe, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact Set.disjoint_left.mp (hdisj j₁ j₂ hne (hj₁.trans hj₂.symm)) hv₁ hv₂
  have hcard_V : Fintype.card V = ∑ j ∈ J i₀, (A j).card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hA_disj]
  have heven_V : Even (Fintype.card V) := by
    rw [hcard_V]
    refine even_sum_of_forall_even (J i₀) (fun j => (A j).card) fun j _ => ?_
    exact (hC j).2.2.1
  exact (Nat.not_odd_iff_even.mpr heven_V) hodd

theorem odd_order_two_k_regular_ecdIndex_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)] {k : ℕ}
    (hk : 1 ≤ k)
    (hodd : Odd (Fintype.card V))
    (hreg : ∀ v : V, (G.neighborFinset v).card = 2 * k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ ecdIndex G := by
  refine ecdIndex_ge_of_forall_not_hasKEcd fun n hn hkn => ?_
  exact odd_order_two_k_regular_not_hasKEcd hk hodd hreg
    (hasKEcd_mono hkn (Nat.lt_succ_iff.mp hn))

theorem k5_not_hasEcd : ¬ HasEcd (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨m, C, hC, hpart⟩
  have hdeg : ∀ v : Fin 5, ((⊤ : SimpleGraph (Fin 5)).neighborFinset v).card = 4 := by
    decide
  classical
  have hdeg' : ∀ v : Fin 5,
      (@SimpleGraph.neighborFinset (Fin 5) ⊤ v _).card = 4 := by
    intro v
    convert hdeg v using 2
  have hhand := (⊤ : SimpleGraph (Fin 5)).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).degree v = 20 := by
    calc ∑ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).degree v
        = ∑ _v : Fin 5, 4 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← card_neighborFinset_eq_degree]
          exact hdeg' v
      _ = 20 := by decide
  have hcard10 : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
    omega
  have hpart_sum := edgeFinset_card_eq_sum_of_partition (fun j => (hC j).1) hpart
  have hall4 : ∀ j : Fin m, (C j).edgeFinset.card = 4 := by
    intro j
    rw [isEvenCycle_edge_card_eq_active_card (hC j).2]
    have hge4 : 4 ≤ (Finset.univ.filter (fun v : Fin 5 => v ∈ activeVerts (C j))).card :=
      isEvenCycle_four_le_card (hC j).2
    have hle5 : (Finset.univ.filter (fun v : Fin 5 => v ∈ activeVerts (C j))).card ≤ 5 := by
      calc (Finset.univ.filter (fun v : Fin 5 => v ∈ activeVerts (C j))).card
          ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_filter_le _ _
        _ = 5 := by simp
    rcases (hC j).2.2.1 with ⟨t, ht⟩
    omega
  have h4m : 10 = 4 * m := by
    calc 10 = (⊤ : SimpleGraph (Fin 5)).edgeFinset.card := hcard10.symm
      _ = ∑ j : Fin m, (C j).edgeFinset.card := hpart_sum
      _ = ∑ _j : Fin m, 4 := Finset.sum_congr rfl fun j _ => hall4 j
      _ = 4 * m := by simp [mul_comm]
  omega

theorem k5_ecdIndex_eq_top : ecdIndex (⊤ : SimpleGraph (Fin 5)) = ⊤ :=
  ecdIndex_eq_top_of_not_hasEcd k5_not_hasEcd

end TruthMines.CirculantEvenCycles
