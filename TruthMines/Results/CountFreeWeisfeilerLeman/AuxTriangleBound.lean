module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation

/-!
# `O(|U| log |U|)` Saturation of Auxiliary Triangle-Completion Chains

Proves a self-contained `2 * |U| * (Nat.clog 2 |U| + 3)` component-minimum and diameter-halving
chain-length bound for strictly increasing sequences `H : Fin K → SimpleGraph (U ⊕ U)` of graphs on
`U ⊕ U` (for nonempty finite `U`) that have no lower-to-lower edges (`NoLowerEdges`, permitting
upper-to-upper and upper-to-lower edges) and satisfy consecutive-step triangle closure
`triComplete (H j) ≤ H (j + 1)`. This serves as a simpler `O(|U| log |U|)` substitute for the
`O(|U|)` minimal-counterexample bound of Sandra Kiefer & Pascal Schweitzer (*Logical Methods in
Computer Science* **15**(2):19, 2019, Lemma 3.13), which still suffices for the `O(n² / log n)`
pair-refinement bound once `1 ≤ |U| ≤ n^{4/3}`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.CountFreeWeisfeilerLeman

section AuxTriangle

variable {U : Type}

/-- An auxiliary graph on `U ⊕ U` (upper vertices `Sum.inl u`, lower vertices `Sum.inr u`) has
no edges between two lower vertices. -/
def NoLowerEdges (H : SimpleGraph (U ⊕ U)) : Prop :=
  ∀ a b : U, ¬ H.Adj (.inr a) (.inr b)

/-- Kiefer–Schweitzer triangle completion `△(H)` on `U ⊕ U`:
* connects two distinct upper vertices if they are already adjacent or share any neighbor in
  `U ⊕ U`;
* connects an upper vertex `u` and a lower vertex `v` if they are already adjacent or share an
  upper neighbor `w : U`. -/
def triComplete (H : SimpleGraph (U ⊕ U)) : SimpleGraph (U ⊕ U) where
  Adj x y :=
    H.Adj x y ∨
    (x ≠ y ∧
      match x, y with
      | .inl u₁, .inl u₂ => ∃ z : U ⊕ U, H.Adj (.inl u₁) z ∧ H.Adj z (.inl u₂)
      | .inl u, .inr v => ∃ w : U, H.Adj (.inl u) (.inl w) ∧ H.Adj (.inl w) (.inr v)
      | .inr v, .inl u => ∃ w : U, H.Adj (.inl u) (.inl w) ∧ H.Adj (.inl w) (.inr v)
      | .inr _, .inr _ => False)
  symm := ⟨fun x y h => by
    rcases h with hadj | ⟨hne, htri⟩
    · exact Or.inl (SimpleGraph.adj_symm H hadj)
    · refine Or.inr ⟨hne.symm, ?_⟩
      cases x <;> cases y
      · rcases htri with ⟨z, hz1, hz2⟩
        exact ⟨z, SimpleGraph.adj_symm H hz2, SimpleGraph.adj_symm H hz1⟩
      · exact htri
      · exact htri
      · exact htri⟩
  loopless := ⟨fun x h => by
    rcases h with hadj | ⟨hne, _⟩
    · exact H.loopless.irrefl x hadj
    · exact hne rfl⟩

/-! ## Walk Lists, Loop-Erasure, and Upper-Walk Halving -/

/-- `IsGraphWalk G x l y` holds when `x :: l` is a valid walk in `G` ending at `y`. -/
def IsGraphWalk {W : Type} (G : SimpleGraph W) : W → List W → W → Prop
  | x, [], y => x = y
  | x, z :: rest, y => G.Adj x z ∧ IsGraphWalk G z rest y

lemma isGraphWalk_append {W : Type} {G : SimpleGraph W} {x y z : W} {l₁ l₂ : List W}
    (h₁ : IsGraphWalk G x l₁ y) (h₂ : IsGraphWalk G y l₂ z) :
    IsGraphWalk G x (l₁ ++ l₂) z := by
  induction l₁ generalizing x with
  | nil =>
    subst h₁
    exact h₂
  | cons w rest ih =>
    exact ⟨h₁.1, ih h₁.2⟩

lemma isGraphWalk_split {W : Type} {G : SimpleGraph W} {x z : W} {l₁ l₂ : List W} {m : W}
    (h : IsGraphWalk G x (l₁ ++ m :: l₂) z) :
    IsGraphWalk G x (l₁ ++ [m]) m ∧ IsGraphWalk G m l₂ z := by
  induction l₁ generalizing x with
  | nil =>
    exact ⟨⟨h.1, rfl⟩, h.2⟩
  | cons w rest ih =>
    rcases ih h.2 with ⟨ha, hb⟩
    exact ⟨⟨h.1, ha⟩, hb⟩

lemma exists_walk_of_reflTransGen {W : Type} {G : SimpleGraph W} {x y : W}
    (h : Relation.ReflTransGen G.Adj x y) :
    ∃ l : List W, IsGraphWalk G x l y := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hadj ih =>
    rcases ih with ⟨l, hl⟩
    exact ⟨l ++ [_], isGraphWalk_append hl ⟨hadj, rfl⟩⟩

lemma reflTransGen_symm {W : Type} {G : SimpleGraph W} {x y : W}
    (h : Relation.ReflTransGen G.Adj x y) :
    Relation.ReflTransGen G.Adj y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.head (SimpleGraph.adj_symm G hadj) ih

lemma reflTransGen_mono_graph {W : Type} {G₁ G₂ : SimpleGraph W} (hle : G₁ ≤ G₂) {x y : W}
    (h : Relation.ReflTransGen G₁.Adj x y) :
    Relation.ReflTransGen G₂.Adj x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih => exact Relation.ReflTransGen.tail ih (hle hadj)

lemma exists_nodup_walk_aux {W : Type} (G : SimpleGraph W) :
    ∀ (n : ℕ) {x y : W} {l : List W}, l.length ≤ n → IsGraphWalk G x l y →
      ∃ l' : List W, (x :: l').Nodup ∧ (∀ v ∈ l', v ∈ l) ∧ IsGraphWalk G x l' y
  | 0, x, y, l, hlen, hwalk => by
    cases l with
    | nil =>
      subst hwalk
      exact ⟨[], by simp, fun _ hv => hv, rfl⟩
    | cons _ _ =>
      simp at hlen
  | n + 1, x, y, l, hlen, hwalk => by
    classical
    by_cases hxl : x ∈ l
    · rcases List.mem_iff_append.mp hxl with ⟨l₁, l₂, rfl⟩
      have hsp := isGraphWalk_split hwalk
      have hlen2 : l₂.length ≤ n := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      rcases exists_nodup_walk_aux G n hlen2 hsp.2 with ⟨l', hnd, hsub, hw'⟩
      refine ⟨l', hnd, fun v hv => ?_, hw'⟩
      exact List.mem_append_right l₁ (List.mem_cons_of_mem x (hsub v hv))
    · cases l with
      | nil =>
        subst hwalk
        exact ⟨[], by simp, fun _ hv => hv, rfl⟩
      | cons z rest =>
        have hlen_rest : rest.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        rcases exists_nodup_walk_aux G n hlen_rest hwalk.2 with ⟨rest', hnd, hsub, hw'⟩
        have hxz : x ≠ z := fun h => hxl (h ▸ List.mem_cons_self ..)
        have hxrest' : x ∉ rest' := fun hx => hxl (List.mem_cons_of_mem z (hsub x hx))
        refine ⟨z :: rest', List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, ⟨hwalk.1, hw'⟩⟩
        · simp [hxz, hxrest']
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hvr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem z (hsub v hvr)

lemma exists_nodup_walk {W : Type} {G : SimpleGraph W} {x y : W}
    (h : Relation.ReflTransGen G.Adj x y) :
    ∃ l : List W, (x :: l).Nodup ∧ IsGraphWalk G x l y := by
  rcases exists_walk_of_reflTransGen h with ⟨l, hl⟩
  rcases exists_nodup_walk_aux G l.length le_rfl hl with ⟨l', hnd, _, hw'⟩
  exact ⟨l', hnd, hw'⟩

/-- Upper-only walk in `H`: `IsUpperWalk H u l v` means `u :: l` is a walk of upper vertices ending
at `v`. -/
def IsUpperWalk (H : SimpleGraph (U ⊕ U)) : U → List U → U → Prop
  | u, [], v => u = v
  | u, w :: rest, v => H.Adj (.inl u) (.inl w) ∧ IsUpperWalk H w rest v

lemma isUpperWalk_mono {H₁ H₂ : SimpleGraph (U ⊕ U)} (hle : H₁ ≤ H₂) :
    ∀ {l : List U} {u v : U}, IsUpperWalk H₁ u l v → IsUpperWalk H₂ u l v
  | [], _, _, hw => hw
  | _ :: _, _, _, hw => ⟨hle hw.1, isUpperWalk_mono hle hw.2⟩

/-- Extract upper vertices from a `U ⊕ U` list. -/
def upperPart : List (U ⊕ U) → List U
  | [] => []
  | .inl u :: rest => u :: upperPart rest
  | .inr _ :: rest => upperPart rest

lemma mem_inl_of_mem_upperPart {u : U} {l : List (U ⊕ U)} (h : u ∈ upperPart l) :
    Sum.inl u ∈ l := by
  induction l with
  | nil => simp [upperPart] at h
  | cons x rest ih =>
    cases x with
    | inl a =>
      simp only [upperPart, List.mem_cons] at h ⊢
      rcases h with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (ih hr)
    | inr b =>
      simp only [upperPart] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma nodup_upperPart {l : List (U ⊕ U)} (h : l.Nodup) : (upperPart l).Nodup := by
  induction l with
  | nil => simp [upperPart]
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    cases x with
    | inl a =>
      simp only [upperPart, List.nodup_cons]
      exact ⟨fun ha => h.1 (mem_inl_of_mem_upperPart ha), ih h.2⟩
    | inr _ =>
      exact ih h.2

/-- One step of `triComplete` compresses any `Nodup` walk between upper vertices (in a graph with
`NoLowerEdges`) into an upper-only walk `(u :: upperPart l)` in `triComplete H`. -/
lemma isUpperWalk_triComplete_of_nodup_walk {H : SimpleGraph (U ⊕ U)} (hnl : NoLowerEdges H) :
    ∀ (l : List (U ⊕ U)) {u v : U},
      (Sum.inl u :: l).Nodup → IsGraphWalk H (.inl u) l (.inl v) →
      IsUpperWalk (triComplete H) u (upperPart l) v
  | [], u, v, _, hw => by
    simp only [IsGraphWalk, Sum.inl.injEq] at hw
    exact hw
  | .inl w :: rest, u, v, hnd, hw => by
    have hnd' : (Sum.inl w :: rest).Nodup := (List.nodup_cons.mp hnd).2
    exact ⟨Or.inl hw.1, isUpperWalk_triComplete_of_nodup_walk hnl rest hnd' hw.2⟩
  | .inr b :: rest, u, v, hnd, hw => by
    cases rest with
    | nil =>
      simp [IsGraphWalk] at hw
    | cons next tail =>
      cases next with
      | inr b₂ =>
        exact False.elim (hnl b b₂ hw.2.1)
      | inl w =>
        have huw : u ≠ w := by
          intro heq
          subst heq
          have hmem : Sum.inl u ∈ Sum.inr b :: Sum.inl u :: tail :=
            List.mem_cons_of_mem _ (List.mem_cons_self ..)
          exact (List.nodup_cons.mp hnd).1 hmem
        have hadj : (triComplete H).Adj (.inl u) (.inl w) :=
          Or.inr ⟨fun h => huw (Sum.inl.inj h), ⟨.inr b, hw.1, hw.2.1⟩⟩
        have hnd_w : (Sum.inl w :: tail).Nodup :=
          (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
        exact ⟨hadj, isUpperWalk_triComplete_of_nodup_walk hnl tail hnd_w hw.2.2⟩

/-- One step of `triComplete` halves the length of any upper-only walk. -/
lemma upperWalk_halve {H : SimpleGraph (U ⊕ U)} :
    ∀ (m : ℕ) {u v : U} {l : List U},
      l.length ≤ 2 * m → IsUpperWalk H u l v →
      ∃ l' : List U, l'.length ≤ m ∧ IsUpperWalk (triComplete H) u l' v
  | 0, u, v, l, hlen, hw => by
    cases l with
    | nil => exact ⟨[], le_rfl, hw⟩
    | cons _ _ => simp at hlen
  | m + 1, u, v, [], _, hw => ⟨[], Nat.zero_le _, hw⟩
  | m + 1, u, v, [w], _, hw =>
    ⟨[w], Nat.succ_le_succ (Nat.zero_le m), ⟨Or.inl hw.1, hw.2⟩⟩
  | m + 1, u, v, w₁ :: w₂ :: rest, hlen, hw => by
    have hrest : rest.length ≤ 2 * m := by
      simp only [List.length_cons] at hlen
      omega
    rcases upperWalk_halve m hrest hw.2.2 with ⟨l', hl', hw'⟩
    by_cases hu2 : u = w₂
    · subst hu2
      exact ⟨l', Nat.le_succ_of_le hl', hw'⟩
    · have hadj : (triComplete H).Adj (.inl u) (.inl w₂) :=
        Or.inr ⟨fun h => hu2 (Sum.inl.inj h), ⟨.inl w₁, hw.1, hw.2.1⟩⟩
      exact ⟨w₂ :: l', Nat.succ_le_succ hl', ⟨hadj, hw'⟩⟩

lemma upperWalk_iterate_collapse {K : ℕ} {H : Fin K → SimpleGraph (U ⊕ U)}
    (htri : ∀ j : ℕ, (hj : j + 1 < K) → triComplete (H ⟨j, by omega⟩) ≤ H ⟨j + 1, hj⟩) :
    ∀ (k s : ℕ) (hsk : s + k < K) {u v : U} {l : List U},
      l.length ≤ 2 ^ k → IsUpperWalk (H ⟨s, by omega⟩) u l v →
      u = v ∨ (H ⟨s + k, hsk⟩).Adj (.inl u) (.inl v)
  | 0, s, hsk, u, v, l, hlen, hw => by
    cases l with
    | nil => exact Or.inl hw
    | cons w rest =>
      cases rest with
      | nil =>
        rw [hw.2] at hw
        simpa using Or.inr hw.1
      | cons _ _ =>
        simp at hlen
  | k + 1, s, hsk, u, v, l, hlen, hw => by
    have hlen' : l.length ≤ 2 * 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    rcases upperWalk_halve (2 ^ k) hlen' hw with ⟨l', hl', hw'⟩
    have hsub : triComplete (H ⟨s, by omega⟩) ≤ H ⟨s + 1, by omega⟩ := htri s (by omega)
    have hw_next : IsUpperWalk (H ⟨s + 1, by omega⟩) u l' v := isUpperWalk_mono hsub hw'
    have hres := upperWalk_iterate_collapse htri k (s + 1) (by omega) hl' hw_next
    have heq : (⟨s + 1 + k, (by omega : s + 1 + k < K)⟩ : Fin K) = ⟨s + (k + 1), hsk⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [heq] using hres

/-! ## Component-Minimum Potential and Chain Length Bound -/

section FiniteChain

variable [Fintype U]

private noncomputable def auxRank (e : U ≃ Fin (Fintype.card U)) : U ⊕ U → ℕ
  | .inl u => (e u).1
  | .inr u => Fintype.card U + (e u).1

private lemma auxRank_injective (e : U ≃ Fin (Fintype.card U)) :
    Function.Injective (auxRank e) := by
  intro x y h
  cases x with
  | inl u₁ =>
    cases y with
    | inl u₂ =>
      simp only [auxRank] at h
      exact congrArg Sum.inl (e.injective (Fin.ext h))
    | inr u₂ =>
      simp only [auxRank] at h
      have hlt : (e u₁).1 < Fintype.card U := (e u₁).2
      omega
  | inr u₁ =>
    cases y with
    | inl u₂ =>
      simp only [auxRank] at h
      have hlt : (e u₂).1 < Fintype.card U := (e u₂).2
      omega
    | inr u₂ =>
      simp only [auxRank] at h
      exact congrArg Sum.inr (e.injective (Fin.ext (by omega)))

private noncomputable def compMins (e : U ≃ Fin (Fintype.card U))
    (H : SimpleGraph (U ⊕ U)) : Finset (U ⊕ U) := by
  classical
  exact Finset.univ.filter (fun v => ∀ w, Relation.ReflTransGen H.Adj v w → auxRank e v ≤ auxRank e w)

private lemma mem_compMins_iff (e : U ≃ Fin (Fintype.card U))
    (H : SimpleGraph (U ⊕ U)) (v : U ⊕ U) :
    v ∈ compMins e H ↔ ∀ w, Relation.ReflTransGen H.Adj v w → auxRank e v ≤ auxRank e w := by
  classical
  simp [compMins]

private lemma compMins_subset_of_le (e : U ≃ Fin (Fintype.card U))
    {H₁ H₂ : SimpleGraph (U ⊕ U)} (hle : H₁ ≤ H₂) :
    compMins e H₂ ⊆ compMins e H₁ := by
  intro v hv
  rw [mem_compMins_iff] at hv ⊢
  intro w hw
  exact hv w (reflTransGen_mono_graph hle hw)

private lemma exists_compMin_reachable (e : U ≃ Fin (Fintype.card U))
    (H : SimpleGraph (U ⊕ U)) (x : U ⊕ U) :
    ∃ v ∈ compMins e H, Relation.ReflTransGen H.Adj x v := by
  classical
  let S : Finset (U ⊕ U) := Finset.univ.filter (Relation.ReflTransGen H.Adj x)
  have hS : S.Nonempty := ⟨x, by simp [S, Relation.ReflTransGen.refl]⟩
  rcases Finset.exists_min_image S (auxRank e) hS with ⟨v, hvS, hvmin⟩
  have hxv : Relation.ReflTransGen H.Adj x v := (Finset.mem_filter.mp hvS).2
  refine ⟨v, (mem_compMins_iff e H v).mpr ?_, hxv⟩
  intro w hvw
  exact hvmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Relation.ReflTransGen.trans hxv hvw⟩)

private lemma same_reachable_of_compMins_card_eq (e : U ≃ Fin (Fintype.card U))
    {H₁ H₂ : SimpleGraph (U ⊕ U)} (hle : H₁ ≤ H₂)
    (hcard : (compMins e H₂).card = (compMins e H₁).card) :
    ∀ x y : U ⊕ U, Relation.ReflTransGen H₂.Adj x y → Relation.ReflTransGen H₁.Adj x y := by
  classical
  have heq : compMins e H₂ = compMins e H₁ :=
    Finset.eq_of_subset_of_card_le (compMins_subset_of_le e hle) (by omega)
  intro x y hxy
  rcases exists_compMin_reachable e H₁ x with ⟨vx, hvx, hxvx⟩
  rcases exists_compMin_reachable e H₁ y with ⟨vy, hvy, hyvy⟩
  have hvx2 : vx ∈ compMins e H₂ := heq.symm ▸ hvx
  have hvy2 : vy ∈ compMins e H₂ := heq.symm ▸ hvy
  have hvx_x : Relation.ReflTransGen H₂.Adj vx x :=
    reflTransGen_mono_graph hle (reflTransGen_symm hxvx)
  have hy_vy : Relation.ReflTransGen H₂.Adj y vy :=
    reflTransGen_mono_graph hle hyvy
  have hvx_vy : Relation.ReflTransGen H₂.Adj vx vy :=
    Relation.ReflTransGen.trans hvx_x (Relation.ReflTransGen.trans hxy hy_vy)
  have hvy_vx : Relation.ReflTransGen H₂.Adj vy vx := reflTransGen_symm hvx_vy
  have h1 : auxRank e vx ≤ auxRank e vy := ((mem_compMins_iff e H₂ vx).mp hvx2) vy hvx_vy
  have h2 : auxRank e vy ≤ auxRank e vx := ((mem_compMins_iff e H₂ vy).mp hvy2) vx hvy_vx
  have hvxy : vx = vy := auxRank_injective e (by omega)
  subst hvxy
  exact Relation.ReflTransGen.trans hxvx (reflTransGen_symm hyvy)

private lemma upper_adj_after_clog_steps {K : ℕ} {H : Fin K → SimpleGraph (U ⊕ U)}
    (hnl : ∀ i : Fin K, NoLowerEdges (H i))
    (htri : ∀ j : ℕ, (hj : j + 1 < K) → triComplete (H ⟨j, by omega⟩) ≤ H ⟨j + 1, hj⟩)
    {j : ℕ} (hjk : j + 1 + Nat.clog 2 (Fintype.card U) < K) {u₁ u₂ : U} (hne : u₁ ≠ u₂)
    (hreach : Relation.ReflTransGen (H ⟨j, by omega⟩).Adj (.inl u₁) (.inl u₂)) :
    (H ⟨j + 1 + Nat.clog 2 (Fintype.card U), hjk⟩).Adj (.inl u₁) (.inl u₂) := by
  rcases exists_nodup_walk hreach with ⟨l, hnd, hwalk⟩
  have hup_tri : IsUpperWalk (triComplete (H ⟨j, by omega⟩)) u₁ (upperPart l) u₂ :=
    isUpperWalk_triComplete_of_nodup_walk (hnl ⟨j, by omega⟩) l hnd hwalk
  have hsub1 : triComplete (H ⟨j, by omega⟩) ≤ H ⟨j + 1, by omega⟩ := htri j (by omega)
  have hup1 : IsUpperWalk (H ⟨j + 1, by omega⟩) u₁ (upperPart l) u₂ :=
    isUpperWalk_mono hsub1 hup_tri
  have hnd_up : (u₁ :: upperPart l).Nodup := by
    have := nodup_upperPart hnd
    simpa [upperPart] using this
  have hcard_le : (u₁ :: upperPart l).length ≤ Fintype.card U := hnd_up.length_le_card
  have hlen_le : (upperPart l).length ≤ 2 ^ Nat.clog 2 (Fintype.card U) := by
    have hpow : Fintype.card U ≤ 2 ^ Nat.clog 2 (Fintype.card U) :=
      Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card U)
    simp only [List.length_cons] at hcard_le
    omega
  rcases upperWalk_iterate_collapse htri (Nat.clog 2 (Fintype.card U)) (j + 1) hjk hlen_le hup1
    with rfl | hadj
  · exact False.elim (hne rfl)
  · exact hadj

/-- Every block of `Nat.clog 2 |U| + 3` strictly increasing triangle-closed auxiliary graphs must
strictly decrease the number of connected components. -/
private lemma compMins_strict_drop (e : U ≃ Fin (Fintype.card U))
    {K : ℕ} {H : Fin K → SimpleGraph (U ⊕ U)}
    (hnl : ∀ i : Fin K, NoLowerEdges (H i))
    (hstrict : ∀ j : ℕ, (hj : j + 1 < K) → H ⟨j, by omega⟩ < H ⟨j + 1, hj⟩)
    (htri : ∀ j : ℕ, (hj : j + 1 < K) → triComplete (H ⟨j, by omega⟩) ≤ H ⟨j + 1, hj⟩)
    {j : ℕ} (hjd : j + (Nat.clog 2 (Fintype.card U) + 3) < K) :
    (compMins e (H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩)).card <
      (compMins e (H ⟨j, by omega⟩)).card := by
  have hmono : ∀ a b : ℕ, (hb : b < K) → (hab : a ≤ b) → H ⟨a, by omega⟩ ≤ H ⟨b, hb⟩ := by
    intro a b
    induction b with
    | zero =>
      intro hb hab
      have ha : a = 0 := by omega
      subst ha
      exact le_rfl
    | succ b ih =>
      intro hb hab
      by_cases hab' : a ≤ b
      · exact le_trans (ih (by omega) hab') (le_of_lt (hstrict b hb))
      · have ha : a = b + 1 := by omega
        subst ha
        exact le_rfl
  have hle_jd : H ⟨j, by omega⟩ ≤ H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩ :=
    hmono j (j + (Nat.clog 2 (Fintype.card U) + 3)) hjd (by omega)
  have hcard_le :
      (compMins e (H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩)).card ≤
        (compMins e (H ⟨j, by omega⟩)).card :=
    Finset.card_le_card (compMins_subset_of_le e hle_jd)
  by_contra hnotlt
  have hcard_eq :
      (compMins e (H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩)).card =
        (compMins e (H ⟨j, by omega⟩)).card := by
    omega
  have hsame := same_reachable_of_compMins_card_eq e hle_jd hcard_eq
  let k := Nat.clog 2 (Fintype.card U)
  have hlt_last : H ⟨j + k + 2, by omega⟩ < H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩ := by
    have hst := hstrict (j + k + 2) (by dsimp [k]; omega)
    have heq_fin :
        (⟨j + k + 2 + 1, (by dsimp [k]; omega : j + k + 2 + 1 < K)⟩ : Fin K) =
          ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩ :=
      Fin.ext (by dsimp [k]; omega)
    simpa [heq_fin] using hst
  have hex_edge : ∃ x y : U ⊕ U,
      (H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩).Adj x y ∧
        ¬ (H ⟨j + k + 2, by omega⟩).Adj x y := by
    by_contra hall
    exact not_le_of_gt hlt_last (fun x y hxy => Classical.not_not.mp fun hnot => hall ⟨x, y, hxy, hnot⟩)
  rcases hex_edge with ⟨x, y, hadj_new, hnot_prev⟩
  have hreach_j : Relation.ReflTransGen (H ⟨j, by omega⟩).Adj x y :=
    hsame x y (Relation.ReflTransGen.single hadj_new)
  have hcontrad : (H ⟨j + k + 2, by omega⟩).Adj x y := by
    cases x with
    | inl u₁ =>
      cases y with
      | inl u₂ =>
        have hne : u₁ ≠ u₂ := fun h =>
          (H ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩).loopless.irrefl (.inl u₁) (h ▸ hadj_new)
        have hadj_k := upper_adj_after_clog_steps hnl htri (j := j) (by omega) hne hreach_j
        exact hmono (j + 1 + k) (j + k + 2) (by dsimp [k]; omega) (by dsimp [k]; omega) hadj_k
      | inr v₂ =>
        rcases Relation.ReflTransGen.cases_tail hreach_j with heq | ⟨z, hxz, hzy⟩
        · cases heq
        · cases z with
          | inr b => exact False.elim (hnl ⟨j, by omega⟩ b v₂ hzy)
          | inl w =>
            by_cases huw : u₁ = w
            · subst huw
              exact hmono j (j + k + 2) (by dsimp [k]; omega) (by omega) hzy
            · have hadj_k : (H ⟨j + 1 + k, by dsimp [k]; omega⟩).Adj (.inl u₁) (.inl w) :=
                upper_adj_after_clog_steps hnl htri (j := j) (by omega) huw hxz
              have hwy_k : (H ⟨j + 1 + k, by dsimp [k]; omega⟩).Adj (.inl w) (.inr v₂) :=
                hmono j (j + 1 + k) (by dsimp [k]; omega) (by omega) hzy
              have htri_step :
                  (triComplete (H ⟨j + 1 + k, by dsimp [k]; omega⟩)).Adj (.inl u₁) (.inr v₂) :=
                Or.inr ⟨by simp, ⟨w, hadj_k, hwy_k⟩⟩
              have hsub_last := htri (j + 1 + k) (by dsimp [k]; omega)
              have heq_idx :
                  (⟨j + 1 + k + 1, (by dsimp [k]; omega : j + 1 + k + 1 < K)⟩ : Fin K) =
                    ⟨j + k + 2, by dsimp [k]; omega⟩ :=
                Fin.ext (by dsimp [k]; omega)
              exact heq_idx ▸ (hsub_last htri_step)
    | inr v₁ =>
      cases y with
      | inr v₂ =>
        exact False.elim (hnl ⟨j + (Nat.clog 2 (Fintype.card U) + 3), hjd⟩ v₁ v₂ hadj_new)
      | inl u₂ =>
        have hreach_symm := reflTransGen_symm hreach_j
        rcases Relation.ReflTransGen.cases_tail hreach_symm with heq | ⟨z, hxz, hzy⟩
        · cases heq
        · cases z with
          | inr b => exact False.elim (hnl ⟨j, by omega⟩ b v₁ hzy)
          | inl w =>
            by_cases huw : u₂ = w
            · subst huw
              exact SimpleGraph.adj_symm (H ⟨j + k + 2, by dsimp [k]; omega⟩)
                (hmono j (j + k + 2) (by dsimp [k]; omega) (by omega) hzy)
            · have hadj_k : (H ⟨j + 1 + k, by dsimp [k]; omega⟩).Adj (.inl u₂) (.inl w) :=
                upper_adj_after_clog_steps hnl htri (j := j) (by omega) huw hxz
              have hwy_k : (H ⟨j + 1 + k, by dsimp [k]; omega⟩).Adj (.inl w) (.inr v₁) :=
                hmono j (j + 1 + k) (by dsimp [k]; omega) (by omega) hzy
              have htri_step :
                  (triComplete (H ⟨j + 1 + k, by dsimp [k]; omega⟩)).Adj (.inl u₂) (.inr v₁) :=
                Or.inr ⟨by simp, ⟨w, hadj_k, hwy_k⟩⟩
              have hsub_last := htri (j + 1 + k) (by dsimp [k]; omega)
              have heq_idx :
                  (⟨j + 1 + k + 1, (by dsimp [k]; omega : j + 1 + k + 1 < K)⟩ : Fin K) =
                    ⟨j + k + 2, by dsimp [k]; omega⟩ :=
                Fin.ext (by dsimp [k]; omega)
              exact SimpleGraph.adj_symm (H ⟨j + k + 2, by dsimp [k]; omega⟩)
                (heq_idx ▸ (hsub_last htri_step))
  exact hnot_prev hcontrad

/-- **Auxiliary Triangle-Completion Chain Bound**:
Any strictly increasing chain `H 0 < H 1 < ... < H (K - 1)` of simple graphs on `U ⊕ U` (for
nonempty finite `U`) with `NoLowerEdges` and `triComplete (H j) ≤ H (j + 1)` has length
`K ≤ 2 * |U| * (Nat.clog 2 |U| + 3)`. -/
theorem aux_triangle_chain_bound [Nonempty U] {K : ℕ} (H : Fin K → SimpleGraph (U ⊕ U))
    (hnl : ∀ i : Fin K, NoLowerEdges (H i))
    (hstrict : ∀ j : ℕ, (hj : j + 1 < K) → H ⟨j, by omega⟩ < H ⟨j + 1, hj⟩)
    (htri : ∀ j : ℕ, (hj : j + 1 < K) → triComplete (H ⟨j, by omega⟩) ≤ H ⟨j + 1, hj⟩) :
    K ≤ 2 * Fintype.card U * (Nat.clog 2 (Fintype.card U) + 3) := by
  by_cases hK : K = 0
  · omega
  · classical
    have e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
    let d := Nat.clog 2 (Fintype.card U) + 3
    have hstep : ∀ q : ℕ, (hq : q * d < K) →
        (compMins e (H ⟨q * d, hq⟩)).card + q ≤ (compMins e (H ⟨0, by omega⟩)).card := by
      intro q
      induction q with
      | zero =>
        intro _
        simp
      | succ q ih =>
        intro hq
        have hmul : q * d + d = (q + 1) * d := (Nat.add_one_mul q d).symm
        have hqd_lt : q * d < K := by omega
        have hprev := ih hqd_lt
        have hdrop_lt : q * d + (Nat.clog 2 (Fintype.card U) + 3) < K := by
          change q * d + d < K
          omega
        have hdrop := compMins_strict_drop e hnl hstrict htri (j := q * d) hdrop_lt
        have heq_idx :
            (⟨q * d + (Nat.clog 2 (Fintype.card U) + 3), hdrop_lt⟩ : Fin K) =
              ⟨(q + 1) * d, hq⟩ :=
          Fin.ext hmul
        rw [heq_idx] at hdrop
        omega
    let qMax := (K - 1) / d
    have hqMax_lt : qMax * d < K := by
      dsimp [qMax]
      have hle : (K - 1) / d * d ≤ K - 1 := Nat.div_mul_le_self (K - 1) d
      omega
    have hbound := hstep qMax hqMax_lt
    have hmin_pos : 1 ≤ (compMins e (H ⟨qMax * d, hqMax_lt⟩)).card := by
      rcases ‹Nonempty U› with ⟨u₀⟩
      rcases exists_compMin_reachable e (H ⟨qMax * d, hqMax_lt⟩) (.inl u₀) with ⟨v, hv, _⟩
      exact Finset.card_pos.mpr ⟨v, hv⟩
    have hmax_le : (compMins e (H ⟨0, by omega⟩)).card ≤ 2 * Fintype.card U := by
      calc (compMins e (H ⟨0, by omega⟩)).card
        _ ≤ Fintype.card (U ⊕ U) := Finset.card_le_univ _
        _ = 2 * Fintype.card U := by simp [Fintype.card_sum]; omega
    have hq_le : qMax + 1 ≤ 2 * Fintype.card U := by omega
    have hK_le : K ≤ (qMax + 1) * d := by
      dsimp [qMax]
      have hd_pos : 0 < d := by dsimp [d]; omega
      have hlt : K - 1 < ((K - 1) / d + 1) * d := by
        rw [Nat.add_one_mul, mul_comm ((K - 1) / d) d]
        exact Nat.lt_mul_div_succ (K - 1) hd_pos
      omega
    exact le_trans hK_le (Nat.mul_le_mul_right d hq_le)

end FiniteChain
end AuxTriangle
end TruthMines.Results.CountFreeWeisfeilerLeman
