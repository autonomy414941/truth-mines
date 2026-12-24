module

public import TruthMines.Results.Green52AffineConverse.FiniteProb

/-!
# Cube Directed-Edge Bound, Popular-Difference Span Dimension, and Coset-Translated Sampling

Proves the elementary `ℕ` directed-edge bound `cubeDirectedEdges P ≤ 2 * r * P.card` for any
`P ⊆ 𝔽₂^n` with `|P| ≤ 2^r`, deduces `finrank(span(Pop_M(P))) * M ≤ 2 * r * |P|` by slicing `P`
into `H`-cosets, and constructs via `1 / N_inv` independent vertex sampling a zero-padded spanning tuple of length `K_dim` from `{0} ∪ (P + P)` (extending a basis of
`span(Pop_M(P))` of dimension `k ≤ K_dim`) together with `S_max` translated points in `H` whose pairwise
differences cover all `M`-popular differences of `P`.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.Green52AffineConverse

/-- Number of directed hypercube edges `(x, x + e_i)` with both endpoints in `P ⊆ 𝔽₂^n`. -/
def cubeDirectedEdges {n : ℕ} (P : Finset (BinaryCube n)) : ℕ :=
  ∑ i : Fin n, (P.filter (fun x => x + Pi.single i (1 : ZMod 2) ∈ P)).card

private def bcCons {n : ℕ} (b : ZMod 2) (y : BinaryCube n) : BinaryCube (n + 1) :=
  @Fin.cons n (fun _ => ZMod 2) b y

private def consEmb {n : ℕ} (b : ZMod 2) : BinaryCube n ↪ BinaryCube (n + 1) :=
  ⟨bcCons b, fun u v h => funext fun j => by
    have hj := congrFun h j.succ
    simpa [bcCons] using hj⟩

private lemma zmod2_bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma bcCons_tail_self {n : ℕ} (x : BinaryCube (n + 1)) :
    bcCons (x 0) (Fin.tail x) = x :=
  Fin.cons_self_tail x

private lemma card_eq_slice_add_slice {n : ℕ} (P : Finset (BinaryCube (n + 1))) :
    let P₀ := Finset.univ.filter (fun y : BinaryCube n => bcCons 0 y ∈ P)
    let P₁ := Finset.univ.filter (fun y : BinaryCube n => bcCons 1 y ∈ P)
    P.card = P₀.card + P₁.card := by
  intro P₀ P₁
  have hdisj : Disjoint (P₀.map (consEmb 0)) (P₁.map (consEmb 1)) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rcases Finset.mem_map.mp hx0 with ⟨y0, _, rfl⟩
    rcases Finset.mem_map.mp hx1 with ⟨y1, _, heq⟩
    have hbc : bcCons 1 y1 = bcCons 0 y0 := heq
    have h0 : (1 : ZMod 2) = 0 := congrFun hbc 0
    exact absurd h0 (by decide)
  have hunion : P₀.map (consEmb 0) ∪ P₁.map (consEmb 1) = P := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact (Finset.mem_filter.mp hy).2
      · exact (Finset.mem_filter.mp hy).2
    · intro hx
      rcases zmod2_bit_cases (x 0) with h0 | h1
      · left
        refine ⟨Fin.tail x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hself := bcCons_tail_self x
          rw [h0] at hself
          rwa [hself]
        · change bcCons 0 (Fin.tail x) = x
          rw [← h0]
          exact bcCons_tail_self x
      · right
        refine ⟨Fin.tail x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hself := bcCons_tail_self x
          rw [h1] at hself
          rwa [hself]
        · change bcCons 1 (Fin.tail x) = x
          rw [← h1]
          exact bcCons_tail_self x
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma bcCons_add_single_zero {n : ℕ} (b : ZMod 2) (y : BinaryCube n) :
    bcCons b y + (Pi.single (0 : Fin (n + 1)) (1 : ZMod 2) : BinaryCube (n + 1)) =
      bcCons (b + 1) y := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [bcCons]
  · intro j; simp [bcCons]

private lemma bcCons_add_single_succ {n : ℕ} (b : ZMod 2) (y : BinaryCube n) (j : Fin n) :
    bcCons b y + (Pi.single j.succ (1 : ZMod 2) : BinaryCube (n + 1)) =
      bcCons b (y + (Pi.single j (1 : ZMod 2) : BinaryCube n)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [bcCons]
  · intro k
    by_cases hkj : k = j
    · subst hkj; simp [bcCons]
    · have hk : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
      simp [bcCons, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hk]

/-- Elementary integer directed-edge inequality on the binary hypercube: every subset `P ⊆ 𝔽₂^n`
with `|P| ≤ 2^r` induces at most `2 * r * |P|` directed edges. -/
theorem cubeDirectedEdges_le : ∀ {n r : ℕ} (P : Finset (BinaryCube n)),
    P.card ≤ 2 ^ r → cubeDirectedEdges P ≤ 2 * r * P.card
  | 0, r, P, _ => by
      simp [cubeDirectedEdges]
  | n + 1, r, P, hP => by
      let P₀ : Finset (BinaryCube n) := Finset.univ.filter (fun y => bcCons 0 y ∈ P)
      let P₁ : Finset (BinaryCube n) := Finset.univ.filter (fun y => bcCons 1 y ∈ P)
      have hcard : P.card = P₀.card + P₁.card := card_eq_slice_add_slice P
      have hhead :
          (P.filter (fun x => x + Pi.single (0 : Fin (n + 1)) (1 : ZMod 2) ∈ P)).card =
            2 * (P₀ ∩ P₁).card := by
        let F := P.filter (fun x => x + Pi.single (0 : Fin (n + 1)) (1 : ZMod 2) ∈ P)
        have hF_card := card_eq_slice_add_slice F
        dsimp only at hF_card
        have hF0 : Finset.univ.filter (fun y : BinaryCube n => bcCons 0 y ∈ F) = P₀ ∩ P₁ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, F, P₀, P₁,
            bcCons_add_single_zero, zero_add]
        have hF1 : Finset.univ.filter (fun y : BinaryCube n => bcCons 1 y ∈ F) = P₀ ∩ P₁ := by
          ext y
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, F, P₀, P₁,
            bcCons_add_single_zero, h11]
          exact and_comm
        rw [hF0, hF1] at hF_card
        change F.card = 2 * (P₀ ∩ P₁).card
        omega
      have hsucc : ∀ j : Fin n,
          (P.filter (fun x => x + Pi.single j.succ (1 : ZMod 2) ∈ P)).card =
            (P₀.filter (fun y => y + Pi.single j (1 : ZMod 2) ∈ P₀)).card +
            (P₁.filter (fun y => y + Pi.single j (1 : ZMod 2) ∈ P₁)).card := by
        intro j
        let Fj := P.filter (fun x => x + Pi.single j.succ (1 : ZMod 2) ∈ P)
        have hFj_card := card_eq_slice_add_slice Fj
        dsimp only at hFj_card
        have hFj0 : Finset.univ.filter (fun y : BinaryCube n => bcCons 0 y ∈ Fj) =
            P₀.filter (fun y => y + Pi.single j (1 : ZMod 2) ∈ P₀) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fj, P₀, bcCons_add_single_succ]
        have hFj1 : Finset.univ.filter (fun y : BinaryCube n => bcCons 1 y ∈ Fj) =
            P₁.filter (fun y => y + Pi.single j (1 : ZMod 2) ∈ P₁) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fj, P₁, bcCons_add_single_succ]
        rwa [hFj0, hFj1] at hFj_card
      have hdecomp :
          cubeDirectedEdges P =
            2 * (P₀ ∩ P₁).card + cubeDirectedEdges P₀ + cubeDirectedEdges P₁ := by
        unfold cubeDirectedEdges
        rw [Fin.sum_univ_succ, hhead]
        simp_rw [hsucc, Finset.sum_add_distrib]
        omega
      rw [hdecomp, hcard]
      cases r with
      | zero =>
          have hsum1 : P₀.card + P₁.card ≤ 1 := by simpa [hcard] using hP
          have he0 : cubeDirectedEdges P₀ ≤ 0 := by
            simpa using cubeDirectedEdges_le P₀ (r := 0) (by omega)
          have he1 : cubeDirectedEdges P₁ ≤ 0 := by
            simpa using cubeDirectedEdges_le P₁ (r := 0) (by omega)
          have hint : (P₀ ∩ P₁).card = 0 := by
            have h0 : (P₀ ∩ P₁).card ≤ P₀.card := Finset.card_le_card Finset.inter_subset_left
            have h1 : (P₀ ∩ P₁).card ≤ P₁.card := Finset.card_le_card Finset.inter_subset_right
            omega
          omega
      | succ r' =>
          have hsum_le : P₀.card + P₁.card ≤ 2 ^ (r' + 1) := by rwa [← hcard]
          have hsum_pow : P₀.card + P₁.card ≤ 2 * 2 ^ r' := by
            simpa [pow_succ'] using hsum_le
          rcases le_total P₀.card P₁.card with h01 | h10
          · have hP0 : P₀.card ≤ 2 ^ r' := by omega
            have hP1 : P₁.card ≤ 2 ^ (r' + 1) := by omega
            have he0 := cubeDirectedEdges_le P₀ hP0
            have he1 := cubeDirectedEdges_le P₁ hP1
            have hint : (P₀ ∩ P₁).card ≤ P₀.card :=
              Finset.card_le_card Finset.inter_subset_left
            nlinarith
          · have hP1 : P₁.card ≤ 2 ^ r' := by omega
            have hP0 : P₀.card ≤ 2 ^ (r' + 1) := by omega
            have he0 := cubeDirectedEdges_le P₀ hP0
            have he1 := cubeDirectedEdges_le P₁ hP1
            have hint : (P₀ ∩ P₁).card ≤ P₁.card :=
              Finset.card_le_card Finset.inter_subset_right
            nlinarith

private lemma sum_card_filter_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S : Finset α} {T : Finset β} (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    ∑ b ∈ T, (S.filter (fun x => f x = b)).card = S.card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hxS, _⟩; exact hxS
    · intro hxS; exact ⟨f x, hf x hxS, hxS, rfl⟩
  · intro b₁ _ b₂ _ hne
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)

private lemma coset_directedEdges_le_of_inj {n k r : ℕ}
    (P Fq : Finset (BinaryCube n)) (hFq_le : Fq.card ≤ 2 ^ r)
    (C : Set (BinaryCube n)) (hFq_sub : ∀ x ∈ Fq, x ∈ C)
    (hFq_mem : ∀ x, x ∈ P → x ∈ C → x ∈ Fq)
    (v : Fin k → BinaryCube n) (hC_step : ∀ (j : Fin k) {x : BinaryCube n}, x ∈ C → x + v j ∈ C)
    (φ : {x : BinaryCube n // x ∈ C} → BinaryCube k) (hφ_inj : Function.Injective φ)
    (hφ_step : ∀ (j : Fin k) {x : BinaryCube n} (hx : x ∈ C),
      φ ⟨x + v j, hC_step j hx⟩ = φ ⟨x, hx⟩ + Pi.single j (1 : ZMod 2)) :
    (∑ j : Fin k, (Fq.filter (fun x => x + v j ∈ P)).card) ≤ 2 * r * Fq.card := by
  let ψEmb : {x // x ∈ Fq} ↪ BinaryCube k :=
    ⟨fun x => φ ⟨x.1, hFq_sub x.1 x.2⟩,
      fun a b h => Subtype.ext (congrArg (fun p : {x : BinaryCube n // x ∈ C} => p.1) (hφ_inj h))⟩
  let Pq : Finset (BinaryCube k) := Fq.attach.map ψEmb
  have hPq_card : Pq.card = Fq.card := by
    dsimp [Pq]
    rw [Finset.card_map, Finset.card_attach]
  have hPq_le : Pq.card ≤ 2 ^ r := by
    rw [hPq_card]
    exact hFq_le
  refine le_trans ?_ ((cubeDirectedEdges_le Pq hPq_le).trans_eq (by rw [hPq_card]))
  unfold cubeDirectedEdges
  apply Finset.sum_le_sum
  intro j _
  let Ej := Fq.filter (fun x => x + v j ∈ P)
  let edgeEmb : {z // z ∈ Ej} ↪ BinaryCube k :=
    ⟨fun x => φ ⟨x.1, hFq_sub x.1 (Finset.mem_filter.mp x.2).1⟩,
      fun a b h => Subtype.ext (congrArg (fun p : {x : BinaryCube n // x ∈ C} => p.1) (hφ_inj h))⟩
  have hEj : Ej.card = (Ej.attach.map edgeEmb).card := by
    rw [Finset.card_map, Finset.card_attach]
  change Ej.card ≤ _
  rw [hEj]
  apply Finset.card_le_card
  intro y hy
  rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩
  rcases Finset.mem_filter.mp x.2 with ⟨hxFq, hxvP⟩
  have hxC : x.1 ∈ C := hFq_sub x.1 hxFq
  have hxvFq : x.1 + v j ∈ Fq := hFq_mem (x.1 + v j) hxvP (hC_step j hxC)
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨⟨x.1, hxFq⟩, Finset.mem_attach _ _, rfl⟩
  · change φ ⟨x.1, hxC⟩ + Pi.single j (1 : ZMod 2) ∈ Pq
    rw [← hφ_step j hxC]
    exact Finset.mem_map.mpr ⟨⟨x.1 + v j, hxvFq⟩, Finset.mem_attach _ _, rfl⟩

/-- Nonzero differences `g ∈ 𝔽₂^n` occurring at least `M` times inside `P` (`|{x ∈ P : x + g ∈ P}| ≥ M`). -/
def popularDiffs {n : ℕ} (P : Finset (BinaryCube n)) (M : ℕ) : Set (BinaryCube n) :=
  {g : BinaryCube n | g ≠ 0 ∧ M ≤ (P.filter (fun x => x + g ∈ P)).card}

/-- Coset-slicing bound on the span dimension of all `M`-popular differences of `P`:
if `|P| ≤ 2^r`, then `finrank(span(Pop_M(P))) * M ≤ 2 * r * |P|`. -/
theorem popularSpan_finrank_mul_le {n r M : ℕ} (P : Finset (BinaryCube n))
    (hP : P.card ≤ 2 ^ r) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (popularDiffs P M)) * M ≤
      2 * r * P.card := by
  classical
  set Pop := popularDiffs P M
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) (Subtype.val : Pop → BinaryCube n)
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hrange : Set.range (Subtype.val : Pop → BinaryCube n) = Pop := Subtype.range_coe
  let H : Submodule (ZMod 2) (BinaryCube n) :=
    Submodule.span (ZMod 2) (Set.range ((Subtype.val : Pop → BinaryCube n) ∘ a))
  have hH_eq : H = Submodule.span (ZMod 2) Pop := by
    dsimp [H]; rw [hspan, hrange]
  let Bκ : Module.Basis κ (ZMod 2) H := Module.Basis.span hli
  let k := Fintype.card κ
  have hfinrank_H : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) Pop) = k := by
    rw [← hH_eq, Module.finrank_eq_card_basis Bκ]
  rw [hfinrank_H]
  let eFin : κ ≃ Fin k := Fintype.equivFin κ
  let BH : Module.Basis (Fin k) (ZMod 2) H := Bκ.reindex eFin
  have hv_mem : ∀ j : Fin k, (BH j : BinaryCube n) ∈ Pop := by
    intro j
    have h1 : BH j = Bκ (eFin.symm j) := Module.Basis.reindex_apply Bκ eFin j
    have h2 : (Bκ (eFin.symm j) : BinaryCube n) = (a (eFin.symm j)).1 :=
      congrArg Subtype.val (Module.Basis.span_apply hli (eFin.symm j))
    have h3 : (BH j : BinaryCube n) = (a (eFin.symm j)).1 := (congrArg Subtype.val h1).trans h2
    rw [h3]
    exact (a (eFin.symm j)).2
  let Qs : Finset (BinaryCube n ⧸ H) := P.image H.mkQ
  have hP_part : ∑ q ∈ Qs, (P.filter (fun x => H.mkQ x = q)).card = P.card :=
    sum_card_filter_eq H.mkQ (fun x hx => Finset.mem_image_of_mem H.mkQ hx)
  have hcoset_bound : ∀ q ∈ Qs,
      (∑ j : Fin k,
        ((P.filter (fun x => H.mkQ x = q)).filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card) ≤
        2 * r * (P.filter (fun x => H.mkQ x = q)).card := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨rep, _, hrep⟩
    let C : Set (BinaryCube n) := {x | H.mkQ x = q}
    have hmemH : ∀ {x : BinaryCube n}, x ∈ C → x - rep ∈ H := by
      intro x hx
      have h0 : H.mkQ (x - rep) = 0 := by rw [map_sub, hx, hrep, sub_self]
      have hker : x - rep ∈ LinearMap.ker H.mkQ := LinearMap.mem_ker.mpr h0
      exact (SetLike.ext_iff.mp (Submodule.ker_mkQ H) _).mp hker
    have hC_step : ∀ (j : Fin k) {x : BinaryCube n}, x ∈ C → x + (BH j : BinaryCube n) ∈ C := by
      intro j x hx
      change H.mkQ (x + (BH j : BinaryCube n)) = q
      have hv0 : H.mkQ (BH j : BinaryCube n) = 0 :=
        (Submodule.Quotient.mk_eq_zero H).mpr (BH j).2
      rw [map_add, hx, hv0, add_zero]
    let φ : {x : BinaryCube n // x ∈ C} → BinaryCube k :=
      fun x i => BH.repr ⟨x.1 - rep, hmemH x.2⟩ i
    have hφ_inj : Function.Injective φ := by
      rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ heq
      have hrep_eq : BH.repr ⟨x₁ - rep, hmemH h₁⟩ = BH.repr ⟨x₂ - rep, hmemH h₂⟩ :=
        Finsupp.ext (congrFun heq)
      have hsub := BH.repr.injective hrep_eq
      exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hsub))
    have hφ_step : ∀ (j : Fin k) {x : BinaryCube n} (hx : x ∈ C),
        φ ⟨x + (BH j : BinaryCube n), hC_step j hx⟩ = φ ⟨x, hx⟩ + Pi.single j (1 : ZMod 2) := by
      intro j x hx
      have hsub_eq : (⟨(x + (BH j : BinaryCube n)) - rep, hmemH (hC_step j hx)⟩ : H) =
          ⟨x - rep, hmemH hx⟩ + BH j := by
        apply Subtype.ext
        simp only [Submodule.coe_add]
        abel_nf
      ext i
      dsimp [φ]
      rw [hsub_eq, map_add, Module.Basis.repr_self]
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    exact coset_directedEdges_le_of_inj P (P.filter (fun x => H.mkQ x = q))
      ((Finset.card_filter_le P _).trans hP) C
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hxP hxC => Finset.mem_filter.mpr ⟨hxP, hxC⟩)
      (fun j => (BH j : BinaryCube n)) hC_step φ hφ_inj hφ_step
  have hsum_edges :
      k * M ≤ ∑ j : Fin k, (P.filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card := by
    calc k * M = ∑ _j : Fin k, M := by simp
      _ ≤ ∑ j : Fin k, (P.filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card :=
          Finset.sum_le_sum fun j _ => (hv_mem j).2
  refine hsum_edges.trans ?_
  have hfiber_j : ∀ j : Fin k,
      (P.filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card =
        ∑ q ∈ Qs,
          ((P.filter (fun x => H.mkQ x = q)).filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card := by
    intro j
    let E := P.filter (fun x => x + (BH j : BinaryCube n) ∈ P)
    have h1 : ∑ q ∈ Qs, (E.filter (fun x => H.mkQ x = q)).card = E.card :=
      sum_card_filter_eq H.mkQ
        (fun x hx => Finset.mem_image_of_mem H.mkQ (Finset.mem_filter.mp hx).1)
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext x
    simp only [E, Finset.mem_filter]
    tauto
  calc (∑ j : Fin k, (P.filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card)
      = ∑ j : Fin k, ∑ q ∈ Qs,
          ((P.filter (fun x => H.mkQ x = q)).filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card := by
          refine Finset.sum_congr rfl fun j _ => hfiber_j j
    _ = ∑ q ∈ Qs, ∑ j : Fin k,
          ((P.filter (fun x => H.mkQ x = q)).filter (fun x => x + (BH j : BinaryCube n) ∈ P)).card :=
          Finset.sum_comm
    _ ≤ ∑ q ∈ Qs, 2 * r * (P.filter (fun x => H.mkQ x = q)).card :=
          Finset.sum_le_sum hcoset_bound
    _ = 2 * r * ∑ q ∈ Qs, (P.filter (fun x => H.mkQ x = q)).card :=
          (Finset.mul_sum _ _ _).symm
    _ = 2 * r * P.card := by rw [hP_part]

private lemma uprob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (Q : A → Prop) :
    uprob (fun p : A × B => Q p.1) = uprob Q := by
  classical
  rw [uprob_eq_subtype_div, uprob_eq_subtype_div, Fintype.card_prod]
  have e : {p : A × B // Q p.1} ≃ {a : A // Q a} × B :=
    { toFun := fun ⟨⟨a, b⟩, h⟩ => (⟨a, h⟩, b)
      invFun := fun (⟨a, h⟩, b) => ⟨(a, b), h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun (⟨_, _⟩, _) => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod]
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  push_cast
  exact mul_div_mul_right _ _ hB

private lemma uprob_pair_not_both_zero {N_inv : ℕ} (hN : 1 ≤ N_inv) :
    let z0 : Fin N_inv := ⟨0, hN⟩
    uprob (fun h : Bool → Fin N_inv => ¬ (h false = z0 ∧ h true = z0)) =
      1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ) := by
  classical
  intro z0
  let Both := fun h : Bool → Fin N_inv => h false = z0 ∧ h true = z0
  have hcard_dom : Fintype.card (Bool → Fin N_inv) = N_inv ^ 2 := by
    simp [sq]
  have hcard_both : Fintype.card {h : Bool → Fin N_inv // Both h} = 1 := by
    have : Unique {h : Bool → Fin N_inv // Both h} :=
      { default := ⟨fun _ => z0, ⟨rfl, rfl⟩⟩
        uniq := fun ⟨h, hf, ht⟩ => Subtype.ext (funext fun b => by cases b <;> assumption) }
    exact Fintype.card_unique
  have hcard_not : Fintype.card {h : Bool → Fin N_inv // ¬ Both h} = N_inv ^ 2 - 1 := by
    have := Fintype.card_subtype_compl Both
    rw [hcard_dom, hcard_both] at this
    exact this
  rw [uprob_eq_subtype_div, hcard_not, hcard_dom]
  have hN2 : 1 ≤ N_inv ^ 2 := by nlinarith
  have hN2_pos : (0 : ℝ) < (N_inv ^ 2 : ℕ) := by exact_mod_cast hN2
  rw [Nat.cast_sub hN2, Nat.cast_one, sub_div, div_self hN2_pos.ne']

/-- Given `P ⊆ 𝔽₂^n` with `|P| ≤ 2^r` and popularity threshold `M ≥ 2`, if `K_dim`, `N_inv`, `u`,
and `S_max` satisfy the dyadic dimension and sampling inequalities, there exist `K_dim` vectors
`bVec` in `{0} ∪ (P + P)` and `S_max` coordinate vectors `sampleCoords` in `𝔽₂^{K_dim}` whose
linear combinations' pairwise differences cover all `M`-popular differences of `P`. -/
theorem exists_popular_basis_and_translated_sample {n r M K_dim N_inv u S_max : ℕ}
    (P : Finset (BinaryCube n))
    (hP_card : P.card ≤ 2 ^ r)
    (hM_ge : 2 ≤ M)
    (hK_dim : 2 * r * P.card ≤ K_dim * M)
    (hN_pos : 1 ≤ N_inv)
    (hHit_exp : N_inv ^ 2 * (8 * u ^ 2) ≤ M / 2)
    (hPairs_exp : 4 * (P.card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (8 * u ^ 2) < 1)
    (hS_pos : 1 ≤ S_max)
    (hMarkov : 4 * P.card ≤ S_max * N_inv) :
    ∃ (bVec : Fin K_dim → BinaryCube n) (sampleCoords : Fin S_max → BinaryCube K_dim),
      (∀ i : Fin K_dim, bVec i = 0 ∨ ∃ x ∈ P, ∃ y ∈ P, x + y = bVec i) ∧
      ∀ g ∈ popularDiffs P M,
        ∃ s₁ s₂ : Fin S_max,
          (∑ i : Fin K_dim, sampleCoords s₁ i • bVec i) +
            (∑ i : Fin K_dim, sampleCoords s₂ i • bVec i) = g := by
  classical
  by_cases hP_empty : P = ∅
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => Or.inl rfl, ?_⟩
    intro g hg
    exfalso
    have hcard0 : (P.filter (fun x => x + g ∈ P)).card = 0 := by simp [hP_empty]
    have hMle := hg.2
    omega
  set Pop := popularDiffs P M
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) (Subtype.val : Pop → BinaryCube n)
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hrange : Set.range (Subtype.val : Pop → BinaryCube n) = Pop := Subtype.range_coe
  let H : Submodule (ZMod 2) (BinaryCube n) :=
    Submodule.span (ZMod 2) (Set.range ((Subtype.val : Pop → BinaryCube n) ∘ a))
  have hH_eq : H = Submodule.span (ZMod 2) Pop := by
    dsimp [H]; rw [hspan, hrange]
  let Bκ : Module.Basis κ (ZMod 2) H := Module.Basis.span hli
  let k := Fintype.card κ
  have hk_le : k ≤ K_dim := by
    have hk_fin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) Pop) = k := by
      rw [← hH_eq, Module.finrank_eq_card_basis Bκ]
    have hmul : k * M ≤ K_dim * M := by
      rw [← hk_fin]
      exact (popularSpan_finrank_mul_le P hP_card).trans hK_dim
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let eFin : κ ≃ Fin k := Fintype.equivFin κ
  let BH : Module.Basis (Fin k) (ZMod 2) H := Bκ.reindex eFin
  let bVec (i : Fin K_dim) : BinaryCube n :=
    if hi : i.1 < k then (BH ⟨i.1, hi⟩ : BinaryCube n) else 0
  have hbVec_src : ∀ i : Fin K_dim, bVec i = 0 ∨ ∃ x ∈ P, ∃ y ∈ P, x + y = bVec i := by
    intro i
    dsimp [bVec]
    split_ifs with hi
    · right
      have hmem : (BH ⟨i.1, hi⟩ : BinaryCube n) ∈ Pop := by
        have h1 : BH ⟨i.1, hi⟩ = Bκ (eFin.symm ⟨i.1, hi⟩) :=
          Module.Basis.reindex_apply Bκ eFin ⟨i.1, hi⟩
        have h2 : (Bκ (eFin.symm ⟨i.1, hi⟩) : BinaryCube n) =
            (a (eFin.symm ⟨i.1, hi⟩)).1 :=
          congrArg Subtype.val (Module.Basis.span_apply hli (eFin.symm ⟨i.1, hi⟩))
        have h3 : (BH ⟨i.1, hi⟩ : BinaryCube n) = (a (eFin.symm ⟨i.1, hi⟩)).1 :=
          (congrArg Subtype.val h1).trans h2
        rw [h3]
        exact (a (eFin.symm ⟨i.1, hi⟩)).2
      have hne_filt : (P.filter (fun x => x + (BH ⟨i.1, hi⟩ : BinaryCube n) ∈ P)).Nonempty :=
        Finset.card_pos.mp (by have := hmem.2; omega)
      rcases hne_filt with ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxgP⟩
      refine ⟨x, hxP, x + (BH ⟨i.1, hi⟩ : BinaryCube n), hxgP, ?_⟩
      exact vec_add_cancel_left x _
    · exact Or.inl rfl
  let padCoord (z : H) : BinaryCube K_dim :=
    fun i => if hi : i.1 < k then BH.repr z ⟨i.1, hi⟩ else 0
  have hpadCoord_eval : ∀ z : H, ∑ i : Fin K_dim, padCoord z i • bVec i = (z : BinaryCube n) := by
    intro z
    have hsum_k :
        (∑ i : Fin K_dim, padCoord z i • bVec i) =
          ∑ j : Fin k, BH.repr z j • (BH j : BinaryCube n) := by
      let emb : Fin k ↪ Fin K_dim := Fin.castLEEmb hk_le
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [padCoord, bVec, emb]
      · intro i _ hi
        have hnot : ¬ i.1 < k := by
          intro hlt
          apply hi
          exact Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [padCoord, hnot]
    rw [hsum_k]
    have hcoe_sum :
        (∑ j : Fin k, BH.repr z j • (BH j : BinaryCube n)) =
          ((∑ j : Fin k, BH.repr z j • BH j : H) : BinaryCube n) := by
      rw [Submodule.coe_sum]
      rfl
    rw [hcoe_sum, BH.sum_repr z]
  let z0 : Fin N_inv := ⟨0, hN_pos⟩
  let Ω := {x // x ∈ P} → Fin N_inv
  have _ : Nonempty (Fin N_inv) := ⟨z0⟩
  have _ : Nonempty Ω := ⟨fun _ => z0⟩
  let PopFin : Finset (BinaryCube n) :=
    Finset.univ.filter (fun g : BinaryCube n => g ∈ Pop)
  have hPopFin_card : PopFin.card ≤ P.card ^ 2 := by
    let pairDiff : {x // x ∈ P} × {y // y ∈ P} → BinaryCube n := fun p => p.1.1 + p.2.1
    have hsub : PopFin ⊆ Finset.univ.image pairDiff := by
      intro g hg
      have hgPop : g ∈ Pop := (Finset.mem_filter.mp hg).2
      have hne_filt : (P.filter (fun x => x + g ∈ P)).Nonempty :=
        Finset.card_pos.mp (by have := hgPop.2; omega)
      rcases hne_filt with ⟨x, hx⟩
      rcases Finset.mem_filter.mp hx with ⟨hxP, hxgP⟩
      refine Finset.mem_image.mpr ⟨(⟨x, hxP⟩, ⟨x + g, hxgP⟩), Finset.mem_univ _, ?_⟩
      dsimp [pairDiff]
      exact vec_add_cancel_left x g
    calc PopFin.card ≤ (Finset.univ.image pairDiff).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ({x // x ∈ P} × {y // y ∈ P})).card := Finset.card_image_le
      _ = P.card ^ 2 := by simp [sq]
  let idx := Fintype.equivFin (BinaryCube n)
  let Miss (g : BinaryCube n) (ω : Ω) : Prop :=
    ∀ (x y : {z // z ∈ P}), x.1 + y.1 = g → ¬ (ω x = z0 ∧ ω y = z0)
  have hMiss_prob : ∀ g ∈ PopFin, uprob (Miss g) ≤ (1 / 2 : ℝ) ^ (8 * u ^ 2) := by
    intro g hgFin
    have hg : g ∈ Pop := (Finset.mem_filter.mp hgFin).2
    let Pg := P.filter (fun x => x + g ∈ P)
    let Half := Pg.filter (fun x => (idx x).1 < (idx (x + g)).1)
    have hPg_eq : 2 * Half.card = Pg.card := by
      let addG : BinaryCube n ↪ BinaryCube n :=
        ⟨fun x => x + g, fun x₁ x₂ h => add_right_cancel h⟩
      have haddG_apply : ∀ y : BinaryCube n, addG y = y + g := fun _ => rfl
      have hdisj : Disjoint Half (Half.map addG) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx2 with ⟨y, hy, rfl⟩
        rw [haddG_apply] at hx1
        have h1 : (idx (y + g)).1 < (idx ((y + g) + g)).1 := (Finset.mem_filter.mp hx1).2
        have h2 : (idx y).1 < (idx (y + g)).1 := (Finset.mem_filter.mp hy).2
        rw [vec_add_cancel_right] at h1
        omega
      have hunion : Half ∪ Half.map addG = Pg := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (hx | ⟨y, hy, rfl⟩)
          · exact (Finset.mem_filter.mp hx).1
          · rw [haddG_apply]
            have hyPg := (Finset.mem_filter.mp hy).1
            rcases Finset.mem_filter.mp hyPg with ⟨hyP, hygP⟩
            refine Finset.mem_filter.mpr ⟨hygP, ?_⟩
            rw [vec_add_cancel_right]; exact hyP
        · intro hxPg
          have hne_idx : (idx x).1 ≠ (idx (x + g)).1 := by
            intro heq
            have hx_eq : x = x + g := idx.injective (Fin.ext heq)
            have : g = 0 := by
              calc g = x + (x + g) := (vec_add_cancel_left x g).symm
                _ = x + x := by rw [← hx_eq]
                _ = 0 := vec_add_self x
            exact hg.1 this
          rcases lt_or_gt_of_ne hne_idx with hlt | hgt
          · exact Or.inl (Finset.mem_filter.mpr ⟨hxPg, hlt⟩)
          · right
            refine ⟨x + g, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
            · rcases Finset.mem_filter.mp hxPg with ⟨hxP, hxgP⟩
              refine Finset.mem_filter.mpr ⟨hxgP, ?_⟩
              rw [vec_add_cancel_right]; exact hxP
            · simpa [vec_add_cancel_right] using hgt
            · rw [haddG_apply, vec_add_cancel_right]
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      omega
    have hHalf_ge : M / 2 ≤ Half.card := by
      have := hg.2
      change M ≤ Pg.card at this
      omega
    have hHalf_not_both : ∀ y ∈ Half, y + g ∉ Half := by
      intro y hy hyg
      have h1 : (idx y).1 < (idx (y + g)).1 := (Finset.mem_filter.mp hy).2
      have h2 : (idx (y + g)).1 < (idx ((y + g) + g)).1 := (Finset.mem_filter.mp hyg).2
      rw [vec_add_cancel_right] at h2
      omega
    have hHalf_memP : ∀ y ∈ Half, y ∈ P :=
      fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    have hHalf_addP : ∀ y ∈ Half, y + g ∈ P :=
      fun y hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    let isPaired (x : {z // z ∈ P}) : Prop := x.1 ∈ Half ∨ x.1 + g ∈ Half
    let ePair : ({y // y ∈ Half} × Bool) ≃ {x : {z // z ∈ P} // isPaired x} :=
      { toFun := fun (⟨y, hy⟩, b) =>
          if b then
            ⟨⟨y + g, hHalf_addP y hy⟩, Or.inr (by rw [vec_add_cancel_right]; exact hy)⟩
          else
            ⟨⟨y, hHalf_memP y hy⟩, Or.inl hy⟩
        invFun := fun ⟨x, hx⟩ =>
          if h0 : x.1 ∈ Half then (⟨x.1, h0⟩, false)
          else (⟨x.1 + g, hx.resolve_left h0⟩, true)
        left_inv := fun (⟨y, hy⟩, b) => by
          cases b
          · simp [hy]
          · have hnot : y + g ∉ Half := hHalf_not_both y hy
            simp [hnot, vec_add_cancel_right]
        right_inv := fun ⟨⟨x, hxP⟩, hx⟩ => by
          by_cases h0 : x ∈ Half
          · simp [h0]
          · simp [h0, vec_add_cancel_right] }
    let eDom : ({y // y ∈ Half} × Bool) ⊕ {x : {z // z ∈ P} // ¬ isPaired x} ≃ {z // z ∈ P} :=
      (Equiv.sumCongr ePair (Equiv.refl _)).trans (Equiv.sumCompl isPaired)
    let eFun : (({y // y ∈ Half} → (Bool → Fin N_inv)) ×
        ({x : {z // z ∈ P} // ¬ isPaired x} → Fin N_inv)) ≃ Ω :=
      (Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.refl _)).trans
        ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
          (Equiv.arrowCongr eDom (Equiv.refl _)))
    let MissHalf (ω : Ω) : Prop :=
      ∀ y : {y // y ∈ Half},
        ¬ (ω ⟨y.1, hHalf_memP y.1 y.2⟩ = z0 ∧ ω ⟨y.1 + g, hHalf_addP y.1 y.2⟩ = z0)
    have hMiss_sub : ∀ ω : Ω, Miss g ω → MissHalf ω := by
      intro ω hω y
      refine hω ⟨y.1, hHalf_memP y.1 y.2⟩ ⟨y.1 + g, hHalf_addP y.1 y.2⟩ ?_
      exact vec_add_cancel_left y.1 g
    have hMissHalf_pull : ∀ p : ({y // y ∈ Half} → (Bool → Fin N_inv)) ×
        ({x : {z // z ∈ P} // ¬ isPaired x} → Fin N_inv),
        MissHalf (eFun p) ↔
          ∀ y : {y // y ∈ Half}, ¬ (p.1 y false = z0 ∧ p.1 y true = z0) := by
      intro p
      have heval_f : ∀ y : {y // y ∈ Half}, eFun p ⟨y.1, hHalf_memP y.1 y.2⟩ = p.1 y false := by
        intro y
        change (Sum.elim (Function.uncurry p.1) p.2) (eDom.symm ⟨y.1, hHalf_memP y.1 y.2⟩) = _
        have hsymm : eDom.symm ⟨y.1, hHalf_memP y.1 y.2⟩ = Sum.inl (y, false) := by
          apply eDom.injective; rw [eDom.apply_symm_apply]; rfl
        rw [hsymm]; rfl
      have heval_t : ∀ y : {y // y ∈ Half}, eFun p ⟨y.1 + g, hHalf_addP y.1 y.2⟩ = p.1 y true := by
        intro y
        change (Sum.elim (Function.uncurry p.1) p.2) (eDom.symm ⟨y.1 + g, hHalf_addP y.1 y.2⟩) = _
        have hsymm : eDom.symm ⟨y.1 + g, hHalf_addP y.1 y.2⟩ = Sum.inl (y, true) := by
          apply eDom.injective; rw [eDom.apply_symm_apply]; rfl
        rw [hsymm]; rfl
      constructor
      · intro h y; have hy := h y; rwa [heval_f y, heval_t y] at hy
      · intro h y; have hy := h y; rwa [heval_f y, heval_t y]
    have hprob_half :
        uprob MissHalf = (1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ)) ^ Half.card := by
      rw [← uprob_equiv eFun]
      let pairOk : (Bool → Fin N_inv) → Prop := fun h => ¬ (h false = z0 ∧ h true = z0)
      let Qhalf : ({y // y ∈ Half} → (Bool → Fin N_inv)) → Prop :=
        fun f => ∀ y : {y // y ∈ Half}, pairOk (f y)
      have hcongr : (fun p => MissHalf (eFun p)) =
          (fun p : ({y // y ∈ Half} → (Bool → Fin N_inv)) ×
              ({x : {z // z ∈ P} // ¬ isPaired x} → Fin N_inv) => Qhalf p.1) :=
        funext fun p => propext (hMissHalf_pull p)
      rw [hcongr, uprob_fst Qhalf]
      dsimp [Qhalf]
      rw [uprob_forall_pi (P := fun _ => pairOk)]
      dsimp [pairOk]
      have hpair :
          uprob (fun h : Bool → Fin N_inv => ¬ (h false = z0 ∧ h true = z0)) =
            1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ) :=
        uprob_pair_not_both_zero hN_pos
      simp_rw [hpair]
      rw [Finset.prod_const, Finset.card_attach]
    have hbase_nonneg : 0 ≤ 1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N_inv ^ 2 : ℕ) := by
        have : 1 ≤ N_inv ^ 2 := by nlinarith
        exact_mod_cast this
      have : 1 / ((N_inv ^ 2 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h1
      linarith
    have hbase_le : 1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / ((N_inv ^ 2 : ℕ) : ℝ) := by positivity
      linarith
    calc uprob (Miss g) ≤ uprob MissHalf := uprob_mono hMiss_sub
      _ = (1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ)) ^ Half.card := hprob_half
      _ ≤ (1 - 1 / ((N_inv ^ 2 : ℕ) : ℝ)) ^ (N_inv ^ 2 * (8 * u ^ 2)) :=
          pow_le_pow_of_le_one hbase_nonneg hbase_le (hHit_exp.trans hHalf_ge)
      _ ≤ (1 / 2 : ℝ) ^ (8 * u ^ 2) :=
          one_sub_inv_pow_le_half_pow (N_inv ^ 2) (by nlinarith) (8 * u ^ 2)
  let TooMany (ω : Ω) : Prop :=
    S_max ≤ (Finset.univ.filter (fun x : {z // z ∈ P} => ω x = z0)).card
  have hsingle_prob : ∀ x : {z // z ∈ P}, uprob (fun ω : Ω => ω x = z0) = 1 / (N_inv : ℝ) := by
    intro x
    let eSplit : (Fin N_inv × ({y : {z // z ∈ P} // y ≠ x} → Fin N_inv)) ≃ Ω :=
      { toFun := fun p y => if h : y = x then p.1 else p.2 ⟨y, h⟩
        invFun := fun ω => (ω x, fun y => ω y.1)
        left_inv := fun ⟨a, f⟩ => by
          apply Prod.ext
          · simp
          · funext y; simp [y.2]
        right_inv := fun ω => by
          funext y
          by_cases h : y = x
          · subst h; simp
          · simp [h] }
    rw [← uprob_equiv eSplit]
    let Qz : Fin N_inv → Prop := fun a => a = z0
    have hsimp : (fun p : Fin N_inv × ({y : {z // z ∈ P} // y ≠ x} → Fin N_inv) =>
        eSplit p x = z0) = (fun p => Qz p.1) := by
      ext p; simp [eSplit, Qz]
    rw [hsimp, uprob_fst Qz, uprob_eq_filter_div]
    have hfilt : (Finset.univ.filter Qz).card = 1 := by
      have hset : Finset.univ.filter Qz = {z0} := by
        ext a; simp [Qz]
      rw [hset, Finset.card_singleton]
    rw [hfilt, Fintype.card_fin, Nat.cast_one]
  have hTooMany_prob : uprob TooMany ≤ 1 / 4 := by
    have hmarkov := uprob_card_filter_ge_le (Ω := Ω) (fun (x : {z // z ∈ P}) (ω : Ω) => ω x = z0)
      (M := S_max) hS_pos
    change uprob TooMany ≤ _ at hmarkov
    simp_rw [hsingle_prob] at hmarkov
    have hsum : (∑ _x : {z // z ∈ P}, (1 / (N_inv : ℝ))) = (P.card : ℝ) / (N_inv : ℝ) := by
      simp [div_eq_mul_inv]
    rw [hsum, div_div] at hmarkov
    refine hmarkov.trans ?_
    have hSN_pos : (0 : ℝ) < (N_inv : ℝ) * (S_max : ℝ) := by positivity
    rw [div_le_div_iff₀ hSN_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    have hcast : (4 : ℝ) * (P.card : ℝ) ≤ (S_max : ℝ) * (N_inv : ℝ) := by exact_mod_cast hMarkov
    linarith
  have hAnyMiss_prob : uprob (fun ω : Ω => ∃ g ∈ PopFin, Miss g ω) < 1 / 4 := by
    have hunion := uprob_exists_finset_le PopFin Miss
    have hsum_le : ∑ g ∈ PopFin, uprob (Miss g) ≤
        (PopFin.card : ℝ) * (1 / 2 : ℝ) ^ (8 * u ^ 2) := by
      calc ∑ g ∈ PopFin, uprob (Miss g)
          ≤ ∑ _g ∈ PopFin, (1 / 2 : ℝ) ^ (8 * u ^ 2) := Finset.sum_le_sum hMiss_prob
        _ = (PopFin.card : ℝ) * (1 / 2 : ℝ) ^ (8 * u ^ 2) := by simp
    have hcard_cast : (PopFin.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by exact_mod_cast hPopFin_card
    have hprod_le : (PopFin.card : ℝ) * (1 / 2 : ℝ) ^ (8 * u ^ 2) ≤
        (P.card : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (8 * u ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_cast (by positivity)
    linarith
  have hBad_lt_one : uprob (fun ω : Ω => TooMany ω ∨ ∃ g ∈ PopFin, Miss g ω) < 1 := by
    have hor := uprob_or_le TooMany (fun ω : Ω => ∃ g ∈ PopFin, Miss g ω)
    linarith
  obtain ⟨ω₀, hgood⟩ := exists_not_of_uprob_lt_one hBad_lt_one
  push Not at hgood
  rcases hgood with ⟨hcard_lt, hhit_all⟩
  change ¬ (S_max ≤ (Finset.univ.filter (fun x : {z // z ∈ P} => ω₀ x = z0)).card) at hcard_lt
  push Not at hcard_lt
  let Sampled : Finset {z // z ∈ P} := Finset.univ.filter (fun x => ω₀ x = z0)
  let mS := Sampled.card
  have hmS_lt : mS < S_max := hcard_lt
  let enumS : Fin mS ≃ {x // x ∈ Sampled} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sampled)).symm
  let cosetRep : BinaryCube n ⧸ H → BinaryCube n :=
    Function.surjInv (Submodule.mkQ_surjective H)
  have hcosetRep_mkQ : ∀ q : BinaryCube n ⧸ H, H.mkQ (cosetRep q) = q :=
    Function.surjInv_eq (Submodule.mkQ_surjective H)
  have hsub_mem_H : ∀ x : BinaryCube n, x - cosetRep (H.mkQ x) ∈ H := by
    intro x
    have h0 : H.mkQ (x - cosetRep (H.mkQ x)) = 0 := by
      rw [map_sub, hcosetRep_mkQ, sub_self]
    have hker : x - cosetRep (H.mkQ x) ∈ LinearMap.ker H.mkQ := LinearMap.mem_ker.mpr h0
    exact (SetLike.ext_iff.mp (Submodule.ker_mkQ H) _).mp hker
  let sampleCoords (s : Fin S_max) : BinaryCube K_dim :=
    if hs : s.1 < mS then
      let x := (enumS ⟨s.1, hs⟩).1.1
      padCoord ⟨x - cosetRep (H.mkQ x), hsub_mem_H x⟩
    else 0
  refine ⟨bVec, sampleCoords, hbVec_src, ?_⟩
  intro g hg
  have hgFin : g ∈ PopFin := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
  have hnot_miss := hhit_all g hgFin
  unfold Miss at hnot_miss
  push Not at hnot_miss
  rcases hnot_miss with ⟨x, y, hxy_eq, hx0, hy0⟩
  have hxS : x ∈ Sampled := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
  have hyS : y ∈ Sampled := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩
  let i₁ : Fin mS := enumS.symm ⟨x, hxS⟩
  let i₂ : Fin mS := enumS.symm ⟨y, hyS⟩
  let s₁ : Fin S_max := ⟨i₁.1, lt_trans i₁.2 hmS_lt⟩
  let s₂ : Fin S_max := ⟨i₂.1, lt_trans i₂.2 hmS_lt⟩
  refine ⟨s₁, s₂, ?_⟩
  have hs₁ : s₁.1 < mS := i₁.2
  have hs₂ : s₂.1 < mS := i₂.2
  have henum₁ : (enumS ⟨s₁.1, hs₁⟩).1.1 = x.1 := by
    have : (⟨s₁.1, hs₁⟩ : Fin mS) = i₁ := Fin.ext rfl
    rw [this]; simp [i₁]
  have henum₂ : (enumS ⟨s₂.1, hs₂⟩).1.1 = y.1 := by
    have : (⟨s₂.1, hs₂⟩ : Fin mS) = i₂ := Fin.ext rfl
    rw [this]; simp [i₂]
  have hpt₁ : (∑ i : Fin K_dim, sampleCoords s₁ i • bVec i) = x.1 - cosetRep (H.mkQ x.1) := by
    dsimp [sampleCoords]
    simp only [hs₁, ↓reduceDIte, hpadCoord_eval, henum₁]
  have hpt₂ : (∑ i : Fin K_dim, sampleCoords s₂ i • bVec i) = y.1 - cosetRep (H.mkQ y.1) := by
    dsimp [sampleCoords]
    simp only [hs₂, ↓reduceDIte, hpadCoord_eval, henum₂]
  have hgH : g ∈ H := by
    rw [hH_eq]
    exact Submodule.subset_span hg
  have hsame_coset : H.mkQ x.1 = H.mkQ y.1 := by
    apply sub_eq_zero.mp
    rw [← map_sub, vec_sub_eq_add, hxy_eq]
    exact (Submodule.Quotient.mk_eq_zero H).mpr hgH
  rw [hpt₁, hpt₂, ← hsame_coset, vec_sub_eq_add, vec_sub_eq_add]
  calc (x.1 + cosetRep (H.mkQ x.1)) + (y.1 + cosetRep (H.mkQ x.1))
      = (x.1 + y.1) + (cosetRep (H.mkQ x.1) + cosetRep (H.mkQ x.1)) := by abel
    _ = g := by rw [hxy_eq, vec_add_self, add_zero]

end TruthMines.Results.Green52AffineConverse
