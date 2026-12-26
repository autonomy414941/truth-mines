module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import TruthMines.Results.TutteFiveFlowConjecture.Defs

/-!
# Edge-Simple Trails and Tutte's 4-Flow ↔ `(ℤ/2ℤ × ℤ/2ℤ)`-Flow Equivalence

Proves:
1. **Edge-Simple Trail Extraction (`nonempty_trail_of_reflTransGen`)**: every `AdjIn G S`-connected
   pair `(u, v)` in a finite oriented multigraph `G` is joined by an edge-simple `Trail G S u v`
   carrying a `{-1, 0, +1}` unit flow from `u` to `v`.
2. **Eulerian Sign Lifting (`lift_zmod2_circulation_to_sign`)**: every `(ℤ/2ℤ)`-circulation
   `g : E → ZMod 2` lifts to an integer `{-1, 0, +1}`-circulation `ψ : E → ℤ` with identical
   support (`g e = 0 → ψ e = 0` and `g e ≠ 0 → |ψ e| = 1`).
3. **Zero-Set-Preserving Tutte `4`-Flow ↔ Klein-Four Equivalence
   (`exists_intFourFlow_zeroSubset_iff_kleinFour`, `hasNowhereZeroIntFlow_four_iff_kleinFour`,
   `hasFlowResistanceLe_iff_kleinFourZerosLe`)**: an oriented multigraph `G` admits an integer
   `4`-flow vanishing only inside `Z ⊆ E` if and only if `G` admits a `(ZMod 2 × ZMod 2)`-circulation
   vanishing only inside `Z`. In particular, integer `4`-flow resistance `r_f(G)` coincides
   identically with Klein-four flow resistance.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture

open scoped BigOperators
open TruthMines.Results.TutteFiveFlowUnitVectors

/-! ### Edge-Simple Trails via `Finset.erase` Recursion -/

/-- An edge-simple trail in `(V, S)` from `u` to `v`, recursing on `S.erase e` so no edge can be
traversed twice. -/
inductive Trail {V E : Type} [DecidableEq E] (G : OrientedGraph V E) :
    Finset E → V → V → Type
  | nil (S : Finset E) (u : V) : Trail G S u u
  | consFwd {S : Finset E} {u w v : V} (e : E) (he : e ∈ S)
      (hsrc : G.src e = u) (hdst : G.dst e = w)
      (rest : Trail G (S.erase e) w v) : Trail G S u v
  | consBwd {S : Finset E} {u w v : V} (e : E) (he : e ∈ S)
      (hdst : G.dst e = u) (hsrc : G.src e = w)
      (rest : Trail G (S.erase e) w v) : Trail G S u v

/-- Set of edges traversed by a `Trail`. -/
def Trail.edgeSet {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} : Trail G S u v → Finset E
  | .nil _ _ => ∅
  | .consFwd e _ _ _ rest => insert e rest.edgeSet
  | .consBwd e _ _ _ rest => insert e rest.edgeSet

lemma Trail.edgeSet_subset {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} (T : Trail G S u v) : T.edgeSet ⊆ S := by
  induction T with
  | nil _ _ => exact Finset.empty_subset _
  | consFwd e he _ _ rest ih =>
    exact Finset.insert_subset he (ih.trans (Finset.erase_subset e _))
  | consBwd e he _ _ rest ih =>
    exact Finset.insert_subset he (ih.trans (Finset.erase_subset e _))

/-- Signed `{-1, 0, +1}` edge flow induced by traversing `T` from `u` to `v`. -/
def Trail.flow {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} : Trail G S u v → (E → ℤ)
  | .nil _ _ => fun _ => 0
  | .consFwd e _ _ _ rest => fun e' => (if e' = e then 1 else 0) + rest.flow e'
  | .consBwd e _ _ _ rest => fun e' => (if e' = e then -1 else 0) + rest.flow e'

lemma Trail.flow_eq_zero_of_notMem {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} (T : Trail G S u v) {e : E} (he : e ∉ S) :
    T.flow e = 0 := by
  induction T with
  | nil _ _ => rfl
  | consFwd e₀ he₀ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [Trail.flow, hne, ih hnot]
  | consBwd e₀ he₀ _ _ rest ih =>
    have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
    have hnot : e ∉ Finset.erase _ e₀ := fun hm => he (Finset.mem_of_mem_erase hm)
    simp [Trail.flow, hne, ih hnot]

lemma Trail.flow_abs_le_one {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} (T : Trail G S u v) (e : E) :
    |T.flow e| ≤ 1 := by
  induction T with
  | nil _ _ => simp [Trail.flow]
  | consFwd e₀ _ _ _ rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.flow e = 0 := rest.flow_eq_zero_of_notMem (Finset.notMem_erase e _)
      simp [Trail.flow, hz]
    · simp [Trail.flow, h, ih]
  | consBwd e₀ _ _ _ rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.flow e = 0 := rest.flow_eq_zero_of_notMem (Finset.notMem_erase e _)
      simp [Trail.flow, hz]
    · simp [Trail.flow, h, ih]

lemma Trail.flow_ne_zero_iff_mem_edgeSet {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S : Finset E} {u v : V} (T : Trail G S u v) (e : E) :
    T.flow e ≠ 0 ↔ e ∈ T.edgeSet := by
  induction T with
  | nil _ _ => simp [Trail.flow, Trail.edgeSet]
  | consFwd e₀ _ _ _ rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.flow e = 0 := rest.flow_eq_zero_of_notMem (Finset.notMem_erase e _)
      simp [Trail.flow, Trail.edgeSet, hz]
    · simp [Trail.flow, Trail.edgeSet, h, ih]
  | consBwd e₀ _ _ _ rest ih =>
    by_cases h : e = e₀
    · subst h
      have hz : rest.flow e = 0 := rest.flow_eq_zero_of_notMem (Finset.notMem_erase e _)
      simp [Trail.flow, Trail.edgeSet, hz]
    · simp [Trail.flow, Trail.edgeSet, h, ih]

/-- Weaken the ambient edge set of a `Trail`. -/
def Trail.mono {V E : Type} [DecidableEq E] {G : OrientedGraph V E}
    {S S' : Finset E} (hsub : S ⊆ S') {u v : V} : Trail G S u v → Trail G S' u v
  | .nil _ u => .nil S' u
  | .consFwd e he hsrc hdst rest =>
    .consFwd e (hsub he) hsrc hdst (rest.mono (Finset.erase_subset_erase e hsub))
  | .consBwd e he hdst hsrc rest =>
    .consBwd e (hsub he) hdst hsrc (rest.mono (Finset.erase_subset_erase e hsub))

private lemma single_edge_netFlow {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (e₀ : E) (c : ℤ) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), (if e = e₀ then c else 0)) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), (if e = e₀ then c else 0)) =
    (if G.dst e₀ = x then c else 0) - (if G.src e₀ = x then c else 0) := by
  congr 1
  · rw [Finset.sum_filter]
    by_cases hd : G.dst e₀ = x
    · rw [Finset.sum_eq_single e₀]
      · simp [hd]
      · intro e _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ e₀))
    · simp only [hd, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [hd]
      · simp [he]
  · rw [Finset.sum_filter]
    by_cases hs : G.src e₀ = x
    · rw [Finset.sum_eq_single e₀]
      · simp [hs]
      · intro e _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ e₀))
    · simp only [hs, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ => ?_
      by_cases he : e = e₀
      · subst he; simp [hs]
      · simp [he]

/-- Kirchhoff telescoping identity for an edge-simple `Trail`: net incoming minus outgoing flow at
`x` equals `[x = v] - [x = u]`. -/
lemma Trail.netFlow_eq {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {S : Finset E} {u v : V} (T : Trail G S u v) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), T.flow e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), T.flow e) =
    (if v = x then 1 else 0) - (if u = x then 1 else 0) := by
  induction T with
  | nil _ u => simp [Trail.flow]
  | @consFwd S u w v e₀ _ hsrc hdst rest ih =>
    simp only [Trail.flow, Finset.sum_add_distrib]
    have hsingle := single_edge_netFlow G e₀ 1 x
    rw [hsrc, hdst] at hsingle
    linarith [ih, hsingle]
  | @consBwd S u w v e₀ _ hdst hsrc rest ih =>
    simp only [Trail.flow, Finset.sum_add_distrib]
    have hsingle := single_edge_netFlow G e₀ (-1) x
    rw [hdst, hsrc] at hsingle
    by_cases hu : u = x <;> by_cases hw : w = x <;> simp_all <;> linarith

private lemma reflTransGen_erase_split {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) (S : Finset E) {e : E} {u w : V}
    (hend : (G.src e = u ∧ G.dst e = w) ∨ (G.src e = w ∧ G.dst e = u))
    {z v : V} (hzv : Relation.ReflTransGen (AdjIn G S) z v) :
    Relation.ReflTransGen (AdjIn G (S.erase e)) z v ∨
    Relation.ReflTransGen (AdjIn G (S.erase e)) u v ∨
    Relation.ReflTransGen (AdjIn G (S.erase e)) w v := by
  induction hzv using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @head z z' hadj _ ih =>
    rcases ih with ih_z' | ih_u | ih_w
    · rcases hadj with ⟨e₁, he₁, hdir⟩
      by_cases hne : e₁ = e
      · subst hne
        rcases hend with ⟨hs0, hd0⟩ | ⟨hs0, hd0⟩ <;>
        rcases hdir with ⟨hs1, hd1⟩ | ⟨hs1, hd1⟩
        · have : z' = w := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inr ih_z')
        · have : z' = u := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = u := hd1.symm.trans hd0; subst this; exact Or.inr (Or.inl ih_z')
        · have : z' = w := hs1.symm.trans hs0; subst this; exact Or.inr (Or.inr ih_z')
      · have hadj' : AdjIn G (S.erase e) z z' := ⟨e₁, Finset.mem_erase.mpr ⟨hne, he₁⟩, hdir⟩
        exact Or.inl ((Relation.ReflTransGen.single hadj').trans ih_z')
    · exact Or.inr (Or.inl ih_u)
    · exact Or.inr (Or.inr ih_w)

/-- Every `AdjIn G S`-path compresses into an edge-simple `Trail G S u v`. -/
lemma nonempty_trail_of_reflTransGen {V E : Type} [DecidableEq E]
    (G : OrientedGraph V E) :
    ∀ (S : Finset E) {u v : V},
      Relation.ReflTransGen (AdjIn G S) u v → Nonempty (Trail G S u v) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro u v huv
    cases huv using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨Trail.nil S u⟩
    | @head u w hadj hwv =>
      have huv_full : Relation.ReflTransGen (AdjIn G S) u v :=
        (Relation.ReflTransGen.single hadj).trans hwv
      rcases hadj with ⟨e, he, hdir⟩
      have hcard : (S.erase e).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem he
      have hsplit := reflTransGen_erase_split G S hdir huv_full
      rcases hsplit with hu' | hu' | hw'
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hu' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hu' with ⟨T'⟩
        exact ⟨T'.mono (Finset.erase_subset e S)⟩
      · rcases ih (S.erase e).card hcard (S.erase e) rfl hw' with ⟨T'⟩
        rcases hdir with ⟨hsrc, hdst⟩ | ⟨hsrc, hdst⟩
        · exact ⟨Trail.consFwd e he hsrc hdst T'⟩
        · exact ⟨Trail.consBwd e he hdst hsrc T'⟩

/-! ### Eulerian Sign Lifting of `(ℤ/2ℤ)`-Circulations -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma exists_return_path_in_zmod2_support
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {g : E → ZMod 2} (hg : IsCirculation G g)
    {e₀ : E} (he₀ : g e₀ ≠ 0) :
    Relation.ReflTransGen (AdjIn G ((Finset.univ.filter (fun e => g e ≠ 0)).erase e₀))
      (G.dst e₀) (G.src e₀) := by
  let supp := Finset.univ.filter (fun e => g e ≠ 0)
  let S := supp.erase e₀
  let R := compOf G S (G.dst e₀)
  by_contra hnot
  have hsrc_not : G.src e₀ ∉ R := fun hm => hnot ((mem_compOf_iff G S _ _).mp hm)
  have hdst_mem : G.dst e₀ ∈ R := mem_compOf_self G S (G.dst e₀)
  have hno_S_cross : ∀ e ∈ S, ¬ CrossesCut G R e := by
    intro e he hcross
    rcases hcross with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · apply hd
      rw [mem_compOf_iff] at hs ⊢
      exact hs.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    · apply hs
      rw [mem_compOf_iff] at hd ⊢
      exact hd.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  have hbal := circulation_cut_eq hg R
  have hout_zero : ∑ e ∈ outCutEdges G R, g e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [outCutEdges, Finset.mem_filter] at he
    by_contra hnz
    have he_supp : e ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnz⟩
    have hne₀ : e ≠ e₀ := fun h => hsrc_not (h ▸ he.2.1)
    exact hno_S_cross e (Finset.mem_erase.mpr ⟨hne₀, he_supp⟩) (Or.inl he.2)
  have hin_eq : ∑ e ∈ inCutEdges G R, g e = g e₀ := by
    have he₀_in : e₀ ∈ inCutEdges G R :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hsrc_not, hdst_mem⟩
    refine Finset.sum_eq_single e₀ (fun e he hne₀ => ?_) (fun hn => False.elim (hn he₀_in))
    rw [inCutEdges, Finset.mem_filter] at he
    by_contra hnz
    have he_supp : e ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnz⟩
    exact hno_S_cross e (Finset.mem_erase.mpr ⟨hne₀, he_supp⟩) (Or.inr he.2)
  rw [hin_eq, hout_zero] at hbal
  exact he₀ hbal

/-- **Eulerian Sign-Lifting Lemma**: every `(ℤ/2ℤ)`-circulation `g : E → ZMod 2` lifts to an
integer `{-1, 0, +1}`-circulation `ψ : E → ℤ` whose support and mod-`2` projection match `g`. -/
theorem lift_zmod2_circulation_to_sign
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E} {g : E → ZMod 2} (hg : IsCirculation G g) :
    ∃ ψ : E → ℤ,
      IsCirculation G ψ ∧
      (∀ e : E, |ψ e| ≤ 1) ∧
      (∀ e : E, (ψ e : ZMod 2) = g e) ∧
      (∀ e : E, g e = 0 → ψ e = 0) := by
  let suppCard := (Finset.univ.filter (fun e => g e ≠ 0)).card
  induction hn : suppCard using Nat.strong_induction_on generalizing g with
  | _ n ih =>
    by_cases hempty : Finset.univ.filter (fun e => g e ≠ 0) = ∅
    · refine ⟨fun _ => 0, fun _ => by simp, fun _ => by simp, fun e => ?_, fun _ _ => rfl⟩
      have hge : g e = 0 := by
        by_contra hnz
        have hm : e ∈ Finset.univ.filter (fun e => g e ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnz⟩
        rw [hempty] at hm
        exact Finset.notMem_empty e hm
      simp [hge]
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨e₀, he₀_mem⟩
      have he₀ : g e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
      let supp := Finset.univ.filter (fun e => g e ≠ 0)
      have hpath := exists_return_path_in_zmod2_support hg he₀
      rcases nonempty_trail_of_reflTransGen G (supp.erase e₀) hpath with ⟨T⟩
      let ψ_cyc : E → ℤ := fun e => (if e = e₀ then 1 else 0) + T.flow e
      have hcyc_circ : IsCirculation G ψ_cyc := by
        intro x
        have hdiff :
            (∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), ψ_cyc e) -
            (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), ψ_cyc e) = 0 := by
          simp only [ψ_cyc, Finset.sum_add_distrib]
          have hs := single_edge_netFlow G e₀ 1 x
          have ht := T.netFlow_eq x
          linarith
        exact sub_eq_zero.mp hdiff
      have hcyc_supp : ∀ e : E, g e = 0 → ψ_cyc e = 0 := by
        intro e hge
        have hne : e ≠ e₀ := fun h => he₀ (h ▸ hge)
        have hnot : e ∉ supp.erase e₀ := by
          intro hm
          have hms : e ∈ supp := Finset.mem_of_mem_erase hm
          exact (Finset.mem_filter.mp hms).2 hge
        simp [ψ_cyc, hne, T.flow_eq_zero_of_notMem hnot]
      have hcyc_abs : ∀ e : E, |ψ_cyc e| ≤ 1 := by
        intro e
        by_cases h : e = e₀
        · subst h
          have hz : T.flow e = 0 := T.flow_eq_zero_of_notMem (Finset.notMem_erase e _)
          simp [ψ_cyc, hz]
        · simp [ψ_cyc, h, T.flow_abs_le_one e]
      have hcyc_e₀ : ψ_cyc e₀ = 1 := by
        have hz : T.flow e₀ = 0 := T.flow_eq_zero_of_notMem (Finset.notMem_erase e₀ _)
        simp [ψ_cyc, hz]
      let g' : E → ZMod 2 := fun e => g e - (ψ_cyc e : ZMod 2)
      have hg'_circ : IsCirculation G g' := by
        intro x
        simp only [g', Finset.sum_sub_distrib, hg x]
        congr 1
        have hcast :
            (∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), (ψ_cyc e : ZMod 2)) =
            ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = x), ψ_cyc e : ℤ) : ZMod 2) := by
          push_cast; rfl
        have hcast2 :
            (∑ e ∈ Finset.univ.filter (fun e => G.src e = x), (ψ_cyc e : ZMod 2)) =
            ((∑ e ∈ Finset.univ.filter (fun e => G.src e = x), ψ_cyc e : ℤ) : ZMod 2) := by
          push_cast; rfl
        rw [hcast, hcast2, hcyc_circ x]
      have hsub_supp :
          Finset.univ.filter (fun e => g' e ≠ 0) ⊂ supp := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at he ⊢
          refine ⟨Finset.mem_univ e, fun hge => he.2 ?_⟩
          simp [g', hge, hcyc_supp e hge]
        · have he₀_not : e₀ ∉ Finset.univ.filter (fun e => g' e ≠ 0) := by
            rw [Finset.mem_filter]
            intro h
            apply h.2
            rcases zmod2_eq_zero_or_one (g e₀) with h0 | h1
            · exact False.elim (he₀ h0)
            · simp [g', h1, hcyc_e₀]
          rw [heq] at he₀_not
          exact he₀_not he₀_mem
      have hlt : (Finset.univ.filter (fun e => g' e ≠ 0)).card < n := by
        rw [← hn]
        exact Finset.card_lt_card hsub_supp
      rcases ih _ hlt hg'_circ rfl with ⟨ψ', hψ'_circ, hψ'_abs, hψ'_mod, hψ'_zero⟩
      have hdisj_supp : ∀ e : E, ψ_cyc e ≠ 0 → ψ' e = 0 := by
        intro e hnz
        apply hψ'_zero e
        have habs := hcyc_abs e
        rw [abs_le] at habs
        have h1 : ψ_cyc e = 1 ∨ ψ_cyc e = -1 := by omega
        have hgnz : g e ≠ 0 := fun hg0 => hnz (hcyc_supp e hg0)
        rcases zmod2_eq_zero_or_one (g e) with hg0 | hg1
        · exact False.elim (hgnz hg0)
        · rcases h1 with hp | hm
          · simp [g', hg1, hp]
          · have hm_cast : ((-1 : ℤ) : ZMod 2) = 1 := by decide
            simp [g', hg1, hm, hm_cast]
      refine ⟨fun e => ψ_cyc e + ψ' e, ?_, ?_, ?_, ?_⟩
      · intro x
        simp only [Finset.sum_add_distrib, hcyc_circ x, hψ'_circ x]
      · intro e
        by_cases hnz : ψ_cyc e = 0
        · simp [hnz, hψ'_abs e]
        · simp [hdisj_supp e hnz, hcyc_abs e]
      · intro e
        push_cast
        rw [hψ'_mod e]
        dsimp [g']
        ring
      · intro e hg0
        have hc0 := hcyc_supp e hg0
        have hg'0 : g' e = 0 := by simp [g', hg0, hc0]
        simp [hc0, hψ'_zero e hg'0]

/-! ### Tutte's `4`-Flow ↔ `(ZMod 2 × ZMod 2)`-Flow Equivalence (With Exact Zero Preservation) -/

private lemma prod_fst_sum {ι A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma prod_snd_sum {ι A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (s : Finset ι) (f : ι → A × B) :
    (∑ x ∈ s, f x).2 = ∑ x ∈ s, (f x).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Zero-Set-Preserving Tutte `4`-Flow ↔ Klein-Four Equivalence**:
for every finite oriented multigraph `G` and every prescribed subset `Z ⊆ E`, `G` admits an
integer `4`-flow vanishing only inside `Z` (`∀ e ∉ Z, f e ≠ 0`) if and only if `G` admits a
`(ZMod 2 × ZMod 2)`-circulation vanishing only inside `Z` (`∀ e ∉ Z, φ e ≠ 0`). -/
theorem exists_intFourFlow_zeroSubset_iff_kleinFour
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (Z : Finset E) :
    (∃ f : E → ℤ, IsIntFourFlow G f ∧ zeroEdges f ⊆ Z) ↔
    (∃ φ : E → ZMod 2 × ZMod 2, IsCirculation G φ ∧ zeroEdges φ ⊆ Z) := by
  constructor
  · rintro ⟨f, ⟨hf_circ, hf_bnd⟩, hf_zero⟩
    let g₁ : E → ZMod 2 := fun e => (f e : ZMod 2)
    have hg₁_circ : IsCirculation G g₁ := by
      intro v
      have h1 : (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (f e : ZMod 2)) =
          ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e : ℤ) : ZMod 2) := by
        push_cast; rfl
      have h2 : (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (f e : ZMod 2)) =
          ((∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e : ℤ) : ZMod 2) := by
        push_cast; rfl
      dsimp [g₁]
      rw [h1, h2, hf_circ v]
    rcases lift_zmod2_circulation_to_sign hg₁_circ with ⟨ψ₁, hψ₁_circ, hψ₁_abs, hψ₁_mod, hψ₁_zero⟩
    have heven : ∀ e : E, 2 ∣ (f e - ψ₁ e) := by
      intro e
      have hmod0 : ((f e - ψ₁ e : ℤ) : ZMod 2) = 0 := by
        push_cast
        rw [hψ₁_mod e]
        dsimp [g₁]
        ring
      rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod0
    let f₂ : E → ℤ := fun e => (f e - ψ₁ e) / 2
    have hf₂_mul : ∀ e : E, 2 * f₂ e = f e - ψ₁ e := fun e =>
      Int.two_mul_ediv_two_of_even (even_iff_two_dvd.mpr (heven e))
    have hf₂_circ : IsCirculation G f₂ := by
      intro v
      have h2eq :
          2 * (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f₂ e) =
          2 * (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f₂ e) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hf₂_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hf_circ v, hψ₁_circ v]
      omega
    let φ : E → ZMod 2 × ZMod 2 := fun e => (g₁ e, (f₂ e : ZMod 2))
    have hφ_circ : IsCirculation G φ := by
      intro v
      ext
      · rw [prod_fst_sum, prod_fst_sum]
        exact hg₁_circ v
      · rw [prod_snd_sum, prod_snd_sum]
        have h1 : (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), (f₂ e : ZMod 2)) =
            ((∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f₂ e : ℤ) : ZMod 2) := by
          push_cast; rfl
        have h2 : (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), (f₂ e : ZMod 2)) =
            ((∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f₂ e : ℤ) : ZMod 2) := by
          push_cast; rfl
        dsimp [φ]
        rw [h1, h2, hf₂_circ v]
    refine ⟨φ, hφ_circ, fun e he => hf_zero ?_⟩
    rw [zeroEdges, Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ e, ?_⟩
    have hg1_0 : g₁ e = 0 := congrArg Prod.fst he.2
    have hf2_0 : (f₂ e : ZMod 2) = 0 := congrArg Prod.snd he.2
    have hψ1_0 : ψ₁ e = 0 := hψ₁_zero e hg1_0
    have h2dvd_f2 : (2 : ℤ) ∣ f₂ e := (ZMod.intCast_zmod_eq_zero_iff_dvd (f₂ e) 2).mp hf2_0
    rcases h2dvd_f2 with ⟨k, hk⟩
    have hfeq : f e = 4 * k := by
      have h := hf₂_mul e
      omega
    have hfb := hf_bnd e
    rw [abs_lt] at hfb
    omega
  · rintro ⟨φ, hφ_circ, hφ_zero⟩
    let g₁ : E → ZMod 2 := fun e => (φ e).1
    let g₂ : E → ZMod 2 := fun e => (φ e).2
    have hg₁_circ : IsCirculation G g₁ := by
      intro v
      have h := congrArg Prod.fst (hφ_circ v)
      rw [prod_fst_sum, prod_fst_sum] at h
      exact h
    have hg₂_circ : IsCirculation G g₂ := by
      intro v
      have h := congrArg Prod.snd (hφ_circ v)
      rw [prod_snd_sum, prod_snd_sum] at h
      exact h
    rcases lift_zmod2_circulation_to_sign hg₁_circ with ⟨ψ₁, hψ₁_circ, hψ₁_abs, hψ₁_mod, _⟩
    rcases lift_zmod2_circulation_to_sign hg₂_circ with ⟨ψ₂, hψ₂_circ, hψ₂_abs, hψ₂_mod, _⟩
    let f : E → ℤ := fun e => ψ₁ e + 2 * ψ₂ e
    have hf_circ : IsCirculation G f := by
      intro v
      dsimp [f]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hψ₁_circ v, hψ₂_circ v]
    have hf_bnd : ∀ e : E, |f e| < 4 := by
      intro e
      have h1 := hψ₁_abs e
      have h2 := hψ₂_abs e
      rw [abs_le] at h1 h2
      rw [abs_lt]
      dsimp [f]
      omega
    refine ⟨f, ⟨hf_circ, hf_bnd⟩, fun e he => hφ_zero ?_⟩
    rw [zeroEdges, Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ e, ?_⟩
    have hfe0 : ψ₁ e + 2 * ψ₂ e = 0 := he.2
    have h1 := hψ₁_abs e
    have h2 := hψ₂_abs e
    rw [abs_le] at h1 h2
    have hψ1_0 : ψ₁ e = 0 := by omega
    have hψ2_0 : ψ₂ e = 0 := by omega
    have hg1_0 : g₁ e = 0 := by rw [← hψ₁_mod e, hψ1_0]; simp
    have hg2_0 : g₂ e = 0 := by rw [← hψ₂_mod e, hψ2_0]; simp
    exact Prod.ext hg1_0 hg2_0

/-- **Tutte's `4`-Flow ↔ `(ZMod 2 × ZMod 2)`-Flow Theorem (1954)**:
a finite oriented multigraph `G` admits a nowhere-zero integer `4`-flow if and only if it admits a
nowhere-zero `(ZMod 2 × ZMod 2)`-flow. -/
theorem hasNowhereZeroIntFlow_four_iff_kleinFour
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) :
    HasNowhereZeroIntFlow G 4 ↔ HasNowhereZeroGroupFlow G (ZMod 2 × ZMod 2) := by
  have h := exists_intFourFlow_zeroSubset_iff_kleinFour G ∅
  simp only [Finset.subset_empty, Finset.eq_empty_iff_forall_notMem, zeroEdges,
    Finset.mem_filter, Finset.mem_univ, true_and] at h
  constructor
  · rintro ⟨f, hf_circ, hf_nzb⟩
    rcases h.mp ⟨f, ⟨hf_circ, fun e => (hf_nzb e).2⟩, fun e => (hf_nzb e).1⟩ with ⟨φ, hφ_circ, hφ_nz⟩
    exact ⟨φ, hφ_circ, hφ_nz⟩
  · rintro ⟨φ, hφ_circ, hφ_nz⟩
    rcases h.mpr ⟨φ, hφ_circ, hφ_nz⟩ with ⟨f, ⟨hf_circ, hf_bnd⟩, hf_nz⟩
    exact ⟨f, hf_circ, fun e => ⟨hf_nz e, hf_bnd e⟩⟩

/-- **Flow-Resistance Characterization via Klein-Four Flows**:
`G` has flow resistance at most `k` (`r_f(G) ≤ k`) if and only if `G` admits a
`(ZMod 2 × ZMod 2)`-circulation with at most `k` zero edges. -/
theorem hasFlowResistanceLe_iff_kleinFourZerosLe
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) (k : ℕ) :
    HasFlowResistanceLe G k ↔
    ∃ φ : E → ZMod 2 × ZMod 2, IsCirculation G φ ∧ (zeroEdges φ).card ≤ k := by
  constructor
  · rintro ⟨f, hf, hcard⟩
    rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges f)).mp ⟨f, hf, Finset.Subset.refl _⟩
      with ⟨φ, hφ_circ, hsub⟩
    exact ⟨φ, hφ_circ, (Finset.card_le_card hsub).trans hcard⟩
  · rintro ⟨φ, hφ_circ, hcard⟩
    rcases (exists_intFourFlow_zeroSubset_iff_kleinFour G (zeroEdges φ)).mpr ⟨φ, hφ_circ, Finset.Subset.refl _⟩
      with ⟨f, hf, hsub⟩
    exact ⟨f, hf, (Finset.card_le_card hsub).trans hcard⟩

end TruthMines.Results.TutteFiveFlowConjecture
