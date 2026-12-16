import TruthMines.LonelyRunnerQuasirandomSidon.SingerSidon

set_option autoImplicit false

/-!
# Sparse Primitive Strictly Sum-Free Sidon (`B₂`) Speed Sets with Vanishing Loneliness

In `SingerSidon.lean`, we negatively resolved the Sidon (`B₂`) question of Perarnau and Serra
(**Open Problem 10**, *Computer Science Review* 58, 2025, §11; `arXiv:2409.20160`) in the dense
Chung–Graham Fourier-quasirandom regime via Singer projective-plane difference sets. A natural
question is whether Czerwiński's random-runner phenomenon (`ML(V) ≥ 1/2 - ε`, or even a uniform
positive lower bound `ML(V) ≥ c > 0`) survives once dense modular quasirandomness and low-order
additive resonances (`x + y = z`, `2x = z`) are simultaneously ruled out—that is, for **sparse,
primitive (`1 ∈ V`), strictly sum-free Sidon (`B₂`) sets**.

This module resolves that question negatively as well, unconditionally and without probabilistic
hypotheses:

1. Following Blanche Descartes (1954), for every integer `m ≥ 1` we inductively construct an
   explicit finite simple graph on `Fin K` (`2 ≤ K`) containing the edge `{0, 1}` which is both
   triangle-free (`C₃`-free) and `4`-cycle-free (`C₄`-free) and admits no proper `m`-coloring.
2. Encoding each edge `{a, b}` (`a < b`) as the base-`9` difference speed `(9^b - 9^a) / 8`,
   balanced base-`9` digit uniqueness (`|d_i| ≤ 4`) translates:
   - edge `{0, 1}` into `1 ∈ V` (hence `gcd(V) = 1`),
   - `C₃`-freeness into **strict sum-freeness** (`∀ x ∈ V, ∀ y ∈ V, x + y ∉ V`),
   - `C₄`-freeness into the **Sidon (`B₂`) property** (`IsSidonFinset V`), and
   - `χ > m` into `∀ t : ℝ, ∃ v ∈ V, distInt (t * (v : ℝ)) < 1 / (m : ℝ)` via `m`-bin
     fractional-part coloring of `((t / 8) * 9^a) mod 1`
   (`exists_primitive_sumFree_sidon_maxLoneliness_lt`,
   `exists_primitive_sumFree_sidon_tuple_maxLonelinessAtMost`).
-/

namespace TruthMines.LonelyRunnerQuasirandomSidon

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap

/-- A finite set `V ⊆ ℕ` is **strictly sum-free** if `x + y ∉ V` for all `x, y ∈ V` (including
`x = y`, so `2x ∉ V` as well). -/
def IsSumFreeFinset (V : Finset ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x + y ∉ V

/-! ### Blanche Descartes's deterministic `C₃, C₄`-free high-chromatic graph family -/

private structure GirthFiveWitness (m : ℕ) where
  V : Type
  instFintype : Fintype V
  instDecEq : DecidableEq V
  adj : V → V → Prop
  instDecAdj : DecidableRel adj
  symm : ∀ {x y : V}, adj x y → adj y x
  loopless : ∀ x : V, ¬ adj x x
  has_edge : ∃ x y : V, adj x y
  no_C3 : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c → adj a b → adj b c → ¬ adj a c
  no_C4 : ∀ {a b c d : V},
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      adj a b → adj b c → adj c d → ¬ adj d a
  no_coloring : ∀ col : V → Fin m, ∃ x y : V, adj x y ∧ col x = col y

attribute [instance] GirthFiveWitness.instFintype
attribute [instance] GirthFiveWitness.instDecEq
attribute [instance] GirthFiveWitness.instDecAdj

private lemma exists_fiber_card_gt {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : α → β) {n : ℕ} (hcard : Fintype.card β * n < Fintype.card α) :
    ∃ b : β, n < (Finset.univ.filter (fun a : α ↦ f a = b)).card := by
  by_contra h
  have hle : ∀ b ∈ (Finset.univ : Finset β),
      (Finset.univ.filter (fun a : α ↦ f a = b)).card ≤ n := by
    intro b _
    have hb : ¬ (n < (Finset.univ.filter (fun a : α ↦ f a = b)).card) := fun hgt ↦ h ⟨b, hgt⟩
    omega
  have hsum : ∑ b : β, (Finset.univ.filter (fun a : α ↦ f a = b)).card = Fintype.card α := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.biUnion Finset.univ
          (fun b : β ↦ Finset.univ.filter (fun a : α ↦ f a = b)) = Finset.univ := by
        ext a
        simp
      rw [huniv, Finset.card_univ]
    · intro b₁ _ b₂ _ hne s hs₁ hs₂ a ha
      have h1 := (Finset.mem_filter.mp (hs₁ ha)).2
      have h2 := (Finset.mem_filter.mp (hs₂ ha)).2
      exact False.elim (hne (h1.symm.trans h2))
  have hbound := Finset.sum_le_sum hle
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hbound
  omega

private def girthFiveBase : GirthFiveWitness 1 where
  V := Bool
  instFintype := inferInstance
  instDecEq := inferInstance
  adj x y := x ≠ y
  instDecAdj := inferInstance
  symm h := h.symm
  loopless x h := h rfl
  has_edge := ⟨false, true, by decide⟩
  no_C3 := by
    intro a b c hab hbc hac _ _ _
    cases a <;> cases b <;> cases c <;>
      first | exact hab rfl | exact hbc rfl | exact hac rfl
  no_C4 := by
    intro a b c _ hab hac _ hbc _ _ _ _ _ _
    cases a <;> cases b <;> cases c <;>
      first | exact hab rfl | exact hbc rfl | exact hac rfl
  no_coloring := by
    intro col
    refine ⟨false, true, by decide, ?_⟩
    exact Subsingleton.elim (col false) (col true)

private def descartesAdj {V : Type} {N : ℕ} (adj : V → V → Prop) :
    Fin N ⊕ ({f : V → Fin N // Function.Injective f} × V) →
    Fin N ⊕ ({f : V → Fin N // Function.Injective f} × V) → Prop
  | Sum.inl _, Sum.inl _ => False
  | Sum.inl u, Sum.inr (t, x) => u = t.1 x
  | Sum.inr (t, x), Sum.inl u => u = t.1 x
  | Sum.inr (t₁, x₁), Sum.inr (t₂, x₂) => t₁ = t₂ ∧ adj x₁ x₂

private instance descartesAdjDecidable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ}
    (adj : V → V → Prop) [DecidableRel adj] :
    DecidableRel (descartesAdj (N := N) adj) := by
  intro p q
  cases p with
  | inl u₁ =>
    cases q with
    | inl u₂ =>
      dsimp [descartesAdj]
      infer_instance
    | inr tx =>
      rcases tx with ⟨t, x⟩
      dsimp [descartesAdj]
      infer_instance
  | inr tx₁ =>
    rcases tx₁ with ⟨t₁, x₁⟩
    cases q with
    | inl u =>
      dsimp [descartesAdj]
      infer_instance
    | inr tx₂ =>
      rcases tx₂ with ⟨t₂, x₂⟩
      dsimp [descartesAdj]
      infer_instance

private lemma descartesAdj_no_single_inl {V : Type} {N : ℕ} {adj : V → V → Prop}
    {u : Fin N}
    {q₁ q₂ q₃ : {f : V → Fin N // Function.Injective f} × V}
    (hne : Sum.inr (α := Fin N) q₁ ≠ Sum.inr q₃)
    (h1 : descartesAdj adj (Sum.inl u) (Sum.inr q₁))
    (h2 : descartesAdj adj (Sum.inr q₁) (Sum.inr q₂))
    (h3 : descartesAdj adj (Sum.inr q₂) (Sum.inr q₃))
    (h4 : descartesAdj adj (Sum.inr q₃) (Sum.inl u)) : False := by
  rcases q₁ with ⟨t₁, x₁⟩
  rcases q₂ with ⟨t₂, x₂⟩
  rcases q₃ with ⟨t₃, x₃⟩
  dsimp [descartesAdj] at h1 h2 h3 h4
  have ht : t₁ = t₃ := h2.1.trans h3.1
  subst ht
  have hx : x₁ = x₃ := t₁.2 (h1.symm.trans h4)
  subst hx
  exact hne rfl

private def girthFiveStep {m : ℕ} (hm : 1 ≤ m) (G : GirthFiveWitness m) :
    GirthFiveWitness (m + 1) := by
  let n : ℕ := Fintype.card G.V
  let N : ℕ := (m + 1) * n + 1
  let T := {f : G.V → Fin N // Function.Injective f}
  let V' := Fin N ⊕ (T × G.V)
  let adj' : V' → V' → Prop := descartesAdj G.adj
  have hsymm : ∀ {p q : V'}, adj' p q → adj' q p := by
    intro p q hpq
    cases p with
    | inl u₁ =>
      cases q with
      | inl u₂ => exact False.elim hpq
      | inr tx => rcases tx with ⟨t, x⟩; exact hpq
    | inr tx₁ =>
      rcases tx₁ with ⟨t₁, x₁⟩
      cases q with
      | inl u => exact hpq
      | inr tx₂ =>
        rcases tx₂ with ⟨t₂, x₂⟩
        exact ⟨hpq.1.symm, G.symm hpq.2⟩
  have hloopless : ∀ p : V', ¬ adj' p p := by
    intro p hp
    cases p with
    | inl u => exact hp
    | inr tx =>
      rcases tx with ⟨t, x⟩
      exact G.loopless x hp.2
  have hex_T : Nonempty T := by
    let eV : G.V ≃ Fin n := Fintype.equivFin G.V
    have hn_le_N : n ≤ N := by
      dsimp [N]
      have : 1 * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
      omega
    let f₀ : G.V → Fin N := fun x ↦ ⟨(eV x).1, lt_of_lt_of_le (eV x).2 hn_le_N⟩
    have hf₀ : Function.Injective f₀ := by
      intro x y hxy
      have hfin : eV x = eV y := Fin.ext (Fin.mk.inj hxy)
      exact eV.injective hfin
    exact ⟨⟨f₀, hf₀⟩⟩
  have hhas_edge : ∃ p q : V', adj' p q := by
    rcases hex_T with ⟨t₀⟩
    rcases G.has_edge with ⟨x₀, y₀, hxy₀⟩
    exact ⟨Sum.inr (t₀, x₀), Sum.inr (t₀, y₀), ⟨rfl, hxy₀⟩⟩
  have hno_C3 : ∀ {a b c : V'}, a ≠ b → b ≠ c → a ≠ c →
      adj' a b → adj' b c → ¬ adj' a c := by
    intro a b c hab hbc hac h12 h23 h13
    cases a with
    | inl u =>
      cases b with
      | inl _ => exact h12
      | inr q₁ =>
        cases c with
        | inl _ => exact h13
        | inr q₂ =>
          rcases q₁ with ⟨t₁, x₁⟩
          rcases q₂ with ⟨t₂, x₂⟩
          dsimp [adj', descartesAdj] at h12 h23 h13
          rcases h23 with ⟨rfl, _⟩
          have hx : x₁ = x₂ := t₁.2 (h12.symm.trans h13)
          subst hx
          exact hbc rfl
    | inr q₁ =>
      cases b with
      | inl u =>
        cases c with
        | inl _ => exact h23
        | inr q₃ =>
          rcases q₁ with ⟨t₁, x₁⟩
          rcases q₃ with ⟨t₃, x₃⟩
          dsimp [adj', descartesAdj] at h12 h23 h13
          rcases h13 with ⟨rfl, _⟩
          have hx : x₁ = x₃ := t₁.2 (h12.symm.trans h23)
          subst hx
          exact hac rfl
      | inr q₂ =>
        cases c with
        | inl u =>
          rcases q₁ with ⟨t₁, x₁⟩
          rcases q₂ with ⟨t₂, x₂⟩
          dsimp [adj', descartesAdj] at h12 h23 h13
          rcases h12 with ⟨rfl, _⟩
          have hx : x₁ = x₂ := t₁.2 (h13.symm.trans h23)
          subst hx
          exact hab rfl
        | inr q₃ =>
          rcases q₁ with ⟨t₁, x₁⟩
          rcases q₂ with ⟨t₂, x₂⟩
          rcases q₃ with ⟨t₃, x₃⟩
          dsimp [adj', descartesAdj] at h12 h23 h13
          rcases h12 with ⟨rfl, hx12⟩
          rcases h23 with ⟨rfl, hx23⟩
          exact G.no_C3
            (fun h ↦ hab (by rw [h]))
            (fun h ↦ hbc (by rw [h]))
            (fun h ↦ hac (by rw [h]))
            hx12 hx23 h13.2
  have hno_C4 : ∀ {a b c d : V'},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        adj' a b → adj' b c → adj' c d → ¬ adj' d a := by
    intro a b c d hab hac had hbc hbd hcd h12 h23 h34 h41
    cases a with
    | inl u =>
      cases b with
      | inl _ => exact h12
      | inr q₁ =>
        cases d with
        | inl _ => exact h41
        | inr q₃ =>
          cases c with
          | inl w =>
            rcases q₁ with ⟨t₁, x₁⟩
            dsimp [adj', descartesAdj] at h12 h23
            have huw : u = w := h12.trans h23.symm
            subst huw
            exact hac rfl
          | inr q₂ =>
            exact descartesAdj_no_single_inl hbd h12 h23 h34 h41
    | inr q₀ =>
      cases c with
      | inl u =>
        cases b with
        | inl _ => exact h23
        | inr q₁ =>
          cases d with
          | inl _ => exact h34
          | inr q₃ =>
            exact descartesAdj_no_single_inl hbd.symm h34 h41 h12 h23
      | inr q₂ =>
        cases b with
        | inl u =>
          cases d with
          | inl w =>
            rcases q₀ with ⟨t₀, x₀⟩
            dsimp [adj', descartesAdj] at h12 h41
            have huw : u = w := h12.trans h41.symm
            subst huw
            exact hbd rfl
          | inr q₃ =>
            exact descartesAdj_no_single_inl hac.symm h23 h34 h41 h12
        | inr q₁ =>
          cases d with
          | inl u =>
            exact descartesAdj_no_single_inl hac h41 h12 h23 h34
          | inr q₃ =>
            rcases q₀ with ⟨t₀, x₀⟩
            rcases q₁ with ⟨t₁, x₁⟩
            rcases q₂ with ⟨t₂, x₂⟩
            rcases q₃ with ⟨t₃, x₃⟩
            dsimp [adj', descartesAdj] at h12 h23 h34 h41
            rcases h12 with ⟨rfl, hx01⟩
            rcases h23 with ⟨rfl, hx12⟩
            rcases h34 with ⟨rfl, hx23⟩
            exact G.no_C4
              (fun h ↦ hab (by rw [h]))
              (fun h ↦ hac (by rw [h]))
              (fun h ↦ had (by rw [h]))
              (fun h ↦ hbc (by rw [h]))
              (fun h ↦ hbd (by rw [h]))
              (fun h ↦ hcd (by rw [h]))
              hx01 hx12 hx23 h41.2
  have hno_col : ∀ col : V' → Fin (m + 1), ∃ p q : V', adj' p q ∧ col p = col q := by
    intro col
    have hcard_lt : Fintype.card (Fin (m + 1)) * n < Fintype.card (Fin N) := by
      simp only [Fintype.card_fin, N]
      omega
    rcases exists_fiber_card_gt (fun u : Fin N ↦ col (Sum.inl u)) hcard_lt with ⟨k₀, hk₀⟩
    let F : Finset (Fin N) := Finset.univ.filter (fun u : Fin N ↦ col (Sum.inl u) = k₀)
    have hn_le_F : n ≤ F.card := le_of_lt hk₀
    let eV : G.V ≃ Fin n := Fintype.equivFin G.V
    let eF : Fin F.card ↪o Fin N := F.orderEmbOfFin rfl
    let f : G.V → Fin N := fun x ↦ eF ⟨(eV x).1, lt_of_lt_of_le (eV x).2 hn_le_F⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h1 : (⟨(eV x).1, lt_of_lt_of_le (eV x).2 hn_le_F⟩ : Fin F.card) =
          ⟨(eV y).1, lt_of_lt_of_le (eV y).2 hn_le_F⟩ := eF.injective hxy
      exact eV.injective (Fin.ext (Fin.mk.inj h1))
    have hf_col : ∀ x : G.V, col (Sum.inl (f x)) = k₀ := by
      intro x
      have hmem : f x ∈ F := Finset.orderEmbOfFin_mem F rfl _
      exact (Finset.mem_filter.mp hmem).2
    let t : T := ⟨f, hf_inj⟩
    by_cases hex : ∃ x : G.V, col (Sum.inr (t, x)) = k₀
    · rcases hex with ⟨x, hx⟩
      refine ⟨Sum.inl (f x), Sum.inr (t, x), rfl, ?_⟩
      rw [hf_col x, hx]
    · have hne : ∀ x : G.V, col (Sum.inr (t, x)) ≠ k₀ := fun x hx ↦ hex ⟨x, hx⟩
      let shrink : (c : Fin (m + 1)) → c ≠ k₀ → Fin m := fun c hc ↦
        if hlt : c.1 < k₀.1 then
          ⟨c.1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₀.2)⟩
        else
          ⟨c.1 - 1, by
            have hc_lt := c.2
            have hne_val : c.1 ≠ k₀.1 := fun h ↦ hc (Fin.ext h)
            omega⟩
      have hshrink_inj : ∀ {c₁ c₂ : Fin (m + 1)} (h₁ : c₁ ≠ k₀) (h₂ : c₂ ≠ k₀),
          shrink c₁ h₁ = shrink c₂ h₂ → c₁ = c₂ := by
        intro c₁ c₂ h₁ h₂ heq
        have hval := congrArg Fin.val heq
        dsimp [shrink] at hval
        have hne₁ : c₁.1 ≠ k₀.1 := fun h ↦ h₁ (Fin.ext h)
        have hne₂ : c₂.1 ≠ k₀.1 := fun h ↦ h₂ (Fin.ext h)
        by_cases hc₁ : c₁.1 < k₀.1 <;> by_cases hc₂ : c₂.1 < k₀.1 <;>
          simp only [hc₁, hc₂, ↓reduceDIte] at hval <;>
          exact Fin.ext (by omega)
      rcases G.no_coloring (fun x : G.V ↦ shrink (col (Sum.inr (t, x))) (hne x)) with
        ⟨x, y, hxy, hcol_xy⟩
      refine ⟨Sum.inr (t, x), Sum.inr (t, y), ⟨rfl, hxy⟩, ?_⟩
      exact hshrink_inj (hne x) (hne y) hcol_xy
  exact
    { V := V'
      instFintype := inferInstance
      instDecEq := inferInstance
      adj := adj'
      instDecAdj := inferInstance
      symm := hsymm
      loopless := hloopless
      has_edge := hhas_edge
      no_C3 := hno_C3
      no_C4 := hno_C4
      no_coloring := hno_col }

private def girthFiveFamily : (m : ℕ) → (1 ≤ m) → GirthFiveWitness m
  | 0, hm => False.elim (by omega)
  | 1, _ => girthFiveBase
  | k + 2, _ => girthFiveStep (by omega : 1 ≤ k + 1) (girthFiveFamily (k + 1) (by omega))

private lemma exists_fin_girthFive_graph (m : ℕ) (hm : 1 ≤ m) :
    ∃ (K : ℕ) (hK : 2 ≤ K) (adj : Fin K → Fin K → Prop) (_ : DecidableRel adj),
      (∀ {u v : Fin K}, adj u v → adj v u) ∧
      (∀ u : Fin K, ¬ adj u u) ∧
      adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (∀ {a b c : Fin K}, a ≠ b → b ≠ c → a ≠ c → adj a b → adj b c → ¬ adj a c) ∧
      (∀ {a b c d : Fin K},
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          adj a b → adj b c → adj c d → ¬ adj d a) ∧
      (∀ col : Fin K → Fin m, ∃ u v : Fin K, adj u v ∧ col u = col v) := by
  let G := girthFiveFamily m hm
  rcases G.has_edge with ⟨x₀, y₀, hxy₀⟩
  have hxy_ne : x₀ ≠ y₀ := fun h ↦ G.loopless x₀ (h ▸ hxy₀)
  let K : ℕ := Fintype.card G.V
  let e₀ : G.V ≃ Fin K := Fintype.equivFin G.V
  have hK : 2 ≤ K := by
    have hne_fin : e₀ x₀ ≠ e₀ y₀ := fun h ↦ hxy_ne (e₀.injective h)
    have hlt₀ := (e₀ x₀).2
    have hlt₁ := (e₀ y₀).2
    have hne_val : (e₀ x₀).1 ≠ (e₀ y₀).1 := fun h ↦ hne_fin (Fin.ext h)
    omega
  let z₀ : Fin K := ⟨0, by omega⟩
  let z₁ : Fin K := ⟨1, by omega⟩
  have hz₀₁ : z₀ ≠ z₁ := fun h ↦ by have := Fin.mk.inj h; omega
  let π₁ : Equiv.Perm (Fin K) := Equiv.swap (e₀ x₀) z₀
  have hπ₁_x₀ : π₁ (e₀ x₀) = z₀ := Equiv.swap_apply_left (e₀ x₀) z₀
  have hπ₁_y₀_ne : π₁ (e₀ y₀) ≠ z₀ := by
    intro h
    have := π₁.injective (h.trans hπ₁_x₀.symm)
    exact hxy_ne (e₀.injective this.symm)
  let π₂ : Equiv.Perm (Fin K) := Equiv.swap (π₁ (e₀ y₀)) z₁
  have hπ₂_z₀ : π₂ z₀ = z₀ := Equiv.swap_apply_of_ne_of_ne hπ₁_y₀_ne.symm hz₀₁
  let e : G.V ≃ Fin K := e₀.trans (π₁.trans π₂)
  have he_x₀ : e x₀ = z₀ := by
    dsimp [e]
    rw [hπ₁_x₀, hπ₂_z₀]
  have he_y₀ : e y₀ = z₁ := by
    dsimp [e, π₂]
    exact Equiv.swap_apply_left (π₁ (e₀ y₀)) z₁
  let adj : Fin K → Fin K → Prop := fun u v ↦ G.adj (e.symm u) (e.symm v)
  let instDec : DecidableRel adj := fun u v ↦ G.instDecAdj (e.symm u) (e.symm v)
  refine ⟨K, hK, adj, instDec, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact G.symm huv
  · intro u
    exact G.loopless (e.symm u)
  · dsimp [adj]
    have hx : e.symm z₀ = x₀ := e.symm_apply_eq.mpr he_x₀.symm
    have hy : e.symm z₁ = y₀ := e.symm_apply_eq.mpr he_y₀.symm
    change G.adj (e.symm z₀) (e.symm z₁)
    rw [hx, hy]
    exact hxy₀
  · intro a b c hab hbc hac h12 h23
    exact G.no_C3
      (fun h ↦ hab (e.symm.injective h))
      (fun h ↦ hbc (e.symm.injective h))
      (fun h ↦ hac (e.symm.injective h))
      h12 h23
  · intro a b c d hab hac had hbc hbd hcd h12 h23 h34
    exact G.no_C4
      (fun h ↦ hab (e.symm.injective h))
      (fun h ↦ hac (e.symm.injective h))
      (fun h ↦ had (e.symm.injective h))
      (fun h ↦ hbc (e.symm.injective h))
      (fun h ↦ hbd (e.symm.injective h))
      (fun h ↦ hcd (e.symm.injective h))
      h12 h23 h34
  · intro col
    rcases G.no_coloring (fun x ↦ col (e x)) with ⟨x, y, hxy, hcol⟩
    refine ⟨e x, e y, ?_, hcol⟩
    dsimp [adj]
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hxy

/-! ### Balanced base-`9` uniqueness and edge-difference speed sets -/

private lemma balanced_base9_eq_zero :
    ∀ {K : ℕ} (c : Fin K → ℤ),
      (∀ i : Fin K, -4 ≤ c i ∧ c i ≤ 4) →
      (∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ)) = 0 →
      ∀ i : Fin K, c i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | K + 1, c, hb, hsum, i => by
    rw [Fin.sum_univ_succ] at hsum
    have htail : ∑ j : Fin K, c j.succ * (9 : ℤ) ^ (j.succ : ℕ) =
        9 * (∑ j : Fin K, c j.succ * (9 : ℤ) ^ (j : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hval : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
      rw [hval, pow_succ']
      ring
    have h0_val : ((0 : Fin (K + 1)) : ℕ) = 0 := rfl
    rw [h0_val, pow_zero, mul_one, htail] at hsum
    let S : ℤ := ∑ j : Fin K, c j.succ * (9 : ℤ) ^ (j : ℕ)
    change c 0 + 9 * S = 0 at hsum
    have hb0 := hb 0
    have hc0 : c 0 = 0 := by omega
    have hS0 : S = 0 := by omega
    have hsucc : ∀ j : Fin K, c j.succ = 0 :=
      balanced_base9_eq_zero (fun j ↦ c j.succ) (fun j ↦ hb j.succ) hS0
    refine Fin.cases hc0 (fun j ↦ hsucc j) i

private def basisDelta {K : ℕ} (u i : Fin K) : ℤ :=
  if i = u then 1 else 0

private lemma basisDelta_bounds {K : ℕ} (u i : Fin K) :
    0 ≤ basisDelta u i ∧ basisDelta u i ≤ 1 := by
  unfold basisDelta
  split_ifs <;> omega

private lemma basisDelta_self {K : ℕ} (u : Fin K) : basisDelta u u = 1 := by
  simp [basisDelta]

private lemma basisDelta_of_ne {K : ℕ} {u i : Fin K} (h : i ≠ u) : basisDelta u i = 0 := by
  simp [basisDelta, h]

private lemma sum_basisDelta_mul_pow9 {K : ℕ} (u : Fin K) :
    ∑ i : Fin K, basisDelta u i * (9 : ℤ) ^ (i : ℕ) = (9 : ℤ) ^ (u : ℕ) := by
  unfold basisDelta
  simp [ite_mul]

/-- Base-`9` difference speed `(9^b - 9^a) / 8` associated to a directed edge `a < b`. -/
def edgeSpeed (a b : ℕ) : ℕ :=
  (9 ^ b - 9 ^ a) / 8

private lemma eight_dvd_pow9_sub_one : ∀ n : ℕ, 8 ∣ 9 ^ n - 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    rcases eight_dvd_pow9_sub_one n with ⟨k, hk⟩
    refine ⟨9 * k + 1, ?_⟩
    have hpos : 1 ≤ 9 ^ n := Nat.one_le_pow n 9 (by norm_num)
    rw [pow_succ']
    omega

private lemma eight_mul_edgeSpeed {a b : ℕ} (hab : a ≤ b) :
    8 * edgeSpeed a b = 9 ^ b - 9 ^ a := by
  have h1a : 1 ≤ 9 ^ a := Nat.one_le_pow a 9 (by norm_num)
  have hab9 : 9 ^ a ≤ 9 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hdiff : 9 ^ b - 9 ^ a = (9 ^ b - 1) - (9 ^ a - 1) := by omega
  have hdvd : 8 ∣ 9 ^ b - 9 ^ a := by
    rw [hdiff]
    exact Nat.dvd_sub (eight_dvd_pow9_sub_one b) (eight_dvd_pow9_sub_one a)
  exact Nat.mul_div_cancel' hdvd

private lemma eight_mul_edgeSpeed_int {a b : ℕ} (hab : a ≤ b) :
    8 * (edgeSpeed a b : ℤ) = (9 : ℤ) ^ b - (9 : ℤ) ^ a := by
  have hnat := eight_mul_edgeSpeed hab
  have hab9 : 9 ^ a ≤ 9 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hcast : ((8 * edgeSpeed a b : ℕ) : ℤ) = ((9 ^ b - 9 ^ a : ℕ) : ℤ) := by rw [hnat]
  rw [Nat.cast_mul, Nat.cast_sub hab9] at hcast
  simpa using hcast

private lemma edgeSpeed_pos {a b : ℕ} (hab : a < b) : 1 ≤ edgeSpeed a b := by
  have h1a : 1 ≤ 9 ^ a := Nat.one_le_pow a 9 (by norm_num)
  have hab1 : 9 ^ (a + 1) ≤ 9 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hpow : 9 ^ (a + 1) = 9 * 9 ^ a := pow_succ' 9 a
  have hmul := eight_mul_edgeSpeed (le_of_lt hab)
  omega

private lemma edgeSpeed_zero_one : edgeSpeed 0 1 = 1 := by
  unfold edgeSpeed
  norm_num

private lemma edgeSpeed_inj {K : ℕ} {e₁ e₂ : Fin K × Fin K}
    (h₁ : e₁.1 < e₁.2) (h₂ : e₂.1 < e₂.2)
    (heq : edgeSpeed (e₁.1 : ℕ) (e₁.2 : ℕ) = edgeSpeed (e₂.1 : ℕ) (e₂.2 : ℕ)) :
    e₁ = e₂ := by
  have hint : 8 * (edgeSpeed (e₁.1 : ℕ) (e₁.2 : ℕ) : ℤ) =
      8 * (edgeSpeed (e₂.1 : ℕ) (e₂.2 : ℕ) : ℤ) := by rw [heq]
  rw [eight_mul_edgeSpeed_int (Fin.le_of_lt h₁), eight_mul_edgeSpeed_int (Fin.le_of_lt h₂)] at hint
  rw [← sum_basisDelta_mul_pow9 e₁.2, ← sum_basisDelta_mul_pow9 e₁.1,
    ← sum_basisDelta_mul_pow9 e₂.2, ← sum_basisDelta_mul_pow9 e₂.1] at hint
  let c : Fin K → ℤ := fun i ↦
    (basisDelta e₁.2 i + basisDelta e₂.1 i) - (basisDelta e₁.1 i + basisDelta e₂.2 i)
  have hsum0 : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) = 0 := by
    have hexp : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) =
        ((∑ i : Fin K, basisDelta e₁.2 i * (9 : ℤ) ^ (i : ℕ)) -
          (∑ i : Fin K, basisDelta e₁.1 i * (9 : ℤ) ^ (i : ℕ))) -
        ((∑ i : Fin K, basisDelta e₂.2 i * (9 : ℤ) ^ (i : ℕ)) -
          (∑ i : Fin K, basisDelta e₂.1 i * (9 : ℤ) ^ (i : ℕ))) := by
      simp only [c, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hexp, hint, sub_self]
  have hb : ∀ i : Fin K, -4 ≤ c i ∧ c i ≤ 4 := by
    intro i
    have b1 := basisDelta_bounds e₁.2 i
    have b2 := basisDelta_bounds e₂.1 i
    have b3 := basisDelta_bounds e₁.1 i
    have b4 := basisDelta_bounds e₂.2 i
    dsimp [c]
    omega
  have hc0 := balanced_base9_eq_zero c hb hsum0
  have hrel : ∀ i : Fin K,
      basisDelta e₁.2 i + basisDelta e₂.1 i = basisDelta e₁.1 i + basisDelta e₂.2 i :=
    fun i ↦ sub_eq_zero.mp (hc0 i)
  have hb_eq : e₁.2 = e₂.2 := by
    by_contra hb_ne
    have h_at_b1 := hrel e₁.2
    rw [basisDelta_self, basisDelta_of_ne (ne_of_gt h₁), basisDelta_of_ne hb_ne] at h_at_b1
    have := (basisDelta_bounds e₂.1 e₁.2).1
    omega
  have ha_eq : e₁.1 = e₂.1 := by
    by_contra ha_ne
    have h_at_a1 := hrel e₁.1
    rw [hb_eq, basisDelta_self, basisDelta_of_ne (ne_of_lt (hb_eq ▸ h₁)),
      basisDelta_of_ne ha_ne] at h_at_a1
    have := (basisDelta_bounds e₁.2 e₁.1).1
    omega
  exact Prod.ext ha_eq hb_eq

private lemma sidon_no_disjoint_shared_top {K : ℕ} {adj : Fin K → Fin K → Prop}
    (hsymm : ∀ {u v : Fin K}, adj u v → adj v u)
    (hno_C4 : ∀ {a b c d : Fin K},
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        adj a b → adj b c → adj c d → ¬ adj d a)
    {e₁ e₂ e₃ e₄ : Fin K × Fin K}
    (h₁ : e₁.1 < e₁.2 ∧ adj e₁.1 e₁.2)
    (h₂ : e₂.1 < e₂.2 ∧ adj e₂.1 e₂.2)
    (h₃ : e₃.1 < e₃.2 ∧ adj e₃.1 e₃.2)
    (h₄ : e₄.1 < e₄.2 ∧ adj e₄.1 e₄.2)
    (hne₁₃ : e₁ ≠ e₃) (hne₂₃ : e₂ ≠ e₃)
    (htop : e₁.2 = e₃.2)
    (hrel : ∀ i : Fin K,
      basisDelta e₁.2 i + basisDelta e₂.2 i + basisDelta e₃.1 i + basisDelta e₄.1 i =
        basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₃.2 i + basisDelta e₄.2 i) :
    False := by
  have hrel3 : ∀ i : Fin K,
      basisDelta e₂.2 i + basisDelta e₃.1 i + basisDelta e₄.1 i =
        basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₄.2 i := by
    intro i
    have hi := hrel i
    rw [htop] at hi
    linarith
  have ha₁₃ : e₁.1 ≠ e₃.1 := fun ha ↦ hne₁₃ (Prod.ext ha htop)
  have h_a1 : e₁.1 = e₂.2 ∨ e₁.1 = e₄.1 := by
    by_contra hnot
    have h1 : e₁.1 ≠ e₂.2 := fun h ↦ hnot (Or.inl h)
    have h2 : e₁.1 ≠ e₄.1 := fun h ↦ hnot (Or.inr h)
    have hi := hrel3 e₁.1
    rw [basisDelta_self, basisDelta_of_ne h1, basisDelta_of_ne ha₁₃, basisDelta_of_ne h2] at hi
    have := (basisDelta_bounds e₂.1 e₁.1).1
    have := (basisDelta_bounds e₄.2 e₁.1).1
    omega
  have h_a3 : e₃.1 = e₂.1 ∨ e₃.1 = e₄.2 := by
    by_contra hnot
    have h1 : e₃.1 ≠ e₂.1 := fun h ↦ hnot (Or.inl h)
    have h2 : e₃.1 ≠ e₄.2 := fun h ↦ hnot (Or.inr h)
    have hi := hrel3 e₃.1
    rw [basisDelta_self, basisDelta_of_ne ha₁₃.symm, basisDelta_of_ne h1,
      basisDelta_of_ne h2] at hi
    have := (basisDelta_bounds e₂.2 e₃.1).1
    have := (basisDelta_bounds e₄.1 e₃.1).1
    omega
  rcases h_a1 with ha₁_b₂ | ha₁_a₄
  · rcases h_a3 with ha₃_a₂ | ha₃_b₄
    · -- `e₁.1 = e₂.2` and `e₃.1 = e₂.1` implies `e₄.1 = e₄.2`, impossible since `e₄.1 < e₄.2`
      have hi := hrel3 e₄.1
      have heq4 : basisDelta e₄.1 e₄.1 = basisDelta e₄.2 e₄.1 := by
        rw [ha₁_b₂, ha₃_a₂] at hi
        linarith
      rw [basisDelta_self, basisDelta_of_ne (ne_of_lt h₄.1)] at heq4
      omega
    · -- `e₁.1 = e₂.2` and `e₃.1 = e₄.2` implies `e₄.1 = e₂.1`, forming a `C₄` `(e₂.1, e₂.2, e₁.2, e₄.2)`
      have ha₄_a₂ : e₄.1 = e₂.1 := by
        by_contra hne
        have hi := hrel3 e₄.1
        rw [ha₁_b₂, ha₃_b₄] at hi
        have heq2 : basisDelta e₄.1 e₄.1 = basisDelta e₂.1 e₄.1 := by linarith
        rw [basisDelta_self, basisDelta_of_ne hne] at heq2
        omega
      -- Vertices `e₂.1 < e₂.2 < e₁.2` and `e₂.1 < e₄.2 < e₁.2` with `e₂.2 ≠ e₄.2`
      have h_lt1 : e₂.1 < e₂.2 := h₂.1
      have h_lt2 : e₂.2 < e₁.2 := ha₁_b₂ ▸ h₁.1
      have h_lt3 : e₂.1 < e₄.2 := ha₄_a₂ ▸ h₄.1
      have h_lt4 : e₄.2 < e₁.2 := htop ▸ (ha₃_b₄ ▸ h₃.1)
      have hb₂_ne_b₄ : e₂.2 ≠ e₄.2 := by
        rw [← ha₁_b₂, ← ha₃_b₄]
        exact ha₁₃
      exact hno_C4
        (ne_of_lt h_lt1)
        (ne_of_lt (lt_trans h_lt1 h_lt2))
        (ne_of_lt h_lt3)
        (ne_of_lt h_lt2)
        hb₂_ne_b₄
        (ne_of_gt h_lt4)
        h₂.2
        (ha₁_b₂ ▸ h₁.2)
        (hsymm (htop ▸ (ha₃_b₄ ▸ h₃.2)))
        (hsymm (ha₄_a₂ ▸ h₄.2))
  · rcases h_a3 with ha₃_a₂ | ha₃_b₄
    · -- `e₁.1 = e₄.1` and `e₃.1 = e₂.1` implies `e₂.2 = e₄.2`, forming a `C₄` `(e₁.1, e₁.2, e₂.1, e₂.2)`
      have hb₂_b₄ : e₂.2 = e₄.2 := by
        by_contra hne
        have hi := hrel3 e₂.2
        rw [ha₁_a₄, ha₃_a₂] at hi
        have heq2 : basisDelta e₂.2 e₂.2 = basisDelta e₄.2 e₂.2 := by linarith
        rw [basisDelta_self, basisDelta_of_ne hne] at heq2
        omega
      have hb₁_ne_b₂ : e₁.2 ≠ e₂.2 := by
        intro hb
        apply hne₂₃
        exact Prod.ext ha₃_a₂.symm (hb.symm.trans htop)
      have ha₁_lt_b₂ : e₁.1 < e₂.2 := by
        rw [ha₁_a₄, hb₂_b₄]
        exact h₄.1
      have ha₂_lt_b₁ : e₂.1 < e₁.2 := by
        rw [← ha₃_a₂, htop]
        exact h₃.1
      exact hno_C4
        (ne_of_lt h₁.1)
        (ha₃_a₂ ▸ ha₁₃)
        (ne_of_lt ha₁_lt_b₂)
        (ne_of_gt ha₂_lt_b₁)
        hb₁_ne_b₂
        (ne_of_lt h₂.1)
        h₁.2
        (hsymm (htop ▸ (ha₃_a₂ ▸ h₃.2)))
        h₂.2
        (hsymm (hb₂_b₄ ▸ (ha₁_a₄ ▸ h₄.2)))
    · -- `e₁.1 = e₄.1` and `e₃.1 = e₄.2` implies `e₂.2 = e₂.1`, impossible since `e₂.1 < e₂.2`
      have hi := hrel3 e₂.2
      have heq2 : basisDelta e₂.2 e₂.2 = basisDelta e₂.1 e₂.2 := by
        rw [ha₁_a₄, ha₃_b₄] at hi
        linarith
      rw [basisDelta_self, basisDelta_of_ne (ne_of_gt h₂.1)] at heq2
      omega

/-- **Negative Resolution of Perarnau–Serra Open Problem 10 for Sparse Primitive Strictly Sum-Free
Sidon (`B₂`) Sets**: for every integer `m ≥ 1`, there exists a finite set `V ⊆ ℕ` of positive
integer speeds such that:
1. `1 ∈ V` (hence `V` is primitive, `gcd(V) = 1`),
2. `V` is strictly sum-free (`∀ x ∈ V, ∀ y ∈ V, x + y ∉ V`),
3. `V` is a Sidon (`B₂`) set (`IsSidonFinset V`), and
4. `∀ t : ℝ, ∃ v ∈ V, distInt (t * (v : ℝ)) < 1 / (m : ℝ)`. -/
theorem exists_primitive_sumFree_sidon_maxLoneliness_lt (m : ℕ) (hm : 1 ≤ m) :
    ∃ V : Finset ℕ,
      (∀ v ∈ V, 1 ≤ v) ∧
      1 ∈ V ∧
      IsSumFreeFinset V ∧
      IsSidonFinset V ∧
      ∀ t : ℝ, ∃ v ∈ V, distInt (t * (v : ℝ)) < 1 / (m : ℝ) := by
  rcases exists_fin_girthFive_graph m hm with
    ⟨K, hK, adj, instDec, hsymm, hloopless, hadj01, hno_C3, hno_C4, hno_col⟩
  let _ : DecidableRel adj := instDec
  let E : Finset (Fin K × Fin K) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin K × Fin K ↦ p.1 < p.2 ∧ adj p.1 p.2)
  let φ : Fin K × Fin K → ℕ := fun e ↦ edgeSpeed (e.1 : ℕ) (e.2 : ℕ)
  let V : Finset ℕ := E.image φ
  have hφ_injOn : Set.InjOn φ (E : Set (Fin K × Fin K)) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := (Finset.mem_filter.mp he₁).2.1
    have h2 := (Finset.mem_filter.mp he₂).2.1
    exact edgeSpeed_inj h1 h2 heq
  -- (1) Positivity `1 ≤ v`
  have hpos : ∀ v ∈ V, 1 ≤ v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
    have hlt : (e.1 : ℕ) < (e.2 : ℕ) := (Finset.mem_filter.mp he).2.1
    exact edgeSpeed_pos hlt
  -- (2) Primitivity `1 ∈ V`
  have h1_mem : 1 ∈ V := by
    let e₀₁ : Fin K × Fin K := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have he₀₁ : e₀₁ ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        ?_, hadj01⟩
      show (0 : ℕ) < 1
      omega
    refine Finset.mem_image.mpr ⟨e₀₁, he₀₁, ?_⟩
    exact edgeSpeed_zero_one
  -- (3) Strict sum-freeness `IsSumFreeFinset V`
  have hsumFree : IsSumFreeFinset V := by
    intro x hx y hy hxy_mem
    rcases Finset.mem_image.mp hx with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨e₂, he₂, rfl⟩
    rcases Finset.mem_image.mp hxy_mem with ⟨e₃, he₃, heq⟩
    have h₁ := (Finset.mem_filter.mp he₁).2
    have h₂ := (Finset.mem_filter.mp he₂).2
    have h₃ := (Finset.mem_filter.mp he₃).2
    have hint : 8 * (φ e₁ : ℤ) + 8 * (φ e₂ : ℤ) = 8 * (φ e₃ : ℤ) := by
      have hcast : ((φ e₁ + φ e₂ : ℕ) : ℤ) = (φ e₃ : ℤ) := by exact_mod_cast heq.symm
      push_cast at hcast
      linarith
    dsimp [φ] at hint
    rw [eight_mul_edgeSpeed_int (Fin.le_of_lt h₁.1),
      eight_mul_edgeSpeed_int (Fin.le_of_lt h₂.1),
      eight_mul_edgeSpeed_int (Fin.le_of_lt h₃.1),
      ← sum_basisDelta_mul_pow9 e₁.2, ← sum_basisDelta_mul_pow9 e₁.1,
      ← sum_basisDelta_mul_pow9 e₂.2, ← sum_basisDelta_mul_pow9 e₂.1,
      ← sum_basisDelta_mul_pow9 e₃.2, ← sum_basisDelta_mul_pow9 e₃.1] at hint
    let c : Fin K → ℤ := fun i ↦
      (basisDelta e₁.2 i + basisDelta e₂.2 i + basisDelta e₃.1 i) -
        (basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₃.2 i)
    have hsum0 : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) = 0 := by
      have hexp : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) =
          (((∑ i : Fin K, basisDelta e₁.2 i * (9 : ℤ) ^ (i : ℕ)) -
            (∑ i : Fin K, basisDelta e₁.1 i * (9 : ℤ) ^ (i : ℕ))) +
           ((∑ i : Fin K, basisDelta e₂.2 i * (9 : ℤ) ^ (i : ℕ)) -
            (∑ i : Fin K, basisDelta e₂.1 i * (9 : ℤ) ^ (i : ℕ)))) -
          ((∑ i : Fin K, basisDelta e₃.2 i * (9 : ℤ) ^ (i : ℕ)) -
            (∑ i : Fin K, basisDelta e₃.1 i * (9 : ℤ) ^ (i : ℕ))) := by
        simp only [c, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hexp, hint, sub_self]
    have hb : ∀ i : Fin K, -4 ≤ c i ∧ c i ≤ 4 := by
      intro i
      have b1 := basisDelta_bounds e₁.2 i
      have b2 := basisDelta_bounds e₂.2 i
      have b3 := basisDelta_bounds e₃.1 i
      have b4 := basisDelta_bounds e₁.1 i
      have b5 := basisDelta_bounds e₂.1 i
      have b6 := basisDelta_bounds e₃.2 i
      dsimp [c]
      omega
    have hrel : ∀ i : Fin K,
        basisDelta e₁.2 i + basisDelta e₂.2 i + basisDelta e₃.1 i =
          basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₃.2 i :=
      fun i ↦ sub_eq_zero.mp (balanced_base9_eq_zero c hb hsum0 i)
    have hb₃_match : e₁.2 = e₃.2 ∨ e₂.2 = e₃.2 := by
      by_contra hnot
      have hn1 : e₃.2 ≠ e₁.2 := fun h ↦ hnot (Or.inl h.symm)
      have hn2 : e₃.2 ≠ e₂.2 := fun h ↦ hnot (Or.inr h.symm)
      have hi := hrel e₃.2
      rw [basisDelta_self, basisDelta_of_ne hn1, basisDelta_of_ne hn2,
        basisDelta_of_ne (ne_of_gt h₃.1)] at hi
      have := (basisDelta_bounds e₁.1 e₃.2).1
      have := (basisDelta_bounds e₂.1 e₃.2).1
      omega
    have ha₃_match : e₁.1 = e₃.1 ∨ e₂.1 = e₃.1 := by
      by_contra hnot
      have hn1 : e₃.1 ≠ e₁.1 := fun h ↦ hnot (Or.inl h.symm)
      have hn2 : e₃.1 ≠ e₂.1 := fun h ↦ hnot (Or.inr h.symm)
      have hi := hrel e₃.1
      rw [basisDelta_self, basisDelta_of_ne hn1, basisDelta_of_ne hn2,
        basisDelta_of_ne (ne_of_lt h₃.1)] at hi
      have := (basisDelta_bounds e₁.2 e₃.1).1
      have := (basisDelta_bounds e₂.2 e₃.1).1
      omega
    have hne₁₃ : e₁ ≠ e₃ := by
      intro h
      rw [h] at heq
      have h2_pos : 1 ≤ φ e₂ := edgeSpeed_pos h₂.1
      omega
    have hne₂₃ : e₂ ≠ e₃ := by
      intro h
      rw [h] at heq
      have h1_pos : 1 ≤ φ e₁ := edgeSpeed_pos h₁.1
      omega
    rcases hb₃_match with hb₁₃ | hb₂₃
    · rcases ha₃_match with ha₁₃ | ha₂₃
      · exact hne₁₃ (Prod.ext ha₁₃ hb₁₃)
      · have hb₂_a₁ : e₂.2 = e₁.1 := by
          by_contra hne
          have hi := hrel e₂.2
          rw [hb₁₃, ha₂₃] at hi
          have heq2 : basisDelta e₂.2 e₂.2 = basisDelta e₁.1 e₂.2 := by linarith
          rw [basisDelta_self, basisDelta_of_ne hne] at heq2
          omega
        -- Triangle `(e₃.1, e₂.2, e₃.2)` with `e₃.1 < e₂.2 < e₃.2`
        have hlt1 : e₃.1 < e₂.2 := ha₂₃ ▸ h₂.1
        have hlt2 : e₂.2 < e₃.2 := hb₁₃ ▸ (hb₂_a₁.symm ▸ h₁.1)
        exact hno_C3
          (ne_of_lt hlt1)
          (ne_of_lt hlt2)
          (ne_of_lt h₃.1)
          (ha₂₃ ▸ h₂.2)
          (hb₁₃ ▸ (hb₂_a₁.symm ▸ h₁.2))
          h₃.2
    · rcases ha₃_match with ha₁₃ | ha₂₃
      · have hb₁_a₂ : e₁.2 = e₂.1 := by
          by_contra hne
          have hi := hrel e₁.2
          rw [hb₂₃, ha₁₃] at hi
          have heq1 : basisDelta e₁.2 e₁.2 = basisDelta e₂.1 e₁.2 := by linarith
          rw [basisDelta_self, basisDelta_of_ne hne] at heq1
          omega
        -- Triangle `(e₃.1, e₁.2, e₃.2)` with `e₃.1 < e₁.2 < e₃.2`
        have hlt1 : e₃.1 < e₁.2 := ha₁₃ ▸ h₁.1
        have hlt2 : e₁.2 < e₃.2 := hb₂₃ ▸ (hb₁_a₂.symm ▸ h₂.1)
        exact hno_C3
          (ne_of_lt hlt1)
          (ne_of_lt hlt2)
          (ne_of_lt h₃.1)
          (ha₁₃ ▸ h₁.2)
          (hb₂₃ ▸ (hb₁_a₂.symm ▸ h₂.2))
          h₃.2
      · exact hne₂₃ (Prod.ext ha₂₃ hb₂₃)
  -- (4) Sidon (`B₂`) property `IsSidonFinset V`
  have hSidon : IsSidonFinset V := by
    intro v₁ hv₁ v₂ hv₂ v₃ hv₃ v₄ hv₄ heq
    rcases Finset.mem_image.mp hv₁ with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨e₂, he₂, rfl⟩
    rcases Finset.mem_image.mp hv₃ with ⟨e₃, he₃, rfl⟩
    rcases Finset.mem_image.mp hv₄ with ⟨e₄, he₄, rfl⟩
    by_cases h13 : e₁ = e₃
    · left
      rw [h13] at heq ⊢
      exact ⟨rfl, by omega⟩
    · by_cases h14 : e₁ = e₄
      · right
        rw [h14] at heq ⊢
        exact ⟨rfl, by omega⟩
      · by_cases h23 : e₂ = e₃
        · right
          rw [h23] at heq ⊢
          exact ⟨by omega, rfl⟩
        · by_cases h24 : e₂ = e₄
          · left
            rw [h24] at heq ⊢
            exact ⟨by omega, rfl⟩
          · exfalso
            have h₁ := (Finset.mem_filter.mp he₁).2
            have h₂ := (Finset.mem_filter.mp he₂).2
            have h₃ := (Finset.mem_filter.mp he₃).2
            have h₄ := (Finset.mem_filter.mp he₄).2
            have hint : 8 * (φ e₁ : ℤ) + 8 * (φ e₂ : ℤ) =
                8 * (φ e₃ : ℤ) + 8 * (φ e₄ : ℤ) := by
              have hcast : ((φ e₁ + φ e₂ : ℕ) : ℤ) = ((φ e₃ + φ e₄ : ℕ) : ℤ) := by
                exact_mod_cast heq
              push_cast at hcast
              linarith
            dsimp [φ] at hint
            rw [eight_mul_edgeSpeed_int (Fin.le_of_lt h₁.1),
              eight_mul_edgeSpeed_int (Fin.le_of_lt h₂.1),
              eight_mul_edgeSpeed_int (Fin.le_of_lt h₃.1),
              eight_mul_edgeSpeed_int (Fin.le_of_lt h₄.1),
              ← sum_basisDelta_mul_pow9 e₁.2, ← sum_basisDelta_mul_pow9 e₁.1,
              ← sum_basisDelta_mul_pow9 e₂.2, ← sum_basisDelta_mul_pow9 e₂.1,
              ← sum_basisDelta_mul_pow9 e₃.2, ← sum_basisDelta_mul_pow9 e₃.1,
              ← sum_basisDelta_mul_pow9 e₄.2, ← sum_basisDelta_mul_pow9 e₄.1] at hint
            let c : Fin K → ℤ := fun i ↦
              (basisDelta e₁.2 i + basisDelta e₂.2 i + basisDelta e₃.1 i + basisDelta e₄.1 i) -
                (basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₃.2 i + basisDelta e₄.2 i)
            have hsum0 : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) = 0 := by
              have hexp : ∑ i : Fin K, c i * (9 : ℤ) ^ (i : ℕ) =
                  (((∑ i : Fin K, basisDelta e₁.2 i * (9 : ℤ) ^ (i : ℕ)) -
                    (∑ i : Fin K, basisDelta e₁.1 i * (9 : ℤ) ^ (i : ℕ))) +
                   ((∑ i : Fin K, basisDelta e₂.2 i * (9 : ℤ) ^ (i : ℕ)) -
                    (∑ i : Fin K, basisDelta e₂.1 i * (9 : ℤ) ^ (i : ℕ)))) -
                  (((∑ i : Fin K, basisDelta e₃.2 i * (9 : ℤ) ^ (i : ℕ)) -
                    (∑ i : Fin K, basisDelta e₃.1 i * (9 : ℤ) ^ (i : ℕ))) +
                   ((∑ i : Fin K, basisDelta e₄.2 i * (9 : ℤ) ^ (i : ℕ)) -
                    (∑ i : Fin K, basisDelta e₄.1 i * (9 : ℤ) ^ (i : ℕ)))) := by
                simp only [c, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                ring
              rw [hexp, hint, sub_self]
            have hb : ∀ i : Fin K, -4 ≤ c i ∧ c i ≤ 4 := by
              intro i
              have b1 := basisDelta_bounds e₁.2 i
              have b2 := basisDelta_bounds e₂.2 i
              have b3 := basisDelta_bounds e₃.1 i
              have b4 := basisDelta_bounds e₄.1 i
              have b5 := basisDelta_bounds e₁.1 i
              have b6 := basisDelta_bounds e₂.1 i
              have b7 := basisDelta_bounds e₃.2 i
              have b8 := basisDelta_bounds e₄.2 i
              dsimp [c]
              omega
            have hrel : ∀ i : Fin K,
                basisDelta e₁.2 i + basisDelta e₂.2 i + basisDelta e₃.1 i + basisDelta e₄.1 i =
                  basisDelta e₁.1 i + basisDelta e₂.1 i + basisDelta e₃.2 i + basisDelta e₄.2 i :=
              fun i ↦ sub_eq_zero.mp (balanced_base9_eq_zero c hb hsum0 i)
            let M : Fin K := max (max e₁.2 e₂.2) (max e₃.2 e₄.2)
            have hM1 : e₁.2 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
            have hM2 : e₂.2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
            have hM3 : e₃.2 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
            have hM4 : e₄.2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
            have ha1_ne : M ≠ e₁.1 := ne_of_gt (lt_of_lt_of_le h₁.1 hM1)
            have ha2_ne : M ≠ e₂.1 := ne_of_gt (lt_of_lt_of_le h₂.1 hM2)
            have ha3_ne : M ≠ e₃.1 := ne_of_gt (lt_of_lt_of_le h₃.1 hM3)
            have ha4_ne : M ≠ e₄.1 := ne_of_gt (lt_of_lt_of_le h₄.1 hM4)
            have hM_eq := hrel M
            rw [basisDelta_of_ne ha1_ne, basisDelta_of_ne ha2_ne,
              basisDelta_of_ne ha3_ne, basisDelta_of_ne ha4_ne] at hM_eq
            have hM_hit : e₁.2 = M ∨ e₂.2 = M ∨ e₃.2 = M ∨ e₄.2 = M := by
              rcases max_choice (max e₁.2 e₂.2) (max e₃.2 e₄.2) with hL | hR
              · rcases max_choice e₁.2 e₂.2 with h1 | h2
                · exact Or.inl (by dsimp [M]; rw [hL, h1])
                · exact Or.inr (Or.inl (by dsimp [M]; rw [hL, h2]))
              · rcases max_choice e₃.2 e₄.2 with h3 | h4
                · exact Or.inr (Or.inr (Or.inl (by dsimp [M]; rw [hR, h3])))
                · exact Or.inr (Or.inr (Or.inr (by dsimp [M]; rw [hR, h4])))
            have hsum_pos : 1 ≤ basisDelta e₁.2 M + basisDelta e₂.2 M := by
              have b1 := basisDelta_bounds e₁.2 M
              have b2 := basisDelta_bounds e₂.2 M
              have b3 := basisDelta_bounds e₃.2 M
              have b4 := basisDelta_bounds e₄.2 M
              rcases hM_hit with h | h | h | h
              · rw [h] at hM_eq ⊢; rw [basisDelta_self] at hM_eq ⊢; omega
              · rw [h] at hM_eq ⊢; rw [basisDelta_self] at hM_eq ⊢; omega
              · rw [h] at hM_eq; rw [basisDelta_self] at hM_eq; omega
              · rw [h] at hM_eq; rw [basisDelta_self] at hM_eq; omega
            have hLHS_M : e₁.2 = M ∨ e₂.2 = M := by
              by_contra hnot
              have hn1 : M ≠ e₁.2 := fun h ↦ hnot (Or.inl h.symm)
              have hn2 : M ≠ e₂.2 := fun h ↦ hnot (Or.inr h.symm)
              rw [basisDelta_of_ne hn1, basisDelta_of_ne hn2] at hsum_pos
              omega
            have hRHS_M : e₃.2 = M ∨ e₄.2 = M := by
              by_contra hnot
              have hn3 : M ≠ e₃.2 := fun h ↦ hnot (Or.inl h.symm)
              have hn4 : M ≠ e₄.2 := fun h ↦ hnot (Or.inr h.symm)
              rw [basisDelta_of_ne hn3, basisDelta_of_ne hn4] at hM_eq
              omega
            rcases hLHS_M with hL1 | hL2 <;> rcases hRHS_M with hR3 | hR4
            · exact sidon_no_disjoint_shared_top hsymm hno_C4 h₁ h₂ h₃ h₄ h13 h23
                (hL1.trans hR3.symm) hrel
            · exact sidon_no_disjoint_shared_top hsymm hno_C4 h₁ h₂ h₄ h₃ h14 h24
                (hL1.trans hR4.symm) (fun i ↦ by have := hrel i; linarith)
            · exact sidon_no_disjoint_shared_top hsymm hno_C4 h₂ h₁ h₃ h₄ h23 h13
                (hL2.trans hR3.symm) (fun i ↦ by have := hrel i; linarith)
            · exact sidon_no_disjoint_shared_top hsymm hno_C4 h₂ h₁ h₄ h₃ h24 h14
                (hL2.trans hR4.symm) (fun i ↦ by have := hrel i; linarith)
  -- (5) Maximum loneliness upper bound `< 1 / m` via `m`-bin fractional-part coloring
  refine ⟨V, hpos, h1_mem, hsumFree, hSidon, ?_⟩
  intro t
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let xR : Fin K → ℝ := fun a ↦ (t / 8) * (9 : ℝ) ^ (a : ℕ)
  let uR : Fin K → ℝ := fun a ↦ Int.fract (xR a)
  have hu_nn : ∀ a : Fin K, 0 ≤ uR a := fun a ↦ Int.fract_nonneg (xR a)
  have hu_lt : ∀ a : Fin K, uR a < 1 := fun a ↦ Int.fract_lt_one (xR a)
  have hfl_nn : ∀ a : Fin K, 0 ≤ ⌊(m : ℝ) * uR a⌋ :=
    fun a ↦ Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hm_pos) (hu_nn a))
  have hfl_lt : ∀ a : Fin K, ⌊(m : ℝ) * uR a⌋ < (m : ℤ) := by
    intro a
    rw [Int.floor_lt]
    have : (m : ℝ) * uR a < (m : ℝ) * 1 := mul_lt_mul_of_pos_left (hu_lt a) hm_pos
    simpa using this
  let col : Fin K → Fin m := fun a ↦
    ⟨⌊(m : ℝ) * uR a⌋.toNat, by
      have hnn := hfl_nn a
      have hlt := hfl_lt a
      omega⟩
  rcases hno_col col with ⟨w₁, w₂, hadj_w, hcol_w⟩
  have hw_ne : w₁ ≠ w₂ := fun h ↦ hloopless w₁ (h ▸ hadj_w)
  let a : Fin K := if w₁ < w₂ then w₁ else w₂
  let b : Fin K := if w₁ < w₂ then w₂ else w₁
  have hab_lt : a < b := by
    dsimp [a, b]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) hw_ne.symm
  have hab_adj : adj a b := by
    dsimp [a, b]
    split_ifs with hlt
    · exact hadj_w
    · exact hsymm hadj_w
  have hab_col : col a = col b := by
    dsimp [a, b]
    split_ifs with hlt
    · exact hcol_w
    · exact hcol_w.symm
  have he_mem : (a, b) ∈ E :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, hab_lt, hab_adj⟩
  have hv_mem : φ (a, b) ∈ V := Finset.mem_image.mpr ⟨(a, b), he_mem, rfl⟩
  refine ⟨φ (a, b), hv_mem, ?_⟩
  have hfl_eq : ⌊(m : ℝ) * uR a⌋ = ⌊(m : ℝ) * uR b⌋ := by
    have hval := congrArg Fin.val hab_col
    dsimp [col] at hval
    have h1 := Int.toNat_of_nonneg (hfl_nn a)
    have h2 := Int.toNat_of_nonneg (hfl_nn b)
    omega
  let k : ℤ := ⌊(m : ℝ) * uR a⌋
  have hua_lo : (k : ℝ) ≤ (m : ℝ) * uR a := Int.floor_le _
  have hua_hi : (m : ℝ) * uR a < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hub_lo : (k : ℝ) ≤ (m : ℝ) * uR b := by
    change (⌊(m : ℝ) * uR a⌋ : ℝ) ≤ (m : ℝ) * uR b
    rw [hfl_eq]
    exact Int.floor_le _
  have hub_hi : (m : ℝ) * uR b < (k : ℝ) + 1 := by
    change (m : ℝ) * uR b < (⌊(m : ℝ) * uR a⌋ : ℝ) + 1
    rw [hfl_eq]
    exact Int.lt_floor_add_one _
  have habs_mul : |(m : ℝ) * (uR b - uR a)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have habs_u : |uR b - uR a| < 1 / (m : ℝ) := by
    rw [abs_mul, abs_of_pos hm_pos] at habs_mul
    rwa [lt_div_iff₀' hm_pos]
  have hspeed_real : 8 * (φ (a, b) : ℝ) = (9 : ℝ) ^ (b : ℕ) - (9 : ℝ) ^ (a : ℕ) := by
    have hint := eight_mul_edgeSpeed_int (Fin.le_of_lt hab_lt)
    exact_mod_cast hint
  have ht_eq : t * (φ (a, b) : ℝ) = xR b - xR a := by
    dsimp [xR]
    calc
      t * (φ (a, b) : ℝ) = (t / 8) * (8 * (φ (a, b) : ℝ)) := by ring
      _ = (t / 8) * ((9 : ℝ) ^ (b : ℕ) - (9 : ℝ) ^ (a : ℕ)) := by rw [hspeed_real]
      _ = (t / 8) * (9 : ℝ) ^ (b : ℕ) - (t / 8) * (9 : ℝ) ^ (a : ℕ) := by ring
  let nInt : ℤ := ⌊xR b⌋ - ⌊xR a⌋
  have hfract_b : xR b - (⌊xR b⌋ : ℝ) = uR b := Int.self_sub_floor (xR b)
  have hfract_a : xR a - (⌊xR a⌋ : ℝ) = uR a := Int.self_sub_floor (xR a)
  have hsub_int : t * (φ (a, b) : ℝ) - (nInt : ℝ) = uR b - uR a := by
    rw [ht_eq]
    dsimp [nInt]
    push_cast
    linarith
  calc
    distInt (t * (φ (a, b) : ℝ)) ≤ |t * (φ (a, b) : ℝ) - (nInt : ℝ)| :=
      distInt_le_abs_sub_int _ nInt
    _ = |uR b - uR a| := by rw [hsub_int]
    _ < 1 / (m : ℝ) := habs_u

/-- Ordered positive integer tuple formulation (`IsPositiveStrictMono`, `MaxLonelinessAtMost`) of
`exists_primitive_sumFree_sidon_maxLoneliness_lt`. -/
theorem exists_primitive_sumFree_sidon_tuple_maxLonelinessAtMost (m : ℕ) (hm : 1 ≤ m) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (v : Fin k → ℤ),
      IsPositiveStrictMono v ∧
      v ⟨0, by omega⟩ = 1 ∧
      IsSumFreeFinset (speedFinset v) ∧
      IsSidonFinset (speedFinset v) ∧
      MaxLonelinessAtMost v (1 / (m : ℝ)) ∧
      (∀ t : ℝ, ∃ i : Fin k, distInt (t * (v i : ℝ)) < 1 / (m : ℝ)) := by
  rcases exists_primitive_sumFree_sidon_maxLoneliness_lt m hm with
    ⟨V, hpos, h1_mem, hsumFree, hSidon, hml_lt⟩
  let k : ℕ := V.card
  have hk : 1 ≤ k := Finset.card_pos.mpr ⟨1, h1_mem⟩
  let e : Fin k ↪o ℕ := V.orderEmbOfFin rfl
  let v : Fin k → ℤ := fun i ↦ (e i : ℤ)
  have hv_pos_mono : IsPositiveStrictMono v := by
    refine ⟨?_, ?_⟩
    · intro i
      have hmem : e i ∈ V := Finset.orderEmbOfFin_mem V rfl i
      have h1 : 1 ≤ e i := hpos (e i) hmem
      dsimp [v]
      omega
    · intro i j hij
      dsimp [v]
      exact Int.ofNat_lt.mpr (e.strictMono hij)
  have hspeed_eq : speedFinset v = V := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      dsimp [v]
      exact Finset.orderEmbOfFin_mem V rfl i
    · rw [card_speedFinset hv_pos_mono]
  have hv0 : v ⟨0, hk⟩ = 1 := by
    have he0_mem : e ⟨0, hk⟩ ∈ V := Finset.orderEmbOfFin_mem V rfl ⟨0, hk⟩
    have he0_ge : 1 ≤ e ⟨0, hk⟩ := hpos _ he0_mem
    have h1_in_speed : 1 ∈ speedFinset v := hspeed_eq.symm ▸ h1_mem
    rcases Finset.mem_image.mp h1_in_speed with ⟨j, _, hj⟩
    dsimp [v] at hj
    have hj0 : (⟨0, hk⟩ : Fin k) ≤ j := Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)
    have he0_le : e ⟨0, hk⟩ ≤ e j := e.monotone hj0
    have he0_eq : e ⟨0, hk⟩ = 1 := by omega
    dsimp [v]
    omega
  have htuple_lt : ∀ t : ℝ, ∃ i : Fin k, distInt (t * (v i : ℝ)) < 1 / (m : ℝ) := by
    intro t
    rcases hml_lt t with ⟨x, hxV, hdist⟩
    rw [← hspeed_eq] at hxV
    rcases Finset.mem_image.mp hxV with ⟨i, _, rfl⟩
    dsimp [v] at hdist ⊢
    exact ⟨i, by simpa using hdist⟩
  have hml_le : MaxLonelinessAtMost v (1 / (m : ℝ)) := by
    intro t
    rcases htuple_lt t with ⟨i, hi⟩
    exact ⟨i, le_of_lt hi⟩
  exact ⟨k, hk, v, hv_pos_mono, hv0, hspeed_eq.symm ▸ hsumFree, hspeed_eq.symm ▸ hSidon,
    hml_le, htuple_lt⟩

end TruthMines.LonelyRunnerQuasirandomSidon
