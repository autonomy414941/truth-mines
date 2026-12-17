import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TruthMines.ShannonCapacitySevenCycle.StrongProductCapacity

/-!
# Ordered Fitting Certificates and Auxiliary-Factor Shannon Capacity

This file formalizes:
1. The optimal auxiliary-channel multiplicative factor
   `Λ(G) := sup_{H ≠ ∅} Θ(G ⊠ H) / Θ(H)` (`auxiliaryFactor G`), together with the
   classical perfect-matching upper bound `Λ(G) ≤ |V(G)| / 2` (specializing `Λ(G) ≤ α_f(G)`,
   Chen–Chen–Liang–Mao–Zuoning, `arXiv:2612.24294v1`, Eq. (25.1)) and lexicographic-blowup
   monotonicity `Λ(G ∘ K_m) ≤ Λ(G)`.
2. The fractional independence (fractional packing) number `α_f(G)` (`fractionalIndependenceNumber G`),
   together with the classical identity `α_f(G) = |V(G)| / 2` for every finite triangle-free
   graph `G` admitting a perfect matching
   (`fractionalIndependenceNumber_eq_half_card_of_cliqueFree_perfectMatching`).
3. The Haemers rank bound (`haemers_shannonCapacity_le`) and the ordered fitting certificate
   (`OrderedFit`, Lemma 26.2 of Chen–Chen–Liang–Mao–Zuoning, `arXiv:2612.24294v1`):
   any certificate of dimension `r` (bounding matrix rank by `≤ r`) over a field `F` certifies
   `Θ((G^{⊠ n})ᶜ) ≤ (n B + 1) r^n` (`OrderedFit.shannonCapacity_compl_strongPower_le`)
   and hence `Λ(G) ≥ |V(G)| / r` (`OrderedFit.auxiliaryFactor_ge`).
4. The two-block linear-algebra criterion (`OrderedFit.of_twoBlock`), which lifts any
   cross-orthogonal two-block vector family `(R, L)` with edge-separating block scores
   and local span avoidance directly to an `OrderedFit` of the same certificate dimension `r`
   (extracting dual vectors via separating linear functionals, without requiring `(R, L)` to
   span `F^r`).
-/

namespace TruthMines.ShannonCapacityComputability

open SimpleGraph BigOperators
open TruthMines.ShannonCapacitySevenCycle

section BasicCapacity

variable {α β γ : Type*}

/-- Lexicographic product `G ∘ K_m`: vertices `(v, c)` and `(w, c')` are adjacent iff
`G.Adj v w` or (`v = w` and `c ≠ c'`). -/
def lexProd (G : SimpleGraph α) (m : ℕ) : SimpleGraph (α × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨by
    rintro ⟨u, a⟩ ⟨v, b⟩ (h | ⟨rfl, hne⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨rfl, hne.symm⟩⟩
  loopless := ⟨by
    rintro ⟨u, a⟩ (h | ⟨_, hne⟩)
    · exact G.ne_of_adj h rfl
    · exact hne rfl⟩

/-- A co-homomorphism `f : α → β` from `G` to `H` preserves non-adjacency of distinct vertices
(i.e. maps separated pairs to separated pairs, hence maps independent sets injectively to
independent sets). -/
structure CoHom (G : SimpleGraph α) (H : SimpleGraph β) where
  toFun : α → β
  map_sep : ∀ {x y : α}, x ≠ y → ¬ G.Adj x y → toFun x ≠ toFun y ∧ ¬ H.Adj (toFun x) (toFun y)

theorem indepNum_le_of_coHom [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : CoHom G H) :
    G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := G.exists_isNIndepSet_indepNum
  have hinj : Set.InjOn φ.toFun (S : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    exact (φ.map_sep hne (hS_ind hx hy hne)).1 hxy
  have hImgInd : H.IsIndepSet ((S.image φ.toFun : Finset β) : Set β) := by
    intro a ha b hb hab
    rw [Finset.coe_image] at ha hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    have hne : x ≠ y := fun h => hab (congrArg φ.toFun h)
    exact (φ.map_sep hne (hS_ind hx hy hne)).2
  calc
    G.indepNum = S.card := hS_card.symm
    _ = (S.image φ.toFun).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.indepNum := hImgInd.card_le_indepNum

/-- A co-homomorphism lifts coordinatewise to strong powers. -/
def CoHom.strongPower {G : SimpleGraph α} {H : SimpleGraph β} (φ : CoHom G H) (n : ℕ) :
    CoHom (strongPower G n) (strongPower H n) where
  toFun u i := φ.toFun (u i)
  map_sep := by
    intro u v hne hnot
    have hsep : ∃ i, u i ≠ v i ∧ ¬ G.Adj (u i) (v i) := by
      by_contra hall
      push_neg at hall
      apply hnot
      refine ⟨hne, fun i => ?_⟩
      by_cases hi : u i = v i
      · exact Or.inl hi
      · exact Or.inr (hall i hi)
    rcases hsep with ⟨i, hi_ne, hi_nadj⟩
    have hφ := φ.map_sep hi_ne hi_nadj
    refine ⟨fun heq => hφ.1 (congrFun heq i), fun hadj => ?_⟩
    rcases hadj.2 i with heq | hadj_i
    · exact hφ.1 heq
    · exact hφ.2 hadj_i

theorem shannonCapacity_le_of_coHom [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (φ : CoHom G H) :
    shannonCapacity G ≤ shannonCapacity H := by
  apply ciSup_le
  rintro ⟨n, hn⟩
  have hle : (strongPower G n).indepNum ≤ (strongPower H n).indepNum :=
    indepNum_le_of_coHom (φ.strongPower n)
  have hcast : ((strongPower G n).indepNum : ℝ) ≤ ((strongPower H n).indepNum : ℝ) := by
    exact_mod_cast hle
  have hrpow : ((strongPower G n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤
      ((strongPower H n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hcast (by positivity)
  exact le_trans hrpow (le_ciSup (bddAbove_shannonCapacity_range H) ⟨n, hn⟩)

theorem shannonCapacity_eq_of_iso [Fintype α] [Fintype β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    shannonCapacity G = shannonCapacity H := by
  apply le_antisymm
  · exact shannonCapacity_le_of_coHom
      ⟨e, fun hne hnadj => ⟨e.injective.ne hne, fun h => hnadj (e.map_rel_iff.mp h)⟩⟩
  · exact shannonCapacity_le_of_coHom
      ⟨e.symm, fun hne hnadj => ⟨e.symm.injective.ne hne, fun h => hnadj (e.symm.map_rel_iff.mp h)⟩⟩

theorem one_le_shannonCapacity [Fintype α] [Nonempty α] (G : SimpleGraph α) :
    (1 : ℝ) ≤ shannonCapacity G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty α›
  have h1 : 1 ≤ (strongPower G 1).indepNum := by
    let S : Finset (Fin 1 → α) := {fun _ : Fin 1 => v₀}
    have hind : (strongPower G 1).IsIndepSet (S : Set (Fin 1 → α)) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    have hcard := hind.card_le_indepNum
    simpa [S] using hcard
  have hcast : (1 : ℝ) ≤ ((strongPower G 1).indepNum : ℝ) := by exact_mod_cast h1
  calc
    (1 : ℝ) = ((1 : ℝ)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by simp
    _ ≤ ((strongPower G 1).indepNum : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow zero_le_one hcast (by positivity)
    _ ≤ shannonCapacity G :=
      le_ciSup (bddAbove_shannonCapacity_range G) ⟨1, Nat.one_pos⟩

theorem shannonCapacity_pos [Fintype α] [Nonempty α] (G : SimpleGraph α) :
    0 < shannonCapacity G :=
  lt_of_lt_of_le zero_lt_one (one_le_shannonCapacity G)

theorem shannonCapacity_le_of_pow_bound [Fintype α] (G : SimpleGraph α) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, 0 < n → ((strongPower G n).indepNum : ℝ) ≤ c ^ n) :
    shannonCapacity G ≤ c := by
  apply ciSup_le
  rintro ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    ((strongPower G n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        ≤ (c ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (h n hn) (by positivity)
    _ = c := by
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc,
          mul_one_div_cancel hn_pos.ne', Real.rpow_one]

/-- Strong power distributes over strong product: `(G ⊠ H)^{\boxtimes n} ≃g G^{\boxtimes n} ⊠ H^{\boxtimes n}`. -/
def strongPowerStrongProdIso (G : SimpleGraph α) (H : SimpleGraph β) (n : ℕ) :
    strongPower (strongProd G H) n ≃g strongProd (strongPower G n) (strongPower H n) where
  toEquiv :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun f => by ext i <;> rfl
      right_inv := fun ⟨u, v⟩ => by ext i <;> rfl }
  map_rel_iff' := by
    intro f g
    simp only [strongPower, strongProd, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨fun heq => hne (by subst heq; rfl), fun i => ?_⟩
      by_cases hi : f i = g i
      · exact Or.inl hi
      · refine Or.inr ⟨hi, ?_, ?_⟩
        · rcases h1 with heq | ⟨_, h1'⟩
          · exact Or.inl (congrFun heq i)
          · exact h1' i
        · rcases h2 with heq | ⟨_, h2'⟩
          · exact Or.inl (congrFun heq i)
          · exact h2' i
    · rintro ⟨hne, hall⟩
      have h1 : (fun i => (f i).1) = (fun i => (g i).1) ∨
          ((fun i => (f i).1) ≠ (fun i => (g i).1) ∧
            ∀ i, (f i).1 = (g i).1 ∨ G.Adj (f i).1 (g i).1) := by
        by_cases heq : (fun i => (f i).1) = (fun i => (g i).1)
        · exact Or.inl heq
        · refine Or.inr ⟨heq, fun i => ?_⟩
          rcases hall i with hfg | ⟨_, hfst, _⟩
          · exact Or.inl (congrArg Prod.fst hfg)
          · exact hfst
      have h2 : (fun i => (f i).2) = (fun i => (g i).2) ∨
          ((fun i => (f i).2) ≠ (fun i => (g i).2) ∧
            ∀ i, (f i).2 = (g i).2 ∨ H.Adj (f i).2 (g i).2) := by
        by_cases heq : (fun i => (f i).2) = (fun i => (g i).2)
        · exact Or.inl heq
        · refine Or.inr ⟨heq, fun i => ?_⟩
          rcases hall i with hfg | ⟨_, _, hsnd⟩
          · exact Or.inl (congrArg Prod.snd hfg)
          · exact hsnd
      refine ⟨fun heq => hne ?_, h1, h2⟩
      funext i
      exact Prod.ext (congrFun (congrArg Prod.fst heq) i) (congrFun (congrArg Prod.snd heq) i)

/-- Associativity of strong product. -/
def strongProdAssocIso (G : SimpleGraph α) (H : SimpleGraph β) (K : SimpleGraph γ) :
    strongProd (strongProd G H) K ≃g strongProd G (strongProd H K) where
  toEquiv := Equiv.prodAssoc α β γ
  map_rel_iff' := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    simp only [strongProd, Equiv.prodAssoc_apply]
    constructor
    · rintro ⟨hne, ha, hbc⟩
      refine ⟨fun heq => hne ?_, ?_, ?_⟩
      · rcases Prod.mk.inj heq with ⟨hab, rfl⟩
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        rfl
      · by_cases h1 : (a₁, b₁) = (a₂, b₂)
        · exact Or.inl h1
        · refine Or.inr ⟨h1, ha, ?_⟩
          rcases hbc with heq | ⟨_, hb, _⟩
          · exact Or.inl (congrArg Prod.fst heq)
          · exact hb
      · rcases hbc with heq | ⟨_, _, hc⟩
        · exact Or.inl (congrArg Prod.snd heq)
        · exact hc
    · rintro ⟨hne, hab, hc⟩
      refine ⟨fun heq => hne ?_, ?_, ?_⟩
      · rcases Prod.mk.inj heq with ⟨rfl, hbc⟩
        rcases Prod.mk.inj hbc with ⟨rfl, rfl⟩
        rfl
      · rcases hab with heq | ⟨_, ha, _⟩
        · exact Or.inl (congrArg Prod.fst heq)
        · exact ha
      · by_cases h2 : (b₁, c₁) = (b₂, c₂)
        · exact Or.inl h2
        · refine Or.inr ⟨h2, ?_, hc⟩
          rcases hab with heq | ⟨_, _, hb⟩
          · exact Or.inl (congrArg Prod.snd heq)
          · exact hb

theorem indepNum_strongProd_le_card_mul [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    (strongProd G H).indepNum ≤ Fintype.card α * H.indepNum := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := (strongProd G H).exists_isNIndepSet_indepNum
  have hfiber : ∀ a : α, (S.filter (fun p => p.1 = a)).card ≤ H.indepNum := by
    intro a
    let T : Finset β := (S.filter (fun p => p.1 = a)).image Prod.snd
    have hinj : Set.InjOn Prod.snd ((S.filter (fun p => p.1 = a) : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hTind : H.IsIndepSet (T : Set β) := by
      intro b₁ hb₁ b₂ hb₂ hne
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨a₁, b₁'⟩, ⟨hmem₁, rfl⟩, rfl⟩
      rcases hb₂ with ⟨⟨a₂, b₂'⟩, ⟨hmem₂, rfl⟩, rfl⟩
      intro hadj
      exact hS_ind hmem₁ hmem₂ (fun h => hne (congrArg Prod.snd h))
        ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadj⟩
    calc
      (S.filter (fun p => p.1 = a)).card = T.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ H.indepNum := hTind.card_le_indepNum
  have hsum : S.card = ∑ a : α, (S.filter (fun p => p.1 = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨a, b⟩; simp
    · intro a _ b _ hab
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hab (hp1.2.symm.trans hp2.2)
  calc
    (strongProd G H).indepNum = S.card := hS_card.symm
    _ = ∑ a : α, (S.filter (fun p => p.1 = a)).card := hsum
    _ ≤ ∑ _a : α, H.indepNum := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = Fintype.card α * H.indepNum := by simp

theorem shannonCapacity_strongProd_le_card_mul [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    shannonCapacity (strongProd G H) ≤ (Fintype.card α : ℝ) * shannonCapacity H := by
  classical
  apply shannonCapacity_le_of_pow_bound (strongProd G H)
    (mul_nonneg (Nat.cast_nonneg _) (by
      by_cases hne : Nonempty β
      · exact le_of_lt (shannonCapacity_pos H)
      · exact Real.sSup_nonneg (by rintro _ ⟨⟨n, _⟩, rfl⟩; positivity)))
  intro n hn
  have hiso := strongPowerStrongProdIso G H n
  have hle : (strongPower (strongProd G H) n).indepNum ≤
      (Fintype.card α) ^ n * (strongPower H n).indepNum := by
    rw [indepNum_eq_of_iso hiso]
    have := indepNum_strongProd_le_card_mul (strongPower G n) (strongPower H n)
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hH : ((strongPower H n).indepNum : ℝ) ≤ (shannonCapacity H) ^ n := by
    have hsup : ((strongPower H n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ shannonCapacity H :=
      le_ciSup (bddAbove_shannonCapacity_range H) ⟨n, hn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow := pow_le_pow_left₀ (by positivity) hsup n
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
    exact hpow
  calc
    ((strongPower (strongProd G H) n).indepNum : ℝ)
        ≤ ((Fintype.card α : ℝ) ^ n) * ((strongPower H n).indepNum : ℝ) := by exact_mod_cast hle
    _ ≤ ((Fintype.card α : ℝ) ^ n) * (shannonCapacity H) ^ n :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = ((Fintype.card α : ℝ) * shannonCapacity H) ^ n := (mul_pow _ _ _).symm

/-- Optimal auxiliary-channel multiplicative factor `Λ(G) := sup_{H ≠ ∅} Θ(G ⊠ H) / Θ(H)`. -/
noncomputable def auxiliaryFactor [Fintype α] (G : SimpleGraph α) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (H : SimpleGraph (Fin m)),
    r = shannonCapacity (strongProd G H) / shannonCapacity H }

theorem bddAbove_auxiliaryFactor_set [Fintype α] (G : SimpleGraph α) :
    BddAbove { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (H : SimpleGraph (Fin m)),
      r = shannonCapacity (strongProd G H) / shannonCapacity H } := by
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨m, hm, H, rfl⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [div_le_iff₀ (shannonCapacity_pos H)]
  exact shannonCapacity_strongProd_le_card_mul G H

theorem div_shannonCapacity_le_auxiliaryFactor [Fintype α] [Fintype β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    shannonCapacity (strongProd G H) / shannonCapacity H ≤ auxiliaryFactor G := by
  let m := Fintype.card β
  have hm : 0 < m := Fintype.card_pos
  let e : β ≃ Fin m := Fintype.equivFin β
  let H' : SimpleGraph (Fin m) := H.map e.toEmbedding
  have hisoH : H ≃g H' := SimpleGraph.Iso.map e H
  have hisoProd : strongProd G H ≃g strongProd G H' := strongProdIso SimpleGraph.Iso.refl hisoH
  rw [shannonCapacity_eq_of_iso hisoProd, shannonCapacity_eq_of_iso hisoH]
  exact le_csSup (bddAbove_auxiliaryFactor_set G) ⟨m, hm, H', rfl⟩

theorem shannonCapacity_strongProd_le_auxiliaryFactor_mul [Fintype α] [Fintype β] [Nonempty β]
    (G : SimpleGraph α) (H : SimpleGraph β) :
    shannonCapacity (strongProd G H) ≤ auxiliaryFactor G * shannonCapacity H := by
  have h := div_shannonCapacity_le_auxiliaryFactor G H
  rwa [div_le_iff₀ (shannonCapacity_pos H)] at h

theorem auxiliaryFactor_nonneg [Fintype α] (G : SimpleGraph α) :
    0 ≤ auxiliaryFactor G := by
  have h1 := div_shannonCapacity_le_auxiliaryFactor G (⊥ : SimpleGraph (Fin 1))
  refine le_trans (div_nonneg ?_ (le_of_lt (shannonCapacity_pos _))) h1
  exact Real.sSup_nonneg (by rintro _ ⟨⟨k, _⟩, rfl⟩; positivity)

/-- Iterating the auxiliary-factor inequality across strong powers:
`Θ(G^{\boxtimes n} ⊠ H) ≤ Λ(G)^n · Θ(H)`. -/
theorem shannonCapacity_strongProd_strongPower_le.{u} {α : Type u} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) {β : Type u} [Fintype β] [Nonempty β] (H : SimpleGraph β) (n : ℕ) :
    shannonCapacity (strongProd (strongPower G n) H) ≤ (auxiliaryFactor G) ^ n * shannonCapacity H := by
  induction n generalizing β with
  | zero =>
    have hiso : strongProd (strongPower G 0) H ≃g H :=
      { toEquiv :=
          { toFun := Prod.snd
            invFun := fun b => (Fin.elim0, b)
            left_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := by
          intro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩
          have hf : f₁ = f₂ := funext fun i => Fin.elim0 i
          subst hf
          simp only [strongProd, Equiv.coe_fn_mk]
          exact ⟨fun h => ⟨fun heq => H.ne_of_adj h (congrArg Prod.snd heq), Or.inl trivial, Or.inr h⟩,
            fun ⟨hne, _, hb⟩ => hb.resolve_left (fun heq => hne (by subst heq; rfl))⟩ }
    rw [pow_zero, one_mul, shannonCapacity_eq_of_iso hiso]
  | succ n ih =>
    have hsplit : strongPower G (n + 1) ≃g strongProd (strongPower G n) G :=
      (strongPowerAddIso G n 1).trans (strongProdIso SimpleGraph.Iso.refl (strongPowerOneIso G))
    have hiso : strongProd (strongPower G (n + 1)) H ≃g
        strongProd (strongPower G n) (strongProd G H) :=
      (strongProdIso hsplit SimpleGraph.Iso.refl).trans (strongProdAssocIso _ G H)
    have : Nonempty (α × β) := ⟨(Classical.arbitrary α, Classical.arbitrary β)⟩
    rw [shannonCapacity_eq_of_iso hiso, pow_succ]
    calc
      shannonCapacity (strongProd (strongPower G n) (strongProd G H))
          ≤ (auxiliaryFactor G) ^ n * shannonCapacity (strongProd G H) := ih (strongProd G H)
      _ ≤ (auxiliaryFactor G) ^ n * (auxiliaryFactor G * shannonCapacity H) :=
          mul_le_mul_of_nonneg_left (shannonCapacity_strongProd_le_auxiliaryFactor_mul G H)
            (pow_nonneg (auxiliaryFactor_nonneg G) n)
      _ = (auxiliaryFactor G) ^ n * auxiliaryFactor G * shannonCapacity H := (mul_assoc _ _ _).symm

/-- Projection `((v, c), h) ↦ (v, h)` is a co-homomorphism `(G ∘ K_m) ⊠ H → G ⊠ H`,
giving `Λ(G ∘ K_m) ≤ Λ(G)`. -/
theorem auxiliaryFactor_lexProd_le [Fintype α] (G : SimpleGraph α) (m : ℕ) :
    auxiliaryFactor (lexProd G m) ≤ auxiliaryFactor G := by
  apply csSup_le
  · exact ⟨_, 1, Nat.one_pos, ⊥, rfl⟩
  · rintro _ ⟨k, hk, H, rfl⟩
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hco : CoHom (strongProd (lexProd G m) H) (strongProd G H) :=
      { toFun := fun p => (p.1.1, p.2)
        map_sep := by
          rintro ⟨⟨v, c⟩, h⟩ ⟨⟨w, c'⟩, h'⟩ hne hnadj
          have hsep : (v, h) ≠ (w, h') ∧ ¬ (strongProd G H).Adj (v, h) (w, h') := by
            by_cases hvw : v = w
            · subst hvw
              have hhh : h ≠ h' ∧ ¬ H.Adj h h' := by
                by_cases hh : h = h'
                · subst hh
                  have hc : c ≠ c' := fun hce => hne (by subst hce; rfl)
                  exfalso
                  exact hnadj ⟨hne, Or.inr (Or.inr ⟨rfl, hc⟩), Or.inl rfl⟩
                · refine ⟨hh, fun hadjH => hnadj ?_⟩
                  by_cases hc : c = c'
                  · subst hc
                    exact ⟨hne, Or.inl rfl, Or.inr hadjH⟩
                  · exact ⟨hne, Or.inr (Or.inr ⟨rfl, hc⟩), Or.inr hadjH⟩
              exact ⟨fun heq => hhh.1 (congrArg Prod.snd heq), fun hadj => by
                rcases hadj.2.2 with heq | hadjH
                · exact hhh.1 heq
                · exact hhh.2 hadjH⟩
            · refine ⟨fun heq => hvw (congrArg Prod.fst heq), fun hadj => hnadj ?_⟩
              rcases hadj.2.1 with heq | hadjG
              · exact absurd heq hvw
              · exact ⟨hne, Or.inr (Or.inl hadjG), hadj.2.2⟩
          exact hsep }
    have hle := shannonCapacity_le_of_coHom hco
    have hdiv : shannonCapacity (strongProd (lexProd G m) H) / shannonCapacity H ≤
        shannonCapacity (strongProd G H) / shannonCapacity H :=
      div_le_div_of_nonneg_right hle (le_of_lt (shannonCapacity_pos H))
    exact le_trans hdiv (div_shannonCapacity_le_auxiliaryFactor G H)

/-- Perfect-matching upper bound: if `G` has a fixed-point-free involution `σ` with
`G.Adj v (σ v)` for all `v`, then `2 * α(G ⊠ H) ≤ |V(G)| * α(H)`. -/
theorem two_mul_indepNum_strongProd_le_of_perfectMatching [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    (σ : α → α) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    2 * (strongProd G H).indepNum ≤ Fintype.card α * H.indepNum := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := (strongProd G H).exists_isNIndepSet_indepNum
  have hpair : ∀ v : α,
      (S.filter (fun p => p.1 = v)).card + (S.filter (fun p => p.1 = σ v)).card ≤ H.indepNum := by
    intro v
    let T₁ : Finset β := (S.filter (fun p => p.1 = v)).image Prod.snd
    let T₂ : Finset β := (S.filter (fun p => p.1 = σ v)).image Prod.snd
    have hinj1 : Set.InjOn Prod.snd ((S.filter (fun p => p.1 = v) : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hinj2 : Set.InjOn Prod.snd ((S.filter (fun p => p.1 = σ v) : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [T₁, T₂, Finset.mem_image, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨v₁, b₁⟩, ⟨hmem₁, hv₁⟩, hb₁_eq⟩
      rcases hb₂ with ⟨⟨v₂, b₂⟩, ⟨hmem₂, hv₂⟩, hb₂_eq⟩
      simp only at hv₁ hv₂ hb₁_eq hb₂_eq
      rw [hv₁, hb₁_eq] at hmem₁
      rw [hv₂, hb₂_eq] at hmem₂
      have hne : (v, b) ≠ (σ v, b) := fun h => G.ne_of_adj (hσ_adj v) (congrArg Prod.fst h)
      exact hS_ind hmem₁ hmem₂ hne ⟨hne, Or.inr (hσ_adj v), Or.inl rfl⟩
    have hunion : H.IsIndepSet ((T₁ ∪ T₂ : Finset β) : Set β) := by
      intro b₁ hb₁ b₂ hb₂ hne hadjH
      simp only [Finset.coe_union, Set.mem_union, T₁, T₂, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨v₁, b₁'⟩, ⟨hm₁, rfl⟩, rfl⟩ | ⟨⟨v₁, b₁'⟩, ⟨hm₁, rfl⟩, rfl⟩
      · rcases hb₂ with ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩ | ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadjH⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inr (hσ_adj v₁), Or.inr hadjH⟩
      · rcases hb₂ with ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩ | ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inr (hσ_adj v₂).symm, Or.inr hadjH⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadjH⟩
    calc
      (S.filter (fun p => p.1 = v)).card + (S.filter (fun p => p.1 = σ v)).card
          = T₁.card + T₂.card := by
            rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
      _ = (T₁ ∪ T₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ H.indepNum := hunion.card_le_indepNum
  have hsum : S.card = ∑ v : α, (S.filter (fun p => p.1 = v)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨v, b⟩; simp
    · intro a _ b _ hab
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hab (hp1.2.symm.trans hp2.2)
  have hsum_σ : ∑ v : α, (S.filter (fun p => p.1 = σ v)).card =
      ∑ v : α, (S.filter (fun p => p.1 = v)).card :=
    Equiv.sum_comp hσ_inv.toPerm (fun v => (S.filter (fun p => p.1 = v)).card)
  calc
    2 * (strongProd G H).indepNum = 2 * S.card := by rw [hS_card]
    _ = ∑ v : α, (S.filter (fun p => p.1 = v)).card +
        ∑ v : α, (S.filter (fun p => p.1 = σ v)).card := by rw [hsum, hsum_σ, two_mul]
    _ = ∑ v : α, ((S.filter (fun p => p.1 = v)).card +
        (S.filter (fun p => p.1 = σ v)).card) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ _v : α, H.indepNum := Finset.sum_le_sum (fun v _ => hpair v)
    _ = Fintype.card α * H.indepNum := by simp

theorem auxiliaryFactor_le_half_card_of_perfectMatching [Fintype α]
    (G : SimpleGraph α) (σ : α → α) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    auxiliaryFactor G ≤ (Fintype.card α : ℝ) / 2 := by
  apply csSup_le
  · exact ⟨_, 1, Nat.one_pos, ⊥, rfl⟩
  · rintro _ ⟨m, hm, H, rfl⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [div_le_iff₀ (shannonCapacity_pos H)]
    apply shannonCapacity_le_of_pow_bound (strongProd G H)
      (mul_nonneg (by positivity) (le_of_lt (shannonCapacity_pos H)))
    intro n hn
    have hpow_bound : ∀ k : ℕ, ∀ (β : Type) [Fintype β] (K : SimpleGraph β),
        2 ^ k * (strongProd (strongPower G k) K).indepNum ≤ (Fintype.card α) ^ k * K.indepNum := by
      intro k
      induction k with
      | zero =>
        intro β _ K
        have hiso : strongProd (strongPower G 0) K ≃g K :=
          { toEquiv :=
              { toFun := Prod.snd
                invFun := fun b => (Fin.elim0, b)
                left_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
                right_inv := fun _ => rfl }
            map_rel_iff' := by
              intro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩
              have hf : f₁ = f₂ := funext fun i => Fin.elim0 i
              subst hf
              simp only [strongProd, Equiv.coe_fn_mk]
              exact ⟨fun h => ⟨fun heq => K.ne_of_adj h (congrArg Prod.snd heq), Or.inl trivial, Or.inr h⟩,
                fun ⟨hne, _, hb⟩ => hb.resolve_left (fun heq => hne (by subst heq; rfl))⟩ }
        classical
        rw [indepNum_eq_of_iso hiso]
        simp
      | succ k ih =>
        intro β _ K
        have hsplit : strongPower G (k + 1) ≃g strongProd G (strongPower G k) := by
          have h1 : strongPower G (k + 1) ≃g strongPower G (1 + k) :=
            { toEquiv := Equiv.arrowCongr (finCongr (Nat.add_comm k 1)) (Equiv.refl α)
              map_rel_iff' := by
                intro f g
                simp only [strongPower, Equiv.arrowCongr_apply, Equiv.refl_apply]
                constructor
                · rintro ⟨hne, hall⟩
                  refine ⟨fun heq => hne (by subst heq; rfl), fun i => ?_⟩
                  simpa using hall ((finCongr (Nat.add_comm k 1)) i)
                · rintro ⟨hne, hall⟩
                  refine ⟨fun heq => hne ?_, fun i => ?_⟩
                  · funext j
                    have := congrFun heq ((finCongr (Nat.add_comm k 1)) j)
                    simpa using this
                  · simpa using hall ((finCongr (Nat.add_comm k 1)).symm i) }
          exact h1.trans ((strongPowerAddIso G 1 k).trans (strongProdIso (strongPowerOneIso G) SimpleGraph.Iso.refl))
        have hiso : strongProd (strongPower G (k + 1)) K ≃g
            strongProd G (strongProd (strongPower G k) K) :=
          (strongProdIso hsplit SimpleGraph.Iso.refl).trans (strongProdAssocIso G _ K)
        classical
        rw [indepNum_eq_of_iso hiso]
        have hstep := two_mul_indepNum_strongProd_le_of_perfectMatching G (strongProd (strongPower G k) K)
          σ hσ_inv hσ_adj
        have hih' := ih β K
        calc
          2 ^ (k + 1) * (strongProd G (strongProd (strongPower G k) K)).indepNum
              = 2 ^ k * (2 * (strongProd G (strongProd (strongPower G k) K)).indepNum) := by ring
          _ ≤ 2 ^ k * (Fintype.card α * (strongProd (strongPower G k) K).indepNum) :=
              Nat.mul_le_mul_left _ hstep
          _ = Fintype.card α * (2 ^ k * (strongProd (strongPower G k) K).indepNum) := by ring
          _ ≤ Fintype.card α * ((Fintype.card α) ^ k * K.indepNum) :=
              Nat.mul_le_mul_left _ hih'
          _ = (Fintype.card α) ^ (k + 1) * K.indepNum := by ring
    classical
    have hiso := strongPowerStrongProdIso G H n
    have hnat : 2 ^ n * (strongPower (strongProd G H) n).indepNum ≤
        (Fintype.card α) ^ n * (strongPower H n).indepNum := by
      rw [indepNum_eq_of_iso hiso]
      exact hpow_bound n (Fin n → Fin m) (strongPower H n)
    have hH : ((strongPower H n).indepNum : ℝ) ≤ (shannonCapacity H) ^ n := by
      have hsup : ((strongPower H n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ shannonCapacity H :=
        le_ciSup (bddAbove_shannonCapacity_range H) ⟨n, hn⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow := pow_le_pow_left₀ (by positivity) hsup n
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hreal : (2 : ℝ) ^ n * ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        (Fintype.card α : ℝ) ^ n * ((strongPower H n).indepNum : ℝ) := by exact_mod_cast hnat
    have hdiv : ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        ((Fintype.card α : ℝ) / 2) ^ n * ((strongPower H n).indepNum : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc
      ((strongPower (strongProd G H) n).indepNum : ℝ)
          ≤ ((Fintype.card α : ℝ) / 2) ^ n * ((strongPower H n).indepNum : ℝ) := hdiv
      _ ≤ ((Fintype.card α : ℝ) / 2) ^ n * (shannonCapacity H) ^ n :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = ((Fintype.card α : ℝ) / 2 * shannonCapacity H) ^ n := (mul_pow _ _ _).symm


/-- The fractional independence (fractional packing) number `α_f(G)` of a finite simple graph `G`:
the supremum of `∑ v, w v` over nonnegative vertex weights `w : V → ℝ` assigning total weight
at most `1` to every clique of `G`. -/
noncomputable def fractionalIndependenceNumber [Fintype α] (G : SimpleGraph α) : ℝ :=
  sSup { s : ℝ | ∃ w : α → ℝ, (∀ v, 0 ≤ w v) ∧
    (∀ C : Finset α, G.IsClique (C : Set α) → ∑ v ∈ C, w v ≤ 1) ∧
    s = ∑ v : α, w v }

lemma fractionalIndependenceNumber_nonempty [Fintype α] (G : SimpleGraph α) :
    { s : ℝ | ∃ w : α → ℝ, (∀ v, 0 ≤ w v) ∧
      (∀ C : Finset α, G.IsClique (C : Set α) → ∑ v ∈ C, w v ≤ 1) ∧
      s = ∑ v : α, w v }.Nonempty := by
  refine ⟨0, fun _ => 0, fun _ => le_rfl, fun C _ => by simp, by simp⟩

lemma fractionalIndependenceNumber_bddAbove [Fintype α] (G : SimpleGraph α) :
    BddAbove { s : ℝ | ∃ w : α → ℝ, (∀ v, 0 ≤ w v) ∧
      (∀ C : Finset α, G.IsClique (C : Set α) → ∑ v ∈ C, w v ≤ 1) ∧
      s = ∑ v : α, w v } := by
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro s ⟨w, _, hclq, rfl⟩
  have hle : ∀ v : α, w v ≤ 1 := by
    intro v
    have h1 := hclq {v} (by simp [SimpleGraph.isClique_iff])
    simpa using h1
  calc
    ∑ v : α, w v ≤ ∑ _v : α, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hle v)
    _ = (Fintype.card α : ℝ) := by simp

/-- If `G` admits a perfect matching, then `α_f(G) ≤ |V(G)| / 2`. -/
theorem fractionalIndependenceNumber_le_half_card_of_perfectMatching [Fintype α]
    (G : SimpleGraph α) (σ : α → α) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    fractionalIndependenceNumber G ≤ (Fintype.card α : ℝ) / 2 := by
  classical
  apply csSup_le (fractionalIndependenceNumber_nonempty G)
  rintro s ⟨w, _, hclq, rfl⟩
  have hpair : ∀ v : α, w v + w (σ v) ≤ 1 := by
    intro v
    have hne : v ≠ σ v := (hσ_adj v).ne
    have hc : G.IsClique (({v, σ v} : Finset α) : Set α) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hσ_adj x
      · exact (hσ_adj y).symm
      · exact absurd rfl hxy
    have hsum := hclq {v, σ v} hc
    rwa [Finset.sum_pair hne] at hsum
  have hbij : ∑ v : α, w (σ v) = ∑ v : α, w v :=
    Equiv.sum_comp hσ_inv.toPerm w
  have h2 : 2 * ∑ v : α, w v ≤ (Fintype.card α : ℝ) := by
    calc
      2 * ∑ v : α, w v = ∑ v : α, w v + ∑ v : α, w (σ v) := by rw [hbij]; ring
      _ = ∑ v : α, (w v + w (σ v)) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _v : α, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hpair v)
      _ = (Fintype.card α : ℝ) := by simp
  linarith

/-- If `G` is triangle-free (`G.CliqueFree 3`), the uniform weight `1 / 2` witnesses
`|V(G)| / 2 ≤ α_f(G)`. -/
theorem half_card_le_fractionalIndependenceNumber_of_cliqueFree [Fintype α]
    (G : SimpleGraph α) (htf : G.CliqueFree 3) :
    (Fintype.card α : ℝ) / 2 ≤ fractionalIndependenceNumber G := by
  apply le_csSup (fractionalIndependenceNumber_bddAbove G)
  refine ⟨fun _ => (1 : ℝ) / 2, fun _ => by norm_num, ?_, ?_⟩
  · intro C hC
    have hcard : C.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ C.card := by omega
      obtain ⟨C', hsub, hcard'⟩ := Finset.exists_subset_card_eq hge3
      exact htf C' ⟨hC.subset (by exact_mod_cast hsub), hcard'⟩
    have hcard_r : (C.card : ℝ) ≤ 2 := by exact_mod_cast hcard
    calc
      ∑ _v ∈ C, ((1 : ℝ) / 2) = (C.card : ℝ) * ((1 : ℝ) / 2) := by simp
      _ ≤ 2 * ((1 : ℝ) / 2) := by linarith
      _ = 1 := by norm_num
  · simp [div_eq_mul_inv]

/-- For every finite triangle-free graph `G` with a perfect matching, `α_f(G) = |V(G)| / 2`. -/
theorem fractionalIndependenceNumber_eq_half_card_of_cliqueFree_perfectMatching [Fintype α]
    (G : SimpleGraph α) (htf : G.CliqueFree 3)
    (σ : α → α) (hσ_inv : Function.Involutive σ) (hσ_adj : ∀ v, G.Adj v (σ v)) :
    fractionalIndependenceNumber G = (Fintype.card α : ℝ) / 2 :=
  le_antisymm
    (fractionalIndependenceNumber_le_half_card_of_perfectMatching G σ hσ_inv hσ_adj)
    (half_card_le_fractionalIndependenceNumber_of_cliqueFree G htf)


/-- A symmetric fractional perfect matching on `G`: nonnegative symmetric edge weights supported on
edges of `G` whose incident sum at every vertex equals `1`. -/
def IsFractionalPerfectMatching [Fintype α] (G : SimpleGraph α) (w : α → α → ℝ) : Prop :=
  (∀ u v, 0 ≤ w u v) ∧
  (∀ u v, w u v ≠ 0 → G.Adj u v) ∧
  (∀ u v, w u v = w v u) ∧
  (∀ u, ∑ v : α, w u v = 1)

/-- Any bijection `π : α ≃ α` mapping every vertex to an adjacent vertex (`∀ v, G.Adj v (π v)`)
induces a half-integral symmetric fractional perfect matching (covering odd- and even-order graphs
uniformly, e.g. cycle shifts and Schrijver cyclic shifts). -/
theorem isFractionalPerfectMatching_of_adjEquiv [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (π : α ≃ α) (hπ_adj : ∀ v, G.Adj v (π v)) :
    IsFractionalPerfectMatching G
      (fun u v => (if v = π u then (1 : ℝ) / 2 else 0) + (if u = π v then (1 : ℝ) / 2 else 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp only
    split_ifs <;> norm_num
  · intro u v hne
    by_cases h1 : v = π u
    · subst h1; exact hπ_adj u
    · by_cases h2 : u = π v
      · subst h2; exact (hπ_adj v).symm
      · simp [h1, h2] at hne
  · intro u v
    ring
  · intro u
    rw [Finset.sum_add_distrib]
    have hs1 : ∑ v : α, (if v = π u then (1 : ℝ) / 2 else 0) = (1 : ℝ) / 2 := by
      simp
    have hs2 : ∑ v : α, (if u = π v then (1 : ℝ) / 2 else 0) = (1 : ℝ) / 2 := by
      have hrew : ∀ v : α, (u = π v) ↔ (π.symm u = v) := fun v => π.symm_apply_eq.symm
      simp_rw [hrew]
      simp
    linarith

/-- Fractional-perfect-matching strong-product independence bound:
if `G` admits a symmetric fractional perfect matching `w`, then
`2 * α(G ⊠ H) ≤ |V(G)| * α(H)`. -/
theorem two_mul_indepNum_strongProd_le_of_fractionalPerfectMatching [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β)
    {w : α → α → ℝ} (hw : IsFractionalPerfectMatching G w) :
    (2 : ℝ) * ((strongProd G H).indepNum : ℝ) ≤ (Fintype.card α : ℝ) * (H.indepNum : ℝ) := by
  classical
  rcases hw with ⟨hw_nonneg, hw_supp, hw_symm, hw_sum⟩
  obtain ⟨S, hS_ind, hS_card⟩ := (strongProd G H).exists_isNIndepSet_indepNum
  let f : α → ℕ := fun u => (S.filter (fun p => p.1 = u)).card
  have hadj_pair : ∀ u v : α, G.Adj u v → f u + f v ≤ H.indepNum := by
    intro u v hadj
    let T₁ : Finset β := (S.filter (fun p => p.1 = u)).image Prod.snd
    let T₂ : Finset β := (S.filter (fun p => p.1 = v)).image Prod.snd
    have hinj1 : Set.InjOn Prod.snd ((S.filter (fun p => p.1 = u) : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hinj2 : Set.InjOn Prod.snd ((S.filter (fun p => p.1 = v) : Finset (α × β)) : Set (α × β)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [T₁, T₂, Finset.mem_image, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨v₁, b₁⟩, ⟨hmem₁, hv₁⟩, hb₁_eq⟩
      rcases hb₂ with ⟨⟨v₂, b₂⟩, ⟨hmem₂, hv₂⟩, hb₂_eq⟩
      simp only at hv₁ hv₂ hb₁_eq hb₂_eq
      rw [hv₁, hb₁_eq] at hmem₁
      rw [hv₂, hb₂_eq] at hmem₂
      have hne : (u, b) ≠ (v, b) := fun h => G.ne_of_adj hadj (congrArg Prod.fst h)
      exact hS_ind hmem₁ hmem₂ hne ⟨hne, Or.inr hadj, Or.inl rfl⟩
    have hunion : H.IsIndepSet ((T₁ ∪ T₂ : Finset β) : Set β) := by
      intro b₁ hb₁ b₂ hb₂ hne hadjH
      simp only [Finset.coe_union, Set.mem_union, T₁, T₂, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
      rcases hb₁ with ⟨⟨v₁, b₁'⟩, ⟨hm₁, rfl⟩, rfl⟩ | ⟨⟨v₁, b₁'⟩, ⟨hm₁, rfl⟩, rfl⟩
      · rcases hb₂ with ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩ | ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadjH⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inr hadj, Or.inr hadjH⟩
      · rcases hb₂ with ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩ | ⟨⟨v₂, b₂'⟩, ⟨hm₂, rfl⟩, rfl⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inr hadj.symm, Or.inr hadjH⟩
        · exact hS_ind hm₁ hm₂ (fun h => hne (congrArg Prod.snd h))
            ⟨fun h => hne (congrArg Prod.snd h), Or.inl rfl, Or.inr hadjH⟩
    calc
      f u + f v = T₁.card + T₂.card := by
        dsimp only [f]
        rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]
      _ = (T₁ ∪ T₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ H.indepNum := hunion.card_le_indepNum
  have hterm : ∀ u v : α, w u v * ((f u : ℝ) + (f v : ℝ)) ≤ w u v * (H.indepNum : ℝ) := by
    intro u v
    by_cases hwz : w u v = 0
    · simp [hwz]
    · have hadj := hw_supp u v hwz
      have hle : ((f u : ℝ) + (f v : ℝ)) ≤ (H.indepNum : ℝ) := by exact_mod_cast hadj_pair u v hadj
      exact mul_le_mul_of_nonneg_left hle (hw_nonneg u v)
  have hsum_S : (S.card : ℝ) = ∑ u : α, (f u : ℝ) := by
    have hnat : S.card = ∑ u : α, f u := by
      dsimp only [f]
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, b⟩; simp
      · intro a _ b _ hab
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hab (hp1.2.symm.trans hp2.2)
    exact_mod_cast hnat
  have hlhs1 : ∑ u : α, ∑ v : α, w u v * (f u : ℝ) = ∑ u : α, (f u : ℝ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hw_sum u, one_mul]
  have hlhs2 : ∑ u : α, ∑ v : α, w u v * (f v : ℝ) = ∑ v : α, (f v : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcol : ∑ u : α, w u v = 1 := by
      simp_rw [hw_symm _ v]
      exact hw_sum v
    rw [← Finset.sum_mul, hcol, one_mul]
  have hrhs : ∑ u : α, ∑ v : α, w u v * (H.indepNum : ℝ) = (Fintype.card α : ℝ) * (H.indepNum : ℝ) := by
    have h1 : ∀ u : α, ∑ v : α, w u v * (H.indepNum : ℝ) = (H.indepNum : ℝ) := fun u => by
      rw [← Finset.sum_mul, hw_sum u, one_mul]
    simp_rw [h1]
    simp
  have htot : ∑ u : α, ∑ v : α, w u v * ((f u : ℝ) + (f v : ℝ)) ≤
      ∑ u : α, ∑ v : α, w u v * (H.indepNum : ℝ) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
  have hsplit_lhs : ∑ u : α, ∑ v : α, w u v * ((f u : ℝ) + (f v : ℝ)) =
      (2 : ℝ) * ((strongProd G H).indepNum : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hlhs1, hlhs2, ← hS_card, hsum_S]
    ring
  linarith

/-- If `G` admits a symmetric fractional perfect matching, then `Λ(G) ≤ |V(G)| / 2`. -/
theorem auxiliaryFactor_le_half_card_of_fractionalPerfectMatching [Fintype α]
    (G : SimpleGraph α) {w : α → α → ℝ} (hw : IsFractionalPerfectMatching G w) :
    auxiliaryFactor G ≤ (Fintype.card α : ℝ) / 2 := by
  apply csSup_le
  · exact ⟨_, 1, Nat.one_pos, ⊥, rfl⟩
  · rintro _ ⟨m, hm, H, rfl⟩
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [div_le_iff₀ (shannonCapacity_pos H)]
    apply shannonCapacity_le_of_pow_bound (strongProd G H)
      (mul_nonneg (by positivity) (le_of_lt (shannonCapacity_pos H)))
    intro n hn
    have hpow_bound : ∀ k : ℕ, ∀ (β : Type) [Fintype β] (K : SimpleGraph β),
        (2 : ℝ) ^ k * ((strongProd (strongPower G k) K).indepNum : ℝ) ≤
          (Fintype.card α : ℝ) ^ k * (K.indepNum : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro β _ K
        have hiso : strongProd (strongPower G 0) K ≃g K :=
          { toEquiv :=
              { toFun := Prod.snd
                invFun := fun b => (Fin.elim0, b)
                left_inv := fun ⟨f, b⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
                right_inv := fun _ => rfl }
            map_rel_iff' := by
              intro ⟨f₁, b₁⟩ ⟨f₂, b₂⟩
              have hf : f₁ = f₂ := funext fun i => Fin.elim0 i
              subst hf
              simp only [strongProd, Equiv.coe_fn_mk]
              exact ⟨fun h => ⟨fun heq => K.ne_of_adj h (congrArg Prod.snd heq), Or.inl trivial, Or.inr h⟩,
                fun ⟨hne, _, hb⟩ => hb.resolve_left (fun heq => hne (by subst heq; rfl))⟩ }
        classical
        rw [indepNum_eq_of_iso hiso]
        simp
      | succ k ih =>
        intro β _ K
        have hsplit : strongPower G (k + 1) ≃g strongProd G (strongPower G k) := by
          have h1 : strongPower G (k + 1) ≃g strongPower G (1 + k) :=
            { toEquiv := Equiv.arrowCongr (finCongr (Nat.add_comm k 1)) (Equiv.refl α)
              map_rel_iff' := by
                intro f g
                simp only [strongPower, Equiv.arrowCongr_apply]
                constructor
                · rintro ⟨hne, hall⟩
                  refine ⟨fun heq => hne (by subst heq; rfl), fun i => ?_⟩
                  simpa using hall ((finCongr (Nat.add_comm k 1)) i)
                · rintro ⟨hne, hall⟩
                  refine ⟨fun heq => hne ?_, fun i => ?_⟩
                  · funext j
                    have := congrFun heq ((finCongr (Nat.add_comm k 1)) j)
                    simpa using this
                  · simpa using hall ((finCongr (Nat.add_comm k 1)).symm i) }
          exact h1.trans ((strongPowerAddIso G 1 k).trans (strongProdIso (strongPowerOneIso G) SimpleGraph.Iso.refl))
        have hiso : strongProd (strongPower G (k + 1)) K ≃g
            strongProd G (strongProd (strongPower G k) K) :=
          (strongProdIso hsplit SimpleGraph.Iso.refl).trans (strongProdAssocIso G _ K)
        classical
        rw [indepNum_eq_of_iso hiso]
        have hstep := two_mul_indepNum_strongProd_le_of_fractionalPerfectMatching G
          (strongProd (strongPower G k) K) hw
        have hih' := ih β K
        calc
          (2 : ℝ) ^ (k + 1) * ((strongProd G (strongProd (strongPower G k) K)).indepNum : ℝ)
              = (2 : ℝ) ^ k * ((2 : ℝ) * ((strongProd G (strongProd (strongPower G k) K)).indepNum : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ k * ((Fintype.card α : ℝ) * ((strongProd (strongPower G k) K).indepNum : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (Fintype.card α : ℝ) * ((2 : ℝ) ^ k * ((strongProd (strongPower G k) K).indepNum : ℝ)) := by ring
          _ ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) ^ k * (K.indepNum : ℝ)) :=
              mul_le_mul_of_nonneg_left hih' (by positivity)
          _ = (Fintype.card α : ℝ) ^ (k + 1) * (K.indepNum : ℝ) := by ring
    classical
    have hiso := strongPowerStrongProdIso G H n
    have hreal : (2 : ℝ) ^ n * ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        (Fintype.card α : ℝ) ^ n * ((strongPower H n).indepNum : ℝ) := by
      rw [indepNum_eq_of_iso hiso]
      exact hpow_bound n (Fin n → Fin m) (strongPower H n)
    have hH : ((strongPower H n).indepNum : ℝ) ≤ (shannonCapacity H) ^ n := by
      have hsup : ((strongPower H n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ shannonCapacity H :=
        le_ciSup (bddAbove_shannonCapacity_range H) ⟨n, hn⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow := pow_le_pow_left₀ (by positivity) hsup n
      rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (Nat.cast_nonneg _),
          one_div_mul_cancel hn_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hdiv : ((strongPower (strongProd G H) n).indepNum : ℝ) ≤
        ((Fintype.card α : ℝ) / 2) ^ n * ((strongPower H n).indepNum : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc
      ((strongPower (strongProd G H) n).indepNum : ℝ)
          ≤ ((Fintype.card α : ℝ) / 2) ^ n * ((strongPower H n).indepNum : ℝ) := hdiv
      _ ≤ ((Fintype.card α : ℝ) / 2) ^ n * (shannonCapacity H) ^ n :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = ((Fintype.card α : ℝ) / 2 * shannonCapacity H) ^ n := (mul_pow _ _ _).symm

/-- If `G` admits a symmetric fractional perfect matching, then `α_f(G) ≤ |V(G)| / 2`. -/
theorem fractionalIndependenceNumber_le_half_card_of_fractionalPerfectMatching [Fintype α]
    (G : SimpleGraph α) {w : α → α → ℝ} (hw : IsFractionalPerfectMatching G w) :
    fractionalIndependenceNumber G ≤ (Fintype.card α : ℝ) / 2 := by
  classical
  rcases hw with ⟨hw_nonneg, hw_supp, hw_symm, hw_sum⟩
  apply csSup_le (fractionalIndependenceNumber_nonempty G)
  rintro s ⟨f, _, hclq, rfl⟩
  have hterm : ∀ u v : α, w u v * (f u + f v) ≤ w u v := by
    intro u v
    by_cases hwz : w u v = 0
    · simp [hwz]
    · have hadj := hw_supp u v hwz
      have hne : u ≠ v := hadj.ne
      have hc : G.IsClique (({u, v} : Finset α) : Set α) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact hadj
        · exact hadj.symm
        · exact absurd rfl hxy
      have hpair : f u + f v ≤ 1 := by
        have h1 := hclq {u, v} hc
        rwa [Finset.sum_pair hne] at h1
      simpa using mul_le_mul_of_nonneg_left hpair (hw_nonneg u v)
  have hlhs1 : ∑ u : α, ∑ v : α, w u v * f u = ∑ u : α, f u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hw_sum u, one_mul]
  have hlhs2 : ∑ u : α, ∑ v : α, w u v * f v = ∑ v : α, f v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcol : ∑ u : α, w u v = 1 := by
      simp_rw [hw_symm _ v]
      exact hw_sum v
    rw [← Finset.sum_mul, hcol, one_mul]
  have hrhs : ∑ u : α, ∑ v : α, w u v = (Fintype.card α : ℝ) := by
    simp_rw [hw_sum]
    simp
  have htot : ∑ u : α, ∑ v : α, w u v * (f u + f v) ≤ ∑ u : α, ∑ v : α, w u v :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
  have h2 : 2 * ∑ u : α, f u ≤ (Fintype.card α : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    rw [hlhs1, hlhs2, hrhs] at htot
    linarith
  linarith

/-- For every finite triangle-free graph `G` admitting a symmetric fractional perfect matching,
`α_f(G) = |V(G)| / 2`. -/
theorem fractionalIndependenceNumber_eq_half_card_of_cliqueFree_fractionalPerfectMatching [Fintype α]
    (G : SimpleGraph α) (htf : G.CliqueFree 3)
    {w : α → α → ℝ} (hw : IsFractionalPerfectMatching G w) :
    fractionalIndependenceNumber G = (Fintype.card α : ℝ) / 2 :=
  le_antisymm
    (fractionalIndependenceNumber_le_half_card_of_fractionalPerfectMatching G hw)
    (half_card_le_fractionalIndependenceNumber_of_cliqueFree G htf)

end BasicCapacity

section OrderedFitCert

variable {V W : Type*} {F : Type*} [Field F]

/-- Standard dot product on `ι → F`. -/
def dotProd {ι : Type*} [Fintype ι] (u v : ι → F) : F :=
  ∑ i : ι, u i * v i

/-- **Haemers Rank Bound (one-letter)**: if `U, V_vec : W → ι → F` satisfy
`dotProd (U x) (V_vec x) ≠ 0` and `dotProd (U x) (V_vec y) = 0` on all separated pairs `x ≠ y`
(`¬ K.Adj x y`), then `K.indepNum ≤ Fintype.card ι`. -/
theorem haemers_indepNum_le [Fintype W] {ι : Type*} [Fintype ι]
    (K : SimpleGraph W) (U V_vec : W → ι → F)
    (hdiag : ∀ x, dotProd (U x) (V_vec x) ≠ 0)
    (hsep : ∀ x y, x ≠ y → ¬ K.Adj x y → dotProd (U x) (V_vec y) = 0) :
    K.indepNum ≤ Fintype.card ι := by
  classical
  obtain ⟨S, hS_ind, hS_card⟩ := K.exists_isNIndepSet_indepNum
  have hli : LinearIndependent F (fun x : S => U x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hdot : dotProd (∑ y : S, g y • U y.1) (V_vec x.1) = 0 := by
      rw [hg]; simp [dotProd]
    have hexpand : dotProd (∑ y : S, g y • U y.1) (V_vec x.1) =
        ∑ y : S, g y * dotProd (U y.1) (V_vec x.1) := by
      simp only [dotProd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexpand] at hdot
    have hsingle : ∑ y : S, g y * dotProd (U y.1) (V_vec x.1) =
        g x * dotProd (U x.1) (V_vec x.1) := by
      refine Finset.sum_eq_single x ?_ (by simp)
      intro y _ hyx
      have hne : y.1 ≠ x.1 := fun h => hyx (Subtype.ext h)
      rw [hsep y.1 x.1 hne (hS_ind y.2 x.2 hne), mul_zero]
    rw [hsingle] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (hdiag x.1)
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  omega

/-- **Haemers Rank Bound (asymptotic Shannon capacity)**: under the same hypotheses,
`shannonCapacity K ≤ Fintype.card ι`. -/
theorem haemers_shannonCapacity_le [Fintype W] {ι : Type*} [Fintype ι]
    (K : SimpleGraph W) (U V_vec : W → ι → F)
    (hdiag : ∀ x, dotProd (U x) (V_vec x) ≠ 0)
    (hsep : ∀ x y, x ≠ y → ¬ K.Adj x y → dotProd (U x) (V_vec y) = 0) :
    shannonCapacity K ≤ (Fintype.card ι : ℝ) := by
  apply shannonCapacity_le_of_pow_bound K (Nat.cast_nonneg _)
  intro n _
  let U_n : (Fin n → W) → (Fin n → ι) → F := fun x f => ∏ i : Fin n, U (x i) (f i)
  let V_n : (Fin n → W) → (Fin n → ι) → F := fun x f => ∏ i : Fin n, V_vec (x i) (f i)
  have hdot_prod : ∀ x y : Fin n → W,
      dotProd (U_n x) (V_n y) = ∏ i : Fin n, dotProd (U (x i)) (V_vec (y i)) := by
    intro x y
    simp only [dotProd, U_n, V_n]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.prod_mul_distrib]
  have hle := haemers_indepNum_le (strongPower K n) U_n V_n
    (fun x => by
      rw [hdot_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag (x i)))
    (fun x y hne hnadj => by
      rw [hdot_prod]
      have hcoord : ∃ i, x i ≠ y i ∧ ¬ K.Adj (x i) (y i) := by
        by_contra hall
        push_neg at hall
        apply hnadj
        refine ⟨hne, fun i => ?_⟩
        by_cases hi : x i = y i
        · exact Or.inl hi
        · exact Or.inr (hall i hi)
      rcases hcoord with ⟨i, hi_ne, hi_nadj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hsep (x i) (y i) hi_ne hi_nadj))
  simp only [Fintype.card_fun, Fintype.card_fin] at hle
  exact_mod_cast hle

/-- An ordered fitting certificate of dimension `r` (bounding matrix rank by `≤ r`) and score bound `B` for `G` over a field `F`
(Chen–Chen–Liang–Mao–Zuoning, Lemma 26.2): `U, V_vec : V → Fin r → F` with nonzero diagonal
inner products and `⟨U x, V_vec y⟩ = 0` on every edge `G.Adj x y` with `score y ≤ score x`. -/
structure OrderedFit (G : SimpleGraph V) (F : Type*) [Field F] (r B : ℕ) where
  U : V → Fin r → F
  V_vec : V → Fin r → F
  score : V → Fin (B + 1)
  diag : ∀ x, dotProd (U x) (V_vec x) ≠ 0
  adj_zero : ∀ x y, G.Adj x y → (score y).1 ≤ (score x).1 → dotProd (U x) (V_vec y) = 0

/-- **Equal-Total-Score Haemers Bound for Ordered Fitting Certificates**:
For any `OrderedFit` of certificate dimension `r` (rank `≤ r`) and score bound `B` for `G` over a field `F`,
every strong power `n ≥ 1` satisfies `Θ((G^{⊠ n})ᶜ) ≤ (n * B + 1) * r ^ n`. -/
theorem OrderedFit.shannonCapacity_compl_strongPower_le [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r B : ℕ} (cert : OrderedFit G F r B) (n : ℕ) :
    shannonCapacity (strongPower G n)ᶜ ≤ ((n * B + 1 : ℕ) : ℝ) * (r : ℝ) ^ n := by
  classical
  let totScore : (Fin n → V) → Fin (n * B + 1) := fun x =>
    ⟨∑ i : Fin n, (cert.score (x i)).1, by
      have hle : ∑ i : Fin n, (cert.score (x i)).1 ≤ ∑ _i : Fin n, B :=
        Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (cert.score (x i)).2)
      simpa [Nat.lt_succ_iff] using hle⟩
  let U_n : (Fin n → V) → (Fin (n * B + 1) × (Fin n → Fin r)) → F := fun x p =>
    if totScore x = p.1 then ∏ i : Fin n, cert.U (x i) (p.2 i) else 0
  let V_n : (Fin n → V) → (Fin (n * B + 1) × (Fin n → Fin r)) → F := fun x p =>
    if totScore x = p.1 then ∏ i : Fin n, cert.V_vec (x i) (p.2 i) else 0
  have hdot_same : ∀ x y : Fin n → V,
      dotProd (U_n x) (V_n y) =
        if totScore x = totScore y then ∏ i : Fin n, dotProd (cert.U (x i)) (cert.V_vec (y i)) else 0 := by
    intro x y
    simp only [dotProd, U_n, V_n, Fintype.sum_prod_type]
    by_cases hxy : totScore x = totScore y
    · rw [if_pos hxy]
      have hsum_eq : ∑ b : Fin (n * B + 1), ∑ f : Fin n → Fin r,
          (if totScore x = b then ∏ i, cert.U (x i) (f i) else 0) *
          (if totScore y = b then ∏ i, cert.V_vec (y i) (f i) else 0) =
          ∑ f : Fin n → Fin r, (∏ i, cert.U (x i) (f i)) * (∏ i, cert.V_vec (y i) (f i)) := by
        rw [Finset.sum_eq_single (totScore x)]
        · simp [hxy]
        · intro b _ hb
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [Ne.symm hb]
        · simp
      rw [hsum_eq, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.prod_mul_distrib]
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun f _ => ?_
      by_cases hxb : totScore x = b
      · have hyb : totScore y ≠ b := fun h => hxy (hxb.trans h.symm)
        simp [hxb, hyb]
      · simp [hxb]
  have hle := haemers_shannonCapacity_le (strongPower G n)ᶜ U_n V_n
    (fun x => by
      rw [hdot_same, if_pos rfl]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => cert.diag (x i)))
    (fun x y hne hnadj => by
      rw [hdot_same]
      split_ifs with hsc
      · have hadj : (strongPower G n).Adj x y := by
          by_contra hna
          exact hnadj ⟨hne, hna⟩
        have hex : ∃ i, G.Adj (x i) (y i) ∧ (cert.score (y i)).1 ≤ (cert.score (x i)).1 := by
          by_contra hall
          push_neg at hall
          have hle_all : ∀ i, (cert.score (x i)).1 ≤ (cert.score (y i)).1 := by
            intro i
            rcases hadj.2 i with heq | hG
            · rw [heq]
            · exact le_of_lt (hall i hG)
          have hex_ne : ∃ i, x i ≠ y i := by
            by_contra h
            push_neg at h
            exact hne (funext h)
          rcases hex_ne with ⟨i₀, hi₀⟩
          have hi₀_adj : G.Adj (x i₀) (y i₀) := (hadj.2 i₀).resolve_left hi₀
          have hlt : ∑ i : Fin n, (cert.score (x i)).1 < ∑ i : Fin n, (cert.score (y i)).1 :=
            Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ i₀, hall i₀ hi₀_adj⟩
          have hsc_val : ∑ i : Fin n, (cert.score (x i)).1 = ∑ i : Fin n, (cert.score (y i)).1 :=
            congrArg Fin.val hsc
          omega
        rcases hex with ⟨i, hG, hsc_i⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (cert.adj_zero (x i) (y i) hG hsc_i)
      · rfl)
  simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using hle

/-- Elementary asymptotic `(n * B + 1)^{1/n} → 1` as `n → ∞`. -/
lemma tendsto_linear_rpow_inv (B : ℕ) :
    Filter.Tendsto (fun n : ℕ => ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) * (B + 1 : ℝ)) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hB : (0 : ℝ) < (B + 1 : ℝ) := by positivity
    have ha : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) :=
      tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    have hb : Filter.Tendsto (fun n : ℕ => ((B + 1 : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
      have hzero : Filter.Tendsto (fun n : ℕ => Real.log (B + 1 : ℝ) * ((1 : ℝ) / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using hinv.const_mul (Real.log (B + 1 : ℝ))
      have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log (B + 1 : ℝ) * ((1 : ℝ) / (n : ℝ))))
          Filter.atTop (nhds 1) := by
        have := Real.continuous_exp.continuousAt.tendsto.comp hzero
        simpa [Function.comp_def, Real.exp_zero] using this
      refine hexp.congr fun n => ?_
      rw [Real.rpow_def_of_pos hB]
    have hmul := ha.mul hb
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [Real.mul_rpow (Nat.cast_nonneg n) (le_of_lt hB)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact Real.one_le_rpow (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hle : ((n * B + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (B + 1 : ℝ) := by
      push_cast
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)

/-- **Ordered Fitting Certificate Lower Bound (Lemma 26.2)**:
Any `OrderedFit` of certificate dimension `r > 0` (rank `≤ r`) for a nonempty finite graph `G` over any field `F`
certifies `|V(G)| / r ≤ Λ(G)`. -/
theorem OrderedFit.auxiliaryFactor_ge [Fintype V] [Nonempty V] {G : SimpleGraph V} {r B : ℕ}
    (hr : 0 < r) (cert : OrderedFit G F r B) :
    (Fintype.card V : ℝ) / (r : ℝ) ≤ auxiliaryFactor G := by
  classical
  have hpow_le : ∀ n : ℕ, 0 < n →
      ((Fintype.card V : ℝ) / (r : ℝ)) ≤
        auxiliaryFactor G * ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    intro n hn
    let D := (strongPower G n)ᶜ
    haveI : Nonempty (Fin n → V) := ⟨fun _ => Classical.arbitrary V⟩
    have hdiag_ind : (strongProd (strongPower G n) D).IsIndepSet
        ((Finset.univ.image (fun x : Fin n → V => (x, x)) : Finset _) : Set _) := by
      intro p hp q hq hne hadj
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hp hq
      rcases hp with ⟨x, rfl⟩
      rcases hq with ⟨y, rfl⟩
      have hxy : x ≠ y := fun h => hne (by subst h; rfl)
      rcases hadj.2.1 with heq | h1
      · exact hxy heq
      · rcases hadj.2.2 with heq | h2
        · exact hxy heq
        · exact h2.2 h1
    have hcard_diag : Fintype.card V ^ n ≤ (strongProd (strongPower G n) D).indepNum := by
      have hinj : Function.Injective (fun x : Fin n → V => (x, x)) := fun _ _ h => (Prod.mk.inj h).1
      calc
        Fintype.card V ^ n = Fintype.card (Fin n → V) := by simp
        _ = (Finset.univ.image (fun x : Fin n → V => (x, x))).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (strongProd (strongPower G n) D).indepNum := hdiag_ind.card_le_indepNum
    have hTheta_ge : (Fintype.card V : ℝ) ^ n ≤ shannonCapacity (strongProd (strongPower G n) D) := by
      have h1 : (strongProd (strongPower G n) D).indepNum ≤
          (strongPower (strongProd (strongPower G n) D) 1).indepNum := by
        rw [indepNum_eq_of_iso (strongPowerOneIso _)]
      have hcast : ((Fintype.card V : ℝ) ^ n) ≤
          ((strongPower (strongProd (strongPower G n) D) 1).indepNum : ℝ) := by
        exact_mod_cast le_trans hcard_diag h1
      calc
        (Fintype.card V : ℝ) ^ n
            = ((Fintype.card V : ℝ) ^ n) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by simp
        _ ≤ ((strongPower (strongProd (strongPower G n) D) 1).indepNum : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hcast (by positivity)
        _ ≤ shannonCapacity (strongProd (strongPower G n) D) :=
            le_ciSup (bddAbove_shannonCapacity_range (strongProd (strongPower G n) D)) ⟨1, Nat.one_pos⟩
    have hprod_le : shannonCapacity (strongProd (strongPower G n) D) ≤
        (auxiliaryFactor G) ^ n * (((n * B + 1 : ℕ) : ℝ) * (r : ℝ) ^ n) :=
      le_trans (shannonCapacity_strongProd_strongPower_le G D n)
        (mul_le_mul_of_nonneg_left (cert.shannonCapacity_compl_strongPower_le n)
          (pow_nonneg (auxiliaryFactor_nonneg G) n))
    have hcomb : ((Fintype.card V : ℝ) / (r : ℝ)) ^ n ≤
        (auxiliaryFactor G) ^ n * ((n * B + 1 : ℕ) : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h := le_trans hTheta_ge hprod_le
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hroot := Real.rpow_le_rpow (by positivity) hcomb (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    rw [← Real.rpow_natCast ((Fintype.card V : ℝ) / (r : ℝ)) n,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hroot
    rw [Real.mul_rpow (pow_nonneg (auxiliaryFactor_nonneg G) n) (by positivity),
        ← Real.rpow_natCast (auxiliaryFactor G) n,
        ← Real.rpow_mul (auxiliaryFactor_nonneg G), mul_one_div_cancel hn_pos.ne',
        Real.rpow_one] at hroot
    exact hroot
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ => auxiliaryFactor G * ((n * B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (auxiliaryFactor G)) := by
    simpa using (tendsto_linear_rpow_inv B).const_mul (auxiliaryFactor G)
  exact ge_of_tendsto htend_rhs (by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact hpow_le n hn)

/-- **Two-Block Linear-Algebra Lifting Lemma**:
Given a two-block graph `G` on `A ⊕ B` with vectors `R : A → Fin r → F` and `L : B → Fin r → F`,
and scores `sA : A → Fin (bA + 1)` and `sB : B → Fin (bB + 1)` such that:
1. Adjacent vertices within `A` have distinct `sA`-scores (`hsA_ne`), and adjacent vertices
   within `B` have distinct `sB`-scores (`hsB_ne`);
2. Cross-edges are orthogonal: `G.Adj (inl a) (inr b) → dotProd (R a) (L b) = 0`;
3. Within `A`, `R a` lies outside the span of `{R a' | sA a' < sA a ∧ G.Adj (inl a') (inl a)}`;
4. Within `B`, `L b` lies outside the span of `{L b' | sB b < sB b' ∧ G.Adj (inr b) (inr b')}`;
then `G` admits an `OrderedFit` of certificate dimension `r` (rank `≤ r`) over `F`
(without requiring `(R, L)` to span `F^r`). -/
noncomputable def OrderedFit.of_twoBlock {A B : Type*} {r bA bB : ℕ}
    (G : SimpleGraph (A ⊕ B))
    (R : A → Fin r → F) (L : B → Fin r → F)
    (sA : A → Fin (bA + 1)) (sB : B → Fin (bB + 1))
    (hsA_ne : ∀ a₁ a₂, G.Adj (Sum.inl a₁) (Sum.inl a₂) → sA a₁ ≠ sA a₂)
    (hsB_ne : ∀ b₁ b₂, G.Adj (Sum.inr b₁) (Sum.inr b₂) → sB b₁ ≠ sB b₂)
    (hcross : ∀ a b, G.Adj (Sum.inl a) (Sum.inr b) → dotProd (R a) (L b) = 0)
    (hA : ∀ a, R a ∉ Submodule.span F { v : Fin r → F |
      ∃ a', (sA a').1 < (sA a).1 ∧ G.Adj (Sum.inl a') (Sum.inl a) ∧ v = R a' })
    (hB : ∀ b, L b ∉ Submodule.span F { v : Fin r → F |
      ∃ b', (sB b).1 < (sB b').1 ∧ G.Adj (Sum.inr b) (Sum.inr b') ∧ v = L b' }) :
    OrderedFit G F r (bA + bB + 1) := by
  classical
  have exists_dual : ∀ (S : Submodule F (Fin r → F)) (x : Fin r → F), x ∉ S →
      ∃ w : Fin r → F, dotProd x w ≠ 0 ∧ ∀ v ∈ S, dotProd v w = 0 := by
    intro S x hx
    obtain ⟨φ, hφx, hφS⟩ := S.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hbasis : ∀ z : Fin r → F, z = ∑ i : Fin r, z i • Pi.single i (1 : F) := by
      intro z; ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hdot_eq : ∀ z : Fin r → F, dotProd z (fun i => φ (Pi.single i 1)) = φ z := by
      intro z
      conv_rhs => rw [hbasis z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    refine ⟨fun i => φ (Pi.single i 1), ?_, ?_⟩
    · rw [hdot_eq]; exact hφx
    · intro v hv
      rw [hdot_eq]
      have hmem : φ v ∈ (⊥ : Submodule F F) := by
        rw [← hφS]
        exact ⟨v, hv, rfl⟩
      exact hmem
  choose φ hφ_diag hφ_zero using fun a => exists_dual _ (R a) (hA a)
  choose ψ hψ_diag hψ_zero using fun b => exists_dual _ (L b) (hB b)
  exact
    { U := Sum.elim R ψ
      V_vec := Sum.elim φ L
      score := Sum.elim
        (fun a => ⟨bB + 1 + (bA - (sA a).1), by omega⟩)
        (fun b => ⟨bB - (sB b).1, by omega⟩)
      diag := by
        rintro (a | b)
        · exact hφ_diag a
        · simpa [dotProd, mul_comm] using hψ_diag b
      adj_zero := by
        rintro (a₁ | b₁) (a₂ | b₂) hadj hsc
        · simp only [Sum.elim_inl] at hsc ⊢
          have hle : (sA a₁).1 ≤ (sA a₂).1 := by
            have h1 := (sA a₁).2; have h2 := (sA a₂).2; omega
          have hne : (sA a₁).1 ≠ (sA a₂).1 := fun h => hsA_ne a₁ a₂ hadj (Fin.ext h)
          have hlt : (sA a₁).1 < (sA a₂).1 := lt_of_le_of_ne hle hne
          exact hφ_zero a₂ (R a₁) (Submodule.subset_span ⟨a₁, hlt, hadj, rfl⟩)
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact hcross a₁ b₂ hadj
        · simp only [Sum.elim_inl, Sum.elim_inr] at hsc
          omega
        · simp only [Sum.elim_inr] at hsc ⊢
          have hle : (sB b₁).1 ≤ (sB b₂).1 := by
            have h1 := (sB b₁).2; have h2 := (sB b₂).2; omega
          have hne : (sB b₁).1 ≠ (sB b₂).1 := fun h => hsB_ne b₁ b₂ hadj (Fin.ext h)
          have hlt : (sB b₁).1 < (sB b₂).1 := lt_of_le_of_ne hle hne
          have h0 := hψ_zero b₁ (L b₂) (Submodule.subset_span ⟨b₂, hlt, hadj, rfl⟩)
          simpa [dotProd, mul_comm] using h0 }

end OrderedFitCert

end TruthMines.ShannonCapacityComputability

