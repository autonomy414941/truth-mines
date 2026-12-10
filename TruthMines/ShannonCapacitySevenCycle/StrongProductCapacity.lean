import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-!
# Strong Graph Products, Strong Graph Powers, and Shannon Capacity

Defines the binary strong product `strongProd` (`G ⊠ H`), the indexed strong graph power
`strongPower G d` on `Fin d → V`, and the right-associated iterated binary strong product
`iterStrongProd G d`, proving their canonical graph isomorphisms (`strongPowerOneIso`,
`strongPowerAddIso`, `strongPowerIsoIter`) and the invariance of `SimpleGraph.indepNum` under
graph isomorphism.

Defines the Shannon capacity
`shannonCapacity G = ⨆ n : {n : ℕ // 0 < n}, ((strongPower G n.1).indepNum : ℝ) ^ (1 / (n.1 : ℝ))`,
proves supermultiplicativity of `indepNum` under coordinate concatenation (`Fin.addCases`), proves
boundedness of the normalized root sequence by `Fintype.card V`, and establishes the rational root
certificate theorem `shannonCapacity_gt_of_indepSet`: any independent set of cardinality at least
`M` in `strongPower G d` (`d > 0`) with `q ^ d < p ^ d * M` (`p > 0`) certifies
`(q : ℝ) / (p : ℝ) < shannonCapacity G`.
-/

set_option autoImplicit false

namespace TruthMines.ShannonCapacitySevenCycle

open SimpleGraph

section StrongProducts

variable {α β : Type*}

/-- The binary strong product `G ⊠ H` of two simple graphs: two distinct pairs `(a₁, b₁)` and
`(a₂, b₂)` are adjacent iff each coordinate is either equal or adjacent in its factor graph. -/
def strongProd (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α × β) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) ∧ (x.2 = y.2 ∨ H.Adj x.2 y.2)
  symm.symm _ _ h := ⟨h.1.symm, h.2.1.imp Eq.symm (fun ha => ha.symm),
    h.2.2.imp Eq.symm (fun hb => hb.symm)⟩
  loopless.irrefl _ h := h.1 rfl

/-- The `d`-fold strong graph power `G^{\boxtimes d}` on vertex set `Fin d → α`: two distinct
words `f, g` are adjacent iff at every coordinate `i`, either `f i = g i` or `G.Adj (f i) (g i)`. -/
def strongPower (G : SimpleGraph α) (d : ℕ) : SimpleGraph (Fin d → α) where
  Adj f g := f ≠ g ∧ ∀ i : Fin d, f i = g i ∨ G.Adj (f i) (g i)
  symm.symm _ _ h := ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm (fun ha => ha.symm)⟩
  loopless.irrefl _ h := h.1 rfl

/-- Non-confusability (strong separation) of two words in `G^{\boxtimes d}`: there exists a
coordinate `i` where `f i ≠ g i` and `¬ G.Adj (f i) (g i)`. -/
def WordSeparated (G : SimpleGraph α) {d : ℕ} (f g : Fin d → α) : Prop :=
  ∃ i : Fin d, f i ≠ g i ∧ ¬ G.Adj (f i) (g i)

theorem WordSeparated.ne {G : SimpleGraph α} {d : ℕ} {f g : Fin d → α}
    (h : WordSeparated G f g) : f ≠ g := by
  rcases h with ⟨i, hne, _⟩
  intro heq
  exact hne (congrFun heq i)

theorem WordSeparated.symm {G : SimpleGraph α} {d : ℕ} {f g : Fin d → α}
    (h : WordSeparated G f g) : WordSeparated G g f := by
  rcases h with ⟨i, hne, hnadj⟩
  exact ⟨i, hne.symm, fun hadj => hnadj hadj.symm⟩

theorem WordSeparated.not_adj {G : SimpleGraph α} {d : ℕ} {f g : Fin d → α}
    (h : WordSeparated G f g) : ¬ (strongPower G d).Adj f g := by
  rcases h with ⟨i, hne, hnadj⟩
  intro hadj
  rcases hadj.2 i with heq | ha
  · exact hne heq
  · exact hnadj ha

theorem isIndepSet_strongPower_of_pairwise_separated {G : SimpleGraph α} {d : ℕ}
    {S : Set (Fin d → α)}
    (hsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → WordSeparated G f g) :
    (strongPower G d).IsIndepSet S := by
  rw [isIndepSet_iff]
  intro f hf g hg hne
  exact (hsep f hf g hg hne).not_adj

/-- Coordinate concatenation `Fin (d₁ + d₂) → α` of a `d₁`-word and a `d₂`-word via
`Fin.addCases`. -/
def concatWords {d₁ d₂ : ℕ} (u : Fin d₁ → α) (v : Fin d₂ → α) : Fin (d₁ + d₂) → α :=
  Fin.addCases u v

@[simp]
theorem concatWords_castAdd {d₁ d₂ : ℕ} (u : Fin d₁ → α) (v : Fin d₂ → α) (i : Fin d₁) :
    concatWords u v (Fin.castAdd d₂ i) = u i :=
  Fin.addCases_left i

@[simp]
theorem concatWords_natAdd {d₁ d₂ : ℕ} (u : Fin d₁ → α) (v : Fin d₂ → α) (j : Fin d₂) :
    concatWords u v (Fin.natAdd d₁ j) = v j :=
  Fin.addCases_right j

theorem concatWords_injective {d₁ d₂ : ℕ} :
    Function.Injective (fun p : (Fin d₁ → α) × (Fin d₂ → α) => concatWords p.1 p.2) := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  apply Prod.ext
  · funext i
    have hi := congrFun h (Fin.castAdd d₂ i)
    simpa using hi
  · funext j
    have hj := congrFun h (Fin.natAdd d₁ j)
    simpa using hj

theorem wordSeparated_concatWords_left {G : SimpleGraph α} {d₁ d₂ : ℕ}
    {u₁ u₂ : Fin d₁ → α} (v₁ v₂ : Fin d₂ → α) (h : WordSeparated G u₁ u₂) :
    WordSeparated G (concatWords u₁ v₁) (concatWords u₂ v₂) := by
  rcases h with ⟨i, hne, hnadj⟩
  refine ⟨Fin.castAdd d₂ i, ?_, ?_⟩
  · simpa using hne
  · simpa using hnadj

theorem wordSeparated_concatWords_right {G : SimpleGraph α} {d₁ d₂ : ℕ}
    (u₁ u₂ : Fin d₁ → α) {v₁ v₂ : Fin d₂ → α} (h : WordSeparated G v₁ v₂) :
    WordSeparated G (concatWords u₁ v₁) (concatWords u₂ v₂) := by
  rcases h with ⟨j, hne, hnadj⟩
  refine ⟨Fin.natAdd d₁ j, ?_, ?_⟩
  · simpa using hne
  · simpa using hnadj

/-- Canonical graph isomorphism `G^{\boxtimes 1} ≃g G`. -/
def strongPowerOneIso (G : SimpleGraph α) : strongPower G 1 ≃g G where
  toEquiv := Equiv.funUnique (Fin 1) α
  map_rel_iff' := by
    intro f g
    simp only [Equiv.funUnique_apply, Fin.default_eq_zero, strongPower]
    constructor
    · intro h
      have hne : f ≠ g := by
        intro heq
        exact G.ne_of_adj h (congrFun heq 0)
      refine ⟨hne, ?_⟩
      intro i
      fin_cases i
      exact Or.inr h
    · rintro ⟨hne, hall⟩
      rcases hall 0 with heq | hadj
      · exfalso
        apply hne
        funext i
        fin_cases i
        exact heq
      · exact hadj

/-- Canonical graph isomorphism `G^{\boxtimes (d₁ + d₂)} ≃g G^{\boxtimes d₁} ⊠ G^{\boxtimes d₂}`. -/
def strongPowerAddIso (G : SimpleGraph α) (d₁ d₂ : ℕ) :
    strongPower G (d₁ + d₂) ≃g strongProd (strongPower G d₁) (strongPower G d₂) where
  toEquiv :=
    { toFun := fun f => (fun i => f (Fin.castAdd d₂ i), fun j => f (Fin.natAdd d₁ j))
      invFun := fun p => concatWords p.1 p.2
      left_inv := fun f => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [concatWords]
      right_inv := fun ⟨u, v⟩ => by
        apply Prod.ext <;> funext x <;> simp }
  map_rel_iff' := by
    intro f g
    let fL : Fin d₁ → α := fun i => f (Fin.castAdd d₂ i)
    let fR : Fin d₂ → α := fun j => f (Fin.natAdd d₁ j)
    let gL : Fin d₁ → α := fun i => g (Fin.castAdd d₂ i)
    let gR : Fin d₂ → α := fun j => g (Fin.natAdd d₁ j)
    change ((fL, fR) ≠ (gL, gR) ∧
        (fL = gL ∨ (fL ≠ gL ∧ ∀ i, fL i = gL i ∨ G.Adj (fL i) (gL i))) ∧
        (fR = gR ∨ (fR ≠ gR ∧ ∀ j, fR j = gR j ∨ G.Adj (fR j) (gR j)))) ↔
      (f ≠ g ∧ ∀ k : Fin (d₁ + d₂), f k = g k ∨ G.Adj (f k) (g k))
    have hne_iff : (fL, fR) ≠ (gL, gR) ↔ f ≠ g := by
      rw [ne_eq, ne_eq, not_iff_not]
      constructor
      · intro h
        have h1 : fL = gL := congrArg Prod.fst h
        have h2 : fR = gR := congrArg Prod.snd h
        funext k
        refine Fin.addCases (fun i => congrFun h1 i) (fun j => congrFun h2 j) k
      · intro h
        subst h
        rfl
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨hne_iff.mp hne, fun k => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rcases h1 with heq | ⟨_, hi⟩
        · exact Or.inl (congrFun heq i)
        · exact hi i
      · rcases h2 with heq | ⟨_, hj⟩
        · exact Or.inl (congrFun heq j)
        · exact hj j
    · rintro ⟨hne, hall⟩
      refine ⟨hne_iff.mpr hne, ?_, ?_⟩
      · by_cases hL : fL = gL
        · exact Or.inl hL
        · exact Or.inr ⟨hL, fun i => hall (Fin.castAdd d₂ i)⟩
      · by_cases hR : fR = gR
        · exact Or.inl hR
        · exact Or.inr ⟨hR, fun j => hall (Fin.natAdd d₁ j)⟩

/-- Vertex type of the right-associated iterated binary strong product `G ⊠ (G ⊠ …)`. -/
def IterVertex (α : Type*) : ℕ → Type _
  | 0 => PUnit
  | 1 => α
  | d + 2 => α × IterVertex α (d + 1)

/-- Right-associated iterated binary strong product of `G`. -/
def iterStrongProd (G : SimpleGraph α) : (d : ℕ) → SimpleGraph (IterVertex α d)
  | 0 => ⊥
  | 1 => G
  | d + 2 => strongProd G (iterStrongProd G (d + 1))

/-- Graph isomorphism invariance of binary strong product. -/
def strongProdIso {α' β' : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph α'}
    {H₁ : SimpleGraph β} {H₂ : SimpleGraph β'} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    strongProd G₁ H₁ ≃g strongProd G₂ H₂ where
  toEquiv := Equiv.prodCongr eG.toEquiv eH.toEquiv
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (eG a₁, eH b₁) ≠ (eG a₂, eH b₂) ∧
        (eG a₁ = eG a₂ ∨ G₂.Adj (eG a₁) (eG a₂)) ∧
        (eH b₁ = eH b₂ ∨ H₂.Adj (eH b₁) (eH b₂)) ↔
      (a₁, b₁) ≠ (a₂, b₂) ∧ (a₁ = a₂ ∨ G₁.Adj a₁ a₂) ∧ (b₁ = b₂ ∨ H₁.Adj b₁ b₂)
    simp only [ne_eq, Prod.mk.injEq, eG.injective.eq_iff, eH.injective.eq_iff,
      eG.map_rel_iff, eH.map_rel_iff]

def strongPowerCongr (G : SimpleGraph α) {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    strongPower G d₁ ≃g strongPower G d₂ :=
  h ▸ SimpleGraph.Iso.refl

/-- Canonical graph isomorphism between `strongPower G d` and the iterated binary strong product
`iterStrongProd G d` for every `d : ℕ`. -/
def strongPowerIsoIter (G : SimpleGraph α) : (d : ℕ) → strongPower G d ≃g iterStrongProd G d
  | 0 =>
      { toEquiv :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ i => i.elim0
            left_inv := fun f => by funext i; exact i.elim0
            right_inv := fun u => by cases u; rfl }
        map_rel_iff' := by
          intro f g
          simp only [iterStrongProd, bot_adj, strongPower, false_iff, not_and]
          intro hne
          exfalso
          apply hne
          funext i
          exact i.elim0 }
  | 1 => strongPowerOneIso G
  | d + 2 =>
      let eSplit : strongPower G (1 + (d + 1)) ≃g
          strongProd (strongPower G 1) (strongPower G (d + 1)) :=
        strongPowerAddIso G 1 (d + 1)
      let eCast : strongPower G (d + 2) ≃g strongPower G (1 + (d + 1)) :=
        strongPowerCongr G (by omega)
      eCast.trans (eSplit.trans (strongProdIso (strongPowerOneIso G) (strongPowerIsoIter G (d + 1))))

/-- Graph isomorphism preserves `indepNum`. -/
theorem indepNum_eq_of_iso [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    G.indepNum = H.indepNum := by
  unfold SimpleGraph.indepNum
  congr 1
  ext n
  constructor
  · rintro ⟨s, hInd, rfl⟩
    refine ⟨s.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    rw [isIndepSet_iff] at hInd ⊢
    intro x hx y hy hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨y₀, hy₀, rfl⟩
    have hne₀ : x₀ ≠ y₀ := fun h => hne (by simp [h])
    rw [show (e.toEquiv.toEmbedding x₀ : β) = e x₀ from rfl,
        show (e.toEquiv.toEmbedding y₀ : β) = e y₀ from rfl, e.map_rel_iff]
    exact hInd hx₀ hy₀ hne₀
  · rintro ⟨t, hInd, rfl⟩
    refine ⟨t.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    rw [isIndepSet_iff] at hInd ⊢
    intro x hx y hy hne
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨y₀, hy₀, rfl⟩
    have hne₀ : x₀ ≠ y₀ := fun h => hne (by simp [h])
    rw [show (e.symm.toEquiv.toEmbedding x₀ : α) = e.symm x₀ from rfl,
        show (e.symm.toEquiv.toEmbedding y₀ : α) = e.symm y₀ from rfl, e.symm.map_rel_iff]
    exact hInd hx₀ hy₀ hne₀

end StrongProducts

section ShannonCapacity

/-- Every finite graph has independence number bounded above by `Fintype.card V`. -/
theorem indepNum_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  rcases G.exists_isNIndepSet_indepNum with ⟨s, _, hcard⟩
  rw [← hcard]
  exact s.card_le_univ

/-- Product of independent sets in `G^{\boxtimes d₁}` and `G^{\boxtimes d₂}` yields an independent
set of product cardinality in `G^{\boxtimes (d₁ + d₂)}`. -/
theorem mul_le_indepNum_strongPower_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : ℕ) :
    (strongPower G d₁).indepNum * (strongPower G d₂).indepNum ≤
      (strongPower G (d₁ + d₂)).indepNum := by
  rcases (strongPower G d₁).exists_isNIndepSet_indepNum with ⟨s₁, hs₁, hcard₁⟩
  rcases (strongPower G d₂).exists_isNIndepSet_indepNum with ⟨s₂, hs₂, hcard₂⟩
  let prodSet : Finset (Fin (d₁ + d₂) → V) :=
    (s₁ ×ˢ s₂).map ⟨fun p => concatWords p.1 p.2, concatWords_injective⟩
  have hInd : (strongPower G (d₁ + d₂)).IsIndepSet (prodSet : Set (Fin (d₁ + d₂) → V)) := by
    rw [isIndepSet_iff] at hs₁ hs₂ ⊢
    intro f hf g hg hne hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hf) with ⟨⟨u₁, v₁⟩, hp₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hg) with ⟨⟨u₂, v₂⟩, hp₂, rfl⟩
    rcases Finset.mem_product.mp hp₁ with ⟨hu₁, hv₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hu₂, hv₂⟩
    by_cases hu : u₁ = u₂
    · have hv : v₁ ≠ v₂ := by
        intro hv_eq
        apply hne
        simp [hu, hv_eq]
      apply hs₂ hv₁ hv₂ hv
      exact ⟨hv, fun j => by simpa using hadj.2 (Fin.natAdd d₁ j)⟩
    · apply hs₁ hu₁ hu₂ hu
      exact ⟨hu, fun i => by simpa using hadj.2 (Fin.castAdd d₂ i)⟩
  have hle : prodSet.card ≤ (strongPower G (d₁ + d₂)).indepNum := hInd.card_le_indepNum
  simpa [prodSet, Finset.card_map, Finset.card_product, hcard₁, hcard₂] using hle

/-- Block concatenation lower bound: `M ≤ α(G^{\boxtimes d})` implies `M ^ k ≤ α(G^{\boxtimes (d * k)})`
for all `k : ℕ`. -/
theorem pow_le_indepNum_strongPower_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {d M : ℕ} (hM : M ≤ (strongPower G d).indepNum) :
    ∀ k : ℕ, M ^ k ≤ (strongPower G (d * k)).indepNum
  | 0 => by
      simp only [pow_zero, Nat.mul_zero]
      have hne : ({(fun i : Fin 0 => i.elim0)} : Finset (Fin 0 → V)).card = 1 := rfl
      have hInd : (strongPower G 0).IsIndepSet
          (({(fun i : Fin 0 => i.elim0)} : Finset (Fin 0 → V)) : Set (Fin 0 → V)) := by
        rw [isIndepSet_iff]
        intro f hf g hg hne'
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hf hg
        exact False.elim (hne' (hf.trans hg.symm))
      simpa [hne] using hInd.card_le_indepNum
  | k + 1 => by
      rw [pow_succ, Nat.mul_succ]
      calc
        M ^ k * M ≤ (strongPower G (d * k)).indepNum * (strongPower G d).indepNum :=
          Nat.mul_le_mul (pow_le_indepNum_strongPower_mul G hM k) hM
        _ ≤ (strongPower G (d * k + d)).indepNum :=
          mul_le_indepNum_strongPower_add G (d * k) d

/-- The Shannon capacity `Θ(G) = sup_{n ≥ 1} α(G^{\boxtimes n})^{1/n}` of a finite simple graph. -/
noncomputable def shannonCapacity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ n : {n : ℕ // 0 < n}, ((strongPower G n.1).indepNum : ℝ) ^ ((1 : ℝ) / (n.1 : ℝ))

theorem bddAbove_shannonCapacity_range {V : Type*} [Fintype V] (G : SimpleGraph V) :
    BddAbove (Set.range fun n : {n : ℕ // 0 < n} =>
      ((strongPower G n.1).indepNum : ℝ) ^ ((1 : ℝ) / (n.1 : ℝ))) := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  have hcard : (strongPower G n).indepNum ≤ Fintype.card V ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin] using indepNum_le_card (strongPower G n)
  have hcast : ((strongPower G n).indepNum : ℝ) ≤ ((Fintype.card V : ℝ) ^ n) := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
  calc
    ((strongPower G n).indepNum : ℝ) ^ ((1 : ℝ) / (n : ℝ))
        ≤ ((Fintype.card V : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcast hpos
    _ = (Fintype.card V : ℝ) := by
      rw [← Real.rpow_natCast (Fintype.card V : ℝ) n,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [mul_one_div_cancel hne, Real.rpow_one]

/-- **Rational Root Lower Bound Certificate for Shannon Capacity**:
If `S` is a finite independent set in `strongPower G d` (`d > 0`) of cardinality at least `M`,
and `q ^ d < p ^ d * M` with `p > 0`, then `(q : ℝ) / (p : ℝ) < shannonCapacity G`. -/
theorem shannonCapacity_gt_of_indepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    {d M p q : ℕ} (hd : 0 < d) {S : Finset (Fin d → V)}
    (hInd : (strongPower G d).IsIndepSet (S : Set (Fin d → V)))
    (hCard : M ≤ S.card) (hp : 0 < p) (hStrict : q ^ d < p ^ d * M) :
    (q : ℝ) / (p : ℝ) < shannonCapacity G := by
  have hAlpha : M ≤ (strongPower G d).indepNum := le_trans hCard hInd.card_le_indepNum
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqp_nonneg : (0 : ℝ) ≤ (q : ℝ) / (p : ℝ) := by positivity
  have hpow_lt : ((q : ℝ) / (p : ℝ)) ^ d < (M : ℝ) := by
    rw [div_pow, div_lt_iff₀ (pow_pos hpR d)]
    have hcast : ((q : ℝ) ^ d) < (M : ℝ) * ((p : ℝ) ^ d) := by
      rw [mul_comm]
      exact_mod_cast hStrict
    exact hcast
  have hroot_lt : (q : ℝ) / (p : ℝ) < (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : (((q : ℝ) / (p : ℝ)) ^ d) ^ ((1 : ℝ) / (d : ℝ)) <
        (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
      Real.rpow_lt_rpow (pow_nonneg hqp_nonneg d) hpow_lt (by positivity)
    have h2 : (((q : ℝ) / (p : ℝ)) ^ d) ^ ((1 : ℝ) / (d : ℝ)) = (q : ℝ) / (p : ℝ) := by
      rw [← Real.rpow_natCast ((q : ℝ) / (p : ℝ)) d, ← Real.rpow_mul hqp_nonneg,
          mul_one_div_cancel hdR.ne', Real.rpow_one]
    rwa [h2] at h1
  have hroot_le_alpha :
      (M : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
        ((strongPower G d).indepNum : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hAlpha) (by positivity)
  have halpha_le_cap :
      ((strongPower G d).indepNum : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ shannonCapacity G := by
    exact le_ciSup (bddAbove_shannonCapacity_range G) ⟨d, hd⟩
  exact lt_of_lt_of_le hroot_lt (le_trans hroot_le_alpha halpha_le_cap)

end ShannonCapacity

section SevenCycle

/-- Computable Boolean check for strong separation (non-confusability) of two vertices in `C₇`:
both indices lie in `0..6` and their cyclic distance is at least `2` (`|a - b| ∈ {2, 3, 4, 5}`). -/
def sevenCycleSepBool (a b : ℕ) : Bool :=
  Bool.and (Bool.and (Nat.ble (Nat.add a 1) 7) (Nat.ble (Nat.add b 1) 7))
    (let diff := if Nat.ble b a then Nat.sub a b else Nat.sub b a
     Bool.and (Nat.ble 2 diff) (Nat.ble diff 5))

theorem sevenCycleSepBool_iff {x y : Fin 7} :
    sevenCycleSepBool x.val y.val = true ↔
      x ≠ y ∧ ¬ (SimpleGraph.cycleGraph 7).Adj x y := by
  fin_cases x <;> fin_cases y <;> decide

theorem wordSeparated_sevenCycle_singleton {x y : Fin 7}
    (h : sevenCycleSepBool x.val y.val = true) :
    WordSeparated (SimpleGraph.cycleGraph 7) (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) := by
  rcases sevenCycleSepBool_iff.mp h with ⟨hne, hnadj⟩
  exact ⟨0, hne, hnadj⟩

end SevenCycle

end TruthMines.ShannonCapacitySevenCycle
