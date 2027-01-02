module

public import TruthMines.Order.ScatteredLinearOrders.Statement
import TruthMines.Order.ScatteredLinearOrders.Proof.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.ULift
import Mathlib.SetTheory.Ordinal.Family

/-!
# Transfinite Iterated Finite Condensation and Hausdorff's Structure Theorem

Proves the three-way equivalence characterizing scattered linear orders (Hausdorff 1908;
Rosenstein 1982, Ch. 5):
1. `IsScattered L` (no embedding of `ℚ`),
2. `∃ α : Ordinal, Subsingleton (Quot (FiniteCondRel α))` (iterated finite condensation collapses
   `L` to an empty or singleton order),
3. `∃ r : Ordinal, HasHausdorffRank r L` and equivalently `InHausdorffHierarchy L`.
-/

set_option autoImplicit false

namespace TruthMines.Order.ScatteredLinearOrders

universe u

/-! ### Unfolding equations and convexity/monotonicity of `FiniteCondRel` -/

private theorem finiteCondRel_zero {L : Type u} [LinearOrder L] :
    FiniteCondRel (L := L) 0 = fun x y => x = y := by
  unfold FiniteCondRel
  exact Ordinal.limitRecOn_zero _ _ _

private theorem finiteCondRel_add_one {L : Type u} [LinearOrder L] (α : Ordinal.{u}) :
    FiniteCondRel (L := L) (α + 1) = FiniteCondStep (FiniteCondRel (L := L) α) := by
  unfold FiniteCondRel
  exact Ordinal.limitRecOn_add_one α _ _ _

private theorem finiteCondRel_limit {L : Type u} [LinearOrder L] {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) (x y : L) :
    FiniteCondRel (L := L) o x y ↔ ∃ β < o, FiniteCondRel (L := L) β x y := by
  unfold FiniteCondRel
  rw [Ordinal.limitRecOn_limit o _ _ _ ho]
  simp only [exists_prop]

private theorem finiteCondStep_isConvexEquiv {L : Type u} [LinearOrder L]
    {R : L → L → Prop} : IsConvexEquiv (FiniteCondStep (L := L) R) where
  equiv :=
    { refl := fun x => by
        unfold FiniteCondStep
        have hsub : Quot.mk R '' Set.Icc (min x x) (max x x) ⊆ {Quot.mk R x} := by
          rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
          have hwx : w = x := le_antisymm (by simpa using hw2) (by simpa using hw1)
          simp [hwx]
        exact (Set.finite_singleton (Quot.mk R x)).subset hsub
      symm := fun {x y} h => by
        unfold FiniteCondStep at h ⊢
        rwa [min_comm, max_comm]
      trans := fun {x y z} hxy hyz => by
        unfold FiniteCondStep at hxy hyz ⊢
        have hsub : Quot.mk R '' Set.Icc (min x z) (max x z) ⊆
            (Quot.mk R '' Set.Icc (min x y) (max x y)) ∪
            (Quot.mk R '' Set.Icc (min y z) (max y z)) := by
          rw [← Set.image_union]
          exact Set.image_mono (Icc_min_max_subset_union x y z)
        exact (hxy.union hyz).subset hsub }
  convex := fun {x w y} hxw hwy hxy => by
    unfold FiniteCondStep at hxy ⊢
    have hxy_le : x ≤ y := hxw.trans hwy
    rw [min_eq_left hxw, max_eq_right hxw]
    rw [min_eq_left hxy_le, max_eq_right hxy_le] at hxy
    exact hxy.subset (Set.image_mono fun u hu => ⟨hu.1, hu.2.trans hwy⟩)

private theorem le_finiteCondStep {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) {x y : L} (hxy : R x y) :
    FiniteCondStep R x y := by
  unfold FiniteCondStep
  have hsub : Quot.mk R '' Set.Icc (min x y) (max x y) ⊆ {Quot.mk R x} := by
    rintro _ ⟨w, hw, rfl⟩
    exact Set.mem_singleton_iff.mpr (Quot.sound (hR.equiv.symm (hR.convex_min_max hw hxy)))
  exact (Set.finite_singleton (Quot.mk R x)).subset hsub

private theorem finiteCondRel_prop {L : Type u} [LinearOrder L] (α : Ordinal.{u}) :
    IsConvexEquiv (FiniteCondRel (L := L) α) ∧
      ∀ β ≤ α, ∀ x y : L, FiniteCondRel (L := L) β x y → FiniteCondRel (L := L) α x y := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [finiteCondRel_zero]
      exact ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
        fun {x w y} hxw hwy hxy => (le_antisymm (hwy.trans (le_of_eq hxy.symm)) hxw).symm⟩
    · intro β hβ x y h
      have hβ0 : β = 0 := nonpos_iff_eq_zero.mp hβ
      subst hβ0
      exact h
  | add_one α ih =>
    refine ⟨?_, ?_⟩
    · rw [finiteCondRel_add_one]
      exact finiteCondStep_isConvexEquiv
    · intro β hβ x y h
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · have hle : β ≤ α := Order.le_of_lt_add_one hlt
        rw [finiteCondRel_add_one]
        exact le_finiteCondStep ih.1 (ih.2 β hle x y h)
      · exact h
  | limit o ho ih =>
    have hmono_lt : ∀ {β₁ β₂ : Ordinal.{u}}, β₁ ≤ β₂ → β₂ < o → ∀ x y : L,
        FiniteCondRel (L := L) β₁ x y → FiniteCondRel (L := L) β₂ x y :=
      fun hle hlt => (ih _ hlt).2 _ hle
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro x
        rw [finiteCondRel_limit ho]
        exact ⟨0, ho.pos, by rw [finiteCondRel_zero]⟩
      · intro x y h
        rw [finiteCondRel_limit ho] at h ⊢
        rcases h with ⟨β, hβ, hxy⟩
        exact ⟨β, hβ, (ih β hβ).1.equiv.symm hxy⟩
      · intro x y z hxy hyz
        rw [finiteCondRel_limit ho] at hxy hyz ⊢
        rcases hxy with ⟨β₁, h₁, hxy⟩
        rcases hyz with ⟨β₂, h₂, hyz⟩
        have hmax : max β₁ β₂ < o := max_lt h₁ h₂
        exact ⟨max β₁ β₂, hmax, (ih (max β₁ β₂) hmax).1.equiv.trans
          (hmono_lt (le_max_left _ _) hmax x y hxy)
          (hmono_lt (le_max_right _ _) hmax y z hyz)⟩
      · intro x w y hxw hwy hxy
        rw [finiteCondRel_limit ho] at hxy ⊢
        rcases hxy with ⟨β, hβ, hxy⟩
        exact ⟨β, hβ, (ih β hβ).1.convex hxw hwy hxy⟩
    · intro β hβ x y h
      rcases lt_or_eq_of_le hβ with hlt | rfl
      · rw [finiteCondRel_limit ho]
        exact ⟨β, hlt, h⟩
      · exact h

private theorem finiteCondRel_isConvexEquiv {L : Type u} [LinearOrder L] (α : Ordinal.{u}) :
    IsConvexEquiv (FiniteCondRel (L := L) α) :=
  (finiteCondRel_prop α).1

private theorem finiteCondRel_mono {L : Type u} [LinearOrder L] {α β : Ordinal.{u}} (h : α ≤ β)
    {x y : L} (hxy : FiniteCondRel (L := L) α x y) : FiniteCondRel (L := L) β x y :=
  (finiteCondRel_prop β).2 α h x y hxy

/-! ### Stabilization and `(1) → (2)` -/

private theorem exists_stationary_finiteCondRel {L : Type u} [LinearOrder L] :
    ∃ α : Ordinal.{u}, FiniteCondRel (L := L) (α + 1) = FiniteCondRel (L := L) α := by
  by_contra hno
  push Not at hno
  let f : Ordinal.{u} → (L → L → Prop) := fun α => FiniteCondRel (L := L) α
  have hf_inj : Function.Injective f := by
    intro α β hab
    by_contra hne
    suffices hcontra : ∀ γ δ : Ordinal.{u}, γ < δ → f γ = f δ → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hcontra α β hlt hab
      · exact hcontra β α hgt hab.symm
    intro γ δ hlt hfg
    apply hno γ
    funext x y
    apply propext
    constructor
    · intro h1
      have hδ : f δ x y :=
        finiteCondRel_mono (Order.add_one_le_of_lt hlt) h1
      show f γ x y
      rw [hfg]
      exact hδ
    · exact finiteCondRel_mono (Order.le_succ γ)
  have hsmall_ord : Small.{u} Ordinal.{u} := small_of_injective hf_inj
  have hsmall_univ : Small.{u} (Set.univ : Set Ordinal.{u}) :=
    small_of_injective (f := Subtype.val) Subtype.val_injective
  obtain ⟨M, hM⟩ := Ordinal.bddAbove_of_small (s := (Set.univ : Set Ordinal.{u}))
  exact not_le_of_gt (Order.lt_succ M) (hM (Set.mem_univ (Order.succ M)))

private theorem denselyOrdered_of_stationary {L : Type u} [LinearOrder L] {α : Ordinal.{u}}
    (hstat : FiniteCondRel (L := L) (α + 1) = FiniteCondRel (L := L) α) :
    DenselyOrdered (ConvexQuot (FiniteCondRel (L := L) α) (finiteCondRel_isConvexEquiv α)) := by
  let hR := finiteCondRel_isConvexEquiv (L := L) α
  let π := convexQuotMk hR
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := convexQuotMk_surjective hR a
  obtain ⟨y, rfl⟩ := convexQuotMk_surjective hR b
  by_contra hno
  push Not at hno
  have hsub : Set.Icc (min (π x) (π y)) (max (π x) (π y)) ⊆ {π x, π y} := by
    intro c hc
    rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)] at hc
    rcases eq_or_lt_of_le hc.1 with h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (le_antisymm hc.2 (hno c h1))
  have hfin : (Set.Icc (min (π x) (π y)) (max (π x) (π y))).Finite :=
    ((Set.finite_singleton (π x)).union (Set.finite_singleton (π y))).subset hsub
  have hstep : FiniteCondRel (L := L) (α + 1) x y := by
    rw [finiteCondRel_add_one]
    exact (finiteCondStep_iff_finite_Icc hR x y).mpr hfin
  have heq_rel : FiniteCondRel (L := L) α x y := congrFun (congrFun hstat x) y ▸ hstep
  exact ne_of_lt hab ((convexQuotMk_eq_iff hR).mpr heq_rel)

private theorem scattered_imp_finite_condensation_collapses {L : Type u} [LinearOrder L]
    (hL : IsScattered L) :
    ∃ α : Ordinal.{u}, Subsingleton (Quot (FiniteCondRel (L := L) α)) := by
  obtain ⟨α, hstat⟩ := exists_stationary_finiteCondRel (L := L)
  refine ⟨α, ?_⟩
  let hR := finiteCondRel_isConvexEquiv (L := L) α
  let Q := ConvexQuot (FiniteCondRel (L := L) α) hR
  let π : L →o Q := convexQuotMk hR
  have : DenselyOrdered Q := denselyOrdered_of_stationary hstat
  by_contra hnsub
  have : Nontrivial Q := not_subsingleton_iff_nontrivial.mp hnsub
  obtain ⟨g⟩ := Order.embedding_from_countable_to_dense (α := ℚ) (β := Q)
  let lift : ℚ → L := fun q => Classical.choose (convexQuotMk_surjective hR (g q))
  have hlift : ∀ q : ℚ, π (lift q) = g q :=
    fun q => Classical.choose_spec (convexQuotMk_surjective hR (g q))
  have hmono : StrictMono lift := by
    intro q₁ q₂ hq
    by_contra hge
    have hle := π.monotone (le_of_not_gt hge)
    rw [hlift q₁, hlift q₂] at hle
    exact not_lt_of_ge hle (g.strictMono hq)
  exact hL ⟨OrderEmbedding.ofStrictMono lift hmono⟩

/-! ### `HasHausdorffRank` API and suborder closure -/

private theorem hasHausdorffRank_iff {r : Ordinal.{u}} {α : Type u} [LinearOrder α] :
    HasHausdorffRank r α ↔
      Subsingleton α ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, r' < r ∧ HasHausdorffRank r' (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i)) ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedGT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, r' < r ∧ HasHausdorffRank r' (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i)) := by
  have heq : HasHausdorffRank r α =
      (Subsingleton α ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, ∃ _ : r' < r, HasHausdorffRank r' (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i)) ∨
      (∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedGT ι)
         (β : ι → Type u) (_ : ∀ i, LinearOrder (β i)),
         (∀ i, ∃ r' : Ordinal.{u}, ∃ _ : r' < r, HasHausdorffRank r' (β i)) ∧
         Nonempty (α ≃o Σₗ i, β i))) := by
    unfold HasHausdorffRank
    rw [WellFoundedLT.fix_eq]
  rw [heq]
  simp only [exists_prop]

private theorem hasHausdorffRank_of_subsingleton {r : Ordinal.{u}} {α : Type u}
    [LinearOrder α] [Subsingleton α] : HasHausdorffRank r α :=
  hasHausdorffRank_iff.mpr (Or.inl inferInstance)

private theorem hasHausdorffRank_of_wellFoundedLT {r : Ordinal.{u}} {α : Type u} [LinearOrder α]
    {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (β : ι → Type u) [∀ i, LinearOrder (β i)]
    (hβ : ∀ i, ∃ r' < r, HasHausdorffRank r' (β i))
    (e : Nonempty (α ≃o Σₗ i, β i)) : HasHausdorffRank r α :=
  hasHausdorffRank_iff.mpr (Or.inr (Or.inl ⟨ι, inferInstance, inferInstance, β, inferInstance, hβ, e⟩))

private theorem hasHausdorffRank_of_wellFoundedGT {r : Ordinal.{u}} {α : Type u} [LinearOrder α]
    {ι : Type u} [LinearOrder ι] [WellFoundedGT ι]
    (β : ι → Type u) [∀ i, LinearOrder (β i)]
    (hβ : ∀ i, ∃ r' < r, HasHausdorffRank r' (β i))
    (e : Nonempty (α ≃o Σₗ i, β i)) : HasHausdorffRank r α :=
  hasHausdorffRank_iff.mpr (Or.inr (Or.inr ⟨ι, inferInstance, inferInstance, β, inferInstance, hβ, e⟩))

private lemma fiber_embed_sigmaLex {α : Type u} {ι : Type u} {β : ι → Type u}
    [LinearOrder α] [LinearOrder ι] [∀ i, LinearOrder (β i)]
    (g : α ↪o Σₗ i, β i) (i : ι) :
    Nonempty ({a : α // (g a).1 = i} ↪o β i) := by
  let f : {a : α // (g a).1 = i} → β i := fun a => a.2.rec (motive := fun j _ => β j) (g a.1).2
  refine ⟨OrderEmbedding.ofStrictMono f ?_⟩
  intro a b hab
  have hgab : g a.1 < g b.1 := g.strictMono hab
  rcases Sigma.Lex.lt_def.mp hgab with hlt | h_snd
  · rw [a.2, b.2] at hlt
    exact False.elim (lt_irrefl i hlt)
  · dsimp only [f]
    have aux : ∀ {ix iy : ι} {x : β ix} {y : β iy} (hx : ix = i) (hy : iy = i),
        (∃ heq : ix = iy, heq.rec (motive := fun j _ => β j) x < y) →
        hx.rec (motive := fun j _ => β j) x < hy.rec (motive := fun j _ => β j) y := by
      intro ix iy x y hx hy h
      subst hx; subst hy
      rcases h with ⟨_, hlt⟩
      exact hlt
    exact aux a.2 b.2 h_snd

private theorem hasHausdorffRank_of_orderEmbedding {r : Ordinal.{u}} :
    ∀ {α γ : Type u} [LinearOrder α] [LinearOrder γ],
      Nonempty (α ↪o γ) → HasHausdorffRank r γ → HasHausdorffRank r α := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro α γ _ _ ⟨f⟩ hγ
    rcases hasHausdorffRank_iff.mp hγ with hsub | hwfLT | hwfGT
    · have : Subsingleton α := ⟨fun a b => f.injective (Subsingleton.elim (f a) (f b))⟩
      exact hasHausdorffRank_of_subsingleton
    · rcases hwfLT with ⟨ι, _, _, β, _, hβ, ⟨e⟩⟩
      let g : α ↪o Σₗ i, β i := f.trans e.toOrderEmbedding
      let π : α →o ι :=
        { toFun := fun a => (g a).1
          monotone' := fun a b hab => by
            rcases Sigma.Lex.le_def.mp (g.monotone hab) with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq }
      refine hasHausdorffRank_of_wellFoundedLT (ι := ι) (fun i => {a : α // π a = i}) ?_
        ⟨sigmaLexOrderIsoOfOrderHom π⟩
      intro i
      rcases hβ i with ⟨r', hr', hβi⟩
      exact ⟨r', hr', ih r' hr' (fiber_embed_sigmaLex g i) hβi⟩
    · rcases hwfGT with ⟨ι, _, _, β, _, hβ, ⟨e⟩⟩
      let g : α ↪o Σₗ i, β i := f.trans e.toOrderEmbedding
      let π : α →o ι :=
        { toFun := fun a => (g a).1
          monotone' := fun a b hab => by
            rcases Sigma.Lex.le_def.mp (g.monotone hab) with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq }
      refine hasHausdorffRank_of_wellFoundedGT (ι := ι) (fun i => {a : α // π a = i}) ?_
        ⟨sigmaLexOrderIsoOfOrderHom π⟩
      intro i
      rcases hβ i with ⟨r', hr', hβi⟩
      exact ⟨r', hr', ih r' hr' (fiber_embed_sigmaLex g i) hβi⟩

private theorem hasHausdorffRank_of_split {C : Type u} [LinearOrder C] (x₀ : C)
    {r₁ r₂ : Ordinal.{u}}
    (h₁ : HasHausdorffRank r₁ {x : C // x < x₀})
    (h₂ : HasHausdorffRank r₂ {x : C // x₀ ≤ x}) :
    HasHausdorffRank (max r₁ r₂ + 1) C := by
  classical
  let π : C →o ULift.{u} Bool :=
    { toFun := fun x => ULift.up (decide (x₀ ≤ x))
      monotone' := fun a b hab => by
        show decide (x₀ ≤ a) ≤ decide (x₀ ≤ b)
        by_cases ha : x₀ ≤ a
        · simp [ha, ha.trans hab]
        · simp [ha] }
  have : WellFoundedLT (ULift.{u} Bool) := by
    refine (WellFounded.intro fun b => ?_)
    cases b with
    | up b =>
      cases b with
      | false =>
        refine Acc.intro (ULift.up false) fun y hy => ?_
        cases y with
        | up y => cases y <;> cases hy
      | true =>
        refine Acc.intro (ULift.up true) fun y hy => ?_
        cases y with
        | up y =>
          cases y with
          | false =>
            refine Acc.intro (ULift.up false) fun z hz => ?_
            cases z with
            | up z => cases z <;> cases hz
          | true => cases hy
  refine hasHausdorffRank_of_wellFoundedLT (ι := ULift.{u} Bool) (fun b => {x : C // π x = b}) ?_
    ⟨sigmaLexOrderIsoOfOrderHom π⟩
  rintro ⟨b⟩
  cases b with
  | false =>
    refine ⟨r₁, lt_of_le_of_lt (le_max_left r₁ r₂) (Order.lt_succ _), ?_⟩
    refine hasHausdorffRank_of_orderEmbedding ?_ h₁
    refine ⟨OrderEmbedding.ofStrictMono
      (fun x : {x : C // π x = ULift.up false} => ⟨x.1, by
        have hx : decide (x₀ ≤ x.1) = false := congrArg ULift.down x.2
        exact lt_of_not_ge (of_decide_eq_false hx)⟩) fun _ _ h => h⟩
  | true =>
    refine ⟨r₂, lt_of_le_of_lt (le_max_right r₁ r₂) (Order.lt_succ _), ?_⟩
    refine hasHausdorffRank_of_orderEmbedding ?_ h₂
    refine ⟨OrderEmbedding.ofStrictMono
      (fun x : {x : C // π x = ULift.up true} => ⟨x.1, by
        have hx : decide (x₀ ≤ x.1) = true := congrArg ULift.down x.2
        exact of_decide_eq_true hx⟩) fun _ _ h => h⟩

private theorem exists_upper_rank {ι : Type u} (rk : ι → Ordinal.{u}) :
    ∃ R : Ordinal.{u}, ∀ i : ι, rk i < R := by
  have : Small.{u} (Set.range rk) := small_range rk
  obtain ⟨M, hM⟩ := Ordinal.bddAbove_of_small (s := Set.range rk)
  exact ⟨M + 1, fun i => lt_of_le_of_lt (hM ⟨i, rfl⟩) (Order.lt_succ M)⟩

/-! ### Locally finite intervals yield `WellFoundedLT` on upper rays and `WellFoundedGT` on lower rays -/

private theorem wellFoundedLT_of_finite_Icc_Ici {I : Type u} [LinearOrder I]
    (hfin : ∀ a b : I, (Set.Icc a b).Finite) (i₀ : I) :
    WellFoundedLT {i : I // i₀ ≤ i} := by
  classical
  refine (WellFounded.wellFounded_iff_has_min.mpr fun s hs => ?_)
  rcases hs with ⟨a, ha⟩
  let t : Set {i : I // i₀ ≤ i} := {x | x ∈ s ∧ x ≤ a}
  have ht_fin : t.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (hfin i₀ a.1).subset ?_
    rintro _ ⟨x, ⟨_, hxa⟩, rfl⟩
    exact ⟨x.2, hxa⟩
  let ft : Finset {i : I // i₀ ≤ i} := ht_fin.toFinset
  have hft_ne : ft.Nonempty := ⟨a, ht_fin.mem_toFinset.mpr ⟨ha, le_rfl⟩⟩
  let m := ft.min' hft_ne
  have hm_mem : m ∈ t := ht_fin.mem_toFinset.mp (Finset.min'_mem ft hft_ne)
  refine ⟨m, hm_mem.1, fun x hx hxm => ?_⟩
  have hxt : x ∈ ft := ht_fin.mem_toFinset.mpr ⟨hx, (le_of_lt hxm).trans hm_mem.2⟩
  exact not_lt_of_ge (Finset.min'_le ft x hxt) hxm

private theorem wellFoundedGT_of_finite_Icc_Iio {I : Type u} [LinearOrder I]
    (hfin : ∀ a b : I, (Set.Icc a b).Finite) (i₀ : I) :
    WellFoundedGT {i : I // i < i₀} := by
  classical
  refine (WellFounded.wellFounded_iff_has_min.mpr fun s hs => ?_)
  rcases hs with ⟨a, ha⟩
  let t : Set {i : I // i < i₀} := {x | x ∈ s ∧ a ≤ x}
  have ht_fin : t.Finite := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (hfin a.1 i₀).subset ?_
    rintro _ ⟨x, ⟨_, hax⟩, rfl⟩
    exact ⟨hax, le_of_lt x.2⟩
  let ft : Finset {i : I // i < i₀} := ht_fin.toFinset
  have hft_ne : ft.Nonempty := ⟨a, ht_fin.mem_toFinset.mpr ⟨ha, le_rfl⟩⟩
  let m := ft.max' hft_ne
  have hm_mem : m ∈ t := ht_fin.mem_toFinset.mp (Finset.max'_mem ft hft_ne)
  refine ⟨m, hm_mem.1, fun x hx hmx => ?_⟩
  have hxt : x ∈ ft := ht_fin.mem_toFinset.mpr ⟨hx, hm_mem.2.trans (le_of_lt hmx)⟩
  exact not_lt_of_ge (Finset.le_max' ft x hxt) hmx

/-! ### `(2) → (3)`: Every `FiniteCondRel α`-class has a Hausdorff rank -/

private theorem finiteCondClass_hasHausdorffRank {L : Type u} [LinearOrder L] (α : Ordinal.{u}) :
    ∀ x₀ : L, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : L // FiniteCondRel (L := L) α x₀ x} := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro x₀
    have : Subsingleton {x : L // FiniteCondRel (L := L) 0 x₀ x} := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : x₀ = a.1 := by simpa [finiteCondRel_zero] using a.2
      have hb : x₀ = b.1 := by simpa [finiteCondRel_zero] using b.2
      exact ha.symm.trans hb
    exact ⟨0, hasHausdorffRank_of_subsingleton⟩
  | add_one α ih =>
    intro x₀
    let hRα := finiteCondRel_isConvexEquiv (L := L) α
    let hRsucc := finiteCondRel_isConvexEquiv (L := L) (α + 1)
    let C := {x : L // FiniteCondRel (L := L) (α + 1) x₀ x}
    let Q := ConvexQuot (FiniteCondRel (L := L) α) hRα
    let π : L →o Q := convexQuotMk hRα
    let I := {q : Q // ∃ x : C, π x.1 = q}
    have hI_fin : ∀ a b : I, (Set.Icc a b).Finite := by
      intro a b
      rcases a.2 with ⟨x, hx⟩
      rcases b.2 with ⟨y, hy⟩
      have hrel : FiniteCondRel (L := L) (α + 1) x.1 y.1 :=
        hRsucc.equiv.trans (hRsucc.equiv.symm x.2) y.2
      have hstep : FiniteCondStep (FiniteCondRel (L := L) α) x.1 y.1 :=
        (congrFun (congrFun (finiteCondRel_add_one (L := L) α) x.1) y.1).mp hrel
      rw [finiteCondStep_iff_finite_Icc hRα] at hstep
      refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      refine hstep.subset ?_
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hw1' : π x.1 ≤ w.1 := hx.symm ▸ hw1
      have hw2' : w.1 ≤ π y.1 := hy.symm ▸ hw2
      exact ⟨(min_le_left (π x.1) (π y.1)).trans hw1',
             hw2'.trans (le_max_right (π x.1) (π y.1))⟩
    let φ : C →o I :=
      { toFun := fun x => ⟨π x.1, x, rfl⟩
        monotone' := fun _ _ h => π.monotone h }
    let x₀C : C := ⟨x₀, hRsucc.equiv.refl x₀⟩
    let i₀ : I := φ x₀C
    have hfiber_rank : ∀ i : I, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : C // φ x = i} := by
      intro i
      rcases i.2 with ⟨y, hy⟩
      rcases ih y.1 with ⟨r, hr⟩
      refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
      refine ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C // φ x = i} => ⟨x.1.1, by
          have hπ : π y.1 = π x.1.1 := hy.trans (congrArg Subtype.val x.2).symm
          exact (convexQuotMk_eq_iff hRα).mp hπ⟩)
        fun _ _ h => h⟩
    -- Lower part `{x : C // φ x < i₀}` is a `WellFoundedGT` sum over `I_lt`
    let I_lt := {i : I // i < i₀}
    have : WellFoundedGT I_lt := wellFoundedGT_of_finite_Icc_Iio hI_fin i₀
    let C_lt := {x : C // φ x < i₀}
    let φ_lt : C_lt →o I_lt :=
      { toFun := fun x => ⟨φ x.1, x.2⟩
        monotone' := fun _ _ h => φ.monotone h }
    have hlt_rk : ∀ i : I_lt, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : C_lt // φ_lt x = i} := by
      intro i
      rcases hfiber_rank i.1 with ⟨r, hr⟩
      refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
      exact ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C_lt // φ_lt x = i} => ⟨x.1.1, congrArg Subtype.val x.2⟩)
        fun _ _ h => h⟩
    let rk_lt : I_lt → Ordinal.{u} := fun i => Classical.choose (hlt_rk i)
    obtain ⟨R_lt, hR_lt⟩ := exists_upper_rank rk_lt
    have hC_lt_rank : HasHausdorffRank R_lt C_lt :=
      hasHausdorffRank_of_wellFoundedGT (ι := I_lt) (fun i => {x : C_lt // φ_lt x = i})
        (fun i => ⟨rk_lt i, hR_lt i, Classical.choose_spec (hlt_rk i)⟩)
        ⟨sigmaLexOrderIsoOfOrderHom φ_lt⟩
    -- Upper part `{x : C // i₀ ≤ φ x}` is a `WellFoundedLT` sum over `I_ge`
    let I_ge := {i : I // i₀ ≤ i}
    have : WellFoundedLT I_ge := wellFoundedLT_of_finite_Icc_Ici hI_fin i₀
    let C_ge := {x : C // i₀ ≤ φ x}
    let φ_ge : C_ge →o I_ge :=
      { toFun := fun x => ⟨φ x.1, x.2⟩
        monotone' := fun _ _ h => φ.monotone h }
    have hge_rk : ∀ i : I_ge, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : C_ge // φ_ge x = i} := by
      intro i
      rcases hfiber_rank i.1 with ⟨r, hr⟩
      refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
      exact ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C_ge // φ_ge x = i} => ⟨x.1.1, congrArg Subtype.val x.2⟩)
        fun _ _ h => h⟩
    let rk_ge : I_ge → Ordinal.{u} := fun i => Classical.choose (hge_rk i)
    obtain ⟨R_ge, hR_ge⟩ := exists_upper_rank rk_ge
    have hC_ge_rank : HasHausdorffRank R_ge C_ge :=
      hasHausdorffRank_of_wellFoundedLT (ι := I_ge) (fun i => {x : C_ge // φ_ge x = i})
        (fun i => ⟨rk_ge i, hR_ge i, Classical.choose_spec (hge_rk i)⟩)
        ⟨sigmaLexOrderIsoOfOrderHom φ_ge⟩
    -- Combine `C_lt` and `C_ge` via `ULift Bool`
    classical
    let split : C →o ULift.{u} Bool :=
      { toFun := fun x => ULift.up (decide (i₀ ≤ φ x))
        monotone' := fun a b hab => by
          show decide (i₀ ≤ φ a) ≤ decide (i₀ ≤ φ b)
          by_cases ha : i₀ ≤ φ a
          · simp [ha, ha.trans (φ.monotone hab)]
          · simp [ha] }
    have : WellFoundedLT (ULift.{u} Bool) := by
      refine (WellFounded.intro fun b => ?_)
      cases b with
      | up b =>
        cases b with
        | false =>
          refine Acc.intro (ULift.up false) fun y hy => ?_
          cases y with | up y => cases y <;> cases hy
        | true =>
          refine Acc.intro (ULift.up true) fun y hy => ?_
          cases y with
          | up y =>
            cases y with
            | false =>
              refine Acc.intro (ULift.up false) fun z hz => ?_
              cases z with | up z => cases z <;> cases hz
            | true => cases hy
    refine ⟨max R_lt R_ge + 1, hasHausdorffRank_of_wellFoundedLT (ι := ULift.{u} Bool)
      (fun b => {x : C // split x = b}) ?_ ⟨sigmaLexOrderIsoOfOrderHom split⟩⟩
    rintro ⟨b⟩
    cases b with
    | false =>
      refine ⟨R_lt, lt_of_le_of_lt (le_max_left R_lt R_ge) (Order.lt_succ _),
        hasHausdorffRank_of_orderEmbedding ?_ hC_lt_rank⟩
      exact ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C // split x = ULift.up false} =>
          ⟨x.1, lt_of_not_ge (of_decide_eq_false (congrArg ULift.down x.2))⟩)
        fun _ _ h => h⟩
    | true =>
      refine ⟨R_ge, lt_of_le_of_lt (le_max_right R_lt R_ge) (Order.lt_succ _),
        hasHausdorffRank_of_orderEmbedding ?_ hC_ge_rank⟩
      exact ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C // split x = ULift.up true} =>
          ⟨x.1, of_decide_eq_true (congrArg ULift.down x.2)⟩)
        fun _ _ h => h⟩
  | limit o ho ih =>
    intro x₀
    let hRo := finiteCondRel_isConvexEquiv (L := L) o
    let C := {x : L // FiniteCondRel (L := L) o x₀ x}
    let x₀C : C := ⟨x₀, hRo.equiv.refl x₀⟩
    -- Upper part `C_ge := {x : C // x₀C ≤ x}` indexed by least stage `stage x < o`
    let C_ge := {x : C // x₀C ≤ x}
    have hge_ex : ∀ x : C_ge, {β : Ordinal.{u} | FiniteCondRel (L := L) β x₀ x.1.1}.Nonempty := by
      intro x
      obtain ⟨β, _, hβ⟩ := (finiteCondRel_limit ho x₀ x.1.1).mp x.1.2
      exact ⟨β, hβ⟩
    let stage : C_ge → Ordinal.{u} :=
      fun x => (wellFounded_lt (α := Ordinal.{u})).min _ (hge_ex x)
    have hstage_rel : ∀ x : C_ge, FiniteCondRel (L := L) (stage x) x₀ x.1.1 :=
      fun x => (wellFounded_lt (α := Ordinal.{u})).min_mem _ (hge_ex x)
    have hstage_le : ∀ (x : C_ge) (β : Ordinal.{u}),
        FiniteCondRel (L := L) β x₀ x.1.1 → stage x ≤ β :=
      fun x β hβ => le_of_not_gt ((wellFounded_lt (α := Ordinal.{u})).not_lt_min _ hβ)
    have hstage_lt : ∀ x : C_ge, stage x < o := by
      intro x
      obtain ⟨β, hβo, hβ⟩ := (finiteCondRel_limit ho x₀ x.1.1).mp x.1.2
      exact lt_of_le_of_lt (hstage_le x β hβ) hβo
    have hstage_mono : Monotone stage := by
      intro a b hab
      apply hstage_le a (stage b)
      exact (finiteCondRel_isConvexEquiv (stage b)).convex a.2 hab (hstage_rel b)
    let R_ge_st : C_ge → C_ge → Prop := fun a b => stage a = stage b
    have hR_ge_st : IsConvexEquiv R_ge_st :=
      ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
       fun {a w b} haw hwb hab =>
        le_antisymm ((hstage_mono hwb).trans (le_of_eq hab.symm)) (hstage_mono haw) |>.symm⟩
    let I_ge := ConvexQuot R_ge_st hR_ge_st
    let π_ge : C_ge →o I_ge := convexQuotMk hR_ge_st
    let stageQuot : I_ge → Ordinal.{u} :=
      Quot.lift stage (fun _ _ h => h)
    have hstageQuot_lt : ∀ a b : I_ge, a < b → stageQuot a < stageQuot b := by
      intro a b hab
      obtain ⟨x, rfl⟩ := convexQuotMk_surjective hR_ge_st a
      obtain ⟨y, rfl⟩ := convexQuotMk_surjective hR_ge_st b
      have hne : stage x ≠ stage y := ((convexQuotMk_lt_iff hR_ge_st).mp hab).1
      have hlt : x < y := ((convexQuotMk_lt_iff hR_ge_st).mp hab).2
      exact lt_of_le_of_ne (hstage_mono (le_of_lt hlt)) hne
    have : WellFoundedLT I_ge :=
      (Subrelation.wf (r := InvImage (· < ·) stageQuot) (fun h => hstageQuot_lt _ _ h)
        (InvImage.wf stageQuot wellFounded_lt))
    have hge_fiber_rk : ∀ i : I_ge, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : C_ge // π_ge x = i} := by
      intro i
      obtain ⟨y, rfl⟩ := convexQuotMk_surjective hR_ge_st i
      rcases ih (stage y) (hstage_lt y) x₀ with ⟨r, hr⟩
      refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
      refine ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C_ge // π_ge x = π_ge y} => ⟨x.1.1.1, by
          have hst : stage x.1 = stage y := (convexQuotMk_eq_iff hR_ge_st).mp x.2
          exact hst ▸ hstage_rel x.1⟩)
        fun _ _ h => h⟩
    let rk_ge : I_ge → Ordinal.{u} := fun i => Classical.choose (hge_fiber_rk i)
    obtain ⟨R_ge, hR_ge⟩ := exists_upper_rank rk_ge
    have hC_ge_rank : HasHausdorffRank R_ge C_ge :=
      hasHausdorffRank_of_wellFoundedLT (ι := I_ge) (fun i => {x : C_ge // π_ge x = i})
        (fun i => ⟨rk_ge i, hR_ge i, Classical.choose_spec (hge_fiber_rk i)⟩)
        ⟨sigmaLexOrderIsoOfOrderHom π_ge⟩
    -- Lower part `C_lt := {x : C // x < x₀C}` indexed by antitone least stage `stage_lt x < o`
    let C_lt := {x : C // x < x₀C}
    have hlt_ex : ∀ x : C_lt, {β : Ordinal.{u} | FiniteCondRel (L := L) β x₀ x.1.1}.Nonempty := by
      intro x
      obtain ⟨β, _, hβ⟩ := (finiteCondRel_limit ho x₀ x.1.1).mp x.1.2
      exact ⟨β, hβ⟩
    let stage_lt : C_lt → Ordinal.{u} :=
      fun x => (wellFounded_lt (α := Ordinal.{u})).min _ (hlt_ex x)
    have hstage_lt_rel : ∀ x : C_lt, FiniteCondRel (L := L) (stage_lt x) x₀ x.1.1 :=
      fun x => (wellFounded_lt (α := Ordinal.{u})).min_mem _ (hlt_ex x)
    have hstage_lt_le : ∀ (x : C_lt) (β : Ordinal.{u}),
        FiniteCondRel (L := L) β x₀ x.1.1 → stage_lt x ≤ β :=
      fun x β hβ => le_of_not_gt ((wellFounded_lt (α := Ordinal.{u})).not_lt_min _ hβ)
    have hstage_lt_o : ∀ x : C_lt, stage_lt x < o := by
      intro x
      obtain ⟨β, hβo, hβ⟩ := (finiteCondRel_limit ho x₀ x.1.1).mp x.1.2
      exact lt_of_le_of_lt (hstage_lt_le x β hβ) hβo
    have hstage_anti : Antitone stage_lt := by
      intro a b hab
      apply hstage_lt_le b (stage_lt a)
      have hconv := (finiteCondRel_isConvexEquiv (stage_lt a)).convex (x := a.1.1) (w := b.1.1)
        (y := x₀) hab (le_of_lt b.2)
        ((finiteCondRel_isConvexEquiv (stage_lt a)).equiv.symm (hstage_lt_rel a))
      exact (finiteCondRel_isConvexEquiv (stage_lt a)).equiv.trans (hstage_lt_rel a) hconv
    let R_lt_st : C_lt → C_lt → Prop := fun a b => stage_lt a = stage_lt b
    have hR_lt_st : IsConvexEquiv R_lt_st :=
      ⟨⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩,
       fun {a w b} haw hwb hab =>
        (le_antisymm (hstage_anti haw) ((le_of_eq hab).trans (hstage_anti hwb))).symm⟩
    let I_lt := ConvexQuot R_lt_st hR_lt_st
    let π_lt : C_lt →o I_lt := convexQuotMk hR_lt_st
    let stageLtQuot : I_lt → Ordinal.{u} :=
      Quot.lift stage_lt (fun _ _ h => h)
    have hstageLtQuot_gt : ∀ a b : I_lt, b < a → stageLtQuot a < stageLtQuot b := by
      intro a b hba
      obtain ⟨x, rfl⟩ := convexQuotMk_surjective hR_lt_st a
      obtain ⟨y, rfl⟩ := convexQuotMk_surjective hR_lt_st b
      have hne : stage_lt y ≠ stage_lt x := ((convexQuotMk_lt_iff hR_lt_st).mp hba).1
      have hlt : y < x := ((convexQuotMk_lt_iff hR_lt_st).mp hba).2
      exact lt_of_le_of_ne (hstage_anti (le_of_lt hlt)) hne.symm
    have : WellFoundedGT I_lt :=
      (Subrelation.wf (r := InvImage (· < ·) stageLtQuot) (fun h => hstageLtQuot_gt _ _ h)
        (InvImage.wf stageLtQuot wellFounded_lt))
    have hlt_fiber_rk : ∀ i : I_lt, ∃ r : Ordinal.{u}, HasHausdorffRank r {x : C_lt // π_lt x = i} := by
      intro i
      obtain ⟨y, rfl⟩ := convexQuotMk_surjective hR_lt_st i
      rcases ih (stage_lt y) (hstage_lt_o y) x₀ with ⟨r, hr⟩
      refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
      refine ⟨OrderEmbedding.ofStrictMono
        (fun x : {x : C_lt // π_lt x = π_lt y} => ⟨x.1.1.1, by
          have hst : stage_lt x.1 = stage_lt y := (convexQuotMk_eq_iff hR_lt_st).mp x.2
          exact hst ▸ hstage_lt_rel x.1⟩)
        fun _ _ h => h⟩
    let rk_lt : I_lt → Ordinal.{u} := fun i => Classical.choose (hlt_fiber_rk i)
    obtain ⟨R_lt, hR_lt⟩ := exists_upper_rank rk_lt
    have hC_lt_rank : HasHausdorffRank R_lt C_lt :=
      hasHausdorffRank_of_wellFoundedGT (ι := I_lt) (fun i => {x : C_lt // π_lt x = i})
        (fun i => ⟨rk_lt i, hR_lt i, Classical.choose_spec (hlt_fiber_rk i)⟩)
        ⟨sigmaLexOrderIsoOfOrderHom π_lt⟩
    exact ⟨max R_lt R_ge + 1, hasHausdorffRank_of_split x₀C hC_lt_rank hC_ge_rank⟩

private theorem finite_condensation_collapses_imp_hasHausdorffRank {L : Type u} [LinearOrder L]
    (h : ∃ α : Ordinal.{u}, Subsingleton (Quot (FiniteCondRel (L := L) α))) :
    ∃ r : Ordinal.{u}, HasHausdorffRank r L := by
  rcases h with ⟨α, hsub⟩
  by_cases hne : Nonempty L
  · rcases hne with ⟨x₀⟩
    rcases finiteCondClass_hasHausdorffRank (L := L) α x₀ with ⟨r, hr⟩
    refine ⟨r, hasHausdorffRank_of_orderEmbedding ?_ hr⟩
    have hrel : ∀ x : L, FiniteCondRel (L := L) α x₀ x := fun x =>
      (finiteCondRel_isConvexEquiv α).quot_mk_eq_iff.mp (Subsingleton.elim _ _)
    exact ⟨OrderEmbedding.ofStrictMono (fun x : L => ⟨x, hrel x⟩) fun _ _ hlt => hlt⟩
  · have : Subsingleton L := ⟨fun a _ => False.elim (hne ⟨a⟩)⟩
    exact ⟨0, hasHausdorffRank_of_subsingleton⟩

/-! ### Closing the cycle: `HasHausdorffRank` → `InHausdorffHierarchy` → `IsScattered` -/

private theorem hasHausdorffRank_imp_inHausdorffHierarchy {r : Ordinal.{u}} :
    ∀ {α : Type u} [LinearOrder α], HasHausdorffRank r α → InHausdorffHierarchy α := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro α _ hr P hP
    rcases hasHausdorffRank_iff.mp hr with hsub | hwfLT | hwfGT
    · exact hP.1 α
    · rcases hwfLT with ⟨ι, _, _, β, _, hβ, e⟩
      refine hP.2.1 α ι β (fun i => ?_) e
      rcases hβ i with ⟨r', hr', hβi⟩
      exact ih r' hr' hβi P hP
    · rcases hwfGT with ⟨ι, _, _, β, _, hβ, e⟩
      refine hP.2.2 α ι β (fun i => ?_) e
      rcases hβ i with ⟨r', hr', hβi⟩
      exact ih r' hr' hβi P hP

private theorem inHausdorffHierarchy_imp_scattered {L : Type u} [LinearOrder L]
    (h : InHausdorffHierarchy L) : IsScattered L := by
  refine h (fun α _ => IsScattered α) ⟨?_, ?_, ?_⟩
  · intro α _ _
    exact scattered_of_subsingleton
  · intro α _ ι _ _ β _ hβ ⟨e⟩
    exact scattered_of_orderIso e (scattered_sigmaLex_of_wellFoundedLT_proof hβ)
  · intro α _ ι _ _ β _ hβ ⟨e⟩
    exact scattered_of_orderIso e (scattered_sigmaLex_of_wellFoundedGT_proof hβ)

/-! ### Headline theorem proofs exported to `Theorem.lean` -/

public theorem scattered_iff_finite_condensation_collapses_proof {L : Type u} [LinearOrder L] :
    IsScattered L ↔ ∃ α : Ordinal.{u}, Subsingleton (Quot (FiniteCondRel (L := L) α)) :=
  ⟨scattered_imp_finite_condensation_collapses, fun h =>
    let ⟨_, hr⟩ := finite_condensation_collapses_imp_hasHausdorffRank h
    inHausdorffHierarchy_imp_scattered (hasHausdorffRank_imp_inHausdorffHierarchy hr)⟩

public theorem hausdorff_rank_theorem_proof {L : Type u} [LinearOrder L] :
    IsScattered L ↔ ∃ r : Ordinal.{u}, HasHausdorffRank r L :=
  ⟨fun h => finite_condensation_collapses_imp_hasHausdorffRank
      (scattered_imp_finite_condensation_collapses h),
   fun ⟨_, hr⟩ => inHausdorffHierarchy_imp_scattered (hasHausdorffRank_imp_inHausdorffHierarchy hr)⟩

public theorem hausdorff_structure_theorem_proof {L : Type u} [LinearOrder L] :
    IsScattered L ↔ InHausdorffHierarchy L :=
  ⟨fun h =>
    let ⟨_, hr⟩ := (hausdorff_rank_theorem_proof (L := L)).mp h
    hasHausdorffRank_imp_inHausdorffHierarchy hr,
   inHausdorffHierarchy_imp_scattered⟩

end TruthMines.Order.ScatteredLinearOrders
