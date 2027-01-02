module

public import TruthMines.Order.ScatteredLinearOrders.Statement
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Basic Properties of Scattered Linear Orders and Convex Quotients

Proves the fundamental closure properties of scattered linear orders (suborders, order duals,
well-ordered and reverse well-ordered orders, and lexicographic sums),
together with the general theory of convex equivalence relations (condensations) and their
induced quotient linear orders and lexicographic fiber decompositions.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Order.ScatteredLinearOrders

universe u v w

/-! ### Embeddings of `ℚ` and basic scatteredness laws -/

theorem scattered_of_orderEmbedding_proof {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] (e : Nonempty (α ↪o β)) (hβ : IsScattered β) :
    IsScattered α := by
  rcases e with ⟨f⟩
  rintro ⟨g⟩
  exact hβ ⟨g.trans f⟩

theorem scattered_of_orderIso {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β] (e : α ≃o β) (hβ : IsScattered β) :
    IsScattered α :=
  scattered_of_orderEmbedding_proof ⟨e.toOrderEmbedding⟩ hβ

theorem scattered_of_subsingleton {α : Type u} [LinearOrder α] [Subsingleton α] :
    IsScattered α := by
  rintro ⟨f⟩
  have h01 : (0 : ℚ) < 1 := zero_lt_one
  exact ne_of_lt (f.strictMono h01) (Subsingleton.elim _ _)

/-- An order embedding `ℚ ↪o ℚᵒᵈ` given by negation. -/
def ratOrderDualEmbedding : ℚ ↪o ℚᵒᵈ :=
  OrderEmbedding.ofStrictMono (fun q : ℚ => OrderDual.toDual (-q)) fun a b hab => by
    change (-b : ℚ) < -a
    exact neg_lt_neg hab

theorem scattered_orderDual_of_scattered {α : Type u} [LinearOrder α] (h : IsScattered α) :
    IsScattered αᵒᵈ := by
  rintro ⟨f⟩
  exact h ⟨ratOrderDualEmbedding.trans f.dual⟩

theorem scattered_orderDual_iff_proof {α : Type u} [LinearOrder α] :
    IsScattered αᵒᵈ ↔ IsScattered α :=
  ⟨fun h => scattered_orderDual_of_scattered h, scattered_orderDual_of_scattered⟩

theorem rat_embed_Ioo {q₁ q₂ : ℚ} (h : q₁ < q₂) : Nonempty (ℚ ↪o Set.Ioo q₁ q₂) := by
  obtain ⟨m, hm1, hm2⟩ := exists_between h
  obtain ⟨m', hm'1, hm'2⟩ := exists_between hm1
  have : Nontrivial (Set.Ioo q₁ q₂) :=
    ⟨⟨⟨m', hm'1, hm'2.trans hm2⟩, ⟨m, hm1, hm2⟩, fun heq =>
      ne_of_lt hm'2 (congrArg Subtype.val heq)⟩⟩
  exact Order.embedding_from_countable_to_dense (α := ℚ) (β := Set.Ioo q₁ q₂)

theorem rat_embed_Ioi (q₀ : ℚ) : Nonempty (ℚ ↪o Set.Ioi q₀) := by
  have h1 : q₀ < q₀ + 1 := lt_add_one q₀
  have h2 : q₀ + 1 < q₀ + 1 + 1 := lt_add_one (q₀ + 1)
  have : Nontrivial (Set.Ioi q₀) :=
    ⟨⟨⟨q₀ + 1, h1⟩, ⟨q₀ + 1 + 1, h1.trans h2⟩, fun heq =>
      ne_of_lt h2 (congrArg Subtype.val heq)⟩⟩
  exact Order.embedding_from_countable_to_dense (α := ℚ) (β := Set.Ioi q₀)

theorem rat_embed_Icc {q₁ q₂ : ℚ} (h : q₁ < q₂) : Nonempty (ℚ ↪o Set.Icc q₁ q₂) := by
  rcases rat_embed_Ioo h with ⟨e⟩
  refine ⟨e.trans (OrderEmbedding.ofStrictMono (fun x => ⟨x.1, le_of_lt x.2.1, le_of_lt x.2.2⟩)
    fun _ _ hab => hab)⟩

theorem scattered_of_wellFoundedLT_proof {α : Type u} [LinearOrder α] [WellFoundedLT α] :
    IsScattered α := by
  rintro ⟨f⟩
  let s : Set α := Set.range (fun n : ℕ => f (-(n : ℚ)))
  have hs : s.Nonempty := ⟨f 0, 0, by simp⟩
  let m := (wellFounded_lt (α := α)).min s hs
  have hm_mem : m ∈ s := (wellFounded_lt (α := α)).min_mem s hs
  rcases hm_mem with ⟨n, hn⟩
  have hlt_q : -((n + 1 : ℕ) : ℚ) < -(n : ℚ) := by
    apply neg_lt_neg
    exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
  have hlt : f (-((n + 1 : ℕ) : ℚ)) < m := hn ▸ f.strictMono hlt_q
  exact (wellFounded_lt (α := α)).not_lt_min s (x := f (-((n + 1 : ℕ) : ℚ))) ⟨n + 1, rfl⟩ hlt

theorem scattered_of_wellFoundedGT_proof {α : Type u} [LinearOrder α] [WellFoundedGT α] :
    IsScattered α :=
  scattered_orderDual_iff_proof.mp scattered_of_wellFoundedLT_proof

private lemma sigma_rec_lt {ι : Type u} {α : ι → Type v} [∀ i, LinearOrder (α i)]
    {i ix iy : ι} {a : α ix} {b : α iy} (hx : ix = i) (hy : iy = i)
    (h : ∃ heq : ix = iy, heq.rec (motive := fun j _ => α j) a < b) :
    hx.rec (motive := fun j _ => α j) a < hy.rec (motive := fun j _ => α j) b := by
  subst hx
  subst hy
  rcases h with ⟨_, hlt⟩
  exact hlt

theorem scattered_sigmaLex_proof {ι : Type u} {α : ι → Type v}
    [LinearOrder ι] [∀ i, LinearOrder (α i)]
    (hι : IsScattered ι) (hα : ∀ i, IsScattered (α i)) :
    IsScattered (Σₗ i, α i) := by
  rintro ⟨f⟩
  by_cases h : ∃ q₁ q₂ : ℚ, q₁ < q₂ ∧ (f q₁).1 = (f q₂).1
  · rcases h with ⟨q₁, q₂, hlt, heq⟩
    let i : ι := (f q₁).1
    have hconst : ∀ q : Set.Ioo q₁ q₂, (f q.1).1 = i := by
      intro q
      have h1 : f q₁ < f q.1 := f.strictMono q.2.1
      have h2 : f q.1 < f q₂ := f.strictMono q.2.2
      have hle1 : i ≤ (f q.1).1 := by
        rcases Sigma.Lex.lt_def.mp h1 with hlt1 | ⟨heq1, _⟩
        · exact le_of_lt hlt1
        · exact le_of_eq heq1
      have hle2 : (f q.1).1 ≤ i := by
        have hq2 : (f q.1).1 ≤ (f q₂).1 := by
          rcases Sigma.Lex.lt_def.mp h2 with hlt2 | ⟨heq2, _⟩
          · exact le_of_lt hlt2
          · exact le_of_eq heq2
        exact hq2.trans (le_of_eq heq.symm)
      exact le_antisymm hle2 hle1
    let g : Set.Ioo q₁ q₂ → α i := fun q => (hconst q).rec (f q.1).2
    have hg : StrictMono g := by
      intro a b hab
      have hfab : f a.1 < f b.1 := f.strictMono hab
      have ha : (f a.1).1 = i := hconst a
      have hb : (f b.1).1 = i := hconst b
      rcases Sigma.Lex.lt_def.mp hfab with hlt_fst | h_snd
      · rw [ha, hb] at hlt_fst
        exact False.elim (lt_irrefl i hlt_fst)
      · exact sigma_rec_lt ha hb h_snd
    rcases rat_embed_Ioo hlt with ⟨e⟩
    exact hα i ⟨e.trans (OrderEmbedding.ofStrictMono g hg)⟩
  · push Not at h
    have hmono : StrictMono (fun q : ℚ => (f q).1) := by
      intro q₁ q₂ hlt
      have hle : (f q₁).1 ≤ (f q₂).1 := by
        rcases Sigma.Lex.lt_def.mp (f.strictMono hlt) with hlt1 | ⟨heq1, _⟩
        · exact le_of_lt hlt1
        · exact le_of_eq heq1
      exact lt_of_le_of_ne hle (h q₁ q₂ hlt)
    exact hι ⟨OrderEmbedding.ofStrictMono (fun q => (f q).1) hmono⟩

theorem scattered_sigmaLex_of_wellFoundedLT_proof {ι : Type u} {α : ι → Type v}
    [LinearOrder ι] [WellFoundedLT ι] [∀ i, LinearOrder (α i)]
    (hα : ∀ i, IsScattered (α i)) : IsScattered (Σₗ i, α i) :=
  scattered_sigmaLex_proof scattered_of_wellFoundedLT_proof hα

theorem scattered_sigmaLex_of_wellFoundedGT_proof {ι : Type u} {α : ι → Type v}
    [LinearOrder ι] [WellFoundedGT ι] [∀ i, LinearOrder (α i)]
    (hα : ∀ i, IsScattered (α i)) : IsScattered (Σₗ i, α i) :=
  scattered_sigmaLex_proof scattered_of_wellFoundedGT_proof hα

/-! ### General lexicographic decomposition along a monotone map -/

private lemma fiber_rec_val {L : Type u} {Q : Type v} (π : L → Q) {q₁ q₂ : Q} (h : q₁ = q₂)
    (x : {x : L // π x = q₁}) :
    (h.rec (motive := fun q _ => {x : L // π x = q}) x).1 = x.1 := by
  subst h
  rfl

/-- Any monotone map `π : L →o Q` between linear orders yields a canonical order isomorphism
between `L` and the lexicographic sum of its fibers over `Q`. -/
def sigmaLexOrderIsoOfOrderHom {L : Type u} {Q : Type v} [LinearOrder L] [LinearOrder Q]
    (π : L →o Q) : L ≃o Σₗ q : Q, {x : L // π x = q} where
  toFun x := ⟨π x, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by subst hx; rfl
  map_rel_iff' := by
    intro a b
    constructor
    · intro h
      rcases Sigma.Lex.le_def.mp h with hlt | ⟨heq, hle⟩
      · by_contra hba
        exact not_lt_of_ge (π.monotone (le_of_not_ge hba)) hlt
      · change (heq.rec (motive := fun q _ => {x : L // π x = q}) ⟨a, rfl⟩).1 ≤ b at hle
        rwa [fiber_rec_val π heq ⟨a, rfl⟩] at hle
    · intro hab
      rcases lt_or_eq_of_le (π.monotone hab) with hlt | heq
      · exact Sigma.Lex.left _ _ hlt
      · refine Sigma.Lex.le_def.mpr (Or.inr ⟨heq, ?_⟩)
        change (heq.rec (motive := fun q _ => {x : L // π x = q}) ⟨a, rfl⟩).1 ≤ b
        rw [fiber_rec_val π heq ⟨a, rfl⟩]
        exact hab

/-! ### Convex equivalence relations (condensations) and their quotient linear orders -/

/-- A binary relation on a linear order is a convex equivalence relation (condensation) if it is
an equivalence relation whose equivalence classes are order-convex. -/
structure IsConvexEquiv {L : Type u} [LinearOrder L] (R : L → L → Prop) : Prop where
  equiv : Equivalence R
  convex : ∀ {x w y : L}, x ≤ w → w ≤ y → R x y → R x w

theorem IsConvexEquiv.convex_min_max {L : Type u} [LinearOrder L] {R : L → L → Prop}
    (hR : IsConvexEquiv R) {x y w : L} (hw : w ∈ Set.Icc (min x y) (max x y)) (hxy : R x y) :
    R x w := by
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hw
    exact hR.convex hw.1 hw.2 hxy
  · rw [min_eq_right hle, max_eq_left hle] at hw
    exact hR.equiv.trans hxy (hR.convex hw.1 hw.2 (hR.equiv.symm hxy))

theorem IsConvexEquiv.quot_mk_eq_iff {L : Type u} [LinearOrder L] {R : L → L → Prop}
    (hR : IsConvexEquiv R) {x y : L} : Quot.mk R x = Quot.mk R y ↔ R x y := by
  constructor
  · intro h
    let s : Setoid L := ⟨R, hR.equiv⟩
    exact Quotient.exact (s := s) h
  · exact Quot.sound

/-- Type synonym of `Quot R` equipped with the canonical quotient `LinearOrder` induced by a
convex equivalence relation `R`. -/
def ConvexQuot {L : Type u} [LinearOrder L] (R : L → L → Prop) (_ : IsConvexEquiv R) : Type u :=
  Quot R

theorem IsConvexEquiv.le_wellDefined {L : Type u} [LinearOrder L] {R : L → L → Prop}
    (hR : IsConvexEquiv R) {x x' y y' : L} (hx : R x x') (hy : R y y') :
    (R x y ∨ x ≤ y) ↔ (R x' y' ∨ x' ≤ y') := by
  suffices h : ∀ {a a' b b' : L}, R a a' → R b b' → (R a b ∨ a ≤ b) → (R a' b' ∨ a' ≤ b') from
    ⟨h hx hy, h (hR.equiv.symm hx) (hR.equiv.symm hy)⟩
  intro a a' b b' ha hb hab
  by_cases hR' : R a' b'
  · exact Or.inl hR'
  · right
    have hRab : ¬ R a b := fun h => hR' (hR.equiv.trans (hR.equiv.symm ha) (hR.equiv.trans h hb))
    have hlt : a < b := lt_of_le_of_ne (hab.resolve_left hRab) fun heq => hRab (heq ▸ hR.equiv.refl a)
    by_contra hba
    have hlt' : b' < a' := lt_of_not_ge hba
    rcases le_total a a' with haa' | ha'a
    · rcases le_total b a' with hba' | ha'b
      · exact hRab (hR.convex (le_of_lt hlt) hba' ha)
      · have hRb'a' : R b' a' := hR.convex (le_of_lt hlt') ha'b (hR.equiv.symm hb)
        exact hR' (hR.equiv.symm hRb'a')
    · have hRb'a : R b' a := hR.convex (le_of_lt (hlt'.trans_le ha'a)) (le_of_lt hlt) (hR.equiv.symm hb)
      exact hRab (hR.equiv.symm (hR.equiv.trans hb hRb'a))

theorem IsConvexEquiv.lt_wellDefined {L : Type u} [LinearOrder L] {R : L → L → Prop}
    (hR : IsConvexEquiv R) {x x' y y' : L} (hx : R x x') (hy : R y y') :
    (¬ R x y ∧ x < y) ↔ (¬ R x' y' ∧ x' < y') := by
  have h1 : R x y ↔ R x' y' :=
    ⟨fun h => hR.equiv.trans (hR.equiv.symm hx) (hR.equiv.trans h hy),
     fun h => hR.equiv.trans hx (hR.equiv.trans h (hR.equiv.symm hy))⟩
  have h2 := hR.le_wellDefined hx hy
  constructor
  · rintro ⟨hnr, hlt⟩
    have hnr' : ¬ R x' y' := fun h => hnr (h1.mpr h)
    have hle' : x' ≤ y' := (h2.mp (Or.inr (le_of_lt hlt))).resolve_left hnr'
    exact ⟨hnr', lt_of_le_of_ne hle' fun heq => hnr' (heq ▸ hR.equiv.refl x')⟩
  · rintro ⟨hnr', hlt'⟩
    have hnr : ¬ R x y := fun h => hnr' (h1.mp h)
    have hle : x ≤ y := (h2.mpr (Or.inr (le_of_lt hlt'))).resolve_left hnr
    exact ⟨hnr, lt_of_le_of_ne hle fun heq => hnr (heq ▸ hR.equiv.refl x)⟩

def ConvexQuot.leRel {L : Type u} [LinearOrder L] {R : L → L → Prop} {hR : IsConvexEquiv R} :
    ConvexQuot R hR → ConvexQuot R hR → Prop :=
  Quot.lift₂ (fun x y => R x y ∨ x ≤ y)
    (fun x _ _ hy => propext (hR.le_wellDefined (hR.equiv.refl x) hy))
    (fun _ _ y hx => propext (hR.le_wellDefined hx (hR.equiv.refl y)))

def ConvexQuot.ltRel {L : Type u} [LinearOrder L] {R : L → L → Prop} {hR : IsConvexEquiv R} :
    ConvexQuot R hR → ConvexQuot R hR → Prop :=
  Quot.lift₂ (fun x y => ¬ R x y ∧ x < y)
    (fun x _ _ hy => propext (hR.lt_wellDefined (hR.equiv.refl x) hy))
    (fun _ _ y hx => propext (hR.lt_wellDefined hx (hR.equiv.refl y)))

/-- Canonical `LinearOrder` on the condensation quotient `ConvexQuot R hR`. -/
noncomputable instance ConvexQuot.instLinearOrder {L : Type u} [LinearOrder L]
    {R : L → L → Prop} {hR : IsConvexEquiv R} : LinearOrder (ConvexQuot R hR) where
  le := ConvexQuot.leRel
  lt := ConvexQuot.ltRel
  le_refl := by
    intro a
    induction a using Quot.ind with
    | _ x => exact Or.inl (hR.equiv.refl x)
  le_trans := by
    intro a b c
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        induction c using Quot.ind with
        | _ z =>
          intro hxy hyz
          rcases hxy with hr1 | hle1
          · exact (hR.le_wellDefined (hR.equiv.symm hr1) (hR.equiv.refl z)).mp hyz
          · rcases hyz with hr2 | hle2
            · exact (hR.le_wellDefined (hR.equiv.refl x) hr2).mp (Or.inr hle1)
            · exact Or.inr (hle1.trans hle2)
  lt_iff_le_not_ge := by
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        constructor
        · rintro ⟨hnr, hlt⟩
          refine ⟨Or.inr (le_of_lt hlt), ?_⟩
          rintro (hr | hle)
          · exact hnr (hR.equiv.symm hr)
          · exact not_lt_of_ge hle hlt
        · rintro ⟨hr | hle, hnot⟩
          · exact False.elim (hnot (Or.inl (hR.equiv.symm hr)))
          · have hnr : ¬ R x y := fun hr => hnot (Or.inl (hR.equiv.symm hr))
            exact ⟨hnr, lt_of_le_of_ne hle fun heq => hnr (heq ▸ hR.equiv.refl x)⟩
  le_antisymm := by
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        intro hxy hyx
        apply Quot.sound
        rcases hxy with hr | hle
        · exact hr
        · rcases hyx with hr' | hle'
          · exact hR.equiv.symm hr'
          · exact le_antisymm hle hle' ▸ hR.equiv.refl x
  le_total := by
    intro a b
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        rcases le_total x y with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- The canonical surjective order homomorphism `L →o ConvexQuot R hR`. -/
noncomputable def convexQuotMk {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) : L →o ConvexQuot R hR where
  toFun := Quot.mk R
  monotone' _ _ h := by
    change ConvexQuot.leRel (hR := hR) (Quot.mk R _) (Quot.mk R _)
    exact Or.inr h

theorem convexQuotMk_surjective {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) : Function.Surjective (convexQuotMk hR) :=
  Quot.exists_rep

theorem convexQuotMk_eq_iff {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) {x y : L} :
    convexQuotMk hR x = convexQuotMk hR y ↔ R x y :=
  hR.quot_mk_eq_iff

theorem convexQuotMk_lt_iff {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) {x y : L} :
    convexQuotMk hR x < convexQuotMk hR y ↔ ¬ R x y ∧ x < y := by
  change ConvexQuot.ltRel (hR := hR) (Quot.mk R x) (Quot.mk R y) ↔ _
  rfl

theorem image_Icc_convexQuotMk {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) (x y : L) :
    (convexQuotMk hR '' Set.Icc (min x y) (max x y)) =
      Set.Icc (min (convexQuotMk hR x) (convexQuotMk hR y))
              (max (convexQuotMk hR x) (convexQuotMk hR y)) := by
  have hmin_eq : min (convexQuotMk hR x) (convexQuotMk hR y) = convexQuotMk hR (min x y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left ((convexQuotMk hR).monotone h)]
    · rw [min_eq_right h, min_eq_right ((convexQuotMk hR).monotone h)]
  have hmax_eq : max (convexQuotMk hR x) (convexQuotMk hR y) = convexQuotMk hR (max x y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right ((convexQuotMk hR).monotone h)]
    · rw [max_eq_left h, max_eq_left ((convexQuotMk hR).monotone h)]
  ext c
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rw [Set.mem_Icc, hmin_eq, hmax_eq]
    exact ⟨(convexQuotMk hR).monotone hw1, (convexQuotMk hR).monotone hw2⟩
  · rintro ⟨hc1, hc2⟩
    obtain ⟨w, rfl⟩ := convexQuotMk_surjective hR c
    rw [hmin_eq] at hc1
    rw [hmax_eq] at hc2
    rcases le_total (min x y) w with hw1 | hw1
    · rcases le_total w (max x y) with hw2 | hw2
      · exact ⟨w, ⟨hw1, hw2⟩, rfl⟩
      · have heq : convexQuotMk hR w = convexQuotMk hR (max x y) :=
          le_antisymm hc2 ((convexQuotMk hR).monotone hw2)
        exact ⟨max x y, ⟨min_le_max, le_rfl⟩, heq.symm⟩
    · have heq : convexQuotMk hR w = convexQuotMk hR (min x y) :=
        le_antisymm ((convexQuotMk hR).monotone hw1) hc1
      exact ⟨min x y, ⟨le_rfl, min_le_max⟩, heq.symm⟩

theorem finiteCondStep_iff_finite_Icc {L : Type u} [LinearOrder L]
    {R : L → L → Prop} (hR : IsConvexEquiv R) (x y : L) :
    FiniteCondStep R x y ↔
      (Set.Icc (min (convexQuotMk hR x) (convexQuotMk hR y))
               (max (convexQuotMk hR x) (convexQuotMk hR y))).Finite := by
  change (convexQuotMk hR '' Set.Icc (min x y) (max x y)).Finite ↔ _
  rw [image_Icc_convexQuotMk hR x y]

theorem Icc_min_max_subset_union {L : Type u} [LinearOrder L] (x y z : L) :
    Set.Icc (min x z) (max x z) ⊆
      Set.Icc (min x y) (max x y) ∪ Set.Icc (min y z) (max y z) := by
  intro w ⟨hw1, hw2⟩
  rcases le_total w y with hwy | hyw
  · rcases min_choice x z with hmin | hmin
    · left; exact ⟨(min_le_left x y).trans (hmin ▸ hw1), hwy.trans (le_max_right x y)⟩
    · right; exact ⟨(min_le_right y z).trans (hmin ▸ hw1), hwy.trans (le_max_left y z)⟩
  · rcases max_choice x z with hmax | hmax
    · left; exact ⟨(min_le_right x y).trans hyw, (hmax ▸ hw2).trans (le_max_left x y)⟩
    · right; exact ⟨(min_le_left y z).trans hyw, (hmax ▸ hw2).trans (le_max_right y z)⟩

end TruthMines.Order.ScatteredLinearOrders
