module

public import TruthMines.Order.ScatteredLinearOrders.Statement
import TruthMines.Order.ScatteredLinearOrders.Proof.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Hausdorff's Scattered Condensation Decomposition and Uniqueness

Proves that `ScatteredEquiv` is a convex equivalence relation whose quotient linear order is
densely ordered, whose fibers are the maximal scattered convex subsets of `L`, and that this
decomposition is unique up to a unique order isomorphism among all surjective monotone maps onto
densely ordered linear orders with scattered fibers (Hausdorff 1908; Rosenstein 1982, Ch. 4).
-/

set_option autoImplicit false

namespace TruthMines.Order.ScatteredLinearOrders

universe u v w

private theorem scatteredEquiv_refl {L : Type u} [LinearOrder L] (x : L) : ScatteredEquiv x x := by
  unfold ScatteredEquiv
  have : Subsingleton (Set.Icc (min x x) (max x x)) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : a.1 = x := le_antisymm (by simpa using a.2.2) (by simpa using a.2.1)
    have hb : b.1 = x := le_antisymm (by simpa using b.2.2) (by simpa using b.2.1)
    exact ha.trans hb.symm
  exact scattered_of_subsingleton

private theorem scatteredEquiv_symm {L : Type u} [LinearOrder L] {x y : L}
    (h : ScatteredEquiv x y) : ScatteredEquiv y x := by
  unfold ScatteredEquiv at h ⊢
  rwa [min_comm, max_comm]

private theorem scatteredEquiv_trans_of_le {L : Type u} [LinearOrder L] {x y z : L} (hxz : x ≤ z)
    (hxy : ScatteredEquiv x y) (hyz : ScatteredEquiv y z) : ScatteredEquiv x z := by
  unfold ScatteredEquiv at hxy hyz ⊢
  rw [min_eq_left hxz, max_eq_right hxz]
  rcases le_total y x with hyx | hxy_le
  · refine scattered_of_orderEmbedding_proof ?_ hyz
    refine ⟨OrderEmbedding.ofStrictMono
      (fun w : Set.Icc x z => ⟨w.1, (min_le_left y z).trans (hyx.trans w.2.1),
        w.2.2.trans (le_max_right y z)⟩) fun _ _ h => h⟩
  · rcases le_total z y with hzy | hyz_le
    · refine scattered_of_orderEmbedding_proof ?_ hxy
      refine ⟨OrderEmbedding.ofStrictMono
        (fun w : Set.Icc x z => ⟨w.1, (min_le_left x y).trans w.2.1,
          (w.2.2.trans hzy).trans (le_max_right x y)⟩) fun _ _ h => h⟩
    · rintro ⟨f⟩
      by_cases h : ∃ q₀ : ℚ, y < (f q₀).1
      · rcases h with ⟨q₀, hq₀⟩
        rcases rat_embed_Ioi q₀ with ⟨e⟩
        refine hyz ⟨e.trans (OrderEmbedding.ofStrictMono
          (fun q : Set.Ioi q₀ => ⟨(f q.1).1,
            (min_le_left y z).trans (le_of_lt (hq₀.trans (f.strictMono q.2))),
            (f q.1).2.2.trans (le_max_right y z)⟩)
          fun _ _ hab => f.strictMono hab)⟩
      · push Not at h
        refine hxy ⟨OrderEmbedding.ofStrictMono
          (fun q : ℚ => ⟨(f q).1, (min_le_left x y).trans (f q).2.1,
            (h q).trans (le_max_right x y)⟩)
          fun _ _ hab => f.strictMono hab⟩

private theorem scatteredEquiv_isConvexEquiv {L : Type u} [LinearOrder L] :
    IsConvexEquiv (ScatteredEquiv (L := L)) where
  equiv :=
    { refl := scatteredEquiv_refl
      symm := scatteredEquiv_symm
      trans := fun {x y z} hxy hyz => by
        rcases le_total x z with hxz | hzx
        · exact scatteredEquiv_trans_of_le hxz hxy hyz
        · exact scatteredEquiv_symm (scatteredEquiv_trans_of_le hzx (scatteredEquiv_symm hyz)
            (scatteredEquiv_symm hxy)) }
  convex := fun {x w y} hxw hwy hxy => by
    unfold ScatteredEquiv at hxy ⊢
    have hxy_le : x ≤ y := hxw.trans hwy
    rw [min_eq_left hxw, max_eq_right hxw]
    rw [min_eq_left hxy_le, max_eq_right hxy_le] at hxy
    refine scattered_of_orderEmbedding_proof ?_ hxy
    exact ⟨OrderEmbedding.ofStrictMono
      (fun u : Set.Icc x w => ⟨u.1, u.2.1, u.2.2.trans hwy⟩) fun _ _ h => h⟩

private theorem ordConnected_fiber_of_orderHom {L : Type u} {Q : Type v}
    [LinearOrder L] [LinearOrder Q] (π : L →o Q) (q : Q) :
    Set.OrdConnected {x : L | π x = q} := by
  refine ⟨fun x hx y hy w hw => ?_⟩
  have h1 : q ≤ π w := hx ▸ π.monotone hw.1
  have h2 : π w ≤ q := hy ▸ π.monotone hw.2
  exact le_antisymm h2 h1

private theorem scattered_fiber_scatteredQuot {L : Type u} [LinearOrder L]
    (q : ConvexQuot (ScatteredEquiv (L := L)) scatteredEquiv_isConvexEquiv) :
    IsScattered {x : L // convexQuotMk scatteredEquiv_isConvexEquiv x = q} := by
  rintro ⟨f⟩
  have h01 : (0 : ℚ) < 1 := zero_lt_one
  have hsc : ScatteredEquiv (f 0).1 (f 1).1 :=
    (convexQuotMk_eq_iff scatteredEquiv_isConvexEquiv).mp ((f 0).2.trans (f 1).2.symm)
  have hf01 : (f 0).1 ≤ (f 1).1 := le_of_lt (f.strictMono h01)
  rcases rat_embed_Icc h01 with ⟨e⟩
  refine hsc ⟨e.trans (OrderEmbedding.ofStrictMono
    (fun t : Set.Icc (0 : ℚ) 1 =>
      ⟨(f t.1).1,
       by rw [min_eq_left hf01]; exact f.monotone t.2.1,
       by rw [max_eq_right hf01]; exact f.monotone t.2.2⟩)
    fun _ _ hab => f.strictMono hab)⟩

private theorem denselyOrdered_scatteredQuot {L : Type u} [LinearOrder L] :
    DenselyOrdered (ConvexQuot (ScatteredEquiv (L := L)) scatteredEquiv_isConvexEquiv) := by
  let π := convexQuotMk (scatteredEquiv_isConvexEquiv (L := L))
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨x, rfl⟩ := convexQuotMk_surjective (scatteredEquiv_isConvexEquiv (L := L)) a
  obtain ⟨y, rfl⟩ := convexQuotMk_surjective (scatteredEquiv_isConvexEquiv (L := L)) b
  have hlt_xy : x < y := ((convexQuotMk_lt_iff _).mp hab).2
  have hnot_sc : ¬ ScatteredEquiv x y := ((convexQuotMk_lt_iff _).mp hab).1
  by_contra hno
  push Not at hno
  have hsplit : ∀ w : Set.Icc x y, π w.1 = π x ∨ π w.1 = π y := by
    intro w
    have h1 : π x ≤ π w.1 := π.monotone w.2.1
    have h2 : π w.1 ≤ π y := π.monotone w.2.2
    rcases eq_or_lt_of_le h1 with heq | hlt1
    · exact Or.inl heq.symm
    · exact Or.inr (le_antisymm h2 (hno (π w.1) hlt1))
  have hnot_icc : ¬ IsScattered (Set.Icc x y) := by
    intro hsc
    apply hnot_sc
    unfold ScatteredEquiv
    rwa [min_eq_left (le_of_lt hlt_xy), max_eq_right (le_of_lt hlt_xy)]
  have hEmbed : Nonempty (ℚ ↪o Set.Icc x y) := by
    by_contra hempty
    exact hnot_icc hempty
  rcases hEmbed with ⟨f⟩
  have h_no_two : ∀ q₁ q₂ : ℚ, q₁ < q₂ → π (f q₁).1 = π (f q₂).1 → False := by
    intro q₁ q₂ hq heq
    have hsc : ScatteredEquiv (f q₁).1 (f q₂).1 :=
      (convexQuotMk_eq_iff _).mp heq
    have hf12 : (f q₁).1 ≤ (f q₂).1 := le_of_lt (f.strictMono hq)
    rcases rat_embed_Icc hq with ⟨e⟩
    exact hsc ⟨e.trans (OrderEmbedding.ofStrictMono
      (fun t : Set.Icc q₁ q₂ =>
        ⟨(f t.1).1,
         by rw [min_eq_left hf12]; exact f.monotone t.2.1,
         by rw [max_eq_right hf12]; exact f.monotone t.2.2⟩)
      fun _ _ h => f.strictMono h)⟩
  have hex_tail : ∃ q₀ : ℚ, ∀ q : ℚ, q₀ < q → π (f q).1 = π y := by
    by_cases hA : ∃ q₀ : ℚ, π (f q₀).1 = π x
    · rcases hA with ⟨q₀, hq₀⟩
      refine ⟨q₀, fun q hq => ?_⟩
      rcases hsplit (f q) with hfx | hfy
      · exact False.elim (h_no_two q₀ q hq (hq₀.trans hfx.symm))
      · exact hfy
    · push Not at hA
      exact ⟨0, fun q _ => (hsplit (f q)).resolve_left (hA q)⟩
  rcases hex_tail with ⟨q₀, htail⟩
  have h1 : q₀ < q₀ + 1 := lt_add_one q₀
  have h2 : q₀ + 1 < q₀ + 1 + 1 := lt_add_one (q₀ + 1)
  exact h_no_two (q₀ + 1) (q₀ + 1 + 1) h2
    ((htail (q₀ + 1) h1).trans (htail (q₀ + 1 + 1) (h1.trans h2)).symm)

private theorem subsingleton_scatteredQuot_iff {L : Type u} [LinearOrder L] :
    Subsingleton (ConvexQuot (ScatteredEquiv (L := L)) scatteredEquiv_isConvexEquiv) ↔
      IsScattered L := by
  let π := convexQuotMk (scatteredEquiv_isConvexEquiv (L := L))
  constructor
  · intro hsub
    by_cases hne : Nonempty L
    · rcases hne with ⟨x₀⟩
      refine scattered_of_orderEmbedding_proof ?_ (scattered_fiber_scatteredQuot (π x₀))
      exact ⟨OrderEmbedding.ofStrictMono (fun x : L => ⟨x, Subsingleton.elim _ _⟩) fun _ _ h => h⟩
    · have : Subsingleton L := ⟨fun a _ => False.elim (hne ⟨a⟩)⟩
      exact scattered_of_subsingleton
  · intro hsc
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := convexQuotMk_surjective (scatteredEquiv_isConvexEquiv (L := L)) a
    obtain ⟨y, rfl⟩ := convexQuotMk_surjective (scatteredEquiv_isConvexEquiv (L := L)) b
    apply (convexQuotMk_eq_iff _).mpr
    exact scattered_of_orderEmbedding_proof ⟨OrderEmbedding.subtype _⟩ hsc

public theorem hausdorff_condensation_decomposition_proof {L : Type u} [LinearOrder L] :
    ∃ (Q : Type u) (_ : LinearOrder Q),
      DenselyOrdered Q ∧
      (Subsingleton Q ↔ IsScattered L) ∧
      ∃ π : L →o Q,
        Function.Surjective π ∧
        (∀ x y : L, π x = π y ↔ ScatteredEquiv x y) ∧
        (∀ q : Q,
          IsScattered {x : L // π x = q} ∧
          Set.OrdConnected {x : L | π x = q} ∧
          ∀ S : Set L, Set.OrdConnected S → IsScattered S →
            (∃ x ∈ S, π x = q) → S ⊆ {x : L | π x = q}) ∧
        Nonempty (L ≃o Σₗ q : Q, {x : L // π x = q}) := by
  let hR := scatteredEquiv_isConvexEquiv (L := L)
  let Q := ConvexQuot (ScatteredEquiv (L := L)) hR
  let π : L →o Q := convexQuotMk hR
  refine ⟨Q, inferInstance, denselyOrdered_scatteredQuot, subsingleton_scatteredQuot_iff,
    π, convexQuotMk_surjective hR, fun x y => convexQuotMk_eq_iff hR, ?_,
    ⟨sigmaLexOrderIsoOfOrderHom π⟩⟩
  intro q
  refine ⟨scattered_fiber_scatteredQuot q, ordConnected_fiber_of_orderHom π q, ?_⟩
  intro S hSconn hSsc ⟨x, hxS, hxq⟩ y hyS
  change π y = q
  rw [← hxq]
  apply (convexQuotMk_eq_iff hR).mpr
  unfold ScatteredEquiv
  have hsub : Set.Icc (min y x) (max y x) ⊆ S := by
    intro w hw
    rcases le_total y x with hyx | hxy
    · rw [min_eq_left hyx, max_eq_right hyx] at hw
      exact hSconn.out hyS hxS hw
    · rw [min_eq_right hxy, max_eq_left hxy] at hw
      exact hSconn.out hxS hyS hw
  exact scattered_of_orderEmbedding_proof
    ⟨OrderEmbedding.ofStrictMono (fun w : Set.Icc (min y x) (max y x) => ⟨w.1, hsub w.2⟩)
      fun _ _ h => h⟩ hSsc

/-- Any surjective monotone map onto a densely ordered quotient with scattered fibers identifies
exactly the `ScatteredEquiv`-equivalent pairs. -/
private theorem eq_iff_scatteredEquiv_of_dense_scattered_fibers {L : Type u} {Q : Type v}
    [LinearOrder L] [LinearOrder Q] (π : L →o Q)
    (hsurj : Function.Surjective π) (hdense : DenselyOrdered Q)
    (hfiber : ∀ q : Q, IsScattered {x : L // π x = q}) (x y : L) :
    π x = π y ↔ ScatteredEquiv x y := by
  constructor
  · intro heq
    unfold ScatteredEquiv
    have hconn := ordConnected_fiber_of_orderHom π (π x)
    have hmem : ∀ w ∈ Set.Icc (min x y) (max x y), π w = π x := by
      intro w hw
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at hw
        exact hconn.out rfl heq.symm hw
      · rw [min_eq_right hyx, max_eq_left hyx] at hw
        exact hconn.out heq.symm rfl hw
    exact scattered_of_orderEmbedding_proof
      ⟨OrderEmbedding.ofStrictMono (fun w : Set.Icc (min x y) (max x y) => ⟨w.1, hmem w.1 w.2⟩)
        fun _ _ h => h⟩ (hfiber (π x))
  · intro hsc
    by_contra hne
    suffices hlt_contra : ∀ a b : L, π a < π b → ¬ ScatteredEquiv a b by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_contra x y hlt hsc
      · exact hlt_contra y x hgt (scatteredEquiv_symm hsc)
    intro a b hab hsc_ab
    have hab_L : a < b := by
      by_contra hba
      exact not_lt_of_ge (π.monotone (le_of_not_gt hba)) hab
    obtain ⟨m, hm1, hm2⟩ := exists_between hab
    obtain ⟨m', hm'1, hm'2⟩ := exists_between hm1
    have : Nontrivial (Set.Ioo (π a) (π b)) :=
      ⟨⟨⟨m', hm'1, hm'2.trans hm2⟩, ⟨m, hm1, hm2⟩, fun heq =>
        ne_of_lt hm'2 (congrArg Subtype.val heq)⟩⟩
    obtain ⟨g⟩ := Order.embedding_from_countable_to_dense (α := ℚ) (β := Set.Ioo (π a) (π b))
    let lift : ℚ → L := fun q => Classical.choose (hsurj (g q).1)
    have hlift : ∀ q : ℚ, π (lift q) = (g q).1 := fun q => Classical.choose_spec (hsurj (g q).1)
    have hmem : ∀ q : ℚ, lift q ∈ Set.Icc (min a b) (max a b) := by
      intro q
      rw [min_eq_left (le_of_lt hab_L), max_eq_right (le_of_lt hab_L)]
      constructor
      · by_contra hlt
        have hle := π.monotone (le_of_lt (lt_of_not_ge hlt))
        rw [hlift q] at hle
        exact not_lt_of_ge hle (g q).2.1
      · by_contra hlt
        have hle := π.monotone (le_of_lt (lt_of_not_ge hlt))
        rw [hlift q] at hle
        exact not_lt_of_ge hle (g q).2.2
    have hmono : StrictMono (fun q : ℚ => (⟨lift q, hmem q⟩ : Set.Icc (min a b) (max a b))) := by
      intro q₁ q₂ hq
      change lift q₁ < lift q₂
      by_contra hge
      have hle := π.monotone (le_of_not_gt hge)
      rw [hlift q₁, hlift q₂] at hle
      exact not_lt_of_ge hle (g.strictMono hq)
    exact hsc_ab ⟨OrderEmbedding.ofStrictMono _ hmono⟩

public theorem hausdorff_condensation_unique_proof {L : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [LinearOrder L] [LinearOrder Q₁] [LinearOrder Q₂]
    (π₁ : L →o Q₁) (π₂ : L →o Q₂)
    (hsurj₁ : Function.Surjective π₁) (hsurj₂ : Function.Surjective π₂)
    (hdense₁ : DenselyOrdered Q₁) (hdense₂ : DenselyOrdered Q₂)
    (hfiber₁ : ∀ q : Q₁, IsScattered {x : L // π₁ x = q})
    (hfiber₂ : ∀ q : Q₂, IsScattered {x : L // π₂ x = q}) :
    ∃! e : Q₁ ≃o Q₂, ∀ x : L, e (π₁ x) = π₂ x := by
  have heq_iff : ∀ x y : L, π₁ x = π₁ y ↔ π₂ x = π₂ y := fun x y =>
    (eq_iff_scatteredEquiv_of_dense_scattered_fibers π₁ hsurj₁ hdense₁ hfiber₁ x y).trans
      (eq_iff_scatteredEquiv_of_dense_scattered_fibers π₂ hsurj₂ hdense₂ hfiber₂ x y).symm
  have hle_iff : ∀ x y : L, π₁ x ≤ π₁ y ↔ π₂ x ≤ π₂ y := by
    intro x y
    constructor
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact le_of_eq ((heq_iff x y).mp heq)
      · have hxy : x ≤ y := by
          by_contra hyx
          exact not_lt_of_ge (π₁.monotone (le_of_not_ge hyx)) hlt
        exact π₂.monotone hxy
    · intro h
      rcases eq_or_lt_of_le h with heq | hlt
      · exact le_of_eq ((heq_iff x y).mpr heq)
      · have hxy : x ≤ y := by
          by_contra hyx
          exact not_lt_of_ge (π₂.monotone (le_of_not_ge hyx)) hlt
        exact π₁.monotone hxy
  let s₁ : Q₁ → L := fun q => Classical.choose (hsurj₁ q)
  have hs₁ : ∀ q, π₁ (s₁ q) = q := fun q => Classical.choose_spec (hsurj₁ q)
  let s₂ : Q₂ → L := fun q => Classical.choose (hsurj₂ q)
  have hs₂ : ∀ q, π₂ (s₂ q) = q := fun q => Classical.choose_spec (hsurj₂ q)
  let e : Q₁ ≃o Q₂ :=
    { toFun := fun q => π₂ (s₁ q)
      invFun := fun q => π₁ (s₂ q)
      left_inv := fun q => by
        dsimp only
        have h : π₂ (s₂ (π₂ (s₁ q))) = π₂ (s₁ q) := hs₂ _
        rw [(heq_iff _ _).mpr h, hs₁]
      right_inv := fun q => by
        dsimp only
        have h : π₁ (s₁ (π₁ (s₂ q))) = π₁ (s₂ q) := hs₁ _
        rw [(heq_iff _ _).mp h, hs₂]
      map_rel_iff' := by
        intro a b
        change π₂ (s₁ a) ≤ π₂ (s₁ b) ↔ a ≤ b
        rw [← hle_iff (s₁ a) (s₁ b), hs₁ a, hs₁ b] }
  refine ⟨e, ?_, ?_⟩
  · intro x
    change π₂ (s₁ (π₁ x)) = π₂ x
    exact (heq_iff _ _).mp (hs₁ (π₁ x))
  · intro e' he'
    ext q
    obtain ⟨x, rfl⟩ := hsurj₁ q
    rw [he' x]
    change π₂ x = π₂ (s₁ (π₁ x))
    exact ((heq_iff _ _).mp (hs₁ (π₁ x))).symm

end TruthMines.Order.ScatteredLinearOrders
