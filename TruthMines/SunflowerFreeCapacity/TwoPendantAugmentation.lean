import TruthMines.SunflowerFreeCapacity.ChainTransferBound

/-!
# Factored Three-Coordinate Block Families and Radix-Bucketed Pure-Kernel Certificates

1. Proves `degkmGlue_right_pred_card`, computing filtered cardinalities of
   `degkmGlue 𝒜 a 𝒞 b` for any predicate on the right factor `{y : β // y ≠ b}`.
2. Formalizes three-coordinate factored block families `block3 C U V` on
   `Carrier28 = Fin 8 ⊕ Fin 10 ⊕ Fin 10` together with radix-bucketed `Nat` bitmask
   pure-kernel certificate checkers (`checkSingleNatValid` and `checkFactored28NatValid`)
   establishing `IsValidFamily` rapidly in the pure kernel without `native_decide`.
-/

set_option autoImplicit false

namespace TruthMines.SunflowerFreeCapacity

/-! ## Right-Factor Predicate Counting for DEGKM Opposite-Port Gluing -/

/-- Pullback of a subset of `α ⊕ γ` along `Sum.inr`. -/
def inrPull {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (S : Finset (α ⊕ γ)) : Finset γ :=
  Finset.univ.filter (fun y => Sum.inr y ∈ S)

@[simp]
lemma mem_inrPull {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (S : Finset (α ⊕ γ)) (y : γ) :
    y ∈ inrPull S ↔ Sum.inr y ∈ S := by
  simp [inrPull]

lemma inrPull_sumLift {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (A : Finset α) (B : Finset γ) :
    inrPull (sumLift A B) = B := by
  ext y
  simp [inrPull, inr_mem_sumLift]

lemma prodSum_filter_inrPull_card
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (ℱ : Finset (Finset α)) (𝒢 : Finset (Finset γ))
    (Q : Finset γ → Prop) [DecidablePred Q] :
    ((prodSum ℱ 𝒢).filter (fun S => Q (inrPull S))).card =
      ℱ.card * (𝒢.filter Q).card := by
  have hEq : (prodSum ℱ 𝒢).filter (fun S => Q (inrPull S)) =
      prodSum ℱ (𝒢.filter Q) := by
    ext S
    simp only [Finset.mem_filter, mem_prodSum]
    constructor
    · rintro ⟨⟨A, hA, B, hB, rfl⟩, hQ⟩
      rw [inrPull_sumLift] at hQ
      exact ⟨A, hA, B, ⟨hB, hQ⟩, rfl⟩
    · rintro ⟨A, hA, B, ⟨hB, hQ⟩, rfl⟩
      refine ⟨⟨A, hA, B, hB, rfl⟩, ?_⟩
      rwa [inrPull_sumLift]
  rw [hEq, prodSum_card]

lemma port0_filter_pred_card
    {β : Type*} [Fintype β] [DecidableEq β]
    (𝒞 : Finset (Finset β)) (b : β)
    (Q : Finset {y : β // y ≠ b} → Prop) [DecidablePred Q] :
    ((port0 𝒞 b).filter Q).card =
      (𝒞.filter (fun B => b ∉ B ∧ Q (restrictNe b B))).card := by
  have hEq : (port0 𝒞 b).filter Q =
      (𝒞.filter (fun B => b ∉ B ∧ Q (restrictNe b B))).image (restrictNe b) := by
    ext B'
    simp only [port0, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨B, ⟨hB, hb⟩, rfl⟩, hQ⟩
      exact ⟨B, ⟨hB, hb, hQ⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hb, hQ⟩, rfl⟩
      exact ⟨⟨B, ⟨hB, hb⟩, rfl⟩, hQ⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro B₁ hB₁ B₂ hB₂ hEq'
  have hb₁ : b ∉ B₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).2.1
  have hb₂ : b ∉ B₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).2.1
  exact restrictNe_inj_of_iff ⟨fun h => absurd h hb₁, fun h => absurd h hb₂⟩ hEq'

lemma port1_filter_pred_card
    {β : Type*} [Fintype β] [DecidableEq β]
    (𝒞 : Finset (Finset β)) (b : β)
    (Q : Finset {y : β // y ≠ b} → Prop) [DecidablePred Q] :
    ((port1 𝒞 b).filter Q).card =
      (𝒞.filter (fun B => b ∈ B ∧ Q (restrictNe b B))).card := by
  have hEq : (port1 𝒞 b).filter Q =
      (𝒞.filter (fun B => b ∈ B ∧ Q (restrictNe b B))).image (restrictNe b) := by
    ext B'
    simp only [port1, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨B, ⟨hB, hb⟩, rfl⟩, hQ⟩
      exact ⟨B, ⟨hB, hb, hQ⟩, rfl⟩
    · rintro ⟨B, ⟨hB, hb, hQ⟩, rfl⟩
      exact ⟨⟨B, ⟨hB, hb⟩, rfl⟩, hQ⟩
  rw [hEq]
  apply Finset.card_image_of_injOn
  intro B₁ hB₁ B₂ hB₂ hEq'
  have hb₁ : b ∈ B₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).2.1
  have hb₂ : b ∈ B₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).2.1
  exact restrictNe_inj_of_iff ⟨fun _ => hb₂, fun _ => hb₁⟩ hEq'

theorem degkmGlue_right_pred_card
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {𝒜 : Finset (Finset α)} (a : α) (𝒞 : Finset (Finset β)) (b : β)
    (Q : Finset {y : β // y ≠ b} → Prop) [DecidablePred Q]
    (hSp : IsSperner 𝒜) :
    ((degkmGlue 𝒜 a 𝒞 b).filter (fun S => Q (inrPull S))).card =
      (𝒜.filter (fun A => a ∈ A)).card *
        (𝒞.filter (fun B => b ∉ B ∧ Q (restrictNe b B))).card +
      (𝒜.filter (fun A => a ∉ A)).card *
        (𝒞.filter (fun B => b ∈ B ∧ Q (restrictNe b B))).card := by
  unfold degkmGlue
  rw [Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (degkmGlue_disjoint a 𝒞 b hSp)),
    prodSum_filter_inrPull_card, prodSum_filter_inrPull_card,
    port1_card, port0_card, port0_filter_pred_card, port1_filter_pred_card]

/-! ## Three-Coordinate Factored Blocks on `Fin 8 ⊕ Fin 10 ⊕ Fin 10` -/

abbrev Carrier28 : Type := Fin 8 ⊕ Fin 10 ⊕ Fin 10

def lift3 (c : Finset (Fin 8)) (u v : Finset (Fin 10)) : Finset Carrier28 :=
  c.map Function.Embedding.inl ∪
    (u.map Function.Embedding.inl ∪ v.map Function.Embedding.inr).map Function.Embedding.inr

@[simp] lemma inl_mem_lift3 (c : Finset (Fin 8)) (u v : Finset (Fin 10)) (x : Fin 8) :
    Sum.inl x ∈ lift3 c u v ↔ x ∈ c := by
  simp [lift3]

@[simp] lemma inrl_mem_lift3 (c : Finset (Fin 8)) (u v : Finset (Fin 10)) (y : Fin 10) :
    Sum.inr (Sum.inl y) ∈ lift3 c u v ↔ y ∈ u := by
  simp [lift3]

@[simp] lemma inrr_mem_lift3 (c : Finset (Fin 8)) (u v : Finset (Fin 10)) (z : Fin 10) :
    Sum.inr (Sum.inr z) ∈ lift3 c u v ↔ z ∈ v := by
  simp [lift3]

lemma lift3_inj {c₁ c₂ : Finset (Fin 8)} {u₁ u₂ v₁ v₂ : Finset (Fin 10)} :
    lift3 c₁ u₁ v₁ = lift3 c₂ u₂ v₂ ↔ c₁ = c₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext x
      have hx : Sum.inl x ∈ lift3 c₁ u₁ v₁ ↔ Sum.inl x ∈ lift3 c₂ u₂ v₂ := by rw [h]
      simpa using hx
    · ext y
      have hy : Sum.inr (Sum.inl y) ∈ lift3 c₁ u₁ v₁ ↔ Sum.inr (Sum.inl y) ∈ lift3 c₂ u₂ v₂ := by
        rw [h]
      simpa using hy
    · ext z
      have hz : Sum.inr (Sum.inr z) ∈ lift3 c₁ u₁ v₁ ↔ Sum.inr (Sum.inr z) ∈ lift3 c₂ u₂ v₂ := by
        rw [h]
      simpa using hz
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

lemma lift3_subset {c₁ c₂ : Finset (Fin 8)} {u₁ u₂ v₁ v₂ : Finset (Fin 10)} :
    lift3 c₁ u₁ v₁ ⊆ lift3 c₂ u₂ v₂ ↔ c₁ ⊆ c₂ ∧ u₁ ⊆ u₂ ∧ v₁ ⊆ v₂ := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun z hz => ?_⟩
    · exact (inl_mem_lift3 _ _ _ _).mp (h ((inl_mem_lift3 _ _ _ _).mpr hx))
    · exact (inrl_mem_lift3 _ _ _ _).mp (h ((inrl_mem_lift3 _ _ _ _).mpr hy))
    · exact (inrr_mem_lift3 _ _ _ _).mp (h ((inrr_mem_lift3 _ _ _ _).mpr hz))
  · rintro ⟨hc, hu, hv⟩ w hw
    rcases w with x | (y | z)
    · exact (inl_mem_lift3 _ _ _ _).mpr (hc ((inl_mem_lift3 _ _ _ _).mp hw))
    · exact (inrl_mem_lift3 _ _ _ _).mpr (hu ((inrl_mem_lift3 _ _ _ _).mp hw))
    · exact (inrr_mem_lift3 _ _ _ _).mpr (hv ((inrr_mem_lift3 _ _ _ _).mp hw))

lemma lift3_inter (c₁ c₂ : Finset (Fin 8)) (u₁ u₂ v₁ v₂ : Finset (Fin 10)) :
    lift3 c₁ u₁ v₁ ∩ lift3 c₂ u₂ v₂ = lift3 (c₁ ∩ c₂) (u₁ ∩ u₂) (v₁ ∩ v₂) := by
  ext w
  rcases w with x | (y | z) <;> simp

def corePull (S : Finset Carrier28) : Finset (Fin 8) :=
  Finset.univ.filter (fun x => Sum.inl x ∈ S)

@[simp]
lemma mem_corePull (S : Finset Carrier28) (x : Fin 8) :
    x ∈ corePull S ↔ Sum.inl x ∈ S := by
  simp [corePull]

lemma corePull_lift3 (c : Finset (Fin 8)) (u v : Finset (Fin 10)) :
    corePull (lift3 c u v) = c := by
  ext x
  simp [corePull]

def block3 (C : Finset (Finset (Fin 8))) (U V : Finset (Finset (Fin 10))) :
    Finset (Finset Carrier28) :=
  (C ×ˢ (U ×ˢ V)).image (fun p => lift3 p.1 p.2.1 p.2.2)

lemma mem_block3 {C : Finset (Finset (Fin 8))} {U V : Finset (Finset (Fin 10))}
    {S : Finset Carrier28} :
    S ∈ block3 C U V ↔ ∃ c ∈ C, ∃ u ∈ U, ∃ v ∈ V, lift3 c u v = S := by
  simp only [block3, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨c, u, v, ⟨hc, hu, hv⟩, rfl⟩
    exact ⟨c, hc, u, hu, v, hv, rfl⟩
  · rintro ⟨c, hc, u, hu, v, hv, rfl⟩
    exact ⟨c, u, v, ⟨hc, hu, hv⟩, rfl⟩

lemma block3_card (C : Finset (Finset (Fin 8))) (U V : Finset (Finset (Fin 10))) :
    (block3 C U V).card = C.card * (U.card * V.card) := by
  unfold block3
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_product]
  · rintro ⟨c₁, u₁, v₁⟩ ⟨c₂, u₂, v₂⟩ h
    rcases lift3_inj.mp h with ⟨rfl, rfl, rfl⟩
    rfl

lemma block3_filter_core_card
    (C : Finset (Finset (Fin 8))) (U V : Finset (Finset (Fin 10)))
    (P : Finset (Fin 8) → Prop) [DecidablePred P] :
    ((block3 C U V).filter (fun S => P (corePull S))).card =
      (C.filter P).card * (U.card * V.card) := by
  have hEq : (block3 C U V).filter (fun S => P (corePull S)) =
      block3 (C.filter P) U V := by
    ext S
    simp only [Finset.mem_filter, mem_block3]
    constructor
    · rintro ⟨⟨c, hc, u, hu, v, hv, rfl⟩, hP⟩
      rw [corePull_lift3] at hP
      exact ⟨c, ⟨hc, hP⟩, u, hu, v, hv, rfl⟩
    · rintro ⟨c, ⟨hc', hP⟩, u, hu, v, hv, rfl⟩
      refine ⟨⟨c, hc', u, hu, v, hv, rfl⟩, ?_⟩
      rwa [corePull_lift3]
  rw [hEq, block3_card]

lemma block3_disjoint
    {C₁ C₂ : Finset (Finset (Fin 8))} {U₁ U₂ V₁ V₂ : Finset (Finset (Fin 10))}
    (h : Disjoint C₁ C₂ ∨ Disjoint U₁ U₂ ∨ Disjoint V₁ V₂) :
    Disjoint (block3 C₁ U₁ V₁) (block3 C₂ U₂ V₂) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  rcases mem_block3.mp h1 with ⟨c₁, hc₁, u₁, hu₁, v₁, hv₁, rfl⟩
  rcases mem_block3.mp h2 with ⟨c₂, hc₂, u₂, hu₂, v₂, hv₂, hEq⟩
  rcases lift3_inj.mp hEq with ⟨rfl, rfl, rfl⟩
  rcases h with hC | hU | hV
  · exact Finset.disjoint_left.mp hC hc₁ hc₂
  · exact Finset.disjoint_left.mp hU hu₁ hu₂
  · exact Finset.disjoint_left.mp hV hv₁ hv₂

/-! ## Unboxed `Nat` Bitmask Bridge -/

def natSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.1)

@[simp]
lemma mem_natSet (n m : ℕ) (i : Fin n) :
    i ∈ natSet n m ↔ m.testBit i.1 = true := by
  simp [natSet]

private lemma nat_and_comm (x y : ℕ) : x &&& y = y &&& x :=
  Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_and, Bool.and_comm]

private lemma nat_and_self (x : ℕ) : x &&& x = x :=
  Nat.eq_of_testBit_eq fun i => by simp

private lemma nat_and_le_left (x y : ℕ) : x &&& y ≤ x := Nat.and_le_left

lemma natSet_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    natSet n x = natSet n y ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n
    · have hm : (⟨k, hk⟩ : Fin n) ∈ natSet n x ↔ (⟨k, hk⟩ : Fin n) ∈ natSet n y := by rw [h]
      simp only [mem_natSet] at hm
      cases h1 : x.testBit k <;> cases h2 : y.testBit k <;> simp_all
    · have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]
  · rintro rfl; rfl

lemma natSet_and (n x y : ℕ) :
    natSet n (x &&& y) = natSet n x ∩ natSet n y := by
  ext i
  simp

lemma natSet_sub {n x y : ℕ} (hx : x < 2 ^ n) :
    natSet n x ⊆ natSet n y ↔ (x &&& y) = x := by
  rw [← Finset.inter_eq_left, ← natSet_and]
  exact ⟨fun h => (natSet_inj (lt_of_le_of_lt (nat_and_le_left x y) hx) hx).mp h,
    fun h => by rw [h]⟩

def natListToFamily (n : ℕ) (L : List ℕ) : Finset (Finset (Fin n)) :=
  (L.map (natSet n)).toFinset

lemma mem_natListToFamily {n : ℕ} {L : List ℕ} {A : Finset (Fin n)} :
    A ∈ natListToFamily n L ↔ ∃ m ∈ L, natSet n m = A := by
  simp [natListToFamily]

def natStrictlySortedLt (bound : ℕ) : List ℕ → Bool
  | [] => true
  | [x] => Nat.ble (x + 1) bound
  | x :: y :: ys => Nat.ble (x + 1) y && natStrictlySortedLt bound (y :: ys)

lemma natStrictlySortedLt_all_lt {bound : ℕ} (L : List ℕ) :
    natStrictlySortedLt bound L = true → ∀ x ∈ L, x < bound := by
  induction L with
  | nil => intro _ _ hx; cases hx
  | cons a tl ih =>
    cases tl with
    | nil =>
      intro h x hx
      simp only [natStrictlySortedLt, Nat.ble_eq] at h
      rcases List.mem_singleton.mp hx with rfl
      omega
    | cons b ys =>
      intro h x hx
      simp only [natStrictlySortedLt, Bool.and_eq_true, Nat.ble_eq] at h
      have hb := ih h.2 b List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact ih h.2 x htail

lemma natStrictlySortedLt_pairwise {bound : ℕ} (L : List ℕ) :
    natStrictlySortedLt bound L = true → List.Pairwise (· < ·) L := by
  induction L with
  | nil => intro _; exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b ys =>
      intro h
      simp only [natStrictlySortedLt, Bool.and_eq_true, Nat.ble_eq] at h
      have hp := ih h.2
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · omega
      · have := hp.1 z hzy; omega

lemma natListToFamily_card {n : ℕ} {L : List ℕ}
    (hs : natStrictlySortedLt (2 ^ n) L = true) :
    (natListToFamily n L).card = L.length := by
  unfold natListToFamily
  have hlt := natStrictlySortedLt_all_lt L hs
  have hp := natStrictlySortedLt_pairwise L hs
  have hnd : (L.map (natSet n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (hp.imp (fun h hEq => by omega))]
    intro x hx y hy hEq
    exact (natSet_inj (hlt x hx) (hlt y hy)).mp hEq
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

def natEqInter (x y z : ℕ) : Prop :=
  (x &&& y) = (x &&& z) ∧ (x &&& z) = (y &&& z)

lemma natEqInter_symm12 {x y z : ℕ} (h : natEqInter x y z) : natEqInter y x z := by
  rcases h with ⟨h1, h2⟩
  exact ⟨by rw [nat_and_comm y x, h1, h2], h2.symm⟩

lemma natEqInter_symm23 {x y z : ℕ} (h : natEqInter x y z) : natEqInter x z y := by
  rcases h with ⟨h1, h2⟩
  exact ⟨h1.symm, by rw [h1, h2, nat_and_comm y z]⟩

/-! ## Radix-Bucketed Unordered Triple Runner -/

def leafBucketLoop3 {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x y : α) : List α → Bool
  | [] => true
  | z :: zs =>
    let mx := maskOf x; let my := maskOf y; let mz := maskOf z
    let xy := mx &&& my
    ((!((xy == (mx &&& mz)) && (xy == (my &&& mz)))) || onHit x y z) &&
      leafBucketLoop3 maskOf onHit x y zs

def leafBucketLoop2 {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x : α) : List α → Bool
  | [] => true
  | [_] => true
  | y :: ys =>
    leafBucketLoop3 maskOf onHit x y ys && leafBucketLoop2 maskOf onHit x ys

def radixBucket {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x : α) : ℕ → List α → Bool
  | 0, ys => leafBucketLoop2 maskOf onHit x ys
  | _ + 1, [] => true
  | _ + 1, [_] => true
  | b + 1, ys =>
    match (maskOf x).testBit b with
    | false => radixBucket maskOf onHit x b ys
    | true =>
      radixBucket maskOf onHit x b (ys.filter (fun y => !((maskOf y).testBit b))) &&
      radixBucket maskOf onHit x b (ys.filter (fun y => (maskOf y).testBit b))

private lemma leafBucketLoop3_sound {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x y : α) (zs : List α) :
    leafBucketLoop3 maskOf onHit x y zs = true →
    ∀ z ∈ zs, natEqInter (maskOf x) (maskOf y) (maskOf z) → onHit x y z = true := by
  induction zs with
  | nil => intro _ _ hz; cases hz
  | cons z zs ih =>
    intro h w hw heq
    simp only [leafBucketLoop3, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hw with rfl | htail
    · rcases heq with ⟨h1, h2⟩
      have h12 : (maskOf x &&& maskOf y) = (maskOf y &&& maskOf w) := h1.trans h2
      have hb1 : ((maskOf x &&& maskOf y) == (maskOf x &&& maskOf w)) = true := beq_iff_eq.mpr h1
      have hb2 : ((maskOf x &&& maskOf y) == (maskOf y &&& maskOf w)) = true := beq_iff_eq.mpr h12
      rw [hb1, hb2] at h
      simpa using h.1
    · exact ih h.2 w htail heq

private lemma leafBucketLoop2_sound {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x : α) (ys : List α) :
    List.Pairwise (fun u v => maskOf u < maskOf v) ys →
    leafBucketLoop2 maskOf onHit x ys = true →
    ∀ y ∈ ys, ∀ z ∈ ys, maskOf y < maskOf z →
      natEqInter (maskOf x) (maskOf y) (maskOf z) → onHit x y z = true := by
  induction ys with
  | nil => intro _ _ _ hy; cases hy
  | cons y tl ih =>
    cases tl with
    | nil =>
      intro _ _ u hu v hv huv
      rcases List.mem_singleton.mp hu with rfl
      rcases List.mem_singleton.mp hv with rfl
      omega
    | cons y2 ys' =>
      intro hp h u hu v hv huv heq
      simp only [leafBucketLoop2, Bool.and_eq_true] at h
      rw [List.pairwise_cons] at hp
      rcases List.mem_cons.mp hu with rfl | hutl
      · rcases List.mem_cons.mp hv with rfl | hvtl
        · omega
        · exact leafBucketLoop3_sound maskOf onHit x u (y2 :: ys') h.1 v hvtl heq
      · rcases List.mem_cons.mp hv with rfl | hvtl
        · have := hp.1 u hutl; omega
        · exact ih hp.2 h.2 u hutl v hvtl huv heq

private lemma radixBucket_sound {α : Type} (maskOf : α → ℕ) (onHit : α → α → α → Bool)
    (x : α) (k : ℕ) :
    ∀ (ys : List α),
      List.Pairwise (fun u v => maskOf u < maskOf v) ys →
      radixBucket maskOf onHit x k ys = true →
      ∀ y ∈ ys, ∀ z ∈ ys, maskOf y < maskOf z →
        natEqInter (maskOf x) (maskOf y) (maskOf z) → onHit x y z = true := by
  induction k with
  | zero =>
    intro ys hp h
    exact leafBucketLoop2_sound maskOf onHit x ys hp h
  | succ b ih =>
    intro ys hp h y hy z hz hyz heq
    cases ys with
    | nil => cases hy
    | cons w1 tl =>
      cases tl with
      | nil =>
        rcases List.mem_singleton.mp hy with rfl
        rcases List.mem_singleton.mp hz with rfl
        omega
      | cons w2 rest =>
        simp only [radixBucket] at h
        cases hxb : (maskOf x).testBit b
        · rw [hxb] at h
          exact ih _ hp h y hy z hz hyz heq
        · rw [hxb] at h
          rcases Bool.and_eq_true_iff.mp h with ⟨h0, h1_br⟩
          have hbit_eq : (maskOf y).testBit b = (maskOf z).testBit b := by
            have h1 := congrArg (fun m => m.testBit b) heq.1
            simp only [Nat.testBit_and, hxb, Bool.true_and] at h1
            exact h1
          cases hyb : (maskOf y).testBit b
          · have hzb : (maskOf z).testBit b = false := hbit_eq.symm.trans hyb
            exact ih (List.filter (fun w => !((maskOf w).testBit b)) (w1 :: w2 :: rest))
              (hp.filter _) h0 y
              (List.mem_filter.mpr ⟨hy, by rw [hyb]; rfl⟩) z
              (List.mem_filter.mpr ⟨hz, by rw [hzb]; rfl⟩) hyz heq
          · have hzb : (maskOf z).testBit b = true := hbit_eq.symm.trans hyb
            exact ih (List.filter (fun w => (maskOf w).testBit b) (w1 :: w2 :: rest))
              (hp.filter _) h1_br y
              (List.mem_filter.mpr ⟨hy, hyb⟩) z
              (List.mem_filter.mpr ⟨hz, hzb⟩) hyz heq

/-! ## Single-Pool `Nat` Checker (Used for `F10`) -/

def checkSingleNoSub (x : ℕ) : List ℕ → Bool
  | [] => true
  | y :: ys =>
    let xy := x &&& y
    (xy != x) && (xy != y) && checkSingleNoSub x ys

def checkSingleNatAux (bits : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    checkSingleNoSub x xs &&
    radixBucket id (fun _ _ _ => false) x bits xs &&
    checkSingleNatAux bits xs

def checkSingleNatValid (n : ℕ) (L : List ℕ) : Bool :=
  natStrictlySortedLt (2 ^ n) L && checkSingleNatAux n L

private lemma checkSingleNoSub_sound (x : ℕ) (ys : List ℕ) :
    checkSingleNoSub x ys = true → ∀ y ∈ ys, (x &&& y) ≠ x ∧ (x &&& y) ≠ y := by
  induction ys with
  | nil => intro _ _ hy; cases hy
  | cons y ys ih =>
    intro h w hw
    simp only [checkSingleNoSub, Bool.and_eq_true, bne_iff_ne] at h
    rcases List.mem_cons.mp hw with rfl | htail
    · exact h.1
    · exact ih h.2 w htail

private lemma checkSingleNatAux_sound (bits : ℕ) (M : List ℕ) :
    List.Pairwise (· < ·) M →
    checkSingleNatAux bits M = true →
    (∀ a ∈ M, ∀ b ∈ M, a < b → (a &&& b) ≠ a ∧ (a &&& b) ≠ b) ∧
    (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a < b → b < c → ¬ natEqInter a b c) := by
  induction M with
  | nil =>
    intro _ _
    refine ⟨?_, ?_⟩
    · intro _ ha; cases ha
    · intro _ ha; cases ha
  | cons x xs ih =>
    intro hp hx
    simp only [checkSingleNatAux, Bool.and_eq_true] at hx
    rw [List.pairwise_cons] at hp
    rcases hx with ⟨⟨hns, hrad⟩, htl⟩
    rcases ih hp.2 htl with ⟨ih2, ih3⟩
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl | hax
      · rcases List.mem_cons.mp hb with rfl | hbx
        · omega
        · exact checkSingleNoSub_sound a xs hns b hbx
      · rcases List.mem_cons.mp hb with rfl | hbx
        · have := hp.1 a hax; omega
        · exact ih2 a hax b hbx hab
    · intro a ha b hb c hc hab hbc heq
      rcases List.mem_cons.mp ha with rfl | hax
      · rcases List.mem_cons.mp hb with rfl | hbx
        · omega
        · rcases List.mem_cons.mp hc with rfl | hcx
          · omega
          · have hf := radixBucket_sound id (fun _ _ _ => false) a bits xs hp.2 hrad b hbx c hcx hbc heq
            cases hf
      · have hxb : b ∈ xs := by
          rcases List.mem_cons.mp hb with rfl | hbx
          · have := hp.1 a hax; omega
          · exact hbx
        have hxc : c ∈ xs := by
          rcases List.mem_cons.mp hc with rfl | hcx
          · have := hp.1 a hax; omega
          · exact hcx
        exact ih3 a hax b hxb c hxc hab hbc heq

theorem checkSingleNatValid_sound {n : ℕ} {L : List ℕ}
    (hok : checkSingleNatValid n L = true) :
    IsValidFamily (natListToFamily n L) := by
  unfold checkSingleNatValid at hok
  rcases Bool.and_eq_true_iff.mp hok with ⟨hsort, haux⟩
  have hlt := natStrictlySortedLt_all_lt L hsort
  rcases checkSingleNatAux_sound n L (natStrictlySortedLt_pairwise L hsort) haux with ⟨hNoSub, hNoSF⟩
  refine ⟨?_, ?_⟩
  · intro A hA B hB hsub
    rcases mem_natListToFamily.mp hA with ⟨x, hx, rfl⟩
    rcases mem_natListToFamily.mp hB with ⟨y, hy, rfl⟩
    have hxy : (x &&& y) = x := (natSet_sub (hlt x hx)).mp hsub
    rcases lt_trichotomy x y with h1 | rfl | h2
    · exact False.elim ((hNoSub x hx y hy h1).1 hxy)
    · rfl
    · have hyx : (y &&& x) = x := by rw [nat_and_comm]; exact hxy
      exact False.elim ((hNoSub y hy x hx h2).2 hyx)
  · intro A hA B hB C hC ⟨hab, hac, hbc, hi1, hi2⟩
    rcases mem_natListToFamily.mp hA with ⟨x, hx, rfl⟩
    rcases mem_natListToFamily.mp hB with ⟨y, hy, rfl⟩
    rcases mem_natListToFamily.mp hC with ⟨z, hz, rfl⟩
    have hxy_ne : x ≠ y := fun h => hab (by rw [h])
    have hxz_ne : x ≠ z := fun h => hac (by rw [h])
    have hyz_ne : y ≠ z := fun h => hbc (by rw [h])
    rw [← natSet_and, ← natSet_and] at hi1 hi2
    have hw1 : (x &&& y) = (x &&& z) :=
      (natSet_inj (lt_of_le_of_lt (nat_and_le_left x y) (hlt x hx))
        (lt_of_le_of_lt (nat_and_le_left x z) (hlt x hx))).mp hi1
    have hw2 : (x &&& z) = (y &&& z) :=
      (natSet_inj (lt_of_le_of_lt (nat_and_le_left x z) (hlt x hx))
        (lt_of_le_of_lt (nat_and_le_left y z) (hlt y hy))).mp hi2
    have heq : natEqInter x y z := ⟨hw1, hw2⟩
    rcases lt_trichotomy x y with c_xy | rfl | c_yx
    · rcases lt_trichotomy y z with c_yz | rfl | c_zy
      · exact hNoSF x hx y hy z hz c_xy c_yz heq
      · exact hyz_ne rfl
      · rcases lt_trichotomy x z with c_xz | rfl | c_zx
        · exact hNoSF x hx z hz y hy c_xz c_zy (natEqInter_symm23 heq)
        · exact hxz_ne rfl
        · exact hNoSF z hz x hx y hy c_zx c_xy (natEqInter_symm12 (natEqInter_symm23 heq))
    · exact hxy_ne rfl
    · rcases lt_trichotomy x z with c_xz | rfl | c_zx
      · exact hNoSF y hy x hx z hz c_yx c_xz (natEqInter_symm12 heq)
      · exact hxz_ne rfl
      · rcases lt_trichotomy y z with c_yz | rfl | c_zy
        · exact hNoSF y hy z hz x hx c_yz c_zx (natEqInter_symm23 (natEqInter_symm12 heq))
        · exact hyz_ne rfl
        · exact hNoSF z hz y hy x hx c_zy c_yx
            (natEqInter_symm12 (natEqInter_symm23 (natEqInter_symm12 heq)))

/-! ## Tagged-Pool Radix-Bucketed Factored 28-Point Certificate Checker -/

def natListContains (L : List ℕ) (x : ℕ) : Bool :=
  L.any (fun y => Nat.beq x y)

lemma natListContains_iff {L : List ℕ} {x : ℕ} :
    natListContains L x = true ↔ x ∈ L := by
  simp only [natListContains, List.any_eq_true, Nat.beq_eq]
  exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

def natHasEq (L₁ L₂ : List ℕ) : Bool :=
  L₁.any fun x => natListContains L₂ x

def natHasStrictSub (L₁ L₂ : List ℕ) : Bool :=
  L₁.any fun x => L₂.any fun y => (x != y) && ((x &&& y) == x)

lemma natHasEq_true {L₁ L₂ : List ℕ} {x : ℕ} (hx1 : x ∈ L₁) (hx2 : x ∈ L₂) :
    natHasEq L₁ L₂ = true :=
  List.any_eq_true.mpr ⟨x, hx1, natListContains_iff.mpr hx2⟩

lemma natHasStrictSub_true {n : ℕ} {L₁ L₂ : List ℕ} {x y : ℕ}
    (hx_lt : x < 2 ^ n) (hx : x ∈ L₁) (hy : y ∈ L₂) (hne : x ≠ y)
    (hsub : natSet n x ⊆ natSet n y) :
    natHasStrictSub L₁ L₂ = true := by
  apply List.any_eq_true.mpr
  refine ⟨x, hx, List.any_eq_true.mpr ⟨y, hy, ?_⟩⟩
  have hand : (x &&& y) = x := (natSet_sub hx_lt).mp hsub
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hne, beq_iff_eq.mpr hand⟩

def natLow4Mask (L₁ L₂ L₃ : List ℕ) : UInt8 :=
  let b0 : UInt8 := if L₁.any (fun x => natListContains L₂ x && natListContains L₃ x) then 1 else 0
  let b1 : UInt8 :=
    if L₁.any (fun x => natListContains L₂ x &&
      L₃.any (fun z => (x != z) && ((x &&& z) == x))) then 2 else 0
  let b2 : UInt8 :=
    if L₁.any (fun x => natListContains L₃ x &&
      L₂.any (fun y => (x != y) && ((x &&& y) == x))) then 4 else 0
  let b3 : UInt8 :=
    if L₂.any (fun y => natListContains L₃ y &&
      L₁.any (fun x => (x != y) && ((y &&& x) == y))) then 8 else 0
  b0 ||| b1 ||| b2 ||| b3

def taggedPermHit {t : ℕ} (dddTab : Fin t → Fin t → Fin t → Bool)
    (px py pz : ℕ × ℕ) : Bool :=
  let Lx := (List.finRange t).filter (fun a => px.2.testBit a.1)
  let Ly := (List.finRange t).filter (fun a => py.2.testBit a.1)
  let Lz := (List.finRange t).filter (fun a => pz.2.testBit a.1)
  (Lx.all fun a₁ => Ly.all fun a₂ => Lz.all fun a₃ => dddTab a₁ a₂ a₃) &&
  (Lx.all fun a₁ => Lz.all fun a₂ => Ly.all fun a₃ => dddTab a₁ a₂ a₃) &&
  (Ly.all fun a₁ => Lx.all fun a₂ => Lz.all fun a₃ => dddTab a₁ a₂ a₃) &&
  (Ly.all fun a₁ => Lz.all fun a₂ => Lx.all fun a₃ => dddTab a₁ a₂ a₃) &&
  (Lz.all fun a₁ => Lx.all fun a₂ => Ly.all fun a₃ => dddTab a₁ a₂ a₃) &&
  (Lz.all fun a₁ => Ly.all fun a₂ => Lx.all fun a₃ => dddTab a₁ a₂ a₃)

def taggedPoolRun {t : ℕ} (bits : ℕ) (dddTab : Fin t → Fin t → Fin t → Bool) :
    List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps =>
    radixBucket Prod.fst (taggedPermHit dddTab) p bits ps &&
      taggedPoolRun bits dddTab ps

def taggedSortedLt (bound : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [p] => Nat.ble (p.1 + 1) bound
  | p :: q :: rs => Nat.ble (p.1 + 1) q.1 && taggedSortedLt bound (q :: rs)

lemma taggedSortedLt_pairwise {bound : ℕ} (P : List (ℕ × ℕ)) :
    taggedSortedLt bound P = true → List.Pairwise (fun u v => u.1 < v.1) P := by
  induction P with
  | nil => intro _; exact List.Pairwise.nil
  | cons a tl ih =>
    cases tl with
    | nil => intro _; exact List.pairwise_singleton _ _
    | cons b ys =>
      intro h
      simp only [taggedSortedLt, Bool.and_eq_true, Nat.ble_eq] at h
      have hp := ih h.2
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · omega
      · have := hp.1 z hzy; omega

def checkTaggedPoolDDDCert {t : ℕ} (n : ℕ)
    (pool : List (ℕ × ℕ))
    (lists : Fin t → List ℕ)
    (dddTab : Fin t → Fin t → Fin t → Bool) : Bool :=
  taggedSortedLt (2 ^ n) pool &&
  ((List.finRange t).all fun a =>
    natStrictlySortedLt (2 ^ n) (lists a) &&
    (lists a).all fun m => pool.any fun p => Nat.beq p.1 m && p.2.testBit a.1) &&
  taggedPoolRun n dddTab pool

private lemma taggedPoolRun_sound {t : ℕ} (bits : ℕ)
    (dddTab : Fin t → Fin t → Fin t → Bool) (M : List (ℕ × ℕ)) :
    List.Pairwise (fun u v => u.1 < v.1) M →
    taggedPoolRun bits dddTab M = true →
    ∀ p₁ ∈ M, ∀ p₂ ∈ M, ∀ p₃ ∈ M,
      p₁.1 < p₂.1 → p₂.1 < p₃.1 →
      natEqInter p₁.1 p₂.1 p₃.1 → taggedPermHit dddTab p₁ p₂ p₃ = true := by
  induction M with
  | nil => intro _ _ _ h1; cases h1
  | cons x xs ih =>
    intro hp hx p₁ h1 p₂ h2 p₃ h3 hlt12 hlt23 heq
    simp only [taggedPoolRun, Bool.and_eq_true] at hx
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp h1 with h10 | h1x
    · subst h10
      rcases List.mem_cons.mp h2 with h20 | h2x
      · subst h20; omega
      · rcases List.mem_cons.mp h3 with h30 | h3x
        · subst h30; omega
        · exact radixBucket_sound Prod.fst (taggedPermHit dddTab) p₁ bits xs
            hp.2 hx.1 p₂ h2x p₃ h3x hlt23 heq
    · have h2x : p₂ ∈ xs := by
        rcases List.mem_cons.mp h2 with h20 | h2'
        · subst h20; have := hp.1 p₁ h1x; omega
        · exact h2'
      have h3x : p₃ ∈ xs := by
        rcases List.mem_cons.mp h3 with h30 | h3'
        · subst h30; have := hp.1 p₁ h1x; omega
        · exact h3'
      exact ih hp.2 hx.2 p₁ h1x p₂ h2x p₃ h3x hlt12 hlt23 heq

private lemma all3_filter_extract {t : ℕ} {dddTab : Fin t → Fin t → Fin t → Bool}
    {m1 m2 m3 : ℕ} {a₁ a₂ a₃ : Fin t}
    (hall : (((List.finRange t).filter (fun a => m1.testBit a.1)).all fun x₁ =>
             ((List.finRange t).filter (fun a => m2.testBit a.1)).all fun x₂ =>
             ((List.finRange t).filter (fun a => m3.testBit a.1)).all fun x₃ =>
               dddTab x₁ x₂ x₃) = true)
    (h1 : m1.testBit a₁.1 = true) (h2 : m2.testBit a₂.1 = true) (h3 : m3.testBit a₃.1 = true) :
    dddTab a₁ a₂ a₃ = true := by
  have s1 := (List.all_eq_true.mp hall) a₁ (List.mem_filter.mpr ⟨List.mem_finRange a₁, h1⟩)
  have s2 := (List.all_eq_true.mp s1) a₂ (List.mem_filter.mpr ⟨List.mem_finRange a₂, h2⟩)
  exact (List.all_eq_true.mp s2) a₃ (List.mem_filter.mpr ⟨List.mem_finRange a₃, h3⟩)

private lemma taggedPermHit_extract {t : ℕ} {dddTab : Fin t → Fin t → Fin t → Bool}
    {pu pv pw : ℕ × ℕ}
    (hp : taggedPermHit dddTab pu pv pw = true)
    (a₁ a₂ a₃ : Fin t) :
    (pu.2.testBit a₁.1 = true ∧ pv.2.testBit a₂.1 = true ∧ pw.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) ∧
    (pu.2.testBit a₁.1 = true ∧ pw.2.testBit a₂.1 = true ∧ pv.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) ∧
    (pv.2.testBit a₁.1 = true ∧ pu.2.testBit a₂.1 = true ∧ pw.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) ∧
    (pv.2.testBit a₁.1 = true ∧ pw.2.testBit a₂.1 = true ∧ pu.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) ∧
    (pw.2.testBit a₁.1 = true ∧ pu.2.testBit a₂.1 = true ∧ pv.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) ∧
    (pw.2.testBit a₁.1 = true ∧ pv.2.testBit a₂.1 = true ∧ pu.2.testBit a₃.1 = true →
      dddTab a₁ a₂ a₃ = true) := by
  unfold taggedPermHit at hp
  rcases Bool.and_eq_true_iff.mp hp with ⟨hp5, c6⟩
  rcases Bool.and_eq_true_iff.mp hp5 with ⟨hp4, c5⟩
  rcases Bool.and_eq_true_iff.mp hp4 with ⟨hp3, c4⟩
  rcases Bool.and_eq_true_iff.mp hp3 with ⟨c12, c3⟩
  rcases Bool.and_eq_true_iff.mp c12 with ⟨c1, c2⟩
  exact ⟨fun ⟨m1, m2, m3⟩ => all3_filter_extract c1 m1 m2 m3,
         fun ⟨m1, m2, m3⟩ => all3_filter_extract c2 m1 m2 m3,
         fun ⟨m1, m2, m3⟩ => all3_filter_extract c3 m1 m2 m3,
         fun ⟨m1, m2, m3⟩ => all3_filter_extract c4 m1 m2 m3,
         fun ⟨m1, m2, m3⟩ => all3_filter_extract c5 m1 m2 m3,
         fun ⟨m1, m2, m3⟩ => all3_filter_extract c6 m1 m2 m3⟩

lemma checkTaggedPoolDDDCert_lt {t : ℕ} {n : ℕ}
    {pool : List (ℕ × ℕ)} {lists : Fin t → List ℕ}
    {dddTab : Fin t → Fin t → Fin t → Bool}
    (hcert : checkTaggedPoolDDDCert n pool lists dddTab = true)
    (a : Fin t) {m : ℕ} (hm : m ∈ lists a) : m < 2 ^ n := by
  unfold checkTaggedPoolDDDCert at hcert
  simp only [Bool.and_eq_true] at hcert
  have ha := (List.all_eq_true.mp hcert.1.2) a (List.mem_finRange a)
  rcases Bool.and_eq_true_iff.mp ha with ⟨hsort, _⟩
  exact natStrictlySortedLt_all_lt (lists a) hsort m hm

lemma checkTaggedPoolDDDCert_sound {t : ℕ} {n : ℕ}
    {pool : List (ℕ × ℕ)} {lists : Fin t → List ℕ}
    {dddTab : Fin t → Fin t → Fin t → Bool}
    (hcert : checkTaggedPoolDDDCert n pool lists dddTab = true)
    {a₁ a₂ a₃ : Fin t} {x y z : ℕ}
    (hx : x ∈ lists a₁) (hy : y ∈ lists a₂) (hz : z ∈ lists a₃)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (heq : natEqInter x y z) :
    dddTab a₁ a₂ a₃ = true := by
  unfold checkTaggedPoolDDDCert at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨hsortP, hmem_all⟩, hrun⟩
  have hfind : ∀ (a : Fin t) {w : ℕ}, w ∈ lists a →
      ∃ p ∈ pool, p.1 = w ∧ p.2.testBit a.1 = true := by
    intro a w hw
    have ha := (List.all_eq_true.mp hmem_all) a (List.mem_finRange a)
    rcases Bool.and_eq_true_iff.mp ha with ⟨_, hall⟩
    have hp := (List.all_eq_true.mp hall) w hw
    rcases List.any_eq_true.mp hp with ⟨p, hpm, hp_and⟩
    rcases Bool.and_eq_true_iff.mp hp_and with ⟨hbeq, hbit⟩
    exact ⟨p, hpm, Nat.beq_eq.mp hbeq, hbit⟩
  rcases hfind a₁ hx with ⟨px, hpx, hpx1, htx⟩
  rcases hfind a₂ hy with ⟨py, hpy, hpy1, hty⟩
  rcases hfind a₃ hz with ⟨pz, hpz, hpz1, htz⟩
  subst hpx1; subst hpy1; subst hpz1
  have hord := taggedPoolRun_sound n dddTab pool (taggedSortedLt_pairwise pool hsortP) hrun
  rcases lt_trichotomy px.1 py.1 with c_xy | h0 | c_yx
  · rcases lt_trichotomy py.1 pz.1 with c_yz | h0 | c_zy
    · exact (taggedPermHit_extract (hord px hpx py hpy pz hpz c_xy c_yz heq) a₁ a₂ a₃).1
        ⟨htx, hty, htz⟩
    · exact False.elim (hyz h0)
    · rcases lt_trichotomy px.1 pz.1 with c_xz | h0 | c_zx
      · exact (taggedPermHit_extract
          (hord px hpx pz hpz py hpy c_xz c_zy (natEqInter_symm23 heq)) a₁ a₂ a₃).2.1
          ⟨htx, hty, htz⟩
      · exact False.elim (hxz h0)
      · exact (taggedPermHit_extract
          (hord pz hpz px hpx py hpy c_zx c_xy
            (natEqInter_symm12 (natEqInter_symm23 heq))) a₁ a₂ a₃).2.2.2.1
          ⟨htx, hty, htz⟩
  · exact False.elim (hxy h0)
  · rcases lt_trichotomy px.1 pz.1 with c_xz | h0 | c_zx
    · exact (taggedPermHit_extract
        (hord py hpy px hpx pz hpz c_yx c_xz (natEqInter_symm12 heq)) a₁ a₂ a₃).2.2.1
        ⟨htx, hty, htz⟩
    · exact False.elim (hxz h0)
    · rcases lt_trichotomy py.1 pz.1 with c_yz | h0 | c_zy
      · exact (taggedPermHit_extract
          (hord py hpy pz hpz px hpx c_yz c_zx
            (natEqInter_symm23 (natEqInter_symm12 heq))) a₁ a₂ a₃).2.2.2.2.1
          ⟨htx, hty, htz⟩
      · exact False.elim (hyz h0)
      · exact (taggedPermHit_extract
          (hord pz hpz py hpy px hpx c_zy c_yx
            (natEqInter_symm12 (natEqInter_symm23 (natEqInter_symm12 heq))))
          a₁ a₂ a₃).2.2.2.2.2 ⟨htx, hty, htz⟩

private lemma uint8_or_bit_true (a b c d e : Bool) (p : Fin 5)
    (h : match p.1 with
         | 0 => a = true
         | 1 => b = true
         | 2 => c = true
         | 3 => d = true
         | _ => e = true) :
    ((((if a then (1 : UInt8) else 0) |||
       (if b then 2 else 0) |||
       (if c then 4 else 0) |||
       (if d then 8 else 0)) |||
      (if e then 16 else 0)) &&& ((1 : UInt8) <<< p.1.toUInt8)) != 0 := by
  have hdec : ∀ (a' b' c' d' e' : Bool) (p' : Fin 5),
      (match p'.1 with
       | 0 => a'
       | 1 => b'
       | 2 => c'
       | 3 => d'
       | _ => e') = true →
      (((((if a' then (1 : UInt8) else 0) |||
          (if b' then 2 else 0) |||
          (if c' then 4 else 0) |||
          (if d' then 8 else 0)) |||
         (if e' then 16 else 0)) &&& ((1 : UInt8) <<< p'.1.toUInt8)) != 0) = true := by
    decide +kernel
  exact hdec a b c d e p (by
    rcases p with ⟨pv, hpv⟩
    match pv with
    | 0 => exact h
    | 1 => exact h
    | 2 => exact h
    | 3 => exact h
    | 4 => exact h)

lemma natPatternExists {t : ℕ} {n : ℕ}
    {pool : List (ℕ × ℕ)} {lists : Fin t → List ℕ}
    {dddTab : Fin t → Fin t → Fin t → Bool}
    (hcert : checkTaggedPoolDDDCert n pool lists dddTab = true)
    {a₁ a₂ a₃ : Fin t} {x y z : ℕ}
    (hx : x ∈ lists a₁) (hy : y ∈ lists a₂) (hz : z ∈ lists a₃)
    (heq : natEqInter x y z) :
    ∃ p : Fin 5,
      (((natLow4Mask (lists a₁) (lists a₂) (lists a₃) |||
          (if dddTab a₁ a₂ a₃ then 16 else 0)) &&&
        ((1 : UInt8) <<< p.1.toUInt8)) != 0) = true ∧
      ((p.1 = 0 ∨ p.1 = 1) ↔ x = y) ∧
      ((p.1 = 0 ∨ p.1 = 2) ↔ x = z) ∧
      ((p.1 = 0 ∨ p.1 = 3) ↔ y = z) := by
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      refine ⟨⟨0, by omega⟩, ?_, by simp, by simp, by simp⟩
      unfold natLow4Mask
      apply uint8_or_bit_true _ _ _ _ _ ⟨0, by omega⟩
      exact List.any_eq_true.mpr ⟨x, hx, Bool.and_eq_true_iff.mpr
        ⟨natListContains_iff.mpr hy, natListContains_iff.mpr hz⟩⟩
    · refine ⟨⟨1, by omega⟩, ?_, by simp, by simp [hxz], by simp [hxz]⟩
      unfold natLow4Mask
      apply uint8_or_bit_true _ _ _ _ _ ⟨1, by omega⟩
      have hsub : (x &&& z) = x := by
        have h1 := heq.1; rw [nat_and_self] at h1; exact h1.symm
      exact List.any_eq_true.mpr ⟨x, hx, Bool.and_eq_true_iff.mpr
        ⟨natListContains_iff.mpr hy,
         List.any_eq_true.mpr ⟨z, hz,
           Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hxz, beq_iff_eq.mpr hsub⟩⟩⟩⟩
  · by_cases hxz : x = z
    · subst hxz
      refine ⟨⟨2, by omega⟩, ?_, by simp [hxy], by simp, by simp [Ne.symm hxy]⟩
      unfold natLow4Mask
      apply uint8_or_bit_true _ _ _ _ _ ⟨2, by omega⟩
      have hsub : (x &&& y) = x := by
        have h1 := heq.1; rw [nat_and_self] at h1; exact h1
      exact List.any_eq_true.mpr ⟨x, hx, Bool.and_eq_true_iff.mpr
        ⟨natListContains_iff.mpr hz,
         List.any_eq_true.mpr ⟨y, hy,
           Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hxy, beq_iff_eq.mpr hsub⟩⟩⟩⟩
    · by_cases hyz : y = z
      · subst hyz
        refine ⟨⟨3, by omega⟩, ?_, by simp [hxy], by simp [hxy], by simp⟩
        unfold natLow4Mask
        apply uint8_or_bit_true _ _ _ _ _ ⟨3, by omega⟩
        have hsub : (y &&& x) = y := by
          have h2 := heq.2; rw [nat_and_self] at h2
          rw [nat_and_comm y x, h2]
        exact List.any_eq_true.mpr ⟨y, hy, Bool.and_eq_true_iff.mpr
          ⟨natListContains_iff.mpr hz,
           List.any_eq_true.mpr ⟨x, hx,
             Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr hxy, beq_iff_eq.mpr hsub⟩⟩⟩⟩
      · refine ⟨⟨4, by omega⟩, ?_, by simp [hxy], by simp [hxz], by simp [hyz]⟩
        unfold natLow4Mask
        apply uint8_or_bit_true _ _ _ _ _ ⟨4, by omega⟩
        exact checkTaggedPoolDDDCert_sound hcert hx hy hz hxy hxz hyz heq

def noValid3SFCombo (mC mU mV : UInt8) : Bool :=
  (List.finRange 5).all fun pC =>
    ((mC &&& ((1 : UInt8) <<< pC.1.toUInt8)) == 0) ||
    (List.finRange 5).all fun pU =>
      ((mU &&& ((1 : UInt8) <<< pU.1.toUInt8)) == 0) ||
      (List.finRange 5).all fun pV =>
        ((mV &&& ((1 : UInt8) <<< pV.1.toUInt8)) == 0) ||
        (((pC.1 == 0 || pC.1 == 1) && (pU.1 == 0 || pU.1 == 1) && (pV.1 == 0 || pV.1 == 1)) ||
         ((pC.1 == 0 || pC.1 == 2) && (pU.1 == 0 || pU.1 == 2) && (pV.1 == 0 || pV.1 == 2)) ||
         ((pC.1 == 0 || pC.1 == 3) && (pU.1 == 0 || pU.1 == 3) && (pV.1 == 0 || pV.1 == 3)))

def factoredNatFamily {tC tY B : ℕ}
    (cLists : Fin tC → List ℕ)
    (yLists : Fin tY → List ℕ)
    (blocks : Fin B → Fin tC × Fin tY × Fin tY) :
    Finset (Finset Carrier28) :=
  (Finset.univ : Finset (Fin B)).biUnion fun b =>
    block3
      (natListToFamily 8 (cLists (blocks b).1))
      (natListToFamily 10 (yLists (blocks b).2.1))
      (natListToFamily 10 (yLists (blocks b).2.2))

def checkFactored28NatValid {tC tY B : ℕ}
    (poolC : List (ℕ × ℕ)) (cLists : Fin tC → List ℕ)
    (lowC : Fin tC → Fin tC → Fin tC → UInt8)
    (dddC : Fin tC → Fin tC → Fin tC → Bool)
    (poolY : List (ℕ × ℕ)) (yLists : Fin tY → List ℕ)
    (lowY : Fin tY → Fin tY → Fin tY → UInt8)
    (dddY : Fin tY → Fin tY → Fin tY → Bool)
    (blocks : Fin B → Fin tC × Fin tY × Fin tY) : Bool :=
  checkTaggedPoolDDDCert 8 poolC cLists dddC &&
  checkTaggedPoolDDDCert 10 poolY yLists dddY &&
  ((List.finRange tC).all fun a₁ =>
    (List.finRange tC).all fun a₂ =>
      (List.finRange tC).all fun a₃ =>
        lowC a₁ a₂ a₃ == natLow4Mask (cLists a₁) (cLists a₂) (cLists a₃)) &&
  ((List.finRange tY).all fun a₁ =>
    (List.finRange tY).all fun a₂ =>
      (List.finRange tY).all fun a₃ =>
        lowY a₁ a₂ a₃ == natLow4Mask (yLists a₁) (yLists a₂) (yLists a₃)) &&
  ((List.finRange B).all fun b₁ =>
    (List.finRange B).all fun b₂ =>
      let c₁ := (blocks b₁).1; let u₁ := (blocks b₁).2.1; let v₁ := (blocks b₁).2.2
      let c₂ := (blocks b₂).1; let u₂ := (blocks b₂).2.1; let v₂ := (blocks b₂).2.2
      let eC := natHasEq (cLists c₁) (cLists c₂)
      let sC := natHasStrictSub (cLists c₁) (cLists c₂)
      let eU := natHasEq (yLists u₁) (yLists u₂)
      let sU := natHasStrictSub (yLists u₁) (yLists u₂)
      let eV := natHasEq (yLists v₁) (yLists v₂)
      let sV := natHasStrictSub (yLists v₁) (yLists v₂)
      (!((sC && (eU || sU) && (eV || sV)) ||
         ((eC || sC) && sU && (eV || sV)) ||
         ((eC || sC) && (eU || sU) && sV))) &&
      ((List.finRange B).all fun b₃ =>
        let c₃ := (blocks b₃).1; let u₃ := (blocks b₃).2.1; let v₃ := (blocks b₃).2.2
        let mC := lowC c₁ c₂ c₃ ||| (if dddC c₁ c₂ c₃ then 16 else 0)
        let mU := lowY u₁ u₂ u₃ ||| (if dddY u₁ u₂ u₃ then 16 else 0)
        let mV := lowY v₁ v₂ v₃ ||| (if dddY v₁ v₂ v₃ then 16 else 0)
        noValid3SFCombo mC mU mV))

theorem checkFactored28NatValid_sound {tC tY B : ℕ}
    {poolC : List (ℕ × ℕ)} {cLists : Fin tC → List ℕ}
    {lowC : Fin tC → Fin tC → Fin tC → UInt8}
    {dddC : Fin tC → Fin tC → Fin tC → Bool}
    {poolY : List (ℕ × ℕ)} {yLists : Fin tY → List ℕ}
    {lowY : Fin tY → Fin tY → Fin tY → UInt8}
    {dddY : Fin tY → Fin tY → Fin tY → Bool}
    {blocks : Fin B → Fin tC × Fin tY × Fin tY}
    (hok : checkFactored28NatValid poolC cLists lowC dddC poolY yLists lowY dddY blocks = true) :
    IsValidFamily (factoredNatFamily cLists yLists blocks) := by
  unfold checkFactored28NatValid at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hcertC, hcertY⟩, hlowC_all⟩, hlowY_all⟩, hblocks⟩
  have hlowC_eq : ∀ a₁ a₂ a₃ : Fin tC,
      lowC a₁ a₂ a₃ = natLow4Mask (cLists a₁) (cLists a₂) (cLists a₃) := by
    intro a₁ a₂ a₃
    have h1 := (List.all_eq_true.mp hlowC_all) a₁ (List.mem_finRange a₁)
    have h2 := (List.all_eq_true.mp h1) a₂ (List.mem_finRange a₂)
    exact beq_iff_eq.mp ((List.all_eq_true.mp h2) a₃ (List.mem_finRange a₃))
  have hlowY_eq : ∀ a₁ a₂ a₃ : Fin tY,
      lowY a₁ a₂ a₃ = natLow4Mask (yLists a₁) (yLists a₂) (yLists a₃) := by
    intro a₁ a₂ a₃
    have h1 := (List.all_eq_true.mp hlowY_all) a₁ (List.mem_finRange a₁)
    have h2 := (List.all_eq_true.mp h1) a₂ (List.mem_finRange a₂)
    exact beq_iff_eq.mp ((List.all_eq_true.mp h2) a₃ (List.mem_finRange a₃))
  refine ⟨?_, ?_⟩
  · intro S₁ hS₁ S₂ hS₂ hsub
    simp only [factoredNatFamily, Finset.mem_biUnion, Finset.mem_univ, true_and] at hS₁ hS₂
    rcases hS₁ with ⟨b₁, hb₁⟩
    rcases hS₂ with ⟨b₂, hb₂⟩
    rcases mem_block3.mp hb₁ with ⟨c₁', hc₁', u₁', hu₁', v₁', hv₁', rfl⟩
    rcases mem_block3.mp hb₂ with ⟨c₂', hc₂', u₂', hu₂', v₂', hv₂', rfl⟩
    rcases mem_natListToFamily.mp hc₁' with ⟨xc₁, hxc₁, rfl⟩
    rcases mem_natListToFamily.mp hu₁' with ⟨xu₁, hxu₁, rfl⟩
    rcases mem_natListToFamily.mp hv₁' with ⟨xv₁, hxv₁, rfl⟩
    rcases mem_natListToFamily.mp hc₂' with ⟨xc₂, hxc₂, rfl⟩
    rcases mem_natListToFamily.mp hu₂' with ⟨xu₂, hxu₂, rfl⟩
    rcases mem_natListToFamily.mp hv₂' with ⟨xv₂, hxv₂, rfl⟩
    rcases lift3_subset.mp hsub with ⟨hsubC, hsubU, hsubV⟩
    by_contra hne
    have hxc₁_lt := checkTaggedPoolDDDCert_lt hcertC (blocks b₁).1 hxc₁
    have hxu₁_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₁).2.1 hxu₁
    have hxv₁_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₁).2.2 hxv₁
    have hb1_ok := (List.all_eq_true.mp hblocks) b₁ (List.mem_finRange b₁)
    have hb2_ok := (List.all_eq_true.mp hb1_ok) b₂ (List.mem_finRange b₂)
    rcases Bool.and_eq_true_iff.mp hb2_ok with ⟨hsp_ok, _⟩
    have hC_rel : natHasEq (cLists (blocks b₁).1) (cLists (blocks b₂).1) = true ∨
        natHasStrictSub (cLists (blocks b₁).1) (cLists (blocks b₂).1) = true := by
      by_cases hEq : xc₁ = xc₂
      · subst hEq; exact Or.inl (natHasEq_true hxc₁ hxc₂)
      · exact Or.inr (natHasStrictSub_true hxc₁_lt hxc₁ hxc₂ hEq hsubC)
    have hU_rel : natHasEq (yLists (blocks b₁).2.1) (yLists (blocks b₂).2.1) = true ∨
        natHasStrictSub (yLists (blocks b₁).2.1) (yLists (blocks b₂).2.1) = true := by
      by_cases hEq : xu₁ = xu₂
      · subst hEq; exact Or.inl (natHasEq_true hxu₁ hxu₂)
      · exact Or.inr (natHasStrictSub_true hxu₁_lt hxu₁ hxu₂ hEq hsubU)
    have hV_rel : natHasEq (yLists (blocks b₁).2.2) (yLists (blocks b₂).2.2) = true ∨
        natHasStrictSub (yLists (blocks b₁).2.2) (yLists (blocks b₂).2.2) = true := by
      by_cases hEq : xv₁ = xv₂
      · subst hEq; exact Or.inl (natHasEq_true hxv₁ hxv₂)
      · exact Or.inr (natHasStrictSub_true hxv₁_lt hxv₁ hxv₂ hEq hsubV)
    have hStrict :
        natHasStrictSub (cLists (blocks b₁).1) (cLists (blocks b₂).1) = true ∨
        natHasStrictSub (yLists (blocks b₁).2.1) (yLists (blocks b₂).2.1) = true ∨
        natHasStrictSub (yLists (blocks b₁).2.2) (yLists (blocks b₂).2.2) = true := by
      by_cases h1 : xc₁ = xc₂
      · by_cases h2 : xu₁ = xu₂
        · by_cases h3 : xv₁ = xv₂
          · exact False.elim (hne (by rw [h1, h2, h3]))
          · exact Or.inr (Or.inr (natHasStrictSub_true hxv₁_lt hxv₁ hxv₂ h3 hsubV))
        · exact Or.inr (Or.inl (natHasStrictSub_true hxu₁_lt hxu₁ hxu₂ h2 hsubU))
      · exact Or.inl (natHasStrictSub_true hxc₁_lt hxc₁ hxc₂ h1 hsubC)
    rcases hC_rel with hC | hC <;>
      rcases hU_rel with hU | hU <;>
      rcases hV_rel with hV | hV <;>
      rcases hStrict with hS | hS | hS <;>
      simp_all
  · intro S₁ hS₁ S₂ hS₂ S₃ hS₃ ⟨h12, h13, h23, hi1, hi2⟩
    simp only [factoredNatFamily, Finset.mem_biUnion, Finset.mem_univ, true_and] at hS₁ hS₂ hS₃
    rcases hS₁ with ⟨b₁, hb₁⟩
    rcases hS₂ with ⟨b₂, hb₂⟩
    rcases hS₃ with ⟨b₃, hb₃⟩
    rcases mem_block3.mp hb₁ with ⟨c₁', hc₁', u₁', hu₁', v₁', hv₁', rfl⟩
    rcases mem_block3.mp hb₂ with ⟨c₂', hc₂', u₂', hu₂', v₂', hv₂', rfl⟩
    rcases mem_block3.mp hb₃ with ⟨c₃', hc₃', u₃', hu₃', v₃', hv₃', rfl⟩
    rcases mem_natListToFamily.mp hc₁' with ⟨xc₁, hxc₁, rfl⟩
    rcases mem_natListToFamily.mp hu₁' with ⟨xu₁, hxu₁, rfl⟩
    rcases mem_natListToFamily.mp hv₁' with ⟨xv₁, hxv₁, rfl⟩
    rcases mem_natListToFamily.mp hc₂' with ⟨xc₂, hxc₂, rfl⟩
    rcases mem_natListToFamily.mp hu₂' with ⟨xu₂, hxu₂, rfl⟩
    rcases mem_natListToFamily.mp hv₂' with ⟨xv₂, hxv₂, rfl⟩
    rcases mem_natListToFamily.mp hc₃' with ⟨xc₃, hxc₃, rfl⟩
    rcases mem_natListToFamily.mp hu₃' with ⟨xu₃, hxu₃, rfl⟩
    rcases mem_natListToFamily.mp hv₃' with ⟨xv₃, hxv₃, rfl⟩
    simp only [lift3_inter, lift3_inj, ← natSet_and] at hi1 hi2
    rcases hi1 with ⟨hC1_s, hU1_s, hV1_s⟩
    rcases hi2 with ⟨hC2_s, hU2_s, hV2_s⟩
    have hxc₁_lt := checkTaggedPoolDDDCert_lt hcertC (blocks b₁).1 hxc₁
    have hxc₂_lt := checkTaggedPoolDDDCert_lt hcertC (blocks b₂).1 hxc₂
    have hxu₁_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₁).2.1 hxu₁
    have hxu₂_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₂).2.1 hxu₂
    have hxv₁_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₁).2.2 hxv₁
    have hxv₂_lt := checkTaggedPoolDDDCert_lt hcertY (blocks b₂).2.2 hxv₂
    have hC1 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxc₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxc₁_lt)).mp hC1_s
    have hC2 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxc₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxc₂_lt)).mp hC2_s
    have hU1 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxu₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxu₁_lt)).mp hU1_s
    have hU2 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxu₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxu₂_lt)).mp hU2_s
    have hV1 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxv₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxv₁_lt)).mp hV1_s
    have hV2 := (natSet_inj (lt_of_le_of_lt (nat_and_le_left _ _) hxv₁_lt)
      (lt_of_le_of_lt (nat_and_le_left _ _) hxv₂_lt)).mp hV2_s
    rcases natPatternExists hcertC hxc₁ hxc₂ hxc₃ ⟨hC1, hC2⟩ with ⟨pC, hpC, hC12, hC13, hC23⟩
    rcases natPatternExists hcertY hxu₁ hxu₂ hxu₃ ⟨hU1, hU2⟩ with ⟨pU, hpU, hU12, hU13, hU23⟩
    rcases natPatternExists hcertY hxv₁ hxv₂ hxv₃ ⟨hV1, hV2⟩ with ⟨pV, hpV, hV12, hV13, hV23⟩
    have hzne : ∀ {u : UInt8}, (u != 0) = true → (u == 0) = false := by
      intro u hu; rw [bne_iff_ne] at hu; exact beq_false_of_ne hu
    have hb1_ok := (List.all_eq_true.mp hblocks) b₁ (List.mem_finRange b₁)
    have hb2_ok := (List.all_eq_true.mp hb1_ok) b₂ (List.mem_finRange b₂)
    rcases Bool.and_eq_true_iff.mp hb2_ok with ⟨_, hb3_all⟩
    have hb3_ok := (List.all_eq_true.mp hb3_all) b₃ (List.mem_finRange b₃)
    rw [hlowC_eq, hlowY_eq, hlowY_eq] at hb3_ok
    unfold noValid3SFCombo at hb3_ok
    have hpC_ok := (List.all_eq_true.mp hb3_ok) pC (List.mem_finRange pC)
    rw [hzne hpC, Bool.false_or] at hpC_ok
    have hpU_ok := (List.all_eq_true.mp hpC_ok) pU (List.mem_finRange pU)
    rw [hzne hpU, Bool.false_or] at hpU_ok
    have hpV_ok := (List.all_eq_true.mp hpU_ok) pV (List.mem_finRange pV)
    rw [hzne hpV, Bool.false_or] at hpV_ok
    simp (config := { contextual := false }) only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpV_ok
    rcases hpV_ok with (⟨⟨eC, eU⟩, eV⟩ | ⟨⟨eC, eU⟩, eV⟩) | ⟨⟨eC, eU⟩, eV⟩
    · exact h12 (by rw [hC12.mp eC, hU12.mp eU, hV12.mp eV])
    · exact h13 (by rw [hC13.mp eC, hU13.mp eU, hV13.mp eV])
    · exact h23 (by rw [hC23.mp eC, hU23.mp eU, hV23.mp eV])

/-! ## Filtered Cardinalities and Disjointness for `natListToFamily` and `factoredNatFamily` -/

lemma natListToFamily_filter_card {n : ℕ} {L : List ℕ}
    (hs : natStrictlySortedLt (2 ^ n) L = true)
    (P : Finset (Fin n) → Prop) [DecidablePred P]
    (q : ℕ → Bool)
    (hq : ∀ m ∈ L, (q m = true ↔ P (natSet n m))) :
    ((natListToFamily n L).filter P).card = (L.filter q).length := by
  have hEq : (natListToFamily n L).filter P = natListToFamily n (L.filter q) := by
    ext A
    simp only [Finset.mem_filter, mem_natListToFamily, List.mem_filter]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hP⟩
      exact ⟨m, ⟨hm, (hq m hm).mpr hP⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hqm⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, (hq m hm).mp hqm⟩
  rw [hEq]
  unfold natListToFamily
  have hlt := natStrictlySortedLt_all_lt L hs
  have hp := (natStrictlySortedLt_pairwise L hs).filter q
  have hnd : ((L.filter q).map (natSet n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (hp.imp (fun h hEq' => by omega))]
    intro x hx y hy hEq'
    exact (natSet_inj (hlt x (List.mem_filter.mp hx).1)
      (hlt y (List.mem_filter.mp hy).1)).mp hEq'
  rw [List.toFinset_card_of_nodup hnd, List.length_map]

def natListsDisjoint (L₁ L₂ : List ℕ) : Bool :=
  L₁.all fun x => !natListContains L₂ x

lemma natListsDisjoint_sound {n : ℕ} {L₁ L₂ : List ℕ}
    (hs₁ : natStrictlySortedLt (2 ^ n) L₁ = true)
    (hs₂ : natStrictlySortedLt (2 ^ n) L₂ = true)
    (hd : natListsDisjoint L₁ L₂ = true) :
    Disjoint (natListToFamily n L₁) (natListToFamily n L₂) := by
  have hlt₁ := natStrictlySortedLt_all_lt L₁ hs₁
  have hlt₂ := natStrictlySortedLt_all_lt L₂ hs₂
  rw [Finset.disjoint_left]
  intro A h1 h2
  rcases mem_natListToFamily.mp h1 with ⟨x, hx, rfl⟩
  rcases mem_natListToFamily.mp h2 with ⟨y, hy, hEq⟩
  have hyx : y = x := (natSet_inj (hlt₂ y hy) (hlt₁ x hx)).mp hEq
  subst hyx
  have hnot := (List.all_eq_true.mp hd) y hx
  rw [natListContains_iff.mpr hy] at hnot
  cases hnot

def checkFactoredNatDisjointAndSorted {tC tY B : ℕ}
    (cLists : Fin tC → List ℕ)
    (yLists : Fin tY → List ℕ)
    (blocks : Fin B → Fin tC × Fin tY × Fin tY) : Bool :=
  ((List.finRange tC).all fun a => natStrictlySortedLt (2 ^ 8) (cLists a)) &&
  ((List.finRange tY).all fun a => natStrictlySortedLt (2 ^ 10) (yLists a)) &&
  ((List.finRange B).all fun b₁ =>
    (List.finRange B).all fun b₂ =>
      (b₁ == b₂) ||
      natListsDisjoint (cLists (blocks b₁).1) (cLists (blocks b₂).1) ||
      natListsDisjoint (yLists (blocks b₁).2.1) (yLists (blocks b₂).2.1) ||
      natListsDisjoint (yLists (blocks b₁).2.2) (yLists (blocks b₂).2.2))

theorem factoredNatFamily_filter_core_card {tC tY B : ℕ}
    {cLists : Fin tC → List ℕ}
    {yLists : Fin tY → List ℕ}
    {blocks : Fin B → Fin tC × Fin tY × Fin tY}
    (hok : checkFactoredNatDisjointAndSorted cLists yLists blocks = true)
    (P : Finset (Fin 8) → Prop) [DecidablePred P]
    (q : ℕ → Bool)
    (hq : ∀ (a : Fin tC), ∀ m ∈ cLists a, (q m = true ↔ P (natSet 8 m))) :
    ((factoredNatFamily cLists yLists blocks).filter (fun S => P (corePull S))).card =
      ((List.finRange B).map fun b =>
        ((cLists (blocks b).1).filter q).length *
          ((yLists (blocks b).2.1).length * (yLists (blocks b).2.2).length)).sum := by
  unfold checkFactoredNatDisjointAndSorted at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hsortC, hsortY⟩, hdisj_all⟩
  unfold factoredNatFamily
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · trans (∑ b : Fin B,
        ((cLists (blocks b).1).filter q).length *
          ((yLists (blocks b).2.1).length * (yLists (blocks b).2.2).length))
    · apply Finset.sum_congr rfl
      intro b _
      rw [block3_filter_core_card]
      have hsC := (List.all_eq_true.mp hsortC) (blocks b).1 (List.mem_finRange _)
      have hsU := (List.all_eq_true.mp hsortY) (blocks b).2.1 (List.mem_finRange _)
      have hsV := (List.all_eq_true.mp hsortY) (blocks b).2.2 (List.mem_finRange _)
      rw [natListToFamily_filter_card hsC P q (hq (blocks b).1),
        natListToFamily_card hsU, natListToFamily_card hsV]
    · have huniv : (Finset.univ : Finset (Fin B)) = (List.finRange B).toFinset := by
        ext b; simp
      rw [huniv, List.sum_toFinset _ (List.nodup_finRange B)]
  · intro b₁ _ b₂ _ hne
    apply Finset.disjoint_filter_filter
    have hsC₁ := (List.all_eq_true.mp hsortC) (blocks b₁).1 (List.mem_finRange _)
    have hsC₂ := (List.all_eq_true.mp hsortC) (blocks b₂).1 (List.mem_finRange _)
    have hsU₁ := (List.all_eq_true.mp hsortY) (blocks b₁).2.1 (List.mem_finRange _)
    have hsU₂ := (List.all_eq_true.mp hsortY) (blocks b₂).2.1 (List.mem_finRange _)
    have hsV₁ := (List.all_eq_true.mp hsortY) (blocks b₁).2.2 (List.mem_finRange _)
    have hsV₂ := (List.all_eq_true.mp hsortY) (blocks b₂).2.2 (List.mem_finRange _)
    have hb1 := (List.all_eq_true.mp hdisj_all) b₁ (List.mem_finRange b₁)
    have hb2 := (List.all_eq_true.mp hb1) b₂ (List.mem_finRange b₂)
    simp only [Bool.or_eq_true] at hb2
    rcases hb2 with ((hEq | hdC) | hdU) | hdV
    · exact False.elim (hne (beq_iff_eq.mp hEq))
    · exact block3_disjoint (Or.inl (natListsDisjoint_sound hsC₁ hsC₂ hdC))
    · exact block3_disjoint (Or.inr (Or.inl (natListsDisjoint_sound hsU₁ hsU₂ hdU)))
    · exact block3_disjoint (Or.inr (Or.inr (natListsDisjoint_sound hsV₁ hsV₂ hdV)))

end TruthMines.SunflowerFreeCapacity
