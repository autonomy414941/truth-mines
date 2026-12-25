module

public import TruthMines.Results.SevenQuadratics.Diagonals

/-!
# Large triple sums force small mixed sums

Project a triple sum onto one free coordinate and one comparison coordinate.
Over this fiber two scaled observations add to a constant. We use that
overlap in Ruzsa's triangle inequality.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {i j k l : I}

def records (Q : Form) (E : Finset (Param (ZMod q))) (i : I) := E.image (Q.obs i)

structure Spread (Q : Form) (E : Finset (Param (ZMod q))) (K : ℕ) : Prop where
  height : Q.height ≤ K
  valid : ∀ p ∈ E, Q.good p
  large : q ^ 2 ≤ K * #E
  projections : ∀ i, Thin (records Q E i) K
  full : ∀ i, q ≤ K * #(records Q E i)
  sums : ∀ i, let S := records Q E i; #(S+S+S) ≤ K * q
  bridge : ∀ i, let S := records Q E i; #(S+S+S-S) ≤ K * q
  growth : q ^ 3 ≤ K ^ 73 * #(tripleSum E)

variable {E : Finset (Param (ZMod q))}

omit [NeZero q] in
lemma triple_proj (i : I) {p : Mat (ZMod q)} (hp : p ∈ tripleSum E) :
    let S := records Q E i
    Q.proj i p ∈ S+S+S := by
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ha
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  dsimp only [records]
  rw [proj_add, proj_add, proj_liftPair, proj_liftPair, proj_liftPair]
  exact add_mem_add (add_mem_add (mem_image_of_mem _ hx') (mem_image_of_mem _ hy'))
    (mem_image_of_mem _ hz)

omit [NeZero q] in
lemma Spread.inside (hs : Spread Q E K) {p : Mat (ZMod q)}
    (hp : p ∈ tripleSum E) : Q.inside p := by
  have hh (a) (ha : a ∈ E.image liftPair) : Q.inside a := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ⟨(hs.valid x hx).2, (hs.valid x hx).2.smul _⟩
  obtain ⟨a,ha,c,hc,rfl⟩ := mem_add.mp hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp ha
  exact ((hh _ hx).add (hh _ hy)).add (hh _ hc)

omit [NeZero q] in
lemma Spread.two (hs : Spread Q E K) : 2 ≤ K :=
  (height_two Q).trans hs.height

lemma spread_of_graphs (hQ : Q.Generic) (hg : ∀ p ∈ E, Q.good p)
    (hk : Q.height ≤ K) (ht : #q.divisors ≤ K)
    (hM : Capped E (K*q)) (he : q ^ 2 ≤ K * #E)
    (hs : ∀ i, SparseGraph q K (records Q E i)) : Spread Q E (K ^ 9) := by
  have hp := (height_two Q).trans hk
  have h9 : K ≤ K ^ 9 := Nat.le_self_pow (by decide) _
  refine ⟨hk.trans h9, hg, he.trans (Nat.mul_le_mul_right _ h9),
    fun i ↦ (hs i).thin.mono (Subset.refl _) h9,
    fun i ↦ (hs i).large.trans (Nat.mul_le_mul_right _ h9), ?_, fun i ↦ (hs i).bridge, ?_⟩
  · intro i
    exact (hs i).three.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  exact triple_lower hQ hg (hk.trans h9) (ht.trans h9)
    (hM.mono (Subset.refl _) (Nat.mul_le_mul_right _ h9))
    (he.trans (Nat.mul_le_mul_right _ h9)) (fun i ↦ (hs i).thin_diff)

omit [NeZero q] in
lemma mixed_overlap (hs : Spread Q E K)
    (D F : Plane ℤ) {u : Finset (Mat (ZMod q))} (hu : u ⊆ tripleSum E)
    (c : Plane (ZMod q))
    (h : ∀ p ∈ u, dil D (Q.proj i p) + dil F (Q.proj j p) = c) :
    #(u.image (fun p ↦ dil D (Q.proj i p))) *
      #((records Q E i).image (dil D) + (records Q E j).image (dil F)) ≤ (K*q)^2 := by
  let W := u.image (fun p ↦ dil D (Q.proj i p))
  let A := records Q E i
  let B := records Q E j
  have h1 : #(W - A.image (dil D)) ≤ K*q := by
    refine le_trans (card_le_card ?_) (le_trans
      (card_image_le (s := A+A+A-A) (f := dil D)) (hs.bridge i))
    intro z hz
    obtain ⟨w,hw,a,ha,rfl⟩ := mem_sub.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    rw [← dil_sub]
    exact mem_image_of_mem _ (sub_mem_sub (triple_proj (Q := Q) i (hu hp)) ha')
  have h2 : #(W + B.image (dil F)) ≤ K*q := by
    refine le_trans ?_ (le_trans (card_image_le (s := B+B+B-B) (f := dil F)) (hs.bridge j))
    apply count_inj (fun z ↦ c-z)
    · intro z hz
      obtain ⟨w,hw,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
      rw [← h p hp, add_sub_add_left_eq_sub, ← dil_sub]
      exact mem_image_of_mem _ (sub_mem_sub (triple_proj (Q := Q) j (hu hp)) hb')
    exact fun _ _ _ _ ↦ sub_right_inj.mp
  rw [sq]
  exact (ruzsa_triangle_inequality_add_sub_add _ W _).trans (Nat.mul_le_mul h1 h2)

lemma dilated_fiber (hQ : Q.Generic) (hs : Spread Q E K) (ho : Order3 i j k)
    {D F : Plane ℤ} (hD : Bounded D (K^2)) (hF : Bounded F (K^2))
    {u : Finset (Mat (ZMod q))} (hu : u ⊆ tripleSum E)
    (hk : ∀ p ∈ u, ∀ w ∈ u, Q.proj k p = Q.proj k w)
    (hi : ∀ p ∈ u, ∀ w ∈ u, dil D (Q.proj i p) = dil D (Q.proj i w))
    (hj : ∀ p ∈ u, ∀ w ∈ u, dil F (Q.proj j p) = dil F (Q.proj j w)) :
    #u ≤ K^10 := by
  have hd : #(u.image (Q.proj i)) ≤ (K^2)^2 := by
    apply hD.fiber
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact hi p hp w hw
  have hf : #(u.image (Q.proj j)) ≤ (K^2)^2 := by
    apply hF.fiber
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact hj p hp w hw
  calc
    _ ≤ Q.height^2 * #(u.image (Q.proj i) ×ˢ u.image (Q.proj j)) := by
      apply count (s := u) (fun p ↦ (Q.proj i p,Q.proj j p)) (fun p hp ↦
        mem_product.mpr ⟨mem_image_of_mem (Q.proj i) hp,mem_image_of_mem (Q.proj j) hp⟩)
      intro z _ v hv he
      apply three_fiber hQ ho (fun p hp ↦ hs.inside (hu (hv hp)))
      intro p hp w hw
      have hh := (he p hp).trans (he w hw).symm
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh, hk p (hv hp) w (hv hw)⟩
    _ ≤ K^2 * ((K^2)^2 * (K^2)^2) := by
      rw [card_product]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hs.height _) (Nat.mul_le_mul hd hf)
    _ = _ := by ring

/-- Each comparison row gives small mixed sumsets even after another common
diagonal dilation. -/
lemma small_mixed (hQ : Q.Generic) (hs : Spread Q E K) (ho : Order3 i j k)
    (hl : 3 ≤ l) {C : Plane ℤ} (hC : Bounded C Q.height) :
    #((records Q E i).image (dil (C * Q.scale l i)) +
      (records Q E j).image (dil (C * Q.scale l j))) ≤ K^87 * q := by
  let D := C * Q.scale l i
  let F := C * Q.scale l j
  let n := #((records Q E i).image (dil D) + (records Q E j).image (dil F))
  have hd : Bounded D (K^2) :=
    (hC.mul (hQ.bounded ho.bounds.1 hl)).mono (Nat.pow_le_pow_left hs.height 2)
  have hf : Bounded F (K^2) :=
    (hC.mul (hQ.bounded ho.bounds.2.1 hl)).mono (Nat.pow_le_pow_left hs.height 2)
  let A (i : I) := records Q E i + records Q E i + records Q E i
  have hb : #(tripleSum E) * n ≤ K^14 * q^4 := by
    calc
      _ = ∑ _ ∈ tripleSum E, n := by simp
      _ ≤ ∑ _ ∈ A k ×ˢ A l, K^10 * (K*q)^2 := by
        apply sum_count (s := tripleSum E) (fun p ↦ (Q.proj k p, Q.proj l p))
          (fun p hp ↦ mem_product.mpr ⟨triple_proj k hp, triple_proj l hp⟩)
        intro z _ u hu hz
        let c := dil C (dil Q.scaleDet z.2 - dil (Q.scale l k) z.1)
        have rel (p) (hp : p ∈ u) :
            dil D (Q.proj i p) + dil F (Q.proj j p) = c := by
          unfold D F c
          rw [← hz p hp, dil_mul, dil_mul, ← dil_add, ← (hs.inside (hu hp)).relation ho l,
            add_sub_cancel_right]
        let W := u.image fun p ↦ dil D (Q.proj i p)
        have hc : #u ≤ K^10 * #W := by
          apply card_le_mul_card_image
          intro w _
          apply dilated_fiber hQ hs ho hd hf (fun _ hp ↦ hu (mem_filter.mp hp).1)
          · intro p hp a ha
            exact congrArg Prod.fst ((hz p (mem_filter.mp hp).1).trans
              (hz a (mem_filter.mp ha).1).symm)
          · exact fun _ hp _ ha ↦ (mem_filter.mp hp).2.trans (mem_filter.mp ha).2.symm
          intro p hp a ha
          obtain ⟨hp',h1⟩ := mem_filter.mp hp
          obtain ⟨ha',h2⟩ := mem_filter.mp ha
          have hh := (rel p hp').trans (rel a ha').symm
          rw [h1,h2] at hh
          exact add_left_cancel hh
        rw [sum_const, smul_eq_mul]
        calc
          _ ≤ K^10 * #W * n := Nat.mul_le_mul_right _ hc
          _ = K^10 * (#W * n) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (mixed_overlap hs D F hu c rel)
      _ ≤ (K*q * (K*q)) * (K^10 * (K*q)^2) := by
        rw [sum_const, smul_eq_mul, card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hs.sums k) (hs.sums l))
      _ = _ := by ring
  change n ≤ _
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (NeZero.pos q) 3)
  calc
    _ ≤ K^73 * #(tripleSum E) * n := Nat.mul_le_mul_right _ hs.growth
    _ = K^73 * (#(tripleSum E) * n) := by ring
    _ ≤ K^73 * (K^14 * q^4) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

end TruthMines.Results.SevenQuadratics
