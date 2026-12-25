module

public import TruthMines.Results.SevenQuadratics.Sumsets

/-! Simultaneous integer dilations in the shift and frequency coordinates. -/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {R : Type} [CommRing R] {K M q : ℕ} {Q : Form} {D D' : Plane ℤ}

def dil (D : Plane ℤ) (x : Plane R) : Plane R := (D.1 * x.1, D.2 * x.2)

lemma dil_mul (D D' : Plane ℤ) (x : Plane R) :
    dil (D * D') x = dil D (dil D' x) := by
  ext <;> simp [dil, mul_assoc]

lemma dil_add (D : Plane ℤ) (x y : Plane R) :
    dil D (x+y) = dil D x + dil D y := by
  ext <;> simp [dil, mul_add]

lemma dil_sub (D : Plane ℤ) (x y : Plane R) :
    dil D (x-y) = dil D x - dil D y := by
  ext <;> simp [dil, mul_sub]

structure Bounded (D : Plane ℤ) (M : ℕ) : Prop where
  fst : D.1 ≠ 0
  snd : D.2 ≠ 0
  fst_le : D.1.natAbs ≤ M
  snd_le : D.2.natAbs ≤ M

lemma Bounded.mul (h : Bounded D M) (h' : Bounded D' M) : Bounded (D*D') (M^2) := by
  refine ⟨mul_ne_zero h.fst h'.fst, mul_ne_zero h.snd h'.snd, ?_, ?_⟩
  · rw [Prod.fst_mul, Int.natAbs_mul, sq]; exact Nat.mul_le_mul h.fst_le h'.fst_le
  · rw [Prod.snd_mul, Int.natAbs_mul, sq]; exact Nat.mul_le_mul h.snd_le h'.snd_le

lemma Bounded.mono (h : Bounded D M) (hm : M ≤ K) : Bounded D K :=
  ⟨h.fst, h.snd, h.fst_le.trans hm, h.snd_le.trans hm⟩

lemma Bounded.fiber [NeZero q] (h : Bounded D M) {s : Finset (Plane (ZMod q))}
    (he : ∀ x ∈ s, ∀ y ∈ s, dil D x = dil D y) : #s ≤ M^2 := by
  have hc : #(s.image Prod.fst) ≤ M := by
    refine le_trans (count_int_mul h.fst ?_) h.fst_le
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg Prod.fst (he a ha b hb)
  have hc' : #(s.image Prod.snd) ≤ M := by
    refine le_trans (count_int_mul h.snd ?_) h.snd_le
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact congrArg Prod.snd (he a ha b hb)
  calc
    _ ≤ #(s.image Prod.fst ×ˢ s.image Prod.snd) := card_le_card fun _ h' ↦
      mem_product.mpr ⟨mem_image_of_mem _ h',mem_image_of_mem _ h'⟩
    _ ≤ _ := by rw [card_product, sq]; exact Nat.mul_le_mul hc hc'

lemma Bounded.image [NeZero q] (h : Bounded D M) (s : Finset (Plane (ZMod q))) :
    #s ≤ M^2 * #(s.image (dil D)) :=
  card_le_mul_card_image _ _ fun _ _ ↦ h.fiber fun _ hx _ hy ↦
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def Form.scale (Q : Form) (k i : I) : Plane ℤ := (Q.coord L k i, Q.coord Q.N k i)

lemma Form.Generic.bounded (hQ : Q.Generic) {i k : I} (hi : i < 3) (hk : 3 ≤ k) :
    Bounded (Q.scale k i) Q.height := by
  have := height_entry Q k i
  exact ⟨hQ.l_coeff k i hk hi, hQ.n_coeff k i hk hi, by unfold scale; dsimp; omega,
    by unfold scale; dsimp; omega⟩

/-- Only three orders are needed, one for each possible first coordinate. -/
def Order3 (i j k : I) : Prop :=
  (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1)

variable {i j k l : I}

lemma choose_order (hi : i < 3) : ∃ j k, Order3 i j k := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert hi; revert i; decide
  rcases this with rfl|rfl|rfl
  · exact ⟨1,2,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨2,0,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  · exact ⟨0,1,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

lemma Order3.bounds (ho : Order3 i j k) : i < 3 ∧ j < 3 ∧ i ≠ j := by
  rcases ho with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

lemma Order3.sort {α : Type} {f g : I → α} (ho : Order3 i j k) (hi : f i = g i)
    (hj : f j = g j) (hk : f k = g k) : f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 := by
  rcases ho with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨hi,hj,hk⟩
  · exact ⟨hk,hi,hj⟩
  · exact ⟨hj,hk,hi⟩

lemma Order3.sum {A : Type} [AddCommGroup A] (ho : Order3 i j k) (f : I → A) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  rcases ho with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> abel

def Form.inside (Q : Form) (p : Mat R) : Prop := Q.kernel p.1 ∧ Q.kernel p.2

lemma Form.inside.add {p w : Mat R} (hp : Q.inside p) (hw : Q.inside w) :
    Q.inside (p+w) := ⟨hp.1.add hw.1,hp.2.add hw.2⟩

def Form.scaleDet (Q : Form) : Plane ℤ := ((Q.first L).det, (Q.first Q.N).det)

lemma Form.inside.relation {p : Mat R} (hp : Q.inside p)
    (ho : Order3 i j k) (l : I) :
    dil (Q.scale l i) (Q.proj i p) + dil (Q.scale l j) (Q.proj j p) +
    dil (Q.scale l k) (Q.proj k p) = dil Q.scaleDet (Q.proj l p) := by
  rw [ho.sum (fun i ↦ dil (Q.scale l i) (Q.proj i p))]
  apply Prod.ext
  · have hh := frame_reconstruct Q (L 0) (L 1) (L 2) (L l) p.1
    simp only [row_L, hp.1.1, hp.1.2, mul_zero, add_zero] at hh
    simpa only [dil, Prod.fst_add, Prod.snd_add, Form.proj, Form.scale, Form.coord,
      Form.scaleDet, Form.first] using hh.symm
  · have hh := frame_reconstruct Q (Q.N 0) (Q.N 1) (Q.N 2) (Q.N l) p.2
    simp only [hp.2.1, hp.2.2, mul_zero, add_zero] at hh
    simpa only [dil, Prod.fst_add, Prod.snd_add, Form.proj, Form.scale, Form.coord,
      Form.scaleDet, Form.first] using hh.symm

lemma three_fiber [NeZero q] (hQ : Q.Generic) (ho : Order3 i j k)
    {T : Finset (Mat (ZMod q))} (hT : ∀ p ∈ T, Q.inside p)
    (hf : ∀ p ∈ T, ∀ w ∈ T, Q.proj i p = Q.proj i w ∧ Q.proj j p = Q.proj j w ∧
      Q.proj k p = Q.proj k w) : #T ≤ Q.height ^ 2 := by
  have hs (p) (hp : p ∈ T) (w) (hw : w ∈ T) :
      Q.proj 0 p = Q.proj 0 w ∧ Q.proj 1 p = Q.proj 1 w ∧ Q.proj 2 p = Q.proj 2 w := by
    obtain ⟨h1,h2,h3⟩ := hf p hp w hw
    exact ho.sort (f := fun i ↦ Q.proj i p) (g := fun i ↦ Q.proj i w) h1 h2 h3
  have ha : #(T.image Prod.fst) ≤ Q.height := by
    refine le_trans (count_frame Q hQ.l_det ?_) (height_first Q).1
    intro x hx y hy
    obtain ⟨a,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2,h3⟩ := hs a hx' b hy'
    rw [row_L, row_L, row_L, row_L, row_L, row_L]
    exact ⟨congrArg Prod.fst h1,congrArg Prod.fst h2,congrArg Prod.fst h3,
      (hT a hx').1.1.trans (hT b hy').1.1.symm, (hT a hx').1.2.trans (hT b hy').1.2.symm⟩
  have hb : #(T.image Prod.snd) ≤ Q.height := by
    refine le_trans (count_frame Q hQ.n_det ?_) (height_first Q).2
    intro x hx y hy
    obtain ⟨a,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨b,hy',rfl⟩ := mem_image.mp hy
    obtain ⟨h1,h2,h3⟩ := hs a hx' b hy'
    exact ⟨congrArg Prod.snd h1,congrArg Prod.snd h2,congrArg Prod.snd h3,
      (hT a hx').2.1.trans (hT b hy').2.1.symm, (hT a hx').2.2.trans (hT b hy').2.2.symm⟩
  calc
    _ ≤ #(T.image Prod.fst ×ˢ T.image Prod.snd) := card_le_card fun _ h' ↦
      mem_product.mpr ⟨mem_image_of_mem _ h', mem_image_of_mem _ h'⟩
    _ ≤ _ := by rw [card_product, sq]; exact Nat.mul_le_mul ha hb

end TruthMines.Results.SevenQuadratics
