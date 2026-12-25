module

public import TruthMines.Results.SevenQuadratics.Pair

/-! Bounds on scalar orbits and on the choices of numerator at a prescribed shift. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K H : ℕ} [NeZero q] {Q : Form}

lemma scalar_fiber (x : V (ZMod q)) {s : Finset (ZMod q)}
    (h : ∀ a ∈ s, ∀ b ∈ s, a • x = b • x) : #s ≤ ann x := by
  obtain hs|⟨a, ha⟩ := s.eq_empty_or_nonempty
  · simp [hs]
  apply count_inj (fun b ↦ b - a)
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, by rw [sub_smul, h b hb a ha, sub_self]⟩
  exact fun _ _ _ _ ↦ sub_left_inj.mp

lemma ann_smul (x : V (ZMod q)) (a : ZMod q) :
    ann (a • x) ≤ cost a * ann x := by
  apply count (fun b ↦ a * b)
  · intro b hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [mul_comm, mul_smul]
    exact (mem_filter.mp hb).2
  exact fun _ _ _ _ he ↦ count_mul a fun r hr s hs ↦ (he r hr).trans (he s hs).symm

lemma ann_compare {x y : V (ZMod q)} {a b : ZMod q} (he : a • x = b • y)
    (hb : cost b ≤ H) : ann x ≤ H * ann y := by
  have hh : ann x ≤ ann (a • x) := by
    apply card_le_card
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _, by rw [smul_comm, (mem_filter.mp ht).2, smul_zero]⟩
  rw [he] at hh
  exact hh.trans ((ann_smul y b).trans (Nat.mul_le_mul_right _ hb))

def line (x : V (ZMod q)) : Finset (V (ZMod q)) :=
  univ.image fun r : ZMod q ↦ r • x

lemma ann_line (x : V (ZMod q)) : ann x * #(line x) ≤ q := by
  let f := fun r : ZMod q ↦ r • x
  calc
    _ = ∑ _ ∈ line x, ann x := by simp [mul_comm]
    _ ≤ ∑ y ∈ line x, #{r : ZMod q | f r = y} := by
      refine sum_le_sum fun y hy ↦ ?_
      obtain ⟨r, _, rfl⟩ := mem_image.mp hy
      apply count_inj (fun s : ZMod q ↦ r + s)
      · intro s hs
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [f]
        rw [add_smul, (mem_filter.mp hs).2, add_zero]
      exact fun _ _ _ _ ↦ add_left_cancel
    _ = #(univ : Finset (ZMod q)) := (card_eq_sum_card_fiberwise
        (f := f) (t := line x) (s := univ) (fun _ hx ↦ mem_image_of_mem f hx)).symm
    _ = _ := by simp [ZMod.card]

/-- If a small-cost multiple of every vector belongs to the same cyclic module,
there are few vectors when its generator has a large annihilator. -/
lemma near_line (x : V (ZMod q)) {s : Finset (V (ZMod q))}
    (h : ∀ y ∈ s, ∃ a : ZMod q, cost a ≤ H ∧ a • y ∈ line x) :
    #s ≤ H ^ 6 * #(line x) := by
  have hb (y) (hy : y ∈ s) :
      ∃ m ∈ Icc 1 H, (m : ZMod q) • y ∈ line x := by
    obtain ⟨a,ha,hay⟩ := h y hy
    obtain ⟨b,_,hby⟩ := mem_image.mp hay
    refine ⟨cost a, mem_Icc.mpr ⟨cost_pos a,ha⟩, mem_image.mpr
      ⟨a⁻¹*b, mem_univ _, ?_⟩⟩
    rw [mul_smul, hby, ← cost_mul, mul_comm, mul_smul]
  choose! m hm he using hb
  calc
    _ ≤ (H ^ 5 * #(line x)) * #(Icc 1 H) := by
      apply count m hm
      intro c hc t ht hct
      have hh (y) (hy : y ∈ t) : (c : ZMod q) • y ∈ line x := by
        rw [← hct y hy]
        exact he y (ht hy)
      apply count (fun y ↦ (c : ZMod q) • y) hh
      intro v _ u _ hu
      rw [← image_id (s := u)]
      refine le_trans (count_scaled id (m := (c : ℤ)) ?_ ?_) ?_
      · exact_mod_cast (show c ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hc).1)
      · intro p hp z hz i
        simpa [Pi.smul_apply] using congrFun ((hu p hp).trans (hu z hz).symm) i
      · simpa only [Int.natAbs_natCast] using Nat.pow_le_pow_left (mem_Icc.mp hc).2 5
    _ = _ := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- All five observations lie in prescribed sets. -/
def Allowed (Q : Form) (S : I → Finset (Plane (ZMod q))) (p : Param (ZMod q)) : Prop :=
  Q.good p ∧ ∀ i, Q.obs i p ∈ S i

lemma numerator_count (hQ : Q.Generic) {S : I → Finset (Plane (ZMod q))}
    (hS : ∀ i, Thin (S i) K) (x : V (ZMod q)) {s : Finset (ZMod q)}
    (h : ∀ a ∈ s, Allowed Q S (a,x)) :
    #s ≤ ann x * (Q.height * K ^ 3) := by
  have hr : #(s.image fun a ↦ a • x) ≤ Q.height * K ^ 3 := by
    let T (i : I) := (S i).filter fun z ↦ z.1 = x i
    have hh (i : I) (y) (hy : y ∈ s.image fun a ↦ a • x) :
        (x i, row (Q.N i) y) ∈ T i := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      rw [row_smul]
      exact mem_filter.mpr ⟨(h a ha).2 i, rfl⟩
    have hk (y) (hy : y ∈ s.image fun a ↦ a • x) : Q.kernel y := by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact (h a ha).1.2.smul a
    let f (y : V (ZMod q)) (i : I) := (x i, row (Q.N i) y)
    let t := T 0 ×ˢ T 1 ×ˢ T 2
    have ht : #t ≤ K ^ 3 := by
      rw [show t = T 0 ×ˢ T 1 ×ˢ T 2 from rfl, card_product, card_product, pow_succ, sq,
        mul_comm (K*K)]
      exact Nat.mul_le_mul (hS 0 _) (Nat.mul_le_mul (hS 1 _) (hS 2 _))
    refine le_trans ?_ (Nat.mul_le_mul (height_first Q).2 ht)
    apply count (fun y ↦ (f y 0, f y 1, f y 2)) (fun y hy ↦
      mem_product.mpr ⟨hh 0 y hy, mem_product.mpr ⟨hh 1 y hy, hh 2 y hy⟩⟩)
    intro w _ u hu he
    apply count_frame Q hQ.n_det
    intro y hy z hz
    have eq := (he y hy).trans (he z hz).symm
    simp only [f, Prod.mk.injEq, true_and] at eq
    exact ⟨eq.1, eq.2.1, eq.2.2, (hk y (hu hy)).1.trans (hk z (hu hz)).1.symm,
      (hk y (hu hy)).2.trans (hk z (hu hz)).2.symm⟩
  refine le_trans ?_ (Nat.mul_le_mul_left _ hr)
  apply count (fun a ↦ a • x) (fun a ha ↦ mem_image_of_mem _ ha)
  exact fun _ _ _ _ hu ↦ scalar_fiber x fun a ha b hb ↦ (hu a ha).trans (hu b hb).symm

end TruthMines.Results.SevenQuadratics
