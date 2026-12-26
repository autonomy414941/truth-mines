module

public import TruthMines.Results.OddGirthOrder.Exchange
import Mathlib.Tactic.Linarith

/-!
# Growth and near equality

For a center on a long sequence in S, a closed j-ball contains at least
j vertices of S. Exchanging colors forces at least 2j vertices in the
next layer. We track the excess over this lower bound, including the
extra cost of having many more than j vertices of S in one ball.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} {G : SimpleGraph V} {k m : ℕ} {S : Finset V}
    {b : V → Bool} {f : ℕ → V}

lemma Run.dist_of_interval (hf : Run G S k f) {i j r : ℕ} (h : i ≤ j+r) (h' : j ≤ i+r) :
    G.dist (f i) (f j) ≤ 2*r := by
  rcases le_total i j with hij | hij
  · exact (hf.step i j hij).trans (by omega)
  · rw [dist_comm]; exact (hf.step j i hij).trans (by omega)

lemma Run.card_image (hf : Run G S k f) {a z : ℕ} (h : z ≤ a+k) :
    ((Icc a z).image f).card = z+1-a := by
  rw [card_image_of_injOn, Nat.card_Icc]
  intro i hi j hj he
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (hf.inj i j hh (by omega) he).elim
  · exact hh
  · exact (hf.inj j i hh (by omega) he.symm).elim

lemma Run.card_le (hf : Run G S k f) {a z : ℕ} (h : z ≤ a+k) {U : Finset V}
    (hu : ∀ i, a ≤ i → i ≤ z → f i ∈ U) :
    z+1-a ≤ U.card := by
  rw [← hf.card_image h]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact hu i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2

/-- Telescoping the lower bound 2(aj+b) on consecutive differences. -/
lemma growth {g : ℕ → ℕ} {p q : ℕ} (a b : ℕ) (hp : p ≤ q)
    (step : ∀ j, p ≤ j → j < q → g j + 2 * (a*j+b) ≤ g (j+1)) :
    g p + a*q^2 + 2*b*q + a*p ≤ g q + a*p^2 + 2*b*p + a*q := by
  induction q, hp using Nat.le_induction with
  | base => exact le_rfl
  | succ q h ih =>
    have h₁ := ih (fun j hj hq ↦ step j hj (by omega))
    have h₂ := step q h (by omega)
    nlinarith only [h₁, h₂]

variable [Fintype V]

/-- A closed graph-distance ball, used in a connected graph. -/
def disk (G : SimpleGraph V) (x : V) (j : ℕ) : Finset V :=
  univ.filter fun y ↦ G.dist x y ≤ j

@[simp] theorem mem_disk {x y : V} {j : ℕ} : y ∈ disk G x j ↔ G.dist x y ≤ j :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma disk_mono {p q : ℕ} (x : V) (h : p ≤ q) : disk G x p ⊆ disk G x q :=
  fun _ hy ↦ mem_disk.mpr ((mem_disk.mp hy).trans h)

lemma disk_step (hG : G.Connected) {x y z : V} {j : ℕ}
    (e : G.Adj y z) (hy : y ∈ disk G x j) : z ∈ disk G x (j+1) := by
  apply mem_disk.mpr
  apply hG.dist_triangle (v := y) |>.trans
  rw [dist_eq_one_iff_adj.mpr e]
  exact Nat.add_le_add_right (mem_disk.mp hy) _

/-- The properties of a hypothetical small graph and one fixed minimum
bipartizing set. -/
structure Small (G : SimpleGraph V) (S : Finset V) (b : V → Bool) (m : ℕ) : Prop where
  scale : 100 ≤ m
  conn : G.Connected
  long : LongOddWalks G (1000*m)
  opt : Minimum G S b
  order : Fintype.card V ≤ 1005100*m^2

/-- The counting property at an ordinary center. -/
def Rich (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x : V) : Prop :=
  ∀ j ≤ k, j ≤ (S ∩ disk G x j).card

lemma Run.rich (hf : Run G S k f) {n : ℕ} (hn : k ≤ n) : Rich G S k (f n) := by
  intro j hj
  have c := hf.card_le (a := n-j/2) (z := n+j/2) (by omega)
    (U := S ∩ disk G (f n) j) (by
      intro i hi hi'
      refine mem_inter.mpr ⟨hf.mem _, mem_disk.mpr ?_⟩
      exact (hf.dist_of_interval (r := j/2) (by omega) (by omega)).trans (by omega))
  omega

namespace Small

variable (H : Small G S b m) {x : V}
include H

lemma cost {I U : Finset V} (z : V) (hi : I ⊆ U)
    (hu : ∀ y ∈ U, G.dist z y ≤ 1000*m)
    (hn : ∀ ⦃y w⦄, G.Adj y w → y ∈ I → w ∈ U) :
    I.card + 2 * (S ∩ I).card ≤ U.card := by
  obtain ⟨D, _, hd, he⟩ := exists_exchange H.conn H.long S b I U ∅ z hi hu hn
  have h₁ := H.opt.exchange_cost he
  simp only [inter_empty, card_empty, Nat.add_zero, card_sdiff_of_subset hi] at hd
  have := card_le_card hi
  omega

lemma ball_cost (x : V) {j : ℕ} (hj : j < 1000*m) :
    (disk G x j).card + 2 * (S ∩ disk G x j).card ≤ (disk G x (j+1)).card :=
  H.cost x (disk_mono _ (by omega)) (fun _ hy ↦ (mem_disk.mp hy).trans hj)
    (fun _ _ e hy ↦ disk_step H.conn e hy)

lemma ball_growth (hx : Rich G S (1000*m) x) {p q : ℕ} (hp : p ≤ q) (hq : q ≤ 1000*m) :
    (disk G x p).card + q^2 + p ≤ (disk G x q).card + p^2 + q := by
  simpa using growth (g := fun r ↦ (disk G x r).card) 1 0 hp (by
    intro j _ hj
    have := H.ball_cost x (j := j) (by omega)
    have := hx j (by omega)
    dsimp
    omega)

lemma ball_lower (hx : Rich G S (1000*m) x) {j : ℕ} (hj : j ≤ 1000*m) :
    j^2 ≤ (disk G x j).card + j := by
  have h := H.ball_growth hx (Nat.zero_le _) hj
  simp at h
  omega

lemma ball_upper (hx : Rich G S (1000*m) x) {j : ℕ} (hj : j ≤ 1000*m) :
    (disk G x j).card + j ≤ j^2 + 5110*m^2 := by
  have h := H.ball_growth hx hj le_rfl
  have hn := (card_le_univ (disk G x (1000*m))).trans H.order
  have hm := H.scale
  nlinarith only [h, hn, hm]

omit H in
/-- The first terms outside a set on the two sides of the center give
two distinct new vertices, unless the set already contains k vertices. -/
lemma two_more (hG : G.Connected) {n j : ℕ} (hf : Run G S k f) (hn : k ≤ n)
    (hsmall : (S ∩ disk G (f n) j).card < k) :
    (S ∩ disk G (f n) j).card + 2 ≤ (S ∩ disk G (f n) (j+2)).card := by
  let T := S ∩ disk G (f n) j
  have ht : T.card < k := hsmall
  have l : ∃ a, f (n-a) ∉ T ∧ a ≤ k := by
    by_contra! h
    have := hf.card_le (a := n-k) (z := n) (by omega) (U := T) (by
      intro i hi hi'
      by_contra hiT
      exact (h (n-i) (by rwa [Nat.sub_sub_self hi'])).not_ge (by omega))
    omega
  have r : ∃ a, f (n+a) ∉ T ∧ a ≤ k := by
    by_contra! h
    have := hf.card_le (a := n) (z := n+k) (by omega) (U := T) (by
      intro i hi hi'
      by_contra hiT
      exact (h (i-n) (by rwa [Nat.add_sub_of_le hi])).not_ge (by omega))
    omega
  let a := Nat.find l
  let b' := Nat.find r
  have ha : f (n-a) ∉ T ∧ a ≤ k := Nat.find_spec l
  have hb : f (n+b') ∉ T ∧ b' ≤ k := Nat.find_spec r
  have hnT : f n ∈ T := mem_inter.mpr ⟨hf.mem _, mem_disk.mpr (by simp)⟩
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun e ↦ ha.1 (by simpa [e] using hnT))
  have hb' : 0 < b' := Nat.pos_of_ne_zero (fun e ↦ hb.1 (by simpa [e] using hnT))
  have inside (i : ℕ) (hi : n-a < i) (hi' : i < n+b') : f i ∈ T := by
    by_contra h
    rcases le_total i n with hle | hle
    · have h₁ : a ≤ n-i := Nat.find_min' l ⟨by rwa [Nat.sub_sub_self hle], by omega⟩
      omega
    · have h₁ : b' ≤ i-n := Nat.find_min' r ⟨by rwa [Nat.add_sub_of_le hle], by omega⟩
      omega
  have hab : a+b' ≤ k := by
    by_contra! he
    have := hf.card_le (a := n-a+1) (z := n-a+k) (by omega) (U := T)
      (fun i hi hi' ↦ inside i (by omega) (by omega))
    omega
  have near (i z : ℕ) (hi : n-a < i) (hi' : i < n+b') (hz : z ≤ i+1) (hz' : i ≤ z+1) :
      f z ∈ S ∩ disk G (f n) (j+2) :=
    mem_inter.mpr ⟨hf.mem _, mem_disk.mpr ((hG.dist_triangle (v := f i)).trans
      (Nat.add_le_add (mem_disk.mp (mem_inter.mp (inside i hi hi')).2)
        (hf.dist_of_interval (r := 1) hz' hz)))⟩
  have hd := hf.inj (n-a) (n+b') (by omega) (by omega)
  have hc : insert (f (n-a)) (insert (f (n+b')) T) ⊆ S ∩ disk G (f n) (j+2) := by
    refine insert_subset (near (n-a+1) _ (by omega) (by omega) (by omega) (by omega))
      (insert_subset (near (n+b'-1) _ (by omega) (by omega) (by omega) (by omega))
        (inter_subset_inter_left (disk_mono _ (by omega))))
  have he := card_le_card hc
  rw [card_insert_of_notMem (by simp [hd, ha.1]), card_insert_of_notMem hb.1] at he
  exact he

/-- An excess of e+1 in one ball forces an excess of at least e in
every larger ball until the baseline plus e reaches the run length. -/
lemma persistent {n j e : ℕ} (hf : Run G S (1000*m) f) (hn : 1000*m ≤ n)
    (hs : j+e < (S ∩ disk G (f n) j).card) {r : ℕ} (hj : j ≤ r) (hr : r+e ≤ 1000*m) :
    r+e ≤ (S ∩ disk G (f n) r).card := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r ≤ j+1
    · exact le_trans (by omega : r+e ≤ (S ∩ disk G (f n) j).card)
        (card_le_card (inter_subset_inter_left (disk_mono _ hj)))
    have hh := ih (r-2) (by omega) (by omega) (by omega)
    rw [show r = r-2+2 by omega] at ⊢
    by_cases hT : (S ∩ disk G (f n) (r-2)).card < 1000*m
    · exact le_trans (by omega) (two_more H.conn hf hn hT)
    · apply le_trans _ (card_le_card (inter_subset_inter_left
        (disk_mono (G := G) (f n) (Nat.le_add_right (r-2) 2))))
      omega

lemma accumulated {n j e q : ℕ} (hf : Run G S (1000*m) f) (hn : 1000*m ≤ n)
    (hs : j+e < (S ∩ disk G (f n) j).card) (hl : j ≤ q) (hq : q+e ≤ 1000*m) :
    2*e*q ≤ 2*e*j + 5110*m^2 := by
  have grow := growth (g := fun r ↦ (disk G (f n) r).card) 1 e hl (by
    intro i hi hi'
    have h₀ := H.ball_cost (f n) (j := i) (by omega)
    have h₁ := H.persistent hf hn hs hi (by omega)
    omega)
  have hlo := H.ball_lower (hf.rich hn) (j := j) (by omega)
  have hhi := H.ball_upper (hf.rich hn) (j := q) (by omega)
  omega

lemma sparse {n j : ℕ} (hf : Run G S (1000*m) f) (hn : 1000*m ≤ n) (hj : j ≤ 420*m) :
    (S ∩ disk G (f n) j).card ≤ j + 5*m := by
  by_contra! h
  have hc := H.accumulated hf hn h (q := 995*m) (by omega) (by omega)
  have hm := H.scale
  nlinarith only [hc, hm, Nat.mul_le_mul_right m hj]

lemma sparse_outer {n j : ℕ} (hf : Run G S (1000*m) f) (hn : 1000*m ≤ n) (hj : j ≤ 854*m) :
    (S ∩ disk G (f n) j).card ≤ j + 21*m := by
  by_contra! h
  have hc := H.accumulated hf hn h (q := 979*m) (by omega) (by omega)
  have hm := H.scale
  nlinarith only [hc, hm, Nat.mul_le_mul_right m hj]

end Small

end TruthMines.Results.OddGirthOrder
