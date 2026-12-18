module

public import TruthMines.BlackwellPerfect.Budget
public import TruthMines.BinaryMultiplyingChannel.Protocol

/-!
# Lower bound on the overlap of two path amplitudes

Fix both local input histories and the public output history. The
remaining message pairs form a rectangle. If decoding is perfect
throughout this rectangle, the induction hypothesis applies to each
of its four children. This step uses correctness on every pair.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical

open Converse (freq freq_nonneg freq_le sum_bits sum_parts part group extend group_extend)

variable {A B I J : Type} [Fintype A] [Fintype B]

def Overlap (n : ℕ) (i : A → I) (j : B → J) (f : A → B → B) (g : A → B → A)
    (L : A → B → ℝ) (R : B → A → ℝ) : Prop :=
  ∀ h k, (∀ a ∈ group i h, ∀ b ∈ group j k, f a b = b ∧ g a b = a) →
    mass (group i h).card * mass (group j k).card * base^n ≤
      ∑ a ∈ group i h, ∑ b ∈ group j k, L a b * R b a

private theorem overlap_stop (i : A → I) (j : B → J) (f : A → B) (g : B → A) :
    Overlap 0 i j (fun a _ ↦ f a) (fun _ b ↦ g b) (fun _ _ ↦ 1) (fun _ _ ↦ 1) := by
  intro h k he
  rcases (group i h).eq_empty_or_nonempty with h₀ | ⟨a,ha⟩
  · simp [h₀]
  rcases (group j k).eq_empty_or_nonempty with h₀ | ⟨b,hb⟩
  · simp [h₀]
  have h₁ : group i h = {a} := eq_singleton_iff_unique_mem.mpr
    ⟨ha,fun c hc ↦ (he c hc b hb).2.symm.trans (he a ha b hb).2⟩
  have h₂ : group j k = {b} := eq_singleton_iff_unique_mem.mpr
    ⟨hb,fun c hc ↦ (he a ha c hc).1.symm.trans (he a ha b hb).1⟩
  simp [h₁,h₂]

private theorem listen_nonneg (rule : Rule) (x : Fraction) (d e : Bool) :
    0 ≤ listen (rule.predict x) d e := by
  unfold listen
  split
  · exact rule.nonneg ..
  · exact zero_le_one

private theorem overlap_next (rule : Rule) {n : ℕ} (i : A → I) (j : B → J)
    (u : A → Bool) (v : B → Bool) (f : Bool → A → B → B) (g : Bool → A → B → A)
    (L : Bool → A → B → ℝ) (R : Bool → B → A → ℝ)
    (ih : ∀ d, Overlap n (extend i u) (extend j v) (f d) (g d) (L d) (R d)) :
    Overlap (n+1) i j (fun a b ↦ f (u a && v b) a b) (fun a b ↦ g (u a && v b) a b)
      (path rule i u v L) (path rule j v u R) := by
  intro h k he
  let s := group i h
  let t := group j k
  let x := active i u h
  let y := active j v k
  let m := mass s.card * mass t.card * base^n
  have hm : 0 ≤ m := mul_nonneg
    (mul_nonneg (mass_nonneg (Nat.cast_nonneg _)) (mass_nonneg (Nat.cast_nonneg _)))
    (pow_nonneg base_pos.le _)
  rw [pow_succ,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (rule.bound x y) hm).trans ?_
  unfold stepFactor
  rw [mul_sum,sum_parts (group i h) u]
  apply sum_le_sum
  intro d _
  rw [mul_sum]
  have hr (a : A) := sum_parts t v (fun b ↦ path rule i u v L a b * path rule j v u R b a)
  change _ ≤ ∑ a ∈ part s u d, ∑ b ∈ t, _
  simp_rw [hr]
  rw [sum_comm (s := part s u d)]
  apply sum_le_sum
  intro e _
  have hh := ih (d && e) (h,d) (k,e)
  rw [group_extend,group_extend] at hh
  have hchild := hh (by
    intro a ha b hb
    obtain ⟨ha,hua⟩ := mem_filter.mp ha
    obtain ⟨hb,hvb⟩ := mem_filter.mp hb
    simpa only [hua,hvb] using he a ha b hb)
  let c := listen (rule.predict x) d e * listen (rule.predict y) e d
  have hc : 0 ≤ c := mul_nonneg (listen_nonneg ..) (listen_nonneg ..)
  calc
    _ = c * (mass (part s u d).card * mass (part t v e).card * base^n) := by
      rw [mass_part,mass_part]
      unfold m c x y active s t
      ring
    _ ≤ c * ∑ a ∈ part s u d, ∑ b ∈ part t v e, L (d && e) a b * R (d && e) b a :=
      mul_le_mul_of_nonneg_left hchild hc
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      obtain ⟨ha,hua⟩ := mem_filter.mp ha
      obtain ⟨hb,hvb⟩ := mem_filter.mp hb
      have hi : i a = h := (mem_filter.mp ha).2
      have hj : j b = k := (mem_filter.mp hb).2
      simp only [path,hi,hj,hua,hvb,Bool.and_comm e d,c,x,y]
      ring

theorem paths (rule : Rule) {n : ℕ} {f : A → B → B} {g : A → B → A}
    (talk : Talk n f g) (i : A → I) (j : B → J) :
    ∃ (L : A → B → ℝ) (R : B → A → ℝ), Budget f L ∧ Budget (fun b a ↦ g a b) R ∧
      Overlap n i j f g L R := by
  induction talk generalizing I J with
  | done f g => exact ⟨_,_,budget_stop f,budget_stop g,overlap_stop i j f g⟩
  | send u v f g _ ih =>
    choose L R hl hr ho using fun d ↦ ih d (extend i u) (extend j v)
    refine ⟨_,_,budget_step rule i u v f L hl,?_,overlap_next rule i j u v f g L R ho⟩
    simpa only [Bool.and_comm] using budget_step rule j v u (fun d b a ↦ g d a b) R hr


end TruthMines.BMC.Perfect
