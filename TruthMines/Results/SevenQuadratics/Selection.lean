module

public import TruthMines.Results.SevenQuadratics.TripleUpper
public import TruthMines.Results.SevenQuadratics.Labels

/-!
# Simultaneously selecting the five projected difference sets

The multiplicity of each observation is bounded using just one of the
other four. This permits successive restrictions to dense subgraphs
without a regularity assumption on the distribution of the labels.
-/

@[expose] public section

open Finset
open scoped Classical Pointwise
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {q K : ℕ} [NeZero q] {Q : Form} {E : Finset (Param (ZMod q))}

structure Concentrated (Q : Form) (E : Finset (Param (ZMod q))) (K : ℕ) : Prop where
  height : Q.height ≤ K
  divisors : #q.divisors ≤ K
  valid : ∀ p ∈ E, Q.good p
  thin : ∀ i, Thin (records Q E i) (K ^ 2)
  energy : ∀ i, ∀ T ⊆ E, ∃ W : Finset (Plane (ZMod q)), #W ≤ K^6 * q ∧
    #T ^ 2 ≤ K^3 * ∑ x ∈ T, #{y ∈ T | Q.obs i y - Q.obs i x ∈ W}

lemma Concentrated.mult (hQ : Q.Generic) (h : Concentrated Q E K) (i : I)
    {T : Finset (Param (ZMod q))} (ht : T ⊆ E) (a : Plane (ZMod q)) :
    #{x ∈ T | Q.obs i x = a} ≤ K^5 * q := by
  obtain ⟨j,hij⟩ := exists_ne i
  calc
    _ ≤ K^2 * Q.height^2 * #q.divisors * q :=
      one_fiber hQ hij.symm (fun p hp ↦ h.valid _ (ht (mem_filter.mp hp).1)) a
        (fun p hp ↦ (mem_filter.mp hp).2) (h.thin j)
        (fun p hp ↦ mem_image_of_mem (Q.obs j) (ht (mem_filter.mp hp).1))
    _ ≤ K^2 * K^2 * K * q := by
      have := h.height
      have := h.divisors
      gcongr
    _ = _ := by ring

lemma Concentrated.select (hQ : Q.Generic) (h : Concentrated Q E K)
    (hE : E.Nonempty) (J : Finset I) :
    ∃ T ⊆ E, #E ≤ K^(5 * #J) * #T ∧
      ∀ i ∈ J, #(records Q T i - records Q T i) * #T ^ 3 ≤ K ^ 66 * q ^ 7 := by
  have hk := (height_two Q).trans h.height
  induction J using Finset.induction_on with
  | empty => exact ⟨E,Subset.refl _, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨T,ht,hl,hd⟩ := ih
    obtain ⟨W,hw,he⟩ := h.energy i T ht
    let B (x) := T.filter fun y ↦ Q.obs i y - Q.obs i x ∈ W
    have hne : T.Nonempty := card_pos.mp
      (Nat.pos_of_mul_pos_left ((card_pos.mpr hE).trans_le hl))
    obtain ⟨F,hF,hc,hb⟩ := Paths.extract (B := B) hne (fun _ _ ↦ filter_subset _ _)
      he (Q.obs i) (h.mult hQ i ht) (W := W) (fun _ _ _ hy ↦ (mem_filter.mp hy).2)
    refine ⟨F,hF.trans ht,hl.trans ?_,?_⟩
    · have h4 : 4 ≤ K^2 := Nat.pow_le_pow_left hk 2
      calc
        _ ≤ K^(5 * #J) * (4 * K^3 * #F) := Nat.mul_le_mul_left _ hc
        _ ≤ K^(5 * #J) * (K^2 * K^3 * #F) := by gcongr
        _ = _ := by rw [card_insert_of_notMem hi, Nat.mul_add, pow_add]; ring
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · have hh : 4096 ≤ K^12 := Nat.pow_le_pow_left hk 12
      calc
        _ ≤ #(F.image (Q.obs j) - F.image (Q.obs j)) * #T^3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card hF) _)
        _ ≤ _ := hb
        _ ≤ K^12 * (K^3)^5 * (K^5*q)^3 * (K^6*q)^4 := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (hd j hj)
      exact Nat.mul_le_mul (card_le_card (sub_subset_sub (image_subset_image hF)
        (image_subset_image hF))) (Nat.pow_le_pow_left (card_le_card hF) _)

def concentrationExp (Q : Form) := 144 * (9 * spreadExp Q)

/-- The graph extraction and the rank-one obstruction together. -/
theorem concentration_bound (hQ : Q.Generic) (h : Concentrated Q E K)
    (hc : Capped E (K*q)) (he : q^2 ≤ K * #E) :
    q ≤ K ^ concentrationExp Q := by
  have hk := (height_two Q).trans h.height
  have hp : 0 < K := by omega
  have hq := NeZero.pos q
  have hE := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hq 2).trans_le he))
  obtain ⟨T,ht,hl,hd⟩ := h.select hQ hE univ
  have hT : q^2 ≤ K^26 * #T := by
    have hh : #E ≤ K^25 * #T := by simpa [I] using hl
    exact he.trans ((Nat.mul_le_mul_left _ hh).trans_eq (by ring))
  have h144 : K ≤ K^144 := Nat.le_self_pow (by decide) _
  unfold concentrationExp
  rw [pow_mul]
  apply projection_obstruction hQ (fun p hp ↦ h.valid p (ht hp)) (h.height.trans h144)
    (h.divisors.trans h144) (hc.mono ht (Nat.mul_le_mul_right _ h144))
    (hT.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))))
  intro i
  refine ⟨(h.thin i).mono (image_subset_image ht) (Nat.pow_le_pow_right hp (by decide)), ?_, ?_⟩
  · have hm : #T ≤ K^5*q * #(records Q T i) :=
      card_le_mul_card_image T _ fun a _ ↦ h.mult hQ i ht a
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ = q^2 := by ring
      _ ≤ K^26 * (K^5*q * #(records Q T i)) := hT.trans (Nat.mul_le_mul_left _ hm)
      _ = K^31 * #(records Q T i) * q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right hp (by decide)))
  · let d := #(records Q T i - records Q T i)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hq 6)
    calc
      d * q^6 = d * (q^2)^3 := by ring
      _ ≤ d * (K^26 * #T)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _)
      _ = K^78 * (d * #T^3) := by ring
      _ ≤ K^78 * (K^66 * q^7) := Nat.mul_le_mul_left _ (hd i (mem_univ i))
      _ = _ := by ring

end TruthMines.Results.SevenQuadratics
