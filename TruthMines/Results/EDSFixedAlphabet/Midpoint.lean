module

public import TruthMines.Results.EDSFixedAlphabet.LayerSums
public import TruthMines.Results.EDSFixedAlphabet.TransposeSplice

/-!
# Midpoint assembly

A strict mean-based majority in a subset layer meets a strict majority
in its complementary layer. The final splice uses only real literals.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.Midpoint

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet.LayerSums
open TruthMines.Results.EDSFixedAlphabet

variable {Ω : Type*} [DecidableEq Ω]

/-- Strict finite Markov bound with a non-strict cutoff 2C. -/
theorem majority_of_mean (X : Finset Ω) (hX : X.Nonempty) (f : Ω → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ x ∈ X, 0 ≤ f x)
    (hMean : (∑ x ∈ X, f x) ≤ C*(X.card : ℝ)) :
    X.card < 2*(X.filter (fun x => f x ≤ 2*C)).card := by
  classical
  let G := X.filter (fun x => f x ≤ 2*C)
  let B := X \ G
  have hG : G ⊆ X := Finset.filter_subset _ _
  have hsplit : B.card+G.card = X.card := Finset.card_sdiff_add_card_eq_card hG
  change X.card < 2*G.card
  by_contra! h
  have hB : X.card ≤ 2*B.card := by omega
  have hBP : B.Nonempty := Finset.card_pos.mp (by
    have hx := Finset.card_pos.mpr hX
    omega)
  have hgt (x : Ω) (hx : x ∈ B) : 2*C < f x := by
    apply lt_of_not_ge
    intro h'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h'⟩)
  have hstrict : ((B.card : ℝ)*(2*C)) < ∑ x ∈ B, f x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    obtain ⟨x,hx⟩ := hBP
    exact Finset.sum_lt_sum (fun y hy => (hgt y hy).le) ⟨x,hx,hgt x hx⟩
  have hsum : (∑ x ∈ B, f x) ≤ ∑ x ∈ X, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x hx _ => hf x hx)
  have hbr : (X.card : ℝ) ≤ 2*(B.card : ℝ) := by exact_mod_cast hB
  linarith [mul_le_mul_of_nonneg_left hbr hC]

private theorem complement_involution (X S : Finset Ω) (h : S ⊆ X) :
    X \ (X \ S) = S := by
  ext z
  constructor
  · intro hz
    by_contra hn
    exact (Finset.mem_sdiff.mp hz).2
      (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1,hn⟩)
  · intro hz
    exact Finset.mem_sdiff.mpr ⟨h hz, fun h' => (Finset.mem_sdiff.mp h').2 hz⟩

/-- Complementation transfers a strict majority of the opposite layer. -/
theorem complement_majorities (X : Finset Ω) (t : ℕ) (ht : t ≤ X.card)
    (B C : Finset (Finset Ω)) (hB : B ⊆ X.powersetCard t)
    (hC : C ⊆ X.powersetCard (X.card-t))
    (hmB : (X.powersetCard t).card < 2*B.card)
    (hmC : (X.powersetCard (X.card-t)).card < 2*C.card) :
    ∃ S ∈ B, X \ S ∈ C := by
  let C' := C.image (fun S => X \ S)
  have hInj : Set.InjOn (fun S : Finset Ω => X \ S) C := by
    intro a ha b hb he
    have hA := (Finset.mem_powersetCard.mp (hC ha)).1
    have hB' := (Finset.mem_powersetCard.mp (hC hb)).1
    change X \ a = X \ b at he
    rw [← complement_involution X a hA, ← complement_involution X b hB', he]
  have hcard : C'.card = C.card := Finset.card_image_of_injOn hInj
  have hsub : C' ⊆ X.powersetCard t := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hS
    have h := Finset.mem_powersetCard.mp (hC hT)
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset h.1,h.2]; omega⟩
  have hL : (X.powersetCard (X.card-t)).card = (X.powersetCard t).card := by
    simp only [Finset.card_powersetCard]
    exact Nat.choose_symm ht
  rw [hL, ← hcard] at hmC
  obtain ⟨S,hS,hS'⟩ := strict_majorities_intersect _ B C' hB hsub hmB hmC
  obtain ⟨T,hT,hEq⟩ := Finset.mem_image.mp hS'
  refine ⟨S,hS,?_⟩
  rw [← hEq, complement_involution X T (Finset.mem_powersetCard.mp (hC hT)).1]
  exact hT


/-- The two complementary layer means suffice for a true mortal
word: the transpose is only used to choose its reversed prefix. -/
theorem median_splice {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (F T : α → Q → Option Q)
    (transpose : ∀ (a : α) (x y : Q), F a x = some y ↔ T a y = some x)
    (t : ℕ) (ht : t ≤ Fintype.card Q)
    (costF costT : Finset Q → ℝ) (Cf Ct : ℝ)
    (hf0 : 0 ≤ Cf) (ht0 : 0 ≤ Ct)
    (hf : ∀ S ∈ (Finset.univ : Finset Q).powersetCard t,
      0 ≤ costF S ∧ ∃ w : List α,
        (∀ q ∈ S, runPartial F w (some q) = none) ∧ (w.length : ℝ) ≤ costF S)
    (htr : ∀ S ∈ (Finset.univ : Finset Q).powersetCard (Fintype.card Q-t),
      0 ≤ costT S ∧ ∃ w : List α,
        (∀ q ∈ S, runPartial T w (some q) = none) ∧ (w.length : ℝ) ≤ costT S)
    (havgF : (∑ S ∈ (Finset.univ : Finset Q).powersetCard t, costF S) ≤
      Cf * (((Finset.univ : Finset Q).powersetCard t).card : ℝ))
    (havgT : (∑ S ∈ (Finset.univ : Finset Q).powersetCard (Fintype.card Q-t), costT S) ≤
      Ct * (((Finset.univ : Finset Q).powersetCard (Fintype.card Q-t)).card : ℝ)) :
    ∃ w : List α, (∀ q : Q, runPartial F w (some q) = none) ∧
      (w.length : ℝ) ≤ 2*(Cf+Ct) := by
  classical
  let X : Finset Q := Finset.univ
  let L := X.powersetCard t
  let K := X.powersetCard (X.card-t)
  let B := L.filter (fun S => costF S ≤ 2*Cf)
  let C := K.filter (fun S => costT S ≤ 2*Ct)
  have hx : X.card = Fintype.card Q := Finset.card_univ
  have ht' : t ≤ X.card := hx ▸ ht
  have hLn : L.Nonempty := Finset.powersetCard_nonempty.mpr ht'
  have hKn : K.Nonempty := Finset.powersetCard_nonempty.mpr (Nat.sub_le _ _)
  have htr' : ∀ S ∈ K, 0 ≤ costT S ∧ ∃ w : List α,
      (∀ q ∈ S, runPartial T w (some q) = none) ∧ (w.length : ℝ) ≤ costT S := by
    intro S hS
    change S ∈ X.powersetCard (X.card-t) at hS
    rw [hx] at hS
    exact htr S hS
  have hAvgT' : (∑ S ∈ K, costT S) ≤ Ct * (K.card : ℝ) := by
    unfold K
    rw [hx]
    exact havgT
  have hmB : L.card < 2*B.card := majority_of_mean L hLn costF Cf hf0
    (fun S hS => (hf S hS).1) havgF
  have hmC : K.card < 2*C.card := majority_of_mean K hKn costT Ct ht0
    (fun S hS => (htr' S hS).1) hAvgT'
  obtain ⟨S,hS,hCS⟩ := complement_majorities X t ht' B C (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hmB hmC
  have a := Finset.mem_filter.mp hS
  have b := Finset.mem_filter.mp hCS
  obtain ⟨v,hv,hvlen⟩ := (hf S a.1).2
  obtain ⟨u,hu,hulen⟩ := (htr' (X \ S) b.1).2
  refine ⟨u.reverse ++ v,?_,?_⟩
  · intro q
    apply reverse_splice F T transpose (S : Set Q) u v _ _ q
    · intro x hxS
      exact hu x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,hxS⟩)
    · exact hv
  · simp only [List.length_append,List.length_reverse,Nat.cast_add]
    linarith [a.2,b.2]

end TruthMines.Results.EDSFixedAlphabet.Midpoint
