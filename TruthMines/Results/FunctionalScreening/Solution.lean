module

public import TruthMines.Results.FunctionalScreening.Statement
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace TruthMines.Results.FunctionalScreening

open Finset MvPolynomial
open scoped Classical

section Projection

variable {K σ : Type} [CommRing K]

private theorem delta (S U : Finset σ) (c : K) :
    mixed S (fun T => if U ⊆ T then c else 0) =
      if U = S then c else 0 := by
  unfold mixed
  by_cases he : U = S
  · subst U
    rw [ite_eq_left rfl, sum_eq_single_of_mem S (mem_powerset.mpr (Subset.rfl))]
    · simp
    · intro T hT hne
      have ht : ¬S ⊆ T := fun h => hne (Subset.antisymm (mem_powerset.mp hT) h)
      simp [ht]
  rw [ite_eq_right he]
  by_cases hu : U ⊆ S
  · obtain ⟨i, hi, hni⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hu, he⟩)
    let D := S.erase i
    have h : i ∉ D := by simp [D]
    have hS : S = insert i D := (insert_erase hi).symm
    rw [hS, sum_powerset_insert h, ← sum_add_distrib]
    apply sum_eq_zero
    intro T ht
    have ht' : T ⊆ D := mem_powerset.mp ht
    have hnt : i ∉ T := fun hm => h (ht' hm)
    have hu' : U ⊆ insert i T ↔ U ⊆ T := by
      constructor
      · intro hs j hj
        exact (mem_insert.mp (hs hj)).resolve_left (by rintro rfl; contradiction)
      · intro hs
        exact hs.trans (subset_insert _ _)
    have hcard := card_le_card ht'
    simp only [hu']
    rw [card_insert_of_notMem h, card_insert_of_notMem hnt,
      show D.card + 1 - T.card = D.card - T.card + 1 by omega,
      show D.card + 1 - (T.card + 1) = D.card - T.card by omega, pow_succ]
    ring
  · apply sum_eq_zero
    intro T ht
    have h : ¬U ⊆ T := fun h => hu (h.trans (mem_powerset.mp ht))
    simp [h]

private theorem mixed_sum {E : Type} (s : Finset E) (S : Finset σ)
    (U : E → Finset σ) (c : E → K) :
    mixed S (fun T => ∑ e ∈ s, if U e ⊆ T then c e else 0) =
      ∑ e ∈ s, if U e = S then c e else 0 := by
  unfold mixed
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => delta S (U e) (c e)

private theorem bool_monomial (a : σ →₀ ℕ) (c : K) (T : Finset σ) :
    eval (fun i => if i ∈ T then (1 : K) else 0) (monomial a c) =
      if a.support ⊆ T then c else 0 := by
  rw [eval_monomial, Finsupp.prod]
  split
  next hs =>
    rw [prod_eq_one (fun i hi => by simp [hs hi]), mul_one]
  next hs =>
    obtain ⟨i, hi, hn⟩ := not_subset.mp hs
    rw [prod_eq_zero hi (by simp [hn, zero_pow (Finsupp.mem_support_iff.mp hi)]), mul_zero]

public theorem projection : Claim.projection := by
  intro K σ _ S P
  have h (T : Finset σ) :
      eval (fun i => if i ∈ T then (1 : K) else 0) P =
      ∑ a ∈ P.support, if a.support ⊆ T then P.coeff a else 0 := by
    conv_lhs => rw [P.as_sum, map_sum]
    exact sum_congr rfl fun a _ => bool_monomial a _ _
  simp_rw [h]
  exact mixed_sum P.support S Finsupp.support P.coeff

public theorem slicing : Claim.slicing := by
  intro K σ E _ _ D h U c hU
  simp_rw [mixed_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have hu : U e ∈ D.powerset.filter (fun S => S.card ≤ h) :=
    mem_filter.mpr ⟨mem_powerset.mpr (hU e).1, (hU e).2⟩
  simp [sum_ite_eq, hu]

end Projection

private theorem sum_boole_nat {σ : Type} (D : Finset σ) (p : σ → Prop) [DecidablePred p] :
    (∑ i ∈ D, if p i then 1 else 0 : ℕ) = (D.filter p).card := by
  rw [sum_boole, Nat.cast_id]

public theorem incidences : Claim.incidences := by
  intro σ I _ D h a b ha hc hab
  have he : ∑ i ∈ D, (a i - 1) ≤ h := by
    have hv : ∑ i ∈ D, ((a i - 1) + 1) = ∑ i ∈ D, a i :=
      sum_congr rfl fun i hi => Nat.sub_add_cancel (ha i hi)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hv
    omega
  constructor
  · rw [← sum_boole_nat]
    exact (sum_le_sum (fun i _ => by split <;> omega)).trans he
  · simp_rw [← sum_boole_nat]
    rw [sum_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 he)
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    by_cases h1 : 1 < a i
    · calc
        _ ≤ ∑ j, b j i := sum_le_sum fun j _ => by split <;> omega
        _ = _ := hab i hi
        _ ≤ _ := by omega
    · simp [h1]

public theorem localScreen : Claim.localScreen := by
  intro G L E _ _ _ _ q k bad pass hq hk hp
  let p (e : E) (i : G) (l : L) : ℕ := if pass e i l then 1 else 0
  have hs (e : E) (i : G) :
      (∑ l, p e i l) * (if i ∈ bad e then q else 1) ≤ Fintype.card L := by
    unfold p
    rw [sum_boole, Nat.cast_id]
    split
    next hi => exact hp e i hi
    next => rw [mul_one]; exact card_le_univ _
  have he (e : E) :
      (∑ l : G → L, if ∀ i, pass e i (l i) then 1 else 0) * q ^ k ≤
        Fintype.card (G → L) := by
    have hid (l : G → L) :
        (if ∀ i, pass e i (l i) then 1 else 0 : ℕ) = ∏ i, p e i (l i) := by
      simp [p, Fintype.prod_ite_zero]
    simp_rw [hid]
    rw [← Fintype.prod_sum (p e)]
    have hs' := Finset.prod_le_prod (s := univ) (fun i _ => hs e i)
    rw [prod_mul_distrib, Fintype.prod_ite_mem, prod_const, prod_const,
      card_univ] at hs'
    rw [Fintype.card_fun]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (hk e))).trans hs'
  have h : (∑ l : G → L, (univ.filter (fun e => ∀ i, pass e i (l i))).card * q ^ k)
      ≤ ∑ _l : G → L, Fintype.card E := by
    have hc (l : G → L) : (univ.filter (fun e => ∀ i, pass e i (l i))).card =
        ∑ e, if ∀ i, pass e i (l i) then 1 else 0 := by rw [sum_boole, Nat.cast_id]
    simp_rw [hc]
    rw [← sum_mul, sum_comm, sum_mul]
    refine le_trans (sum_le_sum fun e _ => he e) ?_
    simp [mul_comm]
  obtain ⟨l, _, hl⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨l, hl⟩

private theorem clip_cost (x z T : ℝ) (h : |x| ≤ 1) (ht : 0 ≤ T) :
    x * z ≤ x * (min T (max (-T) z) + T) - x * T + max (|z| - T) 0 := by
  have hv : |z - min T (max (-T) z)| ≤ max (|z| - T) 0 := by
    rcases le_total z (-T) with h₁|h₁
    · rw [max_eq_left h₁, min_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      exact le_trans (by linarith : -(z - -T) ≤ -z - T) (le_max_left _ _)
    rw [max_eq_right h₁]
    rcases le_total T z with h₂|h₂
    · rw [min_eq_left h₂, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact le_max_left _ _
    · rw [min_eq_right h₂, sub_self, abs_zero]
      exact le_max_right _ _
  have hm : x * (z - min T (max (-T) z)) ≤ max (|z| - T) 0 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans hv
  linarith

public theorem clipping : Claim.clipping := by
  intro n x z T δ ρ ht hx hz hδ hρ
  let g (i : ℕ) := min T (max (-T) (z i)) + T
  have hp : 0 ≤ g := by
    intro i
    change 0 ≤ min T (max (-T) (z i)) + T
    have : -T ≤ min T (max (-T) (z i)) := le_min (by linarith) (le_max_left _ _)
    linarith
  have hg : AntitoneOn g (Set.Iio n) := by
    intro i hi j hj hij
    exact add_le_add_left (min_le_min le_rfl (max_le_max le_rfl (hz hi hj hij))) _
  have hd : 0 ≤ δ := by simpa using hδ 0 n.zero_le
  have hu : g 0 ≤ 2 * T := by
    unfold g
    linarith [min_le_left T (max (-T) (z 0))]
  have hs := (sum_mul_le_mul_of_sum_range_le hδ hp hg).trans
    (mul_le_mul_of_nonneg_left hu hd)
  refine le_trans (sum_le_sum (s := range n) fun i hi =>
    clip_cost (x i) (z i) T (hx i (mem_range.mp hi)) ht) ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul]
  unfold g at hs
  linarith only [hs, mul_le_mul_of_nonneg_right hρ ht]

section Anchors

variable {K σ G W : Type} [CommRing K]

private theorem inversion (D : Finset σ) (f : Finset σ → K) :
    ∑ S ∈ D.powerset, mixed S f = f D := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [mixed]
  | @insert i D hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun S => mixed S (fun J => f (insert i J))) ?_).trans
      (ih (fun J => f (insert i J)))
    intro S hS
    have hni : i ∉ S := notMem_mono (mem_powerset.mp hS) hi
    unfold mixed
    rw [sum_powerset_insert hni, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro J hJ
    have hnj : i ∉ J := notMem_mono (mem_powerset.mp hJ) hni
    have hj := card_le_card (mem_powerset.mp hJ)
    rw [card_insert_of_notMem hni, card_insert_of_notMem hnj,
      show S.card + 1 - J.card = S.card - J.card + 1 by omega,
      show S.card + 1 - (J.card + 1) = S.card - J.card by omega, pow_succ]
    ring

/-- Count through a sum even when terms can cancel. -/
private theorem hits_le_sum {I : Type} (C : Finset W) (D : Finset I)
    (A : W → K) (F : I → W → K)
    (h : ∀ x, (∀ i ∈ D, F i x = 0) → A x = 0) :
    hits C A ≤ ∑ i ∈ D, hits C (F i) := by
  unfold hits
  simp_rw [← sum_boole_nat]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hx : A x = 0
  · simp [hx]
  · obtain ⟨i, hi, hn⟩ := not_forall₂.mp (mt (h x) hx)
    exact le_trans (le_of_eq (by simp [hx, hn])) (single_le_sum (f :=
      fun i => if F i x ≠ 0 then 1 else (0 : ℕ)) (fun _ _ => Nat.zero_le _) hi)

private def swapLetters (J : Finset σ) :
    ((σ → G) × (σ → G)) ≃ ((σ → G) × (σ → G)) where
  toFun p := (hybrid J p.1 p.2, hybrid J p.2 p.1)
  invFun p := (hybrid J p.1 p.2, hybrid J p.2 p.1)
  left_inv p := by
    ext i <;> by_cases hi : i ∈ J <;> simp [hybrid, hi]
  right_inv p := by
    ext i <;> by_cases hi : i ∈ J <;> simp [hybrid, hi]

variable [Fintype σ] [Fintype G]

private theorem hybrid_count (A : (σ → G) → K) (J : Finset σ) :
    (∑ z, hits univ (fun x => A (hybrid J x z))) =
    Fintype.card (σ → G) * hits univ A := by
  rw [← smul_eq_mul, ← card_univ, ← sum_const]
  unfold hits
  simp_rw [← sum_boole_nat]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun _ x =>
      if A x ≠ 0 then 1 else (0 : ℕ))]
  have he := Fintype.sum_equiv (swapLetters (G := G) J)
    (fun p => if A (hybrid J p.1 p.2) ≠ 0 then 1 else (0 : ℕ))
    (fun p => if A p.1 ≠ 0 then 1 else (0 : ℕ)) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using he

private theorem total_count (A : (σ → G) → K) :
    (∑ z, ∑ S ∈ (univ : Finset σ).powerset, hits univ (component A S z)) ≤
      ∑ _z : σ → G, 3 ^ Fintype.card σ * hits univ A := by
  have hc (z : σ → G) (S : Finset σ) :
      hits univ (component A S z) ≤
        ∑ J ∈ S.powerset, hits univ (fun x => A (hybrid J x z)) := by
    refine hits_le_sum _ _ _ (fun J x => A (hybrid J x z)) ?_
    intro x h
    exact sum_eq_zero fun J hJ => mul_eq_zero_of_right _ (h J hJ)
  rw [sum_comm]
  refine le_trans (sum_le_sum fun S _ => sum_le_sum fun z _ => hc z S) ?_
  have hv (S : Finset σ) :
      (∑ z, ∑ J ∈ S.powerset, hits univ (fun x => A (hybrid J x z))) =
      2 ^ S.card * (Fintype.card (σ → G) * hits univ A) := by
    rw [sum_comm]
    simp_rw [hybrid_count]
    rw [sum_const, card_powerset, smul_eq_mul]
  simp_rw [hv]
  have hp : (∑ S ∈ (univ : Finset σ).powerset, (2 : ℕ) ^ S.card) =
      3 ^ Fintype.card σ := by
    simpa using (prod_one_add (f := fun _ : σ => (2 : ℕ)) univ).symm
  rw [← sum_mul, hp, sum_const, card_univ, smul_eq_mul]
  exact le_of_eq (by ring)

public theorem anchor : Claim.anchor := by
  intro σ G K _ _ _ _ C A
  obtain ⟨z, _, hz⟩ := exists_le_of_sum_le univ_nonempty (total_count A)
  let D := (univ : Finset σ).powerset
  have hd : D.Nonempty := powerset_nonempty _
  obtain ⟨S, hs, hm⟩ := exists_max_image D (fun S => hits C (component A S z)) hd
  refine ⟨z, S, ?_, ?_, ?_⟩
  · have hc : hits C A ≤ ∑ T ∈ D, hits C (component A T z) := by
      refine hits_le_sum _ _ _ _ ?_
      intro x h
      have hi := inversion (univ : Finset σ) (fun J => A (hybrid J x z))
      have he : hybrid univ x z = x := funext fun i => by simp [hybrid]
      rw [he] at hi
      exact hi.symm.trans (sum_eq_zero fun T hT => h T hT)
    refine (hc.trans (sum_le_sum (fun T ht => hm T ht))).trans ?_
    simp [D]
  · exact (single_le_sum (fun _ _ => Nat.zero_le _) hs).trans hz
  · intro x y hxy
    apply sum_congr rfl
    intro J hJ
    have he : hybrid J x z = hybrid J y z := by
      funext i
      by_cases hi : i ∈ J
      · simp [hybrid, hi, hxy i (mem_powerset.mp hJ hi)]
      · simp [hybrid, hi]
    simp [he]

end Anchors

end TruthMines.Results.FunctionalScreening
