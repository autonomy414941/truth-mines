module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.LayerSums

open scoped BigOperators

variable {Ω : Type*} [DecidableEq Ω]

/-- In a finite layer, a mean-zero increment bounded above by one
has restricted sum bounded below by minus the complementary size. -/
theorem restricted_sum_lower (X T : Finset Ω) (hTX : T ⊆ X) (delta : Ω → ℝ)
    (hzero : ∑ z ∈ X, delta z = 0) (hupper : ∀ z ∈ X, delta z ≤ 1) :
    -((X \ T).card : ℝ) ≤ ∑ z ∈ T, delta z := by
  have hsplit := Finset.sum_sdiff hTX (f := delta)
  have houtside : (∑ z ∈ X \ T, delta z) ≤ ((X \ T).card : ℝ) := by
    calc
      (∑ z ∈ X \ T, delta z) ≤ ∑ z ∈ X \ T, (1 : ℝ) :=
        Finset.sum_le_sum fun z hz => hupper z (Finset.mem_sdiff.mp hz).1
      _ = ((X \ T).card : ℝ) := by simp
  linarith

/-- The unnormalized grounding inequality. X is the whole j-layer,
T its sublayer containing the unused output. The three costs are
the completed predecessor, the full output and the output with the
unused point removed. -/
theorem grounding_sum (X T : Finset Ω) (hTX : T ⊆ X)
    (before after retained : Ω → ℝ)
    (hzero : ∑ z ∈ X, (before z - after z) = 0)
    (hupper : ∀ z ∈ X, before z - after z ≤ 1)
    (hstep : ∀ z ∈ T, before z ≤ 1 + retained z) :
    (∑ z ∈ T, (after z - retained z)) ≤ (X.card : ℝ) := by
  have h1 := restricted_sum_lower X T hTX (fun z => before z - after z) hzero hupper
  have h2 : (∑ z ∈ T, (before z - retained z)) ≤ (T.card : ℝ) := by
    calc
      (∑ z ∈ T, (before z - retained z)) ≤ ∑ z ∈ T, (1 : ℝ) :=
        Finset.sum_le_sum (fun z hz => by linarith [hstep z hz])
      _ = (T.card : ℝ) := by simp
  have hc : ((X \ T).card : ℝ) + (T.card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hTX
  calc
    (∑ z ∈ T, (after z - retained z)) =
      (∑ z ∈ T, (before z - retained z)) - (∑ z ∈ T, (before z - after z)) := by
        simp only [Finset.sum_sub_distrib]
        linarith
    _ ≤ (X.card : ℝ) := by linarith

/-- Double-count the incidences of the tracked path origins in a
layer of subsets; the layer itself need not be uniform for this sum. -/
theorem inclusion_sum (L : Finset (Finset Ω)) (U : Finset Ω)
    (f : Finset Ω → ℝ) :
    (∑ x ∈ U, ∑ S ∈ L, if x ∈ S then f S else 0) =
      ∑ S ∈ L, ((S ∩ U).card : ℝ) * f S := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm, nsmul_eq_mul]

/-- Zero total increment converts exclusion into minus inclusion. -/
theorem exclusion_sum (L : Finset (Finset Ω)) (U : Finset Ω)
    (f : Finset Ω → ℝ) (hzero : ∑ S ∈ L, f S = 0) :
    (∑ x ∈ U, ∑ S ∈ L, if x ∉ S then f S else 0) =
      -(∑ S ∈ L, ((S ∩ U).card : ℝ) * f S) := by
  rw [← inclusion_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have ha : (∑ S ∈ L, if x ∉ S then f S else 0) +
      (∑ S ∈ L, if x ∈ S then f S else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ S ∈ L, ((if x ∉ S then f S else 0) + (if x ∈ S then f S else 0))) =
          ∑ S ∈ L, f S := by
        apply Finset.sum_congr rfl
        intro S hS
        by_cases h : x ∈ S <;> simp [h]
      _ = 0 := hzero
  linarith

/-- Two strict majorities of a common finite ground set intersect. -/
theorem strict_majorities_intersect (X B C : Finset Ω)
    (hBX : B ⊆ X) (hCX : C ⊆ X)
    (hmB : X.card < 2 * B.card) (hmC : X.card < 2 * C.card) :
    ∃ z : Ω, z ∈ B ∧ z ∈ C := by
  by_contra! h
  have hzero : B ∩ C = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact h z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
  have hcard := Finset.card_union_add_card_inter B C
  have hsub : B ∪ C ⊆ X := Finset.union_subset hBX hCX
  have hle := Finset.card_le_card hsub
  rw [hzero, Finset.card_empty, Nat.add_zero] at hcard
  omega

/-- The exact incidence factor m/(j+1) for plus-marginals. -/
theorem grounded_layer_card (X : Finset Ω) (z : Ω) (hz : z ∈ X) (j : ℕ) :
    X.card * ((X.powersetCard (j+1)).filter (fun S => z ∈ S)).card =
      (j+1) * (X.powersetCard (j+1)).card := by
  have ht := Finset.card_filter_powersetCard_subset ({z} : Finset Ω) X (j+1)
    (Finset.singleton_subset_iff.mpr hz) (by simp)
  simp only [Finset.singleton_subset_iff, Finset.card_singleton, Nat.add_sub_cancel] at ht
  have hm0 : 0 < X.card := Finset.card_pos.mpr ⟨z,hz⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm0)
  rw [ht, Finset.card_powersetCard, hm, Nat.mul_comm (j+1)]
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using Nat.add_one_mul_choose_eq m j

/-- The normalized form of grounding on the sublayer containing z. -/
theorem grounded_average (X : Finset Ω) (z : Ω) (hz : z ∈ X) (j : ℕ)
    (hj : j+1 ≤ X.card) (before after retained : Finset Ω → ℝ)
    (hzero : ∑ S ∈ X.powersetCard (j+1), (before S - after S) = 0)
    (hupper : ∀ S ∈ X.powersetCard (j+1), before S - after S ≤ 1)
    (hstep : ∀ S ∈ (X.powersetCard (j+1)).filter (fun S => z ∈ S),
      before S ≤ 1 + retained S) :
    let T := (X.powersetCard (j+1)).filter (fun S => z ∈ S)
    (∑ S ∈ T, (after S - retained S)) / (T.card : ℝ) ≤ (X.card : ℝ) / (j+1 : ℕ) := by
  let L := X.powersetCard (j+1)
  let T := L.filter (fun S => z ∈ S)
  have hc := grounded_layer_card X z hz j
  change X.card * T.card = (j+1)*L.card at hc
  have hL : 0 < L.card := by
    change 0 < (X.powersetCard (j+1)).card
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hj
  have hT : 0 < T.card := by
    by_contra! ht
    have hh : T.card = 0 := Nat.le_zero.mp ht
    rw [hh, Nat.mul_zero] at hc
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) hL)) hc.symm
  have hcr : (X.card : ℝ) * (T.card : ℝ) = ((j+1 : ℕ) : ℝ) * (L.card : ℝ) := by
    exact_mod_cast hc
  have hG := grounding_sum L T (Finset.filter_subset _ _) before after retained
    hzero hupper hstep
  change (∑ S ∈ T, (after S - retained S)) / (T.card : ℝ) ≤
    (X.card : ℝ) / ((j+1 : ℕ) : ℝ)
  apply (div_le_div_iff₀ (by exact_mod_cast hT) (by exact_mod_cast (show 0 < j+1 by omega))).mpr
  rw [hcr]
  rw [mul_comm _ (L.card : ℝ)]
  exact mul_le_mul_of_nonneg_right hG (by positivity)


/-- Double-count the extensions across consecutive subset layers.
This is used both for telescoping and for a without-replacement
exponential moment recurrence. -/
theorem extension_sum {M : Type*} [AddCommMonoid M]
    (X : Finset Ω) (j : ℕ) (f : Finset Ω → M) :
    (∑ S ∈ X.powersetCard j, ∑ x ∈ X \ S, f (insert x S)) =
      (j+1) • ∑ T ∈ X.powersetCard (j+1), f T := by
  let U := (X.powersetCard j).sigma (fun S => X \ S)
  let V := (X.powersetCard (j+1)).sigma (fun T => T)
  have hb : (∑ p ∈ U, f (insert p.2 p.1)) = ∑ p ∈ V, f p.1 := by
    refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩)
      (fun p _ => ⟨p.1.erase p.2,p.2⟩) ?_ ?_ ?_ ?_ (by intros; rfl)
    · intro p hp
      have h := Finset.mem_sigma.mp hp
      have H := Finset.mem_powersetCard.mp h.1
      have hP := Finset.mem_sdiff.mp h.2
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hP.1 H.1, by rw [Finset.card_insert_of_notMem hP.2, H.2]⟩,
        Finset.mem_insert_self _ _⟩
    · intro p hp
      have h := Finset.mem_sigma.mp hp
      have H := Finset.mem_powersetCard.mp h.1
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_powersetCard.mpr
        ⟨(Finset.erase_subset _ _).trans H.1, by
          change (p.fst.erase p.snd).card = j
          have he := Finset.card_erase_add_one h.2
          omega⟩, Finset.mem_sdiff.mpr ⟨H.1 h.2, by simp⟩⟩
    · intro p hp
      cases p with
      | mk S x =>
        have hn := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2
        simp [Finset.erase_insert hn]
    · intro p hp
      cases p with
      | mk S x =>
        have hn := (Finset.mem_sigma.mp hp).2
        simp [Finset.insert_erase hn]
  calc
    _ = ∑ p ∈ U, f (insert p.2 p.1) := Finset.sum_sigma' _ _ _
    _ = ∑ p ∈ V, f p.1 := hb
    _ = ∑ T ∈ X.powersetCard (j+1), ∑ x ∈ T, f T := Finset.sum_sigma _ _ _
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2]

omit [DecidableEq Ω] in
/-- Oppositely ordered traits have nonpositive covariance under
a uniform finite law, in an unnormalized form. -/
theorem opposite_covariance (X : Finset Ω) (f g : Ω → ℝ)
    (hopp : ∀ a ∈ X, ∀ b ∈ X, (f a-f b)*(g a-g b) ≤ 0) :
    (X.card : ℝ) * (∑ a ∈ X, f a*g a) ≤ (∑ a ∈ X, f a)*(∑ b ∈ X, g b) := by
  have hn : (∑ a ∈ X, ∑ b ∈ X, (f a-f b)*(g a-g b)) ≤ 0 :=
    Finset.sum_nonpos fun a ha => Finset.sum_nonpos fun b hb => hopp a ha b hb
  have h₁ : (∑ a ∈ X, ∑ _b ∈ X, f a*g a) = (X.card : ℝ)*∑ a ∈ X, f a*g a := by
    simp [Finset.mul_sum, nsmul_eq_mul]
  have h₂ : (∑ a ∈ X, ∑ b ∈ X, f a*g b) = (∑ a ∈ X, f a)*(∑ b ∈ X, g b) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h₃ : (∑ a ∈ X, ∑ b ∈ X, f b*g a) = (∑ a ∈ X, f a)*(∑ b ∈ X, g b) := by
    rw [Finset.sum_comm]
    exact h₂
  have h₄ : (∑ _a ∈ X, ∑ b ∈ X, f b*g b) = (X.card : ℝ)*∑ b ∈ X, f b*g b := by
    simp [nsmul_eq_mul]
  have he : (∑ a ∈ X, ∑ b ∈ X, (f a-f b)*(g a-g b)) =
      2*((X.card : ℝ)*(∑ a ∈ X, f a*g a) - (∑ a ∈ X, f a)*(∑ b ∈ X, g b)) := by
    calc
      _ = ∑ a ∈ X, ∑ b ∈ X, (f a*g a - f a*g b - f b*g a + f b*g b) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁,h₂,h₃,h₄]
        ring
  rw [he] at hn
  linarith


/-- The exact first moment of the intersection size; no division,
so it also covers the empty layer. -/
theorem total_inter_counts (X U : Finset Ω) (hUX : U ⊆ X) (j : ℕ) :
    (X.card : ℝ) * (∑ S ∈ X.powersetCard j, ((S ∩ U).card : ℝ)) =
      (j : ℝ) * (U.card : ℝ) * ((X.powersetCard j).card : ℝ) := by
  cases j with
  | zero => simp
  | succ j =>
    let L := X.powersetCard (j+1)
    have hI := inclusion_sum L U (fun _ => (1 : ℝ))
    simp only [mul_one] at hI
    change (X.card : ℝ) * (∑ S ∈ L, ((S ∩ U).card : ℝ)) =
      ((j+1 : ℕ) : ℝ) * (U.card : ℝ) * (L.card : ℝ)
    rw [← hI, Finset.mul_sum]
    calc
      _ = ∑ x ∈ U, ((j+1 : ℕ) : ℝ) * (L.card : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast grounded_layer_card X x (hUX hx) j
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring


/-- Summing the weight of one more draw, conditioned on the current
subset, gives the tracked-population factor. -/
theorem one_draw_weight (X U S : Finset Ω) (hUX : U ⊆ X) (hSX : S ⊆ X)
    (z : ℝ) :
    (∑ a ∈ X \ S, z^((insert a S) ∩ U).card) =
      z^(S ∩ U).card *
        (((X.card-S.card : ℕ) : ℝ) - (1-z)*((U.card : ℝ)-((S∩U).card : ℝ))) := by
  have e : (X \ S).filter (fun a => a ∈ U) = U \ S := by
    ext a
    constructor
    · intro h
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h).2,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2⟩
    · intro h
      have h' := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hUX h'.1,h'.2⟩,h'.1⟩
  calc
    _ = ∑ a ∈ X \ S, z^(S∩U).card * ((1 : ℝ)-(if a ∈ U then 1-z else 0)) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hn : a ∉ S := (Finset.mem_sdiff.mp ha).2
      by_cases hu : a ∈ U
      · rw [Finset.insert_inter_of_mem hu, Finset.card_insert_of_notMem]
        · simp [hu, pow_succ]
        · intro h
          exact hn (Finset.mem_inter.mp h).1
      · simp [Finset.insert_inter_of_notMem hu, hu]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_filter, e]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hSX]
      rw [Finset.card_sdiff, Nat.cast_sub (Finset.card_le_card Finset.inter_subset_right)]
      ring

/-- Binary population: its lower-tail moment without replacement is
bounded by the moment with replacement. No Maclaurin inequality is
assumed; this is the finite reverse covariance argument. -/
theorem without_replacement (X U : Finset Ω) (hUX : U ⊆ X) (hX : X.Nonempty)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (j : ℕ) (hj : j ≤ X.card) :
    (∑ S ∈ X.powersetCard j, z^(S∩U).card) ≤
      ((X.powersetCard j).card : ℝ) *
        (1-(1-z)*((U.card : ℝ)/(X.card : ℝ)))^j := by
  let m : ℝ := X.card
  let u : ℝ := U.card
  let μ : ℝ := 1-(1-z)*(u/m)
  have hm : 0 < m := by unfold m; exact_mod_cast Finset.card_pos.mpr hX
  have hμ : 0 ≤ μ := by
    have hp : 0 ≤ u/m := div_nonneg (by positivity) hm.le
    have hp1 : u/m ≤ 1 := (div_le_one hm).mpr (by unfold u m; exact_mod_cast Finset.card_le_card hUX)
    dsimp [μ]
    nlinarith [mul_le_mul_of_nonneg_left hp1 (sub_nonneg.mpr hz1)]
  induction j with
  | zero => simp
  | succ j ih =>
    let L := X.powersetCard j
    let T := X.powersetCard (j+1)
    let B : ℝ := (X.card-j : ℕ)
    let R : Finset Ω → ℝ := fun S => ((S∩U).card : ℝ)
    let F : Finset Ω → ℝ := fun S => z^(S∩U).card
    let G : Finset Ω → ℝ := fun S => B - (1-z)*(u-R S)
    have hj' : j ≤ X.card := Nat.le_of_succ_le hj
    have hL : 0 < (L.card : ℝ) := by
      exact_mod_cast (show 0 < L.card by simpa [L,Finset.card_powersetCard] using Nat.choose_pos hj')
    have hR : (∑ S ∈ L, R S) = (j : ℝ)*u*(L.card : ℝ)/m := by
      apply (eq_div_iff hm.ne').mpr
      rw [mul_comm]
      exact total_inter_counts X U hUX j
    have hB : B = m-(j : ℝ) := by
      unfold B m
      exact Nat.cast_sub hj'
    have hG : (∑ S ∈ L, G S) = (L.card : ℝ)*B*μ := by
      unfold G
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [hR,hB]
      unfold μ
      field_simp
    have hcov :
        (L.card : ℝ)*(∑ S ∈ L, F S*G S) ≤ (∑ S ∈ L, F S)*(∑ S ∈ L, G S) := by
      apply opposite_covariance
      intro a ha b hb
      rcases le_total (a∩U).card (b∩U).card with hab | hba
      · have hf : F b ≤ F a := pow_le_pow_of_le_one hz0 hz1 hab
        have hr : R a ≤ R b := by unfold R; exact_mod_cast hab
        have hg : G a ≤ G b := by
          dsimp [G]
          nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hz1)]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hf) (sub_nonpos.mpr hg)
      · have hf : F a ≤ F b := pow_le_pow_of_le_one hz0 hz1 hba
        have hr : R b ≤ R a := by unfold R; exact_mod_cast hba
        have hg : G b ≤ G a := by
          dsimp [G]
          nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hz1)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hf) (sub_nonneg.mpr hg)
    rw [hG] at hcov
    have hcov' : (∑ S ∈ L, F S*G S) ≤ (∑ S ∈ L, F S)*(B*μ) := by
      apply (mul_le_mul_iff_right₀ hL).mp
      convert hcov using 1; ring
    have heng : ((j+1 : ℕ) : ℝ)*(∑ S ∈ T, F S) = ∑ S ∈ L, F S*G S := by
      rw [← nsmul_eq_mul, ← extension_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have H := Finset.mem_powersetCard.mp hS
      have he := one_draw_weight X U S hUX H.1 z
      unfold F G R B u
      rw [H.2] at he
      exact he
    have hcount : (L.card : ℝ)*B = ((j+1 : ℕ) : ℝ)*(T.card : ℝ) := by
      unfold L B T
      rw [Finset.card_powersetCard, Finset.card_powersetCard]
      exact_mod_cast ((Nat.choose_succ_right_eq X.card j).symm.trans (Nat.mul_comm _ _))
    have hIH : (∑ S ∈ L, F S) ≤ (L.card : ℝ)*μ^j := ih hj'
    change (∑ S ∈ T, F S) ≤ (T.card : ℝ)*μ^(j+1)
    apply (mul_le_mul_iff_left₀ (show 0 < ((j+1 : ℕ) : ℝ) by positivity)).mp
    calc
      _ = ((j+1 : ℕ) : ℝ)*(∑ S ∈ T, F S) := mul_comm _ _
      _ = ∑ S ∈ L, F S*G S := heng
      _ ≤ (∑ S ∈ L, F S)*(B*μ) := hcov'
      _ ≤ (L.card : ℝ)*μ^j*(B*μ) :=
        mul_le_mul_of_nonneg_right hIH (mul_nonneg (by positivity) hμ)
      _ = ((L.card : ℝ)*B)*μ^(j+1) := by rw [pow_succ]; ring
      _ = (T.card : ℝ)*μ^(j+1)*((j+1 : ℕ) : ℝ) := by rw [hcount]; ring




end TruthMines.Results.EDSFixedAlphabet.LayerSums
