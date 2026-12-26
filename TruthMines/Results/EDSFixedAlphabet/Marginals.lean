module

public import TruthMines.Results.EDSFixedAlphabet.LayerSums

/-!
# The average telescoping identity for weighted layer marginals

A denominator (m-j) times the number of j-sets avoids conditional
probability syntax. The result is the exact truncated score used in
the fixed-alphabet EDS argument.
-/

@[expose] public section

namespace TruthMines.Results.EDSFixedAlphabet.Marginals

open scoped BigOperators
open TruthMines.Results.EDSFixedAlphabet.LayerSums

variable {Ω : Type*} [DecidableEq Ω]

noncomputable def layerMean (X : Finset Ω) (r : Finset Ω → ℝ) (j : ℕ) : ℝ :=
  (∑ S ∈ X.powersetCard j, r S) / ((X.powersetCard j).card : ℝ)

noncomputable def layerMarginal (X : Finset Ω) (r : Finset Ω → ℝ) (j : ℕ) (x : Ω) : ℝ :=
  (∑ S ∈ X.powersetCard j, if x ∉ S then r (insert x S)-r S else 0) /
    (((X.card-j : ℕ) : ℝ) * ((X.powersetCard j).card : ℝ))

theorem sum_layerMarginal (X : Finset Ω) (r : Finset Ω → ℝ)
    (j : ℕ) (hj : j < X.card) :
    (∑ x ∈ X, layerMarginal X r j x) =
      layerMean X r (j+1) - layerMean X r j := by
  let L := X.powersetCard j
  let T := X.powersetCard (j+1)
  let n : ℝ := (X.card-j : ℕ)
  have hn : 0 < n := by unfold n; exact_mod_cast Nat.sub_pos_of_lt hj
  have hL : 0 < (L.card : ℝ) := by
    exact_mod_cast (show 0 < L.card from (Finset.powersetCard_nonempty.mpr hj.le).card_pos)
  have hT : 0 < (T.card : ℝ) := by
    exact_mod_cast (show 0 < T.card from (Finset.powersetCard_nonempty.mpr hj).card_pos)
  have hcard : ((j+1 : ℕ) : ℝ)*(T.card : ℝ) = n*(L.card : ℝ) := by
    unfold L T n
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    exact_mod_cast ((Nat.mul_comm _ _).trans
      ((Nat.choose_succ_right_eq X.card j).trans (Nat.mul_comm _ _)))
  have hcut (S : Finset Ω) : X.filter (fun x => x ∉ S) = X \ S := by
    ext x
    simp [Finset.mem_sdiff]
  have hneg : (∑ S ∈ L, ∑ _x ∈ X \ S, r S) = n * ∑ S ∈ L, r S := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have h := Finset.mem_powersetCard.mp hS
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset h.1, h.2, n]
  have hraw :
      (∑ x ∈ X, ∑ S ∈ L, if x ∉ S then r (insert x S)-r S else 0) =
        ((j+1 : ℕ) : ℝ)*(∑ S ∈ T, r S) - n*(∑ S ∈ L, r S) := by
    rw [Finset.sum_comm]
    calc
      _ = (∑ S ∈ L, ∑ x ∈ X \ S, r (insert x S)) - ∑ S ∈ L, ∑ _x ∈ X \ S, r S := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro S hS
        rw [← Finset.sum_filter, hcut, Finset.sum_sub_distrib]
      _ = _ := by
        rw [hneg, extension_sum, nsmul_eq_mul]
  unfold layerMarginal layerMean
  change (∑ x ∈ X, (∑ S ∈ L, if x ∉ S then r (insert x S)-r S else 0) /
    (n * (L.card : ℝ))) = (∑ S ∈ T, r S)/(T.card : ℝ) - (∑ S ∈ L, r S)/(L.card : ℝ)
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hraw]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  field_simp [hn.ne',hL.ne',hT.ne']
  nlinarith [congrArg (fun v : ℝ => v*(∑ S ∈ T, r S)) hcard]

noncomputable def truncatedScore (X : Finset Ω) (r : Finset Ω → ℝ) (t : ℕ) (x : Ω) : ℝ :=
  ∑ j ∈ Finset.range t, layerMarginal X r j x

/-- The sum of the truncated score is the top layer mean minus the
empty-layer cost. -/
theorem sum_truncatedScore (X : Finset Ω) (r : Finset Ω → ℝ)
    (t : ℕ) (ht : t ≤ X.card) :
    (∑ x ∈ X, truncatedScore X r t x) = layerMean X r t - r ∅ := by
  unfold truncatedScore
  rw [Finset.sum_comm]
  induction t with
  | zero => simp [layerMean]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le ht),
      sum_layerMarginal X r t (Nat.lt_of_succ_le ht)]
    ring

private theorem extension_pair_sum {M : Type*} [AddCommMonoid M]
    (X : Finset Ω) (j : ℕ) (f : Finset Ω → Ω → M) :
    (∑ S ∈ X.powersetCard j, ∑ x ∈ X \ S, f (insert x S) x) =
      ∑ T ∈ X.powersetCard (j+1), ∑ x ∈ T, f T x := by
  let U := (X.powersetCard j).sigma (fun S => X \ S)
  let V := (X.powersetCard (j+1)).sigma (fun T => T)
  have hb : (∑ p ∈ U, f (insert p.2 p.1) p.2) = ∑ p ∈ V, f p.1 p.2 := by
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
    _ = ∑ p ∈ U, f (insert p.2 p.1) p.2 := Finset.sum_sigma' _ _ _
    _ = ∑ p ∈ V, f p.1 p.2 := hb
    _ = _ := Finset.sum_sigma _ _ _


/-- The two weighted moments of adjacent layers appearing in a
restricted sum of directional increments. -/
theorem restricted_directional_marginal (X U : Finset Ω) (hUX : U ⊆ X)
    (delta : Finset Ω → ℝ) (j : ℕ)
    (hzero : ∑ S ∈ X.powersetCard j, delta S = 0) :
    (∑ x ∈ U, layerMarginal X delta j x) =
      (∑ S ∈ X.powersetCard (j+1), delta S*((S∩U).card : ℝ)) /
        (((j+1 : ℕ) : ℝ)*((X.powersetCard (j+1)).card : ℝ)) +
      (∑ S ∈ X.powersetCard j, delta S*((S∩U).card : ℝ)) /
        (((X.card-j : ℕ) : ℝ)*((X.powersetCard j).card : ℝ)) := by
  let L := X.powersetCard j
  let T := X.powersetCard (j+1)
  let n : ℝ := (X.card-j : ℕ)
  have hcard : ((j+1 : ℕ) : ℝ)*(T.card : ℝ) = n*(L.card : ℝ) := by
    unfold L T n
    rw [Finset.card_powersetCard, Finset.card_powersetCard]
    exact_mod_cast ((Nat.mul_comm _ _).trans
      ((Nat.choose_succ_right_eq X.card j).trans (Nat.mul_comm _ _)))
  have hplus :
      (∑ x ∈ U, ∑ S ∈ L, if x ∉ S then delta (insert x S) else 0) =
        ∑ S ∈ T, delta S*((S∩U).card : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ S ∈ L, ∑ x ∈ X \ S, if x ∈ U then delta (insert x S) else 0 := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        congr 1
        ext x
        constructor
        · intro hx
          have h := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hUX h.1,h.2⟩,h.1⟩
        · intro hx
          have h := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h.2,(Finset.mem_sdiff.mp h.1).2⟩
      _ = ∑ S ∈ T, ∑ x ∈ S, if x ∈ U then delta S else 0 :=
        extension_pair_sum X j (fun S x => if x ∈ U then delta S else 0)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hdt (S : Finset Ω) (x : Ω) :
      (if x ∉ S then delta (insert x S)-delta S else 0) =
        (if x ∉ S then delta (insert x S) else 0) - (if x ∉ S then delta S else 0) := by
    by_cases h : x ∈ S <;> simp [h]
  unfold layerMarginal
  change (∑ x ∈ U, (∑ S ∈ L, if x ∉ S then delta (insert x S)-delta S else 0) /
    (n * (L.card : ℝ))) =
      (∑ S ∈ T, delta S*((S∩U).card : ℝ)) / (((j+1 : ℕ) : ℝ)*(T.card : ℝ)) +
        (∑ S ∈ L, delta S*((S∩U).card : ℝ))/(n*(L.card : ℝ))
  simp only [hdt, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [hplus, exclusion_sum L U delta hzero, sub_neg_eq_add, hcard, add_mul]
  have hm : (∑ S ∈ L, ((S∩U).card : ℝ)*delta S) =
      (∑ S ∈ L, delta S*((S∩U).card : ℝ)) := by
    apply Finset.sum_congr rfl
    intro S hS
    exact mul_comm _ _
  rw [hm]


/-- Linearity needed to move from a cost to its directional increment. -/
theorem layerMarginal_sub (X : Finset Ω) (r s : Finset Ω → ℝ) (j : ℕ) (x : Ω) :
    layerMarginal X (fun A => r A-s A) j x =
      layerMarginal X r j x - layerMarginal X s j x := by
  have he (A : Finset Ω) :
      (if x ∉ A then r (insert x A)-s (insert x A)-(r A-s A) else 0) =
        (if x ∉ A then r (insert x A)-r A else 0) -
          (if x ∉ A then s (insert x A)-s A else 0) := by
    by_cases h : x ∈ A
    · simp [h]
    · simp only [h, not_false_eq_true, ite_true]
      ring
  simp only [layerMarginal, he, Finset.sum_sub_distrib, sub_div]


/-- Moving the marked coordinate by a completion permutation is
equivalent to precomposing the cost with its subset action. -/
theorem layerMarginal_permutation (X : Finset Ω) (P : Ω ≃ Ω)
    (hP : X.map P.toEmbedding = X) (r : Finset Ω → ℝ) (j : ℕ) (x : Ω) :
    layerMarginal X r j (P x) =
      layerMarginal X (fun S => r (S.map P.toEmbedding)) j x := by
  let L := X.powersetCard j
  let E := (Finset.mapEmbedding P.toEmbedding).toEmbedding
  have hL : L.map E = L := by
    unfold L E
    rw [← Finset.powersetCard_map, hP]
  have he :
      (∑ S ∈ L, if P x ∉ S then r (insert (P x) S)-r S else 0) =
        ∑ S ∈ L, if x ∉ S then r ((insert x S).map P.toEmbedding)-r (S.map P.toEmbedding) else 0 := by
    calc
      _ = ∑ S ∈ L.map E, if P x ∉ S then r (insert (P x) S)-r S else 0 := by rw [hL]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro S hS
        change (if P x ∉ S.map P.toEmbedding then
          r (insert (P x) (S.map P.toEmbedding))-r (S.map P.toEmbedding) else 0) = _
        simp [Finset.map_insert]
  unfold layerMarginal
  rw [he]

/-- Directional cost difference in exactly the orientation used
when summing the partial-letter drift along a completion path. -/
theorem layerMarginal_drift (X : Finset Ω) (P : Ω ≃ Ω)
    (hP : X.map P.toEmbedding = X) (r : Finset Ω → ℝ) (j : ℕ) (x : Ω) :
    layerMarginal X r j x - layerMarginal X r j (P x) =
      layerMarginal X (fun S => r S-r (S.map P.toEmbedding)) j x := by
  rw [layerMarginal_permutation X P hP, layerMarginal_sub]


omit [DecidableEq Ω] in
/-- A completed letter's directional cost difference has zero
uniform sum on each layer. -/
theorem permutation_drift_sum_zero (X : Finset Ω) (P : Ω ≃ Ω)
    (hP : X.map P.toEmbedding = X) (r : Finset Ω → ℝ) (j : ℕ) :
    (∑ S ∈ X.powersetCard j, (r S-r (S.map P.toEmbedding))) = 0 := by
  let L := X.powersetCard j
  let E := (Finset.mapEmbedding P.toEmbedding).toEmbedding
  have hL : L.map E = L := by
    unfold L E
    rw [← Finset.powersetCard_map,hP]
  change (∑ S ∈ L, (r S-r (S.map P.toEmbedding))) = 0
  have he : (∑ S ∈ L, r (S.map P.toEmbedding)) = ∑ S ∈ L, r S := by
    calc
      _ = ∑ S ∈ L.map E, r S := (Finset.sum_map L E r).symm
      _ = _ := by rw [hL]
  rw [Finset.sum_sub_distrib,he,sub_self]

end TruthMines.Results.EDSFixedAlphabet.Marginals
