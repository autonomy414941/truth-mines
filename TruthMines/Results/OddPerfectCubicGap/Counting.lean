module

public import TruthMines.Results.OddPerfectCubicGap.Density

/-!
# Accounting for all suppliers

For a moderate base we may allow all lengths dividing `r-1` that are
prime. For a very large base, outside two explicit exceptional sets, each
length must account for many bits of `r-1`. Its contribution to `D` also
decays with its size. Together these bounds leave a fixed fraction of the
total that must be supplied by exceptional rows.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset
variable {F : Frame}

private theorem exceptional_total {M : ℕ} (T : Finset (Row F))
    (hin : Set.InjOn Row.p (T : Set (Row F))) (he : ∀ P ∈ T, P.p ∣ F.W*(F.D+F.S))
    (ha : ∀ P ∈ T, P.a ≤ M) :
    ∑ P ∈ T, P.a ≤ (F.b+Nat.log 2 F.D+1)*M := by
  have hpos := Nat.mul_pos F.hW (Nat.add_pos_left F.hD F.S)
  have hg : ∀ l ∈ T.image Row.p, l.Prime ∧ l ∣ F.W*(F.D+F.S) ∧ 2^1 ≤ l := by
    intro l hl
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hl
    exact ⟨P.prime,he P hP,P.p2⟩
  have ht := (count_primes hpos _ hg).trans F.exceptional_size
  rw [one_mul,card_image_iff.mpr hin] at ht
  exact (sum_le_card_nsmul T Row.a _ ha).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht))

private theorem nonunit_total {M : ℕ} (T : Finset (Row F))
    (hk : ∀ P ∈ T, P.k ≠ 1) (hw : ∏ P ∈ T, P.k ≤ F.W)
    (ha : ∀ P ∈ T, P.a ≤ M) : ∑ P ∈ T, P.a ≤ F.b*M := by
  have h₂ : 2^T.card ≤ 2^F.b := by
    rw [← prod_const]
    apply le_trans _ (hw.trans F.W_le)
    apply prod_le_prod
    intro P hP
    have := hk _ hP
    have := P.hk
    omega
  exact (sum_le_card_nsmul T Row.a _ ha).trans
    (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h₂))

/-- For either range of the base, bound the whole length by finding
a row that must make a relatively large contribution. -/
theorem alternatives (T : Finset (Row F)) (hne : T.Nonempty)
    (hin : Set.InjOn Row.p (T : Set (Row F))) (hw : ∏ P ∈ T, P.k ≤ F.W)
    (hs : F.D ≤ F.b+1 + ∑ P ∈ T, P.a) :
    (F.R ≤ (40*F.b)^6 ∧ F.D ≤ 8192*F.b*(64*(F.R+1) + 2*F.b+1)^4) ∨
    F.D ≤ 8192*F.b*(25*(3*F.b + Nat.log 2 F.D + 2))^4 := by
  classical
  obtain ⟨Q,hQ,hmax⟩ := T.exists_max_image Row.a hne
  let s := {P ∈ T | P.k = 1}
  let t := {P ∈ T | ¬P.k = 1}
  have hsub : s ⊆ T := filter_subset _ _
  have ht : t ⊆ T := filter_subset _ _
  have hpos : 0 < ∏ P ∈ T, P.k := prod_pos (fun P _ => P.hk)
  have hw' := (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ Row.k ht)).trans hw
  have ht' := nonunit_total t (fun _ hP => (mem_filter.mp hP).2) hw'
    (fun P hP => hmax P (ht hP))
  have hk : ∀ P ∈ s, P.k = 1 := fun _ hP => (mem_filter.mp hP).2
  have hQ' := Nat.le_mul_of_pos_right (F.b+1) Q.ha
  rw [← sum_filter_add_sum_filter_not T (fun P => P.k = 1)] at hs
  change F.D ≤ F.b+1 + ((∑ P ∈ s, P.a) + ∑ P ∈ t, P.a) at hs
  by_cases hr : F.R ≤ (40*F.b)^6
  · left
    refine ⟨hr, Q.concentration (by omega) ?_⟩
    have hc : ∀ P ∈ s, (2*2+1)^2 ≤ P.n ∨ (2 = 2 ∧ P.n+1 ≤ 32) :=
      fun _ _ => by norm_num; omega
    have ha : ∀ P ∈ s, 1*P.a ≤ Q.a := fun _ hP => by rw [one_mul]; exact hmax _ (hsub hP)
    have hlen : ∀ P ∈ s, 2^1 ≤ P.n+1 := fun P _ => by have := P.n2; omega
    have hm : 0 < F.r-1 := by have := F.r2; omega
    have hu : F.r-1 ≤ 2^(F.R+1) := (Nat.sub_le _ _).trans F.r_lt.le
    have hsum := sum_pure s (hin.mono hsub) hk hlen (by decide) (by decide) hc hm hu
      (fun P hP => P.pure_dvd (hk P hP)) ha
    nlinarith only [hs,hQ',ht',hsum]
  right
  refine Q.concentration (by omega) ?_
  let e := {P ∈ s | P.p ∣ F.W*(F.D+F.S)}
  let u := {P ∈ s | ¬P.p ∣ F.W*(F.D+F.S)}
  have hes : e ⊆ s := filter_subset _ _
  have hus : u ⊆ s := filter_subset _ _
  have he := exceptional_total e (hin.mono (hes.trans hsub)) (fun _ hP => (mem_filter.mp hP).2)
    (fun P hP => hmax P (hsub (hes hP)))
  have hu := large_total u (hin.mono (hus.trans hsub)) (fun P hP => hk P (hus hP))
    (fun _ hP => (mem_filter.mp hP).2) (lt_of_not_ge hr)
  have hpart : (∑ P ∈ e, P.a) + ∑ P ∈ u, P.a = ∑ P ∈ s, P.a :=
    sum_filter_add_sum_filter_not s (fun P => P.p ∣ F.W*(F.D+F.S)) _
  nlinarith only [hs,hQ',ht',he,hu,hpart,Nat.zero_le F.D]

end TruthMines.Results.OddPerfectCubicGap
