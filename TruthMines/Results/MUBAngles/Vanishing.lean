module

public import TruthMines.Results.MUBAngles.Opposite
public import TruthMines.Results.MUBAngles.Ghost
public import TruthMines.Results.MUBAngles.Transfer

@[expose] public noncomputable section

namespace TruthMines.Results.MUBAngles

variable {X : Type*} [Fintype X] [DecidableEq X] {K : Type*} [Field K] [CharZero K]
  {q : K} {b : X → X → K} {I : K} {N d r m : ℕ} [NeZero N]

private def twist (e : K →+* ℂ) (σ : K ≃ₐ[ℚ] K) : K →+* ℂ :=
  e.comp σ.toRingEquiv.toRingHom

/-- Identify the diagonal of the centered pairing with row moments of the phases. -/
private theorem diagonal_moment (e : K →+* ℂ) (σ τ : K ≃ₐ[ℚ] K)
    (h : PhaseFrame d q b) (f : Factors N m I b) (hd : (d : ℂ) ≠ 0) (hc : Fintype.card X = d^2)
    {w : X → X → K} (hw : ∀ i j, σ (b i j) * τ (b i j) = w i j) (i : X) :
    cross d (twistedGram (twist e σ) q b) (twistedGram (twist e τ) q b) i i =
      e (∑ j, w i j) / e (σ q * τ q) := by
  rw [(h.transfer f _).diag_cross (h.transfer f _) hd hc]
  have he (j) : twistedGram (twist e σ) q b i j * twistedGram (twist e τ) q b i j =
      (if i = j then 1 else 0) + e (w i j) / e (σ q * τ q) := by
    change e (σ (scaledGram q b i j)) * e (τ (scaledGram q b i j)) = _
    by_cases hij : i = j
    · simp [scaledGram, hij, h.diag, ← hw]
    · simp only [scaledGram, ite_eq_right hij, zero_add, ← map_mul, map_div₀, div_mul_div_comm, hw]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    map_sum, div_eq_mul_inv, ← Finset.sum_mul]
  ring

variable [IsGalois ℚ K] [IsAlgClosed K]

theorem PhaseFrame.vanish (h : PhaseFrame d q b) (f : Factors N m I b) (e : K →+* ℂ) (hN : 24 ∣ N)
    (hd : 0 < d) (hs : OutsideSmallClasses d) (hc : Fintype.card X = d^2)
    (hr : r = 2 ∨ r = 4) (i : X) : ∑ j, f.target r i j = 0 := by
  obtain ⟨σ, τ, σ', τ', he, ht, hi⟩ := opposite_twists hN hs h.scale hr
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm := diagonal_moment e σ τ h f hd' hc
    (f.twisted_product hr hN σ τ (fun z hz => (ht z hz).1) (fun h u hu => (hi h u hu).1))
  have hm' := diagonal_moment e σ' τ' h f hd' hc
    (f.twisted_product hr hN σ' τ' (fun z hz => (ht z hz).2) (fun h u hu => (hi h u hu).2))
  have hz := cross_zero hd' hc (h.transfer f (twist e σ)) (h.transfer f (twist e τ))
    (h.transfer f (twist e σ')) (h.transfer f (twist e τ')) (by
      intro j
      rw [hm, hm', he, map_neg, div_neg_eq_neg_div])
  have hz' := (hm i).symm.trans (congrArg (fun M => M i i) hz)
  have hq : q ≠ 0 := fun hq => by
    have := h.scale
    simp [hq] at this
    exact (Nat.cast_ne_zero.mpr hd.ne') this.symm
  have hn : e (σ q * τ q) ≠ 0 := by simp [hq]
  apply e.injective
  rw [map_zero]
  exact (div_eq_zero_iff.mp hz').resolve_right hn

theorem no_phase_frame [Nonempty X] (h : PhaseFrame d q b) (f : Factors N m I b) (e : K →+* ℂ)
    (hN : 24 ∣ N) (hd : d % 4 = 2) (hs : OutsideSmallClasses d)
    (hc : Fintype.card X = d^2) : False := by
  have hpos : 0 < d := by omega
  have hq : q ≠ 0 := fun hq => by
    have := h.scale
    simp [hq] at this
    exact (Nat.cast_ne_zero.mpr hpos.ne') this.symm
  let i := Classical.arbitrary X
  have h₂ : ∑ j, b i j ^ 2 = 0 := h.vanish f e hN hpos hs hc (.inl rfl) i
  have h₄ : ∑ j, f.root i j ^ 4 = 0 := h.vanish f e hN hpos hs hc (.inr rfl) i
  apply incompatible_moments hd f.odd h.scale (f.scaled_integral i) _ _ (f.fourth_moment i h₄)
  · rw [← Finset.mul_sum, h.sum_phases hpos i hq, Nat.cast_mul, mul_assoc]
  · simp only [mul_pow, ← Finset.mul_sum, h₂, mul_zero]

end TruthMines.Results.MUBAngles
