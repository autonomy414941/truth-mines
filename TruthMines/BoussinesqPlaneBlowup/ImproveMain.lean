import TruthMines.BoussinesqPlaneBlowup.ImproveInduction
import TruthMines.BoussinesqPlaneBlowup.ImproveMajorant

/-!
# The improvement lemma

An exact flow is a wave of frequency `N` on a time interval. The stretching vector
`T = n^⊥ + ∂_⊥ ξ` grows exponentially during a part `[t₀, t₁]` of the interval, an artificial force
acts only after this part, and the wave has no oscillation at the final time. Then the oscillation
of the velocity at the initial time, with all its derivatives, is smaller than any given power of
`N⁻¹`, uniformly and in the mean square.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup

open Improve

/-- **The hypotheses of the improvement lemma.** All a priori bounds are powers of `P` with
exponents `B k` that depend only on the number `k` of derivatives. With `T = n^⊥ + ∂_⊥ ξ` and
`β = -∂_⊥ ϑ` the potential of the radial equation is `T · T'' + β T₂`. The set `A` consists of the
labels near the centre. -/
structure ImproveData (B : ℕ → ℕ) {τ : ℝ} (hτ : 0 < τ) (N P s t₀ t₁ t₂ : ℝ) (m₀ : ℕ)
    (n : Fin 2 → ℝ) (A : Set (ℝ × ℝ)) (ϑ : TF τ) (f : Fin 2 → TF τ) (ξ : Fin 2 → Jet τ)
    (g : ℕ → ℝ × ℝ → ℝ) : Prop where
  time_le : τ ≤ 1
  one_le_N : 1 ≤ N
  two_le_P : 2 ≤ P
  unit : n 0 ^ 2 + n 1 ^ 2 = 1
  smooth_ϑ : IsSmooth ϑ
  flat_ϑ : Flat ϑ
  smooth_f : ∀ i, IsSmooth (f i)
  smooth_ξ : ∀ i, IsSmooth (ξ i)
  real : ∀ i, ξ i ∈ realJets hτ
  null : ∀ i, dir (ax 2) (ξ i) ∈ nullJets hτ
  jac : jacE (waveDir N n) ξ = 0
  curl : curlT (waveDir N n)
    (presE (waveDir N n) (fun i => (if i = 1 then ϑ else 0) + f i) ξ 0) = 0
  bound_ξ : ∀ k w, w.length ≤ k → ∀ i, ‖dirs w (ξ i)‖ ≤ P ^ B k
  bound_ϑ : ∀ k w, w.length ≤ k → ‖dirs w ϑ‖ ≤ P ^ B k
  bound_f : ∀ k w, w.length ≤ k → ∀ i, ‖dirs w (f i)‖ ≤ P ^ B k
  bound_Z : ∀ k w, w.length ≤ k → ∀ i, N * ‖dirs w (dir (ax 2) (ξ i))‖ ≤ P ^ B k
  low : ∀ (t : Time τ) (x : Lab), 1 ≤ P ^ B 0 *
    ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t x) ^ 2 + (n 0 + ev (d0 (dir (perp n) (ξ 1))) t x) ^ 2)
  pot : ∀ (t : Time τ) (x : Lab), -(1 / 8) *
    ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t x) ^ 2 +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t x) ^ 2) ≤
    (-n 1 + ev (d0 (dir (perp n) (ξ 0))) t x) * ev (d2 (dir (perp n) (ξ 0))) t x +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t x) * ev (d2 (dir (perp n) (ξ 1))) t x +
      -ev (dir (perp n) ϑ) t x * (n 0 + ev (d0 (dir (perp n) (ξ 1))) t x)
  pot_near : ∀ (t : Time τ) (a b : ℝ) (z : UnitAddCircle), (a, b) ∈ A → t₀ ≤ t → (t : ℝ) ≤ t₁ →
    s ^ 2 * ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a, b, z)) ^ 2 +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a, b, z)) ^ 2) ≤
    (-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a, b, z)) *
        ev (d2 (dir (perp n) (ξ 0))) t (a, b, z) +
      (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a, b, z)) *
        ev (d2 (dir (perp n) (ξ 1))) t (a, b, z) +
      -ev (dir (perp n) ϑ) t (a, b, z) * (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a, b, z))
  t₀_nonneg : 0 ≤ t₀
  t₀_le : t₀ ≤ t₁
  t₁_le : t₁ ≤ t₂
  t₂_le : t₂ ≤ τ
  s_le : s ≤ P ^ B 0
  decay : Real.exp (-(s * (t₁ - t₀))) ≤ (N ^ m₀)⁻¹
  force_zero : ∀ i (t : Time τ), (t : ℝ) ≤ t₂ → atTime t (f i) = 0
  majorant : ∀ k, ImproveMajorant (g k) (P ^ B k)
  force_le : ∀ k w, w.length ≤ k → ∀ i (t : Time τ) (a b : ℝ) (z : UnitAddCircle),
    |ev (dirs w (f i)) t (a, b, z)| ≤ g k (a, b)
  force_far : ∀ k w, w.length ≤ k → ∀ i (t : Time τ) (a b : ℝ) (z : UnitAddCircle), (a, b) ∉ A →
    |ev (dirs w (f i)) t (a, b, z)| ≤ (N ^ m₀)⁻¹ * g k (a, b)

namespace Improve

variable {B : ℕ → ℕ} {τ : ℝ} {hτ : 0 < τ} {N P s t₀ t₁ t₂ : ℝ} {m₀ : ℕ} {n : Fin 2 → ℝ}
  {A : Set (ℝ × ℝ)} {ϑ : TF τ} {f : Fin 2 → TF τ} {ξ : Fin 2 → Jet τ} {g : ℕ → ℝ × ℝ → ℝ}

/-- The weights at a label, and the size of the artificial force relative to them. -/
theorem exists_family (h : ImproveData B hτ N P s t₀ t₁ t₂ m₀ n A ϑ f ξ g) (a : ℝ × ℝ) :
    ∃ (Λ : ℝ) (V χ : ℝ → ℝ) (W : ℕ → ℝ → ℝ), ImproveFamily τ Λ N m₀ V χ W ∧ 1 ≤ Λ ∧ Λ ≤ P ^ B 0 ∧
      (∀ (t : Time τ) (z : UnitAddCircle), (t : ℝ) < τ → V t *
        ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) ^ 2 +
          (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) ^ 2) ≤
        (-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) *
            ev (d2 (dir (perp n) (ξ 0))) t (a.1, a.2, z) +
          (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) *
            ev (d2 (dir (perp n) (ξ 1))) t (a.1, a.2, z) +
          -ev (dir (perp n) ϑ) t (a.1, a.2, z) *
            (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z))) ∧
      ∀ k w, w.length ≤ k → ∀ i (t : Time τ) (z : UnitAddCircle),
        |ev (dirs w (f i)) t (a.1, a.2, z)| ≤ χ t * g k a := by
  have hP : 1 ≤ P ^ B 0 := one_le_pow₀ (by linarith [h.two_le_P])
  by_cases ha : a ∈ A
  · obtain ⟨W, hW⟩ := improve_exists_family_near h.time_le h.t₀_nonneg h.t₀_le h.t₁_le h.t₂_le
      h.one_le_N h.decay
    refine ⟨_, _, _, W, hW, le_max_left _ _, max_le hP h.s_le, fun t z _ => ?_,
      fun k w hw i t z => ?_⟩
    · unfold improvePotential
      split_ifs with ht
      · exact h.pot_near t a.1 a.2 z ha ht.1 ht.2.le
      · exact h.pot t _
    · split_ifs with ht
      · have h1 : atTime t (dirs w (f i)) = 0 := by
          rw [← dirs_map (atTime t) (atTime_shift t) (h.smooth_f i), h.force_zero i t ht]
          clear hw
          induction w with
          | nil => rfl
          | cons j w ih => rw [dirs_cons, ih, dir_zero]
        rw [ev, h1, map_zero, zero_mul]
        exact (abs_zero).le
      · rw [one_mul]; exact h.force_le k w hw i t a.1 a.2 z
  · obtain ⟨W, hW⟩ := improve_exists_family_far (m₀ := m₀) h.time_le h.one_le_N
    exact ⟨_, _, _, W, hW, le_rfl, hP, fun t z _ => h.pot t _, fun k w hw i t z =>
      h.force_far k w hw i t a.1 a.2 z ha⟩

/-- The sum of all integrals over time and phase of the second time derivatives. -/
noncomputable def allTot (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (K : ℕ) (a : ℝ × ℝ) : ℝ :=
  ∑ p ∈ words K ×ˢ (Finset.univ : Finset (Fin 2)), tot hτ (dirs p.1 (d2 (ξ p.2))) a

theorem tot_le_allTot {K : ℕ} {w : List (Fin 3)} (hw : w.length ≤ K) (i : Fin 2) (a : ℝ × ℝ) :
    tot hτ (dirs w (d2 (ξ i))) a ≤ allTot hτ ξ K a := by
  have hmem : (w, i) ∈ words K ×ˢ (Finset.univ : Finset (Fin 2)) :=
    Finset.mk_mem_product (mem_words.mpr hw) (Finset.mem_univ i)
  have h := Finset.single_le_sum (f := fun p : List (Fin 3) × Fin 2 =>
    tot hτ (dirs p.1 (d2 (ξ p.2))) a) (fun p _ => tot_nonneg hτ (dirs p.1 (d2 (ξ p.2))) a) hmem
  exact h

/-- The majorant for the oscillation at the initial time. -/
noncomputable def majo (hτ : 0 < τ) (ξ : Fin 2 → Jet τ) (g : ℕ → ℝ × ℝ → ℝ) (K : ℕ) (a : ℝ × ℝ) :
    ℝ := g K a + (allTot hτ ξ K a + allTot hτ ξ K a)

/-- The exponent for the majorant. -/
noncomputable def expG (B : ℕ → ℕ) (K : ℕ) : ℕ :=
  2 * (words K ×ˢ (Finset.univ : Finset (Fin 2))).card + 2 * B K + 4

theorem majorant_majo (h : ImproveData B hτ N P s t₀ t₁ t₂ m₀ n A ϑ f ξ g) (K : ℕ) :
    ImproveMajorant (majo hτ ξ g K) (P ^ expG B K) := by
  have hP := h.two_le_P
  have hP1 : 1 ≤ P := by linarith
  set c := (words K ×ˢ (Finset.univ : Finset (Fin 2))).card with hc
  have h1 : ImproveMajorant (allTot hτ ξ K) (4 ^ c * P ^ (2 * B K)) := by
    refine ImproveMajorant.sum _ (by positivity) fun p hp => ?_
    have hw := mem_words.mp (Finset.mem_product.mp hp).1
    have h2 : ‖dirs p.1 (d2 (ξ p.2))‖ ≤ P ^ B K := by
      rw [dirs_map d2 d2_shift (h.smooth_ξ p.2)]
      exact (norm_d2_le _).trans (h.bound_ξ K _ hw _)
    refine majorant_tot hτ h.time_le (h2.trans (pow_le_pow_right₀ hP1 (by omega))) ?_
    rw [mul_comm 2, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  refine ((h.majorant K).add (h1.add h1)).mono ?_
  have h3 : (4 : ℝ) ^ c ≤ P ^ (2 * c) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) c
  have h4 : P ^ B K ≤ P ^ (2 * c) * P ^ (2 * B K) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hP1 (by omega)
  have h5 : 4 ^ c * P ^ (2 * B K) ≤ P ^ (2 * c) * P ^ (2 * B K) := by gcongr
  have h6 : (16 : ℝ) ≤ P ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP 4
  have h7 : 0 ≤ P ^ (2 * c) * P ^ (2 * B K) := by positivity
  rw [expG, pow_add, pow_add, ← hc]
  nlinarith

/-- The situation at one label. -/
noncomputable def mkCtx (h : ImproveData B hτ N P s t₀ t₁ t₂ m₀ n A ϑ f ξ g) (a : ℝ × ℝ) (m₁ K : ℕ)
    (hm : m₁ ≤ m₀) {Λ : ℝ} {V χ : ℝ → ℝ} {W : ℕ → ℝ → ℝ} (hW : ImproveFamily τ Λ N m₀ V χ W)
    (h1 : 1 ≤ Λ) (h2 : Λ ≤ P ^ B 0)
    (hV : ∀ (t : Time τ) (z : UnitAddCircle), (t : ℝ) < τ → V t *
        ((-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) ^ 2 +
          (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) ^ 2) ≤
        (-n 1 + ev (d0 (dir (perp n) (ξ 0))) t (a.1, a.2, z)) *
            ev (d2 (dir (perp n) (ξ 0))) t (a.1, a.2, z) +
          (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)) *
            ev (d2 (dir (perp n) (ξ 1))) t (a.1, a.2, z) +
          -ev (dir (perp n) ϑ) t (a.1, a.2, z) *
            (n 0 + ev (d0 (dir (perp n) (ξ 1))) t (a.1, a.2, z)))
    (hχ : ∀ k w, w.length ≤ k → ∀ i (t : Time τ) (z : UnitAddCircle),
        |ev (dirs w (f i)) t (a.1, a.2, z)| ≤ χ t * g k a) : Ctx B m₁ K where
  τ := τ
  hτ := hτ
  N := N
  P := P
  n := n
  ϑ := ϑ
  f := f
  ξ := ξ
  a := a
  Λ := Λ
  V := V
  W := W
  G := majo hτ ξ g K a
  time_le := h.time_le
  N_pos := by linarith [h.one_le_N]
  two_le := h.two_le_P
  n0 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [h.unit, sq_nonneg (n 1)])
  n1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [h.unit, sq_nonneg (n 0)])
  smooth_ϑ := h.smooth_ϑ
  flat_ϑ := h.flat_ϑ
  smooth_f := h.smooth_f
  smooth_ξ := h.smooth_ξ
  real := h.real
  null := h.null
  jac := h.jac
  curl := h.curl
  bound_ξ := h.bound_ξ
  bound_ϑ := h.bound_ϑ
  bound_f := h.bound_f
  bound_Z := h.bound_Z
  low t z := h.low t _
  pot := hV
  one_le_Λ := h1
  Λ_le := h2
  weight := hW.weight
  gain := hW.gain
  base := hW.base
  G_nonneg := (majorant_majo h K).nonneg a
  start w hw i := by
    set y := d2 (dirs w (dir (ax 2) (ξ i))) with hy
    have hs : IsSmooth y := (((h.smooth_ξ i).dir _).dirs w).d2
    have e1 : y = dirs (w ++ [2]) (d2 (ξ i)) := by
      rw [dirs_append, dirs_cons, dirs_nil, dir_d2 (h.smooth_ξ i),
        dirs_map d2 d2_shift ((h.smooth_ξ i).dir _)]
    have e2 : dir (ax 2) y = dirs (2 :: (w ++ [2])) (d2 (ξ i)) := by rw [dirs_cons, ← e1]
    refine ⟨fun t => prof hτ y a t + prof hτ (dir (ax 2) y) a t,
      (continuous_prof_right hτ y a).add (continuous_prof_right hτ _ a),
      fun t => add_nonneg (prof_nonneg hτ _ a t) (prof_nonneg hτ _ a t),
      fun t z => abs_ev_le_prof hτ hs a t z, ?_⟩
    rw [intervalIntegral.integral_add ((continuous_prof_right hτ y a).intervalIntegrable _ _)
      ((continuous_prof_right hτ _ a).intervalIntegrable _ _)]
    have h3 : tot hτ y a ≤ allTot hτ ξ K a := by
      rw [e1]; exact tot_le_allTot (by simpa using by omega) i a
    have h4 : tot hτ (dir (ax 2) y) a ≤ allTot hτ ξ K a := by
      rw [e2]; exact tot_le_allTot (by
        simp only [List.length_cons, List.length_append, List.length_nil]; omega) i a
    have h5 := (h.majorant K).nonneg a
    calc _ ≤ allTot hτ ξ K a + allTot hτ ξ K a := add_le_add h3 h4
      _ ≤ _ := by rw [majo]; linarith
  force m hm' w hw i t z := by
    have h3 := hW.force m (hm'.trans hm) t t.2
    have h4 := (h.majorant K).nonneg a
    have h5 : g K a ≤ majo hτ ξ g K a := by
      have : 0 ≤ allTot hτ ξ K a := Finset.sum_nonneg fun _ _ => tot_nonneg hτ _ a
      rw [majo]; linarith
    have h6 : 0 ≤ 2 * W m t := by
      obtain ⟨w1, w2, hw'⟩ := hW.weight m
      linarith [hw'.pos t t.2]
    have h7 := h.two_le_P
    calc _ ≤ χ t * g K a := hχ K w hw i t z
      _ ≤ 2 * W m t * g K a := by gcongr
      _ ≤ 2 * W m t * majo hτ ξ g K a := by gcongr
      _ = 2 * (majo hτ ξ g K a * W m t) := by ring
      _ ≤ P ^ 1 * (majo hτ ξ g K a * W m t) := by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right h7 (mul_nonneg (h4.trans h5) (by linarith))

end Improve

/-- **The improvement lemma.** For all `m` and `k` there is an exponent `C`, depending only on the
exponents `B` of the a priori bounds, such that the following holds for all data with `m ≤ m₀`. At
the initial time all derivatives up to order `k` of the oscillation of the velocity are at most
`P ^ C * N ^ (-m)` times a function of the labels that is bounded and square integrable, with bounds
of size `P ^ C`. The first bound is for the derivative of the velocity in the phase, the second one
for the velocity without its mean over the phase. -/
theorem improve_oscillation (B : ℕ → ℕ) (m k : ℕ) : ∃ C : ℕ, ∀ {τ : ℝ} {hτ : 0 < τ}
    {N P s t₀ t₁ t₂ : ℝ} {m₀ : ℕ} {n : Fin 2 → ℝ} {A : Set (ℝ × ℝ)} {ϑ : TF τ} {f : Fin 2 → TF τ}
    {ξ : Fin 2 → Jet τ} {g : ℕ → ℝ × ℝ → ℝ}, ImproveData B hτ N P s t₀ t₁ t₂ m₀ n A ϑ f ξ g →
    m ≤ m₀ → ∃ G : ℝ × ℝ → ℝ, ImproveMajorant G (P ^ C) ∧
      ∀ (i : Fin 2) (w : List (Fin 3)), w.length ≤ k → ∀ (a b : ℝ) (z : UnitAddCircle),
        |ev (dirs w (dir (ax 2) (d1 (ξ i)))) (initialTime hτ) (a, b, z)| ≤
            P ^ C * (N ^ m)⁻¹ * G (a, b) ∧
          |ev (dirs w (d1 (ξ i) - zmean τ (d1 (ξ i)))) (initialTime hτ) (a, b, z)| ≤
            P ^ C * (N ^ m)⁻¹ * G (a, b) := by
  obtain ⟨E, hE⟩ := all_gains (B := B) (m₁ := m) (K := k + m + 2) m k le_rfl le_rfl
  refine ⟨E + 2 + expG B (k + m + 2), fun {τ hτ N P s t₀ t₁ t₂ m₀ n A ϑ f ξ g} h hm => ?_⟩
  set K := k + m + 2 with hK
  have hP := h.two_le_P
  have hP1 : 1 ≤ P := by linarith
  have hmaj := majorant_majo h K
  refine ⟨majo hτ ξ g K, hmaj.mono (pow_le_pow_right₀ hP1 (by omega)), fun i w hw a b => ?_⟩
  obtain ⟨Λ, V, χ, W, hW, h1, h2, hV, hχ⟩ := exists_family h (a, b)
  obtain ⟨c, hc, hc'⟩ := (hE (mkCtx h (a, b) m K hm hW h1 h2 hV hχ) i).h1.2 w hw
  have hG := hmaj.nonneg (a, b)
  have hN : 0 < N := by linarith [h.one_le_N]
  have hs := h.smooth_ξ i
  have key : ∀ z : UnitAddCircle,
      |ev (dirs w (dir (ax 2) (d1 (ξ i)))) (initialTime hτ) (a, b, z)| ≤
        P ^ (E + 2 + expG B K) * (N ^ m)⁻¹ * majo hτ ξ g K (a, b) := fun z => by
    have h3 : |ev (dirs w (d1 (dir (ax 2) (ξ i)))) (initialTime hτ) (a, b, z)| ≤
        P ^ E * (majo hτ ξ g K (a, b) * W m 0) :=
      (hc' (initialTime hτ) z).trans (hc 0 (left_mem_Icc.mpr hτ.le))
    have h4 := hW.init m hm
    have h5 : (3 : ℝ) ≤ P ^ 2 := by nlinarith
    have h6 : P ^ (E + 2) ≤ P ^ (E + 2 + expG B K) := pow_le_pow_right₀ hP1 (Nat.le_add_right _ _)
    rw [dir_d1 hs]
    calc _ ≤ P ^ E * (majo hτ ξ g K (a, b) * W m 0) := h3
      _ ≤ P ^ E * (majo hτ ξ g K (a, b) * (3 * (N ^ m)⁻¹)) := by gcongr
      _ = P ^ E * 3 * (N ^ m)⁻¹ * majo hτ ξ g K (a, b) := by ring
      _ ≤ P ^ E * P ^ 2 * (N ^ m)⁻¹ * majo hτ ξ g K (a, b) := by gcongr
      _ = P ^ (E + 2) * (N ^ m)⁻¹ * majo hτ ξ g K (a, b) := by rw [pow_add]
      _ ≤ _ := by gcongr
  refine fun z => ⟨key z, ?_⟩
  rw [dirs_sub hs.d1 hs.d1.zmean, dirs_zmean hs.d1]
  refine abs_ev_sub_zmean_le (hs.d1.dirs w) (fun s => ?_) z
  rw [← dirs_dir hs.d1]
  exact key s

end TruthMines.BoussinesqPlaneBlowup
