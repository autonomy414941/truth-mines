module

public import TruthMines.Results.MixedBasisBalance.Signs

/-!
# Uniform approximate positivity on compact frequency sets

Choose the length cutoff, exceptional fraction and transversal bound before
the threshold for heavy sums. The bound for the resulting group sizes is
independent of the dimension. Only now take the dimension large.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MixedBasisBalance
open Finset Real
open scoped BigOperators Classical

private theorem small_factor (A : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ t : ℝ, 0 < t ∧ t * A ≤ e := by
  refine ⟨e / (|A| + 1), by positivity, ?_⟩
  calc
    _ ≤ e / (|A| + 1) * (|A| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity)
    _ = _ := div_mul_cancel₀ _ (by positivity)

/-- Dimension-free choice of the permitted coefficient size once the total
squared size and the two second moments have been bounded. -/
private theorem tolerance (k : ℕ) {A C ε : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {I : Type} [Fintype I] {n : ℕ} (v : I → Dual n), Thin k v →
      ∀ u : ℝ, 0 ≤ u → u ≤ d → Fintype.card I * u^2 = A →
      (∑ z, (mass v u z)^2) ≤ C → (∑ z, (mass v (2*u) z)^2) ≤ C →
      ∀ a : I → ℝ, (∀ i, |a i| ≤ u) → -ε ≤ 𝔼 x, cos (∑ i, a i * χ (v i) x) := by
  let e := ε/8
  have he : 0 < e := by unfold e; positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show 0 < e / (C+1) by positivity)
    (show (1/2:ℝ) < 1 by norm_num)
  have tail := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hr
  obtain ⟨η,hη,hη'⟩ := small_factor (A * (k * C)) (show 0 < e^2 by positivity)
  obtain ⟨B,hB⟩ := transversals k r η hη
  obtain ⟨τ,hτ,hτ'⟩ := small_factor (A * B) he
  obtain ⟨d,hd⟩ := exists_nat_gt (C / τ^2)
  let D := k * (d+1)
  obtain ⟨d₁,hd₁,hd₁'⟩ := small_factor D zero_lt_one
  obtain ⟨d₂,hd₂,hd₂'⟩ := small_factor (A * (D:ℝ)^3 * (C+1)) he
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro I _ n v hv u hu hud hsize hm hm' a ha
  obtain ⟨E,b,hE,hb,hit⟩ := hB v hv.sparse
  let H := univ.filter fun z => τ ≤ mass v u z
  have hcard : H.card ≤ d := Nat.cast_le (α := ℝ) |>.mp ((heavy_bound hm hτ).trans hd.le)
  obtain ⟨g,hg,hgroups⟩ := hv.group H
  have hD (z) : (univ.filter fun i => g i = z).card ≤ D :=
    (hgroups z).trans (Nat.mul_le_mul_left k (Nat.add_le_add_right hcard 1))
  have hdu : D * u ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_min_iff.mp hud).1 (by positivity)).trans hd₁'
  apply cos_lower_of_changes v g a hD ha hu hdu
  intro σ hσ
  refine (changed_weight hv hu hτ hC hm hm' r E b hb hit g
    (fun i j h => hg i j (mem_filter.mpr ⟨mem_univ _,h⟩)) hD σ hσ).trans ?_
  have h1 : √((E.card : ℝ) * u^2 * (k * C)) ≤ e := by
    refine Real.sqrt_le_iff.mpr ⟨he.le, ?_⟩
    calc
      _ ≤ η * Fintype.card I * u^2 * (k * C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (sq_nonneg _)) (by positivity)
      _ = η * (A * (k * C)) := by rw [← hsize]; ring
      _ ≤ _ := hη'
  have h2 : Fintype.card I * B * (u^2 * τ) ≤ e := by
    rw [show (Fintype.card I : ℝ) * B * (u^2 * τ) = τ * (A * B) by rw [← hsize]; ring]
    exact hτ'
  have h3 : Fintype.card I * (D:ℝ)^3 * (u^3 * (C+1)) ≤ e := by
    calc
      _ = u * (A * (D:ℝ)^3 * (C+1)) := by rw [← hsize]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (le_min_iff.mp hud).2 (by positivity)).trans hd₂'
  change _ ≤ ε/2
  linarith [show e = ε/8 from rfl]

/-- Uniform in the frames and in *all* signed coefficients in the indicated
box. The parameter T may be arbitrarily large but is fixed before n. -/
theorem cosine_lower {k : ℕ} (hk : 0 < k) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (L : Frames k n) (a : Ix k n → ℝ),
      (∀ i, |a i| ≤ T / √n) → -ε ≤ 𝔼 x, cos (∑ i, a i * χ (coords L i) x) := by
  let C := k * exp (((k:ℝ) * (4*T))^2 / 2)
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨d,hd,h⟩ := tolerance k (show 0 ≤ (k:ℝ) * T^2 by positivity) hc hε
  let d' := min d (1/2)
  have hd' : 0 < d' := lt_min hd (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt ((T/d')^2)
  refine ⟨N, ?_⟩
  intro n hn L a ha
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  have hn₀ : (0:ℝ) < n := (sq_nonneg _).trans_lt hn'
  let u := T / √n
  have hu : 0 ≤ u := by unfold u; positivity
  have hud : u ≤ d' := by
    rw [show u = T / √n from rfl, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hd']
    exact (Real.le_sqrt (by positivity) hn₀.le).mpr hn'.le
  have hsize : (n:ℝ) * u^2 = T^2 := by
    unfold u
    rw [div_pow, Real.sq_sqrt hn₀.le, mul_div_cancel₀ _ hn₀.ne']
  have hm (w : ℝ) (hw : 0 ≤ w) (hle : w ≤ 2*u) :
      ∑ z, (mass (coords L) w z)^2 ≤ C := by
    have hw1 : |w| ≤ 1 := by
      rw [abs_of_nonneg hw]
      linarith [(le_min_iff.mp hud).2]
    refine (coords_mass_sq hk L w hw1).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (by positivity))
    calc
      _ ≤ n * ((k * (2*(2*u)))^2 / 2) := by gcongr
      _ = (k:ℝ)^2 * 8 * ((n:ℝ) * u^2) := by ring
      _ = _ := by rw [hsize]; ring
  have hu' : Fintype.card (Ix k n) * u^2 = k * T^2 := by
    simp [Ix, mul_assoc, hsize]
  exact h _ (coords_thin L) u hu (le_min_iff.mp hud).1 hu' (hm _ hu (by linarith))
    (hm _ (by positivity) le_rfl) a ha

end TruthMines.Results.MixedBasisBalance
