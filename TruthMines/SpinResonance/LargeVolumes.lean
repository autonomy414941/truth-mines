module

public import TruthMines.SpinResonance.Dressing
public import TruthMines.SpinResonance.Scale

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

open Filter MeasureTheory

variable {W : ℝ} {K : ℕ}

/-- A distance-d pair in the interior that obstructs every diagonalizer,
even after assigning arbitrary centers to its output labels. -/
def Obstructs (ω : ℤ → ℝ) (N : ℕ) (x : ℤ) (d : ℕ) : Prop :=
  1 ≤ x ∧ x + d ≤ N ∧ (∃ U, Diagonalizes (fields N ω) U) ∧
  ∀ U, Diagonalizes (fields N ω) U → ∀ loc : Sites N → ℤ,
    Spreads U loc x d ∨ Spreads U loc (x+d) d

/-- Almost surely in *all* large volumes the worst obstruction has at
least logarithmic range, with explicit strong-disorder dependence. -/
theorem logarithmic_obstruction (hK : 0 < K) (hs : 512*4^K ≤ W) :
    ∀ᵐ ω ∂iid W, ∀ R : ℝ, 1 < R → 2048*W/K < R →
      ∀ᶠ N : ℕ in atTop, ∃ d : ℕ, Real.log N / Real.log R < d ∧
        ∃ x : ℤ, Obstructs ω N x d := by
  filter_upwards [almost_sure_pairs hK hs] with ω hω
  intro R hR hB
  filter_upwards [log_selection hω hK hs hR hB] with N hN
  obtain ⟨n,⟨x,hx,he,hf⟩,hl,hr⟩ := hN
  have hn : x + n + 1 + buffer n ≤ N := by omega
  refine ⟨n+1, by simpa using hr, x, by omega, by omega, ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using hf.diagonalizers hn

/-- Even measuring commutators only on the vacuum, no one summable
squared envelope works for all sites in arbitrarily large volumes. -/
def Envelope {J : Type} {w : Sites N → ℝ} (L : Labels w J) (loc : J → ℤ)
    (g : ℤ → ℝ) :=
  ∀ p : ℤ, 1 ≤ p → p ≤ N → ∀ i,
    ‖bracket (L.bit i).P (flip N p) (vacuum N)‖^2 ≤ g (loc i - p)

private theorem leakage_tail {J : Type} {w : Sites N → ℝ} {L : Labels w J} {loc : J → ℤ}
    (hi : Function.Injective loc) {g : ℤ → ℝ} (hg : Envelope L loc g)
    {p : ℤ} (h₁ : 1 ≤ p) (h₂ : p ≤ N) {d : ℕ} (h : Leakage L loc p d) :
    ∃ t : Finset ℤ, (∀ a ∈ t, (d:ℤ) ≤ 2*|a|) ∧ 1/4 < ∑ a ∈ t, g a := by
  classical
  obtain ⟨s,hs,_,hb⟩ := h
  let f := fun i => loc i - p
  have hf : Function.Injective f := fun _ _ he => hi (sub_left_inj.mp he)
  refine ⟨s.image f, ?_, ?_⟩
  · intro a ha
    obtain ⟨i,hj,rfl⟩ := Finset.mem_image.mp ha
    exact hs i hj
  · rw [Finset.sum_image hf.injOn]
    exact hb.trans_le (Finset.sum_le_sum (fun i _ => hg p h₁ h₂ i))

theorem no_uniform_envelope (hK : 0 < K) (hs : 512*4^K ≤ W) :
    ∀ᵐ ω ∂iid W, ∀ g : ℤ → ℝ, Summable g → ∀ᶠ N : ℕ in atTop,
      ∀ {J : Type} (L : Labels (fields N ω) J) (loc : J → ℤ),
        Function.Injective loc → ¬Envelope L loc g := by
  filter_upwards [almost_sure_pairs hK hs] with ω hω
  intro g hg
  obtain ⟨s,hs'⟩ := summable_iff_vanishing_norm.mp hg (1/4) (by norm_num)
  obtain ⟨m,hm⟩ := (s.finite_toSet.image (fun a : ℤ => 2 * |a|)).bddAbove
  obtain ⟨n,⟨x,hx,hb,hf⟩,hn⟩ := (hω.and (eventually_ge_atTop m.toNat)).exists
  filter_upwards [eventually_ge_atTop (lengthBound W K n)] with N hN
  intro J L loc hi hen
  have he : x + n + 1 + buffer n ≤ N := by omega
  have ht : ∃ t : Finset ℤ, (∀ a ∈ t, ((n+1:ℕ):ℤ) ≤ 2*|a|) ∧ 1/4 < ∑ a ∈ t, g a := by
    rcases hf N he L loc with h | h
    · exact leakage_tail hi hen (by omega) (by omega) h
    · exact leakage_tail hi hen (by omega) (by omega) h
  obtain ⟨t,ht,ht'⟩ := ht
  have hd : Disjoint t s := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    have h₁ : 2*|a| ≤ m := hm ⟨a,ha',rfl⟩
    have := ht a ha
    omega
  have hh := hs' t hd
  rw [Real.norm_eq_abs] at hh
  exact ht'.not_ge ((le_abs_self _).trans hh.le)

end TruthMines.SpinResonance
