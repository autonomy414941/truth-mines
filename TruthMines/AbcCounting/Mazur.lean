import TruthMines.AbcCounting.Signed

/-!
# Individual radical constraints

We follow Conjecture 2 of D. M. Kane, *On the Number of ABC Solutions
with Restricted Radical Sizes*. Each cap uses the absolute value of
its own entry. The upper bound is uniform even in the three exponents.
-/

open Filter Real Finset TruthMines.Core.NumberTheory

noncomputable section

namespace AbcCounting

def Restricted (a : ℝ) (x : ℤ) : Prop :=
  (ABC.radical x.natAbs : ℝ) ≤ (x.natAbs : ℝ) ^ a

/-- The ordered signed triples in Mazur's counting problem. -/
def mazur (a b c X : ℝ) : Set Signed :=
  {u | Primitive u ∧ (peak u : ℝ) ≤ X ∧
    Restricted a u.1 ∧ Restricted b u.2.1 ∧ Restricted c u.2.2}

lemma peak_le {u : Signed} {X : ℝ} :
    (peak u : ℝ) ≤ X ↔
      (u.1.natAbs : ℝ) ≤ X ∧ (u.2.1.natAbs : ℝ) ≤ X ∧ (u.2.2.natAbs : ℝ) ≤ X := by
  simp only [peak, Nat.cast_max, max_le_iff]

lemma signed_finite {s : Set Signed} {X : ℝ} (h : ∀ u ∈ s, (peak u : ℝ) ≤ X) :
    s.Finite := by
  let N := (⌈X⌉₊ : ℤ)
  have hi := Set.finite_Icc (-N) N
  refine (hi.prod (hi.prod hi)).subset ?_
  intro u hu
  have hn : peak u ≤ ⌈X⌉₊ := Nat.cast_le.mp ((h u hu).trans (Nat.le_ceil _))
  simp only [peak, max_le_iff] at hn
  change _ ∈ Set.Icc _ _ ∧ _ ∈ Set.Icc _ _ ∧ _ ∈ Set.Icc _ _
  simp only [Set.mem_Icc, N]
  omega

theorem mazur_finite (a b c X : ℝ) : (mazur a b c X).Finite :=
  signed_finite (X := X) fun _ h => h.2.1

lemma radical_submul (m n : ℕ) :
    ABC.radical (m * n) ≤ ABC.radical m * ABC.radical n := by
  simp only [ABC.radical_eq]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
    UniqueFactorizationMonoid.radical_mul_dvd

lemma productRad_le (u : Signed) : (productRad u : ℝ) ≤
    (ABC.radical u.1.natAbs : ℝ) * ABC.radical u.2.1.natAbs * ABC.radical u.2.2.natAbs := by
  unfold productRad
  exact_mod_cast (radical_submul _ _).trans (Nat.mul_le_mul_right _ (radical_submul _ _))

lemma mazur_rad {a b c X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {u : Signed} (hu : u ∈ mazur a b c X) :
    (productRad u : ℝ) ≤ (peak u : ℝ) ^ (a + b + c) := by
  obtain ⟨hp,_,ha',hb',hc'⟩ := hu
  have hh : 0 < (peak u : ℝ) := Nat.cast_pos.mpr (peak_pos hp.1)
  obtain ⟨h₁,h₂,h₃⟩ := peak_le.mp (le_refl (peak u : ℝ))
  rw [rpow_add hh, rpow_add hh]
  apply (productRad_le _).trans
  exact mul_le_mul (mul_le_mul
    (ha'.trans (rpow_le_rpow (by positivity) h₁ ha))
    (hb'.trans (rpow_le_rpow (by positivity) h₂ hb))
    (by positivity) (by positivity))
    (hc'.trans (rpow_le_rpow (by positivity) h₃ hc)) (by positivity) (by positivity)

lemma ratio_of_power {a X h r : ℝ} (ha : 1 ≤ a) (hh : 0 < h) (hhX : h ≤ X)
    (hr : r ≤ h ^ a) : r ≤ X ^ (a - 1) * h := by
  apply hr.trans
  rw [show h ^ a = h ^ (a - 1) * h by rw [← rpow_add_one hh.ne', sub_add_cancel]]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hh.le hhX (sub_nonneg.mpr ha)) hh.le

theorem SignedBound.mazur_upper {ε : ℝ} (hu : SignedBound ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b c X : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      1 ≤ a + b + c → 1 ≤ X →
      ((mazur a b c X).ncard : ℝ) ≤ C * X ^ (a + b + c - 1 + ε) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  intro a b c X ha hb hc habc hX
  have hX' := zero_lt_one.trans_le hX
  have hf := mazur_finite a b c X
  rw [Set.ncard_eq_toFinset_card _ hf, rpow_add hX', mul_comm (X ^ _), ← mul_assoc]
  refine h X _ hX (by positivity) _ ?_
  intro u hu
  have ht := hf.mem_toFinset.mp hu
  exact ⟨ht.1,ht.2.1,ratio_of_power habc (Nat.cast_pos.mpr (peak_pos ht.1.1))
    ht.2.1 (mazur_rad ha hb hc ht)⟩

/-- The constant in front of a power is absorbed into any larger power. -/
lemma power_gap {r s : ℝ} (h : r < s) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, C * X ^ r < X ^ s := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C)] with X hX he
  rw [show s = s - r + r by ring, rpow_add hX]
  exact mul_lt_mul_of_pos_right he (by positivity)

end AbcCounting
