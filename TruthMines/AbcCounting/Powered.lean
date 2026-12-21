import TruthMines.AbcCounting.Parameters

/-!
# Mazur's powered numbers

In B. Mazur, *Questions about Powers of Numbers*, Notices of the AMS
47 (2000), pp. 197–198, a nonzero integer x is a-powered if its power
function is at least a. Multiplying the comparison by log rad(x) makes
it valid also at ±1, whose power function is defined to be infinite.
The height cutoff in that paper is strict.
-/

open Filter Real TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace AbcCounting

def Powered (a : ℝ) (x : ℤ) : Prop :=
  x ≠ 0 ∧ a * log (ABC.radical x.natAbs) ≤ log x.natAbs

def poweredTriples (a b c X : ℝ) : Set Signed :=
  {u | Primitive u ∧ (peak u : ℝ) < X ∧
    Powered a u.1 ∧ Powered b u.2.1 ∧ Powered c u.2.2}

lemma powered_iff {a : ℝ} (ha : 0 < a) {x : ℤ} (hx : x ≠ 0) :
    Powered a x ↔ Restricted a⁻¹ x := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (Int.natAbs_pos.mpr hx)
  have hr : 0 < (ABC.radical x.natAbs : ℝ) := by
    rw [ABC.radical_eq]
    exact Nat.cast_pos.mpr (Nat.radical_pos _)
  rw [Powered, and_iff_right hx, Restricted, ← log_le_log_iff hr (by positivity),
    log_rpow hp, le_inv_mul_iff₀ ha]

lemma powered_eq {a b c X : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    poweredTriples a b c X = {u | u ∈ mazur a⁻¹ b⁻¹ c⁻¹ X ∧ (peak u : ℝ) < X} := by
  ext u
  constructor
  · rintro ⟨hp,hX,h₁,h₂,h₃⟩
    exact ⟨⟨hp,hX.le,(powered_iff ha h₁.1).mp h₁,(powered_iff hb h₂.1).mp h₂,
      (powered_iff hc h₃.1).mp h₃⟩,hX⟩
  · rintro ⟨⟨hp,_,h₁,h₂,h₃⟩,hX⟩
    obtain ⟨_,hx,hy,hz⟩ := hp.1
    exact ⟨hp,hX,(powered_iff ha hx).mpr h₁,(powered_iff hb hy).mpr h₂,
      (powered_iff hc hz).mpr h₃⟩

/-- Two-sided estimate with the individual radical exponents of Kane's
Conjecture 2. -/
theorem mazur_of_signed (h : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    {a b c ε : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : 1 < a+b+c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a+b+c-1-ε) < ((mazur a b c X).ncard : ℝ) ∧
      ((mazur a b c X).ncard : ℝ) < X ^ (a+b+c-1+ε) := by
  obtain ⟨C,_,hu⟩ := (h _ (half_pos he)).mazur_upper
  filter_upwards [Moduli.mazur_lower h ha ha' hb hb' hc hc' hd he, eventually_ge_atTop (1:ℝ),
    power_gap (show a+b+c-1+ε/2 < a+b+c-1+ε by linarith) C] with X hl hX hg
  exact ⟨hl,(hu ha.le hb.le hc.le hd.le hX).trans_lt hg⟩

theorem powered_of_signed (h : ∀ δ : ℝ, 0 < δ → SignedBound δ)
    {a b c ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 < a⁻¹+b⁻¹+c⁻¹) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, X ^ (a⁻¹+b⁻¹+c⁻¹-1-ε) < ((poweredTriples a b c X).ncard : ℝ) ∧
      ((poweredTriples a b c X).ncard : ℝ) < X ^ (a⁻¹+b⁻¹+c⁻¹-1+ε) := by
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hc' := zero_lt_one.trans_le hc
  have bound := fun {δ : ℝ} (hδ : 0 < δ) => mazur_of_signed h (inv_pos.mpr ha') (inv_le_one_of_one_le₀ ha)
    (inv_pos.mpr hb') (inv_le_one_of_one_le₀ hb)
    (inv_pos.mpr hc') (inv_le_one_of_one_le₀ hc) hd hδ
  let d := a⁻¹+b⁻¹+c⁻¹-1
  have ht : Tendsto (fun X : ℝ => X / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [bound he, ht.eventually (bound (half_pos he)), eventually_gt_atTop (0:ℝ),
    power_gap (show d-ε < d-ε/2 by linarith) ((2:ℝ)^(d-ε/2))] with X hu hl hX hg
  rw [powered_eq ha' hb' hc']
  let Y := mazur a⁻¹ b⁻¹ c⁻¹ X
  let T := {u | u ∈ Y ∧ (peak u : ℝ) < X}
  have hf : Y.Finite := mazur_finite ..
  have hi : T ⊆ Y := fun _ h => h.1
  have hs : mazur a⁻¹ b⁻¹ c⁻¹ (X/2) ⊆ T := by
    rintro u ⟨hp,hx,hr⟩
    have hu := hx.trans_lt (half_lt_self hX)
    exact ⟨⟨hp,hu.le,hr⟩,hu⟩
  refine ⟨?_,(Nat.cast_le.mpr (Set.ncard_le_ncard hi hf)).trans_lt hu.2⟩
  apply lt_of_lt_of_le _ (Nat.cast_le.mpr (Set.ncard_le_ncard hs (hf.subset hi)))
  apply lt_trans _ hl.1
  change X ^ (d - ε) < (X / 2) ^ (d - ε / 2)
  rwa [div_rpow hX.le (by norm_num), lt_div_iff₀' (by positivity)]

end AbcCounting
