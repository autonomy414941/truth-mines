/-
Adapted from Green24/SharpHighReduce.lean by 102 GPT-6.3 Astra agents.
https://doi.org/10.5281/zenodo.25136342
Apache-2.0. See LICENSE-Apache-2.0 and NOTICE.
Modified for the quantitative integer argument and the Truth Mines module system.
-/
module

public import TruthMines.Results.AffineTriples.HighDefs

/-!
# Reduction of the high-price comparison

The parity blocks have a common support in the three pair products. This
puts their sum under `wrap`, so `Gate` settles the boundary at positive mass.
At zero mass we need only the mixed block. In the remaining region two pair
reductions, up to cyclic rotation, suffice to reach a singleton.
-/

@[expose] public section

namespace TruthMines.Results.AffineTriples.Hi

noncomputable section

/-- Four finer tiles have the same pair-product totals as a single coarse tile. -/
private theorem four_le (f : PhiFacts) {a b c d v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (phi a v d + phi a w c) + (phi b v c + phi b w d) ≤ phi (a+b) (v+w) (c+d) := by
  obtain ⟨P, Q, R, ⟨_, _, _, maj⟩, eq⟩ :=
    f.support (add_nonneg ha hb) (add_nonneg hv hw) (add_nonneg hc hd)
  rw [eq]
  refine (add_le_add (add_le_add (maj ha hv hd) (maj ha hw hc))
    (add_le_add (maj hb hv hc) (maj hb hw hd))).trans ?_
  exact le_of_eq (by ring)

variable {a b c d : Tri} {y v w : ℝ}

private theorem mix_le_wrap (f : PhiFacts) (D : Data b c d y v w) (ha : 0 ≤ a) :
    mix a c d v w + mix b d c v w ≤ wrap (a+b) b (v+w) := by
  have tile (i j : Fin 3) :
      (phi (a i) v (d j) + phi (a i) w (c j)) + (phi (b i) v (c j) + phi (b i) w (d j)) ≤
        phi ((a+b) i) (v+w) (b j) := by
    have hj : b j = c j + d j := congrFun D.split j
    rw [hj]
    exact four_le f (ha i) (D.hb i) (D.hc j) (D.hd j) (D.hw.trans D.hwv) D.hw
  unfold mix wrap
  linarith only [tile 0 1, tile 1 2, tile 2 0]

private theorem gated (f : PhiFacts) (g : Gate) (D : Data b c d y v w)
    (ha : 0 ≤ a) (ht : 0 < tot a) (hty : tot a ≤ y)
    (h : y/2 ≤ tot a ∨ gap a b (tot a) y ≤ 0) :
    mix a c d v w + mix b d c v w ≤
      2*(tot a+y)*(v+w) - (v+w)^2 - (tot a+y)*(v+w)/500000 + max 0 (gap a b (tot a) y) := by
  exact (mix_le_wrap f D ha).trans
    (g ha D.hb rfl D.total ht hty (add_nonneg (D.hw.trans D.hwv) D.hw) D.hz (h.imp_right fun h' => h'.trans (by have := D.hy; positivity)))

/-- No bound on the internal block by itself is required at zero. -/
private theorem score_zero (f : PhiFacts) (D : Data b c d y v w) (ha : 0 ≤ a)
    (ht : tot a = 0) : score a b c d y v w = 0 := by
  have h0 : 0 ≤ a 0 := ha 0
  have h1 : 0 ≤ a 1 := ha 1
  have h2 : 0 ≤ a 2 := ha 2
  have hs : a 0 + a 1 + a 2 = 0 := ht
  have e0 : a 0 = 0 := by linarith only [hs, h0, h1, h2]
  have e1 : a 1 = 0 := by linarith only [hs, h0, h1, h2]
  have e2 : a 2 = 0 := by linarith only [hs, h0, h1, h2]
  have hz (x z : ℝ) (hx : 0 ≤ x) (h : 0 ≤ z) : phi 0 x z = 0 := by
    exact le_antisymm ((f.cap12 (le_refl 0) hx h).trans (by simp)) (f.nonneg (le_refl 0) hx h)
  have hv := D.hw.trans D.hwv
  have ez (i : Fin 3) : phi 0 v (d i) + phi 0 w (c i) = 0 := by
    rw [hz v _ hv (D.hd i), hz w _ D.hw (D.hc i), add_zero]
  simp [score, mix, gap, pair, ht, e0, e1, e2, ez]

private theorem edge (f : PhiFacts) (g : Gate) (D : Data b c d y v w) : Edge b c d y v w := by
  intro a H h
  have ht : 0 ≤ tot a := add_nonneg (add_nonneg (H.ha 0) (H.ha 1)) (H.ha 2)
  rcases ht.eq_or_lt with h0 | hp
  · rw [score_zero f D H.ha h0.symm]
    exact le_max_left _ _
  have hty : tot a ≤ y := by linarith only [H.ht, D.hy]
  have hg := gated f g D H.ha hp hty (h.imp Eq.ge Eq.le)
  rw [max_eq_right H.hg, show 2*(tot a+y)*(v+w) = 2*tot a*(v+w) + 2*y*(v+w) by ring] at hg
  unfold score allowance
  refine le_trans ?_ (le_max_right _ _)
  have hz := add_nonneg (D.hw.trans D.hwv) D.hw
  linarith only [hg, mul_nonneg (sub_nonneg.mpr D.hz) hz, mul_nonneg ht hz,
    mul_nonneg D.hy.le hz]

/-! ### Reduction by cyclic symmetry -/

private def turn (u : Tri) : Tri := fun i => u (i + 1)

private theorem turn_zero (u : Tri) : turn u 0 = u 1 := rfl
private theorem turn_one (u : Tri) : turn u 1 = u 2 := rfl
private theorem turn_two (u : Tri) : turn u 2 = u 0 := rfl

private theorem turn_tot (u : Tri) : tot (turn u) = tot u := by
  simp only [tot, turn_zero, turn_one, turn_two]
  ac_rfl

private theorem turn_gap (a b : Tri) (t y : ℝ) : gap (turn a) (turn b) t y = gap a b t y := by
  have h : pair (turn a) (turn b) = pair a b := by
    simp only [pair, turn_zero, turn_one, turn_two]
    ac_rfl
  rw [gap, gap, h]

private theorem turn_mix (a c d : Tri) (v w : ℝ) :
    mix (turn a) (turn c) (turn d) v w = mix a c d v w := by
  simp only [mix, turn_zero, turn_one, turn_two]
  ac_rfl

private theorem turn_data (D : Data b c d y v w) : Data (turn b) (turn c) (turn d) y v w := by
  exact ⟨fun i => D.hb (i+1), fun i => D.hc (i+1), fun i => D.hd (i+1),
    congrArg turn D.split, (turn_tot b).trans D.total, D.hy, D.hw, D.hwv, D.hz⟩

private theorem turn_inside (H : Inside a b y) : Inside (turn a) (turn b) y := by
  refine ⟨fun i => H.ha (i+1), ?_, ?_⟩
  · simpa only [turn_tot] using H.ht
  · simpa only [turn_tot, turn_gap] using H.hg

/-- A comparison for triples with a specified pattern of zeros. -/
private def Cert (P : Tri → Prop) : Prop :=
  ∀ {a b c d : Tri} {y v w : ℝ}, Data b c d y v w → Inside a b y → P a →
    score a b c d y v w ≤ allowance b c d y v w

private theorem cert_turn {P : Tri → Prop} (h : Cert P) : Cert (fun a => P (turn a)) := by
  intro a b c d y v w D H hP
  simpa only [score, allowance, turn_tot, turn_gap, turn_mix] using
    h (turn_data D) (turn_inside H) hP

private theorem interior (f : PhiFacts) (g : Gate) (s : Single) (p : PairStep) :
    Cert (fun _ => True) := by
  have one : Cert (fun a => a 1 = 0 ∧ a 2 = 0) := by
    intro a b c d y v w D H h
    exact s D (edge f g D) H h.1 h.2
  have two : Cert (fun a => a 2 = 0) := by
    intro a b c d y v w D H h
    refine p D (edge f g D) H ?_
    intro u Hu hfix hz
    have hu : u 2 = 0 := hfix.trans h
    rcases hz with h0 | h1
    · exact cert_turn one D Hu ⟨hu, h0⟩
    · exact one D Hu ⟨h1, hu⟩
  intro a b c d y v w D H _
  refine p D (edge f g D) H ?_
  intro u Hu _ hz
  rcases hz with h0 | h1
  · exact cert_turn two D Hu h0
  · exact cert_turn (cert_turn two) D Hu h1

/-- The two interior steps and the boundary comparison imply the high-price alternative. -/
theorem highOfSteps (f : PhiFacts) (g : Gate) (s : Single) (p : PairStep) : High := by
  intro a b c d t y v w ha hb hc hd hsplit hta hby ht hty hy hw hwv hz
  subst t
  have D : Data b c d y v w := ⟨hb, hc, hd, hsplit, hby, hy, hw, hwv, hz⟩
  rcases ht.eq_or_lt with h0 | hp
  · left
    have h := score_zero f D ha h0.symm
    unfold score at h
    linarith only [h]
  by_cases h : y/2 ≤ tot a ∨ gap a b (tot a) y ≤ 0
  · right
    have hz' := add_nonneg (hw.trans hwv) hw
    linarith only [gated f g D ha hp hty h, mul_nonneg (sub_nonneg.mpr hz) hz',
      mul_nonneg ht hz', mul_nonneg hy.le hz']
  obtain ⟨ht', hg⟩ := not_or.mp h
  have H : Inside a b y := ⟨ha, (not_le.mp ht').le, (not_le.mp hg).le⟩
  have hi := interior f g s p D H trivial
  unfold score allowance at hi
  rcases le_max_iff.mp hi with hR | hRI
  · exact Or.inl (by linarith only [hR])
  · right
    rw [max_eq_right H.hg, show 2*(tot a+y)*(v+w) = 2*tot a*(v+w) + 2*y*(v+w) by ring]
    linarith only [hRI, mul_nonneg ht (add_nonneg (hw.trans hwv) hw)]

end

end TruthMines.Results.AffineTriples.Hi
