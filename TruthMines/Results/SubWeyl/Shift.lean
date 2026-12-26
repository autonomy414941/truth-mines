module

public import TruthMines.Results.SubWeyl.Window

/-!
# The large correlation

We choose the shifts at the prescribed logarithmic rates p and q, then
choose one worst off-diagonal pair. All pairs enjoy the product-formula
lower bound. No lower bound on an individual side length is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Finset

theorem enlarged {B : Frame} {A : Angle} {W : Points → ℂ}
    (hb : 0 < B.vol) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : ∀ z, W z ≠ 0 → z ∈ B.box A r s)
    {D : Finset Points} (hd : D.Nonempty)
    (hh : ∀ d ∈ D, ∀ e ∈ D, d-e ∈ B.box A 1 1) :
    ∃ S : Finset Points, (S.card : ℝ) ≤ 4*(r+1)*(s+1)*B.vol + 2 ∧
      (∃ a, ∀ x ∈ S, x+a ∈ B.box A (r+1) (s+1)) ∧
      ∀ d ∈ D, ∀ x ∉ S, W (x+d) = 0 := by
  obtain ⟨a,ha⟩ := hd
  let U := (Frame.finite A hb (r+1) (s+1)).toFinset
  let S := U.map (Equiv.subRight a).toEmbedding
  refine ⟨S,?_,?_,?_⟩
  · rw [show S.card = U.card from card_map _]
    exact Frame.count hb (by positivity) (by positivity) (A := A)
      (fun z hz => by simpa [U] using hz)
  · refine ⟨a,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
    change z-a+a ∈ _
    rw [sub_add_cancel]
    simpa [U] using hz
  · intro d hd x hx
    by_contra hn
    apply hx
    apply Finset.mem_map.mpr
    refine ⟨x+a,?_,add_sub_cancel_right _ _⟩
    have hz := hw _ hn
    have hu := hh a ha d hd
    have h : x+a ∈ B.box A (r+1) (s+1) := by
      rw [show x+a = x+d+(a-d) by abel]
      constructor
      · rw [map_add]
        exact (abs_add_le _ _).trans (add_le_add hz.1 hu.1)
      · rw [map_add]
        exact (abs_add_le _ _).trans (add_le_add hz.2 hu.2)
    simpa [U] using h

private theorem one_shift {B : Frame} {A : Angle} {W : Points → ℂ}
    (hb : 0 < B.vol) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hw : ∀ z, W z ≠ 0 → z ∈ B.box A r s)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hv : A.loss < p*q*B.vol) :
    ∃ h : Points, h ≠ 0 ∧ h ∈ B.box A p q ∧
      ‖∑' x, W x‖ ^ 2 ≤ (4*(r+1)*(s+1)*B.vol + 2) *
        (‖corr W 0‖ * (A.loss*(p*q*B.vol)⁻¹) + ‖corr W h‖) := by
  obtain ⟨D,hD,hh⟩ := Frame.supply A hb hp hq
  have hd : 1 < (D.card : ℝ) :=
    (lt_mul_iff_one_lt_right A.loss_pos).mp (hv.trans_le hD)
  have hd' : 1 < D.card := by exact_mod_cast hd
  have hn : D.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,h₁,e,h₂,hne,hm⟩ := worst_shift W hd'
  obtain ⟨S,hS,_,hvS⟩ := enlarged hb hr hs hw hn
    fun a ha b hb => ⟨(hh a ha b hb).1.trans hp', (hh a ha b hb).2.trans hq'⟩
  refine ⟨_,sub_ne_zero.mpr hne,hh d h₁ e h₂,(shift_square hvS hn (norm_nonneg _) hm).trans ?_⟩
  have h0 := zero_lt_one.trans hd
  have hi : (D.card : ℝ)⁻¹ ≤ A.loss*(p*q*B.vol)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [inv_mul_le_iff₀ h0, mul_comm _ A.loss]
    exact hD
  exact mul_le_mul hS (add_le_add_left (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) _)
    (by positivity) ((Nat.cast_nonneg _).trans hS)

variable {L : Scale} {A : Angle} {B : ℕ → Frame} {m p q : ℝ} {f g : Window}

theorem large_shift (A : Angle) (hb : L.Size (volume B) m) (hf : Tame L f) (hg : Tame L g)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < m-p-q) :
    ∃ h : ℕ → Points,
      (∀ᶠ n in L.F, h n ≠ 0 ∧ h n ∈ (B n).box A (L.X (-p) n) (L.X (-q) n)) ∧
      (L.Upper (fun n => ‖corr (weight A (B n) (f n) (g n)) (h n)‖) (p+q) →
        L.Upper (fun n => ‖total A B f g n‖) ((m+(p+q))/2)) := by
  have hm : 0 ≤ m := by linarith
  have hj := trivial_bound A hb (hf.delta (fun _ => 0)) (hg.delta (fun _ => 0))
  rw [max_eq_left hm] at hj
  have he : L.Upper (fun n => ‖corr (weight A (B n) (f n) (g n)) 0‖) m := by
    apply hj.mono
    exact Eventually.of_forall fun n => by
      simpa only [map_zero] using
        (congrArg norm (change_weight A B f g (fun _ => 0) n)).le
  obtain ⟨r,hr,hfr⟩ := hf
  obtain ⟨s,hs,hgs⟩ := hg
  have ht := count_scale hb (hr.add (L.upper_const 1)) (hs.add (L.upper_const 1))
    (hfr.mono fun n e => by linarith [e.1]) (hgs.mono fun n e => by linarith [e.1])
  rw [max_eq_left hm] at ht
  have hv := ((L.size_X (-p)).mul (L.size_X (-q))).mul hb
  have hv' : ∀ᶠ n in L.F, A.loss < L.X (-p) n * L.X (-q) n * volume B n := by
    obtain ⟨a,h₁,h₂⟩ := exists_between (show 0 < -p + -q + m by linarith)
    filter_upwards [hv.lower h₂,(L.big h₁).eventually_gt_atTop A.loss]
      with n hn kn using kn.trans_le hn
  have hu : ∀ᶠ n in L.F, ∃ h : Points, h ≠ 0 ∧
      h ∈ (B n).box A (L.X (-p) n) (L.X (-q) n) ∧
      ‖total A B f g n‖ ^ 2 ≤ (4*(r n+1)*(s n+1)*(B n).vol + 2) *
        (‖corr (weight A (B n) (f n) (g n)) 0‖ *
          (A.loss*(L.X (-p) n*L.X (-q) n*volume B n)⁻¹) +
            ‖corr (weight A (B n) (f n) (g n)) h‖) := by
    filter_upwards [hb.pos,hfr,hgs,hv',L.pos] with n hn fn gn vn ln
    exact one_shift hn (zero_le_one.trans fn.1) (zero_le_one.trans gn.1)
      (fun _ => weight_box fn gn) (L.positive _ _) (L.positive _ _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ln.le))
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ln.le)) vn
  obtain ⟨h,hgood⟩ := Scale.choose_ev hu
  refine ⟨h, hgood.mono fun n e => ⟨e.1,e.2.1⟩, ?_⟩
  intro hk
  have hi := hv.inv.upper.const_mul A.loss A.loss_pos.le
  have hd := he.mul hi (Eventually.of_forall fun _ => norm_nonneg _)
    (hv.inv.pos.mono fun _ i => mul_nonneg A.loss_pos.le i.le)
  rw [show m + -(-p + -q + m) = p+q by ring] at hd
  have hu' := ht.mul (hd.add hk) (by
    filter_upwards [hfr,hgs,hb.pos] with n fn gn bn
    have hrn := zero_le_one.trans fn.1
    have hsn := zero_le_one.trans gn.1
    change 0 < (B n).vol at bn
    positivity) (by
    filter_upwards [hv.inv.pos] with n en
    exact add_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg A.loss_pos.le en.le))
      (norm_nonneg _))
  exact Scale.Upper.sq (hu'.mono (hgood.mono fun _ e => e.2.2))

end TruthMines.Results.SubWeyl
