module

public import TruthMines.Results.CycleColoring.Interval

/-!
# Translation covariance

Adding the same letter y to all variables sends C to (1 − C y)⁻¹ C.
The tuning condition enters precisely when the two correction terms on
the left are compared with the sum of the corrections on the right.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleColoring.Tuning

open Series

variable {α : Type} {x y : Series α}

/-- A denominator of the fractional linear transformation. -/
def br (c y : Series α) : Series α := 1 - c * y

def trans (y c : Series α) : Series α := (br c y)⁻¹ * c

@[simp] theorem br_nil (hy : cf y [] = 0) (c : Series α) : cf (br c y) [] = 1 := by
  simp [br, hy]

@[simp] theorem br_nil' (hy : cf y [] = 0) (c : Series α) : cf (br y c) [] = 1 := by
  simp [br, hy]

theorem br_comm (c y : Series α) : br y c * y = y * br c y := by
  simp [br, mul_sub, sub_mul, mul_assoc]

theorem trans_alt (hy : cf y [] = 0) (c : Series α) : trans y c = c * (br y c)⁻¹ := by
  unfold trans
  conv_rhs => rw [← inv_mul_cancel (br_nil hy c) (c * _), ← mul_assoc (br c y),
    br_comm y c, mul_assoc c, mul_inv (br_nil' hy c), mul_one]

@[simp] theorem trans_nil (hy : cf y [] = 0) (c : Series α) : cf (trans y c) [] = cf c [] := by
  rw [trans, cf_mul_nil, cf_inv_nil (br_nil hy c), one_mul]

theorem trans_eq (hy : cf y [] = 0) (c : Series α) :
    trans y c = c + c * y * trans y c := by
  have e : br c y * trans y c = c := mul_inv_cancel (br_nil hy c) c
  rw [br, sub_mul, one_mul] at e
  exact sub_eq_iff_eq_add.mp e

theorem trans_diff (hy : cf y [] = 0) (c d : Series α) :
    trans y c - trans y d = (br c y)⁻¹ * (c - d) * (br y d)⁻¹ := by
  have e : c - d = c * br y d - br c y * d := by
    unfold br; noncomm_ring
  rw [e, mul_sub, sub_mul, ← mul_assoc (br c y)⁻¹ c,
    mul_assoc ((br c y)⁻¹ * c), mul_inv (br_nil' hy d), mul_one,
    inv_mul_cancel (br_nil hy c), ← trans_alt hy d]
  rfl

theorem trans_factor (hy : cf y [] = 0) (x c : Series α) :
    1 + (x + y) * trans y c = (1 + x * c) * (br y c)⁻¹ := by
  have he : 1 + x * c = br y c + (x + y) * c := by unfold br; noncomm_ring
  rw [trans_alt hy, he, add_mul (br y c), mul_inv (br_nil' hy c), mul_assoc]

theorem term_trans (hy : cf y [] = 0) (hx : cf x [] = 0) (c : Series α) :
    term (x + y) (trans y c) =
      br y c * term x c * br c y + y * br c y := by
  have he : x + y = x * br c y + (1 + x * c) * y := by
    unfold br; noncomm_ring
  have h : cf (1 + x * c) [] = 1 := by simp [hx]
  have hinv : ((br y c)⁻¹)⁻¹ = br y c :=
    inv_eq (cf_inv_nil (br_nil' hy c)) (inv_mul (br_nil' hy c))
  rw [term, trans_factor hy, inv_prod h (cf_inv_nil (br_nil' hy c)), hinv, he, mul_add,
    mul_assoc (br y c) _ ((1 + x * c) * y), inv_mul_cancel h, br_comm]
  simp only [term, mul_assoc]

variable {q : ℕ} (p : Tuning q) {c : Series α} {X : Fin q → Series α}

theorem scale_br (t : ℝ) (h : scale t y = t • y) (c : Series α) :
    scale t (br c y) = br (t • scale t c) y := by
  simp [br, h]

theorem scale_br' (t : ℝ) (h : scale t y = t • y) (c : Series α) :
    scale t (br y c) = br y (t • scale t c) := by
  simp [br, h]

theorem shift_trans (hy : cf y [] = 0) (h : scale p.t y = p.t • y) (c : Series α) :
    p.shift (trans y c) = trans y (p.shift c) := by
  rw [shift, trans, map_mul, scale_inv _ (br_nil hy c), scale_br _ h,
    trans, shift, mul_smul_comm]

theorem D_trans (hy : cf y [] = 0) (h : scale p.t y = p.t • y) (c : Series α) :
    p.D (trans y c) = (br c y)⁻¹ * p.D c * (br y (p.shift c))⁻¹ := by
  rw [D, p.shift_trans hy h, trans_diff hy, D, mul_smul_comm, smul_mul_assoc]

theorem D_trans_inv (hy : cf y [] = 0) (h : scale p.t y = p.t • y)
    (hc : cf c [] = 1) :
    (p.D (trans y c))⁻¹ = br y (p.shift c) * (p.D c)⁻¹ * br c y := by
  apply inv_eq (p.D_nil (by rw [trans_nil hy, hc]))
  rw [p.D_trans hy h]
  simp only [mul_assoc, inv_mul_cancel (br_nil' hy (p.shift c)),
    mul_inv_cancel (p.D_nil hc), inv_mul (br_nil hy c)]

theorem scale_D_trans_inv (hy : cf y [] = 0) (h : scale p.t y = p.t • y)
    (hc : cf c [] = 1) :
    (scale p.t (p.D (trans y c)))⁻¹ =
      br y (p.shift (p.shift c)) * (scale p.t (p.D c))⁻¹ * br (p.shift c) y := by
  rw [← scale_inv _ (p.D_nil (by rw [trans_nil hy, hc])), p.D_trans_inv hy h hc,
    map_mul, map_mul, scale_inv _ (p.D_nil hc), scale_br _ h, scale_br' _ h]
  rfl

theorem left_correction (y : Series α) (hc : cf c [] = 1) :
    br y (p.shift (p.shift c)) * (scale p.t (p.D c))⁻¹ * br (p.shift c) y -
        br y (p.shift c) * (p.D c)⁻¹ * br c y =
      br y (p.shift c) * ((scale p.t (p.D c))⁻¹ - (p.D c)⁻¹) * br (p.shift c) y +
        (p.s * (1+p.t)) • (y * br (p.shift c) y) := by
  have e : br c y = br (p.shift c) y - p.s • (p.D c * y) := by
    rw [← smul_mul_assoc, D_id]
    unfold br; noncomm_ring
  have e' : br y (p.shift (p.shift c)) = br y (p.shift c) +
      (p.s * p.t) • (y * scale p.t (p.D c)) := by
    rw [← mul_smul_comm, ← p.shift_diff]
    unfold br; noncomm_ring
  have h : cf (scale p.t (p.D c)) [] = 1 := by simp [p.D_nil hc]
  rw [e, e', add_mul, smul_mul_assoc, mul_assoc y, mul_inv h, mul_one, add_mul,
    smul_mul_assoc, mul_sub (br y _ * _), mul_smul_comm, mul_assoc (br y _) (p.D c)⁻¹ (p.D c * y),
    inv_mul_cancel (p.D_nil hc), br_comm, mul_sub, sub_mul]
  module

theorem right_correction_gen (hy : cf y [] = 0) (hX : p.Letters X) (c : Series α) :
    (p.s * p.a) • ∑ i, term (X i + y) (trans y c) =
      br y c * ((p.s * p.a) • ∑ i, term (X i) c) * br c y +
        (p.s * ((q : ℝ) * p.a)) • (y * br c y) := by
  simp only [term_trans hy (hX.zero _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul, ← Finset.mul_sum,
    smul_add, mul_smul_comm, smul_mul_assoc]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 2
  ring

theorem right_correction (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2)
    (hy : cf y [] = 0) (hX : p.Letters X) (c : Series α) :
    (p.s * p.a) • ∑ i, term (X i + y) (trans y c) =
      br y c * ((p.s * p.a) • ∑ i, term (X i) c) * br c y +
        (p.s * (1+p.t)) • (y * br c y) := by
  rw [p.right_correction_gen hy hX c, p.tune hcard]

theorem translate (hcard : (q : ℝ) * p.t = (1 + p.t) ^ 2)
    (hy : cf y [] = 0) (h : scale p.t y = p.t • y)
    (hX : p.Letters X) (hc : p.Solves X c) :
    p.Solves (fun i => X i + y) (trans y c) := by
  refine ⟨by rw [trans_nil hy, hc.one], ?_⟩
  rw [p.D_trans_inv hy h hc.one, p.scale_D_trans_inv hy h hc.one, p.shift_trans hy h,
    p.right_correction hcard hy hX, ← sub_eq_iff_eq_add', p.left_correction y hc.one, hc.eqn,
    add_sub_cancel_left]

theorem trans_neg_cancel (hy : cf y [] = 0) (e : Series α) :
    trans y (trans (-y) e) = e := by
  have hny : cf (-y) [] = 0 := by simp [hy]
  set d := trans (-y) e
  have hmul : br d y * br e (-y) = 1 := by
    have hd : d = e * (br (-y) e)⁻¹ := trans_alt hny e
    have hcomm : y * br e (-y) = br (-y) e * y := by
      unfold br; noncomm_ring
    calc br d y * br e (-y)
        = br e (-y) - e * (br (-y) e)⁻¹ * (y * br e (-y)) := by
            rw [hd]; unfold br; noncomm_ring
      _ = br e (-y) - e * ((br (-y) e)⁻¹ * (br (-y) e * y)) := by
            rw [hcomm]; simp only [mul_assoc]
      _ = br e (-y) - e * y := by rw [inv_mul_cancel (br_nil' hny e)]
      _ = 1 := by unfold br; noncomm_ring
  have hinv : (br d y)⁻¹ = br e (-y) := inv_eq (br_nil hy d) hmul
  change (br d y)⁻¹ * d = e
  rw [hinv]
  exact mul_inv_cancel (br_nil hny e) e

theorem untranslate_eqn {e : Series α} (hy : cf y [] = 0) (h : scale p.t y = p.t • y)
    (hX : p.Letters X) (he : p.Solves (fun i => X i + y) e) :
    let c := trans (-y) e
    (scale p.t (p.D c))⁻¹ - (p.D c)⁻¹ =
      (p.s * p.a) • ∑ i, term (X i) (p.shift c) +
        (p.s * ((q : ℝ) * p.a - (1 + p.t))) • ((br y (p.shift c))⁻¹ * y) := by
  intro c
  have hny : cf (-y) [] = 0 := by simp [hy]
  have hc1 : cf c [] = 1 := by rw [trans_nil hny, he.one]
  have htc : trans y c = e := trans_neg_cancel hy e
  have heq : (scale p.t (p.D (trans y c)))⁻¹ - (p.D (trans y c))⁻¹ =
      (p.s * p.a) • ∑ i, term (X i + y) (p.shift (trans y c)) := by
    rw [htc, sub_eq_iff_eq_add', he.eqn]
  rw [p.D_trans_inv hy h hc1, p.scale_D_trans_inv hy h hc1, p.shift_trans hy h,
    p.left_correction y hc1, p.right_correction_gen hy hX (p.shift c)] at heq
  set B₁ := br y (p.shift c)
  set B₂ := br (p.shift c) y
  have hB₁ : cf B₁ [] = 1 := br_nil' hy (p.shift c)
  have hB₂ : cf B₂ [] = 1 := br_nil hy (p.shift c)
  have hsub : B₁ * ((scale p.t (p.D c))⁻¹ - (p.D c)⁻¹) * B₂ =
      B₁ * ((p.s * p.a) • ∑ i, term (X i) (p.shift c)) * B₂ +
        (p.s * ((q : ℝ) * p.a - (1 + p.t))) • (y * B₂) := by
    calc B₁ * ((scale p.t (p.D c))⁻¹ - (p.D c)⁻¹) * B₂
        = (B₁ * ((scale p.t (p.D c))⁻¹ - (p.D c)⁻¹) * B₂ +
            (p.s * (1 + p.t)) • (y * B₂)) - (p.s * (1 + p.t)) • (y * B₂) := by abel
      _ = (B₁ * ((p.s * p.a) • ∑ i, term (X i) (p.shift c)) * B₂ +
            (p.s * ((q : ℝ) * p.a)) • (y * B₂)) - (p.s * (1 + p.t)) • (y * B₂) := by rw [heq]
      _ = _ := by
            rw [add_sub_assoc, ← sub_smul]
            have hs : p.s * ((q : ℝ) * p.a) - p.s * (1 + p.t) =
                p.s * ((q : ℝ) * p.a - (1 + p.t)) := by ring
            rw [hs]
  have hr := congrArg (fun z => B₁⁻¹ * (z * B₂⁻¹)) hsub
  simpa only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
    mul_inv hB₂, mul_one, inv_mul_cancel hB₁] using hr

theorem Letters.add (hX : p.Letters X) (hy : cf y [] = 0) (h : scale p.t y = p.t • y) :
    p.Letters (fun i => X i + y) :=
  ⟨fun i => by simp [hX.zero i, hy], fun i => by rw [map_add, hX.linear i, h, smul_add]⟩

end TruthMines.Results.CycleColoring.Tuning
