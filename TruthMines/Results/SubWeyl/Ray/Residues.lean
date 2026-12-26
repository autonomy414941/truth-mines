module

public import TruthMines.Results.SubWeyl.IdealCharacter

/-!
# The principal sublattice and the residue ring

We work with every nonzero integral ideal. The quotient is finite by
the norm calculation. The scaled frame gives the exact normalization
for both the count and the Fourier transform.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

attribute [local instance] domain

def fieldAngle : Angle where
  d := √2
  pos := Real.sqrt_pos.mpr (by norm_num)
  sep := by
    have h := (quadratic 2 (irrational_sqrt_natCast_iff.mp (by
      simpa using irrational_sqrt_two))).sep
    simpa only [quadratic,Nat.cast_ofNat] using h

def point : R ≃+ Points where
  toFun z := (z.re,z.im)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem point_left (z : R) : line fieldAngle.d (point z) = x₁ z := rfl

theorem point_right (z : R) : line (-fieldAngle.d) (point z) = x₂ z := by
  change (z.re:ℝ) + -√2*z.im = _
  rw [neg_mul,← sub_eq_add_neg]; rfl

abbrev Res (q : NonzeroIdeal) := R ⧸ q.val

def Q (q : NonzeroIdeal) := (index q.val : ℝ)

variable (q : NonzeroIdeal)

theorem Q_eq : Q q = |x₁ (gen q)| * |x₂ (gen q)| := by
  rw [← index_real,gen_span]; rfl

theorem Q_ge : 1 ≤ Q q := by
  rw [Q_eq,← point_left,← point_right]
  exact fieldAngle.sep _ ((map_ne_zero_iff point point.injective).mpr (gen_inside q).ne)

theorem Q_pos : 0 < Q q := zero_lt_one.trans_le (Q_ge q)

theorem card_res : Nat.card (Res q) = index q.val := rfl

@[instance_reducible] def finiteRing (q : NonzeroIdeal) : Fintype (Res q) := by
  have hn : Nat.card (Res q) ≠ 0 := by
    rw [card_res]
    have h := (Q_pos q).ne'
    unfold Q at h
    exact_mod_cast h
  letI := Nat.finite_of_card_ne_zero hn
  exact Fintype.ofFinite _

attribute [local instance] finiteRing

theorem card_Q : (Fintype.card (Res q) : ℝ) = Q q := by
  rw [← Nat.card_eq_fintype_card,card_res]; rfl

def residue : Points →+ Res q :=
  (Ideal.Quotient.mk q.val).toAddMonoidHom.comp point.symm.toAddMonoidHom

def lift (r : Res q) := Function.surjInv (Ideal.Quotient.mk_surjective (I := q.val)) r

theorem lift_mk (r : Res q) : Ideal.Quotient.mk q.val (lift q r) = r :=
  Function.surjInv_eq _ _

theorem residual (z : R) : residue q (point z) = Ideal.Quotient.mk q.val z := rfl

def lat : Points →+ Points where
  toFun z := point (gen q * point.symm z)
  map_zero' := by simp
  map_add' z w := by simp [mul_add]

theorem lat_inj : Function.Injective (lat q) :=
  fun _ _ h => point.symm.injective (mul_left_cancel₀ (gen_inside q).ne (point.injective h))

theorem mk_eq (z w : R) :
    Ideal.Quotient.mk q.val z = Ideal.Quotient.mk q.val w ↔ gen q ∣ z-w := by
  rw [Ideal.Quotient.eq,← gen_span q,Ideal.mem_span_singleton]

theorem lat_residue (z : Points) : residue q (lat q z) = 0 := by
  change Ideal.Quotient.mk q.val (gen q * _) = _
  rw [← map_zero (Ideal.Quotient.mk q.val),mk_eq,sub_zero]
  exact dvd_mul_right _ _

def reduce (B : Frame) : Frame := ⟨B.a/x₁ (gen q),B.b/x₂ (gen q)⟩

theorem reduce_vol (B : Frame) : (reduce q B).vol = B.vol / Q q := by
  simp only [reduce,Frame.vol,abs_div,div_mul_div_comm,Q_eq]

theorem reduce_pos {B : Frame} (h : 0 < B.vol) : 0 < (reduce q B).vol := by
  rw [reduce_vol]; exact div_pos h (Q_pos q)

theorem lat_left (B : Frame) (z : Points) :
    B.x fieldAngle (lat q z) = (reduce q B).x fieldAngle z := by
  change line _ (point _) / B.a = line _ z / (B.a/x₁ (gen q))
  rw [point_left,x₁_mul,← point_left (point.symm z),point.apply_symm_apply,div_div_eq_mul_div]
  ring

theorem lat_right (B : Frame) (z : Points) :
    B.y fieldAngle (lat q z) = (reduce q B).y fieldAngle z := by
  change line _ (point _) / B.b = line _ z / (B.b/x₂ (gen q))
  rw [point_right,x₂_mul,← point_right (point.symm z),point.apply_symm_apply,div_div_eq_mul_div]
  ring

def join (r : Res q) (z : Points) := point (lift q r) + lat q z

theorem join_residue (r : Res q) (z : Points) : residue q (join q r z) = r := by
  rw [join,map_add,lat_residue,add_zero,residual,lift_mk]

theorem join_surj (z : Points) : ∃ w, join q (residue q z) w = z := by
  have h : Ideal.Quotient.mk q.val (point.symm z) =
      Ideal.Quotient.mk q.val (lift q (residue q z)) := (lift_mk _ _).symm
  obtain ⟨t,ht⟩ := (mk_eq q _ _).mp h
  refine ⟨point t,?_⟩
  change point _ + point (gen q * point.symm (point t)) = _
  rw [point.symm_apply_apply,← ht,← map_add,add_sub_cancel,point.apply_symm_apply]

def split : Res q × Points ≃ Points :=
  Equiv.ofBijective (fun p => join q p.1 p.2) (by
    constructor
    · rintro ⟨r,z⟩ ⟨s,w⟩ h
      change join q r z = join q s w at h
      have he := congrArg (residue q) h
      rw [join_residue,join_residue] at he
      subst s
      exact Prod.ext rfl (lat_inj q (add_left_cancel h))
    · intro z
      obtain ⟨w,hw⟩ := join_surj q z
      exact ⟨(residue q z,w),hw⟩)

end TruthMines.Results.SubWeyl.Ray
