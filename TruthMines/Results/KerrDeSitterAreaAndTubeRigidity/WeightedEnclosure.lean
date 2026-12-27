module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HermitianEnclosure
import Mathlib.Tactic

/-! # Rational weight pairs and the angular-independent Hermitian test -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

private def admissible (b h : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ h ∧ 0 < 360-60*b^2-(h+3*b)^2-240/128 ∧
  0 < 1440-240*b^2-(5*h+11*b)^2-960/128 ∧
  240*(44*h+20*b+5*b*h+3*b^2)^2 <
    4*(360-60*b^2-(h+3*b)^2-240/128)*(1440-240*b^2-(5*h+11*b)^2-960/128)

private theorem calibrated {w : ℤ × ℤ} (hw : w ∈ weights) :
    admissible ((w.1:ℝ)/8) ((w.2:ℝ)/32) := by
  simp [weights] at hw
  rcases hw with h|h|h|h|h|h|h|h|h|h|h|h <;> subst w <;> norm_num [admissible]

private theorem compare_square {s a m q c : ℝ} (hs : 0<s) (hc : 0<c)
    (hm : 0≤m) (ha : 0≤a) (hq : 0≤q)
    (h : c^2*(s*a^2) ≤ m^2*(s*q^2)) : a ≤ m/c*q := by
  by_contra! bad
  have bad' : m*q<c*a := by
    have e := mul_lt_mul_of_pos_right bad hc
    calc m*q = (m/c*q)*c := by field_simp
         _ < a*c := e
         _ = c*a := mul_comm _ _
  have eq := sq_lt_sq' (by linarith [mul_nonneg hm hq]) bad'
  nlinarith only [mul_lt_mul_of_pos_left eq hs,h]

private theorem cap_at_one {i : I} {z : ℂ} (h : i.Holds (Complex.normSq z)) (bound : ‖z‖ ≤ 1) :
    S*‖z‖^2 ≤ (min scale i.hi : ℤ) := by
  rw [Int.cast_min]
  apply le_min
  · have e := pow_le_pow_left₀ (norm_nonneg z) bound 2
    norm_num [scale] at e ⊢; linarith
  · simpa only [Complex.sq_norm] using h.2

theorem field_sound {li gi bi : CI} {ni : I} {L G B : ℂ} {n : ℝ}
    (hl : li.Holds L) (hg : gi.Holds G) (hb : bi.Holds B) (hn : ni.Holds (n^2))
    (npos : 0<n) (lbound : ‖L‖ ≤ n) (gbound : ‖G‖ ≤ 1) (bbound : ‖B‖ ≤ 1)
    (test : fieldTest li gi bi ni = true) : FourCurrent.Margin (1/128) (n^2) L (G-L) B := by
  have ht : (gi.add (CI.smul (-1) li)).Holds (G-L) := by
    simpa [sub_eq_add_neg] using CI.holds_add hg (CI.holds_smul hl (-1))
  simp only [fieldTest] at test
  split at test
  · contradiction
  · simp only [Bool.or_eq_true] at test
    rcases test with coarsePass | direct
    · obtain ⟨w,hw,good⟩ := List.any_eq_true.mp coarsePass
      obtain ⟨bw,hw',u,v,d⟩ := calibrated hw
      simp only [usable,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at good
      let b := min scale bi.norm2.hi
      let h := (gi.add (CI.smul (-1) li)).norm2.hi
      let g := min scale gi.norm2.hi
      have bb : S*‖B‖^2 ≤ (b:ℝ) := cap_at_one (CI.holds_norm2 hb) bbound
      have gg : S*‖G‖^2 ≤ (g:ℝ) := cap_at_one (CI.holds_norm2 hg) gbound
      have hh : S*‖G-L‖^2 ≤ (h:ℝ) := by simpa only [Complex.sq_norm] using (CI.holds_norm2 ht).2
      have nn := hn.1
      have bw0 : 0 ≤ (w.1:ℝ) := by linarith
      have hw0 : 0 ≤ (w.2:ℝ) := by linarith
      have sqdom {x y z m : ℝ} (hy : S*x^2 ≤ y) (hz : z*(y) ≤ m^2*(ni.lo:ℝ)) (zp : 0 ≤ z) :
          z*(S*x^2) ≤ m^2*(S*n^2) := (mul_le_mul_of_nonneg_left hy zp).trans
            (hz.trans (mul_le_mul_of_nonneg_left nn (sq_nonneg m)))
      have bineq : (64:ℝ)*b ≤ (w.1:ℝ)*(w.1:ℝ)*(ni.lo:ℝ) := by exact_mod_cast good.1
      have bnorm : ‖B‖ ≤ (w.1:ℝ)/8*n := by
        apply compare_square (s:=S) (by norm_num) (by norm_num) bw0 (norm_nonneg B) npos.le
        norm_num; apply sqdom bb _ (by norm_num); linarith only [bineq]
      have hnorm : ‖G-L‖ ≤ (w.2:ℝ)/32*n := by
        rcases good.2 with q|⟨wbig,q⟩
        · have q' : (1024:ℝ)*h ≤ (w.2:ℝ)*(w.2:ℝ)*(ni.lo:ℝ) := by exact_mod_cast q
          apply compare_square (s:=S) (by norm_num) (by norm_num) hw0 (norm_nonneg _) npos.le
          norm_num; apply sqdom hh _ (by norm_num); linarith only [q']
        · have wb : (32:ℝ) ≤ w.2 := by exact_mod_cast wbig
          have q' : (1024:ℝ)*g ≤ ((w.2:ℝ)-32)*((w.2:ℝ)-32)*(ni.lo:ℝ) := by exact_mod_cast q
          have gnorm : ‖G‖ ≤ ((w.2:ℝ)-32)/32*n := by
            apply compare_square (s:=S) (by norm_num) (by norm_num) (sub_nonneg.mpr wb) (norm_nonneg G) npos.le
            norm_num; apply sqdom gg _ (by norm_num); linarith only [q']
          linarith only [norm_sub_le G L,lbound,gnorm]
      apply FourCurrent.margin_of_norm_bounds npos hw' bw lbound hnorm bnorm
      · convert u using 1 <;> ring
      · convert v using 1 <;> ring
      · convert d using 1 <;> ring
    · exact direct_sound hl ht hb hn direct

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
