module

public import TruthMines.Results.SubWeyl.Ray.Period

/-!
# Logarithmic sizes for a moving modulus
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight

abbrev Sequence := ℕ → Coeff

def level (c : Sequence) (n : ℕ) := Q (c n).modl
def small (c : Sequence) (B : ℕ → Frame) (n : ℕ) := reduce (c n).modl (B n)
def sumAt (c : Sequence) (B : ℕ → Frame) (f g : Window) (n : ℕ) :=
  ∑' z, weighted (c n) (B n) (f n) (g n) z

variable {L : Scale} {c : Sequence} {B : ℕ → Frame} {m b : ℝ} {f g : Window}

theorem level_nn (h : L.Size (level c) b) : 0 ≤ b :=
  (L.size_const zero_lt_one).le (h.upper.mono (Eventually.of_forall fun _ => Q_ge _))

theorem small_size (hb : L.Size (volume B) m) (hc : L.Size (level c) b) :
    L.Size (volume (small c B)) (m-b) :=
  (hb.div hc).congr (Eventually.of_forall fun _ => (reduce_vol _ _).symm)

theorem charge {r s : ℕ → ℝ} (hb : L.Size (volume B) m) (hc : L.Size (level c) b)
    (hr : L.Upper r 0) (hs : L.Upper s 0)
    (hpr : ∀ᶠ n in L.F, 0 ≤ r n) (hps : ∀ᶠ n in L.F, 0 ≤ s n) :
    L.Upper (fun n => allowance (c n).modl (B n) (r n) (s n)) (max m b) := by
  have hp := hpr.mono fun n hn => show 0 ≤ 2*r n by positivity
  have hq := hps.mono fun n hn => show 0 ≤ 2*s n by positivity
  have ht := count_scale (small_size hb hc) (hr.const_mul 2 (by norm_num))
    (hs.const_mul 2 (by norm_num)) hp hq
  have he := ht.mul hc.upper (by
    filter_upwards [hp,hq] with n hn kn
    have := (small c B n).nonneg
    positivity) (hc.pos.mono fun _ e => e.le)
  rwa [← max_add_add_right,sub_add_cancel,zero_add] at he

theorem short_bound (hb : L.Size (volume B) m) (hc : L.Size (level c) b) (hm : 0 ≤ m)
    (hf : Tame L f) (hg : Tame L g) :
    L.Upper (fun n => ‖sumAt c B f g n‖) ((m+max m b)/2) := by
  obtain ⟨r,hr,hfr⟩ := hf
  obtain ⟨s,hs,hgs⟩ := hg
  have hp : ∀ᶠ n in L.F, 0 ≤ r n := hfr.mono fun n e => zero_le_one.trans e.1
  have hq : ∀ᶠ n in L.F, 0 ≤ s n := hgs.mono fun n e => zero_le_one.trans e.1
  have ht := count_scale hb hr hs hp hq
  rw [max_eq_left hm] at ht
  have hu := hr.product hs hp hq
  have hn := show ∀ᶠ n in L.F, 0 ≤ r n*s n from
    (hp.and hq).mono fun _ h => mul_nonneg h.1 h.2
  have hv : L.Upper (fun n => (r n*s n)^2) 0 := by simpa [sq] using hu.product hu hn hn
  have hk := ht.mul hv (by
    filter_upwards [hp,hq] with n hn kn
    have := (B n).nonneg
    positivity) (Eventually.of_forall fun _ => sq_nonneg _)
  rw [add_zero] at hk
  have he := (charge hb hc hr hs hp hq).mul hk
    ((hp.and hq).mono fun n e => allowance_nn _ _ e.1 e.2) (by
      filter_upwards [hp,hq] with n hn kn
      have := (B n).nonneg
      positivity)
  rw [add_comm (max m b) m] at he
  refine Scale.Upper.sq (he.mono ?_)
  filter_upwards [hb.pos,hfr,hgs] with n bn fn gn using inside (c n) bn fn gn

end TruthMines.Results.SubWeyl.Ray
