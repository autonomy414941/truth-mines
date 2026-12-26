module

public import TruthMines.Results.SubWeyl.Pair
public import TruthMines.Results.SubWeyl.Poisson
public import TruthMines.Results.SubWeyl.Precision

/-!
# The B-process

Each transform assertion is a statement on the real line. No lattice
identity or estimate is assumed. In the long range it is essential
that a positively oscillating factor misses zero after transformation.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real

def outputs (f : Window) (p : ℕ → ℝ) : Window := fun n => packet (f n) (p n)

def Transform (L : Scale) (U V : Test) :=
  ∀ ⦃u f⦄, U u f → 0 ≤ u → (∀ᶠ n in L.F, Smooth (f n)) ∧
    ∃ p : ℕ → ℝ, ∃ F : Window, L.Size (fun n => |p n|) u ∧ V u F ∧
      Accurate L (outputs f p) F ∧ (0 < u → ∀ᶠ n in L.F, F n 0 = 0)

variable {L : Scale} {A : Angle} {B : ℕ → Frame} {m u v : ℝ} {p q : ℕ → ℝ}

theorem dual_size (A : Angle) (hb : L.Size (volume B) m)
    (hp : L.Size (fun n => |p n|) u) (hq : L.Size (fun n => |q n|) v) :
    L.Size (volume fun n => dual A (B n) (p n) (q n)) (u+v-m) := by
  have hd := A.pos
  have h := ((L.size_const (by positivity : 0 < (2*A.d)^2)).mul (hp.mul hq)).div hb
  rw [zero_add] at h
  exact h.congr (Eventually.of_forall fun n => (dual_volume _ _ _).symm)

theorem factor_size (A : Angle) (hb : L.Size (volume B) m)
    (hp : L.Size (fun n => |p n|) u) (hq : L.Size (fun n => |q n|) v) :
    L.Size (fun n => factor A (B n) (p n) (q n)) (m-(u+v)/2) := by
  have hd := A.pos
  have h := (hb.div (L.size_const (by positivity : 0 < 2*A.d))).div (hp.sqrt.mul hq.sqrt)
  rw [sub_zero,← add_div] at h
  exact h

private theorem dual_transfer {f g F G : Window} {a : ℝ}
    (hf : ∀ᶠ n in L.F, Smooth (f n)) (hg : ∀ᶠ n in L.F, Smooth (g n))
    (hb : L.Size (volume B) m) (hp : L.Size (fun n => |p n|) u)
    (hq : L.Size (fun n => |q n|) v)
    (hF : Tame L F) (hG : Tame L G)
    (he : Accurate L (outputs f p) F) (hu : Accurate L (outputs g q) G)
    (h : L.Upper (fun n => ‖total A (fun i => dual A (B i) (p i) (q i)) F G n‖) a) :
    L.Upper (fun n => ‖total A B f g n‖) (m-(u+v)/2+a) := by
  have hd := dual_size A hb hp hq
  have ht := sum_change A hd hF hG he hu h
  have hs := factor_size A hb hp hq
  apply (hs.upper.mul ht (hs.pos.mono fun n e => e.le)
    (Eventually.of_forall fun n => norm_nonneg _)).mono
  filter_upwards [hf,hg,hb.pos,hp.pos,hq.pos,he.rapid hF,hu.rapid hG,hd.pos,hs.pos]
    with n fn gn bn pn qn en un dn sn
  have hh := scaled_poisson A bn (abs_pos.mp pn) (abs_pos.mp qn) fn gn
    (rapid_product A dn en un).1
  rw [total,hh,norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos sn]
  exact le_rfl

theorem estimate_dual {U V : Test} {w : Pair} (hmild : Mild L V)
    (htr : Transform L U V) (hchild : Estimate L A V w) : Estimate L A U w.B := by
  intro u v f g B m hf hg hu hv ht hb hm
  obtain ⟨hs,p,F,hp,hF,he,hz⟩ := htr hf hu
  obtain ⟨ht',q,G,hq,hG,he',hz'⟩ := htr hg hv
  rw [Pair.dual_cost]
  apply dual_transfer hs ht' hb hp hq (hmild hF) (hmild hG) he he'
  have hd := dual_size A hb hp hq
  by_cases hv' : 0 ≤ u+v-m
  · exact hchild hF hG hu hv ht hd hv'
  · have hz₀ : ∀ᶠ n in L.F, F n 0 * G n 0 = 0 := by
      by_cases hu' : 0 < u
      · filter_upwards [hz hu'] with n hn using by rw [hn,zero_mul]
      · filter_upwards [hz' (by linarith)] with n hn using by rw [hn,mul_zero]
    exact long_zero A hd (lt_of_not_ge hv') (hmild hF) (hmild hG) hz₀ _

theorem basic_dual {U V : Test} (hmild : Mild L V) (htr : Transform L U V) :
    Estimate L A U Pair.root := by
  rw [show Pair.root = Pair.easy.B by norm_num [Pair.root,Pair.easy,Pair.B]]
  exact estimate_dual hmild htr (easy_estimate hmild)

end TruthMines.Results.SubWeyl
