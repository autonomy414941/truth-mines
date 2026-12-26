module

public import TruthMines.Results.GaussianPeriods.Frame
public import TruthMines.Results.GaussianPeriods.Moments

/-!
# Simultaneously raising the two paths

In degree n the operator used to kill weight j multiplies both
depth-one displacements by the same nonzero factor 5ⁿ − 5ʲ for
j < n. We carry the normalizing factor along with them, preserving
the parity distinction through all the cancellations.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor
open TruthMines.Results.DeligneEulerSums

theorem multiple_scale {a x : ℂ} (h : Multiple (2*a) x) (c : ℂ) :
    Multiple (2*(c*a)) (c*x) := by
  rw [mul_left_comm]
  exact (Multiple.self c).mul h

namespace Motion

variable {K : IntermediateField ℚ ℂ} {r : Actor associator GausGal false}
    {k : Shift r} {u v : GausGal → Option K → ℂ}
    (h : Motion k K u v) {s t : GausGal} {i d : ℕ}

include h

theorem orbit (s : GausGal) : IsShuffle (k.point atI s) := by
  obtain ⟨G, -, -, p, -⟩ := h.joint s
  exact shuffle_specialize G p shuffle

theorem ordinary (s : GausGal) : IsShuffle (r.Z s) := by
  obtain ⟨G, -, p, -⟩ := h.joint s
  exact shuffle_specialize G p r.kz.toIsShuffle

theorem x_coordinate (s : GausGal) :
    k.point atI s [false] = r.ι (r.χ s) * atI [false] := by
  obtain ⟨G, t, -, p, -⟩ := h.joint s
  apply G.uniq (p [false])
  rw [atI_X]
  convert G.mul (G.rat (1/4)) t using 1 <;> push_cast <;> ring

theorem ker_add (hs : r.χ s = 1) (t : GausGal) (d : ℕ) :
    movement k atI d (s*t) = movement k atI d s + movement k atI d t := by
  have x := h.x_coordinate s
  rw [hs, map_one] at x
  rw [movement_product shuffle (h.orbit s) x (r.acts_ker hs), one_pow, one_mul]

theorem quotient (hs : r.χ s = r.χ t) (d : ℕ) :
    movement k atI d (s/t) = movement k atI d s - movement k atI d t := by
  rw [eq_sub_iff_add_eq, ← h.ker_add (χ_div hs), div_mul_cancel]

theorem ker_pow (hs : r.χ s = 1) (d j : ℕ) :
    movement k atI d (s^j) = j * movement k atI d s := by
  induction j with
  | zero => simp [movement]
  | succ j ih => rw [pow_succ', h.ker_add hs, ih, Nat.cast_succ]; ring

theorem action (hs : k.Level i s) (d : ℕ) :
    movement k atI d ((r.g*s)/(s^(5^i)*r.g)) =
      ((5:ℂ)^(d+1) - 5^i) * movement k atI d s ∧
    r.move (oneY d) ((r.g*s)/(s^(5^i)*r.g)) =
      ((5:ℂ)^(d+1) - 5^i) * r.move (oneY d) s := by
  have ht := (hs.pow (5^i)).ia.ker
  have e : r.χ (r.g*s) = r.χ (s^(5^i)*r.g) := by
    simp only [map_mul, hs.ia.ker, ht, mul_one, one_mul]
  constructor
  · have x := h.x_coordinate r.g
    rw [r.χ_g, map_ofNat] at x
    rw [h.quotient e, movement_product shuffle (h.orbit _) x r.acts_g,
        h.ker_add ht, h.ker_pow hs.ia.ker]
    push_cast
    ring
  · have hw := oneY_count d
    rw [move_div hw e, r.acts_g.move hw, move_add hw ht, move_pow hw hs.ia.ker,
      oneY_length]
    push_cast
    ring

theorem raise_both (hi : i ≤ d+1) :
    ∃ (s : GausGal) (a : ℂ), k.Level i s ∧ a ≠ 0 ∧
      Multiple (2*a) (movement k atI d s - a) ∧ Multiple (2*a) (r.move (oneY d) s) := by
  induction i with
  | zero =>
    obtain ⟨s,hs,ho⟩ := h.odd
    exact ⟨s,normal d,⟨⟨hs, orderGE_zero _⟩, orderGE_zero _⟩, normal_ne d,
      odd_moment shuffle atI_X (h.integral s) ho d, even_moment h.embed s d⟩
  | succ i ih =>
    obtain ⟨s,a,hs,ha,ho,he⟩ := ih (by omega)
    have nz : (5:ℂ)^(d+1) - 5^i ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast (pow_lt_pow_right₀ (by decide : 1 < 5) (show i < d+1 by omega)).ne'
    obtain ⟨x,y⟩ := h.action hs d
    refine ⟨_,_,hs.raise,mul_ne_zero nz ha,?_,?_⟩
    · rw [x, ← mul_sub]
      exact multiple_scale ho _
    · rw [y]
      exact multiple_scale he _


theorem kernel_X (hs : r.χ s = 1) : k.D s [false] = 0 := by
  have x := h.x_coordinate s
  rw [hs, map_one, one_mul] at x
  have e := k.initial (B := atI) shuffle.nil (k.first s) (w := [false]) (by simp)
  rw [x, sub_self, List.length_singleton, pow_one] at e
  exact (mul_eq_zero.mp e.symm).resolve_left period_ne

theorem generator (n : ℕ) (hn : 0 < n) :
    ∃ a s, Test k (word [n]) a s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s,a,hs,ha,ho,he⟩ := h.raise_both (d := d) (i := d+1) le_rfl
  let c := period^(d+1)
  have hc : c ≠ 0 := pow_ne_zero _ period_ne
  have hw := oneY_length d
  rw [movement, k.initial (B := atI) shuffle.nil (s := s) hs.ord hw.le, hw] at ho
  have e : r.move (oneY d) s = c * r.Δ r.ι s (oneY d) := by
    change (Shift.ordinaryShift r).point associator s (oneY d) - associator (oneY d) = _
    rw [(Shift.ordinaryShift r).initial (B := associator) r.kz.nil (s := s) (hs.ia.map _) hw.le, hw]
    rfl
  rw [e] at he
  have o := multiple_scale ho c⁻¹
  have z := multiple_scale he c⁻¹
  change Multiple _ (c⁻¹ * (c * k.D s (oneY d) - a)) at o
  rw [mul_sub, inv_mul_cancel_left₀ hc, oneY_eq] at o
  rw [inv_mul_cancel_left₀ hc, oneY_eq] at z
  have hw' := singleton_weight hn
  refine ⟨_,s,hw'.symm ▸ hs, by omega, mul_ne_zero (inv_ne_zero hc) ha, ?_, ?_⟩
  · exact (k.primitive shuffle hs.ord (h.orbit s)).pivot hn (fun _ => h.kernel_X hs.ia.ker) o
  · rw [hw', word_depth, List.length_singleton]
    have p := (Shift.ordinaryShift r).primitive r.kz.toIsShuffle
      (s := s) (hs.ia.map _) (h.ordinary s)
    refine p.layer hn (fun _ => ?_) z
    change r.Δ r.ι s [false] = 0
    rw [Δ_apply, r.delta_two s _ (by decide), map_zero]

end Motion

end TruthMines.Results.GaussianPeriods
