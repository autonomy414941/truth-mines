module

public import TruthMines.Results.SquarefulTriples.SlopeMobius

/-!
# Doubling for primitive points on the conics

The harmonic sum in the Möbius sieve costs an arbitrarily small
positive power of the radius.
-/

open Filter Finset Real ArithmeticFunction Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Slope

variable {f : Form} {X Y R ε : ℝ}

lemma harmonic (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 0 < Y → (∑ d ∈ indices Y, 1/(d:ℝ)) ≤ C * Y^ε := by
  let g (d : ℕ) := 1/(d:ℝ)^(ε+1)
  have hg (d : ℕ) : 0 ≤ g d := by unfold g; positivity
  have hs : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine ⟨(∑' d, g d)+1,by have : 0 ≤ ∑' d, g d := tsum_nonneg hg; positivity,?_⟩
  intro Y hY
  calc
    _ ≤ ∑ d ∈ indices Y, g d * Y^ε := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hp,hl⟩ := mem_Icc.mp hd
      have hh : (d:ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp hl
      have ht : 0 < (d:ℝ) := by exact_mod_cast hp
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow ht.le hh hε.le) (hg d))
      unfold g
      rw [rpow_add_one ht.ne']
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((hs.sum_le_tsum _ (fun d _ => hg d)).trans
        (le_add_of_nonneg_right zero_le_one)) (by positivity)

lemma mu_bound (m d : ℕ) : |mu m d| ≤ 1 := by
  unfold mu
  split
  · exact_mod_cast abs_moebius_le_one (n := d)
  · norm_num

lemma primitive_bound (h : f.Coprime) (hR : 0 < R) (hX : 0 < X) (hm : f.Minimum R) :
    |(#(f.points (2*X)) : ℝ) - 4*#(f.points X)| ≤
      factor f * (X/R) * ∑ d ∈ indices (2*X), 1/(d:ℝ) := by
  let F (d : ℕ) := mu (2*f.weight) d
  let G (d : ℕ) := ((all h (2*X/d)).ncard : ℝ) - 4*(all h (X/d)).ncard
  have he : 2 * ((#(f.points (2*X)) : ℝ) - 4*#(f.points X)) =
      ∑ d ∈ indices (2*X), F d * G d := by
    rw [mul_sub,mul_left_comm (2:ℝ) 4,mobius h (by positivity) (le_refl _),mobius h hX.le
      (show X ≤ 2*X by linarith),mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    unfold F G
    ring
  calc
    _ ≤ |2 * ((#(f.points (2*X)) : ℝ)-4*#(f.points X))| := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [he,mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (mu_bound _ _)).trans ?_
      unfold G
      rw [mul_div_assoc]
      exact (doubling h hR (show 0 ≤ X/d by positivity) hm).trans_eq (by ring)

theorem primitive_doubling (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : Form, f.Coprime → f.Reduced → ∀ R X : ℝ,
      0 < R → 0 < X → f.Minimum R →
      |(#(f.points (2*X)) : ℝ) - 4*#(f.points X)| ≤
        K * (f.weight:ℝ)^ε / R * X^(1+ε) := by
  obtain ⟨C,hC,hc⟩ := harmonic hε
  obtain ⟨D,hD,hd⟩ := cost hε
  refine ⟨D*C*2^ε,by positivity,?_⟩
  intro f h hf R X hR hX hm
  refine (primitive_bound h hR hX hm).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hd f h hf) (by positivity)) (hc (2*X) (by positivity))
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  rw [mul_rpow (by norm_num) hX.le,rpow_add hX,rpow_one]
  ring

end SquarefulTriples.Form.Slope
