import TruthMines.UnitDistanceDensity5D.HypermetricAngles
import TruthMines.UnitDistanceDensity5D.HypermetricInterpolation

/-!
# Extension of the certificate to continuous radii

Interpolate the four features linearly. The one-point allowance is concave in the
features and the two-point minorant is separately affine. The slack in the table
pays for one interpolation in the first case and two in the second.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

noncomputable section

def mix (p : ℝ) (v w : Feature) : Feature :=
  ⟨(1-p)*v.a+p*w.a, (1-p)*v.b+p*w.b, (1-p)*v.c+p*w.c, (1-p)*v.u+p*w.u⟩

def Fits (r : ℝ) (v : Feature) : Prop :=
  ∃ (i j : ℕ) (a b p : ℝ), Grid i a ∧ Grid j b ∧ a ≤ b ∧ b-a ≤ 1/30 ∧
    p ∈ Set.Icc (0 : ℝ) 1 ∧ r = (1-p)*a+p*b ∧ v = mix p (feature i) (feature j)

theorem fits {r : ℝ} (hr : 0 ≤ r) : ∃ v, Fits r v := by
  by_cases h : 2 ≤ r
  · have hg : Grid 60 r := ⟨le_rfl, Or.inr ⟨rfl,h⟩⟩
    exact ⟨_, 60, 60, r, r, 0, hg, hg, le_rfl, by norm_num, ⟨le_rfl,zero_le_one⟩,
      by ring, rfl⟩
  let i := ⌊30*r⌋₊
  let p := 30*r-i
  have ha : (i : ℝ) ≤ 30*r := Nat.floor_le (by positivity)
  have hb : 30*r < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : i < 60 := by exact_mod_cast (show (i : ℝ) < 60 by linarith)
  refine ⟨_, i, i+1, i/30, ↑(i+1 : ℕ)/30, p, ⟨by omega, Or.inl rfl⟩, ⟨by omega, Or.inl rfl⟩,
    ?_, ?_, ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩, ?_, rfl⟩
  · push_cast; linarith
  · push_cast; linarith
  · dsimp [p]; push_cast; ring

private theorem concave {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (v w : Feature) (k : ℝ) :
    (1-p)*allowance v k + p*allowance w k ≤ allowance (mix p v w) k := by
  have h := mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
    (show 0 ≤ (v.a-w.a)^2 + (v.b-w.b)^2 + (v.c-w.c)^2 by positivity)
  dsimp [mix, allowance]
  linarith only [h]

theorem Fits.single {r : ℝ} {v : Feature} (hv : Fits r v)
    {k : ℕ} (hk : k ∈ Set.Icc 1 11) {x : Space5} (hx : ‖x‖ = 1) : smooth r < allowance v k := by
  obtain ⟨i,j,a,b,p,ha,hb,hab,hw,hp,rfl,rfl⟩ := hv
  have hr := add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ha.nonneg) (mul_nonneg hp.1 hb.nonneg)
  have h := (abs_le.mp (interpolate hab hw hp hx 0)).2
  simp only [dist_zero_right, unit_scale hx hr, unit_scale hx ha.nonneg,
    unit_scale hx hb.nonneg] at h
  refine lt_of_lt_of_le ?_ (concave hp _ _ _)
  linarith only [h, mul_le_mul_of_nonneg_left (grid_single ha hk) (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (grid_single hb hk) hp.1]

private theorem lift_pair {r : ℝ} {v w : Feature} (hv : Fits r v)
    {x : Space5} (hx : ‖x‖ = 1) (y : Space5) (t δ : ℝ)
    (h : ∀ i a, Grid i a → minor (feature i) w t + δ ≤ smooth (dist (a • x) y)) :
    minor v w t + δ - 49/100000 ≤ smooth (dist (r • x) y) := by
  obtain ⟨i,j,a,b,p,ha,hb,hab,hw,hp,rfl,rfl⟩ := hv
  have he : minor (mix p (feature i) (feature j)) w t =
      (1-p)*minor (feature i) w t + p*minor (feature j) w t := by
    dsimp [minor, mix]
    ring
  rw [he]
  linarith only [(abs_le.mp (interpolate hab hw hp hx y)).1,
    mul_le_mul_of_nonneg_left (h i a ha) (sub_nonneg.mpr hp.2),
    mul_le_mul_of_nonneg_left (h j b hb) hp.1]

theorem Fits.pair {r s : ℝ} {v w : Feature} (hv : Fits r v) (hw : Fits s w)
    {x y : Space5} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    minor v w (inner ℝ x y) ≤ smooth (dist (r • x) (s • y)) := by
  suffices hh : minor v w (inner ℝ x y) + 49/100000 - 49/100000 ≤
      smooth (dist (r • x) (s • y)) by simpa using hh
  apply lift_pair hv hx
  intro i a ha
  rw [dist_comm, minor_symm, real_inner_comm]
  have hh := lift_pair hw hy (a • x) (inner ℝ y x) (98/100000)
    (w := feature i) (fun _ _ hb => grid_pair hb ha hy hx)
  linarith only [hh]

end

end TruthMines.UnitDistanceDensity5D.Hypermetric
