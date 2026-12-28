module

public import TruthMines.Results.SphericalPoints.SignCuts

/-!
# The real domain of a reduced chart

Each line meets a region given by three strict positivity tests and
three weak height bounds. The degree sum is independent of the chart.
-/

@[expose] public section

open Polynomial Filter Topology

noncomputable section

namespace SphericalPoints

variable {s : Signature} {e : Equation}

lemma Chart.cuts (f : Chart s e) (u v : ℝ × ℝ) :
    Cuts (4*s.m+2) fun t => f.region (act u v (1,t)) := by
  let P (i : Slot) (t : ℝ) := 0 < coords s (f.over ℝ) (act u v (1,t)) i ∧
    term s e (coords s (f.over ℝ) (act u v (1,t))) i ≤ 1
  let d (i : Slot) := s.n i+s.n i*s.p i
  have hh (i : Slot) : Cuts (d i) (P i) := by
    refine (Cuts.term_bound (p := s.p i) _
      (slice_degree (s.n i) (f.over ℝ i) u v) |e.real i|).congr ?_
    intro t
    rw [eval_slice]
    rfl
  have hd : d .a+d .b+d .c = 4*s.m+2 := by
    simp only [d,s.product]
    have := s.sum
    omega
  rw [← hd]
  refine (Cuts.slots hh).congr ?_
  intro t
  rw [Chart.region,height_le]
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
    fun h i => ⟨h.1 i,h.2 i⟩⟩

namespace Small

variable (f : Small s e)

def domain : Region where
  R := radius s e
  ge := radius_ge s e
  d := 4*s.m+2
  test := f.val.region
  zero_out := f.val.zero_out
  inside u h := by
    simpa using f.inside (u := u) zero_lt_one (by simpa using h.2)
  horizontal y := (f.val.cuts (0,y) (1,0)).congr (by simp [act])
  vertical x := (f.val.cuts (x,0) (0,1)).congr (by simp [act])

lemma interior {u : ℝ × ℝ} (hp : ∀ i, 0 < coords s (f.val.over ℝ) u i)
    (ht : height s e (coords s (f.val.over ℝ) u) < 1) :
    ∀ᶠ v in 𝓝 u, f.domain.test v := by
  let x (i : Slot) (v : ℝ × ℝ) := coords s (f.val.over ℝ) v i
  have hc (i) : Continuous (x i) := by unfold x coords hom; fun_prop
  have he (i) : Continuous (fun v => |e.real i| * |x i v| ^ s.p i) :=
    continuous_const.mul ((hc i).abs.pow _)
  have hl (i) : ∀ᶠ v in 𝓝 u, 0 < x i v := (hc i).continuousAt.eventually
    (lt_mem_nhds (hp i))
  have hu (i) : ∀ᶠ v in 𝓝 u, |e.real i| * |x i v| ^ s.p i < 1 :=
    (he i).continuousAt.eventually (gt_mem_nhds ((term_le _ _ _ i).trans_lt ht))
  filter_upwards [eventually_all.mpr hl,eventually_all.mpr hu] with v h₁ h₂
  exact ⟨h₁,height_le.mpr fun i => (h₂ i).le⟩

lemma area_pos {u : ℝ × ℝ} (hu : f.val.region u) :
    0 < f.domain.area := by
  let r := (1:ℝ)/2
  have hr : 0 < r := by norm_num [r]
  apply f.domain.area_pos (u := (r*u.1,r*u.2))
  apply f.interior
  · intro i
    rw [coords,hom_smul]
    exact mul_pos (pow_pos hr _) (hu.1 i)
  · rw [height_smul,abs_of_pos hr]
    exact (mul_le_of_le_one_right (pow_pos hr _).le hu.2).trans_lt
      (pow_lt_one₀ hr.le (by norm_num [r]) s.mpos.ne')

end Small

end SphericalPoints
