module

public import TruthMines.Sandglass.Edges

/-!
# Concavity of the cost of inserting a coordinate

Writing φ(x)=(1+x) h(x/(1+x)) transfers concavity of binary
entropy to the cost, including at the zero endpoint.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open scoped Classical

private theorem perspective {x : ℝ} (hx : 0 ≤ x) :
    phi x = (1+x) * binEntropy (x/(1+x)) := by
  rcases hx.eq_or_lt with he | hx
  · simp [← he]
  have h : 0 < 1+x := by positivity
  simp only [phi,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  rw [show 1-x/(1+x)=1/(1+x) by field_simp; ring,
    log_div hx.ne' h.ne',log_div one_ne_zero h.ne',log_one]
  field_simp
  ring

theorem phi_mix {x y s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    s * phi x + t * phi y ≤ phi (s*x+t*y) := by
  have hp : 0 < 1+(s*x+t*y) := by positivity
  have hm {a : ℝ} (ha : 0 ≤ a) : a/(1+a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  let u := s * (1+x) / (1+(s*x+t*y))
  let v := t * (1+y) / (1+(s*x+t*y))
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have huv : u+v=1 := by unfold u v; field_simp; linarith
  have he : u*(x/(1+x))+v*(y/(1+y)) = (s*x+t*y)/(1+(s*x+t*y)) := by
    unfold u v
    field_simp
  have hh := strictConcave_binEntropy.concaveOn.2 (hm hx) (hm hy) hu hv huv
  simp only [smul_eq_mul,he] at hh
  rw [perspective hx,perspective hy,perspective (by positivity : 0 ≤ s*x+t*y)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hp.le)
  unfold u v
  field_simp
  exact le_of_eq (by ring)

end TruthMines.Sandglass
