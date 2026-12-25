module

public import TruthMines.Results.DiffusionSingularity.Budget

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Filter Topology

variable {J Ω : Type} [DecidableEq J] {q : Ω → ℕ} {X : J → Ω → ℝ} {e : J → ℝ}
  {a b j : J} {ε : ℝ}

namespace Hubs

variable (h : Hubs X e a b ε)

include h in
private theorem inject_one (hx : (certificates q X).Bound (X j) 0 (1/2)) (hj : e j = 1) :
    WithCost q X e a b (C 1) (dir a j) := by
  let P := certificates q X
  have hc : 0 < 1-ε := by linarith [h.small]
  let p := C (1-ε)⁻¹ * (C (1-2*ε) + C 2*X j)
  let r := C (1-ε)⁻¹ * (1-C 2*X j)
  have he : P p := P.scale (inv_pos.mpr hc).le (P.add
    (P.const (show 0 ≤ 1-2*ε by linarith [h.small]))
    (P.scale (by norm_num : (0:ℝ) ≤ 2) (hx.nonneg le_rfl)))
  have hr : P r := P.scale (inv_pos.mpr hc).le
    (P.of_ring (P.scale (by norm_num : (0:ℝ) ≤ 2) hx.hi) fun i => by simp; ring)
  have hu : P (C 2 - r) := by
    have hu : P (C (2*(1-ε)) - (1-C 2*X j)) :=
      P.of_ring (P.add (P.const (show 0 ≤ 1-2*ε by linarith [h.small]))
        (P.scale (by norm_num : (0:ℝ) ≤ 2) (hx.nonneg le_rfl))) fun i => by simp; ring
    apply P.of_ring (P.scale (inv_pos.mpr hc).le hu)
    intro i
    unfold r
    simp only [c_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    field_simp
  have hw : P (C 1 - r*(X j-C ε)) :=
    P.of_ring (P.add (P.mul hu (hx.nonneg le_rfl))
      (P.add (P.scale (by norm_num : (0:ℝ) ≤ 2) hx.hi) (P.scale h.pos.le hr))) fun i => by
        simp; ring
  have h₁ := (h.single a j zero_lt_one (by rw [hj,h.ea,one_mul])).smul he
  have h₂ := (h.single j b h.pos (hj.trans h.eb.symm)).smul hr
  rw [h.xa,c_one,one_mul] at h₁
  rw [h.xb,mul_one] at h₂
  apply WithCost.raise _ h hw
  apply (h₁.add h₂).eq
  rw [dir_chain a b j]
  have hid : p*(1-X j) - r*(X j-C ε) = 1 := by
    ext i
    unfold p r
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, c_apply]
    field_simp
    ring
  calc
    _ = (r*(X j-C ε)) • dir (Ω := Ω) a b + (p*(1-X j)-r*(X j-C ε)) • dir (Ω := Ω) a j := by
      ext i t
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
      ring
    _ = _ := by rw [hid, one_smul]

/-- An auxiliary profile may approach zero at a formal boundary.
It needs a nonnegative source there, with strict slack if it is drained. -/
theorem selector {f A B : Ω → ℝ} {δ : ℝ}
    (hx : (certificates q X).Bound (X j) 0 (1/2))
    (hf : f = A - X j*B) (hb : certificates q X B)
    (hs : ∀ᶠ t : ℝ in 𝓝[>] 0, certificates q X (A - C t*B))
    (hc : certificates q X (C δ - (A+X j*B))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : J → ℝ, Hubs X e a b t → e j = 1 →
      WithCost q X e a b (C δ) (f • dir a j) := by
  filter_upwards [hs] with t ht
  intro e h hj
  have h₁ := (h.inject_one hx hj).smul ht
  have h₂ := (h.single j b h.pos (hj.trans h.eb.symm)).smul hb
  rw [h.xb,mul_one] at h₂
  let P := certificates q X
  have hw : P (C δ - (A-C t*B + B*(X j-C t))) :=
    P.of_ring (P.add hc (P.scale (show 0 ≤ 2*t by linarith [h.pos]) hb)) fun i => by simp; ring
  apply WithCost.raise _ h hw
  apply ((show Can q X e _ from h₁).add h₂).eq
  rw [hf, dir_chain a b j]
  ext i x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, c_apply]
  ring

end Hubs

end TruthMines.Results.DiffusionSingularity
