module

public import TruthMines.Results.PolynomialPegs.Pattern

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

variable {p q ρ T k W μ : ℝ} {f : ℝ → ℝ}

theorem Slow.affine (h : Slow f) (C : ℝ) (hw : 0 < W) :
    Slow (fun z => f (C + W*z)) := by
  have ha : Tendsto (fun z : ℝ => C + W*z) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop ((z-C)/W)] with t ht
    linarith [(div_le_iff₀ hw).mp ht]
  refine ⟨h.cont.comp (continuous_const.add (continuous_const.mul continuous_id)),
    fun _ => h.pos _,fun _ _ he => h.anti (by nlinarith),h.zero.comp ha,?_⟩
  intro t d c hd hc
  obtain ⟨x,hx,he⟩ := h.flat (C+W*t) (W*d) c (by positivity) hc
  refine ⟨(x-C)/W,(le_div_iff₀ hw).2 (by linarith),?_⟩
  rwa [show C+W*((x-C)/W) = x by field_simp; ring,
    show C+W*((x-C)/W+d) = x + W*d by field_simp; ring]

theorem unscale (hw : 0 < W) (u : Pattern (fun z => f (T+2*k-4*W+W*z))
    p q ρ (4-2*(k/W)) (k/W) μ) :
    Nonempty (Pattern f p q ρ T k μ) := by
  let C := T+2*k-4*W
  have h1 := (div_lt_iff₀ hw).mp (show (2*k)/W < u.a by rw [mul_div_assoc]; exact u.outer)
  have h2 := (div_lt_iff₀ hw).mp (show (2*k)/W < u.b by rw [mul_div_assoc]; exact u.inner)
  have h0 : W*(k/W) = k := by field_simp
  refine ⟨⟨W*u.a,W*u.b,C+W*u.x,C+W*u.y,by linarith,by linarith,?_,?_,?_⟩⟩
  · have hh := u.first
    simp only [mul_add,mul_sub,h0] at hh
    unfold C
    convert hh using 2 <;> ring_nf
  · have hh := u.last
    simp only [mul_add,mul_sub,h0] at hh
    unfold C
    convert hh using 2 <;> ring_nf
  · intro t ht
    let z := (t-C)/W
    have hz : z ∈ uIcc u.x u.y := by
      rw [mem_uIcc] at ht ⊢
      unfold z
      simp only [le_div_iff₀ hw, div_le_iff₀ hw]
      rcases ht with h|h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    obtain ⟨hmin,hor⟩ := u.safe z hz
    have he : t = C+W*z := by unfold z; field_simp; ring
    rw [he]
    simp only [mul_add,mul_sub,h0] at hor
    unfold C
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hmin hw.le],by
      convert hor using 3 <;> ring_nf⟩

theorem Pattern.restrict {S d : ℝ} (P : Pattern f p q ρ T k μ)
    (h : Slow f) (hp : 0 < p) (hq : 0 < q) (hu : 0 < μ) (hs : S ≤ T) (hd : d ≤ k) :
    Nonempty (Pattern f p q ρ S d μ) := by
  refine ⟨⟨P.a,P.b,P.x,P.y,by linarith [P.outer],by linarith [P.inner],?_,?_,?_⟩⟩
  · refine lt_of_le_of_lt (h.anti (by linarith)) (P.first.trans_le ?_)
    apply mul_le_mul_of_nonneg_left _ hu.le
    apply add_le_add <;> apply mul_le_mul_of_nonneg_left (h.anti (by linarith)) (by positivity)
  · refine lt_of_le_of_lt ?_ (P.last.trans_le (mul_le_mul_of_nonneg_left (h.anti (by linarith)) hu.le))
    apply add_le_add <;> apply mul_le_mul_of_nonneg_left (h.anti (by linarith)) (by positivity)
  · intro t ht
    obtain ⟨hle,hor⟩ := P.safe t ht
    refine ⟨by linarith,?_⟩
    exact hor.imp (fun e => le_trans (mul_le_mul_of_nonneg_left (h.anti (by linarith)) (sq_nonneg _))
      (e.trans (mul_le_mul_of_nonneg_left (h.anti (by linarith)) hu.le)))
      (fun e => le_trans (mul_le_mul_of_nonneg_left (h.anti (by linarith)) (sq_nonneg _))
      (e.trans (mul_le_mul_of_nonneg_left (h.anti (by linarith)) hu.le)))

end TruthMines.PolynomialPegs
