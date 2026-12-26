module

public import TruthMines.Results.SubWeyl.Ray.Limits

/-!
# Uniform estimate for the centered periodic sum

Use all four scales together, including a possible violation factor.
The gain in the volume makes the normalized bound summable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl.Ray

open Filter Topology Real DiscEight Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {K : Set ℝ}

theorem strict_margin {m b u v j ε : ℝ} (δ : ℝ) (hε : 0 < ε)
    (hj : 0 ≤ j) (_hm : 0 ≤ m) (hc : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : j+m+(b+u+v) = 1) :
    ∃ a, a < j+((1:ℝ)/2-ε/2)*m+(max (b/2) (δ*(b+u+v))+ε*(b+u+v)) ∧
      (m ≤ b+u+v → (m+2*max (b/2) (δ*(b+u+v)))/2 ≤ a) := by
  by_cases h : m ≤ b+u+v
  · refine ⟨_,?_,fun _ => le_rfl⟩
    rcases eq_or_lt_of_le (add_nonneg (add_nonneg hc hu) hv) with ht|ht
    · nlinarith
    · nlinarith [mul_pos hε ht,mul_nonneg hε.le (sub_nonneg.mpr h)]
  · exact ⟨_ - 1,sub_lt_self _ zero_lt_one,fun e => (h e).elim⟩

theorem uniform (w : Word) {F G : E → ℝ → ℂ}
    (hc : IsCompact K) (h0 : (0:ℝ) ∉ K) (hu : IsCompact U)
    (hF : Joint F) (hs : ∀ a ∈ U, tsupport (F a) ⊆ K)
    (hG : Joint G) (ht : ∀ a ∈ U, tsupport (G a) ⊆ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ U, ∀ (c : Coeff) (B : Frame) (p q : ℝ), 1 ≤ B.vol →
      ‖excess c B (character (F a) p) (character (G a) q)‖ ≤
        C * B.vol ^ ((1:ℝ)/2-ε/2) * allowanceFactor w ε c.modl (conductor p q) := by
  by_contra! h
  choose θ hθ c B p q hb hbad using fun n : ℕ => h (n+1) (by positivity)
  let H := fun i : ℕ => (i+1:ℝ)*(B i).vol*full (c i) (p i) (q i)
  have hh : ∀ i : ℕ, (i+1:ℝ) ≤ H i := fun i =>
    (le_mul_of_one_le_right (by positivity) (hb i)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (B i).nonneg) (full_ge _ _ _))
  have hd : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun i => le_trans (le_add_of_nonneg_right zero_le_one) (hh i))
      tendsto_natCast_atTop_atTop
  obtain ⟨L,_,hL⟩ := Scale.realize hd fun i => lt_of_lt_of_le (by positivity) (hh i)
  obtain ⟨j,m,b,u,v,hj,hm,hl,h₁,h₂,he,sj,sm,sb,su,sv⟩ :=
    sizes (L := L) hb (p := p) (q := q) (c := c) (congrFun hL)
  obtain ⟨a,ha,hgood⟩ := strict_margin w.pair.central hε hj hm hl h₁ h₂ he
  have hf := compact_light (L := L) hc hu hF hs hθ
  have hg := compact_light (L := L) hc hu hG ht hθ
  have hu' := mixed w sm sb hm h₁ h₂
    (fun z => log_mix z h₁ su hf hc h0 (Eventually.of_forall fun i => hs _ (hθ i)))
    (fun z => log_mix z h₂ sv hg hc h0 (Eventually.of_forall fun i => ht _ (hθ i)))
    (d := 2*max (b/2) (w.pair.central*(b+u+v)))
    (by linarith [le_max_left (b/2) (w.pair.central*(b+u+v))])
    (by linarith [le_max_right (b/2) (w.pair.central*(b+u+v))]) hgood
  obtain ⟨z,hz,hle⟩ := lower w ε sb su sv
  have hw := sj.mul (sm.rpow ((1:ℝ)/2-ε/2))
  refine ha.not_ge ((hw.mul hz).le (hu'.mono ?_))
  filter_upwards [hw.pos,hle] with i hi zi
  exact (mul_le_mul_of_nonneg_left zi hi.le).trans (hbad i).le

end TruthMines.Results.SubWeyl.Ray
