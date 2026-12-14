module

public import TruthMines.DigitFields.Residue

/-!
# Changing the index by a fixed dilation

For each positive integer D, restrict the ultrafilter to one residue
class and use the new index n for the original Dn+r. Normalized
logarithms multiply by D. The constant residues do not change.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

structure Dilation (σ τ : Sampling) (D : ℝ) where
  pos : 0 < D
  index : ℕ → ℕ
  tendsto : Tendsto index (@along τ) (@along σ)
  factor : Tendsto (fun n => (index n : ℝ) / n) (@along τ) (𝓝 D)

theorem dilate (σ : Sampling) (d : ℕ) (hd : 0 < d) :
    ∃ τ : Sampling, Nonempty (Dilation σ τ d) := by
  let : Sampling := σ
  have hh : ∀ᶠ n in along, ∃ r : Fin d, d * (n/d) + r.val = n :=
    .of_forall fun n => ⟨⟨n % d,Nat.mod_lt _ hd⟩,Nat.div_add_mod _ _⟩
  obtain ⟨r,hr⟩ := Ultrafilter.eventually_exists_iff.mp hh
  let f (n : ℕ) := n / d
  let g (n : ℕ) := d * n + r.val
  have hf : Tendsto f along atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [(eventually_ge_atTop (k*d)).filter_mono along_le] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  let τ : Sampling := ⟨Sampling.filter.map f,by rw [Ultrafilter.coe_map]; exact hf⟩
  have he : @along τ = Filter.map f (@along σ) := Ultrafilter.coe_map f (@Sampling.filter σ)
  refine ⟨τ,⟨⟨by positivity,g,?_,?_⟩⟩⟩
  · rw [he]
    apply tendsto_map'
    exact (show Tendsto id (@along σ) (@along σ) from tendsto_id).congr' (hr.mono fun _ h => h.symm)
  · have ht := (@scale_tendsto τ).const_div_atTop (r.val : ℝ)
    have h := ht.const_add (d:ℝ)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [(@scale_tendsto τ).eventually (eventually_gt_atTop 0)] with n hn
    simp only [g,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ hn.ne']

namespace Dilation

variable {σ τ : Sampling} {D : ℝ} (f : Dilation σ τ D)

theorem change {a b : ℝ} (h : D*a < b) :
    ∀ᶠ n in @along τ, a * f.index n ≤ b * n := by
  have ht := f.factor.mul_const a
  filter_upwards [ht.eventually (gt_mem_nhds h),
    (@scale_tendsto τ).eventually (eventually_gt_atTop 0)] with n hn hp
  change (f.index n : ℝ) / n * a < b at hn
  rw [div_mul_eq_mul_div,mul_comm (f.index n : ℝ)] at hn
  exact ((div_lt_iff₀ hp).mp hn).le

theorem mild {x : ℕ → ℝ} (hx : (@samplingScale σ).Mild x) :
    (@samplingScale τ).Mild (x ∘ f.index) := by
  obtain ⟨a,ha,h⟩ := (@samplingScale σ).mild_iff.mp hx
  refine ⟨D*a+1,(@samplingScale τ).big_of_eventually ?_⟩
  filter_upwards [f.tendsto.eventually h,f.change (lt_add_one (D*a))] with n hn hc
  exact hn.trans (exp_le_exp.mpr hc)

def precomp : @MildSeq σ →+* @MildSeq τ where
  toFun x := ⟨_,f.mild x.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def hom : @Limit σ →+* @Limit τ :=
  Ideal.Quotient.lift ((@samplingScale σ).tinyIdeal ℝ) ((@takeSeq τ).comp f.precomp) (by
    intro x hx
    apply ((@samplingScale τ).residue_eq_zero ℝ (f.precomp x)).mpr
    rw [ExpScale.tiny_iff]
    intro c
    let r := (-c-1) / D
    have hc : D*r < -c := by
      rw [show D*r = -c-1 from mul_div_cancel₀ _ f.pos.ne']
      linarith
    have hb := (@samplingScale σ).tiny_iff.mp
      (show (@samplingScale σ).Tiny x.val from hx) (-r)
    rw [neg_neg] at hb
    filter_upwards [f.tendsto.eventually hb,f.change hc] with n hn h
    exact hn.trans (exp_le_exp.mpr h))

theorem hom_take (x : @MildSeq σ) :
    f.hom (@takeSeq σ x) = @takeSeq τ (f.precomp x) := rfl

theorem hom_real (x : ℝ) :
    f.hom (@real σ x) = @real τ x := rfl

theorem small {x : @Limit σ} {u : ℝ} (h : @Small σ u x) :
    @Small τ (D*u) (f.hom x) := by
  obtain ⟨a,c,rfl,hc,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := exists_between (mul_lt_mul_of_pos_left hc f.pos)
  refine ⟨f.precomp a,b,f.hom_take a,hb',?_⟩
  filter_upwards [f.tendsto.eventually he, f.change hb] with n hn h
  exact hn.trans (exp_le_exp.mpr h)

theorem atMost {x : @Limit σ} {u : ℝ} (h : @AtMost σ u x) :
    @AtMost τ (D*u) (f.hom x) := by
  intro r hr
  have ht := f.small (h (r/D) ((lt_div_iff₀' f.pos).mpr hr))
  rwa [mul_div_cancel₀ _ f.pos.ne'] at ht

theorem level {x : @Limit σ} {u : ℝ} (h : @Level σ u x) :
    @Level τ (D*u) (f.hom x) := by
  obtain ⟨hn,hu,hl⟩ := h
  refine ⟨(map_ne_zero_iff f.hom f.hom.injective).mpr hn,f.atMost hu,?_⟩
  rw [← map_inv₀,← mul_neg]
  exact f.atMost hl

end Dilation

end TruthMines.DigitFields
