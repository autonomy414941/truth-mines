module

public import TruthMines.Results.HardSquareMixing.Grid

/-!
# Propagation of sensitivity along paths of messages

The two boundary conditions fix only the endpoints of each path.
Interpolate linearly at the leaves. Above them use the exact hard-core
recursion on the paths. The bound on a sum of children is retained for
every common supporting slope, so the parent may choose one at its
current message.
-/

@[expose] public section

namespace TruthMines.Results.HardSquareMixing

noncomputable section

open Real Set

variable {ι : Type} {a A U α B x y z u : ℝ} {g : Geometry ι}
  {C : Contraction g A U α} {i : ι} {d : Site} {l : List (Site × ι)}

def Connects (C : Contraction g A U α) (B : ℝ) (i : ι) (x y : ℝ) : Prop :=
  ∃ f f' : ℝ → ℝ, f 0 = x ∧ f 1 = y ∧
    ∀ p ∈ Icc 0 1, HasDerivAt f (f' p) p ∧ f p ∈ Icc 0 (log (1+A)) ∧
      |f' p| ≤ B * C.w i (f p)

def Aggregate (C : Contraction g A U α) (B : ℝ) (l : List (Site × ι)) (x y : ℝ) : Prop :=
  ∃ f f' : ℝ → ℝ, f 0 = x ∧ f 1 = y ∧
    ∀ p ∈ Icc 0 1, HasDerivAt f (f' p) p ∧ 0 ≤ f p ∧
      ∀ t c, Support A C.w t c → |f' p| ≤ B * (charge c l + t * f p)

lemma Connects.start (C : Contraction g A U α) (i : ι)
    (hx : x ∈ Icc 0 (log (1+A))) (hy : y ∈ Icc 0 (log (1+A))) :
    Connects C (log (1+A)) i x y := by
  refine ⟨fun p => x+p*(y-x), fun _ => y-x, by simp, by simp, ?_⟩
  intro p hp
  have hm : x+p*(y-x) ∈ Icc 0 (log (1+A)) := by
    rw [show x+p*(y-x) = mix p x y by unfold mix; ring]
    exact ⟨(mix_const _ _).symm.le.trans (mix_mono hp hx.1 hy.1),
      (mix_mono hp hx.2 hy.2).trans (mix_const _ _).le⟩
  refine ⟨?_, hm, ?_⟩
  · simpa only [one_mul] using (((hasDerivAt_id' p).mul_const (y-x)).const_add x)
  apply le_trans _ (le_mul_of_one_le_right (hx.1.trans hx.2) (C.bounds _ _ hm).1)
  exact abs_le.mpr ⟨by linarith [hx.2,hy.1], by linarith [hy.2,hx.1]⟩

lemma Aggregate.empty (C : Contraction g A U α) (B : ℝ) :
    Aggregate C B [] 0 0 := by
  refine ⟨fun _ => 0, fun _ => 0, rfl, rfl, fun p _ =>
    ⟨hasDerivAt_const _ _, le_rfl, ?_⟩⟩
  simp [charge]

lemma Aggregate.cons (hB : 0 ≤ B) (h : Connects C B i x y)
    (e : Aggregate C B l z u) : Aggregate C B ((d,i)::l) (x+z) (y+u) := by
  obtain ⟨f,f',hf,hf',r⟩ := h
  obtain ⟨s,s',hs,hs',q⟩ := e
  refine ⟨fun p => f p + s p, fun p => f' p + s' p, by simp only [hf,hs], by simp only [hf',hs'], ?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := r p hp
  obtain ⟨q₁,q₂,q₃⟩ := q p hp
  refine ⟨h₁.add q₁, add_nonneg h₂.1 q₂, ?_⟩
  intro t c hc
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left (hc i _ h₂) hB)
  apply (abs_add_le _ _).trans
  apply (add_le_add h₄ (q₃ t c hc)).trans
  change _ ≤ B * (c i + charge c l + t * (f p + s p))
  exact le_of_eq (by ring)

lemma cost_deriv {s : ℝ → ℝ} {p v : ℝ} (ha : 0 ≤ a) (h : HasDerivAt s v p) :
    HasDerivAt (fun x => cost a (s x)) (-(occupancy (ratio a (s p)) * v)) p := by
  have e := ((h.neg.exp.const_mul a).const_add 1).log
    (by change 1 + ratio a (s p) ≠ 0; exact ne_of_gt (by linarith [ratio_nonneg ha (s p)]))
  convert e using 1
  · rfl
  unfold occupancy ratio
  simp only [Pi.neg_apply]
  ring

lemma Aggregate.parent (ha : 0 ≤ a) (ha' : a ≤ A) (hB : 0 ≤ B)
    (e : Aggregate C B (g.slots i) x y) :
    Connects C (B*α) i (cost a x) (cost a y) := by
  obtain ⟨s,s',hs,hs',q⟩ := e
  refine ⟨fun p => cost a (s p), fun p => -(occupancy (ratio a (s p)) * s' p),
    by simp only [hs], by simp only [hs'], ?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := q p hp
  have hm := cost_mem ha ha' h₂
  refine ⟨cost_deriv ha h₁,hm,?_⟩
  obtain ⟨t,c,r,ht,hc,hr,hr',hh,b⟩ := C.test i _ hm
  have ho : 0 ≤ occupancy (ratio a (s p)) := by
    have := ratio_nonneg ha (s p)
    unfold occupancy
    positivity
  rw [abs_neg, abs_mul, abs_of_nonneg ho]
  apply (mul_le_mul_of_nonneg_left (h₃ t c hh) ho).trans
  rw [mul_left_comm, mul_assoc B]
  exact mul_le_mul_of_nonneg_left
    ((tangent_bound ha ha' hr hr' (charge_nonneg hc _) ht _).trans b) hB

lemma Connects.marginal (hB : 0 ≤ B) (h : Connects C B i x y) :
    |(1-exp (-y)) - (1-exp (-x))| ≤ B * U := by
  obtain ⟨f,f',hf,hf',r⟩ := h
  let F (t : ℝ) := 1-exp (-f t)
  let D (t : ℝ) := exp (-f t)*f' t
  have he (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt F (D t) t := by
    simpa [F,D] using (((r t ht).1.neg.exp).const_sub 1)
  have bd (t : ℝ) (ht : t ∈ Ico 0 1) : ‖D t‖ ≤ B * U := by
    obtain ⟨_,hr,hd⟩ := r t (Ico_subset_Icc_self ht)
    unfold D
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hr.1))).trans
    exact hd.trans (mul_le_mul_of_nonneg_left (C.bounds _ _ hr).2 hB)
  simpa only [F,hf,hf',Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => (he t ht).hasDerivWithinAt) bd

end

end TruthMines.Results.HardSquareMixing
