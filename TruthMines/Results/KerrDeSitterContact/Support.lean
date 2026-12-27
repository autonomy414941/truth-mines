module

public import TruthMines.Results.KerrDeSitterContact.Jets
public import TruthMines.Results.KerrDeSitterContact.Radial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public noncomputable section
open Set Filter Topology

namespace TruthMines.Results.KerrDeSitterContact.Model

variable {k : Model} {r x : ℝ}

private theorem quadratic (v a b σ : ℝ) :
    let f := fun t : ℝ => σ * (b + t*v + t^2/2*a - b)
    deriv f 0 = σ*v ∧ deriv (deriv f) 0 = σ*a := by
  intro f
  have e : deriv f = fun t => σ * (v + t*a) := by
    funext t
    have d := hasDerivAt_id' t
    have h := (((((d.mul_const v).const_add b).add
      (((d.fun_pow 2).div_const 2).mul_const a)).sub_const b).const_mul σ)
    exact h.deriv.trans (by ring)
  rw [e]
  exact ⟨by ring, (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add v).const_mul σ
    |>.deriv.trans (by ring)⟩

/-- A radial extremum without strict contact forces a non-timelike point
and the corresponding weak sign of R′. -/
private theorem extreme (h : k.Shell) {S : Set Event} (hs : k.blocked S)
    {q : Event} (hq : q ∈ S) (σ : ℝ) (hn : σ ≠ 0)
    (side : ∀ w ∈ S, 0 ≤ σ * (w.1 - q.1)) :
    0 ≤ k.B q.1 q.2.1 ∧ 0 ≤ σ * deriv k.R q.1 := by
  obtain ⟨hr,hx⟩ := hs.2.1 hq
  have hd := h.positive q.1 hr
  have hj := h.angular hx
  by_contra fail
  apply hs.2.2.2 q hq
  let F := fun w : Event => σ * (w.1 - q.1)
  refine ⟨F,by unfold F; fun_prop,?_,by simp [F],Eventually.of_forall side,?_⟩
  · have df : HasFDerivAt F (σ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) q :=
      (hasFDerivAt_fst.sub_const q.1).const_smul σ
    rw [df.fderiv]
    intro e
    have a := DFunLike.congr_fun e (1,0,0,0)
    exact hn (by simpa using a)
  intro p ne null tg
  let acc := deriv k.D q.1 * (k.D q.1 * p.1) * p.1 -
    k.D q.1 * deriv (fun z => k.H z q.2.1 p) q.1
  have v : σ * (k.D q.1 * p.1) = 0 :=
    (quadratic (k.D q.1 * p.1) acc q.1 σ).1.symm.trans tg
  have hp := (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_left hn)).resolve_left hd.ne'
  have l : k.J q.2.1 * p.2.1^2 = k.B q.1 q.2.1 / k.J q.2.1 * p.2.2^2 := by
    simp only [H,hp,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at null
    linarith
  have hy : p.2.2 ≠ 0 := by
    intro e
    simp only [e,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at l
    have ex := (mul_eq_zero.mp l).resolve_left hj.ne'
    exact ne (Prod.ext hp (Prod.ext (sq_eq_zero_iff.mp ex) e))
  have hb : 0 ≤ k.B q.1 q.2.1 := by
    by_contra! hh
    have a := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hh hj) (sq_pos_of_ne_zero hy)
    exact a.not_ge (l ▸ mul_nonneg hj.le (sq_nonneg _))
  have neg : σ * deriv k.R q.1 < 0 := lt_of_not_ge fun a => fail ⟨hb,a⟩
  have e : F ∘ k.jet q p = fun t : ℝ =>
      σ * (q.1 + t*0 + t^2/2 * (k.D q.1 * deriv k.R q.1 * p.2.2^2/2) - q.1) := by
    funext t
    simp only [Function.comp_apply,F,jet_radial hd.ne' hj.ne' hp,mul_zero,add_zero]
  rw [e,(quadratic 0 _ _ σ).2]
  have n := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos neg hd) (sq_pos_of_ne_zero hy)
  linarith

/-- The two radial extremes are forced to coincide. There is no symmetry
assumption on S, and no common choice of local supports on its boundary. -/
theorem Shell.confine (h : k.Shell) {S : Set Event} (hs : k.blocked S)
    {z : ℝ} (hz : z ∈ Ioo k.b k.c)
    (lower : ∀ q ∈ S, 0 ≤ k.B q.1 q.2.1 → k.R z ≤ k.R q.1) :
    S ⊆ k.wall z := by
  have ne := hs.1.image Prod.fst
  obtain ⟨_,⟨l,hl,rfl⟩,lo⟩ := hs.2.2.1.exists_isLeast ne
  obtain ⟨_,⟨u,hu,rfl⟩,hi⟩ := hs.2.2.1.exists_isGreatest ne
  have low (w : Event) (hw : w ∈ S) : l.1 ≤ w.1 := lo (mem_image_of_mem _ hw)
  have high (w : Event) (hw : w ∈ S) : w.1 ≤ u.1 := hi (mem_image_of_mem _ hw)
  obtain ⟨bl,dl⟩ := extreme h hs hl 1 one_ne_zero (fun w hw => by
    rw [one_mul]; exact sub_nonneg.mpr (low w hw))
  obtain ⟨bu,du⟩ := extreme h hs hu (-1) (by norm_num) (fun w hw => by linarith [high w hw])
  have lr := (hs.2.1 hl).1
  have ur := (hs.2.1 hu).1
  have left : z ≤ l.1 := by
    by_contra! lt
    have d := (h.repulsion lr (h.datum lr bl) hz (lower l hl bl)).1 lt
    linarith
  have right : u.1 ≤ z := by
    by_contra! lt
    have d := (h.repulsion ur (h.datum ur bu) hz (lower u hu bu)).2 lt
    linarith
  have e (w : Event) (hw : w ∈ S) : w.1 = z :=
    le_antisymm ((high w hw).trans right) (left.trans (low w hw))
  intro q hq
  have hb := (extreme h hs hq 1 one_ne_zero (fun w hw => by
    rw [e w hw,e q hq,sub_self,mul_zero])).1
  refine ⟨hs.2.1 hq,e q hq,(h.normSign hz).mpr ?_⟩
  rwa [e q hq] at hb

end TruthMines.Results.KerrDeSitterContact.Model
