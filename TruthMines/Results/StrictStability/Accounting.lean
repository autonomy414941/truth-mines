module

public import TruthMines.Results.StrictStability.Uniform

/-! Local sums on open words. The error under a cut is bounded without
any dependence on the length of either piece. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def Quasi (f : Word → ℝ) (B : ℝ) : Prop :=
  ∀ v w : Word, |f (v++w) - f v - f w| ≤ B

theorem Quasi.add {f g : Word → ℝ} {a b : ℝ} (hf : Quasi f a) (hg : Quasi g b) :
    Quasi (fun w => f w + g w) (a+b) := by
  intro v w
  dsimp only
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (hf v w),abs_le.mp (hg v w)])

theorem Quasi.scale {f : Word → ℝ} {a : ℝ} (hf : Quasi f a) {b : ℝ} (hb : 0 ≤ b) :
    Quasi (fun w => f w * b) (a*b) := by
  intro v w
  dsimp only
  rw [←sub_mul,←sub_mul,abs_mul,abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_right (hf v w) hb

theorem scan_bound (f : Bool → Word → ℝ) (B : ℝ) (h : ∀ a w, |f a w| ≤ B) (w : Word) :
    |scan f w| ≤ w.length * B := by
  induction w with
  | nil => simp [scan]
  | cons a w ih =>
    rw [scan,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
    exact (abs_add_le _ _).trans (add_le_add (h a w) ih)

theorem scan_quasi (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a v w, |f a (v++w) - f a v| ≤ B * (1/2)^v.length) :
    Quasi (scan f) (2*B) := by
  intro v w
  suffices hh : |scan f (v++w) - scan f v - scan f w| ≤ 2*B*(1-(1/2)^v.length) by
    exact hh.trans (by nlinarith [show 0 ≤ B * (1/2:ℝ)^v.length by positivity])
  induction v with
  | nil => simp [scan]
  | cons a v ih =>
    rw [List.cons_append,scan,scan,List.length_cons,pow_succ]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (h a v w),abs_le.mp ih])

theorem Control.energy_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |energy s w| ≤ w.length * (2*C*s) := scan_bound _ _ h.local_bound w

theorem Control.energy_quasi {C s : ℝ} (h : Control C s) :
    Quasi (energy s) (2*(C*s)) := by
  have hc := h.cpos
  have hs := h.pos
  apply scan_quasi _ _ (by positivity)
  intro a v w
  refine (h.forget a v w).trans ?_
  gcongr
  linarith [h.small]

def full (f : Bool → Word → ℝ) (a : Bool) (v : Word) :=
  if 8 ≤ v.length then f a (v.take 8) else 0

def total (f : Bool → Word → ℝ) := scan (full f)

@[simp] theorem total_nil (f : Bool → Word → ℝ) : total f [] = 0 := rfl
theorem total_cons (f : Bool → Word → ℝ) (a : Bool) (w : Word) :
    total f (a::w) = full f a w + total f w := rfl

theorem full_append (f : Bool → Word → ℝ) (a : Bool) (v w : Word) (hv : 8 ≤ v.length) :
    full f a (v++w) = full f a v := by
  simp [full,hv,List.take_append_of_le_length hv,show 8 ≤ v.length + w.length by omega]

theorem total_step (f : Bool → Word → ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    total f (u++(v++w)) - total f (v++w) = total f (u++v) - total f v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append,List.cons_append,total_cons,total_cons,
      ←List.append_assoc,full_append _ _ _ _ (by simp; omega),List.append_assoc]
    linarith

theorem full_bound (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a w, w.length = 8 → |f a w| ≤ B) (a : Bool) (w : Word) : |full f a w| ≤ B := by
  unfold full
  split
  · exact h a _ (by simp [*])
  · rwa [abs_zero]

theorem total_quasi (f : Bool → Word → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (h : ∀ a w, w.length = 8 → |f a w| ≤ B) : Quasi (total f) (2*(512*B)) := by
  apply scan_quasi _ _ (by positivity)
  intro a v w
  by_cases hv : 8 ≤ v.length
  · rw [full_append _ _ _ _ hv,sub_self,abs_zero]
    positivity
  have hh : (1/2:ℝ)^8 ≤ (1/2:ℝ)^v.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (abs_sub _ _).trans ((add_le_add (full_bound _ _ hb h a _) (full_bound _ _ hb h a _)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hh hb]

def residual (s : ℝ) (a : Bool) (w : Word) :=
  if 8 ≤ w.length then average s a w - jetPoly s (Jet.mix a (w.take 8)) else 0

def rem8 (s : ℝ) := scan (residual s)

theorem Control.residual_bound {C s : ℝ} (h : Control C s) (a : Bool) (w : Word) :
    |residual s a w| ≤ 65537*C*s^9 := by
  unfold residual
  split
  · exact h.order_nine a w ‹_›
  · have := h.cpos
    have := h.pos
    rw [abs_zero]
    positivity

theorem Control.rem_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |rem8 s w| ≤ w.length * (65537*C*s^9) := scan_bound _ _ h.residual_bound _

theorem Control.rem_quasi {C s : ℝ} (h : Control C s) :
    Quasi (rem8 s) (2*(40000000*C*s^9)) := by
  have hc := h.cpos
  have hs := h.pos
  apply scan_quasi _ _ (by positivity)
  intro a v w
  by_cases hv : 8 ≤ v.length
  · have hv' : 8 ≤ (v++w).length := by simp; omega
    simp only [residual,ite_eq_left hv,ite_eq_left hv',List.take_append_of_le_length hv,
      sub_sub_sub_cancel_right]
    refine (h.forget _ _ _).trans ?_
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hv
    rw [hk,pow_add,pow_add]
    have he : (4*s)^k ≤ (1/2:ℝ)^k :=
      pow_le_pow_left₀ (by positivity) (by linarith [h.small]) _
    calc
      _ ≤ C*s*((4*s)^8*(1/2:ℝ)^k) := by gcongr
      _ ≤ _ := by
        nlinarith [show 0 ≤ C*s^9*(1/2:ℝ)^k by positivity]
  have hh : (1/2:ℝ)^8 ≤ (1/2:ℝ)^v.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine (abs_sub _ _).trans ((add_le_add (h.residual_bound a _) (h.residual_bound a _)).trans ?_)
  have hi : 0 ≤ C*s^9 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hi]

end TruthMines.Results.StrictStability
