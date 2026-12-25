module

public import TruthMines.Results.DiffusionSingularity.Curve

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form Real
variable (n : ℕ) {f g : ℝ → ℝ} {y dr ds : ℝ}

/-- Interpret the two algebraic derivations along an arbitrary path. -/
lemma along_form (p : Form) (ht : f y < finish)
    (hr : HasDerivAt (fun r => radius (f r) (g r)) dr y)
    (hs : HasDerivAt (fun r => remaining (f r)) ds y) :
    HasDerivAt (fun r => p.val (point n (f r) (g r)))
      ((dr * (der false p).val (point n (f y) (g y)) +
        ds * (der true p).val (point n (f y) (g y))) / radius (f y) (g y)) y := by
  have hd := (radius_pos (g y) ht).ne'
  induction p with
  | K k =>
    apply (hasDerivAt_const _ k).congr_deriv
    simp [der]
  | A =>
    apply (hasDerivAt_const _ (exponent n)).congr_deriv
    simp [der]
  | Z =>
    apply (hs.fun_div hr hd).congr_deriv
    change _ = (dr*(0 - remaining (f y)/radius (f y) (g y)) + ds*1)/_
    field_simp
    ring
  | V =>
    apply hr.congr_deriv
    change _ = (dr*radius (f y) (g y) + ds*0)/_
    field_simp
    ring
  | W =>
    apply (hr.rpow_const (p := exponent n) (.inl hd)).congr_deriv
    change _ = (dr*(exponent n * radius (f y) (g y) ^ exponent n) + ds*0)/_
    rw [rpow_sub_one hd]
    ring
  | plus p q hp hq =>
    apply (hp.fun_add hq).congr_deriv
    change _ = (dr*((der false p).val (point n (f y) (g y)) +
      (der false q).val (point n (f y) (g y))) +
      ds*((der true p).val (point n (f y) (g y)) +
      (der true q).val (point n (f y) (g y))))/_
    ring
  | minus p q hp hq =>
    apply (hp.fun_sub hq).congr_deriv
    change _ = (dr*((der false p).val (point n (f y) (g y)) -
      (der false q).val (point n (f y) (g y))) +
      ds*((der true p).val (point n (f y) (g y)) -
      (der true q).val (point n (f y) (g y))))/_
    ring
  | times p q hp hq =>
    apply (hp.fun_mul hq).congr_deriv
    simp only [der, val, val_add, Pi.add_apply, Pi.mul_apply]
    ring

lemma along_lift (p : Form) (ht : f y < finish)
    (hr : HasDerivAt (fun r => radius (f r) (g r)) dr y)
    (hs : HasDerivAt (fun r => remaining (f r)) ds y) :
    HasDerivAt (fun r => lifted p n (f r) (g r))
      (amplitude n (f y) (g y) / radius (f y) (g y) *
       (dr * p.slope.val (point n (f y) (g y)) +
        ds * (der true p).val (point n (f y) (g y)))) y := by
  have hd := (radius_pos (g y) ht).ne'
  have hw := (power_pos n (g y) ht).ne'
  have ha := (hr.rpow_const (p := exponent n) (.inl hd)).fun_inv hw
  apply (ha.fun_mul (along_form n p ht hr hs)).congr_deriv
  rw [rpow_sub_one hd]
  simp only [Form.slope,val_sub,val_mul,val_A,Pi.sub_apply,Pi.mul_apply,amplitude]
  change _ = _ * (dr*((der false p).val (point n (f y) (g y)) -
    exponent n * p.val (point n (f y) (g y))) + _)
  unfold power at *
  field_simp
  ring

variable {t : ℝ} (x : ℝ)

lemma radius_space : HasDerivAt (radius t) (sin x) x := by
  apply (((hasDerivAt_cos x).const_sub 1).const_add (remaining t)).congr_deriv
  simp

lemma lifted_time (p : Form) (ht : t < finish) :
    HasDerivAt (fun r => lifted p n r x)
      (amplitude n t x / radius t x * p.time (point n t x)) t := by
  have hs : HasDerivAt remaining (-1) t := (hasDerivAt_id' t).const_sub finish
  have hr : HasDerivAt (fun r => radius r x) (-1) t := hs.add_const (1-cos x)
  apply (along_lift n (f := fun r => r) (g := fun _ => x) p ht hr hs).congr_deriv
  simp only [time,Pi.sub_apply,Pi.zero_apply,Pi.add_apply]
  ring

lemma lifted_space (p : Form) (ht : t < finish) :
    HasDerivAt (lifted p n t)
      (sin x * lifted p.slope n t x / radius t x) x := by
  apply (along_lift n (f := fun _ => t) (g := fun r => r) p ht (radius_space x)
    (hasDerivAt_const _ _)).congr_deriv
  unfold lifted
  ring

lemma lifted_lap (p : Form) (ht : t < finish) :
    HasDerivAt (deriv (lifted p n t))
      (amplitude n t x / radius t x * p.lap (point n t x)) x := by
  rw [show deriv (lifted p n t) = fun r => sin r * lifted p.slope n t r / radius t r from
    funext fun r => (lifted_space n r p ht).deriv]
  have hd := (radius_pos x ht).ne'
  apply (((hasDerivAt_sin x).fun_mul (lifted_space n x p.slope ht)).fun_div
    (radius_space x) hd).congr_deriv
  simp only [lap,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,c_on_curve n x ht,b_on_curve n x ht,lifted]
  field_simp
  ring

end TruthMines.Results.DiffusionSingularity
