module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickModel
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickSampling

/-! # Tensor uniqueness of bounded analytic sampling at every strictly positive gap tuple -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick

open Set ComplexTime

private theorem cons_mem {D : Set ℂ} {n : ℕ} {a : ℂ} {v : Fin n → ℂ}
    (ha : a ∈ D) (hv : v ∈ tube D n) : Fin.cons a v ∈ tube D (n+1) := by
  intro i
  exact Fin.cases (by simpa using ha) (fun j => by simpa using hv j) i

private theorem diff_cons_head {n : ℕ} (v : Fin n → ℂ) :
    Differentiable ℂ (fun a : ℂ => (Fin.cons a v : Fin (n+1) → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    fun_prop

private theorem diff_cons_tail (a : ℂ) (n : ℕ) :
    Differentiable ℂ (fun v : Fin n → ℂ => (Fin.cons a v : Fin (n+1) → ℂ)) := by
  apply differentiable_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (differentiable_const a : Differentiable ℂ (fun _ : Fin n → ℂ => a))
  · simp only [Fin.cons_succ]
    fun_prop

private theorem sample_cons {n : ℕ} (m : ℕ) (d : Fin n → ℕ) :
    sample (Fin.cons m d) = Fin.cons ((m+1:ℕ):ℂ) (sample d) := by
  funext i
  exact Fin.cases (by simp [sample]) (fun j => by simp [sample]) i

private theorem eq_from_samples (n : ℕ) {F G : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (tube openHalf n)) (hG : DifferentiableOn ℂ G (tube openHalf n))
    {C D : ℝ} (hbF : ∀ z ∈ tube openHalf n, ‖F z‖ ≤ C) (hbG : ∀ z ∈ tube openHalf n, ‖G z‖ ≤ D)
    (hs : ∀ d, F (sample d) = G (sample d)) : EqOn F G (tube openHalf n) := by
  induction n with
  | zero =>
    intro z _
    have he : z = sample (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    exact he ▸ (hs _)
  | succ n ih =>
    have hind (m : ℕ) : EqOn (fun v => F (Fin.cons ((m+1:ℕ):ℂ) v))
        (fun v => G (Fin.cons ((m+1:ℕ):ℂ) v)) (tube openHalf n) := by
      have hm : ((m+1:ℕ):ℂ) ∈ openHalf := by change 0 < ((m+1:ℕ):ℂ).re; simp; positivity
      have hm' := fun v (hv : v ∈ tube openHalf n) => cons_mem hm hv
      apply ih (hF.comp (diff_cons_tail _ _).differentiableOn hm')
        (hG.comp (diff_cons_tail _ _).differentiableOn hm') (fun v hv => hbF _ (hm' v hv))
        (fun v hv => hbG _ (hm' v hv))
      intro d
      simpa only [sample_cons, Function.comp_apply] using hs (Fin.cons m d)
    intro z hz
    let v := fun j : Fin n => z j.succ
    have hv : v ∈ tube openHalf n := fun j => hz j.succ
    have hhead : MapsTo (fun a : ℂ => Fin.cons a v) openHalf (tube openHalf (n+1)) :=
      fun _ ha => cons_mem ha hv
    let F' := fun a : ℂ => F (Fin.cons a v)
    let G' := fun a : ℂ => G (Fin.cons a v)
    have hd : DifferentiableOn ℂ (fun a => F' a-G' a) openHalf :=
      (hF.comp (diff_cons_head v).differentiableOn hhead).sub
        (hG.comp (diff_cons_head v).differentiableOn hhead)
    have hb (a) (ha : a ∈ openHalf) : ‖F' a-G' a‖ ≤ C+D :=
      (norm_sub_le _ _).trans (add_le_add (hbF _ (hhead ha)) (hbG _ (hhead ha)))
    have hzero (m : ℕ) (hm : 0 < m) : F' m-G' m = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      exact sub_eq_zero.mpr (hind j hv)
    have h := bounded_holomorphic_zero_of_natural_samples hd hb hzero (hz 0)
    change F' (z 0)-G' (z 0)=0 at h
    have he : Fin.cons (z 0) v = z := Fin.cons_self_tail z
    simpa only [F',G',he] using sub_eq_zero.mp h

/-- The discrete samples determine all jointly holomorphic bounded candidates in
the full physical tube, in every order (including an empty word). -/
theorem interpolations_eqOn {n : ℕ} {c : (Fin n → ℕ) → ℂ} {F G : (Fin n → ℂ) → ℂ}
    (hF : IsInterpolation c F) (hG : IsInterpolation c G) : EqOn F G (tube openHalf n) := by
  obtain ⟨hf,⟨C,hC⟩,hs⟩ := hF
  obtain ⟨hg,⟨D,hD⟩,ht⟩ := hG
  exact eq_from_samples n hf hg hC hD (fun d => (hs d).trans (ht d).symm)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
