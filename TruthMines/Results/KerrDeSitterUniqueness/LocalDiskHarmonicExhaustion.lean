/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicExhaustionLocal

/-! # A single actual harmonic limit on the whole plane

The nested disk subsequences are diagonalized. The same sequence has
all local area limits and all local straight-line limits. The local
harmonic functions coincide on every overlap by L1 uniqueness, and
their glued pointwise function is analytic and harmonic everywhere.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Actual local area and every fixed central straight-line L1 limit
on the entire plane, with eventual smoothness and local hypotheses
on the original sequence. No uniform global bounds are assumed. -/
theorem exists_global_analytic_harmonic_limit
    (q:ℕ→Plane→ℝ)
    (hlocal:∀R:ℝ,0<R→∃M:ℝ,0≤M∧∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (q n) (ball 0 (3*R))∧
      (∫y in ball (0:Plane) (2*R),|q n y|)≤M∧
      ∀y∈ball (0:Plane) (3*R),Laplacian.laplacian (q n) y≤0)
    (hsource:∀R:ℝ,0<R→Tendsto (fun n=>∫y in ball (0:Plane) (2*R),-Laplacian.laplacian (q n) y)
      atTop (𝓝 0)):
    ∃ψ:ℕ→ℕ,StrictMono ψ∧∃h:Plane→ℝ,
      AnalyticOnNhd ℝ h univ∧HarmonicOnNhd h univ∧
      ∀R:ℝ,0<R→
        (∀ᶠ n in atTop,IntegrableOn (fun x=>|q (ψ n) x-h x|) (ball 0 R))∧
        Tendsto (fun n=>∫x in ball (0:Plane) R,|q (ψ n) x-h x|) atTop (𝓝 0)∧
        ∀e:Plane,‖e‖=1→
          (∀ᶠ n in atTop,IntegrableOn (fun t:ℝ=>|q (ψ n) (t•e)-h (t•e)|) (Ioo (-R) R))∧
          Tendsto (fun n=>∫t in Ioo (-R) R,|q (ψ n) (t•e)-h (t•e)|) atTop (𝓝 0):=by
  let r:ℕ→ℝ:=fun m=>(m:ℝ)+1
  have rpos(m:ℕ):0<r m:=by dsimp [r];positivity
  have rmono:Monotone r:=by
    intro a b h
    have h':(a:ℝ)≤(b:ℝ):=by exact_mod_cast h
    dsimp [r]
    linarith
  let P:ℕ→(ℕ→ℕ)→Prop:=fun m f=>Nonempty (HarmonicDiskLimit q (r m) f)
  have hP (m:ℕ)(f:ℕ→ℕ)(hf:StrictMono f):
      ∃g:ℕ→ℕ,StrictMono g∧P m (f∘g):=
    exists_local_harmonic_disk_subsequence q hlocal hsource (rpos m) f hf
  obtain ⟨ψ,hψ,hloc⟩:=exists_harmonic_diagonal P hP
  choose f hf hD hsub using hloc
  let d(m:ℕ):HarmonicDiskLimit q (r m) (f m):=Classical.choice (hD m)
  let u:ℕ→Plane→ℝ:=fun n=>q (ψ n)
  have ai(m:ℕ):∀ᶠ n in atTop,IntegrableOn (fun x=>|u n x-(d m).h x|) (ball 0 (r m)):=by
    filter_upwards [hsub m] with n hn
    obtain ⟨k,hk⟩:=hn
    change IntegrableOn (fun x=>|q (ψ n) x-(d m).h x|) (ball 0 (r m))
    rw [←hk]
    exact (d m).areaIntegrable k
  have aL(m:ℕ):Tendsto (fun n=>∫x in ball (0:Plane) (r m),|u n x-(d m).h x|) atTop (𝓝 0):=
    harmonic_diagonal_tendsto (fun n=>∫x in ball (0:Plane) (r m),|q n x-(d m).h x|)
      (hf m) hψ (hsub m) (d m).areaLimit
  have li(m:ℕ)(e:Plane)(he:‖e‖=1):∀ᶠ n in atTop,
      IntegrableOn (fun t:ℝ=>|u n (t•e)-(d m).h (t•e)|) (Ioo (-(r m)) (r m)):=by
    filter_upwards [hsub m] with n hn
    obtain ⟨k,hk⟩:=hn
    change IntegrableOn (fun t:ℝ=>|q (ψ n) (t•e)-(d m).h (t•e)|) (Ioo (-(r m)) (r m))
    rw [←hk]
    exact (d m).lineIntegrable e he k
  have lL(m:ℕ)(e:Plane)(he:‖e‖=1):
      Tendsto (fun n=>∫t in Ioo (-(r m)) (r m),|u n (t•e)-(d m).h (t•e)|) atTop (𝓝 0):=
    harmonic_diagonal_tendsto (fun n=>∫t in Ioo (-(r m)) (r m),|q n (t•e)-(d m).h (t•e)|)
      (hf m) hψ (hsub m) ((d m).lineLimit e he)
  have agree(m n:ℕ)(hmn:m≤n):EqOn (d m).h (d n).h (ball 0 (r m)):=by
    have Hsub:ball (0:Plane) (r m)⊆ball 0 (r n):=ball_subset_ball (rmono hmn)
    have Csub:closedBall (0:Plane) (r m)⊆closedBall 0 (r n):=closedBall_subset_closedBall (rmono hmn)
    exact harmonic_disk_overlap_eq (d m).continuous ((d n).continuous.mono Csub)
      (ai m) ((ai n).mono fun _ H=>H.mono_set Hsub) (aL m)
      (l1_integral_tendsto_subset measurableSet_ball Hsub (ai n) (aL n))
  have cover(x:Plane):∃m:ℕ,x∈ball 0 (r m):=by
    obtain ⟨m,hm⟩:=exists_nat_gt ‖x‖
    refine ⟨m,?_⟩
    rw [mem_ball,dist_zero_right]
    dsimp [r]
    linarith
  let idx(x:Plane):ℕ:=Classical.choose (cover x)
  have hidx(x:Plane):x∈ball 0 (r (idx x)):=Classical.choose_spec (cover x)
  let h:Plane→ℝ:=fun x=>(d (idx x)).h x
  have glue(m:ℕ):EqOn h (d m).h (ball 0 (r m)):=by
    intro x hx
    rcases le_total (idx x) m with le|le
    · exact agree (idx x) m le (hidx x)
    · exact (agree m (idx x) le hx).symm
  have locEq(x:Plane):h=ᶠ[𝓝 x](d (idx x)).h:=by
    have H:∀ᶠ y in 𝓝 x,y∈ball (0:Plane) (r (idx x)):=isOpen_ball.mem_nhds (hidx x)
    exact H.mono (fun y hy=>glue (idx x) hy)
  have han:AnalyticOnNhd ℝ h univ:=fun x _=>
    ((d (idx x)).analytic x (hidx x)).congr (locEq x).symm
  have hh:HarmonicOnNhd h univ:=fun x _=>
    (harmonicAt_congr_nhds (locEq x)).2 ((d (idx x)).harmonic x (hidx x))
  refine ⟨ψ,hψ,h,han,hh,?_⟩
  intro R hR
  obtain ⟨m,hm⟩:=exists_nat_gt R
  have hRm:R<r m:=by dsimp [r];linarith [hR]
  have ASub:ball (0:Plane) R⊆ball 0 (r m):=ball_subset_ball hRm.le
  have lineSub:Ioo (-R) R⊆Ioo (-(r m)) (r m):=Ioo_subset_Ioo (by linarith) hRm.le
  have EqA(n:ℕ):EqOn (fun x=>|u n x-(d m).h x|) (fun x=>|u n x-h x|) (ball 0 R):=by
    intro x hx
    change |u n x-(d m).h x|=|u n x-h x|
    rw [glue m (ASub hx)]
  have intA(n:ℕ):(∫x in ball (0:Plane) R,|u n x-(d m).h x|)=
      ∫x in ball (0:Plane) R,|u n x-h x|:=
    setIntegral_congr_fun measurableSet_ball (EqA n)
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ai m] with n hn
    exact (hn.mono_set ASub).congr_fun (EqA n) measurableSet_ball
  · rw [show (fun n=>∫x in ball (0:Plane) R,|q (ψ n) x-h x|)=
        (fun n=>∫x in ball (0:Plane) R,|u n x-(d m).h x|) from funext fun n=>(intA n).symm]
    exact l1_integral_tendsto_subset measurableSet_ball ASub (ai m) (aL m)
  · intro e he
    have lineMem(t:ℝ)(ht:t∈Ioo (-R) R):t•e∈ball (0:Plane) (r m):=by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,he,mul_one]
      exact (abs_lt.mpr ht).trans hRm
    have EqL(n:ℕ):EqOn (fun t:ℝ=>|u n (t•e)-(d m).h (t•e)|)
        (fun t:ℝ=>|u n (t•e)-h (t•e)|) (Ioo (-R) R):=by
      intro t ht
      change |u n (t•e)-(d m).h (t•e)|=|u n (t•e)-h (t•e)|
      rw [glue m (lineMem t ht)]
    have intL(n:ℕ):(∫t in Ioo (-R) R,|u n (t•e)-(d m).h (t•e)|)=
        ∫t in Ioo (-R) R,|u n (t•e)-h (t•e)|:=
      setIntegral_congr_fun measurableSet_Ioo (EqL n)
    constructor
    · filter_upwards [li m e he] with n hn
      exact (hn.mono_set lineSub).congr_fun (EqL n) measurableSet_Ioo
    · rw [show (fun n=>∫t in Ioo (-R) R,|q (ψ n) (t•e)-h (t•e)|)=
          (fun n=>∫t in Ioo (-R) R,|u n (t•e)-(d m).h (t•e)|) from funext fun n=>(intL n).symm]
      exact l1_integral_tendsto_subset measurableSet_Ioo lineSub (li m e he) (lL m e he)

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
