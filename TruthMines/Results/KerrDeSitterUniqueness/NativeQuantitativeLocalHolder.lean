/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanHigherWeakSchauder
import Mathlib.Tactic

/-! Uniform compactly supported global representatives from actual
local bounded jets and a top Hölder bound. The fixed support and
positive gap are those of the genuine finite-order cutoff proof.
No regularity outside the given ball is required. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.Schauder
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n k:ℕ}
private theorem local_jet_holder_from_top_on {α H:ℝ≥0}(hα:α≤1)
    {v:Euclidean n→ℝ}(hv:ContDiff ℝ k v){c:Euclidean n}{R B:ℝ}
    (hB:0≤B)(hb:∀j≤k,∀x∈closedBall c R,‖iteratedFDeriv ℝ j v x‖≤B)
    (hH:HolderOnWith H α (iteratedFDeriv ℝ k v) (closedBall c R)):
    HolderJetBoundsOn k α (max (2*B) H) v (closedBall c R):=by
  let C:=max (2*B) (H:ℝ)
  have hBC:B≤C:=by dsimp [C];linarith [le_max_left (2*B) (H:ℝ)]
  have hC:0≤C:=hB.trans hBC
  refine ⟨fun _ _=>hv.contDiffAt,fun j hj x hx=>(hb j hj x hx).trans hBC,?_⟩
  intro j hj x hx y hy
  rcases eq_or_lt_of_le hj with rfl | hj
  · have HH:=hH.dist_le hx hy
    rw [dist_eq_norm] at HH
    exact HH.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  · by_cases he:x=y
    · subst y;simp;positivity
    by_cases hd:dist x y≤1
    · have hDn(z:Euclidean n)(_hz:z∈closedBall c R):‖fderiv ℝ (iteratedFDeriv ℝ j v) z‖≤B:=by
        rw [fderiv_iteratedFDeriv,Function.comp_apply,LinearIsometryEquiv.norm_map]
        exact hb (j+1) (by omega) z _hz
      have HD:‖iteratedFDeriv ℝ j v x-iteratedFDeriv ℝ j v y‖≤B*dist x y:=by
        simpa only [dist_eq_norm] using (convex_closedBall c R).norm_image_sub_le_of_norm_fderiv_le
          (fun z _=>hv.differentiable_iteratedFDeriv (by exact_mod_cast hj) z) hDn hy hx
      have hp:dist x y≤(dist x y)^(α:ℝ):=by
        calc
          dist x y=(dist x y)^(1:ℝ):=(Real.rpow_one _).symm
          _≤_:=Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr he) hd (by exact_mod_cast hα)
      exact HD.trans ((mul_le_mul_of_nonneg_right hBC dist_nonneg).trans
        (mul_le_mul_of_nonneg_left hp hC))
    · have hp:1≤(dist x y)^(α:ℝ):=Real.one_le_rpow (le_of_not_ge hd) α.coe_nonneg
      have HD:=(_root_.norm_sub_le (iteratedFDeriv ℝ j v x) (iteratedFDeriv ℝ j v y)).trans
        (add_le_add (hb j hj.le x hx) (hb j hj.le y hy))
      exact HD.trans ((show B+B≤C by dsimp [C];linarith [le_max_left (2*B) (H:ℝ)]).trans
        (by simpa using mul_le_mul_of_nonneg_left hp hC))

private theorem compact_top_holder_global_bound {α:ℝ≥0} {c:Euclidean n}{s R B H:ℝ}
    (hsR:s<R)(hB:0≤B)(_hH:0≤H)(g:Euclidean n→ℝ)
    (hb:∀x,‖iteratedFDeriv ℝ k g x‖≤B)
    (hzero:∀x∉closedBall c s,iteratedFDeriv ℝ k g x=0)
    (hh:∀x∈closedBall c R,∀y∈closedBall c R,
      ‖iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y‖≤H*dist x y^(α:ℝ)):
    ∃C:ℝ≥0,(B:ℝ)≤C∧(C:ℝ)≤max B (max H (B/(R-s)^(α:ℝ)))∧
      HolderWith C α (iteratedFDeriv ℝ k g):=by
  let J:=iteratedFDeriv ℝ k g
  let d:=R-s
  have hd:0<d:=sub_pos.mpr hsR
  have hp:0<d^(α:ℝ):=Real.rpow_pos_of_pos hd _
  let C:ℝ≥0:=⟨max B (max H (B/d^(α:ℝ))),hB.trans (le_max_left _ _)⟩
  have hCB:B≤(C:ℝ):=le_max_left _ _
  have hCH:H≤(C:ℝ):=(le_max_left _ _).trans (le_max_right _ _)
  have hCD:B/d^(α:ℝ)≤(C:ℝ):=(le_max_right _ _).trans (le_max_right _ _)
  have hfar(x y:Euclidean n)(hx:x∈closedBall c R)(hy:y∉closedBall c R):
      ‖J x-J y‖≤(C:ℝ)*dist x y^(α:ℝ):=by
    have hys:y∉closedBall c s:=fun h=>hy (closedBall_subset_closedBall hsR.le h)
    rw [show J y=0 from hzero y hys,sub_zero]
    by_cases hxs:x∈closedBall c s
    · have hy':R<dist y c:=lt_of_not_ge (by simpa [mem_closedBall] using hy)
      have hxs':=mem_closedBall.mp hxs
      have hdist:d≤dist x y:=by dsimp [d];linarith [dist_triangle y x c,dist_comm y x]
      exact (hb x).trans (((div_le_iff₀ hp).mp hCD).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdist α.coe_nonneg) C.coe_nonneg))
    · rw [show J x=0 from hzero x hxs,norm_zero];positivity
  have hall(x y:Euclidean n):‖J x-J y‖≤(C:ℝ)*dist x y^(α:ℝ):=by
    by_cases hx:x∈closedBall c R <;> by_cases hy:y∈closedBall c R
    · exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right hCH (Real.rpow_nonneg dist_nonneg _))
    · exact hfar x y hx hy
    · rw [norm_sub_rev,dist_comm];exact hfar y x hy hx
    · rw [show J x=0 from hzero x (fun h=>hx (closedBall_subset_closedBall hsR.le h)),
        show J y=0 from hzero y (fun h=>hy (closedBall_subset_closedBall hsR.le h)),sub_self,norm_zero]
      positivity
  refine ⟨C,hCB,le_rfl,(holderWith_iff_differenceQuotient_le C α J).2 ?_⟩
  intro z
  have hpos:0<dist z.val.1 z.val.2^(α:ℝ):=Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  change ‖((dist z.val.1 z.val.2)^(α:ℝ))⁻¹ • (J z.val.1-J z.val.2)‖≤(C:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ hpos).mpr (hall _ _)

/-- The actual local jet bound and top Hölder constant give one
uniform bound on the norm of the global representative, chosen
before the local function. -/
theorem exists_local_boundedHolder_representative_uniform {α H:ℝ≥0}(hα:α≤1)
    {R B:ℝ}(hR:0<R)(c:Euclidean n)(hB:0≤B):
    ∃N≥0,∀u:Euclidean n→ℝ,ContDiffOn ℝ k u (ball c (2*R))→
      (∀j≤k,∀x∈closedBall c (3*R/2),‖iteratedFDeriv ℝ j u x‖≤B)→
      HolderOnWith H α (iteratedFDeriv ℝ k u) (closedBall c (3*R/2))→
      ∃A:BoundedHolder (Euclidean n) ℝ k α,
        EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4))∧‖A‖≤N:=by
  let b:ContDiffBump c:=⟨5*R/4,11*R/8,by positivity,by linarith⟩
  let χ:Euclidean n→ℝ:=b
  have hχ:ContDiff ℝ ∞ χ:=b.contDiff
  have hcχ:HasCompactSupport χ:=b.hasCompactSupport
  let χB:BoundedHolder (Euclidean n) ℝ k α:=BoundedHolder.ofFun χ
    (hasBoundedHolder_of_compactSupport hα hχ hcχ)
  let C:=2*‖χB‖
  have hC:0≤C:=by dsimp [C];positivity
  let D:=max (2*B) (H:ℝ)
  have hD:0≤D:=by dsimp [D];positivity
  let E:ℝ:=(2:ℝ)^k*C*D
  have hE:0≤E:=by unfold E;positivity
  let N:=max E (max (2*(2:ℝ)^k*C*D) (E/(3*R/2-11*R/8)^(α:ℝ)))
  refine ⟨N,hE.trans (le_max_left _ _),?_⟩
  intro u hu hBjets hH
  let b₀:ContDiffBump c:=⟨7*R/4,15*R/8,by positivity,by linarith⟩
  let a:Euclidean n→ℝ:=fun x=>b₀ x*u x
  have hA:ContDiff ℝ k a:=by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ball c (2*R)
    · exact b₀.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hn:x∉tsupport b₀:=by
        rw [b₀.tsupport_eq]
        exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [b₀];linarith)))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      simp [a,image_eq_zero_of_notMem_tsupport hy]
  have hEq:EqOn a u (closedBall c (7*R/4)):=by
    intro x hx
    simp [a,b₀.one_of_mem_closedBall (show x∈closedBall c b₀.rIn from hx)]
  have hAH:HolderOnWith H α (iteratedFDeriv ℝ k a) (closedBall c (3*R/2)):=by
    have he(x:Euclidean n)(hx:x∈closedBall c (3*R/2)):
        iteratedFDeriv ℝ k a x=iteratedFDeriv ℝ k u x:=by
      have hb:x∈ball c (7*R/4):=closedBall_subset_ball (by linarith) hx
      have e:a=ᶠ[𝓝 x]u:=by
        filter_upwards [isOpen_ball.mem_nhds hb] with y hy
        exact hEq (ball_subset_closedBall hy)
      exact (e.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
    intro x hx y hy
    rw [he x hx,he y hy]
    exact hH x hx y hy
  have hb:∀j≤k,∀x∈closedBall c (3*R/2),‖iteratedFDeriv ℝ j a x‖≤B:=by
    intro j hj x hx
    have H:x∈ball c (7*R/4):=closedBall_subset_ball (by linarith) hx
    have ea:a=ᶠ[𝓝 x]u:=by
      filter_upwards [isOpen_ball.mem_nhds H] with y hy
      exact hEq (ball_subset_closedBall hy)
    rw [(ea.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact hBjets j hj x hx
  have hAJ:HolderJetBoundsOn k α D a (closedBall c (3*R/2)):=
    local_jet_holder_from_top_on hα hA hB hb hAH
  have hχJ:HolderJetBoundsOn k α C χ univ:=by
    rw [←BoundedHolder.coe_ofFun χ (hasBoundedHolder_of_compactSupport hα hχ hcχ)]
    exact HolderJetBoundsOn.ofBoundedHolder χB hα
  let g:Euclidean n→ℝ:=fun x=>χ x*a x
  have hg:ContDiff ℝ k g:=(hχ.of_le (by simp)).mul hA
  have hzj(j:ℕ)(x:Euclidean n)(hx:x∉closedBall c (11*R/8)):iteratedFDeriv ℝ j g x=0:=by
    have hn:x∉tsupport χ:=by
      change x∉tsupport b
      rw [b.tsupport_eq];exact hx
    have e:g=ᶠ[𝓝 x](fun _=>0):=by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      simp [g,image_eq_zero_of_notMem_tsupport hy]
    rw [(e.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds,iteratedFDeriv_fun_zero]
    rfl
  have hEb:∀j≤k,∀x,‖iteratedFDeriv ℝ j g x‖≤E:=by
    intro j hj x
    by_cases hx:x∈closedBall c (3*R/2)
    · refine (norm_iteratedFDeriv_mul_le (hχ.of_le (by simp)) hA x
          (by exact_mod_cast hj)).trans ?_
      calc
        _≤∑i∈Finset.range (j+1),(j.choose i:ℝ)*(C*D):=by
          apply Finset.sum_le_sum
          intro i hi
          have hij:i≤j:=by simpa using hi
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact mul_le_mul (hχJ.norm_le i (hij.trans hj) x (mem_univ _))
            (hAJ.norm_le (j-i) (by omega) x hx) (norm_nonneg _) hC
        _=(2:ℝ)^j*(C*D):=by rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow];push_cast;ring
        _≤E:=by
          unfold E
          have h: (2:ℝ)^j≤2^k:=pow_le_pow_right₀ (by norm_num) hj
          calc _≤(2:ℝ)^k*(C*D):=mul_le_mul_of_nonneg_right h (mul_nonneg hC hD)
               _=_:=by ring
    · rw [hzj j x (fun h=>hx (closedBall_subset_closedBall (by linarith) h)),norm_zero]
      exact hE
  have hh(x:Euclidean n)(hx:x∈closedBall c (3*R/2))(y:Euclidean n)(hy:y∈closedBall c (3*R/2)):
      ‖iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y‖≤
        (2*(2:ℝ)^k*C*D)*dist x y^(α:ℝ):=by
    refine (norm_iteratedFDeriv_mul_sub_le (hχ.of_le (by simp)) hA x y).trans ?_
    calc
      _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*(2*C*D*dist x y^(α:ℝ)):=by
        apply Finset.sum_le_sum
        intro i hi
        have hik:i≤k:=by simpa using hi
        gcongr
        calc
          _≤(C*dist x y^(α:ℝ))*D+C*(D*dist x y^(α:ℝ)):=by
            exact add_le_add
              (mul_le_mul (hχJ.norm_sub_le i hik x (mem_univ _) y (mem_univ _))
                (hAJ.norm_le (k-i) (Nat.sub_le _ _) x hx) (norm_nonneg _) (by positivity))
              (mul_le_mul (hχJ.norm_le i hik y (mem_univ _))
                (hAJ.norm_sub_le (k-i) (Nat.sub_le _ _) x hx y hy) (norm_nonneg _) hC)
          _=2*C*D*dist x y^(α:ℝ):=by ring
      _=(2*(2:ℝ)^k*C*D)*dist x y^(α:ℝ):=by
        rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
        push_cast;ring
  obtain ⟨A,hEA,hAN,hHold⟩:=compact_top_holder_global_bound (k:=k) (α:=α)
    (by linarith:11*R/8<3*R/2) hE (by positivity:0≤2*(2:ℝ)^k*C*D)
    g (hEb k le_rfl) (hzj k) hh
  let U:=BoundedHolder.ofBound g hg A (fun j hj x=>(hEb j hj x).trans hEA) hHold
  refine ⟨U,?_,(BoundedHolder.norm_ofBound_le _ _ _ _ _).trans hAN⟩
  intro x hx
  rw [show U x=g x from congrFun (BoundedHolder.coe_ofBound _ _ _ _ _) x]
  change b x*a x=u x
  rw [b.one_of_mem_closedBall (show x∈closedBall c b.rIn from hx),one_mul,
    hEq (closedBall_subset_closedBall (by linarith:5*R/4≤7*R/4) hx)]

/-- Uniform local higher weak Schauder promotion from genuine
lower-jet ceilings and top Hölder bounds on the given middle ball.
The bound is selected before both actual fields. -/
theorem euclidean_local_weak_poisson_schauder_higher_uniform {m:ℕ}(hn:0<n)
    {α Hu Hf:ℝ≥0}(hα:0<α)(hα₁:α<1) {R Bu Bf:ℝ}(hR:0<R)(c:Euclidean n)
    (hBu:0≤Bu)(hBf:0≤Bf):
    ∃N≥0,∀(u f:Euclidean n→ℝ),
      ContDiffOn ℝ (m+1:ℕ) u (ball c (2*R))→ContDiffOn ℝ m f (ball c (2*R))→
      (∀j≤m+1,∀x∈closedBall c (3*R/2),‖iteratedFDeriv ℝ j u x‖≤Bu)→
      (∀j≤m,∀x∈closedBall c (3*R/2),‖iteratedFDeriv ℝ j f x‖≤Bf)→
      HolderOnWith Hu α (iteratedFDeriv ℝ (m+1) u) (closedBall c (3*R/2))→
      HolderOnWith Hf α (iteratedFDeriv ℝ m f) (closedBall c (3*R/2))→
      (∀φ,IsSmoothTestOn (ball c (2*R)) φ→
        (∫x,u x*Laplacian.laplacian φ x)=∫x,f x*φ x)→
      ∃U:BoundedHolder (Euclidean n) ℝ (m+2) α,
        EqOn (U:Euclidean n→ℝ) u (ball c R)∧
        (∀x∈ball c R,Laplacian.laplacian (U:Euclidean n→ℝ) x=f x)∧‖U‖≤N:=by
  obtain ⟨Cu,hCu,Gu⟩:=exists_local_boundedHolder_representative_uniform (k:=m+1) (H:=Hu)
    hα₁.le hR c hBu
  obtain ⟨Cf,hCf,Gf⟩:=exists_local_boundedHolder_representative_uniform (k:=m) (H:=Hf)
    hα₁.le hR c hBf
  obtain ⟨C,hC,G⟩:=euclidean_local_weak_poisson_schauder_of_representatives_quantitative
    (m:=m) hn hα hα₁ hR c
  refine ⟨C*(Cu+Cf),mul_nonneg hC (add_nonneg hCu hCf),?_⟩
  intro u f hu hf hju hjf hHu hHf hweak
  obtain ⟨A,hA,hBn⟩:=Gu u hu hju hHu
  obtain ⟨F,hF,hFn⟩:=Gf f hf hjf hHf
  obtain ⟨U,hU,hPDE,hN⟩:=G u f A F hA hF hweak
  exact ⟨U,hU,hPDE,hN.trans (mul_le_mul_of_nonneg_left (add_le_add hBn hFn) hC)⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
