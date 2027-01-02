/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
public import TruthMines.Core.Analysis.HolderSpaces.LocalBounds
public import TruthMines.Core.Analysis.HolderSpaces.Product
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # Higher local Euclidean weak Schauder regularity

The genuine compact cutoff of a local finite-order Hölder function
belongs to the ordinary global bounded Hölder space. The existing
all-order heat resolvent then gives the same weak interior gain as the
zeroth-order local theorem. Only one derivative of the existing
solution enters the cutoff commutator. The weak uniqueness proof is
the same bounded shifted equation proof, independent of the order.

No big Hölder norm density or boundary regularity is used.
-/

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

variable {n k m:ℕ}

private theorem compact_finite_jet_bound {v:Euclidean n→ℝ}
    (hv:ContDiff ℝ k v)(hc:HasCompactSupport v):
    ∃B≥0,∀j≤k,∀x,‖iteratedFDeriv ℝ j v x‖≤B:=by
  have key(j:Fin (k+1)):∃B:ℝ,∀x,‖iteratedFDeriv ℝ j.val v x‖≤B:=
    (hv.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).bounded_above_of_compact_support
      (hc.iteratedFDeriv j.val)
  choose B hB using key
  let C:=∑j:Fin (k+1),max (B j) 0
  refine ⟨C,Finset.sum_nonneg (fun j _=>le_max_right _ _),?_⟩
  intro j hj x
  let i:Fin (k+1):=⟨j,by omega⟩
  exact (hB i x).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _=>le_max_right (B j) 0) (Finset.mem_univ i)))

private theorem local_jet_holder_from_top {α H:ℝ≥0}(hα:α≤1)
    {v:Euclidean n→ℝ}(hv:ContDiff ℝ k v){c:Euclidean n}{R B:ℝ}
    (hB:0≤B)(hb:∀j≤k,∀x,‖iteratedFDeriv ℝ j v x‖≤B)
    (hH:HolderOnWith H α (iteratedFDeriv ℝ k v) (closedBall c R)):
    HolderJetBoundsOn k α (max (2*B) H) v (closedBall c R):=by
  let C:=max (2*B) (H:ℝ)
  have hBC:B≤C:=by dsimp [C];linarith [le_max_left (2*B) (H:ℝ)]
  have hC:0≤C:=hB.trans hBC
  refine ⟨fun _ _=>hv.contDiffAt,fun j hj x _=>(hb j hj x).trans hBC,?_⟩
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
        exact hb (j+1) (by omega) z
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
        (add_le_add (hb j hj.le x) (hb j hj.le y))
      exact HD.trans ((show B+B≤C by dsimp [C];linarith [le_max_left (2*B) (H:ℝ)]).trans
        (by simpa using mul_le_mul_of_nonneg_left hp hC))

private theorem compact_top_holder_global {α:ℝ≥0} {c:Euclidean n}{s R B H:ℝ}
    (hsR:s<R)(hB:0≤B)(_hH:0≤H)(g:Euclidean n→ℝ)
    (hb:∀x,‖iteratedFDeriv ℝ k g x‖≤B)
    (hzero:∀x∉closedBall c s,iteratedFDeriv ℝ k g x=0)
    (hh:∀x∈closedBall c R,∀y∈closedBall c R,
      ‖iteratedFDeriv ℝ k g x-iteratedFDeriv ℝ k g y‖≤H*dist x y^(α:ℝ)):
    ∃C:ℝ≥0,(B:ℝ)≤C∧HolderWith C α (iteratedFDeriv ℝ k g):=by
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
  refine ⟨C,hCB,(holderWith_iff_differenceQuotient_le C α J).2 ?_⟩
  intro z
  have hpos:0<dist z.val.1 z.val.2^(α:ℝ):=Real.rpow_pos_of_pos (dist_pos.mpr z.property) _
  change ‖((dist z.val.1 z.val.2)^(α:ℝ))⁻¹ • (J z.val.1-J z.val.2)‖≤(C:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),mul_comm,←div_eq_mul_inv]
  exact (div_le_iff₀ hpos).mpr (hall _ _)

/-- Genuine compactly supported global bounded Hölder representative of
a local finite-order function. The top jet is assumed Hölder only on
the middle closed ball. All lower-order bounds follow from actual
differentiability, compactness and the mean-value inequality. -/
theorem exists_local_boundedHolder_representative {α H:ℝ≥0}(hα:α≤1)
    {R:ℝ}(hR:0<R)(c:Euclidean n)(u:Euclidean n→ℝ)
    (hu:ContDiffOn ℝ k u (ball c (2*R)))
    (hH:HolderOnWith H α (iteratedFDeriv ℝ k u) (closedBall c (3*R/2))):
    ∃A:BoundedHolder (Euclidean n) ℝ k α,
      EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4)):=by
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
  have hcA:HasCompactSupport a:=b₀.hasCompactSupport.mul_right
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
  obtain ⟨B,hB,hb⟩:=compact_finite_jet_bound hA hcA
  let D:=max (2*B) (H:ℝ)
  have hD:0≤D:=by dsimp [D];positivity
  have hAJ:HolderJetBoundsOn k α D a (closedBall c (3*R/2)):=
    local_jet_holder_from_top hα hA hB hb hAH
  let b:ContDiffBump c:=⟨5*R/4,11*R/8,by positivity,by linarith⟩
  let χ:Euclidean n→ℝ:=b
  have hχ:ContDiff ℝ ∞ χ:=b.contDiff
  have hcχ:HasCompactSupport χ:=b.hasCompactSupport
  let χB:BoundedHolder (Euclidean n) ℝ k α:=BoundedHolder.ofFun χ
    (hasBoundedHolder_of_compactSupport hα hχ hcχ)
  let C:=2*‖χB‖
  have hC:0≤C:=by dsimp [C];positivity
  have hχJ:HolderJetBoundsOn k α C χ univ:=by
    rw [←BoundedHolder.coe_ofFun χ (hasBoundedHolder_of_compactSupport hα hχ hcχ)]
    exact HolderJetBoundsOn.ofBoundedHolder χB hα
  let g:Euclidean n→ℝ:=fun x=>χ x*a x
  have hg:ContDiff ℝ k g:=(hχ.of_le (by simp)).mul hA
  have hcg:HasCompactSupport g:=hcχ.mul_right
  obtain ⟨E,hE,hEb⟩:=compact_finite_jet_bound hg hcg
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
  have hz(x:Euclidean n)(hx:x∉closedBall c (11*R/8)):iteratedFDeriv ℝ k g x=0:=by
    have hn:x∉tsupport χ:=by
      change x∉tsupport b
      rw [b.tsupport_eq];exact hx
    have e:g=ᶠ[𝓝 x](fun _=>0):=by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      simp [g,image_eq_zero_of_notMem_tsupport hy]
    rw [(e.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,iteratedFDeriv_fun_zero]
    rfl
  obtain ⟨A,hEA,hHold⟩:=compact_top_holder_global (k:=k) (α:=α)
    (by linarith:11*R/8<3*R/2) hE (by positivity:0≤2*(2:ℝ)^k*C*D)
    g (hEb k le_rfl) hz hh
  let U:=BoundedHolder.ofBound g hg A (fun j hj x=>(hEb j hj x).trans hEA) hHold
  refine ⟨U,?_⟩
  intro x hx
  rw [show U x=g x from congrFun (BoundedHolder.coe_ofBound _ _ _ _ _) x]
  change b x*a x=u x
  rw [b.one_of_mem_closedBall (show x∈closedBall c b.rIn from hx),one_mul,
    hEq (closedBall_subset_closedBall (by linarith:5*R/4≤7*R/4) hx)]

set_option maxHeartbeats 900000 in
/-- Higher regularity from already available bounded Holder
representatives. The existing weak identity is tested on the compact
cutoff only; the heat resolvent is used at the actual order m. -/
theorem euclidean_local_weak_poisson_schauder_of_representatives_quantitative (hn:0<n)
    {α:ℝ≥0}(hα:0<α)(hα₁:α<1) {R:ℝ}(hR:0<R)(c:Euclidean n) :
    ∃C≥0,∀(u f:Euclidean n→ℝ)
      (A:BoundedHolder (Euclidean n) ℝ (m+1) α)(F:BoundedHolder (Euclidean n) ℝ m α),
      EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4))→
      EqOn (F:Euclidean n→ℝ) f (closedBall c (5*R/4))→
      (∀φ,IsSmoothTestOn (ball c (2*R)) φ→
        (∫x,u x*Laplacian.laplacian φ x)=∫x,f x*φ x)→
      ∃U:BoundedHolder (Euclidean n) ℝ (m+2) α,
        EqOn (U:Euclidean n→ℝ) u (ball c R)∧
        (∀x∈ball c R,Laplacian.laplacian (U:Euclidean n→ℝ) x=f x)∧
        ‖U‖≤C*(‖A‖+‖F‖):=by
  let b : ContDiffBump c := ⟨R,5*R/4,hR,by linarith⟩
  let χ : (Euclidean n)→ℝ := b
  have hχ : ContDiff ℝ ∞ χ := b.contDiff
  have hs : tsupport χ⊆closedBall c (5*R/4) := by
    change tsupport b⊆_
    rw [b.tsupport_eq]
  have hcχ:HasCompactSupport χ:=b.hasCompactSupport
  let χ2:BoundedHolder (Euclidean n) ℝ (m+2) α:=BoundedHolder.ofFun χ
    (hasBoundedHolder_of_compactSupport hα₁.le hχ hcχ)
  let χ1:=BoundedHolder.lowerCLM (show m+1≤m+2 by omega) hα₁.le χ2
  let χ0:=BoundedHolder.lowerCLM (show m≤m+2 by omega) hα₁.le χ2
  let K:ℝ:=4*2^m
  let D:=fun i:Fin n=>BoundedHolder.directionalCLM (stdBasis i) χ1
  let P:=∑i:Fin n,‖D i‖*‖stdBasis i‖
  let ca:=K*(2*‖χ0‖+2*P+2*‖laplaceCLM χ2‖)
  let cf:=K*‖χ0‖
  let e := euclideanSchauderEquiv (E:=(Euclidean n)) (F:=ℝ) (m:=m) (lam:=1) one_pos hα hα₁
  let C:=‖e.symm.toContinuousLinearMap‖*(ca+cf)
  have hK:0≤K:=by unfold K;positivity
  have hP:0≤P:=Finset.sum_nonneg (fun _ _=>by positivity)
  have hca:0≤ca:=by unfold ca;positivity
  have hcf:0≤cf:=by unfold cf;positivity
  refine ⟨C,mul_nonneg (norm_nonneg _) (add_nonneg hca hcf),?_⟩
  intro u f A F HA HF hweak
  let a:Euclidean n→ℝ:=A
  let fext:Euclidean n→ℝ:=F
  have ha:ContDiff ℝ 1 a:=A.contDiff.of_le (by exact_mod_cast (show 1≤m+1 by omega))
  have hea:EqOn a u (closedBall c (5*R/4)):=HA
  have hfχ:Continuous (fun x=>χ x*fext x):=hχ.continuous.mul F.contDiff.continuous
  have hwext (φ:Euclidean n→ℝ) (hφ:IsSmoothTestOn (univ:Set (Euclidean n)) φ):
      (∫x,a x*Laplacian.laplacian (fun y=>χ y*φ y) x)=∫x,(χ x*fext x)*φ x:=by
    let ψ:Euclidean n→ℝ:=fun y=>χ y*φ y
    have hsup:tsupport ψ⊆closedBall c (5*R/4):=
      (tsupport_mul_subset_left (f:=χ) (g:=φ)).trans hs
    have ht:IsSmoothTestOn (ball c (2*R)) ψ:=
      ⟨hχ.mul hφ.1,hφ.2.1.mul_left,hsup.trans (closedBall_subset_ball (by linarith))⟩
    have h:=hweak ψ ht
    have e:(∫x,a x*Laplacian.laplacian ψ x)=∫x,u x*Laplacian.laplacian ψ x:=by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈closedBall c (5*R/4)
      · rw [hea hx]
      · have hz:Laplacian.laplacian ψ x=0:=image_eq_zero_of_notMem_tsupport
          (fun hm=>hx (hsup (euclideanWeakSchauder_laplacian_tsupport_subset ψ hm)))
        rw [hz,mul_zero,mul_zero]
    have e' :(∫x,f x*ψ x)=∫x,(χ x*fext x)*φ x:=by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx:x∈closedBall c (5*R/4)
      · rw [show fext x=f x from HF hx]
        dsimp [ψ];ring
      · have hz:χ x=0:=image_eq_zero_of_notMem_tsupport (fun hm=>hx (hs hm))
        simp [ψ,hz]
    rw [←e,e'] at h
    exact h
  let A0:=BoundedHolder.lowerCLM (Nat.le_succ m) hα₁.le A
  let G:BoundedHolder (Euclidean n) ℝ m α:=
    BoundedHolder.mulHolder hα₁.le χ0 A0 - BoundedHolder.mulHolder hα₁.le χ0 F -
      (2:ℝ) • (∑i:Fin n,BoundedHolder.mulHolder hα₁.le
        (BoundedHolder.directionalCLM (stdBasis i) χ1) (BoundedHolder.directionalCLM (stdBasis i) A)) -
      BoundedHolder.mulHolder hα₁.le A0 (laplaceCLM χ2)
  let g:=euclideanWeakSchauderCutoffRhs χ a fext
  have hχ2:(χ2:Euclidean n→ℝ)=χ:=BoundedHolder.coe_ofFun _ _
  have hχ1:(χ1:Euclidean n→ℝ)=χ:=by
    funext x;change BoundedHolder.lowerCLM _ _ χ2 x=χ x
    rw [BoundedHolder.lowerCLM_apply,show χ2 x=χ x from congrFun hχ2 x]
  have hG(x:Euclidean n):G x=g x:=by
    change BoundedHolder.evalCLM (m:=m) (α:=α) x G=_
    unfold G
    simp only [map_sub,map_smul,map_sum,BoundedHolder.evalCLM_apply,BoundedHolder.mulHolder_apply,
      BoundedHolder.directionalCLM_apply,χ0,A0,BoundedHolder.lowerCLM_apply,laplaceCLM_apply,hχ1,hχ2,smul_eq_mul]
    rfl
  let U : BoundedHolder (Euclidean n) ℝ (m+2) α := e.symm G
  have hA0:‖A0‖≤2*‖A‖:=BoundedHolder.lowerHolder_norm_le A (Nat.le_succ m) hα₁.le
  have hdir(i:Fin n):‖BoundedHolder.directionalCLM (m:=m) (stdBasis i) A‖≤‖stdBasis i‖*‖A‖:=
    ((BoundedHolder.directionalCLM (m:=m) (stdBasis i)).le_opNorm A).trans
      (mul_le_mul_of_nonneg_right (BoundedHolder.norm_directionalCLM_le _) (norm_nonneg A))
  let B:=fun i:Fin n=>BoundedHolder.mulHolder hα₁.le (D i)
    (BoundedHolder.directionalCLM (m:=m) (stdBasis i) A)
  have hB(i:Fin n):‖B i‖≤K*(‖D i‖*‖stdBasis i‖)*‖A‖:=by
    calc
      _≤K*‖D i‖*‖BoundedHolder.directionalCLM (m:=m) (stdBasis i) A‖:=
        BoundedHolder.norm_mulHolder_le hα₁.le _ _
      _≤K*‖D i‖*(‖stdBasis i‖*‖A‖):=mul_le_mul_of_nonneg_left (hdir i) (by positivity)
      _=_:=by ring
  have hSum:‖∑i:Fin n,B i‖≤K*P*‖A‖:=by
    calc
      _≤∑i:Fin n,‖B i‖:=norm_sum_le _ _
      _≤∑i:Fin n,K*(‖D i‖*‖stdBasis i‖)*‖A‖:=Finset.sum_le_sum (fun i _=>hB i)
      _=_:=by unfold P; simp only [Finset.sum_mul,Finset.mul_sum]
  have h1:‖BoundedHolder.mulHolder hα₁.le χ0 A0‖≤K*‖χ0‖*(2*‖A‖):=
    (BoundedHolder.norm_mulHolder_le hα₁.le _ _).trans (mul_le_mul_of_nonneg_left hA0 (by positivity))
  have h2:‖BoundedHolder.mulHolder hα₁.le χ0 F‖≤K*‖χ0‖*‖F‖:=
    BoundedHolder.norm_mulHolder_le hα₁.le _ _
  have h3:‖(2:ℝ) • (∑i:Fin n,B i)‖≤2*(K*P*‖A‖):=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hSum (show (0:ℝ)≤2 by norm_num)
  have h4:‖BoundedHolder.mulHolder hα₁.le A0 (laplaceCLM χ2)‖≤K*(2*‖A‖)*‖laplaceCLM χ2‖:=by
    exact (BoundedHolder.norm_mulHolder_le hα₁.le _ _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA0 hK) (norm_nonneg _))
  have hGnorm:‖G‖≤ca*‖A‖+cf*‖F‖:=by
    change ‖BoundedHolder.mulHolder hα₁.le χ0 A0-BoundedHolder.mulHolder hα₁.le χ0 F-
      (2:ℝ) • (∑i:Fin n,B i)-BoundedHolder.mulHolder hα₁.le A0 (laplaceCLM χ2)‖≤_
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4) |>.trans ?_
    unfold ca cf
    ring_nf
    rfl
  have hUbound:‖U‖≤C*(‖A‖+‖F‖):=by
    calc
      _≤‖e.symm.toContinuousLinearMap‖*‖G‖:=e.symm.toContinuousLinearMap.le_opNorm G
      _≤‖e.symm.toContinuousLinearMap‖*(ca*‖A‖+cf*‖F‖):=
        mul_le_mul_of_nonneg_left hGnorm (norm_nonneg _)
      _≤‖e.symm.toContinuousLinearMap‖*((ca+cf)*(‖A‖+‖F‖)):=by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        nlinarith only [mul_nonneg hca (norm_nonneg F),mul_nonneg hcf (norm_nonneg A)]
      _=C*(‖A‖+‖F‖):=by unfold C;ring
  have hU : ContDiff ℝ 2 (U:(Euclidean n)→ℝ) := U.contDiff.of_le (by exact_mod_cast (show 2≤m+2 by omega))
  have hEq (x:(Euclidean n)) : U x-Laplacian.laplacian (U:(Euclidean n)→ℝ) x=g x := by
    have H := congrArg (fun A:BoundedHolder (Euclidean n) ℝ m α=>A x) (e.apply_symm_apply G)
    change e U x=G x at H
    rw [show e U x=(1:ℝ) • U x-Laplacian.laplacian (U:(Euclidean n)→ℝ) x from
      euclideanSchauderEquiv_apply one_pos hα hα₁ U x,one_smul] at H
    rw [←hG x]; exact H
  let W (x:(Euclidean n)) := χ x*a x-U x
  have hW : Continuous W := (hχ.continuous.mul ha.continuous).sub hU.continuous
  obtain ⟨B,hB⟩ := (hcχ.mul_right (f':=a)).exists_bound_of_continuous (hχ.continuous.mul ha.continuous)
  have hBw (x:(Euclidean n)) : |W x|≤max B 0+‖U‖ := by
    have H := hB x
    change ‖χ x*a x‖≤B at H
    rw [Real.norm_eq_abs] at H
    change |χ x*a x-U x|≤max B 0+‖U‖
    have hU' := U.norm_apply_le x
    rw [Real.norm_eq_abs] at hU'
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (H.trans (le_max_left B 0)) hU'
  have hWweak (φ:(Euclidean n)→ℝ) (hφ:IsSmoothTestOn (univ:Set (Euclidean n)) φ) :
      (∫ x,W x*(φ x-Laplacian.laplacian φ x))=0 := by
    have H := euclideanWeakSchauder_cutoff_identity ha hχ hfχ hwext φ hφ
    have H' := integral_shifted_strong hU hEq φ hφ
    have hc : Continuous (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.continuous.sub (euclideanWeakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    have hcs : HasCompactSupport (fun x=>φ x-Laplacian.laplacian φ x) :=
      hφ.2.1.sub (euclideanWeakSchauder_laplacian_compact hφ.2.1)
    have hi : Integrable (fun x=>(χ x*a x)*(φ x-Laplacian.laplacian φ x)) :=
      ((hχ.continuous.mul ha.continuous).mul hc).integrable_of_hasCompactSupport hcs.mul_left
    have hj : Integrable (fun x=>U x*(φ x-Laplacian.laplacian φ x)) :=
      (hU.continuous.mul hc).integrable_of_hasCompactSupport hcs.mul_left
    simp_rw [W,sub_mul]
    rw [integral_sub hi hj,H,H',sub_self]
  have hzero (x:(Euclidean n)) : W x=0 := euclidean_bounded_weak_shifted_poisson_zero hn hW
    (by positivity) hBw hWweak x
  have heU (x:(Euclidean n)) (hx:x∈ball c R) : U x=u x := by
    have hχ1 : χ x=1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
    have ha' := hea (closedBall_subset_closedBall (by linarith : R≤5*R/4) (ball_subset_closedBall hx))
    have H := hzero x
    dsimp [W] at H
    rw [hχ1,one_mul,ha'] at H
    linarith
  refine ⟨U,heU,?_,hUbound⟩
  intro x hx
  have hχn : χ=ᶠ[𝓝 x](fun _=>1) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact b.one_of_mem_closedBall (ball_subset_closedBall hy)
  have hχ1 := hχn.eq_of_nhds
  have hdχ (i:Fin n) : partialDeriv i χ x=0 := by
    unfold partialDeriv
    rw [hχn.fderiv_eq]; simp
  have hΔχ : Laplacian.laplacian χ x=0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hχn).eq_of_nhds]; simp
  have H := hEq x
  have ha' := hea (closedBall_subset_closedBall (by linarith : R≤5*R/4) (ball_subset_closedBall hx))
  have hf':fext x=f x:=HF (closedBall_subset_closedBall (by linarith:R≤5*R/4) (ball_subset_closedBall hx))
  simp [g,euclideanWeakSchauderCutoffRhs,hχ1,hdχ,hΔχ,ha',heU x hx,hf'] at H
  linarith


/-- The original nonquantitative interface, retaining its exact hypotheses. -/
theorem euclidean_local_weak_poisson_schauder_of_representatives (hn:0<n)
    {α:ℝ≥0}(hα:0<α)(hα₁:α<1) {R:ℝ}(hR:0<R)(c:Euclidean n)
    (u f:Euclidean n→ℝ)
    (A:BoundedHolder (Euclidean n) ℝ (m+1) α)(F:BoundedHolder (Euclidean n) ℝ m α)
    (HA:EqOn (A:Euclidean n→ℝ) u (closedBall c (5*R/4)))
    (HF:EqOn (F:Euclidean n→ℝ) f (closedBall c (5*R/4)))
    (hweak:∀φ,IsSmoothTestOn (ball c (2*R)) φ→
      (∫x,u x*Laplacian.laplacian φ x)=∫x,f x*φ x):
    ∃U:BoundedHolder (Euclidean n) ℝ (m+2) α,EqOn (U:Euclidean n→ℝ) u (ball c R)∧
      ∀x∈ball c R,Laplacian.laplacian (U:Euclidean n→ℝ) x=f x:=by
  obtain ⟨_,_,H⟩:=euclidean_local_weak_poisson_schauder_of_representatives_quantitative
    (m:=m) hn hα hα₁ hR c
  obtain ⟨U,hU,hEq,_⟩:=H u f A F HA HF hweak
  exact ⟨U,hU,hEq⟩

/-- Actual higher interior weak Poisson regularity in every finite
positive Euclidean dimension and every nonnegative order. A local
C^{m+1,α} function and local C^{m,α} source gain one further derivative,
with the same exponent, without any regularity assumption outside the
outer ball. -/
theorem euclidean_local_weak_poisson_schauder_higher (hn:0<n)
    {α Hu Hf:ℝ≥0}(hα:0<α)(hα₁:α<1) {R:ℝ}(hR:0<R)(c:Euclidean n)
    (u f:Euclidean n→ℝ)
    (hu:ContDiffOn ℝ (m+1:ℕ) u (ball c (2*R)))
    (hf:ContDiffOn ℝ m f (ball c (2*R)))
    (hHu:HolderOnWith Hu α (iteratedFDeriv ℝ (m+1) u) (closedBall c (3*R/2)))
    (hHf:HolderOnWith Hf α (iteratedFDeriv ℝ m f) (closedBall c (3*R/2)))
    (hweak:∀φ,IsSmoothTestOn (ball c (2*R)) φ→
      (∫x,u x*Laplacian.laplacian φ x)=∫x,f x*φ x):
    ∃U:BoundedHolder (Euclidean n) ℝ (m+2) α,EqOn (U:Euclidean n→ℝ) u (ball c R)∧
      ∀x∈ball c R,Laplacian.laplacian (U:Euclidean n→ℝ) x=f x:=by
  obtain ⟨A,hA⟩:=exists_local_boundedHolder_representative hα₁.le hR c u hu hHu
  obtain ⟨F,hF⟩:=exists_local_boundedHolder_representative hα₁.le hR c f hf hHf
  exact euclidean_local_weak_poisson_schauder_of_representatives hn hα hα₁ hR c u f A F hA hF hweak

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
