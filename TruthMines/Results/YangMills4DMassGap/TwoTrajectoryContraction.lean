/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Summable marginal and irrelevant two-trajectory differences

The comparison is along two different bare trajectories at the same
remaining depth. The marginal initialization and the coupled
coordinate inequalities are independent RG hypotheses. The proof
does not infer them from the scalar two-loop matching defect alone.
-/

@[expose] public noncomputable section
open Finset Filter
open scoped Topology
namespace TruthMines.Results.YangMills4DMassGap.TwoTrajectory

def marginalCoefficient (c b K rho : ℝ) : ℝ := c+b*K/(1-rho)

def marginalConstant (D0 D1 c b K rho : ℝ) : ℝ :=
  Real.exp (marginalCoefficient c b K rho)*(D0+b*D1*(1+rho)/(1-rho)^3)

def trajectoryConstant (D0 D1 c b K rho : ℝ) : ℝ :=
  (1+K/(1-rho))*marginalConstant D0 D1 c b K rho

private theorem geom_moment_bound {rho:ℝ} (h0:0≤rho) (h1:rho<1) (j:ℕ) :
    (∑ k∈range j, ((k:ℝ)+1)^2*rho^k) ≤ (1+rho)/(1-rho)^3 := by
  have hr : ‖rho‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hsq := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hlin := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (2:ℝ)
  have hgeom := hasSum_geometric_of_lt_one h0 h1
  have h := (hsq.add hlin).add hgeom
  have he : ((fun k:ℕ=> ((k:ℝ)^2*rho^k+2*((k:ℝ)*rho^k))+rho^k)) =
      fun k:ℕ=>((k:ℝ)+1)^2*rho^k := by funext k; ring
  have H : HasSum (fun k:ℕ=>((k:ℝ)+1)^2*rho^k) ((1+rho)/(1-rho)^3) := by
    rw [←he]
    convert h using 1
    field_simp [ne_of_gt (sub_pos.mpr h1)]
    ring
  rw [←H.tsum_eq]
  exact H.summable.sum_le_tsum _ (fun k _=>by positivity)

/-- The precise inverse-square tail majorant, obtained by the
telescoping reciprocal difference rather than a loose zeta constant. -/
theorem inverseSquare_sum_bound (m j:ℕ) (hm:1≤m) :
    (∑ k∈range j,1/(((m+k:ℕ):ℝ)+1)^2)≤1/(m:ℝ) := by
  let f (k:ℕ) : ℝ := 1/((m+k:ℕ):ℝ)
  have hle (k:ℕ):1/(((m+k:ℕ):ℝ)+1)^2≤f k-f (k+1):=by
    have hp : 0<((m+k:ℕ):ℝ):=by exact_mod_cast (show 0<m+k by omega)
    unfold f
    push_cast
    rw [show (m:ℝ)+(k:ℝ)+1=(m:ℝ)+(k:ℝ)+1 by rfl]
    have hp' : 0<(m:ℝ)+(k:ℝ) := by exact_mod_cast (show 0<m+k by omega)
    have hq:0<(m:ℝ)+(k:ℝ)+1:=by linarith
    field_simp [ne_of_gt hp',ne_of_gt hq]
    nlinarith
  calc
    _ ≤ ∑ k∈range j,(f k-f (k+1)) := sum_le_sum fun k _=>hle k
    _ = f 0-f j := Finset.sum_range_sub' f j
    _ ≤ 1/(m:ℝ) := by dsimp [f]; exact sub_le_self _ (by positivity)

private theorem reverse_square_sum (n k:ℕ)(hk:k≤n) :
    (∑ i∈range k,1/(((n-i:ℕ):ℝ)+1)^2)≤1:=by
  let t : ℕ→ℝ := fun i=>1/(((n-i:ℕ):ℝ)+1)^2
  have he : (∑ i∈range k,t i)=∑ i∈range k,1/((((n-k+1)+i:ℕ):ℝ)+1)^2:=by
    rw [←Finset.sum_range_reflect (fun i=>t i) k]
    apply Finset.sum_congr rfl
    intro i hi
    have hi':i<k:=mem_range.mp hi
    dsimp [t]
    rw [show n-(k-1-i)=n-k+1+i by omega]
  change (∑ i∈range k,t i)≤1
  rw [he]
  exact (inverseSquare_sum_bound (n-k+1) k (by omega)).trans
    ((div_le_one (by positivity : (0:ℝ)<((n-k+1:ℕ):ℝ))).mpr (by exact_mod_cast (show 1≤n-k+1 by omega)))

/-- Theorem 9.1 at an individual comparison depth. The recurrence
is oriented from depth n down to zero, exactly as the source.
The scalar envelope uses a running maximum along this traversal. -/
theorem twoTrajectory_depth_bound (n:ℕ)(u v:ℕ→ℝ)
    {D0 D1 c b K rho:ℝ} (hD0:0≤D0)(hD1:0≤D1)(hc:0≤c)(hb:0≤b)(hK:0≤K)
    (hrho:0<rho)(hrho1:rho<1)
    (hu:∀ j≤n,0≤u j)
    (hu0:u n≤D0/((n:ℝ)+1)^2)(hv0:v n≤D1)
    (hstepU:∀ j<n,u j≤(1+c/((j:ℝ)+2)^2)*u (j+1)+b/((j:ℝ)+2)^2*v (j+1))
    (hstepV:∀ j<n,v j≤rho*v (j+1)+K*u (j+1)) :
    u 0+v 0≤trajectoryConstant D0 D1 c b K rho/((n:ℝ)+1)^2+D1*rho^n:=by
  let A:=marginalCoefficient c b K rho
  have hden:0<1-rho:=sub_pos.mpr hrho1
  have hA:0≤A:=by unfold A marginalCoefficient;positivity
  let U : ℕ→ℝ := Nat.rec (u n) (fun k z=>max z (u (n-(k+1))))
  have hU (k:ℕ):0≤U k ∧ u (n-k)≤U k:=by
    induction k with
    | zero=>simpa [U] using hu n le_rfl
    | succ k ih=>exact ⟨ih.1.trans (le_max_left _ _),le_max_right _ _⟩
  have hmon (k:ℕ):U k≤U (k+1):=le_max_left _ _
  have hV : ∀ k≤n,v (n-k)≤D1*rho^k+K/(1-rho)*U k:=by
    intro k hk
    induction k with
    | zero=>
      simp only [Nat.sub_zero,pow_zero,mul_one]
      exact hv0.trans (le_add_of_nonneg_right (by have := (hU 0).1;positivity))
    | succ k ih=>
      have hk':k<n:=by omega
      have hs:=hstepV (n-(k+1)) (by omega)
      rw [show n-(k+1)+1=n-k by omega] at hs
      have h1:=ih (by omega)
      have h2:rho*v (n-k)+K*u (n-k)≤
          rho*(D1*rho^k+K/(1-rho)*U k)+K*U k:=
        add_le_add (mul_le_mul_of_nonneg_left h1 hrho.le)
          (mul_le_mul_of_nonneg_left (hU k).2 hK)
      have he:rho*(D1*rho^k+K/(1-rho)*U k)+K*U k=
          D1*rho^(k+1)+K/(1-rho)*U k:=by
        rw [pow_succ]
        field_simp [hden.ne']
        ring
      exact (hs.trans (h2.trans_eq he)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmon k) (show 0≤K/(1-rho) by positivity)))
  let t (k:ℕ):ℝ := 1/(((n-k:ℕ):ℝ)+1)^2
  let R (k:ℕ):ℝ := b*D1/((n:ℝ)+1)^2*(((k:ℝ)+1)^2*rho^k)
  have ht(k:ℕ):0≤t k:=by dsimp [t];positivity
  have hR(k:ℕ):0≤R k:=by dsimp [R];positivity
  have hstep (k:ℕ)(hk:k<n):U (k+1)≤(1+A*t k)*U k+R k:=by
    have hs:=hstepU (n-(k+1)) (by omega)
    rw [show n-(k+1)+1=n-k by omega] at hs
    have hcast:((n-(k+1):ℕ):ℝ)+2=((n-k:ℕ):ℝ)+1:=by
      have hh : n-(k+1)+1=n-k:=by omega
      exact_mod_cast (show n-(k+1)+2=(n-k)+1 by omega)
    rw [hcast] at hs
    have hfirst : 0≤1+c/(((n-k:ℕ):ℝ)+1)^2:=by positivity
    have hsecond : 0≤b/(((n-k:ℕ):ℝ)+1)^2:=by positivity
    have h1:=add_le_add (mul_le_mul_of_nonneg_left (hU k).2 hfirst)
      (mul_le_mul_of_nonneg_left (hV k hk.le) hsecond)
    have hgeom:((n:ℝ)+1)≤((k:ℝ)+1)*(((n-k:ℕ):ℝ)+1):=by
      have hkn : (k:ℝ)+((n-k:ℕ):ℝ)=n:=by exact_mod_cast (Nat.add_sub_of_le hk.le)
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k) (Nat.cast_nonneg (n-k))]
    have hcomp:t k≤((k:ℝ)+1)^2/((n:ℝ)+1)^2:=by
      dsimp [t]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) hgeom 2]
    have he:(1+c/(((n-k:ℕ):ℝ)+1)^2)*U k+
        b/(((n-k:ℕ):ℝ)+1)^2*(D1*rho^k+K/(1-rho)*U k)=
          (1+A*t k)*U k+(b*D1*rho^k)*t k:=by
      dsimp [A,t,marginalCoefficient]
      ring
    have hmajor:(b*D1*rho^k)*t k≤R k:=by
      dsimp [R]
      calc
        _≤(b*D1*rho^k)*(((k:ℝ)+1)^2/((n:ℝ)+1)^2):=
          mul_le_mul_of_nonneg_left hcomp (by positivity)
        _=_:=by ring
    change max (U k) (u (n-(k+1)))≤_
    apply max_le
    · calc
        U k=1*U k+0:=by ring
        _≤_:= add_le_add (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hA (ht k)]) (hU k).1) (hR k)
    · exact hs.trans (h1.trans (he.le.trans (add_le_add le_rfl hmajor)))
  have hG : ∀ k≤n,U k≤Real.exp (A*∑ i∈range k,t i)*
        (D0/((n:ℝ)+1)^2+∑ i∈range k,R i):=by
    intro k hk
    induction k with
    | zero=>simpa [U] using hu0
    | succ k ih=>
      have hk':k<n:=by omega
      let S:=A*∑ i∈range k,t i
      let B:=D0/((n:ℝ)+1)^2+∑ i∈range k,R i
      have hS:0≤S:=by dsimp [S]; exact mul_nonneg hA (sum_nonneg fun _ _=>ht _)
      have hB:0≤B:=by dsimp [B]; have := sum_nonneg (s:=range k) (fun i _=>hR i); positivity
      have hAT:0≤A*t k:=mul_nonneg hA (ht k)
      have hE:1≤Real.exp (S+A*t k):=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (by linarith)
      have hmul:(1+A*t k)*U k≤Real.exp (S+A*t k)*B:=by
        calc
          _≤(1+A*t k)*(Real.exp S*B):=mul_le_mul_of_nonneg_left (ih hk'.le) (by linarith)
          _≤Real.exp (A*t k)*(Real.exp S*B):=
            mul_le_mul_of_nonneg_right (by simpa only [add_comm] using Real.add_one_le_exp (A*t k)) (by positivity)
          _=_:=by rw [Real.exp_add];ring
      have hr:R k≤Real.exp (S+A*t k)*R k:=by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hE (hR k)
      rw [sum_range_succ,sum_range_succ]
      rw [←add_assoc]; change U (k+1)≤Real.exp (A*((∑ i∈range k,t i)+t k))*(B+R k)
      rw [mul_add,show A*((∑ i∈range k,t i)+t k)=S+A*t k by dsimp [S];ring]
      exact (hstep k hk').trans (add_le_add hmul hr)
  have hS : (∑ i∈range n,t i)≤1:=reverse_square_sum n n le_rfl
  have hEs : Real.exp (A*∑ i∈range n,t i)≤Real.exp A:=
    Real.exp_le_exp.mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hS hA)
  have hRsum : ∑ i∈range n,R i≤b*D1/((n:ℝ)+1)^2*((1+rho)/(1-rho)^3):=by
    dsimp [R]
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (geom_moment_bound hrho.le hrho1 n) (by positivity)
  have hnon:0≤D0/((n:ℝ)+1)^2+∑ i∈range n,R i:=by
    exact add_nonneg (by positivity) (sum_nonneg fun i _=>hR i)
  have hUn:U n≤marginalConstant D0 D1 c b K rho/((n:ℝ)+1)^2:=by
    calc
      _≤Real.exp (A*∑ i∈range n,t i)*(D0/((n:ℝ)+1)^2+∑ i∈range n,R i):=hG n le_rfl
      _≤Real.exp A*(D0/((n:ℝ)+1)^2+b*D1/((n:ℝ)+1)^2*((1+rho)/(1-rho)^3)):=
        mul_le_mul hEs (add_le_add le_rfl hRsum) hnon (Real.exp_pos _).le
      _=_:=by dsimp [A,marginalConstant];ring
  have h0:=hU n
  have hVn:=hV n le_rfl
  rw [Nat.sub_self] at h0 hVn
  calc
    _≤U n+(D1*rho^n+K/(1-rho)*U n):=add_le_add h0.2 hVn
    _=(1+K/(1-rho))*U n+D1*rho^n:=by ring
    _≤(1+K/(1-rho))*(marginalConstant D0 D1 c b K rho/((n:ℝ)+1)^2)+D1*rho^n:=
      add_le_add (mul_le_mul_of_nonneg_left hUn (show 0≤1+K/(1-rho) by positivity)) le_rfl
    _=_:=by unfold trajectoryConstant;ring

/-- The exact tail inequality for the original two-trajectory
differences, including the summability needed by the response bridge. -/
theorem trajectory_summable_tail (eta:ℕ→ℝ){C D rho:ℝ}
    (hC:0≤C)(hD:0≤D)(hrho:0<rho)(hrho1:rho<1)
    (heta:∀ n,0≤eta n)(hbound:∀ n,eta n≤C/((n:ℝ)+1)^2+D*rho^n):
    Summable eta ∧ ∀ m≥1,(∑' k:ℕ,eta (m+k))≤C/(m:ℝ)+D*rho^m/(1-rho):=by
  have hsq:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
    exact ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))).congr
      (fun n=>by push_cast;ring)
  have hg:=summable_geometric_of_lt_one hrho.le hrho1
  have hseries:Summable (fun n:ℕ=>C/((n:ℝ)+1)^2+D*rho^n):=by
    refine ((hsq.mul_left C).add (hg.mul_left D)).congr ?_
    intro n;ring
  have hs:=Summable.of_nonneg_of_le heta hbound hseries
  refine ⟨hs,?_⟩
  intro m hm
  have hsum:Summable (fun k=>eta (m+k)):=by
    simpa only [Nat.add_comm] using (summable_nat_add_iff m).2 hs
  have hpart(j:ℕ):(∑ k∈range j,eta (m+k))≤C/(m:ℝ)+D*rho^m/(1-rho):=by
    calc
      _≤∑ k∈range j,(C/(((m+k:ℕ):ℝ)+1)^2+D*rho^(m+k)):=sum_le_sum fun k _=>hbound _
      _=C*(∑ k∈range j,1/(((m+k:ℕ):ℝ)+1)^2)+D*rho^m*(∑ k∈range j,rho^k):=by
        rw [sum_add_distrib,mul_sum,mul_sum]
        congr 1
        · apply sum_congr rfl;intro k _;ring
        · apply sum_congr rfl;intro k _;rw [pow_add];ring
      _≤C*(1/(m:ℝ))+D*rho^m*(1/(1-rho)):=by
        apply add_le_add (mul_le_mul_of_nonneg_left (inverseSquare_sum_bound m j hm) hC)
        rw [one_div,←tsum_geometric_of_lt_one hrho.le hrho1]
        exact mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun k _=>by positivity)) (by positivity)
      _=_:=by ring
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

theorem twoTrajectory_contraction (u v:ℕ→ℕ→ℝ){D0 D1 c b K rho:ℝ}
    (hD0:0≤D0)(hD1:0≤D1)(hc:0≤c)(hb:0≤b)(hK:0≤K)(hrho:0<rho)(hrho1:rho<1)
    (hu:∀ n j,j≤n→0≤u n j)(hv:∀ n j,j≤n→0≤v n j)
    (hu0:∀ n,u n n≤D0/((n:ℝ)+1)^2)(hv0:∀ n,v n n≤D1)
    (hstepU:∀ n j,j<n→u n j≤(1+c/((j:ℝ)+2)^2)*u n (j+1)+b/((j:ℝ)+2)^2*v n (j+1))
    (hstepV:∀ n j,j<n→v n j≤rho*v n (j+1)+K*u n (j+1)):
    let C:=trajectoryConstant D0 D1 c b K rho
    let eta:=fun n=>u n 0+v n 0
    (∀ n,eta n≤C/((n:ℝ)+1)^2+D1*rho^n) ∧ Summable eta ∧
      ∀ m≥1,(∑' k:ℕ,eta (m+k))≤C/(m:ℝ)+D1*rho^m/(1-rho):=by
  dsimp
  have hC:0≤trajectoryConstant D0 D1 c b K rho:=by
    unfold trajectoryConstant marginalConstant;positivity
  have hbnd n:=twoTrajectory_depth_bound n (u n) (v n) hD0 hD1 hc hb hK hrho hrho1
      (hu n) (hu0 n) (hv0 n) (hstepU n) (hstepV n)
  exact ⟨hbnd,trajectory_summable_tail _ hC hD1 hrho hrho1
    (fun n=>add_nonneg (hu n 0 (Nat.zero_le _)) (hv n 0 (Nat.zero_le _))) hbnd⟩

end TruthMines.Results.YangMills4DMassGap.TwoTrajectory
end
