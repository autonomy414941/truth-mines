module
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Magnetic covariance in a directional cascade

All products in the algebraic identities are noncommutative.
They may be applied to a truncated magnetic product, away from zero
momentum for the quotient formula. Integrated traces use positive mass.
-/

@[expose] public section
namespace MagneticCascade
noncomputable section

section Symbol
variable {S : Type*} [Ring S]

def transverse (A J B K : S) := A - A*J*B*K*A

/-- Recovery of the quadratic form from a representative G and a pair
of gauge generators J,K. B inverts K A J on its site block. -/
theorem reconstruct {A G J B K : S} (h1 : A*G=1) (h2 : G*A=1)
    (hb : B*(K*A*J)=1) (hc : (K*A*J)*B=1) :
    let H := transverse A J B K
    H*J=0 ∧ K*H=0 ∧ H*G=1-A*J*B*K ∧ G*H=1-J*B*K*A ∧ H*G*H=H := by
  have u : transverse A J B K * J = 0 := by
    unfold transverse
    rw [sub_mul,show A*J*B*K*A*J = A*J*(B*(K*A*J)) by simp only [mul_assoc],
      hb, mul_one,sub_self]
  have v : K * transverse A J B K = 0 := by
    unfold transverse
    rw [mul_sub,show K*(A*J*B*K*A) = K*A*J*B*(K*A) by simp only [mul_assoc],
      hc,one_mul,sub_self]
  have r : transverse A J B K * G=1-A*J*B*K := by
    unfold transverse
    rw [sub_mul,h1,mul_assoc _ A,h1,mul_one]
  have s : G * transverse A J B K=1-J*B*K*A := by
    unfold transverse
    rw [mul_sub,h2]
    simp only [← mul_assoc, h2, one_mul]
  refine ⟨u,v,r,s,?_⟩
  rw [r,sub_mul,one_mul,mul_assoc _ K,v,mul_zero,sub_zero]

/-- Quotient resolvent identity. Only the action on conserved currents matters. -/
theorem difference {G G' H H' J K X Y : S}
    (hr : G*H = 1-J*X) (hr' : H'*G' = 1-Y*K) (hk : K*H=0) (hj : H'*J=0) :
    H' - H = H'*(G-G')*H := by
  rw [mul_sub,sub_mul,mul_assoc _ G,hr,hr',mul_sub,mul_one,← mul_assoc H' J,
    hj,zero_mul,sub_zero,sub_mul,one_mul,mul_assoc Y,hk,mul_zero,sub_zero]

theorem move {G V H J K M : S}
    (hg : G*(H+J*K+M)=1) (hg' : (H+J*K+M)*G=1)
    (hv : V*(K*J+M)=1) (hv' : (K*J+M)*V=1)
    (hj : H*J=0) (hk : K*H=0) (hm : M*J=J*M) (hn : M*K=K*M) :
    G*J=J*V ∧ K*G=V*K ∧ G*H=1-J*V*K-G*M ∧ H*G=1-J*V*K-M*G := by
  have a : (H+J*K+M)*J=J*(K*J+M) := by
    rw [add_mul,add_mul,hj,zero_add,hm,mul_assoc,mul_add]
  have b : K*(H+J*K+M)=(K*J+M)*K := by
    rw [mul_add,mul_add,hk,zero_add,← hn,← mul_assoc K J,add_mul]
  have c : G*J=J*V := by
    calc
      _ = G*(J*(K*J+M))*V := by rw [mul_assoc,mul_assoc J,hv',mul_one]
      _ = _ := by rw [← a, ← mul_assoc,hg,one_mul]
  have d : K*G=V*K := by
    calc
      _ = V*((K*J+M)*K)*G := by rw [← mul_assoc V,hv,one_mul]
      _ = _ := by rw [← b,mul_assoc,mul_assoc K,hg',mul_one]
  rw [mul_add,mul_add,← mul_assoc G J,c] at hg
  rw [add_mul,add_mul,mul_assoc J K,d,← mul_assoc J V K] at hg'
  refine ⟨c,d,?_,?_⟩
  · rw [← hg]; abel
  · rw [← hg']; abel

/-- The volume and the mass residue under changes of link and site
coordinates. A,B are the two link variations, R,T the two site ones. -/
theorem volume (tr : S →+ ℝ) (cy : ∀ x y, tr (x*y)=tr (y*x))
    {G V H J K M : S} (A B R T : S)
    (hg : G*(H+J*K+M)=1) (hg' : (H+J*K+M)*G=1)
    (hv : V*(K*J+M)=1) (hv' : (K*J+M)*V=1)
    (hj : H*J=0) (hk : K*H=0) (hm : M*J=J*M) (hn : M*K=K*M)
    (hmg : M*G=G*M) (hmv : M*V=V*M) :
    tr (G*(B*H+H*A+(-A*J+J*R)*K+J*(-K*B+T*K))) -
      2*tr (V*((-K*B+T*K)*J+K*(-A*J+J*R))) =
      tr ((1-G*M)*(A+B)) - tr ((1-V*M)*(R+T)) := by
  obtain ⟨c,d,u,v⟩ := move hg hg' hv hv' hj hk hm hn
  have a1 : tr (G*(B*H))=tr ((1-J*V*K-G*M)*B) := by
    rw [← mul_assoc,cy _ H,← mul_assoc,v,hmg]
  have a2 : tr (G*(H*A))=tr ((1-J*V*K-G*M)*A) := by rw [← mul_assoc,u]
  have a3 : tr (G*(A*J*K))=tr (J*V*K*A) := by
    rw [← mul_assoc G,cy _ K,← mul_assoc K,d,← mul_assoc _ A J,cy _ J]
    simp only [← mul_assoc]
  have a4 : tr (G*(J*(K*B)))=tr (J*V*K*B) := by
    rw [← mul_assoc,c,← mul_assoc]
  have x : V*(K*J)=1-V*M := by rw [mul_add] at hv; rw [← hv]; abel
  have y : K*J*V=1-V*M := by rw [add_mul,hmv] at hv'; rw [← hv']; abel
  have a5 : tr (G*(J*R*K))=tr ((1-V*M)*R) := by
    rw [← mul_assoc G,cy _ K,← mul_assoc K,d,← mul_assoc _ J R,mul_assoc V K J,x]
  have a6 : tr (G*(J*(T*K)))=tr ((1-V*M)*T) := by
    rw [← mul_assoc G,← mul_assoc _ T K,cy _ K,← mul_assoc K,c,← mul_assoc K J,y]
  have b1 (W : S) : tr (V*(K*W*J))=tr (J*V*K*W) := by
    rw [← mul_assoc V,cy _ J]
    simp only [← mul_assoc]
  have b2 : tr (V*(T*K*J))=tr ((1-V*M)*T) := by
    rw [mul_assoc T,← mul_assoc,cy _ (K*J),← mul_assoc,y]
  have b3 : tr (V*(K*(J*R)))=tr ((1-V*M)*R) := by
    rw [← mul_assoc K,← mul_assoc V,x]
  simp only [neg_mul,mul_add,add_mul,mul_neg,map_add,map_neg]
  simp only [a1,a2,a3,a4,a5,a6,← mul_assoc K A J,b1,b2,b3]
  simp only [sub_mul,map_sub,one_mul]
  ring
end Symbol


section Alias
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real centered-zone part of the order-independent contraction. -/
theorem flat_contraction (p : ι → Bool → ℝ) (hp : ∀ i, p i true + p i false = 1)
    (hn : ∀ i b, 0 ≤ p i b) (g : (ι → Bool) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hg : ∀ a, g a ≤ E) :
    (∑ a : ι → Bool, (∏ i : ι, (p i (a i))^2) * g a / 4) ≤ E/4 := by
  have hs : ∑ a : ι → Bool, ∏ i : ι, (p i (a i))^2 ≤ 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b => (p i b)^2)]
    apply Finset.prod_le_one₀
    · exact fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    intro i _
    rw [Fintype.sum_bool]
    nlinarith [hp i, mul_nonneg (hn i false) (hn i true)]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_trans (b := ∑ a : ι → Bool, (∏ i : ι, (p i (a i))^2) * E) ?_ ?_
  · apply Finset.sum_le_sum
    exact fun a _ => mul_le_mul_of_nonneg_left (hg a) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  · rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hE hs

end Alias

open Real Set Filter Topology

theorem residue {R m : ℝ} (_hR : 0 ≤ R) (hm : 0 < m) :
    (∫ s in (0:ℝ)..R, m^2*s^3 * (24/(s^2+m^2)^3 + 8*s^2/(s^2+m^2)^4)) =
      6*(R^2/(R^2+m^2))^2 + 4/3*(R^2/(R^2+m^2))^3 := by
  let t := fun s : ℝ => s^2/(s^2+m^2)
  let F := fun s : ℝ => 6*(t s)^2+4/3*(t s)^3
  have hd (s : ℝ) (_ : s ∈ uIcc (0:ℝ) R) :
      HasDerivAt F (m^2*s^3*(24/(s^2+m^2)^3+8*s^2/(s^2+m^2)^4)) s := by
    have hn : s^2+m^2 ≠ 0 := by positivity
    have h := (hasDerivAt_id' s).pow 2
    have ht := h.div (h.add_const (m^2)) hn
    convert (((ht.pow 2).const_mul 6).add ((ht.pow 3).const_mul (4/3))) using 1
    norm_num [Pi.pow_apply, Pi.div_apply]
    field_simp
    ring
  have hi : IntervalIntegrable (fun s : ℝ => m^2*s^3 *
      (24/(s^2+m^2)^3+8*s^2/(s^2+m^2)^4)) MeasureTheory.volume 0 R :=
    Continuous.intervalIntegrable (by fun_prop (disch := intros; positivity)) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F,t]

theorem log_residue {R : ℝ} (hR : 0 < R) :
    Tendsto (fun m : ℝ => (∫ s in (0:ℝ)..R, m^2*s^3 *
      (24/(s^2+m^2)^3 + 8*s^2/(s^2+m^2)^4))/(4*π^2)) (𝓝[>] 0)
      (𝓝 (11/(6*π^2))) := by
  let t := fun m : ℝ => R^2/(R^2+m^2)
  have ht : Continuous t := by unfold t; fun_prop (disch := intros; positivity)
  let g := fun m => (6*(t m)^2+4/3*(t m)^3)/(4*π^2)
  have hg : Continuous g := by unfold g; fun_prop
  have h0 : g 0 = 11/(6*π^2) := by
    simp only [g,t,zero_pow (by decide : 2 ≠ 0),add_zero,div_self (by positivity : R^2 ≠ 0)]
    field_simp
    ring
  rw [← h0]
  apply (hg.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [residue hR.le hm]

/-- The endpoint finite parts, with arbitrary dependence on the order
of earlier directional steps. -/
theorem telescope (d c : ℕ → ℝ) (a : ℝ) (h : ∀ j, d j=a+2*(c (j+1)-c j)) (n : ℕ) :
    (∑ j ∈ Finset.range n, d j) = n*a+2*(c n-c 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,h]; push_cast; ring

theorem bounded (d c : ℕ → ℝ) {a M : ℝ} (h : ∀ j, d j=a+2*(c (j+1)-c j))
    (hc : ∀ j, |c j| ≤ M) (n : ℕ) :
    |(∑ j ∈ Finset.range n, d j) - n*a| ≤ 4*M := by
  rw [telescope d c a h,add_sub_cancel_left,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  linarith [abs_sub (c n) (c 0),hc n,hc 0]

theorem calibration {d b c b' c' m a : ℝ} (hd : d=a+2*(c'-m*c)) (hb : b'=m*b-d) :
    b'+2*c'=m*(b+2*c)-a := by rw [hb,hd]; ring
end
end MagneticCascade
