module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A real large-b derivative controls the free energy remainder

Once the Gaussian constant is known separately at fixed volume,
one may recover a quantitative large-b error from the score.
The derivative estimate can be obtained on local expectations.
-/

@[expose] public section
namespace ScorePressure
open Filter Set Topology Real

private theorem half {f g : ℝ → ℝ} {B L K : ℝ}
    (hb : 0 < B) (hd : ∀ b, B ≤ b → HasDerivAt f (g b) b)
    (he : ∀ b, B ≤ b → -(K/b^3) ≤ g b)
    (ht : Tendsto f atTop (𝓝 L)) :
    f B - L ≤ (K/2)/B^2 := by
  let F : ℝ → ℝ := fun x => f x - (K/2)/x^2
  have df (x : ℝ) (hx : x ∈ Ici B) : HasDerivAt F (g x + K/x^3) x := by
    have h : x ≠ 0 := (hb.trans_le hx).ne'
    convert (hd x hx).sub ((hasDerivAt_const x (K/2)).div
      ((hasDerivAt_id' x).pow 2) (pow_ne_zero 2 h)) using 1
    norm_num
    field_simp
    ring
  have mono : MonotoneOn F (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have a := interior_subset hx
    rw [(df x a).deriv]
    linarith only [he x a]
  have tail : Tendsto (fun x : ℝ => (K/2)/x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have t : Tendsto F atTop (𝓝 L) := by simpa [F] using ht.sub tail
  have a : F B ≤ L := by
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop B] with x hx
    exact mono le_rfl hx hx
  dsimp [F] at a
  linarith

theorem control {f g : ℝ → ℝ} {B L K : ℝ}
    (hb : 0 < B) (hd : ∀ b, B ≤ b → HasDerivAt f (g b) b)
    (he : ∀ b, B ≤ b → |g b| ≤ K/b^3)
    (ht : Tendsto f atTop (𝓝 L)) :
    |f B - L| ≤ (K/2)/B^2 := by
  refine abs_le.mpr ⟨?_,half hb hd (fun b h => (abs_le.mp (he b h)).1) ht⟩
  have h := half (g := fun b => - g b) hb
    (fun b h => (hd b h).neg) (fun b h => neg_le_neg (le_trans (le_abs_self _) (he b h))) ht.neg
  change - f B - - L ≤ _ at h
  linarith

theorem term {f g : ℝ → ℝ} {B L K A M C : ℝ}
    (hb : 0 < B) (hd : ∀ b, B ≤ b → HasDerivAt f (g b) b)
    (he : ∀ b, B ≤ b → |g b - (A + M/b + C/b^2)| ≤ K/b^3)
    (ht : Tendsto (fun b => f b - (A*b+M*log b)) atTop (𝓝 L)) :
    |f B - (A*B+M*log B+L-C/B)| ≤ (K/2)/B^2 := by
  have e : Tendsto (fun b : ℝ => C/b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have t : Tendsto (fun b => f b - (A*b+M*log b)+C/b) atTop (𝓝 L) := by
    simpa using ht.add e
  have a (x : ℝ) (h : B ≤ x) :
      HasDerivAt (fun b => f b - (A*b+M*log b)+C/b)
        (g x - (A + M/x + C/x^2)) x := by
    have u := (hb.trans_le h).ne'
    convert ((hd x h).sub (((hasDerivAt_id' x).const_mul A).add
      ((hasDerivAt_log u).const_mul M))).add
        ((hasDerivAt_const x C).div (hasDerivAt_id' x) u) using 1
    field_simp
    ring
  have z := control hb a he t
  rwa [show f B - (A*B+M*log B+L-C/B) = f B - (A*B+M*log B)+C/B-L by ring]

end ScorePressure

