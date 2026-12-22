import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

set_option autoImplicit false
noncomputable section

namespace CasselsSplitThetaDefectScratch

variable {G C N X : Type} [Group G] [CommGroup C] [CommGroup N] [Group X]
variable [MulDistribMulAction G C] [MulDistribMulAction G N] [MulDistribMulAction G X]
variable (ι : C →* X) (split : N →* X)
variable (hCentral : ∀ (c : C) (x : X), Commute (ι c) x)
variable (commutatorValue : N → X → C)
variable (hComm : ∀ n x, split n * x = ι (commutatorValue n x) * (x * split n))

include hCentral in
private theorem collectCentral (a b : C) (x y : X) :
    ι a * (x * (ι b * y)) = ι (a*b) * (x*y) := by
  calc
    _ = ι a * ((x * ι b) * y) := by simp only [mul_assoc]
    _ = _ := by rw [(hCentral b x).eq.symm,map_mul]; simp only [mul_assoc]

include hCentral hComm in
/-- For the right-positioned split defect, the theta group's
associativity gives the required primitive with the boundary in the
first cup argument. Using the opposite defect order changes the formula. -/
theorem right_defect_differential
    (hι : Function.Injective ι)
    (hιG : ∀ (g : G) (c : C), g • ι c = ι (g • c))
    (hSplitG : ∀ (g : G) (n : N), g • split n = split (g • n))
    (x : G → X) (δ : G → G → N) (c : G → G → C)
    (hδ : ∀ g h k, δ (g*h) k * δ g h = δ g (h*k) * (g • δ h k))
    (hc : ∀ g h, x g * (g • x h) = ι (c g h) * (x (g*h) * split (δ g h)))
    (g h k : G) :
    ((g • c h k) * c g (h*k)) / (c g h * c (g*h) k) =
      commutatorValue (δ g h) ((g*h) • x k) := by
  let L := x ((g*h)*k) * split (δ (g*h) k * δ g h)
  let e := commutatorValue (δ g h) ((g*h) • x k)
  have hleft : (x g * (g • x h)) * ((g*h) • x k) =
      ι ((c g h * e) * c (g*h) k) * L := by
    rw [hc g h]
    calc
      _ = ι (c g h) * (x (g*h) * (split (δ g h) * ((g*h) • x k))) := by
        simp only [mul_assoc]
      _ = ι ((c g h) * e) * ((x (g*h) * ((g*h) • x k)) * split (δ g h)) := by
        rw [hComm,collectCentral ι hCentral]
        simp only [e,mul_assoc]
      _ = _ := by
        rw [hc (g*h) k]
        simp only [L,map_mul,mul_assoc]
  have hright : x g * (g • (x h * (h • x k))) =
      ι ((g • c h k) * c g (h*k)) * L := by
    rw [hc h k,smul_mul',smul_mul',hιG,hSplitG]
    calc
      _ = ι (g • c h k) * ((x g * (g • x (h*k))) * split (g • δ h k)) := by
        rw [← mul_assoc, (hCentral (g • c h k) (x g)).eq.symm]
        simp only [mul_assoc]
      _ = _ := by
        rw [hc g (h*k)]
        simp only [L,mul_assoc,hδ,map_mul]
  have hco : (c g h * e) * c (g*h) k = (g • c h k) * c g (h*k) := by
    apply hι
    apply mul_right_cancel (b := L)
    rw [← hleft,← hright,smul_mul',mul_smul,mul_assoc]
  apply (div_eq_iff_eq_mul).2
  exact hco.symm.trans (by ac_rfl)

include hCentral hComm in
/-- At a completion write the global lifts on the right as local lifts
times the split torsion difference. The corrected residual is then
the negative of the local theta obstruction, rather than only twice
that class. This is the identity needed on the 2-primary diagonal. -/
theorem right_defect_shift_by_split
    (hι : Function.Injective ι)
    (hSplitG : ∀ (g : G) (n : N), g • split n = split (g • n))
    (y : G → X) (b : G → N) (d : G → G → N) (c c₀ : G → G → C)
    (hb : ∀ g h, b (g*h) * d g h = b g * (g • b h))
    (hc₀ : ∀ g h, y g * (g • y h) = ι (c₀ g h) * y (g*h))
    (hc : ∀ g h, (y g * split (b g)) * (g • (y h * split (b h))) =
      ι (c g h) * ((y (g*h) * split (b (g*h))) * split (d g h)))
    (g h : G) :
    c g h = commutatorValue (b g) (g • y h) * c₀ g h := by
  let e := commutatorValue (b g) (g • y h)
  let Z := y (g*h) * split (b g * (g • b h))
  apply hι
  apply mul_right_cancel (b := Z)
  calc
    _ = (y g * split (b g)) * (g • (y h * split (b h))) := by
      rw [hc g h]
      simp only [Z,← hb g h,map_mul,mul_assoc]
    _ = y g * ((split (b g) * (g • y h)) * split (g • b h)) := by
      rw [smul_mul', hSplitG]
      simp only [mul_assoc]
    _ = ι e * ((y g * (g • y h)) * (split (b g) * split (g • b h))) := by
      rw [hComm]
      calc
        _ = (y g * ι e) * ((g • y h) * (split (b g) * split (g • b h))) := by
          simp only [e,mul_assoc]
        _ = _ := by rw [(hCentral e (y g)).eq.symm]; simp only [mul_assoc]
    _ = _ := by
      rw [hc₀ g h]
      simp only [Z,e,map_mul,mul_assoc]

include hCentral in
/-- The product of two lift cochains has the two old defects plus the
commutator correction. On genuine Kummer classes this is the
polarization identity for the theta obstruction. -/
theorem theta_defect_product
    (x y : G → X) (cx cy k : G → G → C)
    (hx : ∀ g h, x g * (g • x h) = ι (cx g h) * x (g*h))
    (hy : ∀ g h, y g * (g • y h) = ι (cy g h) * y (g*h))
    (hk : ∀ g h, y g * (g • x h) = ι (k g h) * ((g • x h) * y g))
    (g h : G) :
    (x g * y g) * (g • (x h * y h)) =
      ι (k g h * (cx g h * cy g h)) * (x (g*h) * y (g*h)) := by
  calc
    _ = x g * ((y g * (g • x h)) * (g • y h)) := by simp only [smul_mul',mul_assoc]
    _ = x g * (ι (k g h) * ((g • x h) * (y g * (g • y h)))) := by
      rw [hk]
      simp only [mul_assoc]
    _ = ι (k g h) * ((x g * (g • x h)) * (y g * (g • y h))) := by
      rw [← mul_assoc (x g), (hCentral (k g h) (x g)).eq.symm]
      simp only [mul_assoc]
    _ = _ := by
      rw [hx,hy]
      calc
        _ = ι (k g h) * (ι (cx g h) * (x (g*h) * (ι (cy g h) * y (g*h)))) := by
          simp only [mul_assoc]
        _ = _ := by
          rw [collectCentral ι hCentral (cx g h) (cy g h) (x (g*h)) (y (g*h))]
          simp only [map_mul,mul_assoc]

#print axioms right_defect_differential
#print axioms right_defect_shift_by_split
#print axioms theta_defect_product

end CasselsSplitThetaDefectScratch
