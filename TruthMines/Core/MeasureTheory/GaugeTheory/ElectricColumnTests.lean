module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumnCube
public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricStaticTrial
public import Mathlib.Analysis.Complex.Exponential

/-!
# Small-box electric exclusions for the Wilson and foil tests

The inputs relate a static adjacent correlation to the ground vector
in a perpendicular transfer. The constants are rounded outwards from
separate bounds on the first Bessel ratio. No identification of a
Wilson correlation with a power trace is assumed by the scalar checks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

/-- The tight threshold uses the aspect criterion on 3,6 by 4^d.
The final row also obstructs the looser exponential threshold. -/
inductive Case
| wilson
| circle
| five
| fiveWide

structure Row where
  L : ℕ
  n : ℕ
  f : ℕ
  h : ℝ
  K : ℝ
  q : ℝ
  s : ℝ
  l : ℝ
  p : ℝ
  g : ℝ

def Case.row : Case → Row
  | .wilson => ⟨16,8,7,3,2,0.47636,0.004988,0.1709,0.1185,0.00341⟩
  | .circle => ⟨16,8,7,6,1,0.46038,0.004988,0.1709,0.0941,0.000853⟩
  | .five => ⟨64,26,37,4,2,0.419917,0.004988,0.1709,0.1077,0.00341⟩
  | .fiveWide => ⟨64,26,37,4,2,0.49351,0.01524,0.248,0.1562,0.01512⟩

def Case.target : Case → ℝ
  | .fiveWide => Real.exp 0.03
  | _ => 1.004975^2

structure Row.Valid (R : Row) : Prop where
  s₀ : 0 ≤ R.s
  s₁ : R.s < 1
  pos : 0 < R.h
  pp : 0 ≤ R.p
  gg : 0 ≤ R.g
  qq : 0 ≤ R.q
  sector : R.s / R.h ≤ R.p^3
  global : R.s ≤ R.l^3
  error : R.K^2 * R.l * R.s ≤ R.g
  gap : R.g < R.q^4
  check : R.s * price R.n R.f R.p (R.q^4) R.g * (1+R.p^2)^3 <
    R.h * R.L * (R.q^4-R.g)^3

theorem Case.valid (i : Case) : i.row.Valid := by
  cases i <;> constructor <;> norm_num [Case.row,price]

theorem Case.threshold (i : Case) :
    i.target ≤ 1+2*i.row.s/(1+i.row.s^2) := by
  cases i <;> norm_num [Case.row,Case.target]
  apply (Real.exp_bound' (x := 3/100) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype J] [Nonempty J]

/-- The column vectors can contain extra components for all excited
rows, in a direct sum. The eigenvalue function r then vanishes on
these rows. A is the total forward ground contribution divided by
the coincident correlation. -/
structure Witness (R : Row) (b : HilbertBasis ι ℂ E) (v : J → E)
    (r : ι → ℝ) (c A S : ℝ) : Prop where
  count : Fintype.card J = R.L
  nonneg : ∀ i, 0 ≤ r i
  sector : ∀ F : Finset ι, (∑ i ∈ F, r i^3) ≤ S / R.h
  ground : HasSum (fun i => weight b v i * r i) A
  forward : S ≤ R.s → (R.L:ℝ) * (c-R.g) ≤ (1+R.p^2)*A
  transverse : S ≤ R.s → Cover v R.n R.f c (2*R.p*c+R.g)

theorem Case.reject {i : Case} {b : HilbertBasis ι ℂ E} {v : J → E}
    {r : ι → ℝ} {c q A S D : ℝ} (w : Witness i.row b v r c A S)
    (hq : i.row.q ≤ q) (htrial : q^4 ≤ c)
    (hd : 0 < D) (hD : D ≤ 1+S^2) (hD' : D ≤ 1+S) :
    i.target < (1+S)^2 / D := by
  have H := i.valid
  apply lt_of_le_of_lt i.threshold
  apply ratio_lower H.s₀ H.s₁ _ hd hD hD'
  by_contra! hs
  have hc := (pow_le_pow_left₀ H.qq hq 4).trans htrial
  obtain ⟨F,hF⟩ := cube b (w.transverse hs) H.pp H.gg H.gap hc H.pos H.s₀
    (by rw [w.count]; exact w.forward hs) w.nonneg w.ground (by rw [w.count]; exact H.check)
  exact hF.not_ge ((w.sector F).trans (div_le_div_of_nonneg_right hs H.pos.le))

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
