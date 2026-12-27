module

public import TruthMines.Results.CanonicalBettiPrefix.Moments
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace TruthMines.Results.CanonicalBettiPrefix

open PowerSeries Finset

/-- Formal geometric series. -/
def geom (e : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => e^n)

def linearFactor (e : ℚ) : ℚ⟦X⟧ := 1 - PowerSeries.C e * PowerSeries.X

theorem geometric_inverse (e : ℚ) : linearFactor e * geom e = 1 := by
  ext n
  cases n with
  | zero => simp [linearFactor,geom,sub_mul,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [linearFactor,sub_mul,one_mul,mul_assoc,map_sub,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul]
    simp [geom,pow_succ,mul_comm]

private theorem derivative_linearFactor (e : ℚ) :
    PowerSeries.derivative (R:=ℚ) (linearFactor e) = -PowerSeries.C e := by
  simp [linearFactor,Derivation.leibniz,Algebra.smul_def]

private theorem derivative_geom (e : ℚ) :
    PowerSeries.derivative (R:=ℚ) (geom e) = PowerSeries.C e * geom e ^ 2 := by
  have h := congrArg (PowerSeries.derivative (R:=ℚ)) (geometric_inverse e)
  simp only [Derivation.leibniz,PowerSeries.derivative_one,derivative_linearFactor,
    smul_eq_mul] at h
  have h' : linearFactor e * PowerSeries.derivative (R:=ℚ) (geom e) =
      PowerSeries.C e * geom e := by
    linear_combination h
  calc
    _ = (geom e * linearFactor e) * PowerSeries.derivative (R:=ℚ) (geom e) := by
      rw [mul_comm (geom e),geometric_inverse,one_mul]
    _ = geom e * (PowerSeries.C e * geom e) := by rw [mul_assoc,h']
    _ = _ := by ring

/-- The ordinary canonical Betti series of the square-zero factor. -/
def squareSeries (e : ℚ) : ℚ⟦X⟧ := (PowerSeries.C e - PowerSeries.X) * geom e

theorem squareSeries_zero (e : ℚ) : PowerSeries.coeff 0 (squareSeries e) = e := by
  simp [squareSeries,geom,PowerSeries.coeff_zero_eq_constantCoeff]

theorem squareSeries_succ (e : ℚ) (n : ℕ) :
    PowerSeries.coeff (n+1) (squareSeries e) = (e^2-1)*e^n := by
  rw [squareSeries,sub_mul,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul]
  simp [geom,pow_succ]; ring

/-- The formal logarithmic derivative of one factor; used algebraically. -/
def score (e : ℚ) : ℚ⟦X⟧ := PowerSeries.C e * geom e - PowerSeries.C e⁻¹ * geom e⁻¹

theorem coeff_score (e : ℚ) (n : ℕ) :
    PowerSeries.coeff n (score e) = e^(n+1) - (e⁻¹)^(n+1) := by
  simp [score,geom,pow_succ,mul_comm]

private theorem derivative_squareSeries {e : ℚ} (he : e ≠ 0) :
    PowerSeries.derivative (R:=ℚ) (squareSeries e) = squareSeries e * score e := by
  have hl : PowerSeries.C e - PowerSeries.X = PowerSeries.C e * linearFactor e⁻¹ := by
    rw [linearFactor,mul_sub,mul_one,← mul_assoc,← map_mul,mul_inv_cancel₀ he,map_one,one_mul]
  have h : (PowerSeries.C e - PowerSeries.X) * (PowerSeries.C e⁻¹ * geom e⁻¹) = 1 := by
    rw [hl]
    calc
      _ = (PowerSeries.C e * PowerSeries.C e⁻¹) * (linearFactor e⁻¹ * geom e⁻¹) := by ring
      _ = 1 := by rw [← map_mul,mul_inv_cancel₀ he,map_one,geometric_inverse,one_mul]
  rw [squareSeries,score,Derivation.leibniz,derivative_geom,map_sub,
    PowerSeries.derivative_C,PowerSeries.derivative_X,zero_sub,smul_eq_mul,smul_eq_mul]
  calc
    _ = (PowerSeries.C e - PowerSeries.X) * geom e * (PowerSeries.C e * geom e) - geom e := by ring
    _ = _ := by
      rw [mul_sub]
      have hx : (PowerSeries.C e - PowerSeries.X) * geom e * (PowerSeries.C e⁻¹ * geom e⁻¹) = geom e := by
        calc
          _ = ((PowerSeries.C e - PowerSeries.X) * (PowerSeries.C e⁻¹ * geom e⁻¹)) * geom e := by ac_rfl
          _ = _ := by rw [h,one_mul]
      rw [hx]

/-- The product and summed logarithmic derivative for a list of exponents. -/
def productSeries (v : List ℕ) : ℚ⟦X⟧ := (v.map (fun i => squareSeries (2^i))).prod

def scoreSeries (v : List ℕ) : ℚ⟦X⟧ := (v.map (fun i => score (2^i))).sum

theorem productSeries_zero (v : List ℕ) :
    PowerSeries.coeff 0 (productSeries v) = 2^v.sum := by
  induction v with
  | nil => simp [productSeries]
  | cons i v ih =>
    change PowerSeries.coeff 0 (squareSeries (2^i) * productSeries v) = 2^(i+v.sum)
    simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_mul] at ih ⊢
    rw [ih,← PowerSeries.coeff_zero_eq_constantCoeff,squareSeries_zero,pow_add]

theorem derivative_productSeries (v : List ℕ) :
    PowerSeries.derivative (R:=ℚ) (productSeries v) = productSeries v * scoreSeries v := by
  induction v with
  | nil => simp [productSeries,scoreSeries,PowerSeries.derivative_one]
  | cons i v ih =>
    change PowerSeries.derivative (R:=ℚ) (squareSeries (2^i) * productSeries v) =
      (squareSeries (2^i) * productSeries v) * (score (2^i) + scoreSeries v)
    rw [Derivation.leibniz,derivative_squareSeries (by positivity),ih,smul_eq_mul,smul_eq_mul]
    ring

theorem coeff_scoreSeries (v : List ℕ) (n : ℕ) :
    PowerSeries.coeff n (scoreSeries v) =
      moments v (2^(n+1)) - moments v ((2:ℚ)^(n+1))⁻¹ := by
  induction v with
  | nil => simp [scoreSeries,moments]
  | cons i v ih =>
    change PowerSeries.coeff n (score (2^i) + scoreSeries v) =
      (2^(n+1))^i + moments v (2^(n+1)) -
      ((((2:ℚ)^(n+1))⁻¹)^i + moments v ((2:ℚ)^(n+1))⁻¹)
    rw [map_add,coeff_score,ih,← pow_mul,← pow_mul,← inv_pow,← inv_pow,
      ← pow_mul,← pow_mul,Nat.mul_comm i (n+1)]
    ring

/-- Prefix comparison follows from the coefficient equation for F'=FU. -/
private theorem coeff_mul_eq_prefix {F G U V : ℚ⟦X⟧} {n : ℕ}
    (hF : ∀ i ≤ n, PowerSeries.coeff i F = PowerSeries.coeff i G)
    (hU : ∀ i ≤ n, PowerSeries.coeff i U = PowerSeries.coeff i V) :
    PowerSeries.coeff n (F*U) = PowerSeries.coeff n (G*V) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
  have h := Finset.mem_antidiagonal.mp hij
  rw [hF i (by omega),hU j (by omega)]

private theorem coeff_prefix {F G U V : ℚ⟦X⟧} {N : ℕ}
    (hFG : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (hDF : PowerSeries.derivative (R:=ℚ) F = F*U)
    (hDG : PowerSeries.derivative (R:=ℚ) G = G*V)
    (hUV : ∀ i < N, PowerSeries.coeff i U = PowerSeries.coeff i V) :
    ∀ i ≤ N, PowerSeries.coeff i F = PowerSeries.coeff i G := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact hFG
    | succ j =>
      have h := coeff_mul_eq_prefix (F:=F) (G:=G) (U:=U) (V:=V) (n:=j)
        (fun i hi' => ih i (by omega) (by omega)) (fun i hi' => hUV i (by omega))
      rw [← hDF,← hDG,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative] at h
      exact mul_right_cancel₀ (by positivity : (j:ℚ)+1 ≠ 0) h

private theorem next_different {F G U V : ℚ⟦X⟧} {N : ℕ}
    (hFG : ∀ i ≤ N, PowerSeries.coeff i F = PowerSeries.coeff i G)
    (hF0 : PowerSeries.coeff 0 F ≠ 0)
    (hDF : PowerSeries.derivative (R:=ℚ) F = F*U)
    (hDG : PowerSeries.derivative (R:=ℚ) G = G*V)
    (hUV : ∀ i < N, PowerSeries.coeff i U = PowerSeries.coeff i V)
    (hN : PowerSeries.coeff N U ≠ PowerSeries.coeff N V) :
    PowerSeries.coeff (N+1) F ≠ PowerSeries.coeff (N+1) G := by
  intro he
  have hd : PowerSeries.coeff N (F*U) = PowerSeries.coeff N (G*V) := by
    rw [← hDF,← hDG,PowerSeries.coeff_derivative,PowerSeries.coeff_derivative,he]
  have hz : PowerSeries.coeff N (F*(U-V)) = 0 := by
    rw [mul_sub,map_sub,sub_eq_zero]
    exact hd.trans (coeff_mul_eq_prefix (F:=G) (G:=F) (U:=V) (V:=V)
      (fun i hi => (hFG i hi).symm) (by simp))
  rw [PowerSeries.coeff_mul,Finset.sum_eq_single (0,N)] at hz
  · simp only [map_sub] at hz
    exact hN (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hF0))
  · intro ⟨i,j⟩ hij hne
    have h : i+j=N := Finset.mem_antidiagonal.mp hij
    have hj : j<N := by
      by_contra! hj
      apply hne; congr <;> omega
    simp [hUV j hj]
  · simp

/-- The two lists have equal formal Betti coefficients through the chosen
index and different next coefficients. -/
theorem series_separates (N : ℕ) :
    (∀ i ≤ N, PowerSeries.coeff i (productSeries (exponents N).1) =
      PowerSeries.coeff i (productSeries (exponents N).2)) ∧
    PowerSeries.coeff (N+1) (productSeries (exponents N).1) ≠
      PowerSeries.coeff (N+1) (productSeries (exponents N).2) := by
  let p := (exponents N).1
  let q := (exponents N).2
  have hsum : p.sum=q.sum := (exponents_invariants N).2.1
  have hzero : PowerSeries.coeff 0 (productSeries p) = PowerSeries.coeff 0 (productSeries q) := by
    rw [productSeries_zero,productSeries_zero,hsum]
  have hlast : PowerSeries.coeff N (scoreSeries p) ≠ PowerSeries.coeff N (scoreSeries q) := by
    rw [coeff_scoreSeries,coeff_scoreSeries]
    intro he
    apply delta_separates N
    unfold delta
    change moments p (2^(N+1)) - moments q (2^(N+1)) =
      moments p ((2:ℚ)^(N+1))⁻¹ - moments q ((2:ℚ)^(N+1))⁻¹
    linarith
  have hbefore : ∀ i<N, PowerSeries.coeff i (scoreSeries p) = PowerSeries.coeff i (scoreSeries q) := by
    intro i hi
    rw [coeff_scoreSeries,coeff_scoreSeries]
    obtain ⟨h1,h2⟩ := delta_vanish N (i+1) (by omega) (by omega)
    unfold delta at h1 h2
    change moments p (2^(i+1)) - moments q (2^(i+1))=0 at h1
    change moments p ((2:ℚ)^(i+1))⁻¹ - moments q ((2:ℚ)^(i+1))⁻¹=0 at h2
    linarith
  have hprefix := coeff_prefix hzero (derivative_productSeries p) (derivative_productSeries q) hbefore
  exact ⟨hprefix,next_different hprefix (by rw [productSeries_zero]; positivity)
    (derivative_productSeries p) (derivative_productSeries q) hbefore hlast⟩

end TruthMines.Results.CanonicalBettiPrefix
