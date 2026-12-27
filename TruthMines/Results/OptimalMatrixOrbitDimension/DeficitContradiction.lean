module

public import TruthMines.Results.OptimalMatrixOrbitDimension.FrameTransport
public import TruthMines.Results.OptimalMatrixOrbitDimension.MeshTelescope
public import TruthMines.Results.OptimalMatrixOrbitDimension.VertexDeficit

/-! # An explicit dimension-independent numerical recipe for the polynomial gap -/

@[expose] public section

open scoped BigOperators InnerProductSpace
namespace TruthMines.Results.OptimalMatrixOrbitDimension

theorem no_embedding_below_frame {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    {J : Type*} [Fintype J] (k : OrthonormalBasis J ℝ 𝕜)
    (hdim : m≤Fintype.card (TraceAtom n J)) (hcount : Fintype.card (TraceAtom n J)≤(n+1)^2)
    (F : RowSpace 𝕜 (n+1) → Coordinates m)
    (h : RowBounds F (dimensionGap (n+1))) : False := by
  classical
  let b : RowBasis 𝕜 (n+1) := EuclideanSpace.basisFun _ _
  let N : ℝ := (n+1:ℕ)
  let T : ℕ := 2^24*(n+1)^3
  let t : ℝ := (T:ℝ)⁻¹
  let L : ℕ := T^2
  let q : ℕ := 2^44*(n+1)^5
  let C := basisCenter F b
  have hN : 1≤N := by dsimp only [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN0 : 0<N := by linarith
  have hT0 : 0<T := by dsimp [T]; positivity
  have hT : (T:ℝ)=16777216*N^3 := by dsimp [T,N]; push_cast; ring
  have ht : 0<t := inv_pos.mpr (by exact_mod_cast hT0)
  have htN : t*(16777216*N^3)=1 := by rw [←hT]; exact inv_mul_cancel₀ (by positivity)
  have hNt : t*N≤1/16777216 := by
    have hp : N≤N^3 := by
      nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN),
        mul_nonneg hN0.le (sub_nonneg.mpr hN)]
    nlinarith only [htN,mul_le_mul_of_nonneg_left hp ht.le]
  have ht16 : t≤1/16 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hN)]
  have ht1 : t≤1 := by linarith
  have h6 : t^6≤t := by simpa using pow_le_pow_of_le_one ht.le ht1 (by decide : 1≤6)
  have h18 : (t^6)^3≤t := by
    rw [←pow_mul]; simpa using pow_le_pow_of_le_one ht.le ht1 (by decide : 1≤6*3)
  have ht6 := h6.trans ht16
  have h' : RowBounds F ((t^6)^3) := by
    convert h using 1
    simp only [t,T,dimensionGap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  have hD : (Fintype.card (TraceAtom n J):ℝ)≤N^2 := by dsimp only [N]; exact_mod_cast hcount
  have hsmall : 1024*(Fintype.card (TraceAtom n J):ℝ)*t^6≤1 := by
    have hpow : t^6≤t^2 := pow_le_pow_of_le_one ht.le ht1 (by decide : 2≤6)
    have hnt2 := (sq_le_sq₀ (mul_nonneg ht.le hN0.le) (by norm_num)).mpr hNt
    nlinarith only [mul_le_mul hD hpow (pow_nonneg ht.le 6) (sq_nonneg N),hnt2]
  have hL : 0<L := pow_pos hT0 2
  have hLval : (L:ℝ)*t^2=1 := by
    dsimp only [L,t]; push_cast; field_simp
  have hqL : 16*(n+1)*q=L := by dsimp [L,T,q]; ring
  have hqr : ((q:ℝ)/(L:ℝ))=(16*N)⁻¹ := by
    have hm : 16*N*(q:ℝ)=(L:ℝ) := by dsimp only [N]; exact_mod_cast hqL
    field_simp; linarith only [hm]
  have hq : q≤L := by rw [←hqL]; nlinarith [Nat.le_add_left 1 n]
  have hL0 : (0:ℝ)<L := by exact_mod_cast hL
  have clock (j : ℕ) : ((j:ℝ)+1)/L-(j:ℝ)/L=t^2 := by
    apply (mul_left_cancel₀ hL0.ne'); field_simp; nlinarith only [hLval]
  have budget (j : ℕ) (hjq : q≤j) (hj : j<L) :
      ‖C (((j:ℝ)+1)/L)-C ((j:ℝ)/L)‖ ≤ 51200*N^2*t^3 := by
    let r : ℝ := (j:ℝ)/L
    let s : ℝ := ((j:ℝ)+1)/L
    have hr : 0≤r := by dsimp [r]; positivity
    have hs0 : 0<s := by dsimp [s]; positivity
    have hs : s≤1 := by
      apply (div_le_iff₀ hL0).2; simp; exact_mod_cast hj
    have hslow : 1≤(16*N)*s := by
      have hq' : (q:ℝ)≤(j:ℝ)+1 := by exact_mod_cast hjq.trans (Nat.le_succ j)
      have hh := div_le_div_of_nonneg_right hq' hL0.le
      rw [hqr] at hh
      simpa only [s,mul_comm] using (inv_le_iff_one_le_mul₀ (by positivity : 0<16*N)).mp hh
    have hh := h'.frame_center_step ht ht16 ht6 hr hs (clock j) b k hdim hs0 hsmall
    change s^2*‖C s-C r‖^2≤ _ at hh
    have h1 : s*‖C s-C r‖≤3200*N*t^3 := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      nlinarith only [hh,mul_le_mul_of_nonneg_right hD (sq_nonneg (1600*t^3))]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0≤16*N)
    have h3 := mul_le_mul_of_nonneg_right hslow (norm_nonneg (C s-C r))
    change ‖C s-C r‖≤ _
    nlinarith only [h2,h3]
  have hnear : ‖C ((q:ℝ)/L)-C 0‖≤(16*N)⁻¹ := by
    rw [hqr]; simpa only [sub_zero] using h'.basisCenter_radial (r:=0) (s:=(16*N)⁻¹) (by positivity) b
  have he := mesh_telescope C q L hq (by positivity) hL hnear budget
  have hzero : C 0=F 0 := by
    have hn : (n:ℝ)+1≠0 := by positivity
    simp [C,basisCenter,atRadius,meanPoint,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hn]
  rw [hzero] at he
  have hdef := h'.vertex_deficit ht ht6 b
  rw [norm_sub_rev] at hdef
  change 1/2-N*(3*(t^6)^3+64*t^6) ≤ N*‖C 1-F 0‖^2 at hdef
  have hlow : 1/4 ≤ N*‖C 1-F 0‖^2 := by
    nlinarith only [hdef,hNt,mul_le_mul_of_nonneg_left h18 hN0.le,
      mul_le_mul_of_nonneg_left h6 hN0.le]
  have h8 : (16*N)⁻¹*N=1/16 := by field_simp
  have hupper : ‖C 1-F 0‖*N≤1/8 := by
    have hz := mul_le_mul_of_nonneg_right he hN0.le
    have hL3 : (L:ℝ)*t^3=t := by nlinarith only [congrArg (· * t) hLval]
    have hz' : (L:ℝ)*(51200*N^2*t^3)*N=51200*N^3*t := by
      calc
        _ = (L*t^3)*(51200*N^3) := by ring
        _ = _ := by rw [hL3]; ring
    rw [add_mul,h8,hz'] at hz
    nlinarith only [hz,htN]
  have hh := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hN0.le) (by norm_num)).mpr hupper
  nlinarith only [hh,hlow,mul_nonneg (sq_nonneg ‖C 1-F 0‖) (mul_nonneg hN0.le (sub_nonneg.mpr hN))]

end TruthMines.Results.OptimalMatrixOrbitDimension
