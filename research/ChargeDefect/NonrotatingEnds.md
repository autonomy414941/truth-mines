# Finite cuts at nonrotating ends, including mixed degeneracy

For the stationary product and the prescribed-curvature continuation see [CompactThroat](../RotatingThroat/CompactThroat.md). This appendix gives the boundary and height estimates for any individual end on which T generates the null generators. The vacuum zeroth law gives constant surface gravity. For the case of a mixture with rotating components, combine the estimates in the text and here before bounding E.

## End expansions

In Gaussian null coordinates (v,λ,y), T=∂v. On a nondegenerate end put λ=κ s²/2, v=t+log(s)/κ. Then g_tt=−κ²s²+O(s⁴), g_ts=O(s³), g_tA=O(s²), g_ss=1+O(s²), g_sA=O(s), g_AB=q_AB+O(s²), D=√|det g|=κs √det q (1+O(s²)) in local angular coordinates. These follow by substitution in 2dv dλ+(−2κλ+O(λ²))dv²+2λ h_A dv dy^A+γ_AB dy^A dy^B.

On a degenerate end use the extreme Kerr near-horizon limit (Chruściel Theorem 3.2, Dunajski–Lucietti for the intrinsic vacuum data). In the regular ingoing form λ=Γ(y)s the leading metric is Γ(−c²s²dv²+2dv ds)+q_yy dy²+Y(dφ+k s dv)² with constants c>0,k≠0. Put v=t−1/(c²s), φ=ϕ−(k/c²)log s. In the coframe (s dt,ds/s,angular) the metric is
Γ(−c²(s dt)²+c⁻²(ds/s)²)+q_yy dy²+Y(dϕ+k s dt)²+O(s).
All errors retain their order under s∂s and angular derivatives, using smooth rotation of the sphere even at the poles. The remainder need not be invariant. Thus the time is temporal on all ends and D=D₀(y)+O(s) on a degenerate one, D₀ positive. The leading angular shift is a constant times s times the axial rotation.

## Solving on finite annuli

Cut each end at s=ε and infinity at R. Seek a spacelike stationary graph t=u with zero data, by div A(du)=(1−λ₀)div A(0), 0≤λ₀≤1 with A=−D P_p and P(p)=√(−g⁻¹(dt−p,dt−p)). Here A^i=D(g^{ij}u_j−g^{it})/P. This is a compact Dirichlet problem. The compact continuation note proves openness and closedness once heights and boundary angles are bounded for the fixed cuts. The prescribed curvature H has bounded derivatives on each fixed annulus, which is all that step uses.

Write E=∫_{AF}|du|² as there. On a fixed middle |u|≤C(1+√E) by two-way timelike access and the AF radial integral. At a nondegenerate end |u|≤C(1+√E+|log s|) since T is timelike and slopes on radial lines are bounded by C/s by spacelikeness. At a degenerate end use upper and lower comparison functions ±[C(1+√E)+L log(s₀/s)] with L large fixed. Indeed for radial profiles with |s u'|+|(s∂s)²u| bounded,
div A(du)=div A(0)+a(y)∂s(s³u')+O_L(s²),  a(y)>0,  div A(0)=O(s).
To check, g^{ss}=s²(a₀+O(s)), g^{sA}=O(s²), g^{st}=O(s), g^{tA}=s⁻¹ b^A+O(1) and P(du)/P(0)=1+O_L(s²). Thus the radial correction is a s³u'+O_L(s³) and the angular correction O_L(s²). The leading A^A(0) is a rotation times an invariant density so has zero angular divergence. The upper profile gives −2aLs, sufficient by first choosing L then shrinking s₀. This comparison uses the bound at a fixed s₀, hence the constants in the middle estimate may depend on s₀. The profile is spacelike as its normalized radial tilt is O(Ls).

Testing the equation against u gives cE≤−λ₀∫A(0)·du. On the AF region this costs C√E, on the remaining compact middle and throat regions integrate by parts, with no inner boundary term since u=0. The bound div A(0)=O(s) on degenerate ends and O(s²) on nondegenerate ends makes the logarithmic height integrable uniformly, giving E≤C(1+√E). This yields a uniform fixed-middle bound. The outer barrier of the compact continuation note gives |du|≤C/R at the outer cut.

## Inner boundary angles

On a degenerate end take the upper profile
u₊=B_ε[1−(ε/s)^3]−L log(s/ε),  B_ε=2(C₀+1+L log(s₀/ε)),
where C₀ bounds the actual height on s=s₀. The negative is a lower profile. The leading radial divergence is −a(3B_ε ε³/s²+2Ls). For clarity the error estimate with growing B_ε is
O(s² (1+L+B_ε(ε/s)^3)^3).
Indeed write m=1+L+B_ε(ε/s)^3. The relative denominator error and its scaled derivatives are O(s²m²); the radial flux error is O(s³m+s⁴m³) and the angular flux error O(s²m²), with the same scaled derivative control. Relative to s m the error is O(s m²), uniformly small after shrinking s₀ and then ε, since sup s[B_ε(ε/s)^3]²≤ε B_ε². The normalized tilt is O(s m). Comparison gives n=1/P≤C ε on the cut and bounded boost relative to the normal of t=const. These estimates require no control of an evolved rotational field.

On a nondegenerate end let P₀=A₀(ε/s)²−B s² and choose the upper profile by u₊(ε)=0, κs u₊'=P₀/√(1+P₀²). Here A₀,B are positive constants. For bounded P₀ put w=κs u'. Then the radial flux equals κs √det q w/√(1−w²)+O(s³), and the angular flux is O(s²), with scaled derivative estimates for bounded w,s w' and |w| bounded away from one. Thus the leading divergence is −κ√det q (A₀(ε/s)²+3Bs²), while the source is O(s²). First on A₀(ε/s)²≤1 choose B large to absorb the errors, using Bs₀²≤1, hence uniform w,s w' bounds independent of A₀,B. Choose s₀ sufficiently small, then A₀ large so that u₊(s₀)>C₀ for small ε. Indeed the positive contribution grows at least as a constant times log A₀ on ε≤s≤ε√(A₀/2), the negative contribution is at most B s₀²/(2κ). On A₀(ε/s)²≥1 the error is O_{A₀}(s²) and s≤√A₀ ε, so it is absorbed by choosing ε small. The opposite profile gives the other inequality. Both profiles are spacelike by the same two-region bounds. At the cut n≤C ε with C independent of R,ε. The cut tangential derivatives again vanish. This completes the fixed-cut existence argument.
