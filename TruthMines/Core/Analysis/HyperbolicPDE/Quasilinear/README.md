# Uniform nonlinear Friedrichs approximation on ℝ³

For a smooth quasilinear symmetric first-order system
`∂ₜu = Σⱼ Aⱼ(t,x,u) ∂ⱼu + g(t,x,u)`, the principal matrices are symmetric at every state. Off one compact set in spacetime and state the matrices are constant and the source vanishes. The real unknown has any finite number of components.

[`smooth_data_uniform_friedrichs`](UniformFriedrichs.lean) takes arbitrary smooth, compactly supported initial data. It chooses a two-sided time interval from the physical H⁵ ball **before** the higher norms, datum, scale or regularization order. Each fixed higher spatial energy stays uniformly bounded on that same closed interval when the regularization has enough derivatives. Initial higher bounds may enter those energy constants but do not shorten the interval. [`HasFriedrichsPath`](UniformFriedrichs.lean) exposes the continuous physical field and forcing, the exact uncut regularized equation and the differentiable native Sobolev lifts.

The single [real Friedrichs frame](RealRegularization.lean) uses powers of a self-adjoint Fourier resolvent and its actual first spatial jet. For order `n` and scale `h`, the coordinate H¹-to-L² error is O(nh). A compact physical chain-rule and commutator estimate controls the summed jet energy; symmetry avoids any top-order derivative loss. This works on the whole Euclidean slice, not a finite-dimensional spectral truncation.

**Source.** M. E. Taylor, [*Pseudodifferential Operators and Nonlinear PDE*, §5.1, Lemma 5.1.A and (5.1.4)–(5.1.16)](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2018/04/NLIN.pdf#page=109). This is the smooth three-dimensional approximation estimate, not the sharp finite-Sobolev version. Its downstream interface is the uniform energy input to the strong limit and local nonlinear Cauchy problem. Convergence as the scale vanishes, Einstein gauge propagation and maximal developments are not asserted here.
