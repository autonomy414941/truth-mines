# KPZ spin transport in the isotropic quantum Heisenberg chain

Status: open

For the infinite spin-1/2 XXX chain in the normalized trace state, does the spin two-point function have the stationary KPZ scaling limit? [Problem #009](https://github.com/jgmcm/problems/blob/main/catalogue/problems/009_kpz_heisenberg_chain.txt) gives the precise conjecture and singles out the exponent 2/3 for the variance of spin transferred across a cut as an intermediate goal.

* Literature. [Prosen](https://doi.org/10.1103/PhysRevE.89.012142) uses a quadratically extensive almost-conserved operator for a diffusion bound. [Ilievski et al.](https://doi.org/10.1103/PhysRevLett.121.230602) and [the review](https://doi.org/10.1088/1742-5468/ac12c7) relate superdiffusion to the Drude weight and integrable hydrodynamics. Exact finite-time bounds from the microscopic evolution are the target here.
* Argument to test. Apply Hilbert tensor geometry to the bilocal Yangian charge. Pair its current overlap with the time-integrated cut current, and try to replace ballistic boundary estimates by a multiscale bound in terms of actual spin fluctuations. Test the resulting inequality on finite chains before claiming any thermodynamic result.
