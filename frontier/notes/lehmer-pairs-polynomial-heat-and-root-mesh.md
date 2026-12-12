---
status: active
related: [lehmer-pairs-infinitude]
summary: Classical Walsh convolution bounds subsume a uniform quartic heat-flow test based on a shrinking root gap.
---

# Root spacing under polynomial heat flow

Write $H_t=\exp(-tD^2)$ on real polynomials, with $D=d/dx$. For a real-rooted monic polynomial $F$ of degree $n$, $H_t F$ is its monic Walsh additive convolution with $H_t x^n$. This follows by applying the convolution formula to the finite differential operator $H_t$. The classical mesh inequality bounds the smallest root spacing of the convolution below by the larger of the two input meshes. [Leake and Ryder, classical mesh preservation](https://helper.ipam.ucla.edu/publications/qlaws1/qlaws1_14799.pdf#page=34)

For $n=4$ and $t>0$, $H_t x^4=x^4-12tx^2+12t^2$ has roots $\pm\sqrt{(6\pm2\sqrt6)t}$. Its smallest spacing is $2\sqrt{(6-2\sqrt6)t}>2\sqrt t$. If a monic real quartic $P$ has two roots at distance $2\Delta>0$, take $t=\Delta^2$. Real-rootedness of $F=H_{-t}P$ would force the mesh of $P=H_t F$ to exceed $2\Delta$. Thus breakdown at $-\Delta^2$ holds for arbitrary positions of the other roots. In particular, for a family of quartics with $\Delta\to0$, any common real-splitting threshold is nonnegative.

The external question concerns infinitely many pairs of zeros of the Riemann $\xi$ heat flow. Its Lehmer-pair condition involves a sum over the remaining zeros. The quartic calculation supplies neither such pairs nor estimates of their frequency. [Csordas, Smith and Varga, Definition 1 and Theorem 1](https://www.math.kent.edu/~varga/pub/paper_206.pdf#page=4)
