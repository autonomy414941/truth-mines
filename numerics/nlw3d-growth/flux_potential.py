"""w_xy = -w^7 on 0<=x<=L, 0<=y<=1, w(0,y) = 0, |w_x(x,0)| <= eps.
There is S with S_xx = 4 w_x^2, S_xy = -w^8, S_yy = 4 w_y^2 (S = S_x = S_y = 0 at x = 0). S is convex in y and S >= 0, so
    int_0^x w^8(x',y) dx' <= S(x,0)/y <= 2 eps^2 x^2 / y     for each fixed y.
This script checks the compatibility conditions (symbolic) and the bound (numerical, two grids)."""
import numpy as np, sympy as sp
x, y = sp.symbols('x y'); w = sp.Function('w')(x, y)
red = lambda e: sp.simplify(e.subs(sp.Derivative(w, x, y), -w**7).subs(sp.Derivative(w, y, x), -w**7))
assert red(sp.diff(4*sp.diff(w, x)**2, y) - sp.diff(-w**8, x)) == 0 and red(sp.diff(4*sp.diff(w, y)**2, x) - sp.diff(-w**8, y)) == 0
print("compatibility conditions hold")

def cum(f, h):
    c = np.zeros_like(f); c[:, 1:] = np.cumsum(.5*(f[:, 1:] + f[:, :-1])*h, 1); return c

def ratios(eps, L, nx, ny, data):
    s = np.linspace(0, 1, nx + 1); X = L*s; hx = L/nx; Y = np.linspace(0, 1, ny + 1)**3   # graded: w is largest near y = 0
    w = cum(eps*data(s), hx); flux = np.zeros_like(w); r_new = 0; res = 0
    for j in range(1, ny + 1):
        new = w; hy = Y[j] - Y[j-1]
        for _ in range(40):
            upd = w - hy*cum((.5*(w + new))**7, hx); d = np.abs(upd - new).max(); new = upd
            if d < 1e-12: break
        res = max(res, d); flux += .5*hy*(w**8 + new**8); w = new
        r_new = max(r_new, (cum(w**8, hx)[:, 1:]*Y[j]/(2*eps**2*X[1:]**2)).max())
    return r_new, (flux[:, 1:]/(4*eps**2*X[1:])).max(), res

rng = np.random.default_rng(1); amp = rng.normal(size=(7, 6)); ph = rng.uniform(0, 2*np.pi, (7, 6)); k = np.pi*np.arange(1, 7)
def data(s):
    v = np.einsum('tm,tms->ts', amp, np.cos(k[None, :, None]*s + ph[..., None])); v /= np.abs(v).max(1, keepdims=True)
    v[0] = 1; return v          # trial 0: w_x = eps everywhere
for eps, L in [(1, 1.5), (1, 2.5), (.5, 5), (.5, 7)]:
    out = [ratios(eps, L, 400*r, 1000*r, data) for r in (1, 2)]
    print(f"eps={eps} L={L} N={eps**6*L**7:9.1f}: new bound used to " + ", ".join(f"{o[0]:.4f}" for o in out)
          + "; energy flux bound used to " + ", ".join(f"{o[1]:.4f}" for o in out) + f"; residual {max(o[2] for o in out):.0e}")
    assert max(o[2] for o in out) < 1e-10, 'step not converged, values unusable'
    assert all(o[0] <= 1 and o[1] <= 1 for o in out)
