"""Ray equations of one stage at positive tilt d: rigid rotation 1, a layer with gradient -G nu(t), and a wave.

kap = 1/(d^2 sqrt G). Time is measured in units of 1/(d sqrt G). Prints the first return of the flux, the ratio
of the new tilt to the old one, and the logarithm of the growth of the wave.
"""
import numpy as np
from scipy.integrate import solve_ivp


def perp(k):
    return np.array([-k[1], k[0]])


def run(d, kap):
    G = 1 / (kap * d * d) ** 2
    T = 1 / (d * np.sqrt(G))
    Mb = np.array([[0, -1.0], [1, 0]])

    def rhs(s, y):
        p, a, k, r = y[0:2], y[2], y[3:5], y[6]
        M = Mb + a * np.outer(perp(p), p)
        dp, dk = -Mb.T @ p, -M.T @ k
        dlog = G * (p @ perp(k)) * r / (k @ k)
        return T * np.array([dp[0], dp[1], -G * p[0], dk[0], dk[1], dlog, k[0] - r * dlog])

    def event(s, y):
        return y[6]

    event.terminal, event.direction = True, -1
    y0 = np.array([d, np.sqrt(1 - d * d), 0, 1.0, 0.0, 0.0, 0.0])
    return solve_ivp(rhs, (0, 0.97 / kap), y0, events=event, method="LSODA", rtol=1e-11, atol=1e-13)


if __name__ == "__main__":
    print("tilt     kap     return   new/old tilt   log growth   log growth * sqrt(tilt)")
    for d in (0.03, 0.01, 0.003, 0.001, 0.0003):
        for kap in (0.15, 0.2, 0.2095, 0.2101):
            sol = run(d, kap)
            if len(sol.t_events[0]) == 0:
                print(f"{d:7.4f} {kap:7.4f} no return")
                continue
            y = sol.y_events[0][0]
            k = y[3:5]
            print(f"{d:7.4f} {kap:7.4f} {sol.t_events[0][0]:8.4f} {-k[0] / np.linalg.norm(k) / d:10.6f} "
                  f"{y[5]:12.2f} {y[5] * np.sqrt(d):10.3f}")
