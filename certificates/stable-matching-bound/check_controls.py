"""Negative controls for the bidirectional certificate and its target."""

from fractions import Fraction as F
import json
from pathlib import Path

from verify import InvalidCertificate, UNIT, exp_minus, verify


def rejected(data, target, message, reverse=True):
    try:
        verify(data, F(target), reverse)
    except InvalidCertificate as error:
        if message in str(error):
            return
        raise RuntimeError(f"unexpected rejection: {error}") from error
    raise RuntimeError(f"accepted mutation for {message}")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    data = json.loads(Path(__file__).with_name("weights.json").read_text())
    h = [F(0), *map(F, data["h"])]
    total = sum(h) + F(data["C"]) / data["N"]
    exp_low, exp_high = exp_minus(total)
    require(
        F("2.78259942741415") * exp_high < UNIT < F("2.78259942741416") * exp_low,
        "exp(-S) bracket outside expected interval",
    )
    # Even the upper endpoint for exp(-S) cannot establish the false target.
    require(F("2.7825") * exp_high < UNIT, "false target 2.7825 not separated from exp(-S)")
    rejected(data, "2.7825", "strict target")

    # Show strict failure of GM's original H3, including the direction of error.
    a, c = 10, 2
    t = h[a - 1] + 2 * h[a]
    H = [sum((i + 1) * h[i] for i in range(1, d + 1)) for d in (a, c)]
    old_rhs = sum(H) + h[1] + 2 * h[2]
    high_product = (UNIT - exp_minus(2 * h[a])[0]) * (UNIT - exp_minus(t + h[c])[0])
    require(high_product < UNIT * exp_minus(old_rhs)[0], "original H3 strict failure not established")
    rejected(data, "2.7826", "a=10, c=2", reverse=False)

    rejected(data | {"C": "2"}, "2.7826", "tail growth")
    rejected(data | {"h": data["h"][:-1]}, "2.7826", "prefix length")
    rejected(data | {"h": ["0.34", *data["h"][1:]]}, "2.7826", "H1")
    rejected(data | {"h": [data["h"][0], "0.18", *data["h"][2:]]}, "2.7826", "H4")
    rejected(data | {"h": [*data["h"][:2], "0.101", *data["h"][3:]]}, "2.7826", "H5")
    rejected(data | {"h": [*data["h"][:-1], "0.000001"]}, "2.7826", "monotonicity")
    rejected(data | {"C": 2.1}, "2.7826", "exact strings")
    print("9 mutations rejected; strict opposite inequalities proved for the two numerical controls.")


if __name__ == "__main__":
    main()
