import copy
import json
import os

import verify

HERE = os.path.dirname(os.path.abspath(__file__))


def first_certificate():
    with open(os.path.join(HERE, "results", "two-parameter-certificates.jsonl")) as f:
        return json.loads(f.readline())


def failures(cert):
    del verify.FAILURES[:]
    verify.check(cert)
    return list(verify.FAILURES)


def test_stored_certificate_passes():
    assert failures(first_certificate()) == []


def test_meet_of_a_line_with_itself_is_rejected():
    cert = copy.deepcopy(first_certificate())
    k = next(i for i, s in enumerate(cert["steps"]) if s[0] == "plane")
    cert["steps"][k] = ["meet", 0, 1, 0, 1]
    cert["divisors"][k] = []
    assert failures(cert)


def test_construction_with_one_parameter_is_rejected():
    cert = copy.deepcopy(first_certificate())
    lines = [i for i, s in enumerate(cert["steps"]) if s[0] == "line"]
    if not lines:
        k = next(i for i, s in enumerate(cert["steps"]) if s[0] == "plane")
        cert["steps"][k] = ["line", 0, 1]
    else:
        cert["steps"][lines[-1]] = ["meet", 0, 1, 2, 3]
    assert failures(cert)


def test_zero_divisor_written_with_a_zero_term_is_rejected():
    cert = copy.deepcopy(first_certificate())
    k = next(i for i, s in enumerate(cert["steps"]) if s[0] == "plane")
    cert["steps"][k] = ["meet", 0, 1, 0, 1]
    cert["divisors"][k] = [[[0, 0], 0]]
    assert failures(cert)


def test_segment_that_crosses_a_curve_is_rejected():
    # The first certificate has the factor x - y, which the segment from (2, 3) to (3, 2) crosses at (5/2, 5/2).
    cert = copy.deepcopy(first_certificate())
    cert["segments"] = [[["2", "3"], ["3", "2"]]]
    assert any("meets a curve" in f for f in failures(cert))


def test_segment_that_touches_a_curve_is_found():
    # The segment from (-1, 1) to (1, 1) touches the circle x^2 + y^2 = 1 at (0, 1), a double root on the segment.
    h = verify.on_segment({(2, 0): 1, (0, 2): 1, (0, 0): -1}, (-1, 1), (1, 1))
    assert h[0] != 0 and sum(h) != 0
    assert verify.Sturm(h).count(0, 1) == 1


def test_factor_with_a_negative_exponent_is_rejected():
    cert = copy.deepcopy(first_certificate())
    cert["factors"].append([[[2, 0], 1], [[-2, 0], -2]])
    assert any("integer polynomial" in f for f in failures(cert))


def test_factor_with_a_float_coefficient_is_rejected():
    cert = copy.deepcopy(first_certificate())
    cert["factors"].append([[[0, 0], -1.0], [[1, 0], 1.0]])
    assert any("integer polynomial" in f for f in failures(cert))


def test_bracket_with_a_zero_power_is_rejected():
    cert = copy.deepcopy(first_certificate())
    k = next(i for i, (t, v) in enumerate(cert["brackets"]) if v is not None and v[1])
    cert["brackets"][k][1][1].append([0, 0])
    assert any("positive powers" in f for f in failures(cert))


def test_bracket_listed_twice_is_rejected():
    cert = copy.deepcopy(first_certificate())
    t, v = cert["brackets"][0]
    cert["brackets"].insert(0, [t, None if v else [1, []]])
    assert any("every triple once" in f for f in failures(cert))
